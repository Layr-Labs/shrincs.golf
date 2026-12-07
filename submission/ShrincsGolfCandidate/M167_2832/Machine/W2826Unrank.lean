import ShrincsGolfCandidate.M167_2832.Machine.W2826Search
import ShrincsGolfCandidate.M167_2832.Machine.VfUnrankCwProof

/-!
# `M167_2832` Weighted Codeword Unrank (`W2826Unrank.lean`)

Composes the weighted-rank search (`cwWSearch_spec`), its tail jump and `unrankCw_spec`: for
`sh < 2` the digits written at `outPtr` are `unrankRec B 0 B.E i` for the index `i` with
`cum sh i ≤ r < cum sh (i + 1)`; for `sh = 2` they are `unrankRec B 0 B.E r`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.W2826Unrank

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.W2826Search

/-- One `jal zero, off` step. -/
theorem Steps.of_jal_zero {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x0 off))) :
    Steps image s 1 1 (s.setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x0 off)) = some (s.setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg]
  exact Steps.step hf hs (Steps.refl _)

theorem wsN_eq (sh : Nat) (hsh : sh < 2) : wsN sh = (bgsShapeOf sh).N := by
  rcases (show sh = 0 ∨ sh = 1 by omega) with rfl | rfl <;> decide

theorem wsClob_sub : ∀ r ∈ wsClob, r ∈ unrankCwClob := by decide

/-- Weighted unrank: search, tail jump to `unrank_cw`, lexicographic unrank of the index. -/
theorem wUnrankCw_spec {image : Image} {baseW baseU : Word}
    (hcodeW : CodeAt image baseW CODE_cw_wsearch_body)
    (hjmp : ∀ u : MachineState, u.pc = baseW + BitVec.ofNat 64 (4 * 23) → Steps image u 1 1 (u.setPC baseU))
    (hcodeU : CodeAt image baseU CODE_unrank_cw)
    (cum : Nat → Nat → Nat)
    (s : MachineState) (hro : RodataAt s) (hpc : s.pc = baseW)
    (sh r : Nat) (hsh : sh < 3)
    (hr2 : sh = 2 → r < (bgsShapeOf sh).N)
    (outPtr : Word) (hout8 : outPtr.toNat % 8 = 0)
    (houtHi : outPtr.toNat + 8 * (bgsShapeOf sh).m ≤ RODATA_LO)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 sh)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 r)
    (ha2 : s.getReg .x12 = outPtr)
    (htab : sh < 2 → ∀ k ≤ wsN sh, (s.getHalfword (wsTab sh + BitVec.ofNat 64 (2 * k))).toNat = cum sh k)
    (hcum16 : sh < 2 → ∀ k ≤ wsN sh, cum sh k < 2 ^ 16)
    (hcum0 : sh < 2 → cum sh 0 = 0)
    (hrW : sh < 2 → r < cum sh (wsN sh)) :
    let B := bgsShapeOf sh
    ∃ t : MachineState, ∃ k i : Nat,
      k ≤ 104 + (11 + 18 * B.m + 7 * B.E) ∧ Steps image s k k t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (sh < 2 → i < wsN sh ∧ cum sh i ≤ r ∧ r < cum sh (i + 1)) ∧ (sh = 2 → i = r) ∧
      (∀ j < B.m, t.getMem (outPtr + BitVec.ofNat 64 (8 * j)) =
        BitVec.ofNat 64 ((unrankRec B 0 B.E i).getD j 0)) ∧
      RegsPreserved unrankCwClob s t ∧
      MemEqOutside [(outPtr.toNat, outPtr.toNat + 8 * B.m)] s t := by
  dsimp only
  have hNlt : (bgsShapeOf sh).N < 2 ^ 64 := by
    rcases (show sh = 0 ∨ sh = 1 ∨ sh = 2 by omega) with rfl | rfl | rfl <;> decide
  have hr64 : r < 2 ^ 64 := by
    by_cases h2 : sh < 2
    · have := hrW h2; have := hcum16 h2 (wsN sh) le_rfl; omega
    · have := hr2 (by omega); omega
  obtain ⟨u, n, hn, hst, hupc, hu2, hu01, hpu, hmu⟩ :=
    cwWSearch_spec hcodeW cum s hpc sh r hsh hr64 ha0 ha1 htab hcum16 hcum0 hrW
  have hj := hjmp u hupc
  set u' := u.setPC baseU with hu'
  have hm' : ∀ a, u'.getMem a = s.getMem a := fun a => by rw [hu', MachineState.getMem_setPC, hmu]
  have hreg' : ∀ reg, u'.getReg reg = u.getReg reg := fun reg => by rw [hu', MachineState.getReg_setPC]
  have hro' : RodataAt u' := rodataAt_of_memEq hro hm'
  -- the index fed to `unrank_cw`
  obtain ⟨i, hi_lt, hi_spec, hu11⟩ : ∃ i, i < (bgsShapeOf sh).N ∧
      ((sh < 2 → i < wsN sh ∧ cum sh i ≤ r ∧ r < cum sh (i + 1)) ∧ (sh = 2 → i = r)) ∧
      u'.getReg .x11 = BitVec.ofNat 64 i := by
    by_cases h2 : sh < 2
    · obtain ⟨i, hiN, hc1, hc2, hx⟩ := hu01 h2
      exact ⟨i, by rw [← wsN_eq sh h2]; exact hiN, ⟨fun _ => ⟨hiN, hc1, hc2⟩, fun h => absurd h (by omega)⟩,
        by rw [hreg', hx]⟩
    · have hsh2 : sh = 2 := by omega
      exact ⟨r, hr2 hsh2, ⟨fun h => absurd h h2, fun _ => rfl⟩, by rw [hreg', hu2 hsh2]⟩
  have hu'10 : u'.getReg .x10 = BitVec.ofNat 64 sh := by rw [hreg', hpu .x10 (by decide), ha0]
  have hu'12 : u'.getReg .x12 = outPtr := by rw [hreg', hpu .x12 (by decide), ha2]
  have hu'1 : u'.getReg .x1 = s.getReg .x1 := by rw [hreg', hpu .x1 (by decide)]
  obtain ⟨t, k, hk, hstU, htpc, hdig, hpt, hmt⟩ :=
    unrankCw_spec hcodeU u' hro' rfl sh i hsh hi_lt outPtr hout8 houtHi hu'10 hu11 hu'12
  refine ⟨t, n + 1 + k, i, by omega, (hst.trans hj).trans hstU, by rw [htpc, hu'1], hi_spec.1, hi_spec.2, hdig, ?_, ?_⟩
  · intro reg hreg
    rw [hpt reg hreg, hreg', hpu reg (fun h => hreg (wsClob_sub reg h))]
  · intro a ha
    rw [hmt a ha, hm']
