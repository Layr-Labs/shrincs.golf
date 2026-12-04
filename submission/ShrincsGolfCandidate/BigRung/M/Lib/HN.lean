/-
M.Lib.HN (MLIB). The 128-bit / digest hash wrapper HN (CONTRACTS.md 5, leaves; 4 instructions, link t6,
one HASH site), shared by the three images. Code:

    +0 li t0, 0      +4 li a2, NB+8      +8 ecall (HASH a0, a1 -> NB+8)      +12 jalr zero, 0(t6)

Contract (`contract`): from `a1 = 64 (n+1)` (`n = blocks s - 1`; the images use 64, 128, 384, 448), `a0`
8-aligned with its `a1` bytes in memory, an even return address: 4 steps, `3 + 130 (n+1)` cycles, ONE
oracle input `query s` (the `a1` bytes at `a0`, `queryOfWords n`), and `Post`: NB[8..39] = the answer
(`Post.node : read128 t NB+8 = T128(answer)`), nothing else written, registers preserved except
t0 (= 0) and a2 (= NB+8).
-/
import ShrincsGolfCandidate.BigRung.M.Lib.Block

namespace ShrincsGolfCandidate.BigRung.M.Lib.HN

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Base
open ShrincsGolfCandidate.BigRung.Rv (Reaches Routine RegsPreserved Frame Region NB writeHash_getMem
  read128 t128 t128_words)

/-- The path equations of one instance of HN (generated per image). -/
structure Blocks (image : Image) where
  entry : Word
  /-- `li t0, 0; li a2, NB+8`, stopping at the HASH `ecall`. -/
  pre : ∀ s : MachineState, s.pc = entry → ∃ t, Steps image s 2 2 t ∧
    fetch image t = some (.base .ECALL) ∧ t.pc = entry + 8 ∧ t.getReg .x5 = 0 ∧ t.getReg .x12 = 0xc8 ∧
    (∀ r, r ≠ .x5 → r ≠ .x12 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  ret : ∀ s : MachineState, s.pc = entry + 12 → fetch image s = some (.base (.JALR .x0 .x31 0))
  pc12 : entry + 8 + 4 = entry + 12

/-- Blocks of the input, minus one (`a1 = 64 (n + 1)`). -/
def blocks (s : MachineState) : ℕ := (s.getReg .x11).toNat / 64 - 1

/-- The oracle input of HN: the `a1` bytes at `a0`. -/
def query (s : MachineState) : Query := queryOfWords (blocks s) (s.readWords (s.getReg .x10) (8 * (blocks s + 1)))

/-- What HN leaves, for the answer `a`: the four doublewords at NB+8. -/
structure Post (a : BitVec 256) (s t : MachineState) : Prop where
  w0 : t.getMem 0xc8 = a.extractLsb' 0 64
  w1 : t.getMem 0xd0 = a.extractLsb' 64 64
  w2 : t.getMem 0xd8 = a.extractLsb' 128 64
  w3 : t.getMem 0xe0 = a.extractLsb' 192 64
  frame : Frame s t (NB.sub 8 32)
  regs : RegsPreserved s t [.x5, .x12]
  t0 : t.getReg .x5 = 0
  a2 : t.getReg .x12 = 0xc8

/-- The node after HN is `T128` of the answer. -/
theorem Post.node {a : BitVec 256} {s t : MachineState} (h : Post a s t) : read128 t 0xc8 = t128 a := by
  rw [← t128_words]
  simp only [read128]
  rw [show (0xc8 : Word) + 8 = 0xd0 from rfl, h.w0, h.w1]

/-- Preconditions: `a1` a positive multiple of 64, `a0` 8-aligned with its `a1` bytes in memory, an even
return address. -/
structure Pre (s : MachineState) : Prop where
  a1_pos : 64 ≤ (s.getReg .x11).toNat
  a1_mul : (s.getReg .x11).toNat % 64 = 0
  a0_align : (s.getReg .x10).toNat % 8 = 0
  a0_range : (s.getReg .x10).toNat + (s.getReg .x11).toNat ≤ MEMORY_BYTES
  link : (s.getReg .x31).toNat % 2 = 0

/-- **HN**: 4 instructions, `3 + 130 (n + 1)` cycles, one oracle input `query s` of `n + 1` blocks. -/
theorem contract {image : Image} (B : Blocks image) (H : Hash) :
    Routine H image B.entry .x31 Pre (fun _ => 4) (fun s => 3 + 130 * (blocks s + 1))
      (fun s => [query s]) (fun s t => Post (H (query s)) s t) := by
  intro s hpc hp
  obtain ⟨s₁, hst₁, hf, hpc₁, h5, h12, hreg₁, hmem₁⟩ := B.pre s hpc
  have h10 : s₁.getReg .x10 = s.getReg .x10 := hreg₁ .x10 (by decide) (by decide)
  have h11 : s₁.getReg .x11 = s.getReg .x11 := hreg₁ .x11 (by decide) (by decide)
  have hlt := (s.getReg .x11).isLt
  have ha1 : s.getReg .x11 = BitVec.ofNat 64 (64 * (blocks s + 1)) := by
    apply BitVec.eq_of_toNat_eq
    have := hp.a1_pos; have := hp.a1_mul
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [blocks]; omega)]
    simp only [blocks]; omega
  have hv : hashArgumentsValid s₁ = true := by
    have e1 := hp.a0_range; have e2 := hp.a1_pos; have e3 := hp.a1_mul
    simp only [hashArgumentsValid, h10, h11, h12, hp.a0_align, rangeValid, MEMORY_BYTES] at e1 ⊢
    simp; omega
  have hq : hashInput s₁ = query s := by
    rw [hashInput_eq_words s₁ (blocks s) (by rw [h11, ha1]) (by simp only [blocks]; omega)
      (by rw [h10]; exact hp.a0_align), h10]
    simp only [query]
    congr 1
    exact ShrincsGolfCandidate.BigRung.Rv.readWords_congr _ _ (fun j _ => hmem₁ _)
  have r₁ := Reaches.of_steps (H := H) hst₁
  have r₂ := Reaches.hash (H := H) hf h5 hv
  set s₂ := writeHash s₁ (H (hashInput s₁)) with hs₂
  have hpc₂ : s₂.pc = B.entry + 12 := by
    rw [hs₂, ShrincsGolfCandidate.BigRung.Rv.writeHash_pc, hpc₁, B.pc12]
  have r₄ := Reaches.of_steps (H := H) (ShrincsGolfCandidate.BigRung.Rv.Steps.ret (B.ret s₂ hpc₂))
  refine ⟨_, ((r₁.trans r₂).trans r₄) |>.of_eq rfl ?_ ?_, ?_, ?_⟩
  · simp [hq, Query.blocks, query, queryOfWords, ORACLE_QUERY_RISCV_CYCLES]; ring
  · simp [hq]
  · show (s₂.getReg .x31 &&& ~~~1#64) = _
    rw [hs₂, ShrincsGolfCandidate.BigRung.Rv.writeHash_getReg, hreg₁ .x31 (by decide) (by decide)]
    exact ShrincsGolfCandidate.BigRung.Rv.and_not_one_of_even hp.link
  · have hw : ∀ j < 4, s₂.getMem (0xc8 + BitVec.ofNat 64 (8 * j)) =
        (H (query s)).extractLsb' (64 * j) 64 := by
      intro j hj
      rw [← h12, hs₂, writeHash_getMem _ _ j hj, hq]
    have hfr := ShrincsGolfCandidate.BigRung.Rv.writeHash_frame s₁ (H (hashInput s₁))
      (by rw [h12]; decide)
    rw [h12] at hfr
    have hreg : ∀ r, (s₂.setPC (s₂.getReg .x31 &&& ~~~1#64)).getReg r = s₁.getReg r := by
      intro r
      rw [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, hs₂,
        ShrincsGolfCandidate.BigRung.Rv.writeHash_getReg]
    have hmem : ∀ a, (s₂.setPC (s₂.getReg .x31 &&& ~~~1#64)).getMem a = s₂.getMem a := fun a => rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmem]; simpa using hw 0 (by decide)
    · rw [hmem]; simpa using hw 1 (by decide)
    · rw [hmem]; simpa using hw 2 (by decide)
    · rw [hmem]; simpa using hw 3 (by decide)
    · intro a ha
      rw [hmem, hfr a ha, hmem₁]
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [hreg r, hreg₁ r hr.1 hr.2]
    · rw [hreg, h5]
    · rw [hreg, h12]

end ShrincsGolfCandidate.BigRung.M.Lib.HN

#print axioms ShrincsGolfCandidate.BigRung.M.Lib.HN.contract
