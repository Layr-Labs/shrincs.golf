import ShrincsGolfCandidate.Match.Machine.WotsDpMath
import ShrincsGolfCandidate.Match.Machine.NibbleTail

/-! # Lane W: `build_dp0_only` -/

namespace ShrincsGolfCandidate.S2769.Machine.WDp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.NibbleTail

set_option maxRecDepth 8000

private def dpI : List (BitVec 32) := CODE_build_dp0_only.take 7
private def dpH : List (BitVec 32) := (CODE_build_dp0_only.drop 7).take 5
private def dp0 : List (BitVec 32) := (CODE_build_dp0_only.drop 12).take 5
private def dpS : List (BitVec 32) := (CODE_build_dp0_only.drop 17).take 4
private def dpK : List (BitVec 32) := (CODE_build_dp0_only.drop 21).take 3

shrincs_block dpIs := symRun {} dpI 0x1000#64 30
shrincs_block dpHs := symRun {} dpH 0x1000#64 30
shrincs_block dp0s := symRun {} dp0 0x1000#64 30
shrincs_block dpSs := symRun {} dpS 0x1000#64 30
shrincs_block dpKs := symRun {} dpK 0x1000#64 30
private theorem dpIi : allPcIndep dpI = true := rfl
private theorem dpHi : allPcIndep dpH = true := rfl
private theorem dp0i : allPcIndep dp0 = true := rfl
private theorem dpSi : allPcIndep dpS = true := rfl
private theorem dpKi : allPcIndep dpK = true := rfl

/-- Word `y` of row `i`; the entries start at word 64. -/
def cell (tbl i y : Nat) : Nat := tbl + 8192 * i + 8 * y

/-- Number of entries written in row `k`. -/
def rowN (w k : Nat) : Nat := k * (w - 1) + 1

section
variable {image : Image} {Pc : Word → Prop} {b : Word} (hc : CodeAt image b CODE_build_dp0_only)
  (hPc : ∀ i < CODE_build_dp0_only.length, Pc (b + BitVec.ofNat 64 (4 * i))) (s : MachineState)
include hc hPc


theorem elem0 (hpc : s.pc = b + BitVec.ofNat 64 (4 * 12)) {P Q R : Nat} (h28 : s.getReg .x17 = BitVec.ofNat 64 P) (h30 : s.getReg .x30 = BitVec.ofNat 64 Q)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 R) (hP : P % 8 = 0 ∧ P + 32 ≤ VM_LO) (hQ : Q % 8 = 0 ∧ Q + 32 ≤ VM_LO)
    (hR : R % 8 = 0 ∧ R + 32 ≤ VM_LO) : let v := s.getReg .x7 + s.getMem (BitVec.ofNat 64 (P + 0)) - s.getMem (BitVec.ofNat 64 (Q + 0))
    ∃ t, PSteps image Pc s 5 5 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 17) ∧ t.getReg .x7 = v ∧ RegsPreserved [.x5, .x6, .x7] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (R + 0) then v else s.getMem a := by
  intro v
  have e1 : s.getReg .x17 + 0#64 = BitVec.ofNat 64 (P + 0) := by rw [h28]; exact ofNat_add P 0
  have e2 : s.getReg .x30 + 0#64 = BitVec.ofNat 64 (Q + 0) := by rw [h30]; exact ofNat_add Q 0
  have e3 : s.getReg .x10 + 0#64 = BitVec.ofNat 64 (R + 0) := by rw [h10]; exact ofNat_add R 0
  have f1 : s.getReg .x17 = BitVec.ofNat 64 (P + 0) := h28
  have f2 : s.getReg .x30 = BitVec.ofNat 64 (Q + 0) := h30
  have h := symRun_psteps_reloc dp0s dp0i (CodeAt.sub hc 12 5 (by decide)) (NibbleTail.hP_sub (k := 12) (m := 5) hPc (by decide)) s hpc (by
    simp only [Result.obligsSafe, dp0s.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, e1, e2, e3]
    unfold VM_LO at hP hQ hR
    exact ⟨safeAccessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega)),
           safeAccessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega)),
           safeAccessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))⟩)
  refine ⟨_, h, bv_reloc_off b _ _ _ (by simp [dp0s.res, E.eval]), ?_, SymState.regsPreserved rfl s _, fun a => ?_⟩
  · simp only [SymState.toState_getReg, dp0s.res, RegFile.get, E.eval, BinOp.eval, f1, f2]; rfl
  · simp only [SymState.toState_getMem, dp0s.res, memEval, Addr.eval, E.eval, BinOp.eval, f1, f2, e3]; rfl

theorem dpI_run (hpc : s.pc = b) {tbl w : Nat} (h8 : tbl % 8 = 0) (ht : tbl ≤ 0x28000) (hw0 : 0 < w) (hw : w ≤ 54)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 tbl) (h12 : s.getReg .x12 = BitVec.ofNat 64 w) :
    ∃ t, PSteps image Pc s 7 7 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 7) ∧ t.getReg .x14 = BitVec.ofNat 64 (8 * (w - 1)) ∧
      t.getReg .x15 = BitVec.ofNat 64 (8 * w) ∧ t.getReg .x16 = 1#64 ∧ t.getReg .x17 = BitVec.ofNat 64 (cell tbl 0 64) ∧
      RegsPreserved leafClob s t ∧ t.getReg .x11 = s.getReg .x11 ∧ t.getReg .x12 = 8192#64 ∧ t.getReg .x13 = 8#64 ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (cell tbl 0 64) then 1#64 else s.getMem a := by
  have e : s.getReg .x10 + 512#64 = BitVec.ofNat 64 (cell tbl 0 64) := by rw [h10]; exact ofNat_add tbl 512
  have h := symRun_psteps_reloc dpIs dpIi (by have h := CodeAt.sub hc 0 7 (by decide); rwa [show b + BitVec.ofNat 64 (4 * 0) = b from BitVec.add_zero b] at h) (fun i hi => hPc i (by simp [dpI] at hi; omega)) s hpc (by
    simp only [Result.obligsSafe, dpIs.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, e]
    exact safeAccessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by unfold cell; omega)]; unfold cell MEMORY_BYTES; omega) (by rw [bv_ofNat_toNat_of_lt (by unfold cell; omega)]; unfold cell; omega) (Or.inl (by rw [bv_ofNat_toNat_of_lt (by unfold cell; omega)]; unfold cell VM_LO; omega)))
  have hs : BitVec.ofNat 64 w <<< 3 = BitVec.ofNat 64 (8 * w) :=
    (bv_shl_ofNat_eq w 3 (by decide) (by omega)).trans (congrArg (BitVec.ofNat 64) (by omega))
  refine ⟨_, h, bv_reloc_eq b _ _ rfl, ?_, ?_, rfl, e, SymState.regsPreserved rfl s _, rfl, rfl, rfl, fun a => ?_⟩
  · simp only [SymState.toState_getReg, dpIs.res, RegFile.get, E.eval, BinOp.eval, h12]
    change (BitVec.ofNat 64 w <<< 3) + 0xfffffffffffffff8#64 = _
    rw [hs]
    change BitVec.ofNat 64 (8 * w) + 0xfffffffffffffff8#64 = _
    rw [sub_imm _ 8#64 0xfffffffffffffff8#64 (by decide)]
    exact (bv_ofNat_sub (by omega : 8 ≤ 8 * w) (by omega)).trans (congrArg (BitVec.ofNat 64) (by omega))
  · simpa only [SymState.toState_getReg, dpIs.res, RegFile.get, E.eval, BinOp.eval, h12, show (3#64 : Word).toNat % 64 = 3 from rfl] using hs
  · simp only [SymState.toState_getMem, dpIs.res, memEval, Addr.eval, E.eval, e]

theorem dpHead (hpc : s.pc = b + BitVec.ofNat 64 (4 * 7)) {tbl w k : Nat} (ht : tbl ≤ 0x28000) (hw : w ≤ 54) (hk : k ≤ 10)
    (h12 : s.getReg .x12 = 8192#64) (h13 : s.getReg .x13 = BitVec.ofNat 64 (8 * rowN w k)) (h14 : s.getReg .x14 = BitVec.ofNat 64 (8 * (w - 1)))
    (h15 : s.getReg .x15 = BitVec.ofNat 64 (8 * w)) (h17 : s.getReg .x17 = BitVec.ofNat 64 (cell tbl k 64)) :
    ∃ t, PSteps image Pc s 5 5 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 12) ∧ t.getReg .x17 = BitVec.ofNat 64 (cell tbl k 64) ∧
      t.getReg .x30 = BitVec.ofNat 64 (cell tbl k (64 - w)) ∧ t.getReg .x10 = BitVec.ofNat 64 (cell tbl (k + 1) 64) ∧ t.getReg .x7 = 0#64 ∧
      t.getReg .x31 = BitVec.ofNat 64 (cell tbl k (64 + rowN w (k + 1))) ∧
      t.getReg .x13 = BitVec.ofNat 64 (8 * rowN w (k + 1)) ∧ RegsPreserved [.x7, .x10, .x13, .x29, .x30, .x31] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_psteps_reloc dpHs dpHi (CodeAt.sub hc 7 5 (by decide)) (NibbleTail.hP_sub (k := 7) (m := 5) hPc (by decide)) s hpc (by simp [Result.obligsSafe, dpHs.res, Oblig.allSafe])
  have width : 8 * rowN w k + 8 * (w - 1) = 8 * rowN w (k + 1) := by unfold rowN; ring
  have next : s.getReg .x17 + s.getReg .x12 = BitVec.ofNat 64 (cell tbl (k + 1) 64) := by
    rw [h17,h12,show (8192#64 : Word) = BitVec.ofNat 64 8192 from rfl,ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by unfold cell; omega)
  refine ⟨_, h, bv_reloc_off b _ _ _ (by simp [dpHs.res, E.eval]), h17, ?_, next, rfl, ?_, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [SymState.toState_getReg, dpHs.res, RegFile.get, E.eval, BinOp.eval, h17, h15]
    rw [bv_ofNat_sub (by unfold cell; omega) (by unfold cell; omega)]
    exact congrArg (BitVec.ofNat 64) (by unfold cell; omega)
  · simp only [SymState.toState_getReg, dpHs.res, RegFile.get, E.eval, BinOp.eval, h17, h13, h14]
    rw [ofNat_add, width, ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by unfold cell; omega)
  · simp only [SymState.toState_getReg, dpHs.res, RegFile.get, E.eval, BinOp.eval, h13, h14, ofNat_add, width]

theorem dpS_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 17)) : ∃ t, PSteps image Pc s 4 4 t ∧
    t.pc = (if (s.getReg .x17 + 8#64).ult (s.getReg .x31) = true then b + BitVec.ofNat 64 (4 * 12) else b + BitVec.ofNat 64 (4 * 21)) ∧
    t.getReg .x10 = s.getReg .x10 + 8#64 ∧ t.getReg .x17 = s.getReg .x17 + 8#64 ∧ t.getReg .x30 = s.getReg .x30 + 8#64 ∧
    RegsPreserved [.x10, .x17, .x30] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_psteps_reloc dpSs dpSi (CodeAt.sub hc 17 4 (by decide)) (NibbleTail.hP_sub (k := 17) (m := 4) hPc (by decide)) s hpc (by simp [Result.obligsSafe, dpSs.res, Oblig.allSafe])
  exact ⟨_, h, br_pc (x := 4076#64) (y := 4112#64) rfl (by decide) (by decide), rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem dpK_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 21)) : ∃ t, PSteps image Pc s 3 3 t ∧
    t.pc = (if (!(s.getReg .x11).ult (s.getReg .x16 + 1#64)) = true then b + BitVec.ofNat 64 (4 * 7) else b + BitVec.ofNat 64 (4 * 24)) ∧
    t.getReg .x17 = s.getReg .x10 - s.getReg .x13 ∧ t.getReg .x16 = s.getReg .x16 + 1#64 ∧ RegsPreserved [.x16, .x17] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_psteps_reloc dpKs dpKi (CodeAt.sub hc 21 3 (by decide)) (NibbleTail.hP_sub (k := 21) (m := 3) hPc (by decide)) s hpc (by simp [Result.obligsSafe, dpKs.res, Oblig.allSafe])
  exact ⟨_, h, br_pc (x := 4040#64) (y := 4108#64) rfl (by decide) (by decide), rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
end

end ShrincsGolfCandidate.S2769.Machine.WDp
