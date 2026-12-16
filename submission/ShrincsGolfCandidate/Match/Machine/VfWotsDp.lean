import ShrincsGolfCandidate.Match.Machine.WotsDp
import ShrincsGolfCandidate.Match.Machine.DataBoot
import ShrincsGolfCandidate.Match.Machine.VmSafe
import ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs

/-! # Compact native Verify WOTS DP & unrank proofs (`VfWotsDp.lean`) -/

namespace ShrincsGolfCandidate.S2769.Machine.WDp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs
open ShrincsGolfCandidate.S2769.Machine.VmSafe

set_option maxRecDepth 8000

private theorem hP_sub {P : Word → Prop} {b : Word} {n k m : Nat}
    (hP : ∀ i < n, P (b + BitVec.ofNat 64 (4 * i))) (hkm : k + m ≤ n) :
    ∀ j < m, P ((b + BitVec.ofNat 64 (4 * k)) + BitVec.ofNat 64 (4 * j)) := fun j hj => by
  have heq : (b + BitVec.ofNat 64 (4 * k)) + BitVec.ofNat 64 (4 * j) = b + BitVec.ofNat 64 (4 * (k + j)) := by
    rw [BitVec.add_assoc, bv_ofNat_add]; congr 2; omega
  rw [heq]; exact hP (k + j) (by omega)

/-! ### VerifyV (24w `CODE_build_dp0_onlyV` from R2) -/

namespace V
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.NibbleTail
private def dpI : List (BitVec 32) := CODE_build_dp0_onlyV.take 6
private def dpH : List (BitVec 32) := (CODE_build_dp0_onlyV.drop 6).take 5
private def dp0 : List (BitVec 32) := (CODE_build_dp0_onlyV.drop 11).take 5
private def dpS : List (BitVec 32) := (CODE_build_dp0_onlyV.drop 16).take 4
private def dpK : List (BitVec 32) := (CODE_build_dp0_onlyV.drop 20).take 3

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

/-- Number of entries written in row `k`. -/
def rowN (w k : Nat) : Nat := k * (w - 1) + 1

section
variable {image : Image} {Pc : Word → Prop} {b : Word} (hc : CodeAt image b CODE_build_dp0_onlyV)
  (hPc : ∀ i < CODE_build_dp0_onlyV.length, Pc (b + BitVec.ofNat 64 (4 * i))) (s : MachineState)
include hc hPc


theorem elem0 (hpc : s.pc = b + BitVec.ofNat 64 (4 * 11)) {P Q R : Nat} (h28 : s.getReg .x17 = BitVec.ofNat 64 P) (h30 : s.getReg .x30 = BitVec.ofNat 64 Q)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 R) (hP : P % 8 = 0 ∧ P + 32 ≤ VM_LO) (hQ : Q % 8 = 0 ∧ Q + 32 ≤ VM_LO)
    (hR : R % 8 = 0 ∧ R + 32 ≤ VM_LO) : let v := s.getReg .x7 + s.getMem (BitVec.ofNat 64 (P + 0)) - s.getMem (BitVec.ofNat 64 (Q + 0))
    ∃ t, PSteps image Pc s 5 5 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 16) ∧ t.getReg .x7 = v ∧ RegsPreserved [.x5, .x6, .x7] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (R + 0) then v else s.getMem a := by
  intro v
  have e1 : s.getReg .x17 + 0#64 = BitVec.ofNat 64 (P + 0) := by rw [h28]; exact ofNat_add P 0
  have e2 : s.getReg .x30 + 0#64 = BitVec.ofNat 64 (Q + 0) := by rw [h30]; exact ofNat_add Q 0
  have e3 : s.getReg .x10 + 0#64 = BitVec.ofNat 64 (R + 0) := by rw [h10]; exact ofNat_add R 0
  have f1 : s.getReg .x17 = BitVec.ofNat 64 (P + 0) := h28
  have f2 : s.getReg .x30 = BitVec.ofNat 64 (Q + 0) := h30
  have h := symRun_psteps_reloc dp0s dp0i (CodeAt.sub hc 11 5 (by decide)) (NibbleTail.hP_sub (k := 11) (m := 5) hPc (by decide)) s hpc (by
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
    ∃ t, PSteps image Pc s 6 6 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 6) ∧ t.getReg .x14 = BitVec.ofNat 64 (8 * (w - 1)) ∧
      t.getReg .x15 = BitVec.ofNat 64 (8 * w) ∧ t.getReg .x16 = 1#64 ∧ t.getReg .x17 = BitVec.ofNat 64 (cell tbl 0 64) ∧
      RegsPreserved leafClob s t ∧ t.getReg .x11 = s.getReg .x11 ∧ t.getReg .x13 = 8#64 ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (cell tbl 0 64) then 1#64 else s.getMem a := by
  have e : s.getReg .x10 + 512#64 = BitVec.ofNat 64 (cell tbl 0 64) := by rw [h10]; exact ofNat_add tbl 512
  have h := symRun_psteps_reloc dpIs dpIi (by have h := CodeAt.sub hc 0 6 (by decide); rwa [show b + BitVec.ofNat 64 (4 * 0) = b from BitVec.add_zero b] at h) (fun i hi => hPc i (by simp [dpI] at hi; omega)) s hpc (by
    simp only [Result.obligsSafe, dpIs.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, e]
    exact safeAccessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by unfold cell; omega)]; unfold cell MEMORY_BYTES; omega) (by rw [bv_ofNat_toNat_of_lt (by unfold cell; omega)]; unfold cell; omega) (Or.inl (by rw [bv_ofNat_toNat_of_lt (by unfold cell; omega)]; unfold cell VM_LO; omega)))
  have hs : BitVec.ofNat 64 w <<< 3 = BitVec.ofNat 64 (8 * w) :=
    (bv_shl_ofNat_eq w 3 (by decide) (by omega)).trans (congrArg (BitVec.ofNat 64) (by omega))
  refine ⟨_, h, bv_reloc_eq b _ _ rfl, ?_, ?_, rfl, e, SymState.regsPreserved rfl s _, rfl, rfl, fun a => ?_⟩
  · simp only [SymState.toState_getReg, dpIs.res, RegFile.get, E.eval, BinOp.eval, h12]
    change (BitVec.ofNat 64 w <<< 3) + 0xfffffffffffffff8#64 = _
    rw [hs]
    change BitVec.ofNat 64 (8 * w) + 0xfffffffffffffff8#64 = _
    rw [sub_imm _ 8#64 0xfffffffffffffff8#64 (by decide)]
    exact (bv_ofNat_sub (by omega : 8 ≤ 8 * w) (by omega)).trans (congrArg (BitVec.ofNat 64) (by omega))
  · simpa only [SymState.toState_getReg, dpIs.res, RegFile.get, E.eval, BinOp.eval, h12, show (3#64 : Word).toNat % 64 = 3 from rfl] using hs
  · simp only [SymState.toState_getMem, dpIs.res, memEval, Addr.eval, E.eval, e]

theorem dpHead (hpc : s.pc = b + BitVec.ofNat 64 (4 * 6)) {tbl w k : Nat} (ht : tbl ≤ 0x28000) (hw : w ≤ 54) (hk : k ≤ 10)
    (hx2 : s.getReg .x2 = 8192#64) (h13 : s.getReg .x13 = BitVec.ofNat 64 (8 * rowN w k)) (h14 : s.getReg .x14 = BitVec.ofNat 64 (8 * (w - 1)))
    (h15 : s.getReg .x15 = BitVec.ofNat 64 (8 * w)) (h17 : s.getReg .x17 = BitVec.ofNat 64 (cell tbl k 64)) :
    ∃ t, PSteps image Pc s 5 5 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 11) ∧ t.getReg .x17 = BitVec.ofNat 64 (cell tbl k 64) ∧
      t.getReg .x30 = BitVec.ofNat 64 (cell tbl k (64 - w)) ∧ t.getReg .x10 = BitVec.ofNat 64 (cell tbl (k + 1) 64) ∧ t.getReg .x7 = 0#64 ∧
      t.getReg .x31 = BitVec.ofNat 64 (cell tbl k (64 + rowN w (k + 1))) ∧
      t.getReg .x13 = BitVec.ofNat 64 (8 * rowN w (k + 1)) ∧ RegsPreserved [.x7, .x10, .x13, .x29, .x30, .x31] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_psteps_reloc dpHs dpHi (CodeAt.sub hc 6 5 (by decide)) (NibbleTail.hP_sub (k := 6) (m := 5) hPc (by decide)) s hpc (by simp [Result.obligsSafe, dpHs.res, Oblig.allSafe])
  have width : 8 * rowN w k + 8 * (w - 1) = 8 * rowN w (k + 1) := by unfold rowN; ring
  have next : s.getReg .x17 + s.getReg .x2 = BitVec.ofNat 64 (cell tbl (k + 1) 64) := by
    rw [h17,hx2,show (8192#64 : Word) = BitVec.ofNat 64 8192 from rfl,ofNat_add]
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

theorem dpS_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 16)) : ∃ t, PSteps image Pc s 4 4 t ∧
    t.pc = (if (s.getReg .x17 + 8#64).ult (s.getReg .x31) = true then b + BitVec.ofNat 64 (4 * 11) else b + BitVec.ofNat 64 (4 * 20)) ∧
    t.getReg .x10 = s.getReg .x10 + 8#64 ∧ t.getReg .x17 = s.getReg .x17 + 8#64 ∧ t.getReg .x30 = s.getReg .x30 + 8#64 ∧
    RegsPreserved [.x10, .x17, .x30] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_psteps_reloc dpSs dpSi (CodeAt.sub hc 16 4 (by decide)) (NibbleTail.hP_sub (k := 16) (m := 4) hPc (by decide)) s hpc (by simp [Result.obligsSafe, dpSs.res, Oblig.allSafe])
  exact ⟨_, h, br_pc (x := 4076#64) (y := 4112#64) rfl (by decide) (by decide), rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem dpK_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 20)) : ∃ t, PSteps image Pc s 3 3 t ∧
    t.pc = (if (!(s.getReg .x11).ult (s.getReg .x16 + 1#64)) = true then b + BitVec.ofNat 64 (4 * 6) else b + BitVec.ofNat 64 (4 * 23)) ∧
    t.getReg .x17 = s.getReg .x10 - s.getReg .x13 ∧ t.getReg .x16 = s.getReg .x16 + 1#64 ∧ RegsPreserved [.x16, .x17] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_psteps_reloc dpKs dpKi (CodeAt.sub hc 20 3 (by decide)) (NibbleTail.hP_sub (k := 20) (m := 3) hPc (by decide)) s hpc (by simp [Result.obligsSafe, dpKs.res, Oblig.allSafe])
  exact ⟨_, h, br_pc (x := 4040#64) (y := 4108#64) rfl (by decide) (by decide), rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
end

end V


/-! ### VerifyV (25w `CODE_build_dp0_onlyV` rows loop from `fusion`) -/

namespace V
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.NibbleTail
def Filled (tbl w N k n : Nat) (s : MachineState) : Prop := ∀ i ≤ 11, ∀ y < 64 + N,
  s.getMem (BitVec.ofNat 64 (cell tbl i y)) = if 64 ≤ y ∧ (i ≤ k ∨ i = k + 1 ∧ y < 64 + n) then BitVec.ofNat 64 (cntW w i (y - 64)) else 0#64

/-- The running sum before entry `n`. -/
def run (w k n : Nat) : Nat := if n = 0 then 0 else cntW w (k + 1) (n - 1)

theorem run_step {w : Nat} (hw : 0 < w) (k n : Nat) : BitVec.ofNat 64 (run w k n) + BitVec.ofNat 64 (cntW w k n) -
    (if w ≤ n then BitVec.ofNat 64 (cntW w k (n - w)) else 0#64) = BitVec.ofNat 64 (cntW w (k + 1) n) := by
  have h : run w k n + cntW w k n = cntW w (k + 1) n + if w ≤ n then cntW w k (n - w) else 0 := by
    rcases n with _ | n
    · rw [run, if_pos rfl, if_neg (by omega), cnt_first hw, Nat.zero_add, Nat.add_zero]
    · rw [cnt_step, run, if_neg (by omega)]; rfl
  rw [ofNat_add, h, show (if w ≤ n then BitVec.ofNat 64 (cntW w k (n - w)) else 0#64) = BitVec.ofNat 64 (if w ≤ n then cntW w k (n - w) else 0) by split_ifs <;> rfl,
    ← ofNat_add, BitVec.add_sub_cancel]

/-- What one entry does to the table. -/
theorem fill_step {tbl w N k n : Nat} (ht : tbl ≤ 0x28000) (hw0 : 0 < w) (hw : w ≤ 54) (hN : N ≤ 584) (hk : k ≤ 10) (hn : n < N) {s t : MachineState}
    (hf : Filled tbl w N k n s) {v : Word} (hv : v = BitVec.ofNat 64 (run w k n) + s.getMem (BitVec.ofNat 64 (cell tbl k (64 + n))) - s.getMem (BitVec.ofNat 64 (cell tbl k (64 + n - w))))
    (hm : ∀ a, t.getMem a = if a = BitVec.ofNat 64 (cell tbl (k + 1) (64 + n)) then v else s.getMem a) :
    v = BitVec.ofNat 64 (run w k (n + 1)) ∧ Filled tbl w N k (n + 1) t ∧ MemEqOutside [(tbl, tbl + 0x18000)] s t := by
  have hv' : v = BitVec.ofNat 64 (cntW w (k + 1) n) := by
    rw [hv, hf k (by omega) _ (by omega), hf k (by omega) _ (by omega), if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left, ← run_step hw0]
    congr 1
    by_cases h : w ≤ n
    · rw [if_pos h, if_pos ⟨by omega, by omega⟩, show 64 + n - w - 64 = n - w by omega]
    · rw [if_neg h, if_neg (by omega)]
  refine ⟨hv', fun i hi y hy => ?_, fun a ha => ?_⟩
  · rw [hm]
    by_cases e : i = k + 1 ∧ y = 64 + n
    · obtain ⟨rfl, rfl⟩ := e
      rw [if_pos rfl, if_pos ⟨by omega, by omega⟩, hv', Nat.add_sub_cancel_left]
    · rw [if_neg (ofNat_ne (by unfold cell; omega) (by unfold cell; omega) (by unfold cell; omega)), hf i hi y hy]
      exact if_congr (by omega) rfl rfl
  · rw [hm, if_neg]
    rintro rfl
    have := ha _ List.mem_cons_self
    rw [bv_ofNat_toNat_of_lt (by unfold cell; omega)] at this
    unfold cell at this; simp only at this; omega

def sumClob : List Reg := [.x5, .x6, .x7, .x10, .x17, .x30]

section
variable {image : Image} {P : Word → Prop} {b : Word} (hc : CodeAt image b CODE_build_dp0_onlyV)
  (hP : ∀ i < CODE_build_dp0_onlyV.length, P (b + BitVec.ofNat 64 (4 * i)))
  {tbl w N k : Nat} (h8 : tbl % 8 = 0) (ht : tbl ≤ 0x28000) (hw0 : 0 < w) (hw : w ≤ 54)
  (hN : N ≤ 584) (hk : k ≤ 10)
include hc hP h8 ht hw0 hw hN hk

/-- The sliding window advances by one entry. -/
theorem cell_run {M : Nat} (hMN : M ≤ N) (n : Nat) (hn : n + 1 ≤ M) (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 11)) (hf : Filled tbl w N k n s)
    (h7 : s.getReg .x7 = BitVec.ofNat 64 (run w k n)) (h28 : s.getReg .x17 = BitVec.ofNat 64 (cell tbl k (64 + n)))
    (h30 : s.getReg .x30 = BitVec.ofNat 64 (cell tbl k (64 + n - w))) (h10 : s.getReg .x10 = BitVec.ofNat 64 (cell tbl (k + 1) (64 + n)))
    (h31 : s.getReg .x31 = BitVec.ofNat 64 (cell tbl k (64 + M))) :
    ∃ t, PSteps image P s 9 9 t ∧ t.pc = (if n + 1 < M then b + BitVec.ofNat 64 (4 * 11) else b + BitVec.ofNat 64 (4 * 20)) ∧ Filled tbl w N k (n + 1) t ∧
      t.getReg .x7 = BitVec.ofNat 64 (run w k (n + 1)) ∧ t.getReg .x17 = BitVec.ofNat 64 (cell tbl k (64 + (n + 1))) ∧
      t.getReg .x30 = BitVec.ofNat 64 (cell tbl k (64 + (n + 1) - w)) ∧ t.getReg .x10 = BitVec.ofNat 64 (cell tbl (k + 1) (64 + (n + 1))) ∧
      RegsPreserved sumClob s t ∧ MemEqOutside [(tbl, tbl + 0x18000)] s t := by
  have bP : cell tbl k (64 + n) % 8 = 0 ∧ cell tbl k (64 + n) + 32 ≤ VM_LO := by unfold cell VM_LO; omega
  have bQ : cell tbl k (64 + n - w) % 8 = 0 ∧ cell tbl k (64 + n - w) + 32 ≤ VM_LO := by unfold cell VM_LO; omega
  have bR : cell tbl (k + 1) (64 + n) % 8 = 0 ∧ cell tbl (k + 1) (64 + n) + 32 ≤ VM_LO := by unfold cell VM_LO; omega
  have aP : ∀ j, cell tbl k (64 + n) + 8 * j = cell tbl k (64 + (n + j)) := fun j => by unfold cell; omega
  have aQ : ∀ j, cell tbl k (64 + n - w) + 8 * j = cell tbl k (64 + (n + j) - w) := fun j => by unfold cell; omega
  have aR : ∀ j, cell tbl (k + 1) (64 + n) + 8 * j = cell tbl (k + 1) (64 + (n + j)) := fun j => by unfold cell; omega
  obtain ⟨t0, s0, p0, v0, r0, m0⟩ := elem0 hc hP s hpc h28 h30 h10 bP bQ bR
  rw [aR 0] at m0
  obtain ⟨e0, f0, o0⟩ := fill_step ht hw0 hw hN hk (by omega) hf (by rw [h7, aP 0, aQ 0]; rfl) m0
  obtain ⟨t4, s4, p4, w10, w28, w30, r4, m4⟩ := dpS_run hc hP t0 p0
  rw [r0 .x17 (by decide), h28, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl, ofNat_add, aP 1] at w28 p4
  rw [r0 .x31 (by decide), h31, ofNat_ult (by unfold cell; omega) (by unfold cell; omega)] at p4
  rw [r0 .x30 (by decide), h30, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl, ofNat_add, aQ 1] at w30
  rw [r0 .x10 (by decide), h10, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl, ofNat_add, aR 1] at w10
  refine ⟨t4, s0.trans s4, ?_, fun i hi y hy => (m4 _).trans (f0 i hi y hy), (r4 _ (by decide)).trans (v0.trans e0), w28, w30, w10,
    r0.trans r4 (by decide) (by decide), fun a ha => (m4 a).trans (o0 a ha)⟩
  rw [p4]
  exact if_congr (by rw [decide_eq_true_eq]; unfold cell; omega) rfl rfl

/-- One row: `M = n + (c + 1)` entries. -/
theorem sum_run {M : Nat} (hMN : M ≤ N) : ∀ (c n : Nat) (s : MachineState), n + (c + 1) = M → s.pc = b + BitVec.ofNat 64 (4 * 11) → Filled tbl w N k n s →
    s.getReg .x7 = BitVec.ofNat 64 (run w k n) → s.getReg .x17 = BitVec.ofNat 64 (cell tbl k (64 + n)) →
    s.getReg .x30 = BitVec.ofNat 64 (cell tbl k (64 + n - w)) → s.getReg .x10 = BitVec.ofNat 64 (cell tbl (k + 1) (64 + n)) →
    s.getReg .x31 = BitVec.ofNat 64 (cell tbl k (64 + M)) →
    ∃ t, PSteps image P s (9 * (c + 1)) (9 * (c + 1)) t ∧ t.pc = b + BitVec.ofNat 64 (4 * 20) ∧ Filled tbl w N k M t ∧ t.getReg .x10 = BitVec.ofNat 64 (cell tbl (k + 1) (64 + M)) ∧
      RegsPreserved sumClob s t ∧ MemEqOutside [(tbl, tbl + 0x18000)] s t := by
  intro c
  induction c with
  | zero =>
    intro n s hM hpc hf h7 h28 h30 h10 h31
    obtain ⟨t, s1, p1, f1, -, -, -, g10, r1, m1⟩ := cell_run hc hP h8 ht hw0 hw hN hk hMN n (by omega) s hpc hf h7 h28 h30 h10 h31
    rw [if_neg (by omega)] at p1
    exact ⟨t, s1, p1, (show n + 1 = M by omega) ▸ f1, (show n + 1 = M by omega) ▸ g10, r1, m1⟩
  | succ c ih =>
    intro n s hM hpc hf h7 h28 h30 h10 h31
    obtain ⟨t, s1, p1, f1, g7, g28, g30, g10, r1, m1⟩ := cell_run hc hP h8 ht hw0 hw hN hk hMN n (by omega) s hpc hf h7 h28 h30 h10 h31
    rw [if_pos (by omega)] at p1
    obtain ⟨u, s2, p2, f2, u10, r2, m2⟩ := ih (n + 1) t (by omega) p1 f1 g7 g28 g30 g10 ((r1 _ (by decide)).trans h31)
    exact ⟨u, (s1.trans s2).of_eq (by omega) (by omega), p2, f2, u10, r1.trans r2 (fun _ h => h) (fun _ h => h), m1.trans m2⟩
end

/-- Cycles of the rows `k + 1, ..., k + c`. -/
def rowsCost (w : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | c + 1, k => 8 + 9 * rowN w (k + 1) + rowsCost w c (k + 1)

/-- The row loop. -/
theorem rows_run {image : Image} {P : Word → Prop} {b : Word} (hc : CodeAt image b CODE_build_dp0_onlyV)
    (hP : ∀ i < CODE_build_dp0_onlyV.length, P (b + BitVec.ofNat 64 (4 * i))) {tbl w : Nat} (h8 : tbl % 8 = 0) (ht : tbl ≤ 0x28000) (hw0 : 0 < w)
    (hw : w ≤ 54) : ∀ (c k : Nat) (s : MachineState), k + c = 10 → s.pc = b + BitVec.ofNat 64 (4 * 6) → Filled tbl w (rowN w 11) k 0 s →
    s.getReg .x11 = BitVec.ofNat 64 11 → s.getReg .x2 = 8192#64 → s.getReg .x13 = BitVec.ofNat 64 (8 * rowN w k) → s.getReg .x14 = BitVec.ofNat 64 (8 * (w - 1)) → s.getReg .x15 = BitVec.ofNat 64 (8 * w) →
    s.getReg .x16 = BitVec.ofNat 64 (k + 1) → s.getReg .x17 = BitVec.ofNat 64 (cell tbl k 64) →
    ∃ t n cyc, n ≤ rowsCost w (c + 1) k ∧ cyc ≤ rowsCost w (c + 1) k ∧ PSteps image P s n cyc t ∧ t.pc = b + BitVec.ofNat 64 (4 * 23) ∧
      Filled tbl w (rowN w 11) 11 0 t ∧ RegsPreserved leafClob s t ∧ MemEqOutside [(tbl, tbl + 0x18000)] s t ∧
      t.getReg .x11 = BitVec.ofNat 64 11 := by
  have row : ∀ (k : Nat) (s : MachineState), k ≤ 10 → s.pc = b + BitVec.ofNat 64 (4 * 6) → Filled tbl w (rowN w 11) k 0 s →
      s.getReg .x11 = BitVec.ofNat 64 11 → s.getReg .x2 = 8192#64 → s.getReg .x13 = BitVec.ofNat 64 (8 * rowN w k) → s.getReg .x14 = BitVec.ofNat 64 (8 * (w - 1)) → s.getReg .x15 = BitVec.ofNat 64 (8 * w) →
      s.getReg .x16 = BitVec.ofNat 64 (k + 1) → s.getReg .x17 = BitVec.ofNat 64 (cell tbl k 64) →
      ∃ t n cyc, n ≤ 8 + 9 * rowN w (k + 1) ∧ cyc ≤ 8 + 9 * rowN w (k + 1) ∧ PSteps image P s n cyc t ∧
        t.pc = (if k < 10 then b + BitVec.ofNat 64 (4 * 6) else b + BitVec.ofNat 64 (4 * 23)) ∧ Filled tbl w (rowN w 11) (k + 1) 0 t ∧
        t.getReg .x13 = BitVec.ofNat 64 (8 * rowN w (k + 1)) ∧ t.getReg .x16 = BitVec.ofNat 64 (k + 1 + 1) ∧ t.getReg .x17 = BitVec.ofNat 64 (cell tbl (k + 1) 64) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x13, .x16, .x17, .x28, .x29, .x30, .x31] s t ∧ MemEqOutside [(tbl, tbl + 0x18000)] s t := by
    intro k s hk hpc hf h11 hx2 h13 h14 h15 h16 h17
    obtain ⟨t1, s1, p1, a28, a30, a10, a7, a31, a13, r1, m1⟩ := dpHead hc hP s hpc ht hw hk hx2 h13 h14 h15 h17
    have hle : rowN w (k + 1) ≤ rowN w 11 := by
      unfold rowN
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
    have hb : rowN w 11 ≤ 584 := by unfold rowN; omega
    obtain ⟨t2, s2, p2, f2, x10, r2, m2⟩ := sum_run hc hP h8 ht hw0 hw (N := rowN w 11) hb hk hle ((k + 1) * (w - 1)) 0 t1 (by unfold rowN; omega) p1
      (fun i hi y hy => (m1 _).trans (hf i hi y hy)) a7 a28 a30 a10 a31
    obtain ⟨t3, s3, p3, b17, b16, r3, m3⟩ := dpK_run hc hP t2 p2
    rw [r2 .x16 (by decide), r1 .x16 (by decide), h16, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, ofNat_add] at b16 p3
    rw [r2 .x11 (by decide), r1 .x11 (by decide), h11, ofNat_ult (by omega) (by omega)] at p3
    have next : t3.getReg .x17 = BitVec.ofNat 64 (cell tbl (k + 1) 64) := by
      rw [b17, x10, (r2 .x13 (by decide)).trans a13, bv_ofNat_sub (by unfold cell; omega) (by unfold cell; omega)]
      exact congrArg (BitVec.ofNat 64) (by unfold cell; omega)
    refine ⟨t3, _, _, ?_, ?_, (s1.trans s2).trans s3, ?_, fun i hi y hy => ?_, (r3 .x13 (by decide)).trans ((r2 .x13 (by decide)).trans a13), b16, next,
      (r1.trans r2 (c := [.x5, .x6, .x7, .x10, .x13, .x16, .x17, .x28, .x29, .x30, .x31]) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide),
      fun a ha => (m3 a).trans ((m2 a ha).trans (m1 a))⟩
    · unfold rowN; omega
    · unfold rowN; omega
    · rw [p3]
      exact if_congr (by rw [Bool.not_eq_true', decide_eq_false_iff_not]; omega) rfl rfl
    · rw [m3, f2 i hi y hy]
      by_cases e : i = k + 1 ∧ 64 + rowN w (k + 1) ≤ y
      · -- beyond the largest sum
        obtain ⟨rfl, hy'⟩ := e
        rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩, cnt_zero w (k + 1) _ (by unfold rowN at hy'; omega)]
      · exact if_congr (by omega) rfl rfl
  intro c
  induction c with
  | zero =>
    intro k s hk hpc hf h11 hx2 h13 h14 h15 h16 h17
    obtain ⟨t, n, cyc, hn, hcyc, s1, p1, f1, -, -, -, r1, m1⟩ := row k s (by omega) hpc hf h11 hx2 h13 h14 h15 h16 h17
    obtain rfl : k = 10 := by omega
    exact ⟨t, n, cyc, hn, hcyc, s1, p1, f1, r1.mono (by decide), m1, (r1 _ (by decide)).trans h11⟩
  | succ c ih =>
    intro k s hk hpc hf h11 hx2 h13 h14 h15 h16 h17
    obtain ⟨t, n, cyc, hn, hcyc, s1, p1, f1, g13, g16, g17, r1, m1⟩ := row k s (by omega) hpc hf h11 hx2 h13 h14 h15 h16 h17
    rw [if_pos (by omega)] at p1
    obtain ⟨u, n', cyc', hn', hcyc', s2, p2, f2, r2, m2, x2⟩ := ih (k + 1) t (by omega) p1 f1 ((r1 _ (by decide)).trans h11) ((r1 _ (by decide)).trans hx2) g13
      ((r1 _ (by decide)).trans h14) ((r1 _ (by decide)).trans h15) g16 g17
    refine ⟨u, _, _, ?_, ?_, s1.trans s2, p2, f2, r1.trans r2 (by decide) (fun _ h => h), m1.trans m2, x2⟩ <;> rw [rowsCost] <;> omega

theorem build_run_psteps {image : Image} {P : Word → Prop} {b : Word} (hc : CodeAt image b CODE_build_dp0_onlyV)
    (hP : ∀ i < CODE_build_dp0_onlyV.length, P (b + BitVec.ofNat 64 (4 * i))) (s : MachineState) (hpc : s.pc = b) (l : Nat) (hl : l < 4)
    (hz : ∀ a : Word, dpA l ≤ a.toNat → a.toNat < dpA l + 0x18000 → s.getMem a = 0) (hx2 : s.getReg .x2 = 0x2000#64)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 (dpA l)) (ha1 : s.getReg .x11 = 11#64) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (htW l))
    (D : Nat) (hD : rowsCost (htW l) 11 0 + 7 ≤ D) :
    ∃ t k cyc, k ≤ D ∧ cyc ≤ D ∧ PSteps image P s k cyc t ∧ Ret s t leafClob [(dpA l, dpA l + 0x18000)] ∧ DpInMem t (dpA l) (htW l) (htV l) ∧
      t.getReg .x11 = 11#64 := by
  obtain ⟨fw0, fw, fV, f8, fb⟩ : 0 < htW l ∧ htW l ≤ 54 ∧ htV l < rowN (htW l) 11 ∧ dpA l % 8 = 0 ∧ dpA l ≤ 0x28000 := by
    interval_cases l <;> decide
  generalize dpA l = tbl at *
  generalize htW l = w at *
  generalize htV l = V at *
  obtain ⟨t1, s1, p1, a14, a15, a16, a17, r1, a11, a13, m1⟩ := dpI_run hc hP s hpc f8 fb fw0 fw ha0 ha2
  have hN : rowN w 11 ≤ 584 := by unfold rowN; omega
  have f1 : Filled tbl w (rowN w 11) 0 0 t1 := fun i hi y hy => by
    have hz' := hz (BitVec.ofNat 64 (cell tbl i y))
    rw [bv_ofNat_toNat_of_lt (by unfold cell; omega)] at hz'
    rw [m1]
    by_cases e : i = 0 ∧ y = 64
    · obtain ⟨rfl, rfl⟩ := e
      rw [if_pos rfl, if_pos ⟨by omega, by omega⟩]; rfl
    · rw [if_neg (ofNat_ne (by unfold cell; omega) (by unfold cell; omega) (by unfold cell; omega)), hz' (by unfold cell; omega) (by unfold cell; omega)]
      by_cases e' : 64 ≤ y ∧ (i ≤ 0 ∨ i = 0 + 1 ∧ y < 64 + 0)
      · obtain rfl : i = 0 := by omega
        rw [if_pos e', cntW, if_neg (by omega)]; rfl
      · rw [if_neg e']; rfl
  obtain ⟨t2, n, cyc, hn, hcyc, s2, p2, f2, r2, m2, x2⟩ := rows_run hc hP f8 fb fw0 fw 10 0 t1 (by omega) p1 f1 (a11.trans ha1) ((r1 .x2 (by decide)).trans hx2) (by simpa [rowN] using a13) a14 a15 a16 a17
  simp only [Nat.reduceAdd] at hn hcyc
  have s3 := PSteps.of_ret (P := P) hc 23 rfl t2 p2 (by rw [p2]; exact hP 23 (by decide))
  have R := r1.trans r2 (fun _ h => h) (fun _ h => h)
  refine ⟨_, _, _, ?_, ?_, (s1.trans s2).trans s3, ⟨?_, fun r hr => MachineState.getReg_setPC.trans (R r hr), fun a ha => (m2 a ha).trans ?_⟩, fun k hk x hx => ?_, MachineState.getReg_setPC.trans x2⟩
  · omega
  · omega
  · change t2.getReg .x1 &&& ~~~1#64 = _
    rw [R .x1 (by decide)]
  · rw [m1, if_neg]
    rintro rfl
    have := ha _ List.mem_cons_self
    rw [bv_ofNat_toNat_of_lt (by unfold cell; omega)] at this
    unfold cell at this; simp only at this; omega
  · have h := f2 k hk (64 + x) (by omega)
    rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left] at h
    rw [← h]
    exact congrArg t2.getMem (congrArg (BitVec.ofNat 64) (by unfold cell; omega))

theorem build_run {image : Image} {b : Word} (hc : CodeAt image b CODE_build_dp0_onlyV) (s : MachineState) (hpc : s.pc = b) (l : Nat) (hl : l < 4)
    (hz : ∀ a : Word, dpA l ≤ a.toNat → a.toNat < dpA l + 0x18000 → s.getMem a = 0) (hx2 : s.getReg .x2 = 0x2000#64)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 (dpA l)) (ha1 : s.getReg .x11 = 11#64) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (htW l))
    (D : Nat) (hD : rowsCost (htW l) 11 0 + 7 ≤ D) :
    ∃ t k cyc, k ≤ D ∧ cyc ≤ D ∧ Steps image s k cyc t ∧ Ret s t leafClob [(dpA l, dpA l + 0x18000)] ∧ DpInMem t (dpA l) (htW l) (htV l) ∧
      t.getReg .x11 = 11#64 := by
  obtain ⟨t, k, cyc, hk, hc', st, rest⟩ := build_run_psteps (P := fun _ => True) hc (fun _ _ => trivial) s hpc l hl hz hx2 ha0 ha1 ha2 D hD
  exact ⟨t, k, cyc, hk, hc', st.toSteps, rest⟩

end V

abbrev rowsCostV := V.rowsCost
abbrev build_runV := @V.build_run


/-! ### VerifyV (13w `CODE_unrank_halfV` from R2) -/

namespace V
private def uhA : List (BitVec 32) := CODE_unrank_halfV.take 2
private def uhB : List (BitVec 32) := (CODE_unrank_halfV.drop 2).take 2
private def uhC : List (BitVec 32) := (CODE_unrank_halfV.drop 4).take 4
private def uhD : List (BitVec 32) := (CODE_unrank_halfV.drop 8).take 4
shrincs_block uhAs := symRun {} uhA 0x1000#64 30
shrincs_block uhBs := symRun {} uhB 0x1000#64 30
shrincs_block uhCs := symRun {} uhC 0x1000#64 30
shrincs_block uhDs := symRun {} uhD 0x1000#64 30
private theorem uhAi : allPcIndep uhA = true := rfl
private theorem uhBi : allPcIndep uhB = true := rfl
private theorem uhCi : allPcIndep uhC = true := rfl
private theorem uhDi : allPcIndep uhD = true := rfl

section
variable {image : Image} {b : Word} (hc : CodeAt image b CODE_unrank_halfV) (s : MachineState)
include hc

theorem uhA_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 0)) : ∃ t, Steps image s 2 2 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 2) ∧
    t.getReg .x11 = s.getReg .x11 - s.getReg .x2 ∧ t.getReg .x6 = 0#64 ∧
    RegsPreserved [.x11, .x6] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uhAs uhAi (CodeAt.sub hc 0 2 (by decide)) s hpc (by simp [Result.obligs, uhAs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uhAs.res, E.eval]), rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem uhB_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 2)) (hv : accessValid (s.getReg .x11) 8 = true) : ∃ t, Steps image s 2 2 t ∧
    t.pc = (if (s.getReg .x10).ult (s.getMem (s.getReg .x11)) = true then b + BitVec.ofNat 64 (4 * 8) else b + BitVec.ofNat 64 (4 * 4)) ∧
    t.getReg .x5 = s.getMem (s.getReg .x11) ∧ RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uhBs uhBi (CodeAt.sub hc 2 2 (by decide)) s hpc
    (by simpa [Result.obligs, uhBs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] using hv)
  refine ⟨_, h, ?_, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  exact br_pc (x := 4120#64) (y := 4104#64) rfl (by decide) (by decide)

theorem uhC_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 4)) : ∃ t, Steps image s 4 4 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 2) ∧
    t.getReg .x10 = s.getReg .x10 - s.getReg .x5 ∧ t.getReg .x11 = s.getReg .x11 - 8#64 ∧ t.getReg .x6 = s.getReg .x6 + 1#64 ∧
    RegsPreserved [.x10, .x11, .x6] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uhCs uhCi (CodeAt.sub hc 4 4 (by decide)) s hpc (by simp [Result.obligs, uhCs.res, Oblig.all])
  refine ⟨_, h, bv_reloc_off b _ _ _ (by simp [uhCs.res, E.eval]), rfl, sub_imm _ _ 18446744073709551608#64 (by decide), rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem uhD_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 8)) (hv : accessValid (s.getReg .x13) 8 = true) : ∃ t, Steps image s 4 4 t ∧
    t.pc = (if (s.getReg .x14 - 1#64 != 0#64) = true then b + BitVec.ofNat 64 (4 * 0) else b + BitVec.ofNat 64 (4 * 12)) ∧
    t.getReg .x13 = s.getReg .x13 + 8#64 ∧ t.getReg .x14 = s.getReg .x14 - 1#64 ∧
    RegsPreserved [.x13, .x14] s t ∧
    ∀ a, t.getMem a = if a = s.getReg .x13 then s.getReg .x6 else s.getMem a := by
  have h := symRun_reloc uhDs uhDi (CodeAt.sub hc 8 4 (by decide)) s hpc
    (by simpa [Result.obligs, uhDs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] using hv)
  refine ⟨_, h, ?_, rfl, ?_, SymState.regsPreserved rfl s _, fun a => ?_⟩
  · exact br_pc (x := 4064#64) (y := 4112#64) (congrArg (· != 0#64) (sub_imm (s.getReg .x14) 1#64 18446744073709551615#64 (by decide))) (by decide) (by decide)
  · exact sub_imm _ _ 18446744073709551615#64 (by decide)
  · simp only [SymState.toState_getMem, uhDs.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
end

/-- The scan for one digit. -/
theorem scan_run {image : Image} {b : Word} (hc : CodeAt image b CODE_unrank_halfV) {tbl w V k sm : Nat} (hw : w ≤ 54) (hk : k ≤ 10) (hsm : sm ≤ V)
    (hV : V ≤ 444) (ht8 : tbl % 8 = 0) (htb : tbl ≤ 0x28000) : ∀ (fuel d r : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 2) →
    DpInMem s tbl w V → r < ∑ j ∈ Finset.range fuel, dc w k sm (d + j) → r < 2 ^ 64 →
    s.getReg .x10 = BitVec.ofNat 64 r → s.getReg .x11 = BitVec.ofNat 64 (ent tbl k (sm - d)) →
    s.getReg .x6 = BitVec.ofNat 64 d →
    ∃ t, Steps image s (6 * ((find (dc w k sm) fuel d r).1 - d) + 2) (6 * ((find (dc w k sm) fuel d r).1 - d) + 2) t ∧
      t.pc = b + BitVec.ofNat 64 (4 * 8) ∧ t.getReg .x10 = BitVec.ofNat 64 (find (dc w k sm) fuel d r).2 ∧
      t.getReg .x11 = BitVec.ofNat 64 (ent tbl k (sm - (find (dc w k sm) fuel d r).1)) ∧
      t.getReg .x6 = BitVec.ofNat 64 (find (dc w k sm) fuel d r).1 ∧
      RegsPreserved [.x5, .x10, .x11, .x6] s t ∧ ∀ a, t.getMem a = s.getMem a
  | 0, _, _, _, _, _, hr, _, _, _, _ => by simp at hr
  | fuel + 1, d, r, s, hpc, hdp, hr, hr64, h10, h11, h6 => by
    have hd := dc_le hr
    have he : 8 ≤ ent tbl k (sm - d) ∧ ent tbl k (sm - d) < 2 ^ 24 - 8 ∧ ent tbl k (sm - d) % 8 = 0 := by unfold ent; omega
    obtain ⟨t1, s1, p1, v1, r1, m1⟩ := uhB_run hc s hpc (by
      rw [h11]; exact accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
    have hmem : s.getMem (s.getReg .x11) = BitVec.ofNat 64 (dc w k sm d) := by
      rw [h11, dc, if_pos hd]; exact hdp k (by omega) (sm - d) (by omega)
    have hlt : dc w k sm d < 2 ^ 64 := by rw [dc, if_pos hd]; exact cnt_lt64 hw (by omega) _
    rw [hmem, h10, BitVec.ult, bv_ofNat_toNat_of_lt hr64, bv_ofNat_toNat_of_lt hlt] at p1
    simp only [decide_eq_true_eq] at p1
    rw [find]
    by_cases hlt' : r < dc w k sm d
    · rw [if_pos hlt'] at p1 ⊢
      exact ⟨t1, s1.of_eq (by simp) (by simp), p1, (r1 _ (by decide)).trans h10, (r1 _ (by decide)).trans h11, (r1 _ (by decide)).trans h6, r1.mono (by decide), m1⟩
    · rw [if_neg hlt'] at p1 ⊢
      have hr' := sum_shift hr hlt'
      have hd' := dc_le hr'
      obtain ⟨t2, s2, p2, v10, v11, v6, r2, m2⟩ := uhC_run hc t1 p1
      have hf := find_spec (dc w k sm) fuel (d + 1) _ hr'
      obtain ⟨t3, s3, p3, w10, w11, w6, r3, m3⟩ := scan_run hc hw hk hsm hV ht8 htb fuel (d + 1) (r - dc w k sm d) t2 p2
        (fun i hi x hx => by rw [m2, m1]; exact hdp i hi x hx) hr' (by omega)
        (by rw [v10, r1 .x10 (by decide), h10, v1, hmem, bv_ofNat_sub (by omega) hr64])
        (by rw [v11, r1 .x11 (by decide), h11, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_sub (by omega) (by omega)]
            congr 1; unfold ent; omega)
        (by rw [v6, r1 .x6 (by decide), h6, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, ofNat_add])
      refine ⟨t3, ((s1.trans s2).trans s3).of_eq (by omega) (by omega), p3, w10, w11, w6, ?_, fun a => by rw [m3, m2, m1]⟩
      exact ((r1.trans r2 (c := [.x5, .x10, .x11, .x6]) (by decide) (by decide)).trans r3 (by decide) (by decide))

def halfClob : List Reg := [.x5, .x6, .x10, .x11, .x13, .x14, .x28]

/-- The digit loop. -/
theorem digits_run {image : Image} {b : Word} (hc : CodeAt image b CODE_unrank_halfV) {tbl w V : Nat} (hw : w ≤ 54)
    (hV : V ≤ 444) (ht8 : tbl % 8 = 0) (htb : tbl ≤ 0x28000) (htl : 0x10000 ≤ tbl) : ∀ (k sm r p : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 0) →
    k ≤ 10 → sm ≤ V → DpInMem s tbl w V → r < cntW w (k + 1) sm → p % 8 = 0 → p + 8 * (k + 1) ≤ 0x10000 → s.getReg .x2 = 8192#64 →
    s.getReg .x10 = BitVec.ofNat 64 r → s.getReg .x11 = BitVec.ofNat 64 (ent tbl (k + 1) sm) → s.getReg .x13 = BitVec.ofNat 64 p →
    s.getReg .x14 = BitVec.ofNat 64 (k + 1) →
    ∃ t, Steps image s (8 * (k + 1) + 6 * sm) (8 * (k + 1) + 6 * sm) t ∧ t.pc = b + BitVec.ofNat 64 (4 * 12) ∧
      t.getReg .x13 = BitVec.ofNat 64 (p + 8 * (k + 1)) ∧ RegsPreserved halfClob s t ∧ MemEqOutside [(p, p + 8 * (k + 1))] s t ∧
      ∀ i < k + 1, t.getMem (BitVec.ofNat 64 (p + 8 * i)) = BitVec.ofNat 64 ((unrankHalf w (k + 1) sm r).getD i 0) := by
  intro k
  -- one digit
  have key : ∀ (k sm r p : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 0) →
      k ≤ 10 → sm ≤ V → DpInMem s tbl w V → r < cntW w (k + 1) sm → p % 8 = 0 → p + 8 * (k + 1) ≤ 0x10000 → s.getReg .x2 = 8192#64 →
      s.getReg .x10 = BitVec.ofNat 64 r → s.getReg .x11 = BitVec.ofNat 64 (ent tbl (k + 1) sm) → s.getReg .x13 = BitVec.ofNat 64 p →
      s.getReg .x14 = BitVec.ofNat 64 (k + 1) →
      let x := digFind w k sm w 0 r
      x.1 ≤ sm ∧ x.2 < cntW w k (sm - x.1) ∧ ∃ t, Steps image s (8 + 6 * x.1) (8 + 6 * x.1) t ∧
        t.pc = (if k = 0 then b + BitVec.ofNat 64 (4 * 12) else b + BitVec.ofNat 64 (4 * 0)) ∧ t.getReg .x10 = BitVec.ofNat 64 x.2 ∧
        t.getReg .x11 = BitVec.ofNat 64 (ent tbl k (sm - x.1)) ∧ t.getReg .x13 = BitVec.ofNat 64 (p + 8) ∧ t.getReg .x14 = BitVec.ofNat 64 k ∧
        RegsPreserved halfClob s t ∧ ∀ a, t.getMem a = if a = BitVec.ofNat 64 p then BitVec.ofNat 64 x.1 else s.getMem a := by
    intro k sm r p s hpc hk hsm hdp hr hp hpe hx2 h10 h11 h13 h14 x
    have hxe : x = find (dc w k sm) w 0 r := digFind_eq ..
    have hr' : r < ∑ j ∈ Finset.range w, dc w k sm (0 + j) := by simp only [Nat.zero_add]; exact hr
    obtain ⟨-, -, f3, -⟩ := find_spec _ _ _ _ hr'
    rw [← hxe] at f3
    have hx1 : x.1 ≤ sm := by by_contra h; rw [dc, if_neg h] at f3; omega
    rw [dc, if_pos hx1] at f3
    obtain ⟨t1, s1, p1, a11, a6, r1, m1⟩ := uhA_run hc s hpc
    have e1 : s.getReg .x11 - s.getReg .x2 = BitVec.ofNat 64 (ent tbl k sm) := by
      rw [h11, hx2, show (8192#64 : Word) = BitVec.ofNat 64 8192 from rfl, bv_ofNat_sub (by unfold ent; omega) (by unfold ent; omega)]
      exact congrArg (BitVec.ofNat 64) (by unfold ent; omega)
    rw [e1] at a11
    obtain ⟨t2, s2, p2, b10, b11, b6, r2, m2⟩ := scan_run hc hw hk hsm hV ht8 htb w 0 r t1 p1 (fun i hi x hx => by rw [m1]; exact hdp i hi x hx) hr'
      (hr.trans (cnt_lt64 hw (by omega) _)) ((r1 _ (by decide)).trans h10) a11 a6
    rw [← hxe] at s2 b10 b11 b6
    obtain ⟨t3, s3, p3, c13, c14, r3, m3⟩ := uhD_run hc t2 p2 (by
      rw [r2 .x13 (by decide), r1 .x13 (by decide), h13]; exact valid8 hp (by unfold MEMORY_BYTES; omega))
    rw [r2 .x14 (by decide), r1 .x14 (by decide), h14, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_sub (by omega) (by omega), Nat.add_sub_cancel] at c14 p3
    rw [r2 .x13 (by decide), r1 .x13 (by decide), h13] at c13 m3
    refine ⟨hx1, f3, t3, ((s1.trans s2).trans s3).of_eq (by omega) (by omega), ?_, (r3 _ (by decide)).trans b10, (r3 _ (by decide)).trans b11,
      c13.trans (ofNat_add p 8), c14, (r1.trans r2 (c := halfClob) (by decide) (by decide)).trans r3 (by decide) (by decide), fun a => ?_⟩
    · rw [p3]
      by_cases h0 : k = 0
      · subst h0; rfl
      · rw [if_neg h0, if_pos (bne_iff_ne.2 (ofNat_ne (b := 0) (by omega) (by omega) h0))]
    · rw [m3, m2, m1, b6]
  induction k with
  | zero =>
    intro sm r p s hpc hk hsm hdp hr hp hpe hx2 h10 h11 h13 h14
    obtain ⟨h1, h2, t, s1, p1, -, -, c13, -, r1, m1⟩ := key 0 sm r p s hpc hk hsm hdp hr hp hpe hx2 h10 h11 h13 h14
    generalize hx : digFind w 0 sm w 0 r = x at *
    have hsx : sm = x.1 := by
      simp only [cntW] at h2
      split_ifs at h2 <;> omega
    refine ⟨t, s1.of_eq (by omega) (by omega), p1, c13, r1, fun a ha => ?_, fun i hi => ?_⟩
    · rw [m1, if_neg]
      rintro rfl
      have := ha _ List.mem_cons_self
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    · obtain rfl : i = 0 := by omega
      rw [Nat.mul_zero, Nat.add_zero, m1, if_pos rfl, unrankHalf, hx]; rfl
  | succ k ih =>
    intro sm r p s hpc hk hsm hdp hr hp hpe hx2 h10 h11 h13 h14
    obtain ⟨h1, h2, t, s1, p1, c10, c11, c13, c14, r1, m1⟩ := key (k + 1) sm r p s hpc hk hsm hdp hr hp hpe hx2 h10 h11 h13 h14
    generalize hx : digFind w (k + 1) sm w 0 r = x at *
    obtain ⟨u, s2, p2, d13, r2, m2, dg⟩ := ih (sm - x.1) x.2 (p + 8) t p1 (by omega) (by omega)
      (fun i hi y hy => by
        rw [m1, if_neg (ofNat_ne (by omega) (by omega) (by omega))]; exact hdp i hi y hy) h2 (by omega) (by omega)
      ((r1 _ (by decide)).trans hx2) c10 c11 c13 c14
    refine ⟨u, (s1.trans s2).of_eq (by omega) (by omega), p2, d13.trans (by congr 1; omega), r1.trans r2 (fun _ h => h) (fun _ h => h), fun a ha => ?_, fun i hi => ?_⟩
    · have := ha _ List.mem_cons_self
      simp only at this
      rw [m2 a (fun q hq => by rw [List.mem_singleton.1 hq]; simp only; omega), m1, if_neg]
      rintro rfl
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    · rw [unrankHalf, hx]
      rcases i with _ | i
      · rw [Nat.mul_zero, Nat.add_zero, m2 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega), m1, if_pos rfl]; rfl
      · rw [show p + 8 * (i + 1) = p + 8 + 8 * i by omega, dg i (by omega)]; rfl

/-- `unrank_half`: the digits of word number `r` among the `k`-digit words with sum `sm`. -/
theorem half_run {image : Image} {b : Word} (hc : CodeAt image b CODE_unrank_halfV) {tbl w V : Nat} (hw : w ≤ 54)
    (hV : V ≤ 444) (ht8 : tbl % 8 = 0) (htb : tbl ≤ 0x28000) (htl : 0x10000 ≤ tbl) (k sm r p : Nat) (s : MachineState) (hpc : s.pc = b)
    (hk : 0 < k) (hk' : k ≤ 11) (hsm : sm ≤ V) (hdp : DpInMem s tbl w V) (hr : r < cntW w k sm) (hp : p % 8 = 0) (hpe : p + 8 * k ≤ 0x10000)
    (hx2 : s.getReg .x2 = 0x2000#64)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 r) (h11 : s.getReg .x11 = BitVec.ofNat 64 (ent tbl k sm)) (h13 : s.getReg .x13 = BitVec.ofNat 64 p)
    (h14 : s.getReg .x14 = BitVec.ofNat 64 k) :
    ∃ t, Steps image s (8 * k + 6 * sm + 1) (8 * k + 6 * sm + 1) t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x13 = BitVec.ofNat 64 (p + 8 * k) ∧ RegsPreserved halfClob s t ∧ MemEqOutside [(p, p + 8 * k)] s t ∧
      ∀ i < k, t.getMem (BitVec.ofNat 64 (p + 8 * i)) = BitVec.ofNat 64 ((unrankHalf w k sm r).getD i 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨t2, s2, p2, b13, r2, m2, dg⟩ := digits_run hc hw hV ht8 htb htl k sm r p s (by simpa using hpc) (by omega) hsm hdp hr hp hpe hx2 h10 h11 h13 h14
  have s3 := Steps.of_ret hc 12 rfl t2 p2
  refine ⟨_, (s2.trans s3).of_eq (by omega) (by omega), ?_, MachineState.getReg_setPC.trans b13, fun r h => MachineState.getReg_setPC.trans (r2 r h), m2, dg⟩
  change t2.getReg .x1 &&& ~~~1#64 = _
  rw [r2 .x1 (by decide)]

end V

abbrev half_runV := @V.half_run


/-! ### VerifyV (33w inlined `CODE_unrank_wotsV` from R2) -/

namespace V
private def uwQ : List (BitVec 32) := CODE_unrank_wotsV.take 4
private def uwCmp : List (BitVec 32) := (CODE_unrank_wotsV.drop 4).take 7
private def uwD : List (BitVec 32) := (CODE_unrank_wotsV.drop 11).take 5
private def uwDivInit : List (BitVec 32) := (CODE_unrank_wotsV.drop 16).take 1
private def uwDivPre : List (BitVec 32) := (CODE_unrank_wotsV.drop 17).take 5
private def uwDivSub : List (BitVec 32) := (CODE_unrank_wotsV.drop 22).take 2
private def uwDivTail : List (BitVec 32) := (CODE_unrank_wotsV.drop 24).take 2
private def uwG : List (BitVec 32) := (CODE_unrank_wotsV.drop 26).take 2
private def uwH : List (BitVec 32) := (CODE_unrank_wotsV.drop 29).take 3
shrincs_block uwQs := symRun {} uwQ 0x1000#64 30
shrincs_block uwCmps := symRun {} uwCmp 0x1000#64 30
shrincs_block uwDs := symRun {} uwD 0x1000#64 30
shrincs_block uwDivInitS := symRun {} uwDivInit 0x1000#64 4
shrincs_block uwDivPreS := symRun {} uwDivPre 0x1000#64 10
shrincs_block uwDivSubS := symRun {} uwDivSub 0x1000#64 6
shrincs_block uwDivTailS := symRun {} uwDivTail 0x1000#64 6
shrincs_block uwGs := symRun {} uwG 0x1000#64 10
shrincs_block uwHs := symRun {} uwH 0x1000#64 10
private theorem uwQi : allPcIndep uwQ = true := rfl
private theorem uwCmpi : allPcIndep uwCmp = true := rfl
private theorem uwDi : allPcIndep uwD = true := rfl
private theorem uwDivIniti : allPcIndep uwDivInit = true := rfl
private theorem uwDivPrei : allPcIndep uwDivPre = true := rfl
private theorem uwDivSubi : allPcIndep uwDivSub = true := rfl
private theorem uwDivTaili : allPcIndep uwDivTail = true := rfl
private theorem uwGi : allPcIndep uwG = true := rfl
private theorem uwHi : allPcIndep uwH = true := rfl

theorem call_run {image : Image} {b : Word} {code : List (BitVec 32)} (hc : CodeAt image b code) (idx : Nat) {w : BitVec 32} {off : BitVec 21}
    (hw : code[idx]? = some w) (hd : decodeInstruction w = some (.base (.JAL .x1 off))) (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * idx)) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = b + BitVec.ofNat 64 (4 * idx) + signExtend21 off ∧ t.getReg .x1 = b + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hs := Steps.of_jal_ra ((CodeAt.fetch_at hc idx w hw s hpc).trans hd)
  refine ⟨_, hs, by rw [← hpc]; rfl, ?_, fun r hr => jal_getReg_ne _ _ _ (fun h => hr (by simp [h])), jal_getMem _ _ _⟩
  rw [jal_getReg_x1, hpc, BitVec.add_assoc, Nat.mul_succ]
  exact congrArg (b + ·) (ofNat_add _ 4)

section
private theorem uw_sub {image : Image} {b : Word} {code : List (BitVec 32)} (hc : CodeAt image b code)
    (hcb : code = CODE_unrank_wotsV) (i n : Nat) (tgt : List (BitVec 32))
    (h1 : i + n ≤ CODE_unrank_wotsV.length) (_h2 : (CODE_unrank_wotsV.drop i).take n = tgt)
    (h3 : (CODE_unrank_wotsV.drop i).take n = tgt) : CodeAt image (b + BitVec.ofNat 64 (4 * i)) tgt := by
  subst hcb; rw [← h3]; exact CodeAt.sub hc i n h1

variable {image : Image} {b : Word} {code : List (BitVec 32)} (hc : CodeAt image b code) (hcb : code = CODE_unrank_wotsV) (s : MachineState)
include hc hcb

/-- Entry: loads `x20 = htL l`, `x10 = x30`, `x11 = ent(dpA l, 11, 0)`, `x17 = ent(dpA l, htRight l, htV l)`. -/
theorem uwQ_run (hpc : s.pc = b) {l : Nat} (hl : l < 4) {m : Word} (hm : VfMetaAt s m (l % 2)) (hm8 : m.toNat % 8 = 0)
    (hmhi : m.toNat + 64 ≤ MEMORY_BYTES) (h9 : s.getReg .x9 = m) : ∃ t, Steps image s 4 4 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 4) ∧
    t.getReg .x11 = BitVec.ofNat 64 (ent (dpA l) 11 0) ∧ t.getReg .x17 = BitVec.ofNat 64 (ent (dpA l) (htRight l) (htV l)) ∧
    t.getReg .x20 = BitVec.ofNat 64 (htL l) ∧ t.getReg .x10 = s.getReg .x30 ∧
    RegsPreserved [.x10, .x11, .x17, .x20] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have g1 : s.getMem (m + 8#64) = BitVec.ofNat 64 ((vfMetaRow (l % 2)).getD 1 0) := hm 1 (by decide)
  have g3 : s.getMem (m + 24#64) = BitVec.ofNat 64 ((vfMetaRow (l % 2)).getD 3 0) := hm 3 (by decide)
  have g7 : s.getMem (m + 56#64) = BitVec.ofNat 64 ((vfMetaRow (l % 2)).getD 7 0) := hm 7 (by decide)
  have v : ∀ j, j % 8 = 0 → j < 64 → accessValid (m + BitVec.ofNat 64 j) 8 = true := fun j hj hj' => by
    unfold MEMORY_BYTES at hmhi
    have : (m + BitVec.ofNat 64 j).toNat = m.toNat + j := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    exact accessValid_of_nat _ 8 (by rw [this]; unfold MEMORY_BYTES; omega) (by rw [this]; omega)
  have h := symRun_reloc uwQs uwQi (by have h := uw_sub hc hcb 0 4 uwQ (by decide) rfl rfl; rwa [show b + BitVec.ofNat 64 (4 * 0) = b from BitVec.add_zero b] at h) s hpc (by
    simp only [Result.obligs, uwQs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9]
    exact ⟨v 24 (by decide) (by decide), v 56 (by decide) (by decide), v 8 (by decide) (by decide)⟩)
  refine ⟨_, h, bv_reloc_eq b _ _ rfl, ?_, ?_, ?_, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩ <;>
    simp only [SymState.toState_getReg, uwQs.res, RegFile.get, E.eval, BinOp.eval, h9, g1, g3, g7] <;> clear h g1 g3 g7 hm <;>
    interval_cases l <;> decide

/-- One comparison of the word number `r` with the block size `x * y` via `sltu; add; bltu`. -/
theorem cmp_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 4)) {r x y : Nat} (hr : r < 2 ^ 128) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (v8 : accessValid (s.getReg .x11) 8 = true) (v9 : accessValid (s.getReg .x17) 8 = true)
    (h8 : s.getMem (s.getReg .x11) = BitVec.ofNat 64 x) (h9 : s.getMem (s.getReg .x17) = BitVec.ofNat 64 y)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 r) (h29 : s.getReg .x29 = BitVec.ofNat 64 (r / 2 ^ 64)) :
    ∃ t k c, k ≤ 7 ∧ c ≤ 13 ∧ Steps image s k c t ∧ t.pc = (if r < x * y then b + BitVec.ofNat 64 (4 * 16) else b + BitVec.ofNat 64 (4 * 11)) ∧
      t.getReg .x7 = BitVec.ofNat 64 (x * y) ∧
      t.getReg .x15 = BitVec.ofNat 64 (x * y / 2 ^ 64 + if r % 2 ^ 64 < x * y % 2 ^ 64 then 1 else 0) ∧
      t.getReg .x12 = BitVec.ofNat 64 y ∧
      RegsPreserved [.x5, .x7, .x12, .x15, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hP : x * y ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hP_hi : x * y / 2 ^ 64 ≤ 2 ^ 64 - 2 := by
    have : (2 ^ 64 - 1) * (2 ^ 64 - 1) < (2 ^ 64 - 1) * 2 ^ 64 := by
      exact Nat.mul_lt_mul_of_pos_left (by decide) (by decide)
    omega
  have hborrow_lt : x * y / 2 ^ 64 + (if r % 2 ^ 64 < x * y % 2 ^ 64 then 1 else 0) < 2 ^ 64 := by split_ifs <;> omega
  have e7 : BitVec.ofNat 64 x * BitVec.ofNat 64 y = BitVec.ofNat 64 (x * y) := bv_ofNat_mul x y
  have e28 : rv64_mulhu (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x * y / 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [rv64_mulhu_toNat, bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hy, bv_ofNat_toNat_of_lt (by omega)]
  have esltu : (if (BitVec.ofNat 64 r).ult (BitVec.ofNat 64 (x * y)) = true then (1 : Word) else 0) =
      BitVec.ofNat 64 (if r % 2 ^ 64 < x * y % 2 ^ 64 then 1 else 0) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
    split_ifs <;> rfl
  have e15 : BitVec.ofNat 64 (x * y / 2 ^ 64) +
      (if (BitVec.ofNat 64 r).ult (BitVec.ofNat 64 (x * y)) = true then (1 : Word) else 0) =
      BitVec.ofNat 64 (x * y / 2 ^ 64 + if r % 2 ^ 64 < x * y % 2 ^ 64 then 1 else 0) := by
    rw [esltu, ← BitVec.ofNat_add]
  have h := symRun_reloc uwCmps uwCmpi (uw_sub hc hcb 4 7 uwCmp (by decide) rfl rfl) s hpc
    (by simpa [Result.obligs, uwCmps.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] using ⟨v9, v8⟩)
  set t := uwCmps.res.st.toState s (uwCmps.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 4)) - 0x1000#64)) with ht
  have g7 : t.getReg .x7 = BitVec.ofNat 64 (x * y) := by
    simp only [ht, SymState.toState_getReg, uwCmps.res, RegFile.get, E.eval, BinOp.eval, h8, h9]; exact e7
  have g12 : t.getReg .x12 = BitVec.ofNat 64 y := by
    simp only [ht, SymState.toState_getReg, uwCmps.res, RegFile.get, E.eval, h9]
  have g15 : t.getReg .x15 = BitVec.ofNat 64 (x * y / 2 ^ 64 + if r % 2 ^ 64 < x * y % 2 ^ 64 then 1 else 0) := by
    simp only [ht, SymState.toState_getReg, uwCmps.res, RegFile.get, E.eval, BinOp.eval, h8, h9, h10, e7, e28]; exact e15
  have hiff : r / 2 ^ 64 < x * y / 2 ^ 64 + (if r % 2 ^ 64 < x * y % 2 ^ 64 then 1 else 0) ↔ r < x * y := by
    split_ifs <;> omega
  have hpc_t : t.pc = if r < x * y then b + BitVec.ofNat 64 (4 * 16) else b + BitVec.ofNat 64 (4 * 11) := by
    simp only [ht, SymState.toState_pc, uwCmps.res, E.eval, BinOp.eval, CmpOp.eval, h8, h9, h10, h29, e7, e28]
    rw [e15, ofNat_ult (by omega) hborrow_lt]
    simp only [decide_eq_true_eq, hiff]
    split_ifs <;> exact bv_reloc_off b _ _ _ rfl
  refine ⟨t, uwCmps.res.steps, uwCmps.res.cycles, by decide, by decide, h, hpc_t, g7, g15, g12,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem uwD_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 11)) {r P : Nat} (hP : P ≤ r) (hr : r < 2 ^ 128)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 r) (h29 : s.getReg .x29 = BitVec.ofNat 64 (r / 2 ^ 64))
    (h7 : s.getReg .x7 = BitVec.ofNat 64 P)
    (h15 : s.getReg .x15 = BitVec.ofNat 64 (P / 2 ^ 64 + if r % 2 ^ 64 < P % 2 ^ 64 then 1 else 0)) :
    ∃ t, Steps image s 5 5 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 4) ∧ t.getReg .x11 = s.getReg .x11 + 8#64 ∧ t.getReg .x17 = s.getReg .x17 - 8#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (r - P) ∧ t.getReg .x29 = BitVec.ofNat 64 ((r - P) / 2 ^ 64) ∧
      RegsPreserved [.x10, .x11, .x17, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwDs uwDi (uw_sub hc hcb 11 5 uwD (by decide) rfl rfl) s hpc (by simp [Result.obligs, uwDs.res, Oblig.all])
  have hs := u128_sub_eq hP hr
  simp only [show ∀ n, BitVec.ofNat 64 (n % 2 ^ 64) = BitVec.ofNat 64 n from fun n => BitVec.eq_of_toNat_eq (by simp)] at hs
  refine ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwDs.res, E.eval]), rfl, sub_imm _ _ 18446744073709551608#64 (by decide), ?_, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [SymState.toState_getReg, uwDs.res, RegFile.get, E.eval, BinOp.eval, h10, h7]
    exact hs.1
  · simp only [SymState.toState_getReg, uwDs.res, RegFile.get, E.eval, BinOp.eval, h29, h15]
    have hhi_sub : r / 2 ^ 64 - (P / 2 ^ 64 + if r % 2 ^ 64 < P % 2 ^ 64 then 1 else 0) = (r - P) / 2 ^ 64 := by
      split_ifs <;> omega
    have hle_hi : P / 2 ^ 64 + (if r % 2 ^ 64 < P % 2 ^ 64 then 1 else 0) ≤ r / 2 ^ 64 := by split_ifs <;> omega
    rw [bv_ofNat_sub hle_hi (by omega), hhi_sub]

/-- 64-bit restoring division loop on `(x29, x10) / x12` (assuming `x29 < x12 < 2^63`). -/
private theorem div_loop (d : Nat) (hd0 : 0 < d) (hd63 : d < 2 ^ 63) :
    ∀ (rem : Nat), rem < 64 →
    ∀ (r q hiB : Nat) (st : MachineState),
      r < d → q < 2 ^ (63 - rem) → hiB < 2 ^ (rem + 1) →
      st.pc = b + BitVec.ofNat 64 (4 * 17) →
      st.getReg .x29 = BitVec.ofNat 64 r →
      st.getReg .x7 = BitVec.ofNat 64 (rem + 1) →
      st.getReg .x10 = BitVec.ofNat 64 (hiB * 2 ^ (63 - rem) + q) →
      st.getReg .x12 = BitVec.ofNat 64 d →
      let val := r * 2 ^ (rem + 1) + hiB
      ∃ t k cyc, k ≤ 9 * (rem + 1) ∧ cyc ≤ 9 * (rem + 1) ∧
        Steps image st k cyc t ∧
        t.pc = b + BitVec.ofNat 64 (4 * 26) ∧
        t.getReg .x29 = BitVec.ofNat 64 (val % d) ∧
        t.getReg .x10 = BitVec.ofNat 64 (q * 2 ^ (rem + 1) + val / d) ∧
        RegsPreserved [.x7, .x10, .x28, .x29] st t ∧
        ∀ a, t.getMem a = st.getMem a := by
  have hd64 : d < 2 ^ 64 := by omega
  intro rem
  induction rem with
  | zero =>
    intro _ r q hiB st hr hq hhiB hpc hx29 hx7 hx10 hx12
    have hx10_lt : hiB * 2 ^ 63 + q < 2 ^ 64 := by omega
    have hbit_eq : BitVec.ofNat 64 (hiB * 2 ^ 63 + q) >>> 63 = BitVec.ofNat 64 hiB := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hx10_lt, bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow]
      omega
    have hshl_eq : BitVec.ofNat 64 (hiB * 2 ^ 63 + q) <<< 1 = BitVec.ofNat 64 (2 * q) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, pow_one, bv_ofNat_toNat_of_lt hx10_lt, bv_ofNat_toNat_of_lt (by omega)]
      have : (hiB * 2 ^ 63 + q) * 2 = 2 * q + hiB * 2 ^ 64 := by ring
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hr1_lt : 2 * r + hiB < 2 ^ 64 := by omega
    have hr1_bv : (BitVec.ofNat 64 r <<< 1) ||| BitVec.ofNat 64 hiB = BitVec.ofNat 64 (2 * r + hiB) := by
      rw [BitVec.or_comm, bv_or_shift_eq_add (by omega) (by decide) (by omega)]; congr 1; ring
    have hstPre := symRun_reloc uwDivPreS uwDivPrei (uw_sub hc hcb 17 5 uwDivPre (by decide) rfl rfl) st hpc
      (by simp [Result.obligs, uwDivPreS.res, Oblig.all])
    set u1 := uwDivPreS.res.st.toState st _ with hu1
    have hr1 : RegsPreserved [.x10, .x28, .x29] st u1 := SymState.regsPreserved (st := uwDivPreS.res.st) rfl st (uwDivPreS.res.pc.eval st + ((b + BitVec.ofNat 64 (4 * 17)) - 0x1000#64))
    have hm1 := SymState.memEq_of_nil (st := uwDivPreS.res.st) rfl st (uwDivPreS.res.pc.eval st + ((b + BitVec.ofNat 64 (4 * 17)) - 0x1000#64))
    set v := 2 * r + hiB
    have hu1_29 : u1.getReg .x29 = BitVec.ofNat 64 v := by
      simp only [hu1, SymState.toState_getReg, uwDivPreS.res, RegFile.get, E.eval, BinOp.eval, hx29, hx10,
        show (1#64 : Word).toNat % 64 = 1 from rfl, show (63#64 : Word).toNat % 64 = 63 from rfl, hbit_eq]
      exact hr1_bv
    have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 (2 * q) := by
      simp only [hu1, SymState.toState_getReg, uwDivPreS.res, RegFile.get, E.eval, BinOp.eval, hx10,
        show (1#64 : Word).toNat % 64 = 1 from rfl]
      exact hshl_eq
    have hu1_7 : u1.getReg .x7 = 1#64 := (hr1 .x7 (by decide)).trans hx7
    have hu1_12 : u1.getReg .x12 = BitVec.ofNat 64 d := (hr1 .x12 (by decide)).trans hx12
    have hreach : ∃ u2 k2, k2 ≤ 2 ∧ Steps image u1 k2 k2 u2 ∧ u2.pc = b + BitVec.ofNat 64 (4 * 24) ∧
        u2.getReg .x29 = BitVec.ofNat 64 (v % d) ∧ u2.getReg .x10 = BitVec.ofNat 64 (2 * q + v / d) ∧
        u2.getReg .x7 = 1#64 ∧ RegsPreserved [.x10, .x29] u1 u2 ∧ ∀ a, u2.getMem a = u1.getMem a := by
      by_cases hvd : v < d
      · have hcmp : (BitVec.ofNat 64 v).ult (BitVec.ofNat 64 d) = true := by
          simp [BitVec.ult, bv_ofNat_toNat_of_lt hr1_lt, bv_ofNat_toNat_of_lt hd64, hvd]
        have hu1pc : u1.pc = b + BitVec.ofNat 64 (4 * 24) := by
          simp only [hu1, SymState.toState_pc, uwDivPreS.res, E.eval, BinOp.eval, CmpOp.eval,
            hx29, hx10, hx12, show (1#64 : Word).toNat % 64 = 1 from rfl,
            show (63#64 : Word).toNat % 64 = 63 from rfl, hbit_eq, hr1_bv, hcmp, ↓reduceIte]
          exact bv_reloc_off b _ _ _ rfl
        exact ⟨u1, 0, by omega, Steps.refl u1, hu1pc, by rw [hu1_29, Nat.mod_eq_of_lt hvd],
          by rw [hu1_10, Nat.div_eq_of_lt hvd, Nat.add_zero], hu1_7, RegsPreserved.refl _ _, fun _ => rfl⟩
      · have hcmp : (BitVec.ofNat 64 v).ult (BitVec.ofNat 64 d) = false := by
          simp [BitVec.ult, bv_ofNat_toNat_of_lt hr1_lt, bv_ofNat_toNat_of_lt hd64]; omega
        have hu1pc : u1.pc = b + BitVec.ofNat 64 (4 * 22) := by
          simp only [hu1, SymState.toState_pc, uwDivPreS.res, E.eval, BinOp.eval, CmpOp.eval,
            hx29, hx10, hx12, show (1#64 : Word).toNat % 64 = 1 from rfl,
            show (63#64 : Word).toNat % 64 = 63 from rfl, hbit_eq, hr1_bv, hcmp, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off b _ _ _ rfl
        have hstS := symRun_reloc uwDivSubS uwDivSubi (uw_sub hc hcb 22 2 uwDivSub (by decide) rfl rfl) u1 hu1pc
          (by simp [Result.obligs, uwDivSubS.res, Oblig.all])
        set u2 := uwDivSubS.res.st.toState u1 _ with hu2
        have hvd_div : v / d = 1 := by
          have : v < 2 * d := by omega
          exact Nat.div_eq_of_lt_le (by omega) (by omega)
        have hvd_mod : v % d = v - d := by
          have := (Nat.div_add_mod v d).symm; rw [hvd_div] at this; omega
        refine ⟨u2, 2, le_rfl, hstS, ?_, ?_, ?_, ?_, SymState.regsPreserved rfl u1 _, SymState.memEq_of_nil rfl u1 _⟩
        · simp only [hu2, SymState.toState_pc, uwDivSubS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
        · simp only [hu2, SymState.toState_getReg, uwDivSubS.res, RegFile.get, E.eval, BinOp.eval, hu1_29, hu1_12]
          rw [bv_ofNat_sub (by omega) hr1_lt, hvd_mod]
        · simp only [hu2, SymState.toState_getReg, uwDivSubS.res, RegFile.get, E.eval, BinOp.eval, hu1_10, hvd_div]
          have hor : (BitVec.ofNat 64 (2 * q) ||| 1#64 : Word) = BitVec.ofNat 64 (2 * q + 1) := by
            have := bv_or_shift_eq_add (a := 1) (b := q) (k := 1) (by decide) (by decide) (by omega)
            rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, BitVec.or_comm,
              show BitVec.ofNat 64 q <<< 1 = BitVec.ofNat 64 (2 * q) by
                apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, pow_one, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega] at this
            rw [this]; congr 1; ring
          exact hor
        · exact (SymState.regsPreserved (clob := [.x10, .x29]) (st := uwDivSubS.res.st) rfl u1 _ .x7 (by decide)).trans hu1_7
    obtain ⟨u2, k2, hk2, hst2, hu2pc, hu2_29, hu2_10, hu2_7, hr2, hm2⟩ := hreach
    have hstT := symRun_reloc uwDivTailS uwDivTaili (uw_sub hc hcb 24 2 uwDivTail (by decide) rfl rfl) u2 hu2pc
      (by simp [Result.obligs, uwDivTailS.res, Oblig.all])
    set t := uwDivTailS.res.st.toState u2 _ with ht
    have hr3 := SymState.regsPreserved (clob := [.x7]) (st := uwDivTailS.res.st) rfl u2 (uwDivTailS.res.pc.eval u2 + ((b + BitVec.ofNat 64 (4 * 24)) - 0x1000#64))
    have hm3 := SymState.memEq_of_nil (st := uwDivTailS.res.st) rfl u2 (uwDivTailS.res.pc.eval u2 + ((b + BitVec.ofNat 64 (4 * 24)) - 0x1000#64))
    have htpc : t.pc = b + BitVec.ofNat 64 (4 * 26) := by
      simp only [ht, SymState.toState_pc, uwDivTailS.res, E.eval, BinOp.eval, CmpOp.eval, hu2_7]
      exact bv_reloc_off b _ _ _ rfl
    refine ⟨t, 5 + k2 + 2, 5 + k2 + 2, by omega, by omega, (hstPre.trans hst2).trans hstT, htpc, ?_, ?_,
      (hr1.trans hr2 (c := [.x7, .x10, .x28, .x29]) (by decide) (by decide)).trans hr3 (fun _ h => h) (by decide),
      fun a => by rw [hm3, hm2, hm1]⟩
    · rw [hr3 .x29 (by decide), hu2_29, show v = r * 2 ^ (0 + 1) + hiB by simp only [v]; ring]
    · rw [hr3 .x10 (by decide), hu2_10, show v = r * 2 ^ (0 + 1) + hiB by simp only [v]; ring, show 2 * q = q * 2 ^ (0 + 1) by ring]
  | succ rem ih =>
    intro hrem r q hiB st hr hq hhiB hpc hx29 hx7 hx10 hx12
    have hpow_hi : (2 : Nat) ^ (63 - rem) = 2 * 2 ^ (63 - (rem + 1)) := by
      rw [show 63 - rem = (63 - (rem + 1)) + 1 by omega, pow_succ]; ring
    have hpow_split : 2 ^ (rem + 1) * 2 ^ (63 - (rem + 1)) = 2 ^ 63 := by
      rw [← pow_add, show (rem + 1) + (63 - (rem + 1)) = 63 by omega]
    set bbit := hiB / 2 ^ (rem + 1)
    set hiB' := hiB % 2 ^ (rem + 1)
    have hhiB2 : hiB < 2 ^ (rem + 2) := hhiB
    have hb_lt : bbit < 2 := by
      apply Nat.div_lt_of_lt_mul; rw [show 2 ^ (rem + 1) * 2 = 2 ^ (rem + 2) by rw [pow_succ, pow_succ]; ring]; exact hhiB2
    have hhiB'_lt : hiB' < 2 ^ (rem + 1) := Nat.mod_lt _ (by positivity)
    have hhiB_eq : hiB = bbit * 2 ^ (rem + 1) + hiB' := by
      have := (Nat.div_add_mod hiB (2 ^ (rem + 1))).symm; rw [Nat.mul_comm] at this; exact this
    have hx10_lt : hiB * 2 ^ (63 - (rem + 1)) + q < 2 ^ 64 := by
      have h1 : hiB * 2 ^ (63 - (rem + 1)) + q < (hiB + 1) * 2 ^ (63 - (rem + 1)) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (hiB + 1) * 2 ^ (63 - (rem + 1)) ≤ 2 ^ (rem + 2) * 2 ^ (63 - (rem + 1)) := Nat.mul_le_mul_right _ (by omega)
      have h3 : 2 ^ (rem + 2) * 2 ^ (63 - (rem + 1)) = 2 ^ 64 := by rw [← pow_add]; congr 1; omega
      omega
    have hbit_eq : BitVec.ofNat 64 (hiB * 2 ^ (63 - (rem + 1)) + q) >>> 63 = BitVec.ofNat 64 bbit := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hx10_lt, bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow]
      have h1 : hiB * 2 ^ (63 - (rem + 1)) + q = bbit * 2 ^ 63 + (hiB' * 2 ^ (63 - (rem + 1)) + q) := by
        rw [hhiB_eq]; calc
          (bbit * 2 ^ (rem + 1) + hiB') * 2 ^ (63 - (rem + 1)) + q
            = bbit * (2 ^ (rem + 1) * 2 ^ (63 - (rem + 1))) + (hiB' * 2 ^ (63 - (rem + 1)) + q) := by ring
          _ = bbit * 2 ^ 63 + (hiB' * 2 ^ (63 - (rem + 1)) + q) := by rw [hpow_split]
      have hrem_lt : hiB' * 2 ^ (63 - (rem + 1)) + q < 2 ^ 63 := by
        have h1' : hiB' * 2 ^ (63 - (rem + 1)) + q < (hiB' + 1) * 2 ^ (63 - (rem + 1)) := by rw [Nat.add_mul, Nat.one_mul]; omega
        have h2' : (hiB' + 1) * 2 ^ (63 - (rem + 1)) ≤ 2 ^ (rem + 1) * 2 ^ (63 - (rem + 1)) := Nat.mul_le_mul_right _ (by omega)
        omega
      rw [h1, Nat.add_comm (bbit * 2 ^ 63), Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
    have hshl_lt : hiB' * 2 ^ (63 - rem) + 2 * q < 2 ^ 64 := by
      have h1 : hiB' * 2 ^ (63 - rem) + 2 * q < (hiB' + 1) * 2 ^ (63 - rem) := by rw [Nat.add_mul, Nat.one_mul, hpow_hi]; omega
      have h2 : (hiB' + 1) * 2 ^ (63 - rem) ≤ 2 ^ (rem + 1) * 2 ^ (63 - rem) := Nat.mul_le_mul_right _ (by omega)
      have h3 : 2 ^ (rem + 1) * 2 ^ (63 - rem) = 2 ^ 64 := by rw [← pow_add]; congr 1; omega
      omega
    have hshl_eq : BitVec.ofNat 64 (hiB * 2 ^ (63 - (rem + 1)) + q) <<< 1 = BitVec.ofNat 64 (hiB' * 2 ^ (63 - rem) + 2 * q) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, pow_one, bv_ofNat_toNat_of_lt hx10_lt, bv_ofNat_toNat_of_lt hshl_lt]
      have h1 : (hiB * 2 ^ (63 - (rem + 1)) + q) * 2 = (hiB' * 2 ^ (63 - rem) + 2 * q) + bbit * 2 ^ 64 := by
        rw [hhiB_eq, hpow_hi]; calc
          ((bbit * 2 ^ (rem + 1) + hiB') * 2 ^ (63 - (rem + 1)) + q) * 2
            = hiB' * (2 * 2 ^ (63 - (rem + 1))) + 2 * q + bbit * (2 * (2 ^ (rem + 1) * 2 ^ (63 - (rem + 1)))) := by ring
          _ = hiB' * (2 * 2 ^ (63 - (rem + 1))) + 2 * q + bbit * 2 ^ 64 := by rw [hpow_split]; ring
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hshl_lt]
    have hr1_lt : 2 * r + bbit < 2 ^ 64 := by omega
    have hr1_bv : (BitVec.ofNat 64 r <<< 1) ||| BitVec.ofNat 64 bbit = BitVec.ofNat 64 (2 * r + bbit) := by
      rw [BitVec.or_comm, bv_or_shift_eq_add (by omega) (by decide) (by omega)]; congr 1; ring
    have hstPre := symRun_reloc uwDivPreS uwDivPrei (uw_sub hc hcb 17 5 uwDivPre (by decide) rfl rfl) st hpc
      (by simp [Result.obligs, uwDivPreS.res, Oblig.all])
    set u1 := uwDivPreS.res.st.toState st _ with hu1
    have hr1 : RegsPreserved [.x10, .x28, .x29] st u1 := SymState.regsPreserved (st := uwDivPreS.res.st) rfl st (uwDivPreS.res.pc.eval st + ((b + BitVec.ofNat 64 (4 * 17)) - 0x1000#64))
    have hm1 := SymState.memEq_of_nil (st := uwDivPreS.res.st) rfl st (uwDivPreS.res.pc.eval st + ((b + BitVec.ofNat 64 (4 * 17)) - 0x1000#64))
    set v := 2 * r + bbit
    have hu1_29 : u1.getReg .x29 = BitVec.ofNat 64 v := by
      simp only [hu1, SymState.toState_getReg, uwDivPreS.res, RegFile.get, E.eval, BinOp.eval, hx29, hx10,
        show (1#64 : Word).toNat % 64 = 1 from rfl, show (63#64 : Word).toNat % 64 = 63 from rfl, hbit_eq]
      exact hr1_bv
    have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 (hiB' * 2 ^ (63 - rem) + 2 * q) := by
      simp only [hu1, SymState.toState_getReg, uwDivPreS.res, RegFile.get, E.eval, BinOp.eval, hx10,
        show (1#64 : Word).toNat % 64 = 1 from rfl]
      exact hshl_eq
    have hu1_7 : u1.getReg .x7 = BitVec.ofNat 64 (rem + 2) := (hr1 .x7 (by decide)).trans hx7
    have hu1_12 : u1.getReg .x12 = BitVec.ofNat 64 d := (hr1 .x12 (by decide)).trans hx12
    have hstep_math :
        let r' := v % d; let q' := 2 * q + v / d
        let val' := r' * 2 ^ (rem + 1) + hiB'; let val := r * 2 ^ (rem + 2) + hiB
        val' % d = val % d ∧ q' * 2 ^ (rem + 1) + val' / d = q * 2 ^ (rem + 2) + val / d := by
      intro r' q' val' val
      have hval_eq : val = (v / d) * 2 ^ (rem + 1) * d + val' := by
        simp only [val, val', r']
        have hvd := (Nat.div_add_mod v d).symm
        have hpow2 : (2 : Nat) ^ (rem + 2) = 2 * 2 ^ (rem + 1) := by rw [pow_succ]; ring
        rw [hpow2, hhiB_eq]
        have hvdef : 2 * r + bbit = v := rfl
        calc r * (2 * 2 ^ (rem + 1)) + (bbit * 2 ^ (rem + 1) + hiB')
            = (2 * r + bbit) * 2 ^ (rem + 1) + hiB' := by ring
          _ = (d * (v / d) + v % d) * 2 ^ (rem + 1) + hiB' := by rw [hvdef, ← hvd]
          _ = (v / d) * 2 ^ (rem + 1) * d + (v % d * 2 ^ (rem + 1) + hiB') := by ring
      refine ⟨by rw [hval_eq, Nat.add_comm _ val', Nat.add_mul_mod_self_right], ?_⟩
      rw [hval_eq, Nat.add_comm _ val', Nat.add_mul_div_right _ _ hd0]
      simp only [q']; rw [show (2 : Nat) ^ (rem + 2) = 2 * 2 ^ (rem + 1) by rw [pow_succ]; ring]; ring
    have hreach : ∃ u2 k2, k2 ≤ 2 ∧ Steps image u1 k2 k2 u2 ∧ u2.pc = b + BitVec.ofNat 64 (4 * 24) ∧
        u2.getReg .x29 = BitVec.ofNat 64 (v % d) ∧
        u2.getReg .x10 = BitVec.ofNat 64 (hiB' * 2 ^ (63 - rem) + (2 * q + v / d)) ∧
        u2.getReg .x7 = BitVec.ofNat 64 (rem + 2) ∧ u2.getReg .x12 = BitVec.ofNat 64 d ∧
        RegsPreserved [.x10, .x29] u1 u2 ∧ ∀ a, u2.getMem a = u1.getMem a := by
      by_cases hvd : v < d
      · have hcmp : (BitVec.ofNat 64 v).ult (BitVec.ofNat 64 d) = true := by
          simp [BitVec.ult, bv_ofNat_toNat_of_lt hr1_lt, bv_ofNat_toNat_of_lt hd64, hvd]
        have hu1pc : u1.pc = b + BitVec.ofNat 64 (4 * 24) := by
          simp only [hu1, SymState.toState_pc, uwDivPreS.res, E.eval, BinOp.eval, CmpOp.eval,
            hx29, hx10, hx12, show (1#64 : Word).toNat % 64 = 1 from rfl,
            show (63#64 : Word).toNat % 64 = 63 from rfl, hbit_eq, hr1_bv, hcmp, ↓reduceIte]
          exact bv_reloc_off b _ _ _ rfl
        exact ⟨u1, 0, by omega, Steps.refl u1, hu1pc, by rw [hu1_29, Nat.mod_eq_of_lt hvd],
          by rw [hu1_10, Nat.div_eq_of_lt hvd, Nat.add_zero], hu1_7, hu1_12, RegsPreserved.refl _ _, fun _ => rfl⟩
      · have hcmp : (BitVec.ofNat 64 v).ult (BitVec.ofNat 64 d) = false := by
          simp [BitVec.ult, bv_ofNat_toNat_of_lt hr1_lt, bv_ofNat_toNat_of_lt hd64]; omega
        have hu1pc : u1.pc = b + BitVec.ofNat 64 (4 * 22) := by
          simp only [hu1, SymState.toState_pc, uwDivPreS.res, E.eval, BinOp.eval, CmpOp.eval,
            hx29, hx10, hx12, show (1#64 : Word).toNat % 64 = 1 from rfl,
            show (63#64 : Word).toNat % 64 = 63 from rfl, hbit_eq, hr1_bv, hcmp, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off b _ _ _ rfl
        have hstS := symRun_reloc uwDivSubS uwDivSubi (uw_sub hc hcb 22 2 uwDivSub (by decide) rfl rfl) u1 hu1pc
          (by simp [Result.obligs, uwDivSubS.res, Oblig.all])
        set u2 := uwDivSubS.res.st.toState u1 _ with hu2
        have hrS := SymState.regsPreserved (clob := [.x10, .x29]) (st := uwDivSubS.res.st) rfl u1 (uwDivSubS.res.pc.eval u1 + ((b + BitVec.ofNat 64 (4 * 22)) - 0x1000#64))
        have hvd_div : v / d = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        have hvd_mod : v % d = v - d := by have := (Nat.div_add_mod v d).symm; rw [hvd_div] at this; omega
        refine ⟨u2, 2, le_rfl, hstS, ?_, ?_, ?_, (hrS .x7 (by decide)).trans hu1_7, (hrS .x12 (by decide)).trans hu1_12,
          hrS, SymState.memEq_of_nil rfl u1 _⟩
        · simp only [hu2, SymState.toState_pc, uwDivSubS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
        · simp only [hu2, SymState.toState_getReg, uwDivSubS.res, RegFile.get, E.eval, BinOp.eval, hu1_29, hu1_12]
          rw [bv_ofNat_sub (by omega) hr1_lt, hvd_mod]
        · simp only [hu2, SymState.toState_getReg, uwDivSubS.res, RegFile.get, E.eval, BinOp.eval, hu1_10, hvd_div]
          have hlo_even : (hiB' * 2 ^ (63 - rem) + 2 * q) = 2 * (hiB' * 2 ^ (63 - (rem + 1)) + q) := by rw [hpow_hi]; ring
          have hor : (BitVec.ofNat 64 (hiB' * 2 ^ (63 - rem) + 2 * q) ||| 1#64 : Word) = BitVec.ofNat 64 (hiB' * 2 ^ (63 - rem) + (2 * q + 1)) := by
            have := bv_or_shift_eq_add (a := 1) (b := hiB' * 2 ^ (63 - (rem + 1)) + q) (k := 1) (by decide) (by decide) (by omega)
            rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, BitVec.or_comm,
              show BitVec.ofNat 64 (hiB' * 2 ^ (63 - (rem + 1)) + q) <<< 1 = BitVec.ofNat 64 (hiB' * 2 ^ (63 - rem) + 2 * q) by
                apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, pow_one, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt hshl_lt]; omega] at this
            rw [this]; congr 1; omega
          exact hor
    obtain ⟨u2, k2, hk2, hst2, hu2pc, hu2_29, hu2_10, hu2_7, hu2_12, hr2, hm2⟩ := hreach
    have hstT := symRun_reloc uwDivTailS uwDivTaili (uw_sub hc hcb 24 2 uwDivTail (by decide) rfl rfl) u2 hu2pc
      (by simp [Result.obligs, uwDivTailS.res, Oblig.all])
    set u3 := uwDivTailS.res.st.toState u2 _ with hu3
    have hr3 := SymState.regsPreserved (clob := [.x7]) (st := uwDivTailS.res.st) rfl u2 (uwDivTailS.res.pc.eval u2 + ((b + BitVec.ofNat 64 (4 * 24)) - 0x1000#64))
    have hm3 := SymState.memEq_of_nil (st := uwDivTailS.res.st) rfl u2 (uwDivTailS.res.pc.eval u2 + ((b + BitVec.ofNat 64 (4 * 24)) - 0x1000#64))
    have hdec : BitVec.ofNat 64 (rem + 2) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (rem + 1) := bv_add_neg_one (by omega)
    have hne0 : BitVec.ofNat 64 (rem + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
    have hu3pc : u3.pc = b + BitVec.ofNat 64 (4 * 17) := by
      simp only [hu3, SymState.toState_pc, uwDivTailS.res, E.eval, BinOp.eval, CmpOp.eval, hu2_7, hdec, bne_iff_ne, if_pos hne0]
      exact bv_reloc_off b _ _ _ rfl
    have hq'_lt : 2 * q + v / d < 2 ^ (63 - rem) := by
      have : v / d ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
      rw [hpow_hi]; omega
    obtain ⟨t, kT, cycT, hkT, hcycT, hstRest, htpc, ht29, ht10, hrT, hmT⟩ :=
      ih (by omega) (v % d) (2 * q + v / d) hiB' u3 (Nat.mod_lt _ hd0) hq'_lt hhiB'_lt hu3pc
        ((hr3 .x29 (by decide)).trans hu2_29)
        (by simp only [hu3, SymState.toState_getReg, uwDivTailS.res, RegFile.get, E.eval, BinOp.eval, hu2_7, hdec])
        ((hr3 .x10 (by decide)).trans hu2_10)
        ((hr3 .x12 (by decide)).trans hu2_12)
    refine ⟨t, 5 + k2 + 2 + kT, 5 + k2 + 2 + cycT, by omega, by omega,
      ((hstPre.trans hst2).trans hstT).trans hstRest, htpc,
      by rw [ht29, hstep_math.1], by rw [ht10, hstep_math.2],
      (((hr1.trans hr2 (c := [.x7, .x10, .x28, .x29]) (by decide) (by decide)).trans hr3 (fun _ h => h) (by decide)).trans hrT (fun _ h => h) (fun _ h => h)),
      fun a => by rw [hmT, hm3, hm2, hm1]⟩

theorem uwDiv_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 16)) {V d : Nat}
    (hd0 : 0 < d) (hd63 : d < 2 ^ 63) (hhi : V / 2 ^ 64 < d)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 V) (h29 : s.getReg .x29 = BitVec.ofNat 64 (V / 2 ^ 64))
    (h12 : s.getReg .x12 = BitVec.ofNat 64 d) :
    ∃ t k cyc, k ≤ 577 ∧ cyc ≤ 577 ∧ Steps image s k cyc t ∧
      t.pc = b + BitVec.ofNat 64 (4 * 26) ∧
      t.getReg .x10 = BitVec.ofNat 64 (V / d) ∧
      t.getReg .x29 = BitVec.ofNat 64 (V % d) ∧
      RegsPreserved [.x7, .x10, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hstI := symRun_reloc uwDivInitS uwDivIniti (uw_sub hc hcb 16 1 uwDivInit (by decide) rfl rfl) s hpc
    (by simp [Result.obligs, uwDivInitS.res, Oblig.all])
  set u1 := uwDivInitS.res.st.toState s _ with hu1
  have hrI : RegsPreserved [.x7] s u1 := SymState.regsPreserved (st := uwDivInitS.res.st) rfl s (uwDivInitS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 16)) - 0x1000#64))
  have hmI := SymState.memEq_of_nil (st := uwDivInitS.res.st) rfl s (uwDivInitS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 16)) - 0x1000#64))
  have hu1pc : u1.pc = b + BitVec.ofNat 64 (4 * 17) := by
    simp only [hu1, SymState.toState_pc, uwDivInitS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
  have hV_eq : V / 2 ^ 64 * 2 ^ 64 + V % 2 ^ 64 = V := by omega
  have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 (V % 2 ^ 64 * 2 ^ (63 - 63) + 0) := by
    rw [hrI .x10 (by decide), h10]; apply BitVec.eq_of_toNat_eq; simp
  obtain ⟨t, kL, cL, hkL, hcL, hstL, htpc, ht29, ht10, hrL, hmL⟩ :=
    div_loop hc hcb d hd0 hd63 63 (by decide) (V / 2 ^ 64) 0 (V % 2 ^ 64) u1
      hhi (by decide) (Nat.mod_lt _ (by positivity)) hu1pc
      ((hrI .x29 (by decide)).trans h29)
      (by simp [hu1, uwDivInitS.res, RegFile.get, E.eval]) hu1_10
      ((hrI .x12 (by decide)).trans h12)
  refine ⟨t, 1 + kL, 1 + cL, by omega, by omega, hstI.trans hstL, htpc, ?_, ?_,
    hrI.trans hrL (by decide) (fun _ h => h), fun a => (hmL a).trans (hmI a)⟩
  · rw [ht10]; exact congrArg (BitVec.ofNat 64) (by rw [Nat.zero_mul, Nat.zero_add, show V / 2 ^ 64 * 2 ^ 64 + V % 2 ^ 64 = V by omega])
  · rw [ht29]; exact congrArg (BitVec.ofNat 64) (by rw [show V / 2 ^ 64 * 2 ^ 64 + V % 2 ^ 64 = V by omega])

theorem uwGV_run (hEq : code = CODE_unrank_wotsV) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 26)) (hgp : s.getReg .x3 = 0x1000#64) : ∃ t, Steps image s 2 2 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 28) ∧
    t.getReg .x13 = BitVec.ofNat 64 0x1260 ∧ t.getReg .x14 = BitVec.ofNat 64 11 ∧
    RegsPreserved [.x13, .x14] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hsub : CodeAt image (b + BitVec.ofNat 64 (4 * 26)) uwG := by
    subst hEq
    have h1 := CodeAt.sub hc 26 2 (by decide)
    rw [show (CODE_unrank_wotsV.drop 26).take 2 = uwG by decide +kernel] at h1
    exact h1
  have h := symRun_reloc uwGs uwGi hsub s hpc (by simp [Result.obligs, uwGs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwGs.res, E.eval]),
    by simp [SymState.toState_getReg, uwGs.res, RegFile.get, E.eval, BinOp.eval, hgp],
    rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem uwHV_run (hEq : code = CODE_unrank_wotsV) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 29)) : ∃ t, Steps image s 3 3 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 32) ∧
    t.getReg .x10 = s.getReg .x29 ∧ t.getReg .x11 = s.getReg .x17 ∧ t.getReg .x14 = s.getReg .x20 - 11#64 ∧
    RegsPreserved [.x10, .x11, .x14] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hsub : CodeAt image (b + BitVec.ofNat 64 (4 * 29)) uwH := by
    subst hEq
    have h1 := CodeAt.sub hc 29 3 (by decide)
    rw [show (CODE_unrank_wotsV.drop 29).take 3 = uwH by decide +kernel] at h1
    exact h1
  have h := symRun_reloc uwHs uwHi hsub s hpc (by simp [Result.obligs, uwHs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwHs.res, E.eval]), rfl, rfl,
    sub_imm _ 11#64 0xfffffffffffffff5#64 (by decide), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
end


/-- The search for the sum of the left half. -/
theorem split_run {image : Image} {b : Word} {code : List (BitVec 32)} (hc : CodeAt image b code) (hcb : code = CODE_unrank_wotsV) {tbl w g V : Nat} (hw : w ≤ 54) (hg : g ≤ 11)
    (hV : V ≤ 445) (ht8 : tbl % 8 = 0) (htb : tbl ≤ 0x28000) : ∀ (fuel d r : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 4) →
    DpInMem s tbl w V → r < ∑ j ∈ Finset.range fuel, sc w g V (d + j) → r < 2 ^ 128 → d + fuel = V + 1 →
    s.getReg .x10 = BitVec.ofNat 64 r → s.getReg .x29 = BitVec.ofNat 64 (r / 2 ^ 64) →
    s.getReg .x11 = BitVec.ofNat 64 (ent tbl 11 d) → s.getReg .x17 = BitVec.ofNat 64 (ent tbl g (V - d)) →
    let x := find (sc w g V) fuel d r
    ∃ t k c, k ≤ 12 * (x.1 - d) + 7 ∧ c ≤ 18 * (x.1 - d) + 13 ∧ Steps image s k c t ∧
      t.pc = b + BitVec.ofNat 64 (4 * 16) ∧ t.getReg .x10 = BitVec.ofNat 64 x.2 ∧ t.getReg .x29 = BitVec.ofNat 64 (x.2 / 2 ^ 64) ∧
      t.getReg .x11 = BitVec.ofNat 64 (ent tbl 11 x.1) ∧ t.getReg .x17 = BitVec.ofNat 64 (ent tbl g (V - x.1)) ∧
      t.getReg .x12 = BitVec.ofNat 64 (cntW w g (V - x.1)) ∧
      RegsPreserved [.x5, .x7, .x10, .x11, .x12, .x15, .x17, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a
  | 0, _, _, _, _, _, hr, _, _, _, _, _, _ => by simp at hr
  | fuel + 1, d, r, s, hpc, hdp, hr, hr128, hf, h10, h29, h8, h9 => by
    intro x
    have he : ent tbl 11 d + 16 < 2 ^ 24 ∧ ent tbl 11 d % 8 = 0 ∧ ent tbl g (V - d) + 16 < 2 ^ 24 ∧ ent tbl g (V - d) % 8 = 0 ∧ 8 ≤ ent tbl g (V - d) := by
      unfold ent; omega
    obtain ⟨t1, k1, c1, hk1, hc1, s1, p1, a7, a15, a12, r1, m1⟩ := cmp_run hc hcb s hpc (x := cntW w 11 d) (y := cntW w g (V - d)) hr128
      (cnt_lt64 hw (by omega) _) (cnt_lt64 hw hg _) (by rw [h8]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega))
      (by rw [h9]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)) (by rw [h8]; exact hdp 11 (by omega) d (by omega))
      (by rw [h9]; exact hdp g hg (V - d) (by omega)) h10 h29
    change t1.pc = if r < sc w g V d then _ else _ at p1
    by_cases hlt : r < sc w g V d
    · have hx : x = (d, r) := by simp only [x]; rw [find, if_pos hlt]
      rw [if_pos hlt] at p1
      rw [hx]
      exact ⟨t1, k1, c1, by omega, by omega, s1, p1, (r1 _ (by decide)).trans h10, (r1 _ (by decide)).trans h29, (r1 _ (by decide)).trans h8,
        (r1 _ (by decide)).trans h9, a12, r1.mono (by decide), m1⟩
    · have hx : x = find (sc w g V) fuel (d + 1) (r - sc w g V d) := by simp only [x]; rw [find, if_neg hlt]
      rw [if_neg hlt] at p1
      have hr' := sum_shift hr hlt
      have hfu : fuel ≠ 0 := by rintro rfl; simp at hr'
      have hsp := find_spec _ _ _ _ hr'
      rw [← hx] at hsp
      obtain ⟨t2, s2, p2, b8, b9, b10, b29, r2, m2⟩ := uwD_run hc hcb t1 p1 (P := sc w g V d) (by omega) hr128 ((r1 _ (by decide)).trans h10)
        ((r1 _ (by decide)).trans h29) a7 a15
      rw [r1 .x11 (by decide), h8] at b8
      rw [r1 .x17 (by decide), h9, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_sub (by omega) (by omega)] at b9
      have H := split_run hc hcb hw hg hV ht8 htb fuel (d + 1) (r - sc w g V d) t2 p2 (fun i hi y hy => by rw [m2, m1]; exact hdp i hi y hy) hr' (by omega) (by omega)
        b10 b29 (b8.trans ((ofNat_add _ 8).trans (congrArg (BitVec.ofNat 64) (by unfold ent; omega))))
        (b9.trans (congrArg (BitVec.ofNat 64) (by unfold ent; omega)))
      rw [← hx] at H
      obtain ⟨t3, k3, c3, hk3, hc3, s3, p3, w10, w29, w8, w9, w12, r3, m3⟩ := H
      exact ⟨t3, _, _, by omega, by omega, (s1.trans s2).trans s3, p3, w10, w29, w8, w9, w12,
        (r1.trans r2 (c := [.x5, .x7, .x10, .x11, .x12, .x15, .x17, .x28, .x29]) (by decide) (by decide)).trans r3 (by decide) (by decide),
        fun a => by rw [m3, m2, m1]⟩

end V


/-! ### VerifyV (`unrank_runV` for 33w inlined `CODE_unrank_wotsV` + 13w `CODE_unrank_halfV`) -/

def unrankCycles (l : Nat) : Nat := 620 + 8 * htL l + 24 * htV l

theorem unrank_runV {image : Image} {b : Word} (hW : WotsAtV image b) (s : MachineState) (hpc : s.pc = b + WOTS_unrank_wotsV)
    (hx2 : s.getReg .x2 = 0x2000#64) (hgp : s.getReg .x3 = 0x1000#64) (l rk : Nat) (m : Word)
    (hl : l < 4) (hrk : rk < N_HTX l) (hm : VfMetaAt s m (l % 2)) (hm8 : m.toNat % 8 = 0)
    (hmhi : m.toNat + 64 ≤ MEMORY_BYTES) (hdp : DpInMem s (dpA l) (htW l) (htV l))
    (ha9 : s.getReg .x9 = m) (ha30 : s.getReg .x30 = BitVec.ofNat 64 rk) (ha29 : s.getReg .x29 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    ∃ t k cyc, k ≤ 11500 ∧ cyc ≤ unrankCycles l ∧ Steps image s k cyc t ∧
      (t.pc = b + WOTS_unrank_wotsV + 132#64 ∧ RegsPreserved (.x20 :: callerClob) s t ∧ MemEqOutside [(0x1260, 0x1260 + 8 * htL l)] s t) ∧
      t.getReg .x13 = BitVec.ofNat 64 (0x1260 + 8 * htL l) ∧ t.getReg .x20 = BitVec.ofNat 64 (htL l) ∧
      WDigs t (unrankWots l rk) (htL l) := by
  have hc := hW.unrank_wots
  have hh := hW.unrank_half
  have F : htW l ≤ 54 ∧ htV l ≤ 444 ∧ 10 ≤ htRight l ∧ htRight l ≤ 11 ∧ htL l = 11 + htRight l ∧ dpA l % 8 = 0 ∧ dpA l ≤ 0x28000 ∧ 0x10000 ≤ dpA l := by
    interval_cases l <;> decide
  obtain ⟨fw, fV, fg, fg', fL, f8, fb, flo⟩ := F
  obtain ⟨mr, ms, mx, mxr, mR, mq, mm, mU⟩ := split_math hl hrk
  have hRlt := cnt_right_lt hl (htV l - (find (sc (htW l) (htRight l) (htV l)) (htV l + 1) 0 rk).1)
  obtain ⟨t1, s1, p1, b8, b9, b20, b10, r1, m1⟩ := V.uwQ_run hc rfl s hpc hl hm hm8 hmhi ha9
  obtain ⟨t2, k2, c2, hk2, hc2, s2, p2, c10, c29, c8, c9, c12, r2, m2⟩ := V.split_run hc rfl fw fg' (Nat.le_succ_of_le fV) f8 fb (htV l + 1) 0 rk t1 p1
    (fun k hk x hx => by rw [m1]; exact hdp k hk x hx) ms mr (by omega) (b10.trans ha30) ((r1 .x29 (by decide)).trans ha29) b8 b9
  generalize find (sc (htW l) (htRight l) (htV l)) (htV l + 1) 0 rk = x at *
  generalize hRd : cntW (htW l) (htRight l) (htV l - x.1) = R at *
  have hx2_hi : x.2 / 2 ^ 64 < R := by
    have hlt : x.2 < 2 ^ 64 * R := lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul mR).mp mq)
      (Nat.mul_le_mul_right R (le_of_lt (cnt_lt64 fw (by omega) _)))
    omega
  obtain ⟨t5, k5, c5, hk5, hc5, s5, p5, i10, i29, r5, m5⟩ := V.uwDiv_run hc rfl t2 p2 mR hRlt hx2_hi c10 c29 c12
  obtain ⟨t6, s6, p6, j13, j14, r6, m6⟩ := V.uwGV_run hc rfl t5 rfl p5
    ((r5 .x3 (by decide)).trans ((r2 .x3 (by decide)).trans ((r1 .x3 (by decide)).trans hgp)))
  obtain ⟨t7, s7, p7, n1, r7, m7⟩ := V.call_run hc 28 (w := 0x318000ef#32) rfl rfl t6 p6
  have M7 : ∀ a, t7.getMem a = s.getMem a := fun a => by rw [m7, m6, m5, m2, m1]
  have x2_7 : t7.getReg .x2 = 0x2000#64 :=
    (r7 .x2 (by decide)).trans ((r6 .x2 (by decide)).trans ((r5 .x2 (by decide)).trans ((r2 .x2 (by decide)).trans ((r1 .x2 (by decide)).trans hx2))))
  obtain ⟨t8, s8, p8, o13, r8, m8, dg8⟩ := V.half_run hh fw fV f8 fb flo 11 x.1 (x.2 / R) 0x1260 t7 (p7.trans (addr_eq _ _ _ _ _ (by decide))) (by omega) (by omega)
    mx (fun k hk y hy => by rw [M7]; exact hdp k hk y hy) mq (by omega) (by omega) x2_7 ((r7 _ (by decide)).trans ((r6 _ (by decide)).trans i10))
    ((r7 _ (by decide)).trans ((r6 _ (by decide)).trans ((r5 _ (by decide)).trans c8)))
    ((r7 _ (by decide)).trans j13) ((r7 _ (by decide)).trans j14)
  rw [n1, bv_ret_align hc] at p8
  obtain ⟨t9, s9, p9, u10, u11, u14, r9, m9⟩ := V.uwHV_run hc rfl t8 rfl p8
  have k17 : t8.getReg .x17 = BitVec.ofNat 64 (ent (dpA l) (htRight l) (htV l - x.1)) := by
    rw [r8 .x17 (by decide), r7 .x17 (by decide), r6 .x17 (by decide), r5 .x17 (by decide), c9]
  have k20 : t8.getReg .x20 = BitVec.ofNat 64 (htL l) := by
    rw [r8 .x20 (by decide), r7 .x20 (by decide), r6 .x20 (by decide), r5 .x20 (by decide), r2 .x20 (by decide), b20]
  have k29 : t8.getReg .x29 = BitVec.ofNat 64 (x.2 % R) := by rw [r8 .x29 (by decide), r7 .x29 (by decide), r6 .x29 (by decide), i29]
  have u14' : t9.getReg .x14 = BitVec.ofNat 64 (htRight l) := by
    rw [u14, k20, show (11#64 : Word) = BitVec.ofNat 64 11 from rfl, bv_ofNat_sub (by omega) (by omega)]
    exact congrArg (BitVec.ofNat 64) (by omega)
  obtain ⟨t10, s10, p10, n1', r10, m10⟩ := V.call_run hc 32 (w := 0x308000ef#32) rfl rfl t9 p9
  have M10 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 88 ≤ a.toNat → t10.getMem a = s.getMem a := fun a ha => by
    rw [m10, m9, m8 a (fun q hq => by rw [List.mem_singleton.1 hq]; exact ha), M7]
  have x2_10 : t10.getReg .x2 = 0x2000#64 := (r10 .x2 (by decide)).trans ((r9 .x2 (by decide)).trans ((r8 .x2 (by decide)).trans x2_7))
  obtain ⟨t11, s11, p11, o13', r11, m11, dg11⟩ := V.half_run hh fw fV f8 fb flo (htRight l) (htV l - x.1) (x.2 % R) (0x1260 + 8 * 11) t10
    (p10.trans (addr_eq _ _ _ _ _ (by decide))) (by omega) fg' (by omega)
    (fun k hk y hy => by rw [M10 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact hdp k hk y hy) (by rw [hRd]; exact mm) (by omega) (by omega)
    x2_10 ((r10 _ (by decide)).trans (u10.trans k29)) ((r10 _ (by decide)).trans (u11.trans k17))
    ((r10 _ (by decide)).trans ((r9 _ (by decide)).trans o13)) ((r10 _ (by decide)).trans u14')
  rw [n1', bv_ret_align hc] at p11
  have M11 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 8 * htL l ≤ a.toNat → t11.getMem a = s.getMem a := fun a ha => by
    rw [m11 a (fun q hq => by rw [List.mem_singleton.1 hq]; simp only; omega), M10 a (by omega)]
  have R11 : RegsPreserved (.x20 :: callerClob) s t11 :=
    (((((((r1.trans r2 (c := .x20 :: callerClob) (by decide) (by decide)).trans r5
      (c := .x20 :: callerClob) (fun _ h => h) (by decide)).trans r6 (c := .x20 :: callerClob) (fun _ h => h) (by decide)).trans r7
      (c := .x20 :: callerClob) (fun _ h => h) (by decide)).trans r8 (c := .x20 :: callerClob) (fun _ h => h) (by decide)).trans r9
      (c := .x20 :: callerClob) (fun _ h => h) (by decide)).trans r10 (c := .x20 :: callerClob) (fun _ h => h) (by decide)).trans r11 (fun _ h => h) (by decide)
  have t11_20 : t11.getReg .x20 = BitVec.ofNat 64 (htL l) := by
    rw [r11 .x20 (by decide), r10 .x20 (by decide), r9 .x20 (by decide), k20]
  refine ⟨t11, _, _, ?_, ?_, (((((((s1.trans s2).trans s5).trans s6).trans s7).trans s8).trans s9).trans s10).trans s11,
    ⟨p11, R11, fun a ha => M11 a (ha _ List.mem_cons_self)⟩, ?_, t11_20, fun c hc' => ?_⟩
  · omega
  · unfold unrankCycles; omega
  · rw [o13']; exact congrArg (BitVec.ofNat 64) (by omega)
  · have hlen : (unrankHalf (htW l) 11 x.1 (x.2 / R)).length = 11 := (Scheme.Counts.unrankHalf_spec _ _ _ _ mq).1
    rw [mU, show (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) : Word) = BitVec.ofNat 64 (0x1260 + 8 * c) from ofNat_add _ _]
    by_cases h11 : c < 11
    · rw [List.getD_append _ _ _ _ (by omega), m11 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega),
        m10, m9, dg8 c h11]
    · obtain ⟨j, rfl⟩ : ∃ j, c = 11 + j := ⟨c - 11, by omega⟩
      rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.add_sub_cancel_left, ← dg11 j (by omega)]
      congr 2; omega



end ShrincsGolfCandidate.S2769.Machine.WDp

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.VmSafe

/-! ### VerifyV (24w `build_dp0_onlyV` + 33w inlined `unrank_wotsV` specs) -/

theorem buildDp_specD_V {image : Image} {b : Word} (hc : CodeAt image b CODE_build_dp0_onlyV) (s : MachineState) (hpc : s.pc = b) (l : Nat) (hl : l < 4)
    (hz : ∀ a : Word, dpA l ≤ a.toNat → a.toNat < dpA l + 0x18000 → s.getMem a = 0) (hx2 : s.getReg .x2 = 0x2000#64)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 (dpA l)) (ha1 : s.getReg .x11 = 11#64) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (htW l))
    (D : Nat) (hD : WDp.rowsCostV (htW l) 11 0 + 7 ≤ D) :
    ∃ t k cyc, k ≤ D ∧ cyc ≤ D ∧ Steps image s k cyc t ∧ Ret s t leafClob [(dpA l, dpA l + 0x18000)] ∧ DpInMem t (dpA l) (htW l) (htV l) :=
  let ⟨t, k, cyc, hk, hcyc, st, rt, dp, _⟩ := WDp.build_runV hc s hpc l hl hz hx2 ha0 ha1 ha2 D hD
  ⟨t, k, cyc, hk, hcyc, st, rt, dp⟩

theorem unrankWots_spec_costV {image : Image} {b : Word} (hW : WotsAtV image b) (s : MachineState) (hpc : s.pc = b + WOTS_unrank_wotsV) (l rk : Nat) (m : Word)
    (hl : l < 4) (hrk : rk < N_HTX l) (hm : VfMetaAt s m (l % 2)) (hm8 : m.toNat % 8 = 0)
    (hmhi : m.toNat + 64 ≤ MEMORY_BYTES) (hdp : DpInMem s (dpA l) (htW l) (htV l))
    (hx2 : s.getReg .x2 = 0x2000#64) (hgp : s.getReg .x3 = 0x1000#64)
    (ha9 : s.getReg .x9 = m) (ha30 : s.getReg .x30 = BitVec.ofNat 64 rk) (ha29 : s.getReg .x29 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    ∃ t k cyc, k ≤ 11500 ∧ cyc ≤ WDp.unrankCycles l ∧ Steps image s k cyc t ∧
      (t.pc = b + WOTS_unrank_wotsV + 132#64 ∧ RegsPreserved (.x20 :: callerClob) s t ∧ MemEqOutside [(0x1260, 0x1260 + 8 * htL l)] s t) ∧
      WDigs t (unrankWots l rk) (htL l) ∧ t.getReg .x13 = BitVec.ofNat 64 (0x1260 + 8 * htL l) ∧ t.getReg .x20 = BitVec.ofNat 64 (htL l) :=
  let ⟨t, k, cyc, hk, hcyc, st, rt, hx13, hx20, hwd⟩ := WDp.unrank_runV hW s hpc hx2 hgp l rk m hl hrk hm hm8 hmhi hdp ha9 ha30 ha29
  ⟨t, k, cyc, hk, hcyc, st, rt, hwd, hx13, hx20⟩


end ShrincsGolfCandidate.S2769.Machine
