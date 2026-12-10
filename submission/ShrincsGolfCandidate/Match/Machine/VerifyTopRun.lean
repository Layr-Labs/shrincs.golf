import ShrincsGolfCandidate.Match.Machine.VerifyTopBase
import ShrincsGolfCandidate.Match.Machine.Dig
import ShrincsGolfCandidate.Match.Machine.WotsDp
import ShrincsGolfCandidate.Match.Machine.WotsDpV
import ShrincsGolfCandidate.Match.Bind2Codec

/-! Verify-only `build_dp0_only` (`CODE_VF_build_dp0_v`: the 1 goes to `a6` and is stored from it, no `li t0, 1`): `WDp.V` with indices shifted by one. -/

/-! # Lane W: `build_dp0_only` -/

/-! Verify-only copy (`WDp.V`) of the 2,760 line (origin/master) routine proof, for the verify image's own `build_dp0_only` / `unrank_wots`. -/
namespace ShrincsGolfCandidate.S2769.Machine.WDp.V2


open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

private def dpI : List (BitVec 32) := CODE_VF_build_dp0_v.take 5
private def dpA' : List (BitVec 32) := (CODE_VF_build_dp0_v.drop 5).take 4
private def dpB : List (BitVec 32) := (CODE_VF_build_dp0_v.drop 9).take 1
private def dpC : List (BitVec 32) := (CODE_VF_build_dp0_v.drop 10).take 8
private def dp0 : List (BitVec 32) := (CODE_VF_build_dp0_v.drop 18).take 5
private def dp1 : List (BitVec 32) := (CODE_VF_build_dp0_v.drop 23).take 5
private def dpS : List (BitVec 32) := (CODE_VF_build_dp0_v.drop 28).take 4
private def dpK : List (BitVec 32) := (CODE_VF_build_dp0_v.drop 32).take 3
shrincs_block dpIs := symRun {} dpI 0x1000#64 30
shrincs_block dpAs := symRun {} dpA' 0x1000#64 30
shrincs_block dpBs := symRun {} dpB 0x1000#64 30
shrincs_block dpCs := symRun {} dpC 0x1000#64 30
shrincs_block dp0s := symRun {} dp0 0x1000#64 30
shrincs_block dp1s := symRun {} dp1 0x1000#64 30
shrincs_block dpSs := symRun {} dpS 0x1000#64 30
shrincs_block dpKs := symRun {} dpK 0x1000#64 30
private theorem dpIi : allPcIndep dpI = true := rfl
private theorem dpAi : allPcIndep dpA' = true := rfl
private theorem dpBi : allPcIndep dpB = true := rfl
private theorem dpCi : allPcIndep dpC = true := rfl
private theorem dp0i : allPcIndep dp0 = true := rfl
private theorem dp1i : allPcIndep dp1 = true := rfl
private theorem dpSi : allPcIndep dpS = true := rfl
private theorem dpKi : allPcIndep dpK = true := rfl

/-- Word `y` of row `i`; the entries start at word 64. -/
def cell (tbl i y : Nat) : Nat := tbl + 8192 * i + 8 * y

theorem mask2 : ∀ n < 512, ((BitVec.ofNat 64 n + 2#64) &&& 18446744073709551614#64) <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (8 * (n / 2 * 2 + 2)) := by
  decide +kernel

/-- Number of entries written in row `k + 1`. -/
def rowN (w V k : Nat) : Nat := min ((k + 1) * (w - 1)) V / 2 * 2 + 2

section
variable {image : Image} {b : Word} (hc : CodeAt image b CODE_VF_build_dp0_v) (s : MachineState)
include hc

theorem elem0 (hpc : s.pc = b + BitVec.ofNat 64 (4 * 18)) {P Q R : Nat} (h28 : s.getReg .x28 = BitVec.ofNat 64 P) (h30 : s.getReg .x30 = BitVec.ofNat 64 Q)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 R) (hP : P % 8 = 0 ∧ P + 32 ≤ MEMORY_BYTES) (hQ : Q % 8 = 0 ∧ Q + 32 ≤ MEMORY_BYTES)
    (hR : R % 8 = 0 ∧ R + 32 ≤ MEMORY_BYTES) : let v := s.getReg .x7 + s.getMem (BitVec.ofNat 64 (P + 0)) - s.getMem (BitVec.ofNat 64 (Q + 0))
    ∃ t, Steps image s 5 5 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 23) ∧ t.getReg .x7 = v ∧ RegsPreserved [.x5, .x6, .x7] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (R + 0) then v else s.getMem a := by
  intro v
  have e1 : s.getReg .x28 + 0#64 = BitVec.ofNat 64 (P + 0) := by rw [h28]; exact ofNat_add P 0
  have e2 : s.getReg .x30 + 0#64 = BitVec.ofNat 64 (Q + 0) := by rw [h30]; exact ofNat_add Q 0
  have e3 : s.getReg .x10 + 0#64 = BitVec.ofNat 64 (R + 0) := by rw [h10]; exact ofNat_add R 0
  have f1 : s.getReg .x28 = BitVec.ofNat 64 (P + 0) := h28
  have f2 : s.getReg .x30 = BitVec.ofNat 64 (Q + 0) := h30
  have h := symRun_reloc dp0s dp0i (CodeAt.sub hc 18 5 (by decide)) s hpc (by
    simp only [Result.obligs, dp0s.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e1, e2, e3]
    exact ⟨valid8 (by omega) (by omega), valid8 (by omega) (by omega), valid8 (by omega) (by omega)⟩)
  refine ⟨_, h, bv_reloc_off b _ _ _ (by simp [dp0s.res, E.eval]), ?_, SymState.regsPreserved rfl s _, fun a => ?_⟩
  · simp only [SymState.toState_getReg, dp0s.res, RegFile.get, E.eval, BinOp.eval, f1, f2]; rfl
  · simp only [SymState.toState_getMem, dp0s.res, memEval, Addr.eval, E.eval, BinOp.eval, f1, f2, e3]; rfl

theorem elem1 (hpc : s.pc = b + BitVec.ofNat 64 (4 * 23)) {P Q R : Nat} (h28 : s.getReg .x28 = BitVec.ofNat 64 P) (h30 : s.getReg .x30 = BitVec.ofNat 64 Q)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 R) (hP : P % 8 = 0 ∧ P + 32 ≤ MEMORY_BYTES) (hQ : Q % 8 = 0 ∧ Q + 32 ≤ MEMORY_BYTES)
    (hR : R % 8 = 0 ∧ R + 32 ≤ MEMORY_BYTES) : let v := s.getReg .x7 + s.getMem (BitVec.ofNat 64 (P + 8)) - s.getMem (BitVec.ofNat 64 (Q + 8))
    ∃ t, Steps image s 5 5 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 28) ∧ t.getReg .x7 = v ∧ RegsPreserved [.x5, .x6, .x7] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (R + 8) then v else s.getMem a := by
  intro v
  have e1 : s.getReg .x28 + 8#64 = BitVec.ofNat 64 (P + 8) := by rw [h28]; exact ofNat_add P 8
  have e2 : s.getReg .x30 + 8#64 = BitVec.ofNat 64 (Q + 8) := by rw [h30]; exact ofNat_add Q 8
  have e3 : s.getReg .x10 + 8#64 = BitVec.ofNat 64 (R + 8) := by rw [h10]; exact ofNat_add R 8
  have h := symRun_reloc dp1s dp1i (CodeAt.sub hc 23 5 (by decide)) s hpc (by
    simp only [Result.obligs, dp1s.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e1, e2, e3]
    exact ⟨valid8 (by omega) (by omega), valid8 (by omega) (by omega), valid8 (by omega) (by omega)⟩)
  refine ⟨_, h, bv_reloc_off b _ _ _ (by simp [dp1s.res, E.eval]), ?_, SymState.regsPreserved rfl s _, fun a => ?_⟩
  · simp only [SymState.toState_getReg, dp1s.res, RegFile.get, E.eval, BinOp.eval, e1, e2]; rfl
  · simp only [SymState.toState_getMem, dp1s.res, memEval, Addr.eval, E.eval, BinOp.eval, e1, e2, e3]; rfl

theorem dpI_run (hpc : s.pc = b) {tbl w : Nat} (h8 : tbl % 8 = 0) (ht : tbl ≤ 0x28000) (hw0 : 0 < w) (hw : w ≤ 54) (h10 : s.getReg .x10 = BitVec.ofNat 64 tbl)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 w) : ∃ t, Steps image s 5 5 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 5) ∧ t.getReg .x14 = BitVec.ofNat 64 (w - 1) ∧
      t.getReg .x15 = BitVec.ofNat 64 (8 * w) ∧ t.getReg .x16 = BitVec.ofNat 64 1 ∧ t.getReg .x17 = BitVec.ofNat 64 (cell tbl 0 64) ∧
      RegsPreserved leafClob s t ∧ t.getReg .x11 = s.getReg .x11 ∧ t.getReg .x13 = s.getReg .x13 ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (cell tbl 0 64) then 1#64 else s.getMem a := by
  have e : s.getReg .x10 + 512#64 = BitVec.ofNat 64 (cell tbl 0 64) := by rw [h10]; exact ofNat_add tbl 512
  have h := symRun_reloc dpIs dpIi (by have h := CodeAt.sub hc 0 5 (by decide); rwa [show b + BitVec.ofNat 64 (4 * 0) = b from BitVec.add_zero b] at h) s hpc (by
    simp only [Result.obligs, dpIs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e]
    exact valid8 (by unfold cell; omega) (by unfold cell MEMORY_BYTES; omega))
  refine ⟨_, h, bv_reloc_eq b _ _ rfl, ?_, ?_, rfl, e, SymState.regsPreserved rfl s _, rfl, rfl, fun a => ?_⟩
  · refine (sub_imm _ 1#64 18446744073709551615#64 (by decide)).trans ?_
    change s.getReg .x12 - 1#64 = _
    rw [h12]; exact bv_ofNat_sub hw0 (by omega)
  · simp only [SymState.toState_getReg, dpIs.res, RegFile.get, E.eval, BinOp.eval, h12]
    exact (bv_shl_ofNat_eq w 3 (by decide) (by omega)).trans (congrArg (BitVec.ofNat 64) (by omega))
  · simp only [SymState.toState_getMem, dpIs.res, memEval, Addr.eval, E.eval, e]

theorem dpHead (hpc : s.pc = b + BitVec.ofNat 64 (4 * 5)) {tbl w V k : Nat} (ht : tbl ≤ 0x28000) (hw : w ≤ 54) (hV : V ≤ 445) (hk : k ≤ 10)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 V) (h14 : s.getReg .x14 = BitVec.ofNat 64 (w - 1)) (h15 : s.getReg .x15 = BitVec.ofNat 64 (8 * w))
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (k + 1)) (h17 : s.getReg .x17 = BitVec.ofNat 64 (cell tbl k 64)) :
    ∃ t n c, n ≤ 13 ∧ c ≤ 16 ∧ Steps image s n c t ∧ t.pc = b + BitVec.ofNat 64 (4 * 18) ∧ t.getReg .x28 = BitVec.ofNat 64 (cell tbl k 64) ∧
      t.getReg .x30 = BitVec.ofNat 64 (cell tbl k (64 - w)) ∧ t.getReg .x10 = BitVec.ofNat 64 (cell tbl (k + 1) 64) ∧ t.getReg .x7 = BitVec.ofNat 64 0 ∧
      t.getReg .x29 = BitVec.ofNat 64 (cell tbl (k + 1) 64) ∧ t.getReg .x31 = BitVec.ofNat 64 (cell tbl k (64 + rowN w V k)) ∧
      RegsPreserved [.x5, .x7, .x10, .x28, .x29, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hp : (k + 1) * (w - 1) ≤ 11 * 53 := Nat.mul_le_mul (by omega) (by omega)
  -- the larger of the two counts
  have h1 := symRun_reloc dpAs dpAi (CodeAt.sub hc 5 4 (by decide)) s hpc (by simp [Result.obligs, dpAs.res, Oblig.all])
  have p1 : (dpAs.res.st.toState s (dpAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 5) - 0x1000#64))).pc =
      if (s.getReg .x16 * s.getReg .x14).ult (s.getReg .x13) = true then b + BitVec.ofNat 64 (4 * 10) else b + BitVec.ofNat 64 (4 * 9) :=
    br_pc (x := 4116#64) (y := 4112#64) rfl (by decide) (by decide)
  have a5 : (dpAs.res.st.toState s (dpAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 5) - 0x1000#64))).getReg .x5 = s.getReg .x16 * s.getReg .x14 := rfl
  have a29 : (dpAs.res.st.toState s (dpAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 5) - 0x1000#64))).getReg .x29 = s.getReg .x17 + 8192#64 := rfl
  have r1 : RegsPreserved [.x5, .x29, .x30] s _ := SymState.regsPreserved (st := dpAs.res.st) rfl s (dpAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 5) - 0x1000#64))
  have m1 := SymState.memEq_of_nil (st := dpAs.res.st) rfl s (dpAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 5) - 0x1000#64))
  have hst : dpAs.res.steps = 4 ∧ dpAs.res.cycles = 7 := ⟨rfl, rfl⟩
  rw [hst.1, hst.2] at h1
  generalize dpAs.res.st.toState s (dpAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 5) - 0x1000#64)) = t at *
  rw [h16, h14, bv_ofNat_mul] at a5 p1
  rw [h13, ofNat_ult (by omega) (by omega)] at p1
  simp only [decide_eq_true_eq] at p1
  have mid : ∃ u n, n ≤ 1 ∧ Steps image t n n u ∧ u.pc = b + BitVec.ofNat 64 (4 * 10) ∧ u.getReg .x5 = BitVec.ofNat 64 (min ((k + 1) * (w - 1)) V) ∧
      RegsPreserved [.x5] t u ∧ ∀ a, u.getMem a = t.getMem a := by
    by_cases hlt : (k + 1) * (w - 1) < V
    · rw [if_pos hlt] at p1
      exact ⟨t, 0, by omega, Steps.refl t, p1, by rw [a5, min_eq_left hlt.le], RegsPreserved.refl _ _, fun _ => rfl⟩
    · rw [if_neg hlt] at p1
      have h2 := symRun_reloc dpBs dpBi (CodeAt.sub hc 9 1 (by decide)) t p1 (by simp [Result.obligs, dpBs.res, Oblig.all])
      refine ⟨_, 1, le_rfl, h2, bv_reloc_off b _ _ _ (by simp [dpBs.res, E.eval]), ?_, SymState.regsPreserved rfl t _, SymState.memEq_of_nil rfl t _⟩
      change t.getReg .x13 = _
      rw [r1 .x13 (by decide), h13, min_eq_right (by omega)]
  obtain ⟨u, n, hn, s2, p2, b5, r2, m2⟩ := mid
  have u17 : u.getReg .x17 = BitVec.ofNat 64 (cell tbl k 64) := by rw [r2 .x17 (by decide), r1 .x17 (by decide), h17]
  have u15 : u.getReg .x15 = BitVec.ofNat 64 (8 * w) := by rw [r2 .x15 (by decide), r1 .x15 (by decide), h15]
  have u29 : u.getReg .x29 = BitVec.ofNat 64 (cell tbl (k + 1) 64) := by
    rw [r2 .x29 (by decide), a29, h17]; exact (ofNat_add _ 8192).trans (congrArg (BitVec.ofNat 64) (by unfold cell; omega))
  have h3 := symRun_reloc dpCs dpCi (CodeAt.sub hc 10 8 (by decide)) u p2 (by simp [Result.obligs, dpCs.res, Oblig.all])
  refine ⟨_, _, _, ?_, ?_, (h1.trans s2).trans h3, bv_reloc_off b _ _ _ (by simp [dpCs.res, E.eval]), u17, ?_, u29, rfl, u29, ?_,
    (r1.trans r2 (c := [.x5, .x7, .x10, .x28, .x29, .x30, .x31]) (by decide) (by decide)).trans
      (SymState.regsPreserved (clob := [.x5, .x7, .x10, .x28, .x29, .x30, .x31]) rfl u _) (fun _ h => h) (fun _ h => h),
    fun a => (SymState.memEq_of_nil rfl u _ a).trans ((m2 a).trans (m1 a))⟩
  · change 4 + n + 8 ≤ 13; omega
  · change 7 + n + 8 ≤ 16; omega
  · simp only [SymState.toState_getReg, dpCs.res, RegFile.get, E.eval, BinOp.eval, u17, u15]
    rw [bv_ofNat_sub (by unfold cell; omega) (by unfold cell; omega)]
    exact congrArg (BitVec.ofNat 64) (by unfold cell; omega)
  · simp only [SymState.toState_getReg, dpCs.res, RegFile.get, E.eval, BinOp.eval, u17, b5]
    refine (congrArg (BitVec.ofNat 64 (cell tbl k 64) + ·) (mask2 _ (by omega))).trans ?_
    rw [ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by unfold cell rowN; omega)

theorem dpS_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 28)) : ∃ t, Steps image s 4 4 t ∧
    t.pc = (if (s.getReg .x28 + 16#64).ult (s.getReg .x31) = true then b + BitVec.ofNat 64 (4 * 18) else b + BitVec.ofNat 64 (4 * 32)) ∧
    t.getReg .x10 = s.getReg .x10 + 16#64 ∧ t.getReg .x28 = s.getReg .x28 + 16#64 ∧ t.getReg .x30 = s.getReg .x30 + 16#64 ∧
    RegsPreserved [.x10, .x28, .x30] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc dpSs dpSi (CodeAt.sub hc 28 4 (by decide)) s hpc (by simp [Result.obligs, dpSs.res, Oblig.all])
  exact ⟨_, h, br_pc (x := 4056#64) (y := 4112#64) rfl (by decide) (by decide), rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem dpK_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 32)) : ∃ t, Steps image s 3 3 t ∧
    t.pc = (if (!(s.getReg .x11).ult (s.getReg .x16 + 1#64)) = true then b + BitVec.ofNat 64 (4 * 5) else b + BitVec.ofNat 64 (4 * 35)) ∧
    t.getReg .x17 = s.getReg .x29 ∧ t.getReg .x16 = s.getReg .x16 + 1#64 ∧ RegsPreserved [.x16, .x17] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc dpKs dpKi (CodeAt.sub hc 32 3 (by decide)) s hpc (by simp [Result.obligs, dpKs.res, Oblig.all])
  exact ⟨_, h, br_pc (x := 3988#64) (y := 4108#64) rfl (by decide) (by decide), rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
end

end ShrincsGolfCandidate.S2769.Machine.WDp.V2


/-! # Lane W: the loops of `build_dp0_only` -/

/-! Verify-only copy (`WDp.V`) of the 2,760 line (origin/master) routine proof, for the verify image's own `build_dp0_only` / `unrank_wots`. -/
namespace ShrincsGolfCandidate.S2769.Machine.WDp.V2


open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-- Rows `0, ..., k` and the first `n` entries of row `k + 1` are written; the rest is zero. -/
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
theorem fill_step {tbl w N k n : Nat} (ht : tbl ≤ 0x28000) (hw0 : 0 < w) (hw : w ≤ 54) (hN : N ≤ 448) (hk : k ≤ 10) (hn : n < N) {s t : MachineState}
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

def sumClob : List Reg := [.x5, .x6, .x7, .x10, .x28, .x30]

section
variable {image : Image} {b : Word} (hc : CodeAt image b CODE_VF_build_dp0_v) {tbl w N k : Nat} (h8 : tbl % 8 = 0) (ht : tbl ≤ 0x28000) (hw0 : 0 < w) (hw : w ≤ 54)
  (hN : N ≤ 448) (hk : k ≤ 10)
include hc h8 ht hw0 hw hN hk

/-- Two entries. -/
theorem pair_run {M : Nat} (hMN : M ≤ N) (n : Nat) (hn : n + 2 ≤ M) (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 18)) (hf : Filled tbl w N k n s)
    (h7 : s.getReg .x7 = BitVec.ofNat 64 (run w k n)) (h28 : s.getReg .x28 = BitVec.ofNat 64 (cell tbl k (64 + n)))
    (h30 : s.getReg .x30 = BitVec.ofNat 64 (cell tbl k (64 + n - w))) (h10 : s.getReg .x10 = BitVec.ofNat 64 (cell tbl (k + 1) (64 + n)))
    (h31 : s.getReg .x31 = BitVec.ofNat 64 (cell tbl k (64 + M))) :
    ∃ t, Steps image s 14 14 t ∧ t.pc = (if n + 2 < M then b + BitVec.ofNat 64 (4 * 18) else b + BitVec.ofNat 64 (4 * 32)) ∧ Filled tbl w N k (n + 2) t ∧
      t.getReg .x7 = BitVec.ofNat 64 (run w k (n + 2)) ∧ t.getReg .x28 = BitVec.ofNat 64 (cell tbl k (64 + (n + 2))) ∧
      t.getReg .x30 = BitVec.ofNat 64 (cell tbl k (64 + (n + 2) - w)) ∧ t.getReg .x10 = BitVec.ofNat 64 (cell tbl (k + 1) (64 + (n + 2))) ∧
      RegsPreserved sumClob s t ∧ MemEqOutside [(tbl, tbl + 0x18000)] s t := by
  have bP : cell tbl k (64 + n) % 8 = 0 ∧ cell tbl k (64 + n) + 32 ≤ MEMORY_BYTES := by unfold cell MEMORY_BYTES; omega
  have bQ : cell tbl k (64 + n - w) % 8 = 0 ∧ cell tbl k (64 + n - w) + 32 ≤ MEMORY_BYTES := by unfold cell MEMORY_BYTES; omega
  have bR : cell tbl (k + 1) (64 + n) % 8 = 0 ∧ cell tbl (k + 1) (64 + n) + 32 ≤ MEMORY_BYTES := by unfold cell MEMORY_BYTES; omega
  have aP : ∀ j, cell tbl k (64 + n) + 8 * j = cell tbl k (64 + (n + j)) := fun j => by unfold cell; omega
  have aQ : ∀ j, cell tbl k (64 + n - w) + 8 * j = cell tbl k (64 + (n + j) - w) := fun j => by unfold cell; omega
  have aR : ∀ j, cell tbl (k + 1) (64 + n) + 8 * j = cell tbl (k + 1) (64 + (n + j)) := fun j => by unfold cell; omega
  obtain ⟨t0, s0, p0, v0, r0, m0⟩ := elem0 hc s hpc h28 h30 h10 bP bQ bR
  rw [aR 0] at m0
  obtain ⟨e0, f0, o0⟩ := fill_step ht hw0 hw hN hk (by omega) hf (by rw [h7, aP 0, aQ 0]; rfl) m0
  obtain ⟨t1, s1, p1, v1, r1, m1⟩ := elem1 hc t0 p0 ((r0 _ (by decide)).trans h28) ((r0 _ (by decide)).trans h30) ((r0 _ (by decide)).trans h10) bP bQ bR
  rw [aR 1] at m1
  obtain ⟨e1, f1, o1⟩ := fill_step ht hw0 hw hN hk (by omega) f0 (by rw [v0, e0, aP 1, aQ 1]) m1
  have id3 : ∀ r ∈ [Reg.x5, .x6, .x7], r ∈ [Reg.x5, .x6, .x7] := fun _ h => h
  have R1 := r0.trans r1 id3 id3
  obtain ⟨t4, s4, p4, w10, w28, w30, r4, m4⟩ := dpS_run hc t1 p1
  rw [R1 .x28 (by decide), h28, show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl, ofNat_add, aP 2] at w28 p4
  rw [R1 .x31 (by decide), h31, ofNat_ult (by unfold cell; omega) (by unfold cell; omega)] at p4
  rw [R1 .x30 (by decide), h30, show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl, ofNat_add, aQ 2] at w30
  rw [R1 .x10 (by decide), h10, show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl, ofNat_add, aR 2] at w10
  refine ⟨t4, ((s0.trans s1).trans s4), ?_, fun i hi y hy => (m4 _).trans (f1 i hi y hy), (r4 _ (by decide)).trans (v1.trans e1), w28, w30, w10,
    R1.trans r4 (by decide) (by decide), fun a ha => (m4 a).trans ((o1 a ha).trans (o0 a ha))⟩
  rw [p4]
  exact if_congr (by rw [decide_eq_true_eq]; unfold cell; omega) rfl rfl

/-- One row: `M = n + 2 (c + 1)` entries. -/
theorem sum_run {M : Nat} (hMN : M ≤ N) : ∀ (c n : Nat) (s : MachineState), n + 2 * (c + 1) = M → s.pc = b + BitVec.ofNat 64 (4 * 18) → Filled tbl w N k n s →
    s.getReg .x7 = BitVec.ofNat 64 (run w k n) → s.getReg .x28 = BitVec.ofNat 64 (cell tbl k (64 + n)) →
    s.getReg .x30 = BitVec.ofNat 64 (cell tbl k (64 + n - w)) → s.getReg .x10 = BitVec.ofNat 64 (cell tbl (k + 1) (64 + n)) →
    s.getReg .x31 = BitVec.ofNat 64 (cell tbl k (64 + M)) →
    ∃ t, Steps image s (14 * (c + 1)) (14 * (c + 1)) t ∧ t.pc = b + BitVec.ofNat 64 (4 * 32) ∧ Filled tbl w N k M t ∧
      RegsPreserved sumClob s t ∧ MemEqOutside [(tbl, tbl + 0x18000)] s t := by
  intro c
  induction c with
  | zero =>
    intro n s hM hpc hf h7 h28 h30 h10 h31
    obtain ⟨t, s1, p1, f1, -, -, -, -, r1, m1⟩ := pair_run hc h8 ht hw0 hw hN hk hMN n (by omega) s hpc hf h7 h28 h30 h10 h31
    rw [if_neg (by omega)] at p1
    exact ⟨t, s1, p1, (show n + 2 = M by omega) ▸ f1, r1, m1⟩
  | succ c ih =>
    intro n s hM hpc hf h7 h28 h30 h10 h31
    obtain ⟨t, s1, p1, f1, g7, g28, g30, g10, r1, m1⟩ := pair_run hc h8 ht hw0 hw hN hk hMN n (by omega) s hpc hf h7 h28 h30 h10 h31
    rw [if_pos (by omega)] at p1
    obtain ⟨u, s2, p2, f2, r2, m2⟩ := ih (n + 2) t (by omega) p1 f1 g7 g28 g30 g10 ((r1 _ (by decide)).trans h31)
    exact ⟨u, (s1.trans s2).of_eq (by omega) (by omega), p2, f2, r1.trans r2 (fun _ h => h) (fun _ h => h), m1.trans m2⟩
end

/-- Cycles of the rows `k + 1, ..., k + c`. -/
def rowsCost (w V : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | c + 1, k => 19 + 7 * rowN w V k + rowsCost w V c (k + 1)

/-- The row loop. -/
theorem rows_run {image : Image} {b : Word} (hc : CodeAt image b CODE_VF_build_dp0_v) {tbl w V : Nat} (h8 : tbl % 8 = 0) (ht : tbl ≤ 0x28000) (hw0 : 0 < w)
    (hw : w ≤ 54) (hV : V ≤ 445) : ∀ (c k : Nat) (s : MachineState), k + c = 10 → s.pc = b + BitVec.ofNat 64 (4 * 5) → Filled tbl w (V / 2 * 2 + 2) k 0 s →
    s.getReg .x11 = BitVec.ofNat 64 11 → s.getReg .x13 = BitVec.ofNat 64 V → s.getReg .x14 = BitVec.ofNat 64 (w - 1) → s.getReg .x15 = BitVec.ofNat 64 (8 * w) →
    s.getReg .x16 = BitVec.ofNat 64 (k + 1) → s.getReg .x17 = BitVec.ofNat 64 (cell tbl k 64) →
    ∃ t n cyc, n ≤ rowsCost w V (c + 1) k ∧ cyc ≤ rowsCost w V (c + 1) k ∧ Steps image s n cyc t ∧ t.pc = b + BitVec.ofNat 64 (4 * 35) ∧
      Filled tbl w (V / 2 * 2 + 2) 11 0 t ∧ RegsPreserved leafClob s t ∧ MemEqOutside [(tbl, tbl + 0x18000)] s t ∧
      t.getReg .x11 = BitVec.ofNat 64 11 := by
  have row : ∀ (k : Nat) (s : MachineState), k ≤ 10 → s.pc = b + BitVec.ofNat 64 (4 * 5) → Filled tbl w (V / 2 * 2 + 2) k 0 s →
      s.getReg .x11 = BitVec.ofNat 64 11 → s.getReg .x13 = BitVec.ofNat 64 V → s.getReg .x14 = BitVec.ofNat 64 (w - 1) → s.getReg .x15 = BitVec.ofNat 64 (8 * w) →
      s.getReg .x16 = BitVec.ofNat 64 (k + 1) → s.getReg .x17 = BitVec.ofNat 64 (cell tbl k 64) →
      ∃ t n cyc, n ≤ 19 + 7 * rowN w V k ∧ cyc ≤ 19 + 7 * rowN w V k ∧ Steps image s n cyc t ∧
        t.pc = (if k < 10 then b + BitVec.ofNat 64 (4 * 5) else b + BitVec.ofNat 64 (4 * 35)) ∧ Filled tbl w (V / 2 * 2 + 2) (k + 1) 0 t ∧
        t.getReg .x16 = BitVec.ofNat 64 (k + 1 + 1) ∧ t.getReg .x17 = BitVec.ofNat 64 (cell tbl (k + 1) 64) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x16, .x17, .x28, .x29, .x30, .x31] s t ∧ MemEqOutside [(tbl, tbl + 0x18000)] s t := by
    intro k s hk hpc hf h11 h13 h14 h15 h16 h17
    obtain ⟨t1, n1, c1, hn1, hc1, s1, p1, a28, a30, a10, a7, a29, a31, r1, m1⟩ := dpHead hc s hpc ht hw hV hk h13 h14 h15 h16 h17
    have hle : rowN w V k ≤ V / 2 * 2 + 2 := by unfold rowN; omega
    obtain ⟨t2, s2, p2, f2, r2, m2⟩ := sum_run hc h8 ht hw0 hw (N := V / 2 * 2 + 2) (by omega) hk hle (min ((k + 1) * (w - 1)) V / 2) 0 t1 (by unfold rowN; omega) p1
      (fun i hi y hy => (m1 _).trans (hf i hi y hy)) a7 a28 a30 a10 a31
    obtain ⟨t3, s3, p3, b17, b16, r3, m3⟩ := dpK_run hc t2 p2
    rw [r2 .x16 (by decide), r1 .x16 (by decide), h16, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, ofNat_add] at b16 p3
    rw [r2 .x11 (by decide), r1 .x11 (by decide), h11, ofNat_ult (by omega) (by omega)] at p3
    refine ⟨t3, _, _, ?_, ?_, (s1.trans s2).trans s3, ?_, fun i hi y hy => ?_, b16, b17.trans ((r2 _ (by decide)).trans a29),
      (r1.trans r2 (c := [.x5, .x6, .x7, .x10, .x16, .x17, .x28, .x29, .x30, .x31]) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide),
      fun a ha => (m3 a).trans ((m2 a ha).trans (m1 a))⟩
    · unfold rowN; omega
    · unfold rowN; omega
    · rw [p3]
      exact if_congr (by rw [Bool.not_eq_true', decide_eq_false_iff_not]; omega) rfl rfl
    · rw [m3, f2 i hi y hy]
      by_cases e : i = k + 1 ∧ 64 + rowN w V k ≤ y
      · -- beyond the largest sum
        obtain ⟨rfl, hy'⟩ := e
        rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩, cnt_zero w (k + 1) _ (by unfold rowN at hy'; omega)]
      · exact if_congr (by omega) rfl rfl
  intro c
  induction c with
  | zero =>
    intro k s hk hpc hf h11 h13 h14 h15 h16 h17
    obtain ⟨t, n, cyc, hn, hcyc, s1, p1, f1, -, -, r1, m1⟩ := row k s (by omega) hpc hf h11 h13 h14 h15 h16 h17
    obtain rfl : k = 10 := by omega
    exact ⟨t, n, cyc, hn, hcyc, s1, p1, f1, r1.mono (by decide), m1, (r1 _ (by decide)).trans h11⟩
  | succ c ih =>
    intro k s hk hpc hf h11 h13 h14 h15 h16 h17
    obtain ⟨t, n, cyc, hn, hcyc, s1, p1, f1, g16, g17, r1, m1⟩ := row k s (by omega) hpc hf h11 h13 h14 h15 h16 h17
    rw [if_pos (by omega)] at p1
    obtain ⟨u, n', cyc', hn', hcyc', s2, p2, f2, r2, m2, x2⟩ := ih (k + 1) t (by omega) p1 f1 ((r1 _ (by decide)).trans h11) ((r1 _ (by decide)).trans h13)
      ((r1 _ (by decide)).trans h14) ((r1 _ (by decide)).trans h15) g16 g17
    refine ⟨u, _, _, ?_, ?_, s1.trans s2, p2, f2, r1.trans r2 (by decide) (fun _ h => h), m1.trans m2, x2⟩ <;> rw [rowsCost] <;> omega

theorem build_run {image : Image} {b : Word} (hc : CodeAt image b CODE_VF_build_dp0_v) (s : MachineState) (hpc : s.pc = b) (l : Nat) (hl : l < 4)
    (hz : ∀ a : Word, dpA l ≤ a.toNat → a.toNat < dpA l + 0x18000 → s.getMem a = 0) (ha0 : s.getReg .x10 = BitVec.ofNat 64 (dpA l))
    (ha1 : s.getReg .x11 = 11#64) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (htW l)) (ha3 : s.getReg .x13 = BitVec.ofNat 64 (htV l))
    (D : Nat) (hD : rowsCost (htW l) (htV l) 11 0 + 50 ≤ D) :
    ∃ t k cyc, k ≤ D ∧ cyc ≤ D ∧ Steps image s k cyc t ∧ Ret s t leafClob [(dpA l, dpA l + 0x18000)] ∧ DpInMem t (dpA l) (htW l) (htV l) ∧
      t.getReg .x11 = 11#64 := by
  obtain ⟨fw0, fw, fV, f8, fb⟩ : 0 < htW l ∧ htW l ≤ 54 ∧ htV l ≤ 445 ∧ dpA l % 8 = 0 ∧ dpA l ≤ 0x28000 := by
    interval_cases l <;> decide
  generalize dpA l = tbl at *
  generalize htW l = w at *
  generalize htV l = V at *
  obtain ⟨t1, s1, p1, a14, a15, a16, a17, r1, a11, a13, m1⟩ := dpI_run hc s hpc f8 fb fw0 fw ha0 ha2
  have f1 : Filled tbl w (V / 2 * 2 + 2) 0 0 t1 := fun i hi y hy => by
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
  obtain ⟨t2, n, cyc, hn, hcyc, s2, p2, f2, r2, m2, x2⟩ := rows_run hc f8 fb fw0 fw fV 10 0 t1 (by omega) p1 f1 (a11.trans ha1) (a13.trans ha3) a14 a15 a16 a17
  simp only [Nat.reduceAdd] at hn hcyc
  have s3 := Steps.of_ret hc 35 rfl t2 p2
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

end ShrincsGolfCandidate.S2769.Machine.WDp.V2


/-!
# The verify program, from its end to its start

Each lemma runs the program from one block to the exit, with the rest of the ideal verifier.
-/

namespace ShrincsGolfCandidate.S2769.Machine.VerifyTopP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-- The program stands at an exit call with answer `ok`. -/
def Done (t : MachineState) (ok : Bool) : Prop :=
  fetch verifyImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = if ok then 0#64 else 1#64

theorem ecall_atS (k : Nat) (h : CODE_vf_start[k]? = some 0x00000073#32) (t : MachineState) (hpc : t.pc = PV k) :
    fetch verifyImage t = some (.base .ECALL) := by
  rw [CodeAt.fetch_at codeAt_VF_vf_start k _ h t hpc, decode_ecall]

theorem ecall_at (k : Nat) (h : CODE_VF_tail[k]? = some 0x00000073#32) (t : MachineState) (hpc : t.pc = PT k) :
    fetch verifyImage t = some (.base .ECALL) := by
  rw [CodeAt.fetch_at codeAt_VF_VF_tail k _ h t hpc, decode_ecall]

theorem fail_run (s : MachineState) (hpc : s.pc = PT 10) : Sim s (pure false) 3 3 Done :=
  Sim.steps (blkT v97 (by decide) s hpc trivial) 2 (by decide) (by decide)
    (Sim.steps (blkT v94 (by decide) _ rfl trivial) 1 (by decide) (by decide) (Sim.pure ⟨ecall_at 9 rfl _ rfl, rfl, rfl⟩))

theorem beq_two {k pk : PublicKey} : (k == pk) =
    (decide (k.extractLsb' 0 64 = pk.extractLsb' 0 64) && decide (k.extractLsb' 64 64 = pk.extractLsb' 64 64)) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h : i < 64
    · have := congrArg (fun x => x.getLsbD i) h1
      simpa [hi, h] using this
    · have := congrArg (fun x => x.getLsbD (i - 64)) h2
      simpa [hi, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega] using this

/-- The public key that the last hash gives, where the program reads it. -/
def KeyAt (s : MachineState) (k : PublicKey) : Prop := s.getMem 0x1040#64 = k.extractLsb' 0 64 ∧ s.getMem 0x1048#64 = k.extractLsb' 64 64

theorem cmp_run (s : MachineState) (hpc : s.pc = PT 0) (raw : PublicKey) (pk : PublicKey) (hh : KeyAt s raw) (hk : PkInMem s pk) :
    Sim s (pure (raw == pk)) 11 11 Done := by
  have e0 : s.getMem 4160#64 = raw.extractLsb' 0 64 := hh.1
  have e1 : s.getMem 4168#64 = raw.extractLsb' 64 64 := hh.2
  have p1 : (v86.res.toState s).pc = if (s.getMem 4160#64 != s.getMem 32#64) then PT 10 else PT 4 := rfl
  rw [e0, hk.1] at p1
  rw [beq_two]
  refine Sim.steps (blkT v86 (by decide) s hpc trivial) 5 (by decide) (by decide) (n := 6) (K := 6) ?_
  by_cases h0 : raw.extractLsb' 0 64 = pk.extractLsb' 0 64
  · rw [if_neg (by simp [h0])] at p1
    refine (Sim.steps (blkT v91 (by decide) _ p1 (show accessValid 4168#64 8 = true by decide)) 5 (by decide) (by decide) (Sim.pure ⟨ecall_at 9 rfl _ rfl, rfl, ?_⟩)).mono (by decide) (by decide)
    have hx : (v91.res.toState (v86.res.toState s)).getReg .x10 = if BitVec.ult 0#64 (s.getMem 4168#64 ^^^ s.getMem 40#64) then 1#64 else 0#64 := rfl
    rw [hx, e1, hk.2, decide_eq_true h0, Bool.true_and]
    by_cases h1 : raw.extractLsb' 64 64 = pk.extractLsb' 64 64
    · rw [h1, BitVec.xor_self]; simp [h1]
    · have hne : raw.extractLsb' 64 64 ^^^ pk.extractLsb' 64 64 ≠ 0#64 := fun h => h1 (by
        have := congrArg (· ^^^ pk.extractLsb' 64 64) h
        simpa [BitVec.xor_assoc] using this)
      have hlt : BitVec.ult 0#64 (raw.extractLsb' 64 64 ^^^ pk.extractLsb' 64 64) = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_true_eq]
        exact Nat.pos_of_ne_zero fun h => hne (BitVec.eq_of_toNat_eq (by simpa using h))
      simp [h1, hlt]
  · rw [if_pos (by simp [h0])] at p1
    rw [decide_eq_false h0, Bool.false_and]
    exact (fail_run _ p1).mono (by decide) (by decide)

/-- Return address. -/
theorem rpc {t u : MachineState} (k : Nat) (h : t.pc = u.getReg .x1 &&& ~~~1#64) (hx : u.getReg .x1 = PV k) (d : PV k &&& ~~~1#64 = PV k) : t.pc = PV k := by
  rw [h, hx, d]
theorem rpcB {t u : MachineState} (k : Nat) (h : t.pc = u.getReg .x1 &&& ~~~1#64) (hx : u.getReg .x1 = PB k) (d : PB k &&& ~~~1#64 = PB k) : t.pc = PB k := by
  rw [h, hx, d]

/-- What stays true all the way. -/
structure Fr (pk : PublicKey) (s : MachineState) : Prop where
  x2 : s.getReg .x2 = BitVec.ofNat 64 RO_R0
  ro : RodataAt s
  pk : PkInMem s pk
  mt : CodeW.Dig.M.MidTabAt s

variable {pk : PublicKey}

theorem Fr.next {s t : MachineState} (h : Fr pk s) (h2 : t.getReg .x2 = s.getReg .x2) {ws : List (Nat × Nat)} (hm : MemEqOutside ws s t)
    (d : disj roR ws = true) (d' : disj ioR ws = true) : Fr pk t :=
  ⟨h2.trans h.x2, ro_keep h.ro (eqOn hm d), pk_keep h.pk (eqOn hm d'), mt_keep h.mt (eqOn hm d)⟩
theorem Fr.same {s t : MachineState} (h : Fr pk s) (h2 : t.getReg .x2 = s.getReg .x2) (hm : ∀ a, t.getMem a = s.getMem a) : Fr pk t :=
  h.next h2 (ws := []) (fun a _ => hm a) rfl rfl
theorem Fr.stk {s : MachineState} (h : Fr pk s) (n : Nat) : stk s n = (RO_R0 - n, RO_R0) := by
  unfold S2795.Machine.Specs.stk; rw [h.x2]; rfl
theorem Fr.ok {s : MachineState} (h : Fr pk s) {n : Nat} (hn : n ≤ 300) : StackOK s n := by
  unfold StackOK; rw [h.x2, bv_ofNat_toNat_of_lt (by decide)]
  refine ⟨by decide, ?_, by decide⟩
  unfold RO_R0; omega
theorem Fr.hi {s : MachineState} (h : Fr pk s) : (s.getReg .x2).toNat ≤ RODATA_LO := by rw [h.x2]; decide

/-- Answer after the four layers. -/
def final (pk : PublicKey) (o : Option PublicKey) : Bool := match o with | none => false | some k => k == pk

/-- `ht_verify` and the comparison with the public key. `bgs_verify` runs into it, the two nodes where it left them; it leaves for
the comparison or for the failing exit by itself. -/
theorem ht_run (HT : HtSpec) (s : MachineState) (hpc : s.pc = VF_PC_ht_verify) (gd : GoodDigest) (p : ParsedSig) (top : Nat) (m : Node × Node) (hf : Fr pk s)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * 2 ^ mBit 3 1 < MERKLE_RADIX) (hsl : SlotsInMem s gd.pos p) (hat : TopSlot s top) (hdp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l))
    (h22 : s.getReg .x22 = 0x30a0#64) (hL : NodeRegs s .x10 .x11 .x12 m.1) (hR : NodeRegs s .x13 .x14 .x15 m.2) :
    Sim s (layersM gd.pos p top 3 0 m >>= fun o => pure (final pk o)) 112019 110019 Done := by
  have h := HT s gd p top m hpc hp hb hf.ro hsig hgd hsl hat hdp (hf.ok (by decide)) hf.hi h22 hL hR
  refine Sim.mono (n := 112011) (K := 110011) ?_ (by decide) (by decide)
  refine Sim.bind (n := 112000) (K := 110000) (n' := 11) (K' := 11)
    (P := fun t r => match r with | none => t.pc = PT 10 | some raw => t.pc = PT 0 ∧ PkInMem t pk ∧ KeyAt t raw)
    (SimRun.conseq h le_rfl ?_) ?_
  · rintro t r c ⟨⟨-, h3⟩, h4, h5⟩ _
    rw [hf.stk] at h3
    refine ⟨?_, h4.1⟩
    cases r with
    | none => exact Eq.trans h5 (by decide)
    | some raw => exact ⟨Eq.trans h5.1 (by decide), pk_keep hf.pk (eqOn h3 (by decide)), h5.2⟩
  · rintro t r h3
    cases r with
    | none => exact (fail_run _ h3).mono (by decide) (by decide)
    | some raw => exact cmp_run _ h3.1 raw pk h3.2.2 h3.2.1

/-- Memory where the counting tables go. -/
def Zero (s : MachineState) (b : Nat) : Prop := ∀ a : Word, b ≤ a.toNat → a.toNat < b + 0x18000 → s.getMem a = 0

/-- `bgs_verify`, with the two tables already built: it leaves them alone and runs into `ht_verify`, its two nodes as they are. -/
theorem bgs_run (HT : HtSpec) (s : MachineState) (hpc : s.pc = PB 9) (gd : GoodDigest) (p : ParsedSig) (top : Nat) (hf : Fr pk s)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * 2 ^ mBit 3 1 < MERKLE_RADIX) (hsl : SlotsInMem s gd.pos p) (hat : TopSlot s top)
    (hdp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) :
    Sim s (ftsVerifyM gd p >>= fun m => layersM gd.pos p top 3 0 m >>= fun o => pure (final pk o)) 143020 140020 Done := by
  refine Sim.mono (n := 143019) (K := 140019) ?_ (by decide) (by decide)
  generalize s = u at *
  have fu : Fr pk u := hf.same rfl fun _ => rfl
  have su : SigInMem u p := sig_keep hsig fun _ _ => rfl
  have du : DigMem u gd := dg_keep hgd fun _ _ => rfl
  have lu : SlotsInMem u gd.pos p := slots_keep hsl fun _ _ => rfl
  have au : TopSlot u top := top_keep hat fun _ _ => rfl
  have hdu : ∀ l < 4, DpInMem u (dpA l) (htW l) (htV l) := hdp
  have hn : p.non 4 < 128 := by
    rw [ParsedSig.non, dif_pos (by decide)]; exact lt_trans (hp.2.1 4) (by decide)
  have h := bgsVerify_spec u (hpc.trans (by decide)) gd p fu.ro su du lu hp.2.2.2.2.2.2 hn (fu.ok (by decide)) fu.hi
  refine Sim.bind (n := 31000) (K := 30000) (n' := 112019) (K' := 110019)
    (P := fun t r => t.pc = VF_PC_ht_verify ∧ t.getReg .x2 = u.getReg .x2 ∧ MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1260), (RO_R0 - 144, RO_R0)] u t ∧
      NodeRegs t .x10 .x11 .x12 r.1 ∧ NodeRegs t .x13 .x14 .x15 r.2 ∧ t.getReg .x22 = 0x30a0#64)
    (SimRun.conseq h le_rfl ?_) ?_
  · rintro t r c ⟨⟨h1, h2, h3, h7⟩, h4, h5, h6⟩ _
    rw [fu.stk] at h3
    exact ⟨⟨h1, h2 .x2 (by decide), h3, h4, h5, h7⟩, h6.1⟩
  · rintro t r ⟨h1, h2, h3, h4, h5, h22⟩
    have d0 : DpInMem t 0x28000 54 443 := dp_keep (s := u) (hdu 0 (by decide)) (eqOn h3 (by decide)) (by decide) (by decide)
    have d1 : DpInMem t 0x10000 43 399 := dp_keep (s := u) (hdu 1 (by decide)) (eqOn h3 (by decide)) (by decide) (by decide)
    refine ht_run HT t h1 gd p top r (fu.next h2 h3 (by decide) (by decide)) hp (sig_keep su (eqOn h3 (by decide))) (dg_keep du (eqOn h3 (by decide)))
      hb (slots_keep lu (eqOn h3 (by decide))) (top_keep au (eqOn h3 (by decide))) (fun l hl => ?_) h22 h4 h5
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl
    exacts [d0, d1, d0, d1]

/-- The two tables, then `bgs_verify`. -/
theorem dp_run (HT : HtSpec) (s : MachineState) (hpc : s.pc = PB 0) (gd : GoodDigest) (p : ParsedSig) (top : Nat) (hf : Fr pk s)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * 2 ^ mBit 3 1 < MERKLE_RADIX) (hsl : SlotsInMem s gd.pos p) (hat : TopSlot s top)
    (z1 : Zero s 0x10000) (z2 : Zero s 0x28000) :
    Sim s (ftsVerifyM gd p >>= fun m => layersM gd.pos p top 3 0 m >>= fun o => pure (final pk o)) 185436 182436 Done := by
  refine Sim.steps (blkB v62 (by decide) s hpc trivial) 11 (by decide) (by decide) (n := 185425) (K := 182425) ?_
  set u := v62.res.toState s
  have fu : Fr pk u := hf.same rfl fun _ => rfl
  obtain ⟨t, k, c, hk, hc, hst, ⟨h1, h2, h3⟩, h4, h11⟩ := WDp.V2.build_run codeAt_VF_build_dp0_only u rfl 1 (by decide) z1 rfl rfl rfl rfl 19300 (by decide)
  refine Sim.steps hst 19300 hk hc (n := 166125) (K := 163125) ?_
  replace h3 : MemEqOutside [(0x10000, 0x28000)] u t := h3
  have ft := fu.next (h2 .x2 (by decide)) h3 (by decide) (by decide)
  refine Sim.steps (blkB v73 (by decide) t (rpcB 5 h1 rfl (by decide)) trivial) 5 (by decide) (by decide) (n := 166120) (K := 163120) ?_
  set v := v73.res.toState t
  have fv : Fr pk v := ft.same rfl fun _ => rfl
  have z2' : Zero v 0x28000 := zero_keep z2 (eqOn (t := t) (s := u) h3 (by decide))
  obtain ⟨w, k', c', hk', hc', hst', ⟨g1, g2, g3⟩, g4, _⟩ := WDp.V2.build_run codeAt_VF_build_dp0_only v rfl 0 (by decide) z2' rfl ((show v.getReg .x11 = t.getReg .x11 from rfl).trans h11) rfl rfl 23100 (by decide)
  refine Sim.steps hst' 23100 hk' hc' (n := 143020) (K := 140020) ?_
  replace g3 : MemEqOutside [(0x28000, 0x40000)] v w := g3
  have e1 : MemEqOutside [(0x10000, 0x40000)] u w := fun a ha => by
    have := ha _ (List.mem_singleton.mpr rfl)
    exact (g3 a (by simp only [List.mem_singleton, forall_eq]; omega)).trans (h3 a (by simp only [List.mem_singleton, forall_eq]; omega))
  have d1 : DpInMem w 0x10000 43 399 := dp_keep (s := v) h4 (eqOn g3 (by decide)) (by decide) (by decide)
  refine bgs_run HT w (rpcB 9 g1 rfl (by decide)) gd p top (fv.next (g2 .x2 (by decide)) g3 (by decide) (by decide)) hp (sig_keep (s := u) (sig_keep hsig fun _ _ => rfl) (eqOn e1 (by decide)))
    (dg_keep (s := u) (dg_keep hgd fun _ _ => rfl) (eqOn e1 (by decide))) hb (slots_keep (s := u) (slots_keep hsl fun _ _ => rfl) (eqOn e1 (by decide))) (top_keep (s := u) (top_keep hat fun _ _ => rfl) (eqOn e1 (by decide)))
    (fun l hl => ?_)
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl
  exacts [g4, d1, g4, d1]

end ShrincsGolfCandidate.S2769.Machine.VerifyTopP
