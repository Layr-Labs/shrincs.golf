import ShrincsGolfCandidate.Match.Machine.WotsDpRows
import ShrincsGolfCandidate.Match.Machine.ImgSign

/-! # Lane W (Sign): 1x `CODE_SG_build_dp0_only` -/

namespace ShrincsGolfCandidate.S2769.Machine.WDp1x

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.WDp

set_option maxRecDepth 8000

private def dpI1 : List (BitVec 32) := CODE_SG_build_dp0_only.take 7
private def dpA1 : List (BitVec 32) := (CODE_SG_build_dp0_only.drop 7).take 3
private def dpB1 : List (BitVec 32) := (CODE_SG_build_dp0_only.drop 10).take 1
private def dpC1 : List (BitVec 32) := (CODE_SG_build_dp0_only.drop 11).take 7
private def dpE1 : List (BitVec 32) := (CODE_SG_build_dp0_only.drop 18).take 9
private def dpK1 : List (BitVec 32) := (CODE_SG_build_dp0_only.drop 27).take 3
shrincs_block dpI1s := symRun {} dpI1 0x1000#64 30
shrincs_block dpA1s := symRun {} dpA1 0x1000#64 30
shrincs_block dpB1s := symRun {} dpB1 0x1000#64 30
shrincs_block dpC1s := symRun {} dpC1 0x1000#64 30
shrincs_block dpE1s := symRun {} dpE1 0x1000#64 30
shrincs_block dpK1s := symRun {} dpK1 0x1000#64 30
private theorem dpI1i : allPcIndep dpI1 = true := rfl
private theorem dpA1i : allPcIndep dpA1 = true := rfl
private theorem dpB1i : allPcIndep dpB1 = true := rfl
private theorem dpC1i : allPcIndep dpC1 = true := rfl
private theorem dpE1i : allPcIndep dpE1 = true := rfl
private theorem dpK1i : allPcIndep dpK1 = true := rfl

/-- Number of entries written in row `k + 1` by the 1x loop. -/
def rowN1 (w V k : Nat) : Nat := min ((k + 1) * (w - 1)) V + 1

def sum1Clob : List Reg := [.x5, .x6, .x7, .x10, .x28]

theorem dpI1_run {image : Image} {b : Word} (hc : CodeAt image b CODE_SG_build_dp0_only) (s : MachineState) (hpc : s.pc = b)
    {tbl w : Nat} (h8 : tbl % 8 = 0) (ht : tbl ≤ 0x28000) (hw0 : 0 < w) (hw : w ≤ 54) (h10 : s.getReg .x10 = BitVec.ofNat 64 tbl)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 w) : ∃ t, Steps image s 7 7 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 7) ∧ t.getReg .x14 = BitVec.ofNat 64 (w - 1) ∧
      t.getReg .x15 = BitVec.ofNat 64 (8 * w) ∧ t.getReg .x16 = BitVec.ofNat 64 1 ∧ t.getReg .x17 = BitVec.ofNat 64 (cell tbl 0 64) ∧
      t.getReg .x30 = 8192#64 ∧ RegsPreserved leafClob s t ∧ t.getReg .x11 = s.getReg .x11 ∧ t.getReg .x13 = s.getReg .x13 ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (cell tbl 0 64) then 1#64 else s.getMem a := by
  have e : s.getReg .x10 + 512#64 = BitVec.ofNat 64 (cell tbl 0 64) := by rw [h10]; exact ofNat_add tbl 512
  have h := symRun_reloc dpI1s dpI1i (by have h := CodeAt.sub hc 0 7 (by decide); rwa [show b + BitVec.ofNat 64 (4 * 0) = b from BitVec.add_zero b] at h) s hpc (by
    simp only [Result.obligs, dpI1s.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e]
    exact valid8 (by unfold cell; omega) (by unfold cell MEMORY_BYTES; omega))
  refine ⟨_, h, bv_reloc_eq b _ _ rfl, ?_, ?_, rfl, e, rfl, SymState.regsPreserved rfl s _, rfl, rfl, fun a => ?_⟩
  · refine (sub_imm _ 1#64 18446744073709551615#64 (by decide)).trans ?_
    change s.getReg .x12 - 1#64 = _
    rw [h12]; exact bv_ofNat_sub hw0 (by omega)
  · simp only [SymState.toState_getReg, dpI1s.res, RegFile.get, E.eval, BinOp.eval, h12]
    exact (bv_shl_ofNat_eq w 3 (by decide) (by omega)).trans (congrArg (BitVec.ofNat 64) (by omega))
  · simp only [SymState.toState_getMem, dpI1s.res, memEval, Addr.eval, E.eval, e]

theorem dpHead1 {image : Image} {b : Word} (hc : CodeAt image b CODE_SG_build_dp0_only) (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 7))
    {tbl w V k : Nat} (ht : tbl ≤ 0x28000) (hw : w ≤ 54) (hV : V ≤ 445) (hk : k ≤ 10)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 V) (h14 : s.getReg .x14 = BitVec.ofNat 64 (w - 1)) (h15 : s.getReg .x15 = BitVec.ofNat 64 (8 * w))
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (k + 1)) (h17 : s.getReg .x17 = BitVec.ofNat 64 (cell tbl k 64)) (h30 : s.getReg .x30 = 8192#64) :
    ∃ t n c, n ≤ 11 ∧ c ≤ 14 ∧ Steps image s n c t ∧ t.pc = b + BitVec.ofNat 64 (4 * 18) ∧ t.getReg .x28 = BitVec.ofNat 64 (cell tbl k 64) ∧
      t.getReg .x6 = BitVec.ofNat 64 (cell tbl k (64 - w)) ∧ t.getReg .x10 = BitVec.ofNat 64 (cell tbl (k + 1) 64) ∧ t.getReg .x7 = BitVec.ofNat 64 0 ∧
      t.getReg .x29 = BitVec.ofNat 64 (cell tbl (k + 1) 64) ∧ t.getReg .x31 = BitVec.ofNat 64 (cell tbl k (64 + rowN1 w V k)) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hp : (k + 1) * (w - 1) ≤ 11 * 53 := Nat.mul_le_mul (by omega) (by omega)
  have h1 := symRun_reloc dpA1s dpA1i (CodeAt.sub hc 7 3 (by decide)) s hpc (by simp [Result.obligs, dpA1s.res, Oblig.all])
  have p1 : (dpA1s.res.st.toState s (dpA1s.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 7) - 0x1000#64))).pc =
      if (s.getReg .x16 * s.getReg .x14).ult (s.getReg .x13) = true then b + BitVec.ofNat 64 (4 * 11) else b + BitVec.ofNat 64 (4 * 10) :=
    br_pc (x := 4112#64) (y := 4108#64) rfl (by decide) (by decide)
  have a5 : (dpA1s.res.st.toState s (dpA1s.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 7) - 0x1000#64))).getReg .x5 = s.getReg .x16 * s.getReg .x14 := rfl
  have a29 : (dpA1s.res.st.toState s (dpA1s.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 7) - 0x1000#64))).getReg .x29 = s.getReg .x17 + s.getReg .x30 := rfl
  have r1 : RegsPreserved [.x5, .x29] s _ := SymState.regsPreserved (st := dpA1s.res.st) rfl s (dpA1s.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 7) - 0x1000#64))
  have m1 := SymState.memEq_of_nil (st := dpA1s.res.st) rfl s (dpA1s.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 7) - 0x1000#64))
  have hst : dpA1s.res.steps = 3 ∧ dpA1s.res.cycles = 6 := ⟨rfl, rfl⟩
  rw [hst.1, hst.2] at h1
  generalize dpA1s.res.st.toState s (dpA1s.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 7) - 0x1000#64)) = t at *
  rw [h16, h14, bv_ofNat_mul] at a5 p1
  rw [h13, ofNat_ult (by omega) (by omega)] at p1
  simp only [decide_eq_true_eq] at p1
  have mid : ∃ u n, n ≤ 1 ∧ Steps image t n n u ∧ u.pc = b + BitVec.ofNat 64 (4 * 11) ∧ u.getReg .x5 = BitVec.ofNat 64 (min ((k + 1) * (w - 1)) V) ∧
      RegsPreserved [.x5] t u ∧ ∀ a, u.getMem a = t.getMem a := by
    by_cases hlt : (k + 1) * (w - 1) < V
    · rw [if_pos hlt] at p1
      exact ⟨t, 0, by omega, Steps.refl t, p1, by rw [a5, min_eq_left hlt.le], RegsPreserved.refl _ _, fun _ => rfl⟩
    · rw [if_neg hlt] at p1
      have h2 := symRun_reloc dpB1s dpB1i (CodeAt.sub hc 10 1 (by decide)) t p1 (by simp [Result.obligs, dpB1s.res, Oblig.all])
      refine ⟨_, 1, le_rfl, h2, bv_reloc_off b _ _ _ (by simp [dpB1s.res, E.eval]), ?_, SymState.regsPreserved rfl t _, SymState.memEq_of_nil rfl t _⟩
      change t.getReg .x13 = _
      rw [r1 .x13 (by decide), h13, min_eq_right (by omega)]
  obtain ⟨u, n, hn, s2, p2, b5, r2, m2⟩ := mid
  have u17 : u.getReg .x17 = BitVec.ofNat 64 (cell tbl k 64) := by rw [r2 .x17 (by decide), r1 .x17 (by decide), h17]
  have u15 : u.getReg .x15 = BitVec.ofNat 64 (8 * w) := by rw [r2 .x15 (by decide), r1 .x15 (by decide), h15]
  have u29 : u.getReg .x29 = BitVec.ofNat 64 (cell tbl (k + 1) 64) := by
    rw [r2 .x29 (by decide), a29, h17, h30]; exact (ofNat_add _ 8192).trans (congrArg (BitVec.ofNat 64) (by unfold cell; omega))
  have h3 := symRun_reloc dpC1s dpC1i (CodeAt.sub hc 11 7 (by decide)) u p2 (by simp [Result.obligs, dpC1s.res, Oblig.all])
  refine ⟨_, _, _, ?_, ?_, (h1.trans s2).trans h3, bv_reloc_off b _ _ _ (by simp [dpC1s.res, E.eval]), u17, ?_, u29, rfl, u29, ?_,
    (r1.trans r2 (c := [.x5, .x6, .x7, .x10, .x28, .x29, .x31]) (by decide) (by decide)).trans
      (SymState.regsPreserved (clob := [.x5, .x6, .x7, .x10, .x28, .x29, .x31]) rfl u _) (fun _ h => h) (fun _ h => h),
    fun a => (SymState.memEq_of_nil rfl u _ a).trans ((m2 a).trans (m1 a))⟩
  · change 3 + n + 7 ≤ 11; omega
  · change 6 + n + 7 ≤ 14; omega
  · simp only [SymState.toState_getReg, dpC1s.res, RegFile.get, E.eval, BinOp.eval, u17, u15]
    rw [bv_ofNat_sub (by unfold cell; omega) (by unfold cell; omega)]
    exact congrArg (BitVec.ofNat 64) (by unfold cell; omega)
  · simp only [SymState.toState_getReg, dpC1s.res, RegFile.get, E.eval, BinOp.eval, u17, b5]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, ofNat_add,
      show ((3#64 : Word).toNat % 64) = 3 from rfl, bv_shl_ofNat_eq _ 3 (by decide) (by omega), ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by unfold cell rowN1; omega)

theorem dpK1_run {image : Image} {b : Word} (hc : CodeAt image b CODE_SG_build_dp0_only) (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 27)) :
    ∃ t, Steps image s 3 3 t ∧
      t.pc = (if (!(s.getReg .x11).ult (s.getReg .x16 + 1#64)) = true then b + BitVec.ofNat 64 (4 * 7) else b + BitVec.ofNat 64 (4 * 30)) ∧
      t.getReg .x17 = s.getReg .x29 ∧ t.getReg .x16 = s.getReg .x16 + 1#64 ∧ RegsPreserved [.x16, .x17] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc dpK1s dpK1i (CodeAt.sub hc 27 3 (by decide)) s hpc (by simp [Result.obligs, dpK1s.res, Oblig.all])
  exact ⟨_, h, br_pc (x := 4016#64) (y := 4108#64) rfl (by decide) (by decide), rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem step1_run {image : Image} {b : Word} (hc : CodeAt image b CODE_SG_build_dp0_only) {tbl w N k M : Nat} (h8 : tbl % 8 = 0) (ht : tbl ≤ 0x28000)
    (hw0 : 0 < w) (hw : w ≤ 54) (hN : N ≤ 448) (hk : k ≤ 10) (hMN : M ≤ N) (n : Nat) (hn : n < M) (s : MachineState)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 18)) (hf : Filled tbl w N k n s)
    (h7 : s.getReg .x7 = BitVec.ofNat 64 (run w k n)) (h28 : s.getReg .x28 = BitVec.ofNat 64 (cell tbl k (64 + n)))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 (cell tbl k (64 + n - w))) (h10 : s.getReg .x10 = BitVec.ofNat 64 (cell tbl (k + 1) (64 + n)))
    (h31 : s.getReg .x31 = BitVec.ofNat 64 (cell tbl k (64 + M))) :
    ∃ t, Steps image s 9 9 t ∧ t.pc = (if n + 1 < M then b + BitVec.ofNat 64 (4 * 18) else b + BitVec.ofNat 64 (4 * 27)) ∧ Filled tbl w N k (n + 1) t ∧
      t.getReg .x7 = BitVec.ofNat 64 (run w k (n + 1)) ∧ t.getReg .x28 = BitVec.ofNat 64 (cell tbl k (64 + (n + 1))) ∧
      t.getReg .x6 = BitVec.ofNat 64 (cell tbl k (64 + (n + 1) - w)) ∧ t.getReg .x10 = BitVec.ofNat 64 (cell tbl (k + 1) (64 + (n + 1))) ∧
      RegsPreserved sum1Clob s t ∧ MemEqOutside [(tbl, tbl + 0x18000)] s t := by
  have e1 : s.getReg .x28 + 0#64 = BitVec.ofNat 64 (cell tbl k (64 + n)) := by rw [h28, BitVec.add_zero]
  have e2 : s.getReg .x6 + 0#64 = BitVec.ofNat 64 (cell tbl k (64 + n - w)) := by rw [h6, BitVec.add_zero]
  have e3 : s.getReg .x10 + 0#64 = BitVec.ofNat 64 (cell tbl (k + 1) (64 + n)) := by rw [h10, BitVec.add_zero]
  have h := symRun_reloc dpE1s dpE1i (CodeAt.sub hc 18 9 (by decide)) s hpc (by
    simp only [Result.obligs, dpE1s.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e1, e2, e3]
    exact ⟨valid8 (by unfold cell; omega) (by unfold cell MEMORY_BYTES; omega),
      valid8 (by unfold cell; omega) (by unfold cell MEMORY_BYTES; omega),
      valid8 (by unfold cell; omega) (by unfold cell MEMORY_BYTES; omega)⟩)
  set t := dpE1s.res.st.toState s (dpE1s.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 18) - 0x1000#64))
  let v := s.getReg .x7 + s.getMem (BitVec.ofNat 64 (cell tbl k (64 + n))) - s.getMem (BitVec.ofNat 64 (cell tbl k (64 + n - w)))
  have hv7 : t.getReg .x7 = v := by simp only [t, SymState.toState_getReg, dpE1s.res, RegFile.get, E.eval, BinOp.eval, h28, h6]; rfl
  have hm : ∀ a, t.getMem a = if a = BitVec.ofNat 64 (cell tbl (k + 1) (64 + n)) then v else s.getMem a := fun a => by
    simp only [t, SymState.toState_getMem, dpE1s.res, memEval, Addr.eval, E.eval, BinOp.eval, h28, h6, e3]; rfl
  obtain ⟨ev, ft, ot⟩ := fill_step ht hw0 hw hN hk (by omega) hf (by dsimp [v]; rw [h7]) hm
  have p1 : t.pc = if (s.getReg .x28 + 8#64).ult (s.getReg .x31) = true then b + BitVec.ofNat 64 (4 * 18) else b + BitVec.ofNat 64 (4 * 27) :=
    br_pc (x := 4096#64) (y := 4132#64) rfl (by decide) (by decide)
  have w28 : t.getReg .x28 = BitVec.ofNat 64 (cell tbl k (64 + (n + 1))) := by
    change s.getReg .x28 + 8#64 = _; rw [h28, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ofNat_add]; exact congrArg (BitVec.ofNat 64) (by unfold cell; omega)
  have w6 : t.getReg .x6 = BitVec.ofNat 64 (cell tbl k (64 + (n + 1) - w)) := by
    change s.getReg .x6 + 8#64 = _; rw [h6, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ofNat_add]; exact congrArg (BitVec.ofNat 64) (by unfold cell; omega)
  have w10 : t.getReg .x10 = BitVec.ofNat 64 (cell tbl (k + 1) (64 + (n + 1))) := by
    change s.getReg .x10 + 8#64 = _; rw [h10, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ofNat_add]; exact congrArg (BitVec.ofNat 64) (by unfold cell; omega)
  refine ⟨t, h, ?_, ft, hv7.trans ev, w28, w6, w10, SymState.regsPreserved rfl s _, ot⟩
  rw [p1, h28, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ofNat_add, h31, ofNat_ult (by unfold cell; omega) (by unfold cell; omega)]
  exact if_congr (by rw [decide_eq_true_eq]; unfold cell; omega) rfl rfl

theorem sum1_run {image : Image} {b : Word} (hc : CodeAt image b CODE_SG_build_dp0_only) {tbl w N k M : Nat} (h8 : tbl % 8 = 0) (ht : tbl ≤ 0x28000)
    (hw0 : 0 < w) (hw : w ≤ 54) (hN : N ≤ 448) (hk : k ≤ 10) (hMN : M ≤ N) :
    ∀ (c n : Nat) (s : MachineState), n + (c + 1) = M → s.pc = b + BitVec.ofNat 64 (4 * 18) → Filled tbl w N k n s →
    s.getReg .x7 = BitVec.ofNat 64 (run w k n) → s.getReg .x28 = BitVec.ofNat 64 (cell tbl k (64 + n)) →
    s.getReg .x6 = BitVec.ofNat 64 (cell tbl k (64 + n - w)) → s.getReg .x10 = BitVec.ofNat 64 (cell tbl (k + 1) (64 + n)) →
    s.getReg .x31 = BitVec.ofNat 64 (cell tbl k (64 + M)) →
    ∃ t, Steps image s (9 * (c + 1)) (9 * (c + 1)) t ∧ t.pc = b + BitVec.ofNat 64 (4 * 27) ∧ Filled tbl w N k M t ∧
      RegsPreserved sum1Clob s t ∧ MemEqOutside [(tbl, tbl + 0x18000)] s t := by
  intro c
  induction c with
  | zero =>
    intro n s hM hpc hf h7 h28 h6 h10 h31
    obtain ⟨t, s1, p1, f1, -, -, -, -, r1, m1⟩ := step1_run hc h8 ht hw0 hw hN hk hMN n (by omega) s hpc hf h7 h28 h6 h10 h31
    rw [if_neg (by omega)] at p1
    exact ⟨t, s1, p1, (show n + 1 = M by omega) ▸ f1, r1, m1⟩
  | succ c ih =>
    intro n s hM hpc hf h7 h28 h6 h10 h31
    obtain ⟨t, s1, p1, f1, g7, g28, g6, g10, r1, m1⟩ := step1_run hc h8 ht hw0 hw hN hk hMN n (by omega) s hpc hf h7 h28 h6 h10 h31
    rw [if_pos (by omega)] at p1
    obtain ⟨u, s2, p2, f2, r2, m2⟩ := ih (n + 1) t (by omega) p1 f1 g7 g28 g6 g10 ((r1 _ (by decide)).trans h31)
    exact ⟨u, (s1.trans s2).of_eq (by omega) (by omega), p2, f2, r1.trans r2 (fun _ h => h) (fun _ h => h), m1.trans m2⟩

/-- Cycles of the rows `k + 1, ..., k + c` for the 1x loop. -/
def rowsCost1 (w V : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | c + 1, k => 17 + 9 * rowN1 w V k + rowsCost1 w V c (k + 1)

theorem rows1_run {image : Image} {b : Word} (hc : CodeAt image b CODE_SG_build_dp0_only) {tbl w V : Nat} (h8 : tbl % 8 = 0) (ht : tbl ≤ 0x28000) (hw0 : 0 < w)
    (hw : w ≤ 54) (hV : V ≤ 445) : ∀ (c k : Nat) (s : MachineState), k + c = 10 → s.pc = b + BitVec.ofNat 64 (4 * 7) → Filled tbl w (V + 1) k 0 s →
    s.getReg .x11 = BitVec.ofNat 64 11 → s.getReg .x13 = BitVec.ofNat 64 V → s.getReg .x14 = BitVec.ofNat 64 (w - 1) → s.getReg .x15 = BitVec.ofNat 64 (8 * w) →
    s.getReg .x16 = BitVec.ofNat 64 (k + 1) → s.getReg .x17 = BitVec.ofNat 64 (cell tbl k 64) → s.getReg .x30 = 8192#64 →
    ∃ t n cyc, n ≤ rowsCost1 w V (c + 1) k ∧ cyc ≤ rowsCost1 w V (c + 1) k ∧ Steps image s n cyc t ∧ t.pc = b + BitVec.ofNat 64 (4 * 30) ∧
      Filled tbl w (V + 1) 11 0 t ∧ RegsPreserved leafClob s t ∧ MemEqOutside [(tbl, tbl + 0x18000)] s t := by
  have row : ∀ (k : Nat) (s : MachineState), k ≤ 10 → s.pc = b + BitVec.ofNat 64 (4 * 7) → Filled tbl w (V + 1) k 0 s →
      s.getReg .x11 = BitVec.ofNat 64 11 → s.getReg .x13 = BitVec.ofNat 64 V → s.getReg .x14 = BitVec.ofNat 64 (w - 1) → s.getReg .x15 = BitVec.ofNat 64 (8 * w) →
      s.getReg .x16 = BitVec.ofNat 64 (k + 1) → s.getReg .x17 = BitVec.ofNat 64 (cell tbl k 64) → s.getReg .x30 = 8192#64 →
      ∃ t n cyc, n ≤ 17 + 9 * rowN1 w V k ∧ cyc ≤ 17 + 9 * rowN1 w V k ∧ Steps image s n cyc t ∧
        t.pc = (if k < 10 then b + BitVec.ofNat 64 (4 * 7) else b + BitVec.ofNat 64 (4 * 30)) ∧ Filled tbl w (V + 1) (k + 1) 0 t ∧
        t.getReg .x16 = BitVec.ofNat 64 (k + 1 + 1) ∧ t.getReg .x17 = BitVec.ofNat 64 (cell tbl (k + 1) 64) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x16, .x17, .x28, .x29, .x31] s t ∧ MemEqOutside [(tbl, tbl + 0x18000)] s t := by
    intro k s hk hpc hf h11 h13 h14 h15 h16 h17 h30
    obtain ⟨t1, n1, c1, hn1, hc1, s1, p1, a28, a6, a10, a7, a29, a31, r1, m1⟩ := dpHead1 hc s hpc ht hw hV hk h13 h14 h15 h16 h17 h30
    have hle : rowN1 w V k ≤ V + 1 := by unfold rowN1; omega
    obtain ⟨t2, s2, p2, f2, r2, m2⟩ := sum1_run hc h8 ht hw0 hw (N := V + 1) (by omega) hk hle (min ((k + 1) * (w - 1)) V) 0 t1 (by unfold rowN1; omega) p1
      (fun i hi y hy => (m1 _).trans (hf i hi y hy)) a7 a28 a6 a10 a31
    obtain ⟨t3, s3, p3, b17, b16, r3, m3⟩ := dpK1_run hc t2 p2
    rw [r2 .x16 (by decide), r1 .x16 (by decide), h16, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, ofNat_add] at b16 p3
    rw [r2 .x11 (by decide), r1 .x11 (by decide), h11, ofNat_ult (by omega) (by omega)] at p3
    refine ⟨t3, _, _, ?_, ?_, (s1.trans s2).trans s3, ?_, fun i hi y hy => ?_, b16, b17.trans ((r2 _ (by decide)).trans a29),
      (r1.trans r2 (c := [.x5, .x6, .x7, .x10, .x16, .x17, .x28, .x29, .x31]) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide),
      fun a ha => (m3 a).trans ((m2 a ha).trans (m1 a))⟩
    · unfold rowN1; omega
    · unfold rowN1; omega
    · rw [p3]
      exact if_congr (by rw [Bool.not_eq_true', decide_eq_false_iff_not]; omega) rfl rfl
    · rw [m3, f2 i hi y hy]
      by_cases e : i = k + 1 ∧ 64 + rowN1 w V k ≤ y
      · obtain ⟨rfl, hy'⟩ := e
        rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩, cnt_zero w (k + 1) _ (by unfold rowN1 at hy'; omega)]
      · exact if_congr (by omega) rfl rfl
  intro c
  induction c with
  | zero =>
    intro k s hk hpc hf h11 h13 h14 h15 h16 h17 h30
    obtain ⟨t, n, cyc, hn, hcyc, s1, p1, f1, -, -, r1, m1⟩ := row k s (by omega) hpc hf h11 h13 h14 h15 h16 h17 h30
    obtain rfl : k = 10 := by omega
    exact ⟨t, n, cyc, hn, hcyc, s1, p1, f1, r1.mono (by decide), m1⟩
  | succ c ih =>
    intro k s hk hpc hf h11 h13 h14 h15 h16 h17 h30
    obtain ⟨t, n, cyc, hn, hcyc, s1, p1, f1, g16, g17, r1, m1⟩ := row k s (by omega) hpc hf h11 h13 h14 h15 h16 h17 h30
    rw [if_pos (by omega)] at p1
    obtain ⟨u, n', cyc', hn', hcyc', s2, p2, f2, r2, m2⟩ := ih (k + 1) t (by omega) p1 f1 ((r1 _ (by decide)).trans h11) ((r1 _ (by decide)).trans h13)
      ((r1 _ (by decide)).trans h14) ((r1 _ (by decide)).trans h15) g16 g17 ((r1 _ (by decide)).trans h30)
    refine ⟨u, _, _, ?_, ?_, s1.trans s2, p2, f2, r1.trans r2 (by decide) (fun _ h => h), m1.trans m2⟩ <;> rw [rowsCost1] <;> omega

/-- 1x `CODE_SG_build_dp0_only` with 11 rows, for the table of layer `l` (sign image). -/
theorem buildDp1x_spec {image : Image} {b : Word} (hc : CodeAt image b CODE_SG_build_dp0_only) (s : MachineState) (hpc : s.pc = b) (l : Nat) (hl : l < 4)
    (hz : ∀ a : Word, dpA l ≤ a.toNat → a.toNat < dpA l + 0x18000 → s.getMem a = 0) (ha0 : s.getReg .x10 = BitVec.ofNat 64 (dpA l))
    (ha1 : s.getReg .x11 = 11#64) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (htW l)) (ha3 : s.getReg .x13 = BitVec.ofNat 64 (htV l)) :
    ∃ t k cyc, k ≤ 31000 ∧ cyc ≤ 31000 ∧ Steps image s k cyc t ∧ Ret s t leafClob [(dpA l, dpA l + 0x18000)] ∧ DpInMem t (dpA l) (htW l) (htV l) := by
  obtain ⟨fw0, fw, fV, f8, fb, fc⟩ : 0 < htW l ∧ htW l ≤ 54 ∧ htV l ≤ 445 ∧ dpA l % 8 = 0 ∧ dpA l ≤ 0x28000 ∧ rowsCost1 (htW l) (htV l) 11 0 ≤ 30000 := by
    interval_cases l <;> decide
  generalize dpA l = tbl at *
  generalize htW l = w at *
  generalize htV l = V at *
  obtain ⟨t1, s1, p1, a14, a15, a16, a17, a30, r1, a11, a13, m1⟩ := dpI1_run hc s hpc f8 fb fw0 fw ha0 ha2
  have f1 : Filled tbl w (V + 1) 0 0 t1 := fun i hi y hy => by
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
  obtain ⟨t2, n, cyc, hn, hcyc, s2, p2, f2, r2, m2⟩ := rows1_run hc f8 fb fw0 fw fV 10 0 t1 (by omega) p1 f1 (a11.trans ha1) (a13.trans ha3) a14 a15 a16 a17 a30
  simp only [Nat.reduceAdd] at hn hcyc
  have s3 := Steps.of_ret hc 30 rfl t2 p2
  have R := r1.trans r2 (fun _ h => h) (fun _ h => h)
  refine ⟨_, _, _, ?_, ?_, (s1.trans s2).trans s3, ⟨?_, fun r hr => MachineState.getReg_setPC.trans (R r hr), fun a ha => (m2 a ha).trans ?_⟩, fun k hk x hx => ?_⟩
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

end ShrincsGolfCandidate.S2769.Machine.WDp1x
