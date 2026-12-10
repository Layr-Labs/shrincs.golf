import ShrincsGolfCandidate.Match.Machine.FoldSpec
import ShrincsGolfCandidate.Match.Machine.RunChainV

/-! # Verify-only `run_fold` (pr755): `a2` from `a7`. Copy of `FoldRun.lean` for `CODE_VF_run_fold` and `CODE_VF_run_chain`. -/

namespace ShrincsGolfCandidate.S2769.Machine.FRV

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM FoldOK)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-- The verify-only `run_fold` with its `fold_go` and `run_chain`. -/
structure FoldAtV (image : Image) (b rc : Word) : Prop where
  fold : CodeAt image b CODE_VF_run_fold
  hrc : rc = b + 0x128#64
  chain : CodeAt image rc CODE_VF_run_chain

/-- The verify-only `run_fold` runs straight into `run_chain` (no `fold_go`). -/
def FoldGoV (image : Image) (b rc : Word) : Prop :=
  ∀ s : MachineState, s.pc = b + 0x128#64 → ∃ t, Steps image s 0 0 t ∧ t.pc = rc ∧ (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a

/-! ### Blocks -/

private def rfHead : List (BitVec 32) := CODE_VF_run_fold.take 5
private def rfSel : List (BitVec 32) := (CODE_VF_run_fold.drop 5).take 1
private def rfIni : List (BitVec 32) := (CODE_VF_run_fold.drop 6).take 4
private def rfPair : List (BitVec 32) := (CODE_VF_run_fold.drop 10).take 17
private def rfBeq : List (BitVec 32) := (CODE_VF_run_fold.drop 27).take 1
private def rfSet : List (BitVec 32) := (CODE_VF_run_fold.drop 28).take 22
private def rfPre : List (BitVec 32) := (CODE_VF_run_fold.drop 50).take 7
private def rfPost : List (BitVec 32) := (CODE_VF_run_fold.drop 58).take 12
private def rfAdd : List (BitVec 32) := (CODE_VF_run_fold.drop 70).take 1
private def rfEnd : List (BitVec 32) := (CODE_VF_run_fold.drop 71).take 2
private def rfJ : List (BitVec 32) := (CODE_VF_run_fold.drop 73).take 1
private def rfFin : List (BitVec 32) := (CODE_VF_run_chain.drop 39).take 3

shrincs_block rfHeadS := symRun {} rfHead 0x1000#64 8
shrincs_block rfSelS := symRun {} rfSel 0x1000#64 4
shrincs_block rfIniS := symRun {} rfIni 0x1000#64 8
shrincs_block rfPairS := symRun { noAlias := true } rfPair 0x1000#64 20
shrincs_block rfBeqS := symRun {} rfBeq 0x1000#64 4
shrincs_block rfSetS := symRun {} rfSet 0x1000#64 30
shrincs_block rfPreS := symRun {} rfPre 0x1000#64 10
shrincs_block rfPostS := symRun {} rfPost 0x1000#64 16
shrincs_block rfAddS := symRun {} rfAdd 0x1000#64 4
shrincs_block rfEndS := symRun {} rfEnd 0x1000#64 4
shrincs_block rfJS := symRun {} rfJ 0x1000#64 4
shrincs_block rfFinS := symRun {} rfFin 0x1000#64 6
private def fbBody : List (BitVec 32) := CODE_fold_buf.take 6
shrincs_block fbS := symRun {} fbBody 0x1000#64 10
private def foIni : List (BitVec 32) := CODE_fold_ok.take 7
private def foTest : List (BitVec 32) := (CODE_fold_ok.drop 7).take 2
private def foNext : List (BitVec 32) := (CODE_fold_ok.drop 9).take 2
private def foNo : List (BitVec 32) := (CODE_fold_ok.drop 11).take 1
shrincs_block foIniS := symRun {} foIni 0x1000#64 10
shrincs_block foTestS := symRun {} foTest 0x1000#64 4
shrincs_block foNextS := symRun {} foNext 0x1000#64 4
shrincs_block foNoS := symRun {} foNo 0x1000#64 4

/-! ### `fold_go`, `fold_buf` -/

theorem foldGo_of {image : Image} {b rc : Word} (h : FoldAtV image b rc) : FoldGoV image b rc :=
  fun s hpc => ⟨s, Steps.refl s, hpc.trans h.hrc.symm, fun _ => rfl, fun _ => rfl⟩

theorem foldBuf_of {image : Image} {b : Word} (hc : CodeAt image b CODE_fold_buf) : FoldBuf image b := by
  intro s L hpc h7 h22 h10
  have hst := symRun_reloc fbS (by rfl) (show CodeAt image b fbBody by simpa [fbBody] using CodeAt.sub hc 0 6 (by decide)) s hpc (by simp [Result.obligs, fbS.res, Oblig.all])
  set u := fbS.res.st.toState s (fbS.res.pc.eval s + (b - 0x1000#64)) with hu
  have hupc : u.pc = b + BitVec.ofNat 64 (4 * 6) := by
    simp only [hu, SymState.toState_pc, fbS.res, E.eval]; exact bv_reloc_eq b _ _ rfl
  have hreg : RegsPreserved [.x5, .x6, .x10, .x24] s u := SymState.regsPreserved rfl s _
  refine ⟨_, Steps.of_eq (hst.trans (Steps.of_ret hc 6 rfl u hupc)) rfl rfl, ?_, ?_, ?_, fun r hr => ?_, fun a => ?_⟩
  · rw [MachineState.getReg_setPC]
    simp only [hu, SymState.toState_getReg, fbS.res, RegFile.get, E.eval, BinOp.eval, h10]
    interval_cases L <;> decide
  · rw [MachineState.getReg_setPC]
    simp only [hu, SymState.toState_getReg, fbS.res, RegFile.get, E.eval, BinOp.eval, h10]
    interval_cases L <;> rfl
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hreg .x1 (by decide)]
  · rw [MachineState.getReg_setPC]; exact hreg r hr
  · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a

/-! ### `fold_ok` -/

private theorem foNat (l : Nat) (hl : l < 4) : (htL l = 21 ∧ foldA l = 14 ∧ foldM l = 7 ∧ htW l = 54 ∧ l % 2 = 0) ∨ (htL l = 22 ∧ foldA l = 15 ∧ foldM l = 8 ∧ htW l = 43 ∧ l % 2 = 1) := by
  interval_cases l <;> decide

/-- One digit: done with 3, or on to the next digit, or done with 0. -/
private theorem fo_step {image : Image} {b : Word} (hc : CodeAt image b CODE_fold_ok) (L M i : Nat) (ds : List Nat) (hL : L < 32) (hM : M < 32) (hi : i < L) (hd : ds.getD i 0 < 2 ^ 64)
    (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 7)) (h7 : s.getReg .x7 = BitVec.ofNat 64 (0x1000 + 8 * i)) (h5 : s.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * L))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 M) (hw : WDigs s ds L) :
    ∃ t n, n ≤ 4 ∧ Steps image s n n t ∧ RegsPreserved [.x7, .x28] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      ((M ≤ ds.getD i 0 ∧ t.pc = b + BitVec.ofNat 64 (4 * 12)) ∨
       (ds.getD i 0 < M ∧ t.getReg .x7 = BitVec.ofNat 64 (0x1000 + 8 * (i + 1)) ∧ t.pc = b + BitVec.ofNat 64 (4 * if i + 1 < L then 7 else 11))) := by
  have e0 : s.getReg .x7 + 608#64 = BitVec.ofNat 64 (0x1260 + 8 * i) := by
    rw [h7, show (608#64 : Word) = BitVec.ofNat 64 608 from rfl, ← BitVec.ofNat_add]; congr 1; ring
  have hm : s.getMem (s.getReg .x7 + 608#64) = BitVec.ofNat 64 (ds.getD i 0) := by
    rw [e0, ← hw i hi]; congr 1; rw [BitVec.ofNat_add]
  have hst := symRun_reloc foTestS (by rfl) (show CodeAt image _ foTest by simpa [foTest] using CodeAt.sub hc 7 2 (by decide)) s hpc (by
    simp only [Result.obligs, foTestS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e0, and_true]
    exact accessValid_of_nat _ _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
  set u := foTestS.res.st.toState s (foTestS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 7)) - 0x1000#64)) with hu
  have hur : RegsPreserved [.x28] s u := SymState.regsPreserved rfl s _
  have hum : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  by_cases hge : M ≤ ds.getD i 0
  · refine ⟨u, 2, by omega, hst, hur.mono (by decide), hum, Or.inl ⟨hge, ?_⟩⟩
    simp only [hu, SymState.toState_pc, foTestS.res, E.eval, BinOp.eval, hm, h6, CmpOp.eval]
    rw [if_pos (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt hd, bv_ofNat_toNat_of_lt (show M < 2 ^ 64 by omega), Bool.not_eq_true', decide_eq_false_iff_not]; omega)]
    exact bv_reloc_off b _ _ _ rfl
  · have hupc : u.pc = b + BitVec.ofNat 64 (4 * 9) := by
      simp only [hu, SymState.toState_pc, foTestS.res, E.eval, BinOp.eval, hm, h6, CmpOp.eval]
      rw [if_neg (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt hd, bv_ofNat_toNat_of_lt (show M < 2 ^ 64 by omega), Bool.not_eq_true', decide_eq_false_iff_not]; omega)]
      exact bv_reloc_off b _ _ _ rfl
    have hst2 := symRun_reloc foNextS (by rfl) (show CodeAt image _ foNext by simpa [foNext] using CodeAt.sub hc 9 2 (by decide)) u hupc (by simp [Result.obligs, foNextS.res, Oblig.all])
    have e7 : u.getReg .x7 + 8#64 = BitVec.ofNat 64 (0x1000 + 8 * (i + 1)) := by
      rw [hur .x7 (by decide), h7, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 1
    refine ⟨_, 4, le_rfl, Steps.of_eq (hst.trans hst2) rfl rfl, hur.trans (SymState.regsPreserved (clob := [.x7]) rfl u _) (by decide) (by decide),
      fun a => (SymState.memEq_of_nil rfl u _ a).trans (hum a), Or.inr ⟨by omega, ?_, ?_⟩⟩
    · simp only [SymState.toState_getReg, foNextS.res, RegFile.get, E.eval, BinOp.eval]; exact e7
    · simp only [SymState.toState_pc, foNextS.res, E.eval, BinOp.eval, e7, hur .x5 (by decide), h5, CmpOp.eval]
      by_cases hl : i + 1 < L
      · rw [if_pos hl, if_pos (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show 0x1000 + 8 * (i + 1) < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show 0x1000 + 8 * L < 2 ^ 64 by omega), decide_eq_true_eq]; omega)]
        exact bv_reloc_off b _ _ _ rfl
      · rw [if_neg hl, if_neg (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show 0x1000 + 8 * (i + 1) < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show 0x1000 + 8 * L < 2 ^ 64 by omega), decide_eq_true_eq]; omega)]
        exact bv_reloc_off b _ _ _ rfl

private theorem fo_loop {image : Image} {b : Word} (hc : CodeAt image b CODE_fold_ok) (L M : Nat) (ds : List Nat) (hL : L < 32) (hM : M < 32) (hds : ∀ c < L, ds.getD c 0 < 2 ^ 64) :
    ∀ (k i : Nat) (s : MachineState), i + (k + 1) = L → s.pc = b + BitVec.ofNat 64 (4 * 7) → s.getReg .x7 = BitVec.ofNat 64 (0x1000 + 8 * i) → s.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * L) →
      s.getReg .x6 = BitVec.ofNat 64 M → s.getReg .x10 = 3#64 → WDigs s ds L →
      ∃ t n, n ≤ 4 * (k + 1) + 1 ∧ Steps image s n n t ∧ (t.getReg .x10 = if ∃ j < k + 1, M ≤ ds.getD (i + j) 0 then 3#64 else 0#64) ∧
        t.pc = b + BitVec.ofNat 64 (4 * 12) ∧ RegsPreserved [.x7, .x10, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  intro k
  induction k with
  | zero =>
    intro i s hi hpc h7 h5 h6 h10 hw
    obtain ⟨u, n, hn, hst, hur, hum, ⟨hge, hp⟩ | ⟨hlt, h7', hp⟩⟩ := fo_step hc L M i ds hL hM (by omega) (hds i (by omega)) s hpc h7 h5 h6 hw
    · refine ⟨u, n, by omega, hst, ?_, hp, hur.mono (by decide), hum⟩
      rw [hur .x10 (by decide), h10, if_pos ⟨0, by omega, hge⟩]
    · rw [if_neg (by omega)] at hp
      have hst2 := symRun_reloc foNoS (by rfl) (show CodeAt image _ foNo by simpa [foNo] using CodeAt.sub hc 11 1 (by decide)) u hp (by simp [Result.obligs, foNoS.res, Oblig.all])
      refine ⟨_, n + 1, by omega, Steps.of_eq (hst.trans hst2) rfl rfl, ?_, ?_, hur.trans (SymState.regsPreserved (clob := [.x10]) rfl u _) (by decide) (by decide), fun a => (SymState.memEq_of_nil rfl u _ a).trans (hum a)⟩
      · rw [if_neg (by rintro ⟨j, hj, h⟩; obtain rfl : j = 0 := by omega
                       rw [Nat.add_zero] at h; omega)]
        simp [foNoS.res, RegFile.get, E.eval]
      · simp only [SymState.toState_pc, foNoS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
  | succ k ih =>
    intro i s hi hpc h7 h5 h6 h10 hw
    obtain ⟨u, n, hn, hst, hur, hum, ⟨hge, hp⟩ | ⟨hlt, h7', hp⟩⟩ := fo_step hc L M i ds hL hM (by omega) (hds i (by omega)) s hpc h7 h5 h6 hw
    · refine ⟨u, n, by omega, hst, ?_, hp, hur.mono (by decide), hum⟩
      rw [hur .x10 (by decide), h10, if_pos ⟨0, by omega, hge⟩]
    · rw [if_pos (by omega)] at hp
      obtain ⟨t, n', hn', hst', h10', hp', hr', hm'⟩ := ih (i + 1) u (by omega) hp h7' (by rw [hur .x5 (by decide), h5]) (by rw [hur .x6 (by decide), h6]) (by rw [hur .x10 (by decide), h10])
        (fun c hc => by rw [hum]; exact hw c hc)
      refine ⟨t, n + n', by omega, hst.trans hst', ?_, hp', hur.trans hr' (by decide) (by decide), fun a => (hm' a).trans (hum a)⟩
      rw [h10']; apply if_congr _ rfl rfl
      constructor
      · rintro ⟨j, hj, h⟩; exact ⟨j + 1, by omega, by rw [show i + (j + 1) = i + 1 + j by omega]; exact h⟩
      · rintro ⟨j, hj, h⟩
        cases j with
        | zero => rw [Nat.add_zero] at h; omega
        | succ j => exact ⟨j, by omega, by rw [show i + 1 + j = i + (j + 1) by omega]; exact h⟩

theorem foldOk_of {image : Image} {b : Word} (hc : CodeAt image b CODE_fold_ok) : FoldOk image b := by
  intro s l ds hpc hl h10 hw hds
  have hst := symRun_reloc foIniS (by rfl) (show CodeAt image b foIni by simpa [foIni] using CodeAt.sub hc 0 7 (by decide)) s hpc (by simp [Result.obligs, foIniS.res, Oblig.all])
  set u := foIniS.res.st.toState s (foIniS.res.pc.eval s + (b - 0x1000#64)) with hu
  have hupc : u.pc = b + BitVec.ofNat 64 (4 * 7) := by
    simp only [hu, SymState.toState_pc, foIniS.res, E.eval]; exact bv_reloc_eq b _ _ rfl
  have hur : RegsPreserved [.x5, .x6, .x7, .x10] s u := SymState.regsPreserved rfl s _
  have hum : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have e : u.getReg .x7 = BitVec.ofNat 64 (0x1000 + 8 * foldA l) ∧ u.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * htL l) ∧ u.getReg .x6 = BitVec.ofNat 64 (foldM l) ∧ u.getReg .x10 = 3#64 := by
    simp only [hu, SymState.toState_getReg, foIniS.res, RegFile.get, E.eval, BinOp.eval, h10]
    interval_cases l <;> decide
  have hn := foNat l hl
  obtain ⟨t, n, hn', hst', h10', hp', hr', hm'⟩ := fo_loop hc (htL l) (foldM l) ds (by omega) (by omega) hds 6 (foldA l) u (by omega) hupc e.1 e.2.1 e.2.2.1 e.2.2.2 (fun c hc => by rw [hum]; exact hw c hc)
  have hreg : RegsPreserved [.x5, .x6, .x7, .x10, .x28] s t := hur.trans hr' (by decide) (by decide)
  refine ⟨_, 7 + n + 1, by omega, (hst.trans hst').trans (Steps.of_ret hc 12 rfl t hp'), ?_, ?_, fun r hr => ?_, fun a => ?_⟩
  · rw [MachineState.getReg_setPC, h10']; exact if_congr Iff.rfl rfl rfl
  · change t.getReg .x1 &&& ~~~1#64 = _; rw [hreg .x1 (by decide)]
  · rw [MachineState.getReg_setPC]; exact hreg r hr
  · rw [MachineState.getMem_setPC, hm', hum]

/-! ### The pair blocks -/

/-- One pair block. -/
private def PB (s : MachineState) (tree : Nat) (es : List Node) (p : Nat) : Prop :=
  s.getMem (BitVec.ofNat 64 (pairA p)) = BitVec.ofNat 64 ((nodeHiBit (pairOf es p).1 + 2 * nodeHiBit (pairOf es p).2) * 2 ^ 41) ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 16)) = BitVec.ofNat 64 tree ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 40)) = nodeLo0 (pairOf es p).1 ∧ s.getMem (BitVec.ofNat 64 (pairA p + 48)) = nodeLo1 (pairOf es p).1 ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 56)) = nodeLo0 (pairOf es p).2 ∧ s.getMem (BitVec.ofNat 64 (pairA p + 64)) = nodeLo1 (pairOf es p).2

private theorem PB.frame {s t : MachineState} {tree : Nat} {es : List Node} {p : Nat} (h : PB s tree es p)
    (hm : ∀ d, d = 0 ∨ d = 16 ∨ d = 40 ∨ d = 48 ∨ d = 56 ∨ d = 64 → t.getMem (BitVec.ofNat 64 (pairA p + d)) = s.getMem (BitVec.ofNat 64 (pairA p + d))) : PB t tree es p := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  exact ⟨(hm 0 (by omega)).trans h0, (hm 16 (by omega)).trans h1, (hm 40 (by omega)).trans h2, (hm 48 (by omega)).trans h3, (hm 56 (by omega)).trans h4, (hm 64 (by omega)).trans h5⟩

private theorem hiMask_bit (es : List Node) (i : Nat) : hiMaskOf es / 2 ^ i % 2 = nodeHiBit (es.getD i 0) := by
  by_cases h : i < es.length
  · rw [hiMaskOf_bit es h, List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (by omega), Nat.div_eq_of_lt (lt_of_lt_of_le (hiMaskOf_lt_pow es) (Nat.pow_le_pow_right (by decide) (by omega)))]
    decide

private theorem hiMask_pair (es : List Node) (p : Nat) : hiMaskOf es / 4 ^ p % 4 = nodeHiBit (pairOf es p).1 + 2 * nodeHiBit (pairOf es p).2 := by
  have h0 := hiMask_bit es (2 * p)
  have h1 := hiMask_bit es (2 * p + 1)
  rw [pow_succ, ← Nat.div_div_eq_div_mul] at h1
  rw [show (4 : Nat) ^ p = 2 ^ (2 * p) by rw [pow_mul]; norm_num]
  simp only [pairOf]; omega

private theorem pair_bits {m : Nat} (hm : m < 2 ^ 64) : ((BitVec.ofNat 64 m &&& 3#64) <<< 41 : Word) = BitVec.ofNat 64 (m % 4 * 2 ^ 41) := by
  apply BitVec.eq_of_toNat_eq
  have e : (BitVec.ofNat 64 m &&& 3#64).toNat = m % 4 := by
    rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt hm]; exact Nat.and_two_pow_sub_one_eq_mod m 2
  rw [BitVec.toNat_shiftLeft, e, Nat.shiftLeft_eq, BitVec.toNat_ofNat]

private theorem pair_step {image : Image} {b : Word} (hc : CodeAt image b CODE_VF_run_fold) (tree : Nat) (es : List Node) (hes : es.length < 64) (p k : Nat) (hp : p < 8) (hk : k < 8) (s : MachineState)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 10)) (h7 : s.getReg .x7 = BitVec.ofNat 64 (pairA p)) (h28 : s.getReg .x28 = BitVec.ofNat 64 (0x1000 + 32 * p))
    (h29 : s.getReg .x29 = BitVec.ofNat 64 (k + 1)) (h30 : s.getReg .x30 = BitVec.ofNat 64 (hiMaskOf es / 4 ^ p)) (h14 : s.getReg .x14 = BitVec.ofNat 64 tree)
    (hm : ∀ i, i = 2 * p ∨ i = 2 * p + 1 → s.getMem (BitVec.ofNat 64 (0x1610 + 16 * i)) = nodeLo0 (es.getD i 0) ∧ s.getMem (BitVec.ofNat 64 (0x1618 + 16 * i)) = nodeLo1 (es.getD i 0)) :
    ∃ t, Steps image s 17 17 t ∧ PB t tree es p ∧ RegsPreserved [.x7, .x28, .x29, .x30, .x31] s t ∧ MemEqOutside [(pairA p, pairA p + 72)] s t ∧
      t.getReg .x7 = BitVec.ofNat 64 (pairA (p + 1)) ∧ t.getReg .x28 = BitVec.ofNat 64 (0x1000 + 32 * (p + 1)) ∧ t.getReg .x29 = BitVec.ofNat 64 k ∧
      t.getReg .x30 = BitVec.ofNat 64 (hiMaskOf es / 4 ^ (p + 1)) ∧ t.pc = b + BitVec.ofNat 64 (4 * if k = 0 then 27 else 10) := by
  have hH : hiMaskOf es / 4 ^ p < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le (hiMaskOf_lt_pow es) (Nat.pow_le_pow_right (by decide) (by omega)))
  have hst := symRun_reloc rfPairS (by rfl) (show CodeAt image _ rfPair by simpa [rfPair] using CodeAt.sub hc 10 17 (by decide)) s hpc (by
    simp only [Result.obligs, rfPairS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h7, h28, pairA]
    interval_cases p <;> decide)
  have hdec : BitVec.ofNat 64 (k + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 k := bv_add_neg_one (by omega)
  have m0 := hm (2 * p) (by omega)
  have m1 := hm (2 * p + 1) (by omega)
  refine ⟨_, hst, ?_, SymState.regsPreserved rfl s _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hb := hiMask_pair es p
    have e0 := pair_bits hH
    rw [hb] at e0
    simp only [PB, pairOf] at e0 ⊢
    generalize es.getD (2 * p) 0 = A at *
    generalize es.getD (2 * p + 1) 0 = B at *
    generalize hiMaskOf es / 4 ^ p = H at *
    simp only [SymState.toState_getMem, rfPairS.res, memEval, Addr.eval, E.eval, BinOp.eval, h7, h28, h30, h14]
    interval_cases p <;> simp [pairA] at m0 m1 e0 ⊢ <;> simp_all
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha _ (List.mem_singleton.2 rfl)
    simp only [rfPairS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    simp only [pairA] at h0 h7
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rintro rfl; simp only [Addr.eval, E.eval, h7, BitVec.toNat_add, BitVec.toNat_ofNat] at h0; omega)
  · simp only [SymState.toState_getReg, rfPairS.res, RegFile.get, E.eval, BinOp.eval, h7, pairA]; interval_cases p <;> rfl
  · simp only [SymState.toState_getReg, rfPairS.res, RegFile.get, E.eval, BinOp.eval, h28]; interval_cases p <;> rfl
  · simp only [SymState.toState_getReg, rfPairS.res, RegFile.get, E.eval, BinOp.eval, h29]; exact hdec
  · simp only [SymState.toState_getReg, rfPairS.res, RegFile.get, E.eval, BinOp.eval, h30]
    apply BitVec.eq_of_toNat_eq
    change ((BitVec.ofNat 64 _) >>> 2).toNat = _
    rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hH, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_succ,
      bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (Nat.le_succ p)) (by positivity)) hH)]
  · simp only [SymState.toState_pc, rfPairS.res, E.eval, BinOp.eval, h29, hdec, CmpOp.eval]
    interval_cases k <;> exact bv_reloc_off b _ _ _ rfl

private theorem pair_loop {image : Image} {b : Word} (hc : CodeAt image b CODE_VF_run_fold) (tree M : Nat) (es : List Node) (hes : es.length < 64) (hM : M ≤ 8) :
    ∀ (k p : Nat) (s : MachineState), p + (k + 1) = M → s.pc = b + BitVec.ofNat 64 (4 * 10) → s.getReg .x7 = BitVec.ofNat 64 (pairA p) → s.getReg .x28 = BitVec.ofNat 64 (0x1000 + 32 * p) →
      s.getReg .x29 = BitVec.ofNat 64 (k + 1) → s.getReg .x30 = BitVec.ofNat 64 (hiMaskOf es / 4 ^ p) → s.getReg .x14 = BitVec.ofNat 64 tree →
      (∀ i < 2 * M, s.getMem (BitVec.ofNat 64 (0x1610 + 16 * i)) = nodeLo0 (es.getD i 0) ∧ s.getMem (BitVec.ofNat 64 (0x1618 + 16 * i)) = nodeLo1 (es.getD i 0)) →
      ∃ t, Steps image s (17 * (k + 1)) (17 * (k + 1)) t ∧ (∀ q, p ≤ q → q < M → PB t tree es q) ∧ RegsPreserved [.x7, .x28, .x29, .x30, .x31] s t ∧ MemEqOutside [(pairA p, 0x19c0)] s t ∧
        t.pc = b + BitVec.ofNat 64 (4 * 27) := by
  intro k
  induction k with
  | zero =>
    intro p s hp hpc h7 h28 h29 h30 h14 hm
    obtain ⟨t, hst, hpb, hr, hme, -, -, -, -, hpt⟩ := pair_step hc tree es hes p 0 (by omega) (by omega) s hpc h7 h28 h29 h30 h14 (fun i hi => hm i (by omega))
    refine ⟨t, hst, fun q h1 h2 => by obtain rfl : q = p := by omega
                                      exact hpb, hr, hme.mono ?_, hpt⟩
    intro a ha rng hrng
    have h0 := ha _ (List.mem_singleton.2 rfl)
    rw [List.mem_singleton] at hrng; subst hrng; simp only [pairA] at h0 ⊢; omega
  | succ k ih =>
    intro p s hp hpc h7 h28 h29 h30 h14 hm
    obtain ⟨u, hst, hpb, hr, hme, g7, g28, g29, g30, hpu⟩ := pair_step hc tree es hes p (k + 1) (by omega) (by omega) s hpc h7 h28 h29 h30 h14 (fun i hi => hm i (by omega))
    rw [if_neg (by omega)] at hpu
    have hlow : ∀ i < 2 * M, ∀ d, d = 0x1610 ∨ d = 0x1618 → u.getMem (BitVec.ofNat 64 (d + 16 * i)) = s.getMem (BitVec.ofNat 64 (d + 16 * i)) := fun i hi d hd =>
      hme _ (fun rng hrng => by rw [List.mem_singleton] at hrng; subst hrng; rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [pairA]; omega)
    obtain ⟨t, hst', hpb', hr', hme', hpt⟩ := ih (p + 1) u (by omega) hpu g7 g28 g29 g30 (by rw [hr .x14 (by decide), h14])
      (fun i hi => by rw [hlow i hi _ (Or.inl rfl), hlow i hi _ (Or.inr rfl)]; exact hm i hi)
    refine ⟨t, Steps.of_eq (hst.trans hst') (by ring) (by ring), fun q h1 h2 => ?_, hr.trans hr' (by decide) (by decide), ?_, hpt⟩
    · by_cases h : q = p
      · subst h
        exact hpb.frame fun d hd => hme' _ (fun rng hrng => by rw [List.mem_singleton] at hrng; subst hrng; simp only [pairA]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      · exact hpb' q (by omega) h2
    · refine (hme.mono ?_).trans (hme'.mono ?_) <;>
        (intro a ha rng hrng
         have h0 := ha _ (List.mem_singleton.2 rfl)
         rw [List.mem_singleton] at hrng; subst hrng; simp only [pairA] at h0 ⊢; omega)

/-! ### The steps of an absorbing chain -/

private theorem fold_node (ans : BitVec 256) :
    nodeLo0 (chainNodeOf ans) = ans.extractLsb' 0 64 ∧
    nodeLo1 (chainNodeOf ans) = (((ans.extractLsb' 64 64) <<< 7) >>> 7) ||| (rv64_remu (ans.extractLsb' 128 64) 136#64 <<< 57) ∧
    BitVec.ofNat 64 (nodeHiBit (chainNodeOf ans)) = rv64_remu (ans.extractLsb' 128 64) 136#64 >>> 7 :=
  node_c1_parts ans HI_A (by decide) (by decide)

private theorem fold_bits (a b c : Nat) (ha : a < 2) (hb : b < 2) (hc : c < 2) :
    (BitVec.ofNat 64 ((b + 2 * c) * 2 ^ 41) ||| (BitVec.ofNat 64 a <<< 40) : Word) = BitVec.ofNat 64 (a + 2 * b + 4 * c) <<< 40 := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> decide

/-- Header of a step: the stored top bits of the pair, the top bit of the node, and the fixed part. -/
private theorem fold_hdr (K l lf c st : Nat) (x y z : Node) :
    ((BitVec.ofNat 64 ((nodeHiBit y + 2 * nodeHiBit z) * 2 ^ 41) ||| (BitVec.ofNat 64 (nodeHiBit x) <<< 40)) ||| packHdr0 0 K l lf c st 0 : Word) = packHdr0 0 K l lf c st (hiMaskOf [x, y, z]) := by
  have hm : hiMaskOf [x, y, z] = nodeHiBit x + 2 * nodeHiBit y + 4 * nodeHiBit z := by simp [hiMaskOf]; ring
  have hx := nodeHiBit_lt2 x
  have hy := nodeHiBit_lt2 y
  have hz := nodeHiBit_lt2 z
  rw [hm, fold_bits _ _ _ hx hy hz, BitVec.or_comm]
  exact packHdr0_or_hiMask K l lf c st _ (by omega)

/-- Registers and pair blocks at the head of the loop, `n` steps before the end. -/
private structure LoopSt (s : MachineState) (l tree lf c st n : Nat) (x : Node) (es : List Node) : Prop where
  h5 : s.getReg .x5 = 0#64
  h7 : s.getReg .x7 = 1#64 <<< 33
  h10 : 0 < n → s.getReg .x10 = BitVec.ofNat 64 (pairA (foldIx l st) + 8)
  h11 : s.getReg .x11 = 64#64
  h12 : s.getReg .x12 = ADDR_HOUT
  h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c st 0
  h14 : s.getReg .x14 = 136#64
  h15 : s.getReg .x15 = BitVec.ofNat 64 (72 * foldM l)
  h16 : s.getReg .x16 = BitVec.ofNat 64 n
  h17 : s.getReg .x17 = 6024#64
  node : NodeRegs s .x28 .x29 .x30 x
  blk : ∀ p < foldM l, PB s tree es p

/-- Registers that the loop changes. -/
private def lpClob : List Reg := [.x6, .x10, .x13, .x16, .x28, .x29, .x30, .x31]
/-- Memory that a chain changes. -/
private abbrev foldRng : List (Nat × Nat) := [(0x1000, 0x1060), (0x1780, 0x19c0)]

private theorem ix_next {l st : Nat} (hl : l < 4) (h : st + 1 ≤ htW l - 2) :
    (foldIx l st = 0 → foldIx l (st + 1) = foldM l - 1) ∧ (foldIx l st ≠ 0 → foldIx l (st + 1) = foldIx l st - 1) := by
  unfold foldIx
  rcases foNat l hl with ⟨-, -, h1, h2, -⟩ | ⟨-, -, h1, h2, -⟩ <;> rw [h2] at h <;> rw [h1, h2] <;> omega

/-- After the hash call: next node, next header, next pair block. -/
private theorem fold_post {image : Image} {b : Word} (hc : CodeAt image b CODE_VF_run_fold) (l tree lf c st n : Nat) (es : List Node) (ans : BitVec 256) (hl : l < 4) (hst : st + (n + 1) ≤ htW l - 1)
    (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 58)) (h5 : s.getReg .x5 = 0#64) (h7 : s.getReg .x7 = 1#64 <<< 33) (h10 : s.getReg .x10 = BitVec.ofNat 64 (pairA (foldIx l st) + 8))
    (h11 : s.getReg .x11 = 64#64) (h12 : s.getReg .x12 = ADDR_HOUT) (h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c st 0) (h14 : s.getReg .x14 = 136#64)
    (h15 : s.getReg .x15 = BitVec.ofNat 64 (72 * foldM l)) (h16 : s.getReg .x16 = BitVec.ofNat 64 (n + 1)) (h17 : s.getReg .x17 = 6024#64)
    (hw0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64) (hw1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64) (hw2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64)
    (hblk : ∀ p < foldM l, PB s tree es p) :
    ∃ t k cy, k ≤ 15 ∧ cy ≤ 18 ∧ Steps image s k cy t ∧ LoopSt t l tree lf c (st + 1) n (chainNodeOf ans) es ∧ t.pc = b + BitVec.ofNat 64 (4 * if n = 0 then 73 else 50) ∧
      RegsPreserved lpClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hN := foNat l hl
  have hp8 : foldIx l st < foldM l := Nat.mod_lt _ (by omega)
  have hst1 := symRun_reloc rfPostS (by rfl) (show CodeAt image _ rfPost by simpa [rfPost] using CodeAt.sub hc 58 12 (by decide)) s hpc (by
    simp only [Result.obligs, rfPostS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h12, ADDR_HOUT]; decide)
  set u := rfPostS.res.st.toState s (rfPostS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 58)) - 0x1000#64)) with hu
  have hur : RegsPreserved [.x6, .x13, .x16, .x28, .x29, .x30] s u := SymState.regsPreserved rfl s _
  have hum : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u13 : u.getReg .x13 = packHdr0 0 KIND_F_HT l lf c (st + 1) 0 := by
    simp only [hu, SymState.toState_getReg, rfPostS.res, RegFile.get, E.eval, BinOp.eval, h13, h7]
    exact packHdr0_add_step KIND_F_HT l lf c st (by omega)
  have u16 : u.getReg .x16 = BitVec.ofNat 64 n := by
    simp only [hu, SymState.toState_getReg, rfPostS.res, RegFile.get, E.eval, BinOp.eval, h16]
    exact bv_add_neg_one (by omega)
  have unode : NodeRegs u .x28 .x29 .x30 (chainNodeOf ans) := by
    obtain ⟨e0, e1, e2⟩ := fold_node ans
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hu, SymState.toState_getReg, rfPostS.res, RegFile.get, E.eval, BinOp.eval, h12, h14, hw0, hw1, hw2]
    · exact e0.symm
    · exact e1.symm
    · exact e2.symm
  -- the pointer before the last two instructions
  have hmid : ∃ v k, k ≤ 1 ∧ Steps image u k k v ∧ v.pc = b + BitVec.ofNat 64 (4 * 71) ∧ RegsPreserved [.x10] u v ∧ (∀ a, v.getMem a = u.getMem a) ∧
      v.getReg .x10 = BitVec.ofNat 64 (pairA (if foldIx l st = 0 then foldM l else foldIx l st) + 8) := by
    by_cases h0 : foldIx l st = 0
    · have hupc : u.pc = b + BitVec.ofNat 64 (4 * 70) := by
        simp only [hu, SymState.toState_pc, rfPostS.res, E.eval, h10, h17, h0, CmpOp.eval]; exact bv_reloc_off b _ _ _ rfl
      have hst2 := symRun_reloc rfAddS (by rfl) (show CodeAt image _ rfAdd by simpa [rfAdd] using CodeAt.sub hc 70 1 (by decide)) u hupc (by simp [Result.obligs, rfAddS.res, Oblig.all])
      refine ⟨_, 1, le_rfl, hst2, ?_, SymState.regsPreserved rfl u _, SymState.memEq_of_nil rfl u _, ?_⟩
      · simp only [SymState.toState_pc, rfAddS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
      · simp only [SymState.toState_getReg, rfAddS.res, RegFile.get, E.eval, BinOp.eval, hur .x10 (by decide), hur .x15 (by decide), h10, h15, h0, if_true, ← BitVec.ofNat_add, pairA]
        congr 1; ring
    · refine ⟨u, 0, by omega, Steps.refl u, ?_, RegsPreserved.refl _ _, fun _ => rfl, ?_⟩
      · have hne : BitVec.ofNat 64 (pairA (foldIx l st) + 8) ≠ 6024#64 := by
          intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by unfold pairA; omega)] at this; simp only [pairA] at this
          have e : (6024#64).toNat = 6024 := rfl
          omega
        simp only [hu, SymState.toState_pc, rfPostS.res, E.eval, h10, h17, CmpOp.eval, bne_iff_ne, if_pos hne]; exact bv_reloc_off b _ _ _ rfl
      · rw [hur .x10 (by decide), h10, if_neg h0]
  obtain ⟨v, k, hk, hstv, hvpc, hvr, hvm, v10⟩ := hmid
  have hst3 := symRun_reloc rfEndS (by rfl) (show CodeAt image _ rfEnd by simpa [rfEnd] using CodeAt.sub hc 71 2 (by decide)) v hvpc (by simp [Result.obligs, rfEndS.res, Oblig.all])
  set t := rfEndS.res.st.toState v (rfEndS.res.pc.eval v + ((b + BitVec.ofNat 64 (4 * 71)) - 0x1000#64)) with ht
  have htr : RegsPreserved [.x10] v t := SymState.regsPreserved rfl v _
  have htm : ∀ a, t.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  have hut : RegsPreserved [.x10] u t := hvr.trans htr (fun _ h => h) (fun _ h => h)
  have hall : RegsPreserved lpClob s t := hur.trans hut (by decide) (by decide)
  have hmem : ∀ a, t.getMem a = s.getMem a := fun a => by rw [htm, hvm, hum]
  refine ⟨t, 12 + k + 2, 15 + k + 2, by omega, by omega, (hst1.trans hstv).trans hst3, ⟨?_, ?_, fun hn => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hall, hmem⟩
  · rw [hall .x5 (by decide), h5]
  · rw [hall .x7 (by decide), h7]
  · simp only [ht, SymState.toState_getReg, rfEndS.res, RegFile.get, E.eval, BinOp.eval, v10]
    have hx := ix_next hl (show st + 1 ≤ htW l - 2 by omega)
    have e : ∀ q q' : Nat, q < 9 → q' + 1 = q → (BitVec.ofNat 64 (pairA q + 8) + 18446744073709551544#64 : Word) = BitVec.ofNat 64 (pairA q' + 8) := by
      intro q q' hq hq'; subst hq'
      have : q' < 8 := by omega
      interval_cases q' <;> decide
    by_cases h0 : foldIx l st = 0
    · rw [if_pos h0, hx.1 h0]; exact e _ _ (by omega) (by omega)
    · rw [if_neg h0, hx.2 h0]; exact e _ _ (by omega) (by omega)
  · rw [hall .x11 (by decide), h11]
  · rw [hall .x12 (by decide), h12]
  · rw [hut .x13 (by decide), u13]
  · rw [hall .x14 (by decide), h14]
  · rw [hall .x15 (by decide), h15]
  · rw [hut .x16 (by decide), u16]
  · rw [hall .x17 (by decide), h17]
  · exact ⟨by rw [hut .x28 (by decide)]; exact unode.1, by rw [hut .x29 (by decide)]; exact unode.2.1, by rw [hut .x30 (by decide)]; exact unode.2.2⟩
  · exact fun p hp => (hblk p hp).frame fun d _ => hmem _
  · simp only [ht, SymState.toState_pc, rfEndS.res, E.eval, hvr .x16 (by decide), u16, CmpOp.eval]
    by_cases h0 : n = 0
    · subst h0; exact bv_reloc_off b _ _ _ rfl
    · have hne : BitVec.ofNat 64 n ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h0 this
      simp only [bne_iff_ne, if_pos hne, if_neg h0]; exact bv_reloc_off b _ _ _ rfl

private theorem fold_step {image : Image} {b : Word} (hc : CodeAt image b CODE_VF_run_fold) (l tree lf c st n : Nat) (x : Node) (es : List Node) (hl : l < 4) (hst : st + (n + 1) ≤ htW l - 1)
    (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 50)) (h : LoopSt s l tree lf c st (n + 1) x es) :
    SimRun image s (hQuery (wireFold l tree lf c st x (pairOf es (foldIx l st)))) 23 fun t ans k =>
      LoopSt t l tree lf c (st + 1) n (chainNodeOf ans) es ∧ t.pc = b + BitVec.ofNat 64 (4 * if n = 0 then 73 else 50) ∧ RegsPreserved lpClob s t ∧ MemEqOutside foldRng s t ∧ Cost k 25 1 := by
  have hN := foNat l hl
  have hp8 : foldIx l st < foldM l := Nat.mod_lt _ (by omega)
  have h10 := h.h10 (by omega)
  have hB := h.blk _ hp8
  generalize hP : pairOf es (foldIx l st) = P at *
  have hp : foldIx l st < 8 := by omega
  have hst1 := symRun_reloc rfPreS (by rfl) (show CodeAt image _ rfPre by simpa [rfPre] using CodeAt.sub hc 50 7 (by decide)) s hpc (by
    simp only [Result.obligs, rfPreS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h10, pairA]
    generalize foldIx l st = p at hp
    clear * - hp
    interval_cases p <;> decide)
  set u := rfPreS.res.st.toState s (rfPreS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 50)) - 0x1000#64)) with hu
  have hupc : u.pc = b + BitVec.ofNat 64 (4 * 57) := by
    simp only [hu, SymState.toState_pc, rfPreS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
  have hur : RegsPreserved [.x6, .x31] s u := SymState.regsPreserved rfl s _
  -- what the block writes
  have hne : ∀ a : Nat, a < 2 ^ 64 → a ≠ pairA (foldIx l st) + 8 → a ≠ pairA (foldIx l st) + 24 → a ≠ pairA (foldIx l st) + 32 → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
    intro a ha e1 e2 e3
    rw [hu, SymState.toState_getMem]
    refine memEval_eq_of_ne s _ _ fun kv hkv => ?_
    simp only [rfPreS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq
       simp only [Addr.eval, E.eval, h10, BitVec.toNat_add, BitVec.toNat_ofNat, pairA] at this e1 e2 e3; omega)
  have hmo : MemEqOutside foldRng s u := fun a ha => by
    have h1 := ha (0x1780, 0x19c0) (by simp)
    have := hne a.toNat a.isLt (by simp only [pairA]; omega) (by simp only [pairA]; omega) (by simp only [pairA]; omega)
    simpa using this
  have hf : fetch image u = some (.base .ECALL) := by rw [CodeAt.fetch_at hc 57 0x00000073#32 rfl u hupc, decode_ecall]
  have u10 : u.getReg .x10 = BitVec.ofNat 64 (pairA (foldIx l st) + 8) := by rw [hur .x10 (by decide), h10]
  have u11 : u.getReg .x11 = 64#64 := by rw [hur .x11 (by decide), h.h11]
  have u12 : u.getReg .x12 = ADDR_HOUT := by rw [hur .x12 (by decide), h.h12]
  have eN : (BitVec.ofNat 64 (pairA (foldIx l st) + 8)).toNat = pairA (foldIx l st) + 8 := bv_ofNat_toNat_of_lt (by simp only [pairA]; omega)
  have hv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u _ ADDR_HOUT 1 u10 u11 u12 le_rfl (by rw [eN]; simp only [pairA]; omega) (by rw [eN]; simp only [pairA, MEMORY_BYTES]; omega) (by decide) (by decide)
  have hq : hashInput u = wireFold l tree lf c st x P := by
    unfold wireFold wireCircuit
    apply hashInput_eq_mkQuery u _ 1 le_rfl _ u10 u11 (by rw [eN]; simp only [pairA]; omega) (by rw [eN]; simp only [pairA]; omega)
    have hk : ∀ a, a < 2 ^ 63 → a ≠ pairA (foldIx l st) + 8 → a ≠ pairA (foldIx l st) + 24 → a ≠ pairA (foldIx l st) + 32 → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha => hne a (by omega)
    obtain ⟨b0, b1, b2, b3, b4, b5⟩ := hB
    rw [hP] at b0 b2 b3 b4 b5
    intro j hj
    rw [← BitVec.ofNat_add]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [if_pos rfl, ← fold_hdr]
      rw [← b0, ← h.node.2.2, ← h.h13]
      have e8 : s.getReg .x10 + 18446744073709551608#64 = BitVec.ofNat 64 (pairA (foldIx l st)) := by
        rw [h10]; generalize foldIx l st = p at hp; clear * - hp; interval_cases p <;> decide
      simp only [hu, SymState.toState_getMem, rfPreS.res, memEval, Addr.eval, E.eval, BinOp.eval, e8, h10]
      simp only [pairA]
      generalize foldIx l st = p at hp
      clear * - hp
      interval_cases p <;> simp
    · exact (hk (pairA (foldIx l st) + 16) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b1
    · simp only [hu, SymState.toState_getMem, rfPreS.res, memEval, Addr.eval, E.eval, BinOp.eval, h10, h.node.1, h.node.2.1]
      simp only [pairA]
      generalize foldIx l st = p at hp
      clear * - hp
      interval_cases p <;> simp [nodesPayloadWord]
    · simp only [hu, SymState.toState_getMem, rfPreS.res, memEval, Addr.eval, E.eval, BinOp.eval, h10, h.node.1, h.node.2.1]
      simp only [pairA]
      generalize foldIx l st = p at hp
      clear * - hp
      interval_cases p <;> simp [nodesPayloadWord]
    · exact (hk (pairA (foldIx l st) + 40) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b2
    · exact (hk (pairA (foldIx l st) + 48) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b3
    · exact (hk (pairA (foldIx l st) + 56) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b4
    · exact (hk (pairA (foldIx l st) + 64) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b5
  have hhash := SimRun.of_hash hf (by rw [hur .x5 (by decide), h.h5]) hv hq
  refine ((SimRun.steps_then hst1 hhash).then_steps_var (M := 15) ?_).conseq (by decide) fun t a k hp _ => hp
  rintro _ ans k ⟨k', ⟨rfl, rfl⟩, _, rfl⟩ _
  have hw := writeHash_getMem_words u ans
  rw [u12] at hw
  have hwo : ∀ a : Word, a.toNat < 0x1040 ∨ 0x1060 ≤ a.toNat → (writeHash u ans).getMem a = u.getMem a := fun a ha => by
    apply writeHash_getMem_ne u ans a <;> (rw [u12]; rintro rfl; revert ha; decide)
  obtain ⟨t, k, cy, hk, hcy, hst2, hL, hpt, hrt, hmt⟩ := fold_post hc l tree lf c st n es ans hl hst (writeHash u ans) (by rw [writeHash_pc, hupc, BitVec.add_assoc]; rfl)
    (by rw [writeHash_getReg, hur .x5 (by decide), h.h5]) (by rw [writeHash_getReg, hur .x7 (by decide), h.h7]) (by rw [writeHash_getReg, u10]) (by rw [writeHash_getReg, u11])
    (by rw [writeHash_getReg, u12]) (by rw [writeHash_getReg, hur .x13 (by decide), h.h13]) (by rw [writeHash_getReg, hur .x14 (by decide), h.h14])
    (by rw [writeHash_getReg, hur .x15 (by decide), h.h15]) (by rw [writeHash_getReg, hur .x16 (by decide), h.h16]) (by rw [writeHash_getReg, hur .x17 (by decide), h.h17])
    hw.1 hw.2.1 hw.2.2.1
    (fun q hq => (h.blk q hq).frame fun d hd => by
      have e : (BitVec.ofNat 64 (pairA q + d)).toNat = pairA q + d := bv_ofNat_toNat_of_lt (by simp only [pairA]; omega)
      rw [hwo _ (by rw [e]; simp only [pairA]; omega)]
      exact hne _ (by simp only [pairA]; omega) (by simp only [pairA]; omega) (by simp only [pairA]; omega) (by simp only [pairA]; omega))
  refine ⟨k, cy, t, hk, hst2, hL, hpt, ?_, fun a ha => ?_, ?_⟩
  · exact hur.trans ((writeHash_regsPreserved lpClob u ans).trans hrt (fun _ h => h) (fun _ h => h)) (by decide) (fun _ h => h)
  · have h1 := ha (0x1000, 0x1060) (by simp)
    rw [hmt, hwo a (by omega), hmo a ha]
  · simp only [Cost, ExecCost.add, wireFold, wireCircuit, mkQuery_blocks, rfPreS.res]; omega

private theorem fold_loop {image : Image} {b : Word} (hc : CodeAt image b CODE_VF_run_fold) (l tree lf c : Nat) (es : List Node) (hl : l < 4) :
    ∀ (n st : Nat) (x : Node) (s : MachineState), st + n ≤ htW l - 1 → s.pc = b + BitVec.ofNat 64 (4 * if n = 0 then 73 else 50) → LoopSt s l tree lf c st n x es →
      SimRun image s (foldChainM l tree lf c es st n x) (23 * n) fun t y k =>
        NodeRegs t .x28 .x29 .x30 y ∧ (∀ p < foldM l, PB t tree es p) ∧ t.pc = b + BitVec.ofNat 64 (4 * 73) ∧ RegsPreserved lpClob s t ∧ MemEqOutside foldRng s t ∧ Cost k (25 * n) n := by
  intro n
  induction n with
  | zero =>
    intro st x s _ hpc h
    refine (SimRun.of_steps_val x (Steps.refl s)).conseq (by omega) ?_
    rintro t y k ⟨rfl, rfl, rfl⟩ _
    exact ⟨h.node, h.blk, hpc, RegsPreserved.refl _ _, MemEqOutside.refl _ _, by simp [Cost]⟩
  | succ n ih =>
    intro st x s hst hpc h
    rw [if_neg (by omega)] at hpc
    refine ((fold_step hc l tree lf c st n x es hl hst s hpc h).bind fun u ans k hu _ => ih (st + 1) (chainNodeOf ans) u (by omega) hu.2.1 hu.1).conseq (by omega) ?_
    rintro t y k ⟨u, ans, k1, k2, ⟨-, -, hr1, hm1, hk1⟩, -, ⟨hn, hb, hp, hr2, hm2, hk2⟩, -, rfl⟩ _
    refine ⟨hn, hb, hp, hr1.trans hr2 (fun _ h => h) (fun _ h => h), hm1.trans hm2, ?_⟩
    simp only [Cost, ExecCost.add] at *; constructor
    · have := hk1.1; have := hk2.1; rw [Nat.mul_add]; omega
    · omega

/-! ### `run_fold` -/

private theorem hdr_toNat (K l lf c : Nat) : (packHdr0 0 K l lf c 0 0).toNat = (K % 16) * 2 ^ 8 + (l % 16) * 2 ^ 12 + (lf % 4096) * 2 ^ 16 + (c % 32) * 2 ^ 28 := by
  unfold packHdr0
  rw [bv_ofNat_toNat_of_lt (by omega)]; omega

private theorem hdr_chain (K l lf c : Nat) (hc : c < 32) : (packHdr0 0 K l lf c 0 0 >>> 28 : Word) = BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, hdr_toNat, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega)]; omega

private theorem hdr_layer (K l lf c : Nat) : ((packHdr0 0 K l lf c 0 0 >>> 12) &&& 1#64 : Word) = BitVec.ofNat 64 (l % 2) := by
  apply BitVec.eq_of_toNat_eq
  have e : (1#64 : Word).toNat = 2 ^ 1 - 1 := rfl
  rw [BitVec.toNat_and, e, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, hdr_toNat, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega)]; omega

private theorem rf_head {image : Image} {b : Word} (hc : CodeAt image b CODE_VF_run_fold) (s : MachineState) (l lf c : Nat) (hl : l < 4) (hcL : c < 32) (hpc : s.pc = b)
    (h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0) :
    ∃ u, Steps image s 5 5 u ∧ u.pc = b + BitVec.ofNat 64 (4 * if c < foldA l then 74 else 5) ∧ RegsPreserved [.x5, .x6, .x7] s u ∧ (∀ a, u.getMem a = s.getMem a) ∧
      u.getReg .x5 = BitVec.ofNat 64 c ∧ u.getReg .x6 = BitVec.ofNat 64 (l % 2) ∧ u.getReg .x7 = BitVec.ofNat 64 (foldA l) := by
  have hN := foNat l hl
  have hst := symRun_reloc rfHeadS (by rfl) (show CodeAt image b rfHead by simpa [rfHead] using CodeAt.sub hc 0 5 (by decide)) s hpc (by simp [Result.obligs, rfHeadS.res, Oblig.all])
  have e5 := hdr_chain KIND_F_HT l lf c hcL
  have e6 := hdr_layer KIND_F_HT l lf c
  have e7 : (BitVec.ofNat 64 (l % 2) + 14#64 : Word) = BitVec.ofNat 64 (foldA l) := by
    clear * - hl; interval_cases l <;> decide
  refine ⟨_, hst, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, rfHeadS.res, E.eval, BinOp.eval, h13]
    change (if CmpOp.ltu.eval (packHdr0 0 KIND_F_HT l lf c 0 0 >>> 28) (((packHdr0 0 KIND_F_HT l lf c 0 0 >>> 12) &&& 1#64) + 14#64) then _ else _) + _ = _
    rw [e5, e6, e7]
    simp only [CmpOp.eval, BitVec.ult, bv_ofNat_toNat_of_lt (show c < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show foldA l < 2 ^ 64 by omega), decide_eq_true_eq]
    by_cases h : c < foldA l
    · simp only [if_pos h]; exact bv_reloc_eq b _ _ rfl
    · simp only [if_neg h]; exact bv_reloc_eq b _ _ rfl
  · simp only [SymState.toState_getReg, rfHeadS.res, RegFile.get, E.eval, BinOp.eval, h13]; exact e5
  · simp only [SymState.toState_getReg, rfHeadS.res, RegFile.get, E.eval, BinOp.eval, h13]; exact e6
  · simp only [SymState.toState_getReg, rfHeadS.res, RegFile.get, E.eval, BinOp.eval, h13]
    exact (congrArg (· + 14#64) e6).trans e7

/-- To word 27, with the pair blocks in place. -/
private theorem rf_pairs {image : Image} {b : Word} (hc : CodeAt image b CODE_VF_run_fold) (s : MachineState) (l tree c : Nat) (es : List Node) (hl : l < 4) (hcL : c < 32) (hes : es.length = foldA l)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 5)) (h5 : s.getReg .x5 = BitVec.ofNat 64 c) (h6 : s.getReg .x6 = BitVec.ofNat 64 (l % 2)) (h7 : s.getReg .x7 = BitVec.ofNat 64 (foldA l))
    (h14 : s.getReg .x14 = BitVec.ofNat 64 tree) (hE : if c = foldA l then EndsIn s l es else PairBlk s l tree es) :
    ∃ u k, k + 43 ≤ foldC l c ∧ Steps image s k k u ∧ u.pc = b + BitVec.ofNat 64 (4 * 27) ∧ RegsPreserved [.x7, .x28, .x29, .x30, .x31] s u ∧ MemEqOutside foldRng s u ∧ ∀ p < foldM l, PB u tree es p := by
  have hN := foNat l hl
  have hst := symRun_reloc rfSelS (by rfl) (show CodeAt image _ rfSel by simpa [rfSel] using CodeAt.sub hc 5 1 (by decide)) s hpc (by simp [Result.obligs, rfSelS.res, Oblig.all])
  set u := rfSelS.res.st.toState s (rfSelS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 5)) - 0x1000#64)) with hu
  have hur : RegsPreserved [] s u := SymState.regsPreserved rfl s _
  have hum : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  by_cases h : c = foldA l
  · rw [if_pos h] at hE
    have hupc : u.pc = b + BitVec.ofNat 64 (4 * 6) := by
      simp only [hu, SymState.toState_pc, rfSelS.res, E.eval, h5, h7, h, CmpOp.eval, bne_self_eq_false, Bool.false_eq_true, if_false]; exact bv_reloc_off b _ _ _ rfl
    have hst2 := symRun_reloc rfIniS (by rfl) (show CodeAt image _ rfIni by simpa [rfIni] using CodeAt.sub hc 6 4 (by decide)) u hupc (by simp [Result.obligs, rfIniS.res, Oblig.all])
    set v := rfIniS.res.st.toState u (rfIniS.res.pc.eval u + ((b + BitVec.ofNat 64 (4 * 6)) - 0x1000#64)) with hv
    have hvr : RegsPreserved [.x7, .x28, .x29, .x30] u v := SymState.regsPreserved rfl u _
    have hvm : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
    obtain ⟨t, hst3, hpb, hr, hme, hpt⟩ := pair_loop hc tree (foldM l) es (by omega) (by omega) (foldM l - 1) 0 v (by omega)
      (by simp only [hv, SymState.toState_pc, rfIniS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl)
      (by simp only [hv, SymState.toState_getReg, rfIniS.res, RegFile.get, E.eval]; rfl)
      (by simp only [hv, SymState.toState_getReg, rfIniS.res, RegFile.get, E.eval])
      (by simp only [hv, SymState.toState_getReg, rfIniS.res, RegFile.get, E.eval, BinOp.eval, hur .x6 (by decide), h6]
          clear * - hl; interval_cases l <;> decide)
      (by simp only [hv, SymState.toState_getReg, rfIniS.res, RegFile.get, E.eval, BinOp.eval, hur .x24 (by decide), hE.hi, pow_zero, Nat.div_one])
      (by rw [hvr .x14 (by decide), hur .x14 (by decide), h14])
      (fun i hi => by rw [hvm, hum, hvm, hum]; exact hE.mem i hi)
    refine ⟨t, 1 + 4 + 17 * (foldM l - 1 + 1), by rw [foldC, if_pos h]; omega, (hst.trans hst2).trans hst3, hpt, ?_, fun a ha => ?_, fun p hp => hpb p (by omega) hp⟩
    · exact (hur.trans hvr (c := [.x7, .x28, .x29, .x30, .x31]) (by decide) (by decide)).trans hr (by decide) (by decide)
    · have h1 := ha (0x1780, 0x19c0) (by simp)
      rw [hme a (fun rng hrng => by rw [List.mem_singleton] at hrng; subst hrng; exact h1), hvm, hum]
  · rw [if_neg h] at hE
    have hne : BitVec.ofNat 64 c ≠ BitVec.ofNat 64 (foldA l) := by
      intro e; have := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact h this
    refine ⟨u, 1, by rw [foldC, if_neg h], hst, ?_, hur.mono (by decide), fun a _ => hum a, fun p hp => PB.frame (hE p hp) fun d _ => hum _⟩
    simp only [hu, SymState.toState_pc, rfSelS.res, E.eval, h5, h7, CmpOp.eval, bne_iff_ne, if_pos hne]; exact bv_reloc_off b _ _ _ rfl

private theorem rfSet_ptr (l st : Nat) (hl : l < 4) (hst : st ≤ htW l - 2) :
    (rv64_remu (((0#64 - BitVec.ofNat 64 (l % 2)) &&& 18446744073709551605#64) + 52#64 - BitVec.ofNat 64 st) (BitVec.ofNat 64 (l % 2) + 7#64) * 72#64 + 6024#64 : Word) =
      BitVec.ofNat 64 (pairA (foldIx l st) + 8) := by
  have hN := foNat l hl
  have e1 : (((0#64 - BitVec.ofNat 64 (l % 2)) &&& 18446744073709551605#64) + 52#64 : Word) = BitVec.ofNat 64 (htW l - 2) := by
    clear * - hl; interval_cases l <;> decide
  have e2 : (BitVec.ofNat 64 (l % 2) + 7#64 : Word) = BitVec.ofNat 64 (foldM l) := by
    clear * - hl; interval_cases l <;> decide
  have e3 : rv64_remu (BitVec.ofNat 64 (htW l - 2 - st)) (BitVec.ofNat 64 (foldM l)) = BitVec.ofNat 64 (foldIx l st) := by
    have hne : BitVec.ofNat 64 (foldM l) ≠ 0#64 := by
      clear * - hl; interval_cases l <;> decide
    have hp8 : foldIx l st < foldM l := Nat.mod_lt _ (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [rv64_remu_toNat _ _ hne, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; rfl
  rw [e1, e2, bv_ofNat_sub hst (by omega), e3, show (72#64 : Word) = BitVec.ofNat 64 72 from rfl, show (6024#64 : Word) = BitVec.ofNat 64 6024 from rfl, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1; unfold pairA; ring

theorem runFoldHigh_of {image : Image} {b rc : Word} (h : FoldAtV image b rc) : RunFoldHigh image b := by
  have hc := h.fold
  intro s l tree lf c st n x es hpc hl hcA hcL hst hes ha hE
  have hN := foNat l hl
  obtain ⟨u, hst1, hupc, hur, hum, u5, u6, u7⟩ := rf_head hc s l lf c hl (by omega) hpc ha.hdr
  rw [if_neg (by omega)] at hupc
  obtain ⟨v, k, hk, hst2, hvpc, hvr, hvm, hvb⟩ := rf_pairs hc u l tree c es hl (by omega) hes hupc u5 u6 u7 (by rw [hur .x14 (by decide), ha.tree]) (by
    split_ifs at hE ⊢
    · exact ⟨fun i hi => by rw [hum, hum]; exact hE.mem i hi, by rw [hur .x24 (by decide)]; exact hE.hi⟩
    · exact fun p hp => PB.frame (hE p hp) fun d _ => hum _)
  have hsv : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] s v := hur.trans hvr (by decide) (by decide)
  have hmv : MemEqOutside foldRng s v := fun a ha => by rw [hvm a ha, hum]
  have v6 : v.getReg .x6 = BitVec.ofNat 64 (l % 2) := by rw [hvr .x6 (by decide), u6]
  have hst3 := symRun_reloc rfBeqS (by rfl) (show CodeAt image _ rfBeq by simpa [rfBeq] using CodeAt.sub hc 27 1 (by decide)) v hvpc (by simp [Result.obligs, rfBeqS.res, Oblig.all])
  set w := rfBeqS.res.st.toState v (rfBeqS.res.pc.eval v + ((b + BitVec.ofNat 64 (4 * 27)) - 0x1000#64)) with hw
  have hwr : RegsPreserved [] v w := SymState.regsPreserved rfl v _
  have hwm : ∀ a, w.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  have hsw : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] s w := hsv.trans hwr (fun _ h => h) (by decide)
  have hmw : MemEqOutside foldRng s w := fun a ha => by rw [hwm, hmv a ha]
  by_cases h0 : n = 0
  · subst h0
    have hwpc' : w.pc = b + BitVec.ofNat 64 (4 * 116) := by
      simp only [hw, SymState.toState_pc, rfBeqS.res, E.eval, hsv .x16 (by decide), ha.n, CmpOp.eval]; exact bv_reloc_off b _ _ _ rfl
    have hwpc : w.pc = rc + BitVec.ofNat 64 (4 * 42) := by rw [hwpc', h.hrc, BitVec.add_assoc]; rfl
    refine (SimRun.of_steps_val x (((hst1.trans hst2).trans hst3).trans (Steps.of_ret h.chain 42 rfl w hwpc))).conseq (by simp only [rfBeqS.res]; omega) ?_
    rintro t y k' ⟨rfl, rfl, rfl⟩ _
    refine ⟨⟨?_, ?_, ?_⟩, fun p hp => PB.frame (hvb p hp) fun d _ => by rw [MachineState.getMem_setPC, hwm], ⟨?_, fun r hr => ?_, fun a ha => ?_⟩, ?_⟩
    · rw [MachineState.getReg_setPC, hsw .x10 (by decide)]; exact ha.node.1
    · rw [MachineState.getReg_setPC, hsw .x11 (by decide)]; exact ha.node.2.1
    · rw [MachineState.getReg_setPC, hsw .x12 (by decide)]; exact ha.node.2.2
    · change w.getReg .x1 &&& ~~~1#64 = _; rw [hsw .x1 (by decide)]
    · rw [MachineState.getReg_setPC]; exact (hsw.mono (by decide)) r hr
    · rw [MachineState.getMem_setPC]; exact hmw a ha
    · simp only [Cost, rfBeqS.res]; omega
  · have hne : BitVec.ofNat 64 n ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h0 this
    have hwpc : w.pc = b + BitVec.ofNat 64 (4 * 28) := by
      simp only [hw, SymState.toState_pc, rfBeqS.res, E.eval, hsv .x16 (by decide), ha.n, CmpOp.eval, beq_iff_eq, if_neg hne]; exact bv_reloc_off b _ _ _ rfl
    have hst4 := symRun_reloc rfSetS (by rfl) (show CodeAt image _ rfSet by simpa [rfSet] using CodeAt.sub hc 28 22 (by decide)) w hwpc (by simp [Result.obligs, rfSetS.res, Oblig.all])
    set z := rfSetS.res.st.toState w (rfSetS.res.pc.eval w + ((b + BitVec.ofNat 64 (4 * 28)) - 0x1000#64)) with hz
    have hzr : RegsPreserved leafClob w z := SymState.regsPreserved rfl w _
    have hzm : ∀ a, z.getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
    have w6 : w.getReg .x6 = BitVec.ofNat 64 (l % 2) := by rw [hwr .x6 (by decide), v6]
    have w15 : w.getReg .x15 = BitVec.ofNat 64 st := by rw [hsw .x15 (by decide), ha.st]
    have hL : LoopSt z l tree lf c st n x es := by
      refine ⟨?_, ?_, fun _ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, fun p hp => PB.frame (hvb p hp) fun d _ => by rw [hzm, hwm]⟩ <;>
        simp only [hz, SymState.toState_getReg, rfSetS.res, RegFile.get, E.eval, BinOp.eval, w6, w15]
      · rfl
      · exact rfSet_ptr l st hl (by omega)
      · rw [hsw .x13 (by decide), ha.hdr]; exact packHdr0_or_step KIND_F_HT l lf c st (by omega)
      · clear * - hl; interval_cases l <;> decide
      · rw [hsw .x16 (by decide), ha.n]
      · rw [hsw .x10 (by decide)]; exact ha.node.1
      · rw [hsw .x11 (by decide)]; exact ha.node.2.1
      · rw [hsw .x12 (by decide)]; exact ha.node.2.2
    have hrun := fold_loop hc l tree lf c es hl n st x z hst (by
      rw [if_neg h0]; simp only [hz, SymState.toState_pc, rfSetS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl) hL
    refine ((SimRun.steps_then (((hst1.trans hst2).trans hst3).trans hst4) hrun).then_steps_var (M := 5) (Q := fun t y k =>
      NodeRegs t .x10 .x11 .x12 y ∧ PairBlk t l tree es ∧ Ret s t leafClob [(0x1000, 0x1060), (0x1780, 0x19c0)] ∧ Cost k (foldC l c + 25 * n) n) ?_).conseq
      (by simp only [rfBeqS.res, rfSetS.res]; omega) fun t a k hp _ => hp
    rintro t y _ ⟨k', ⟨tn, tb, tpc, tr, tm, tk⟩, -, rfl⟩ -
    have hst4j := symRun_reloc rfJS (by rfl) (show CodeAt image _ rfJ by simpa [rfJ] using CodeAt.sub hc 73 1 (by decide)) t tpc (by simp [Result.obligs, rfJS.res, Oblig.all])
    set j := rfJS.res.st.toState t (rfJS.res.pc.eval t + ((b + BitVec.ofNat 64 (4 * 73)) - 0x1000#64)) with hj
    have hjpc' : j.pc = b + BitVec.ofNat 64 (4 * 113) := by
      simp only [hj, SymState.toState_pc, rfJS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
    have hjpc : j.pc = rc + BitVec.ofNat 64 (4 * 39) := by rw [hjpc', h.hrc, BitVec.add_assoc]; rfl
    have hjr : RegsPreserved [] t j := SymState.regsPreserved rfl t _
    have hjm : ∀ a, j.getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
    have hst5 := symRun_reloc rfFinS (by rfl) (show CodeAt image _ rfFin by simpa [rfFin] using CodeAt.sub h.chain 39 3 (by decide)) j hjpc (by simp [Result.obligs, rfFinS.res, Oblig.all])
    set f := rfFinS.res.st.toState j (rfFinS.res.pc.eval j + ((rc + BitVec.ofNat 64 (4 * 39)) - 0x1000#64)) with hf
    have hfpc : f.pc = rc + BitVec.ofNat 64 (4 * 42) := by
      simp only [hf, SymState.toState_pc, rfFinS.res, E.eval]; exact bv_reloc_off rc _ _ _ rfl
    have hfr : RegsPreserved [.x10, .x11, .x12] j f := SymState.regsPreserved rfl j _
    have hfm : ∀ a, f.getMem a = j.getMem a := SymState.memEq_of_nil rfl j _
    have hall : RegsPreserved leafClob s f :=
      (((hsw.trans hzr (c := leafClob) (by decide) (fun _ h => h)).trans tr (c := leafClob) (fun _ h => h) (by decide)).trans hjr (fun _ h => h) (by decide)).trans hfr (fun _ h => h) (by decide)
    refine ⟨5, 5, _, le_rfl, (hst4j.trans hst5).trans (Steps.of_ret h.chain 42 rfl f hfpc), ⟨?_, ?_, ?_⟩, fun p hp => PB.frame (tb p hp) fun d _ => by rw [MachineState.getMem_setPC, hfm, hjm], ⟨?_, fun r hr => ?_, fun a ha => ?_⟩, ?_⟩
    · rw [MachineState.getReg_setPC]; simp only [hf, SymState.toState_getReg, rfFinS.res, RegFile.get, E.eval]; rw [hjr .x28 (by decide)]; exact tn.1
    · rw [MachineState.getReg_setPC]; simp only [hf, SymState.toState_getReg, rfFinS.res, RegFile.get, E.eval]; rw [hjr .x29 (by decide)]; exact tn.2.1
    · rw [MachineState.getReg_setPC]; simp only [hf, SymState.toState_getReg, rfFinS.res, RegFile.get, E.eval]; rw [hjr .x30 (by decide)]; exact tn.2.2
    · change f.getReg .x1 &&& ~~~1#64 = _; rw [hall .x1 (by decide)]
    · rw [MachineState.getReg_setPC]; exact hall r hr
    · rw [MachineState.getMem_setPC, hfm, hjm, tm a ha, hzm, hmw a ha]
    · simp only [Cost, ExecCost.add, rfBeqS.res, rfSetS.res, Nat.zero_add, Nat.add_zero] at tk ⊢; omega

/-- An ordinary chain. -/
theorem runFoldLow_of {image : Image} {b rc : Word} (h : FoldAtV image b rc) : RunFoldLow image b := by
  intro s l tree lf c st n x hpc hl hcA hst ha
  have hN := foNat l hl
  obtain ⟨u, hst1, hupc, hur, hum, -, -, -⟩ := rf_head h.fold s l lf c hl (by omega) hpc ha.hdr
  rw [if_pos hcA] at hupc
  obtain ⟨v, hst2, hvpc, hvr, hvm⟩ := foldGo_of h u hupc
  have hsv : RegsPreserved [.x5, .x6, .x7] s v := fun r hr => by rw [hvr, hur r hr]
  have hrun := RCV.runChain_spec h.chain v hvpc KIND_F_HT l lf c tree st n false x hst (by rw [hsv .x10 (by decide)]; exact ha.node.1) (by rw [hsv .x11 (by decide)]; exact ha.node.2.1)
    (by rw [hsv .x12 (by decide)]; exact ha.node.2.2) (by rw [hsv .x13 (by decide), ha.hdr]) (by rw [hsv .x14 (by decide), ha.tree]) (by rw [hsv .x15 (by decide), ha.st])
    (by rw [hsv .x16 (by decide), ha.n]) (by rw [hsv .x17 (by decide), ha.z]; rfl)
  rw [chainIdeal_eq_htChainM] at hrun
  refine (SimRun.steps_then (hst1.trans hst2) hrun).conseq (by omega) ?_
  rintro t y _ ⟨k, ⟨tpc, t0, t1, t2, tr, tm, -, tcy, tb, -⟩, -, rfl⟩ -
  refine ⟨⟨t0, t1, t2⟩, ⟨by rw [tpc, hsv .x1 (by decide)], hsv.trans tr (by decide) (by decide), fun a ha => by rw [tm a ha, hvm, hum]⟩, ?_⟩
  simp only [Cost, ExecCost.add, tb, Nat.zero_add]
  have e : (21 + ORACLE_QUERY_RISCV_CYCLES) * n = 21 * n + ORACLE_QUERY_RISCV_CYCLES * n := by ring
  rw [e] at tcy
  generalize ORACLE_QUERY_RISCV_CYCLES * n = q at *
  omega

end ShrincsGolfCandidate.S2769.Machine.FRV

/-! # `fold_ok` inside `ht_verify` (words 88 to 98): `FoldRunV`'s proof without `a0` and `ret`; an accepted word goes on at the word after it, a rejected
one jumps `F_OK_FAIL` bytes on, to the failing exit. -/

namespace ShrincsGolfCandidate.S2769.Machine.FOV

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM FoldOK)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private def foIni : List (BitVec 32) := CODE_VF_fold_ok.take 6
private def foTest : List (BitVec 32) := (CODE_VF_fold_ok.drop 6).take 2
private def foNext : List (BitVec 32) := (CODE_VF_fold_ok.drop 8).take 2
private def foNo : List (BitVec 32) := (CODE_VF_fold_ok.drop 10).take 1
shrincs_block foIniS := symRun {} foIni 0x1000#64 10
shrincs_block foTestS := symRun {} foTest 0x1000#64 4
shrincs_block foNextS := symRun {} foNext 0x1000#64 4
shrincs_block foNoS := symRun {} foNo 0x1000#64 4

private theorem foNat (l : Nat) (hl : l < 4) : (htL l = 21 ∧ foldA l = 14 ∧ foldM l = 7 ∧ htW l = 54 ∧ l % 2 = 0) ∨ (htL l = 22 ∧ foldA l = 15 ∧ foldM l = 8 ∧ htW l = 43 ∧ l % 2 = 1) := by
  interval_cases l <;> decide

/-- One digit: accepted, or on to the next digit, or rejected. -/
private theorem fo_step {image : Image} {b : Word} (hc : CodeAt image b CODE_VF_fold_ok) (L M i : Nat) (ds : List Nat) (hL : L < 32) (hM : M < 32) (hi : i < L) (hd : ds.getD i 0 < 2 ^ 64)
    (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 6)) (h7 : s.getReg .x7 = BitVec.ofNat 64 (0x1000 + 8 * i)) (h5 : s.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * L))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 M) (hw : WDigs s ds L) :
    ∃ t n, n ≤ 4 ∧ Steps image s n n t ∧ RegsPreserved [.x7, .x28] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      ((M ≤ ds.getD i 0 ∧ t.pc = b + BitVec.ofNat 64 (4 * 11)) ∨
       (ds.getD i 0 < M ∧ t.getReg .x7 = BitVec.ofNat 64 (0x1000 + 8 * (i + 1)) ∧ t.pc = b + BitVec.ofNat 64 (4 * if i + 1 < L then 6 else 10))) := by
  have e0 : s.getReg .x7 + 608#64 = BitVec.ofNat 64 (0x1260 + 8 * i) := by
    rw [h7, show (608#64 : Word) = BitVec.ofNat 64 608 from rfl, ← BitVec.ofNat_add]; congr 1; ring
  have hm : s.getMem (s.getReg .x7 + 608#64) = BitVec.ofNat 64 (ds.getD i 0) := by
    rw [e0, ← hw i hi]; congr 1; rw [BitVec.ofNat_add]
  have hst := symRun_reloc foTestS (by rfl) (show CodeAt image _ foTest by simpa [foTest] using CodeAt.sub hc 6 2 (by decide)) s hpc (by
    simp only [Result.obligs, foTestS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e0, and_true]
    exact accessValid_of_nat _ _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
  set u := foTestS.res.st.toState s (foTestS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 6)) - 0x1000#64)) with hu
  have hur : RegsPreserved [.x28] s u := SymState.regsPreserved rfl s _
  have hum : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  by_cases hge : M ≤ ds.getD i 0
  · refine ⟨u, 2, by omega, hst, hur.mono (by decide), hum, Or.inl ⟨hge, ?_⟩⟩
    simp only [hu, SymState.toState_pc, foTestS.res, E.eval, BinOp.eval, hm, h6, CmpOp.eval]
    rw [if_pos (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt hd, bv_ofNat_toNat_of_lt (show M < 2 ^ 64 by omega), Bool.not_eq_true', decide_eq_false_iff_not]; omega)]
    exact bv_reloc_off b _ _ _ rfl
  · have hupc : u.pc = b + BitVec.ofNat 64 (4 * 8) := by
      simp only [hu, SymState.toState_pc, foTestS.res, E.eval, BinOp.eval, hm, h6, CmpOp.eval]
      rw [if_neg (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt hd, bv_ofNat_toNat_of_lt (show M < 2 ^ 64 by omega), Bool.not_eq_true', decide_eq_false_iff_not]; omega)]
      exact bv_reloc_off b _ _ _ rfl
    have hst2 := symRun_reloc foNextS (by rfl) (show CodeAt image _ foNext by simpa [foNext] using CodeAt.sub hc 8 2 (by decide)) u hupc (by simp [Result.obligs, foNextS.res, Oblig.all])
    have e7 : u.getReg .x7 + 8#64 = BitVec.ofNat 64 (0x1000 + 8 * (i + 1)) := by
      rw [hur .x7 (by decide), h7, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 1
    refine ⟨_, 4, le_rfl, Steps.of_eq (hst.trans hst2) rfl rfl, hur.trans (SymState.regsPreserved (clob := [.x7]) rfl u _) (by decide) (by decide),
      fun a => (SymState.memEq_of_nil rfl u _ a).trans (hum a), Or.inr ⟨by omega, ?_, ?_⟩⟩
    · simp only [SymState.toState_getReg, foNextS.res, RegFile.get, E.eval, BinOp.eval]; exact e7
    · simp only [SymState.toState_pc, foNextS.res, E.eval, BinOp.eval, e7, hur .x5 (by decide), h5, CmpOp.eval]
      by_cases hl : i + 1 < L
      · rw [if_pos hl, if_pos (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show 0x1000 + 8 * (i + 1) < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show 0x1000 + 8 * L < 2 ^ 64 by omega), decide_eq_true_eq]; omega)]
        exact bv_reloc_off b _ _ _ rfl
      · rw [if_neg hl, if_neg (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show 0x1000 + 8 * (i + 1) < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show 0x1000 + 8 * L < 2 ^ 64 by omega), decide_eq_true_eq]; omega)]
        exact bv_reloc_off b _ _ _ rfl

/-- Distance from the start of `fold_ok` to the failing exit. -/
abbrev F_OK_FAIL : Nat := 0x268

private theorem fo_loop {image : Image} {b : Word} (hc : CodeAt image b CODE_VF_fold_ok) (L M : Nat) (ds : List Nat) (hL : L < 32) (hM : M < 32) (hds : ∀ c < L, ds.getD c 0 < 2 ^ 64) :
    ∀ (k i : Nat) (s : MachineState), i + (k + 1) = L → s.pc = b + BitVec.ofNat 64 (4 * 6) → s.getReg .x7 = BitVec.ofNat 64 (0x1000 + 8 * i) → s.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * L) →
      s.getReg .x6 = BitVec.ofNat 64 M → WDigs s ds L →
      ∃ t n, n ≤ 4 * (k + 1) + 1 ∧ Steps image s n n t ∧
        t.pc = (if ∃ j < k + 1, M ≤ ds.getD (i + j) 0 then b + BitVec.ofNat 64 (4 * 11) else b + BitVec.ofNat 64 F_OK_FAIL) ∧ RegsPreserved [.x7, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  intro k
  induction k with
  | zero =>
    intro i s hi hpc h7 h5 h6 hw
    obtain ⟨u, n, hn, hst, hur, hum, ⟨hge, hp⟩ | ⟨hlt, h7', hp⟩⟩ := fo_step hc L M i ds hL hM (by omega) (hds i (by omega)) s hpc h7 h5 h6 hw
    · refine ⟨u, n, by omega, hst, ?_, hur, hum⟩
      rw [hp, if_pos ⟨0, by omega, hge⟩]
    · rw [if_neg (by omega)] at hp
      have hst2 := symRun_reloc foNoS (by rfl) (show CodeAt image _ foNo by simpa [foNo] using CodeAt.sub hc 10 1 (by decide)) u hp (by simp [Result.obligs, foNoS.res, Oblig.all])
      refine ⟨_, n + 1, by omega, Steps.of_eq (hst.trans hst2) rfl rfl, ?_, hur.trans (SymState.regsPreserved (clob := []) rfl u _) (by decide) (by decide), fun a => (SymState.memEq_of_nil rfl u _ a).trans (hum a)⟩
      rw [if_neg (by rintro ⟨j, hj, h⟩; obtain rfl : j = 0 := by omega
                     rw [Nat.add_zero] at h; omega)]
      simp only [SymState.toState_pc, foNoS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
  | succ k ih =>
    intro i s hi hpc h7 h5 h6 hw
    obtain ⟨u, n, hn, hst, hur, hum, ⟨hge, hp⟩ | ⟨hlt, h7', hp⟩⟩ := fo_step hc L M i ds hL hM (by omega) (hds i (by omega)) s hpc h7 h5 h6 hw
    · refine ⟨u, n, by omega, hst, ?_, hur, hum⟩
      rw [hp, if_pos ⟨0, by omega, hge⟩]
    · rw [if_pos (by omega)] at hp
      obtain ⟨t, n', hn', hst', hp', hr', hm'⟩ := ih (i + 1) u (by omega) hp h7' (by rw [hur .x5 (by decide), h5]) (by rw [hur .x6 (by decide), h6])
        (fun c hc => by rw [hum]; exact hw c hc)
      refine ⟨t, n + n', by omega, hst.trans hst', ?_, hur.trans hr' (by decide) (by decide), fun a => (hm' a).trans (hum a)⟩
      rw [hp']; apply if_congr _ rfl rfl
      constructor
      · rintro ⟨j, hj, h⟩; exact ⟨j + 1, by omega, by rw [show i + (j + 1) = i + 1 + j by omega]; exact h⟩
      · rintro ⟨j, hj, h⟩
        cases j with
        | zero => rw [Nat.add_zero] at h; omega
        | succ j => exact ⟨j, by omega, by rw [show i + 1 + j = i + (j + 1) by omega]; exact h⟩

/-- `fold_ok` inside `ht_verify`: an accepted word goes on at the next word, a rejected one jumps `F_OK_FAIL` bytes on. -/
def FoldOkI (image : Image) (b : Word) : Prop :=
  ∀ (s : MachineState) (l : Nat) (ds : List Nat), s.pc = b → l < 4 → s.getReg .x10 = BitVec.ofNat 64 (htL l) → WDigs s ds (htL l) → (∀ c < htL l, ds.getD c 0 < 2 ^ 64) →
    ∃ t k, k ≤ 37 ∧ Steps image s k k t ∧ (t.pc = if FoldOK l ds then b + BitVec.ofNat 64 (4 * 11) else b + BitVec.ofNat 64 F_OK_FAIL) ∧
      RegsPreserved [.x5, .x6, .x7, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a

theorem foldOkI_of {image : Image} {b : Word} (hc : CodeAt image b CODE_VF_fold_ok) : FoldOkI image b := by
  intro s l ds hpc hl h10 hw hds
  have hst := symRun_reloc foIniS (by rfl) (show CodeAt image b foIni by simpa [foIni] using CodeAt.sub hc 0 6 (by decide)) s hpc (by simp [Result.obligs, foIniS.res, Oblig.all])
  set u := foIniS.res.st.toState s (foIniS.res.pc.eval s + (b - 0x1000#64)) with hu
  have hupc : u.pc = b + BitVec.ofNat 64 (4 * 6) := by
    simp only [hu, SymState.toState_pc, foIniS.res, E.eval]; exact bv_reloc_eq b _ _ rfl
  have hur : RegsPreserved [.x5, .x6, .x7] s u := SymState.regsPreserved rfl s _
  have hum : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have e : u.getReg .x7 = BitVec.ofNat 64 (0x1000 + 8 * foldA l) ∧ u.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * htL l) ∧ u.getReg .x6 = BitVec.ofNat 64 (foldM l) := by
    simp only [hu, SymState.toState_getReg, foIniS.res, RegFile.get, E.eval, BinOp.eval, h10]
    interval_cases l <;> decide
  have hn := foNat l hl
  obtain ⟨t, n, hn', hst', hp', hr', hm'⟩ := fo_loop hc (htL l) (foldM l) ds (by omega) (by omega) hds 6 (foldA l) u (by omega) hupc e.1 e.2.1 e.2.2 (fun c hc => by rw [hum]; exact hw c hc)
  refine ⟨_, 6 + n, by omega, hst.trans hst', ?_, hur.trans hr' (by decide) (by decide), fun a => ?_⟩
  · rw [hp']; exact if_congr Iff.rfl rfl rfl
  · rw [hm', hum]

/-- The words of `fold_ok` in `ht_verify`. -/
theorem codeAt_VF_fold_okI : CodeAt verifyImage (VF_PC_ht_verify + BitVec.ofNat 64 (4 * 88)) CODE_VF_fold_ok := by
  have h := CodeAt.sub codeAt_VF_ht_verify 88 11 (by decide +kernel)
  have e : (CODE_ht_verify.drop 88).take 11 = CODE_VF_fold_ok := by decide +kernel
  rwa [e] at h

theorem foldOkI_VF : FoldOkI verifyImage (VF_PC_ht_verify + BitVec.ofNat 64 (4 * 88)) := foldOkI_of codeAt_VF_fold_okI

end ShrincsGolfCandidate.S2769.Machine.FOV
