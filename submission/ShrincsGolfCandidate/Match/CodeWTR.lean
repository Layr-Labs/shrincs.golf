import ShrincsGolfCandidate.S2795.PairKCtA
import ShrincsGolfCandidate.Match.CodeWTQ
import ShrincsGolfCandidate.Match.CodeWSmall
import ShrincsGolfCandidate.Match.CodeWMid
import ShrincsGolfCandidate.Match.CodeWSheetP
/-! # Weighted middle code: the pair table from its certificates (`CodeWTR.lean`). Only what depends on the code; the rest is used from `S2795`. -/
/-! ### `S2795/PairLinkAll.lean` -/
section
/-! # The pair table from the certificates of rounds 0 and 1 (`PairLinkAll.lean`)

`pairLe_of`: one load, one number of first owners. `table_pair_of`: the statement of `table_pair` in `Security.lean`. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000
namespace PWP
open P512P hiding Dt1.m N0_real N1_real Num1 Num1.cG Num1.cO Num1.cV Num1.cW Num1.dO Num1.dU Num1.dV Num1.mk Num1.ok Num1.pD Num1.pH Num1.rG Num1.rO Num1.rV Num1.rW Num1.rY Num1.u1 Num1.u2 Num1.v0 Num1.v1 Num1.v2 Num1.v3 Num1.v4 Num1.w Num1.w8 Num1.yG Num1.yW Num1.yb Num1.yh cM_real card_pth cn4 cov_real mP mP_bij nx1_real ow0 pairLe_model pair_real ptM ptM_inj rd0 rd1 rdT rdT_tp tpM um_rdT
set_option linter.unusedSectionVars false
open Finset
open P512S hiding APg Bd ChkL DW F2 Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LW LW_ex LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq OO OO_sum PL PNok RCS_eq ScOK TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le TpM UU W4 W4_open W4p WL WL_eq Wd ZT base_ok cC cM card_wd cks_spec cksq_spec count count2 countQ countT countW cov0 cov0T covZ cov_tau cross cross1 d0_step dig dig_le expand fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep full_lt gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum gl_sum gps_sum gpt_wd gr gt21 gt_eq instNonemptyWd instTape instTpM inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok leaf2 load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole midV midV_eq midX midX_eq mom mom_split mom_succ mq_eq nG nG_eq nu_gpt okS okS_lv one oq_eq ot_eq own2 ownRound ownRound_self ownT own_cls own_fac own_leaf own_sum pairRound pairSum pairSum_paths pair_load pb_eq pbn pk pk_eq pk_slot pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 sbs_eq scQ scQ_ok scr sl7 sliceR_sound sp_eq step_ok sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tsA_spec tsQ tsQ_ok ts_ok tw tw_mob tw_sum two_moments ug_eq wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zTs zTs_eq zd zd_eq zpD_eq zp_eq
open PWS
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_mono umean_nonneg)
open ShrincsGolfCandidate.M167_2832.SplitFast (nth)
open ShrincsGolfCandidate.CodeW (PairLe)

/-! ### Smaller loads and weights -/
section
attribute [local instance 10] Classical.propDecidable
variable {q : ℕ}
end

/-! ### The weights at round 2 -/
/-- **The certificate of rounds 0 and 1** at load `q`, for `2 go` groups of `g` first owners: round 1 (`Num1`), and round 0 is at most `B`. -/
def Cert (L : L1T) (L0 : R0T) (q go g : ℕ) (B : ℚ) : Prop := ∃ D : Dt1, Num1 q (S2 q) L D ∧ r0B q go g D.X L0 ≤ B
theorem wt_all {q : ℕ} (h2 : 2 ≤ q) (hq : q ≤ 28) : WtOk (S2 q) ∧ Dif (S2 q).f1 (S2 q).f2 (S2 q).g1 (S2 q).g2 ∧ Dif (S2 q).n1 (S2 q).n2 (S2 q).h1 (S2 q).h2 := by
  interval_cases q <;> exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-! ### Round 1 -/
variable {I : Type} [Fintype I] [DecidableEq I] {n q : ℕ}
/-- **Round 1 from its numerical facts**: the value of rounds 1 to 14 obeys the tables `D.X`. -/
theorem val1_of (h2 : 2 ≤ q) (hq : q ≤ 28) (hI : Fintype.card I = q) {L : L1T} (hL : L.Ok) {D : Dt1} (N : Num1 q (S2 q) L D) :
    Val1 (I := I) (n := n) q D.X (pairRound1 (midV PWL.cL 12)) (ownRound1 (midV PWL.cL 12) (midX PWL.cL 12)) := by
  have : DecidableEq Fam := Classical.decEq _
  obtain ⟨wo, d1, d2⟩ := wt_all h2 hq
  have inv := PWL.mid2_iff (mid2_all h2 hq) hI
  revert N wo d1 d2 inv
  generalize S2 q = S
  intro N wo d1 d2 inv
  have hF : F1 S ≠ F2 S := d1.ne
  have hG : G1 S ≠ G2 S := d2.ne
  have uF1 : D.u S (F1 S) = D.u1 := if_pos rfl
  have uF2 : D.u S (F2 S) = D.u2 := if_neg hF.symm
  have c16 : (0 : ℚ) < 2 ^ 16 := by positivity
  have dv : ∀ {a b : ℕ}, a ≤ b → (a : ℚ) / 2 ^ 16 ≤ b / 2 ^ 16 := fun h => div_le_div_of_nonneg_right (by exact_mod_cast h) c16.le
  have e2 := dv wo.e2; have e1 := dv wo.e1
  have b1 := dv wo.b1; have f1 := dv wo.f1; have o1 := dv wo.o1
  have b2 := dv wo.b2; have f2 := dv wo.f2; have o2 := dv wo.o2
  norm_num at e2 e1 b1 f1 o1 b2 f2 o2
  have nn : ∀ a : ℕ, (0 : ℚ) ≤ a / 65536 := fun a => by positivity
  have g1b : (G1 S).be = S.n1.be / 65536 := by norm_num [G1, famQ]
  have g1f : (G1 S).e1 = S.n1.e1 / 65536 := by norm_num [G1, famQ]
  have g1o : (G1 S).e0 = S.n1.e0 / 65536 := by norm_num [G1, famQ]
  have g2b : (G2 S).be = S.n2.be / 65536 := by norm_num [G2, famQ]
  have g2f : (G2 S).e1 = S.n2.e1 / 65536 := by norm_num [G2, famQ]
  have g2o : (G2 S).e0 = S.n2.e0 / 65536 := by norm_num [G2, famQ]
  have both : ∀ {P : Fam → Prop}, P (G1 S) → P (G2 S) → ∀ g ∈ [G1 S, G2 S], P g := fun h1 h2 g hg => by
    rcases List.mem_pair.mp hg with rfl | rfl
    exacts [h1, h2]
  have i2 := PWL.in2_of (κ := 1229 / 1024) (u := D.u S) hI inv N.rW N.rG N.yW N.yG N.cW N.cG wo.p fun f hf => by
    rcases List.mem_pair.mp hf with rfl | rfl
    · change (F1 S).u ≤ D.u S (F1 S) ∧ (F1 S).v ≤ _ * D.u S (F1 S); rw [uF1]; exact N.u1
    · change (F2 S).u ≤ D.u S (F2 S) ∧ (F2 S).v ≤ _ * D.u S (F2 S); rw [uF2]; exact N.u2
  let pk (A B : Tb3) (g : Fam) : Tb3 := if g = G1 S then A else B
  have pk1 : ∀ A B, pk A B (G1 S) = A := fun A B => if_pos rfl
  have pk2 : ∀ A B, pk A B (G2 S) = B := fun A B => if_neg hG.symm
  let fm (A B : Fm0) (g : Fam) : Fm0 := if g = G1 S then A else B
  have fm1 : ∀ A B, fm A B (G1 S) = A := fun A B => if_pos rfl
  have fm2 : ∀ A B, fm A B (G2 S) = B := fun A B => if_neg hG.symm
  refine r1_val (κV := 1382 / 1024) (κO := 1536 / 1024) (e2 := S.e2 / 65536) (e1 := S.e1 / 65536) (kb := 3994 / 1024) (kh := 1229 / 1024) (VX := D.VX) (VO := D.VO) (Y := D.Y) (E2 := E2 S)
    (KO := L.KO) (KV := L.KV) (K0 := L.K0) (T := L.T) (T8 := fun _ => L.T8) (J := L.J) (S := L.S) (S8 := fun _ => L.S8) (w := D.w) (w8 := fun _ => D.w8) (KFH := pk L.B0 L.B1) (KFD := pk L.F0 L.F1) (KH := L.KH) (KD := L.KD)
    (f0 := ⟨D.V0, 3431 / 1024, 1233 / 1024, 1058 / 1024⟩) (fh := fm ⟨D.V1, 4, 1256 / 1024, 1102 / 1024⟩ ⟨D.V2, 4, 1353 / 1024, 1073 / 1024⟩) (fd := fm ⟨D.V3, 4, 1179 / 1024, 1102 / 1024⟩ ⟨D.V4, 4, 1213 / 1024, 1073 / 1024⟩)
    hI i2 N.cV (fun p t => (inv.mV p t).trans (N.rV _ _ _ (st_le hI p t))) N.cO (fun p t => (inv.mO p t).trans (N.rO _ _ _ (st_le hI p t)))
    (fun x y _ => by unfold E2; positivity) (nn _) (nn _) (fun p t t' h h' => ?_) N.yb N.yh (fun p t t' h => ?_)
    (fun Z _ _ M l x c => hL.kO Z M l x (c.trans hq)) (fun Z _ _ M l x c => hL.kV Z M l x (c.trans hq)) (fun Z _ _ M l m x z a b c => hL.t Z M l m x z a b (c.trans hq)) ?_
    (fun Z _ _ M M' l x d c => hL.j Z M M' l x d (c.trans hq)) (fun Z _ _ M l m x z a b c => hL.s Z M l m x z a b (c.trans hq)) ?_ N.w (fun _ _ => N.w8) (kw_le hq (nn _) zero_le_one ?_ le_rfl hL.k0) ?_ ?_
    (fun Z _ _ M l m x a b c => hL.kH Z M l m x a b (c.trans hq)) (fun Z _ _ M l m x a b c => hL.kD Z M l m x a b (c.trans hq)) N.ok N.pH N.pD N.dO N.dV N.dU ?_ ?_ ?_ ?_ ?_
  · refine (inv.m2 p t t' h h').trans (le_of_eq ?_)
    unfold m2E E2; norm_num
  · refine (inv.dY p t t' h).trans ?_
    exact mul_le_mul (N.rY _ _ _ (st_le hI p t)) (N.rY _ _ _ (st_le hI p t')) (tabN_nn _ _ _ _ _) ((tabN_nn _ _ _ _ _).trans (N.rY _ _ _ (st_le hI p t)))
  · exact both (fun Z _ _ M l x z c => hL.t8 _ (by rw [g1o]; exact nn _) (by rw [g1o]; linarith) Z M l x z (c.trans hq)) fun Z _ _ M l x z c => hL.t8 _ (by rw [g2o]; exact nn _) (by rw [g2o]; linarith) Z M l x z (c.trans hq)
  · exact both (fun Z _ _ M l x z c => hL.s8 _ (by rw [g1o]; exact nn _) (by rw [g1o]; linarith) Z M l x z (c.trans hq)) fun Z _ _ M l x z c => hL.s8 _ (by rw [g2o]; exact nn _) (by rw [g2o]; linarith) Z M l x z (c.trans hq)
  · linarith
  · refine both ?_ ?_
    · rw [pk1, g1b, g1o]; exact kw_le hq (nn _) (nn _) (by linarith) (by linarith) hL.b0
    · rw [pk2, g2b, g2o]; exact kw_le hq (nn _) (nn _) (by linarith) (by linarith) hL.b1
  · refine both ?_ ?_
    · rw [pk1, g1f, g1o]; exact kw_le hq (nn _) (nn _) (by linarith) (by linarith) hL.f0
    · rw [pk2, g2f, g2o]; exact kw_le hq (nn _) (nn _) (by linarith) (by linarith) hL.f1
  · change _ = _ :: [fm _ _ (G1 S), fm _ _ (G2 S)]; rw [fm1, fm2]; rfl
  · change _ = [fm _ _ (G1 S), fm _ _ (G2 S)]; rw [fm1, fm2]; rfl
  · exact ⟨N.v0, by dsimp only; linarith, by dsimp only; linarith⟩
  · refine both ?_ ?_
    · rw [pk1, fm1, g1b, g1f, g1o]; exact ⟨N.v1, by dsimp only; linarith, by dsimp only; linarith⟩
    · rw [pk2, fm2, g2b, g2f, g2o]; exact ⟨N.v2, by dsimp only; linarith, by dsimp only; linarith⟩
  · refine both ?_ ?_
    · rw [pk1, fm1, g1b, g1f, g1o]; exact ⟨N.v3, by dsimp only; linarith, by dsimp only; linarith⟩
    · rw [pk2, fm2, g2b, g2f, g2o]; exact ⟨N.v4, by dsimp only; linarith, by dsimp only; linarith⟩

/-! ### The table -/
/-- **One load, one number of first owners** (`U = 2 go g`). -/
theorem pairLe_of {U m go g : ℕ} [NeZero U] (h : P512F.Cs U m (go * 2) g) (h2 : 2 ≤ q) (hq : q ≤ 28) {L : L1T} (hL : L.Ok) {L0 : R0T} (hL0 : ∀ D : Dt1, L0.Ok 28 D.X) {B : ℚ} (c : Cert L L0 q go g B) : PairLe U q B := by
  obtain ⟨D, N, hB⟩ := c
  have e : 2 ≤ go ∧ 1 ≤ g := by rcases h.e with ⟨-, a, b, -⟩ | ⟨-, a, b, -⟩ | ⟨-, a, b, -⟩ <;> omega
  exact pairLe_model h ((r0_bound e.1 e.2 (Fintype.card_fin q) N.ok (r0_le hq (hL0 D)) (val1_of h2 hq (Fintype.card_fin q) hL N)).trans hB)

open ShrincsGolfCandidate.CodeW in
/-- **The pair table** (`table_pair` of `Security.lean`) from the local laws and one certificate for each load and each number of first owners. -/
theorem table_pair_of {L : L1T} (hL : L.Ok) {L0 : R0T} (hL0 : ∀ D : Dt1, L0.Ok 28 D.X)
    (c16 : ∀ q, 2 ≤ q → q ≤ 28 → Cert L L0 q 8 1 (Sheet.at2 Sheet.Pu 0 q / 2 ^ 320)) (c32 : ∀ q, 2 ≤ q → q ≤ 28 → Cert L L0 q 16 1 (Sheet.at2 Sheet.Pu 1 q / 2 ^ 320))
    (c64 : ∀ q, 2 ≤ q → q ≤ 28 → Cert L L0 q 16 2 (Sheet.at2 Sheet.Pu 2 q / 2 ^ 320)) :
    (∀ q ≤ 28, PairLe 16 q (Sheet.at2 Sheet.Pu 0 q / 2 ^ 320)) ∧ (∀ q ≤ 28, PairLe 32 q (Sheet.at2 Sheet.Pu 1 q / 2 ^ 320)) ∧
      ∀ q ≤ 28, PairLe 64 q (Sheet.at2 Sheet.Pu 2 q / 2 ^ 320) := by
  have s : ∀ {U q : ℕ} [NeZero U] (k : ℕ), U ∣ 64 → q ≤ 1 → PairLe U q (Sheet.at2 Sheet.Pu k q / 2 ^ 320) := fun k hU hq => (PairSmall.pair_small hU hq).trans (by positivity)
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩ <;> rcases Nat.lt_or_ge q 2 with h | h
  · exact s 0 (by norm_num) (by omega)
  · exact pairLe_of P512F.c16 h hq hL hL0 (c16 q h hq)
  · exact s 1 (by norm_num) (by omega)
  · exact pairLe_of P512F.c32 h hq hL hL0 (c32 q h hq)
  · exact s 2 (by norm_num) (by omega)
  · exact pairLe_of P512F.c64 h hq hL hL0 (c64 q h hq)
end PWP
end

/-! ### `S2795/PairKCt.lean` -/
section
/-! # The checks of one load give its three certificates (`PairKCt.lean`) -/
namespace PWK
open P512K hiding K1r K1r_eq Lcr LdG LdG.e LdG.h16 LdG.h32 LdG.h64 LdG.mk LdG.s LdG.v d1_ok dm_eq m14 num1_ok num_all out_all r0_all stM_ok
open P512S hiding APg Bd ChkL DW Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LW LW_ex LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq OO OO_sum PL PNok RCS_eq ScOK T3 TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le TpM UU W4 W4_open W4p WL WL_eq Wd ZT b16_nn base_ok cC cM card_wd cks_spec cksq_spec cm count count2 countQ countT countW cov0 cov0T covZ cov_tau cross cross1 d0_step dL dig dig_le expand fG fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep full_lt gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum get_mem gl_sum gps_sum gpt_wd gr gt21 gt_eq instNonemptyWd instTape instTpM inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok leaf2 load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole midV midV_eq midX midX_eq mom mom_split mom_succ mq_eq mrg_nn nG nG_eq nu_gpt okS okS_lv one oq_eq ot_eq own2 ownRound ownRound_self ownT own_cls own_fac own_leaf own_sum pairRound pairSum pairSum_paths pair_load pb_eq pbn pk pk_eq pk_slot pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg pv roots_le round_law rounds_ok rt run_sound sH sT_le same same1 sbs_eq scQ scQ_ok scr sl7 sliceR_sound sp_eq stD stF stM step_ok stp sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tsA_spec tsQ tsQ_ok ts_ok tw tw_mob tw_sum two_moments ug_eq w2 wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zTs zTs_eq zd zd_eq zpD_eq zp_eq
open PWS
open Finset
open P512P hiding Dt1.m N0_real N1_real Num1 Num1.cG Num1.cO Num1.cV Num1.cW Num1.dO Num1.dU Num1.dV Num1.mk Num1.ok Num1.pD Num1.pH Num1.rG Num1.rO Num1.rV Num1.rW Num1.rY Num1.u1 Num1.u2 Num1.v0 Num1.v1 Num1.v2 Num1.v3 Num1.v4 Num1.w Num1.w8 Num1.yG Num1.yW Num1.yb Num1.yh cM_real card_pth cn4 cov_real mP mP_bij nx1_real ow0 pairLe_model pair_real ptM ptM_inj rd0 rd1 rdT rdT_tp tpM um_rdT
open PWP
open P512V hiding LcOk LcOk.j LcOk.k1 LcOk.kD LcOk.kH LcOk.kO LcOk.kV LcOk.mk LcOk.s LcOk.s8 LcOk.t LcOk.t8 ckS_ok lc_ok
open PWV
open ShrincsGolfCandidate.CodeW
open P512G hiding an_eq ch cond_ble cut e8 ev g2 pk pwL sI uP uT
open PWG
set_option exponentiation.threshold 100000
/-- All kernel checks of load `q`, for the numbers `B 0`, `B 1`, `B 2` to reach. -/
structure LdG (q : ℕ) (S : St) (B : ℕ → ℕ) (c : Ck) : Prop where
  s : StOk q S Lcr c
  e : bd2 (2 ^ 112) S.E = true
  v : ckV q S (La q) = true
  h16 : run2 q 8 S (La q) c.o [(1, Lgr1, B 0)] = true
  h32 : run2 q 16 S (La q) c.o [(1, Lgr1, B 1)] = true
  h64 : run2 q 16 S (La q) c.o [(2, Lgr2, B 2)] = true
def Ld (q : ℕ) (c : Ck) : Prop := LdG q (S2 q) (fun k => Sheet.at2 Sheet.Pu k q) c
theorem num_all {q : ℕ} {S : St} {B : ℕ → ℕ} {c : Ck} (hq : q ≤ 28) (h : LdG q S B c) : Num1 q S Lr (mkD S c (Vi q S)) := by
  obtain ⟨v0, v1, v2, v3, v4⟩ := Vi_num hq S
  obtain ⟨s1, s2⟩ := ck12 h.v
  exact num1_ok hq lc_ok h.s s1 s2 (fm_all hq h.v) v0 v1 v2 v3 v4
theorem out_all {q : ℕ} {S : St} {B : ℕ → ℕ} {c : Ck} (h : LdG q S B c) : P512Z.OuOK q S (La q) c.o (mkD S c (Vi q S)) where
  MO _ _ _ _ := le_rfl
  MT _ _ _ _ := le_rfl
  U _ _ _ _ _ := le_rfl
  V0 := z_V0 rfl
  V1 := z_V1 rfl
  V2 := z_V2 rfl
  V3 := z_V3 rfl
  V4 := z_V4 rfl
  PH := rfl
  PD := rfl
  bE := h.e
  b1 := h.s.t.e1
  b2 := h.s.t.e2
  bH := bd3_up (Nat.pow_le_pow_right (by norm_num) (by norm_num)) (stP_b h.s.H)
  bD := stP_b h.s.D
theorem r0_all {q : ℕ} {S : St} {B : ℕ → ℕ} {c : Ck} (hq : q ≤ 28) (h : LdG q S B c) : r0B q 8 1 (mkD S c (Vi q S)).X P512G.L0 ≤ (B 0 : ℚ) / 2 ^ 320 ∧ r0B q 16 1 (mkD S c (Vi q S)).X P512G.L0 ≤ (B 1 : ℚ) / 2 ^ 320 ∧ r0B q 16 2 (mkD S c (Vi q S)).X P512G.L0 ≤ (B 2 : ℚ) / 2 ^ 320 := by
  have o := out_all h
  have l := z_la q (mkD S c (Vi q S))
  have g1 := z_lg1 (mkD S c (Vi q S)); have g2 := z_lg2 (mkD S c (Vi q S))
  rw [← La_J q] at g1 g2
  exact ⟨P512Z.run2_ok hq (Or.inl rfl) h.h16 l o (1, Lgr1, B 0) (List.mem_singleton.mpr rfl) le_rfl g1, P512Z.run2_ok hq (Or.inr rfl) h.h32 l o (1, Lgr1, B 1) (List.mem_singleton.mpr rfl) le_rfl g1,
    P512Z.run2_ok hq (Or.inr rfl) h.h64 l o (2, Lgr2, B 2) (List.mem_singleton.mpr rfl) one_le_two g2⟩
/-- **One load.** -/
theorem cert_ok {q : ℕ} {c : Ck} (hq : q ≤ 28) (h : Ld q c) :
    Cert Lr P512G.L0 q 8 1 (Sheet.at2 Sheet.Pu 0 q / 2 ^ 320) ∧ Cert Lr P512G.L0 q 16 1 (Sheet.at2 Sheet.Pu 1 q / 2 ^ 320) ∧ Cert Lr P512G.L0 q 16 2 (Sheet.at2 Sheet.Pu 2 q / 2 ^ 320) := by
  have n := num_all hq h
  obtain ⟨a, b, d⟩ := r0_all hq h
  exact ⟨⟨_, n, a⟩, ⟨_, n, b⟩, ⟨_, n, d⟩⟩
end PWK
end
