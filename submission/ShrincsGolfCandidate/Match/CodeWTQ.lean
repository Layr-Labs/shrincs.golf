import ShrincsGolfCandidate.S2795.PairKRc
import ShrincsGolfCandidate.Match.CodeWTP
import ShrincsGolfCandidate.Match.CodeWTD
import ShrincsGolfCandidate.Match.CodeWTG
import ShrincsGolfCandidate.Match.CodeWTL
import ShrincsGolfCandidate.S2795.PairKVb
/-! # Weighted middle code: rounds 0 and 1 (`CodeWTQ.lean`). Only what depends on the code; the rest is used from `S2795`. -/
/-! ### `S2795/PairR0Chain.lean` -/
section
/-!
# One load of the pair certificate, all rounds (`R0Chain.lean`)

`pairSum` is the sum that the security proof needs (`pairSum_paths`): mean over the signatures and over the target path `t` of
`∑ t' ≠ t, cov t * cov t'`. A path is the first owner and the leaves of rounds 0 to `k + 1` (`k = 12` middle rounds); the last round is averaged in `cL`.
-/
namespace PWS
open P512S hiding APg Bd ChkL DW Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LW LW_ex LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq OO OO_sum PL PNok RCS_eq ScOK TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le TpM UU W4 W4_open W4p WL WL_eq Wd ZT base_ok cC cM card_wd cks_spec cksq_spec count count2 countQ countT countW cov0 cov0T covZ cov_tau cross cross1 d0_step dig dig_le expand fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep full_lt gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum gl_sum gps_sum gpt_wd gr gt21 gt_eq instNonemptyWd instTape instTpM inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok leaf2 load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole midV midV_eq midX midX_eq mom mom_split mom_succ mq_eq nG nG_eq nu_gpt okS okS_lv one oq_eq ot_eq own2 ownRound ownRound_self ownT own_cls own_fac own_leaf own_sum pairRound pairSum pairSum_paths pair_load pb_eq pbn pk pk_eq pk_slot pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 sbs_eq scQ scQ_ok scr sl7 sliceR_sound sp_eq step_ok sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tsA_spec tsQ tsQ_ok ts_ok tw tw_mob tw_sum two_moments ug_eq wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zTs zTs_eq zd zd_eq zpD_eq zp_eq
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm)
open Finset
open Function
variable {I : Type} [Fintype I] [DecidableEq I] {n g go : ℕ}

/-! ### Rounds as sums over paths -/
section
variable {O O' A W S Ω : Type} [Fintype A] [Fintype W] [Fintype S] [Fintype Ω] [DecidableEq A] [DecidableEq S]

end

/-! ### The few-time layer: 12 middle rounds between round 1 and the last round -/
variable {Λ : Type} [Fintype Λ]
/-- Tapes and paths of `k` middle rounds; `Λ` is the tape of the last round. -/
abbrev TpM (I Λ : Type) : ℕ → Type
  | 0 => Λ
  | k + 1 => (I → Leaf) × (I → Wd) × TpM I Λ k
instance instTpM : (k : ℕ) → Fintype (TpM I Λ k)
  | 0 => inferInstanceAs (Fintype Λ)
  | k + 1 => letI := instTpM k; inferInstanceAs (Fintype ((I → Leaf) × (I → Wd) × TpM I Λ k))
/-- Coverage of a path through `k` middle rounds and the last round (`cL p t h`: covered share of the last round for owner `t`). -/
noncomputable def cM (cL : (I → Owner) → Owner → Λ → ℚ) : (k : ℕ) → (I → Owner) → Owner → PtM k → TpM I Λ k → ℚ
  | 0 => fun p t _ h => cL p t h
  | k + 1 => ext frc shift (cM cL k)

/-- Values by rounds, backwards from the last round. -/
noncomputable def midV (cL : (I → Owner) → Owner → Λ → ℚ) : ℕ → (I → Owner) → Owner → Owner → ℚ
  | 0 => fun p t t' => umean Λ fun h => cL p t h * cL p t' h
  | k + 1 => pairRound (midV cL k)
/-- Part with another later path. The body is `ownRound` of `pairm/MDef.lean`. -/
noncomputable def midX (cL : (I → Owner) → Owner → Λ → ℚ) : ℕ → (I → Owner) → Owner → ℚ
  | 0 => fun _ _ => 0
  | k + 1 => fun p t => umean (I → Leaf) fun r => umean (I → Wd) fun v => umean Leaf fun l => ∑ m : Leaf, frc p t l r v * frc p t m r v *
      if m = l then midX cL k (fun i => shift (p i) (r i)) (shift t l) else midV cL k (fun i => shift (p i) (r i)) (shift t l) (shift t m)

theorem midV_eq (cL : (I → Owner) → Owner → Λ → ℚ) : ∀ k, midV cL k = pairF (cM cL k)
  | 0 => by funext p t t'; simp [midV, pairF, cM, umean_const]
  | k + 1 => by
    funext p t t'
    refine Eq.trans ?_ (pairF_ext frc shift (cM cL k) p t t').symm
    rw [midV, midV_eq cL k]; rfl
theorem midX_eq (cL : (I → Owner) → Owner → Λ → ℚ) : ∀ k, midX cL k = ownF (cM cL k)
  | 0 => by funext p t; simp [midX, ownF, umean]
  | k + 1 => by
    funext p t
    refine Eq.trans ?_ (ownF_ext frc shift (cM cL k) p t).symm
    rw [midX, midX_eq cL k, midV_eq cL k]

/-- **The pair sum of one load**: `k` middle rounds. -/
noncomputable def pairSum (n g k : ℕ) (cL : (I → Owner) → Owner → Λ → ℚ) : ℚ :=
  pairRound0 (n := n) g (pairRound1 (midV cL k)) (ownRound1 (midV cL k) (midX cL k))

noncomputable def cov0 {k : ℕ} (cL : (I → Owner) → Owner → Λ → ℚ) (p : I → Own0 n g) (r : I → L16) (v : I → Wd0) (h : (I → L16) × (I → Wd1) × TpM I Λ k) (t : Pth0 n g k) : ℚ :=
  frc0 p t.1 t.2.1 r v * ext frc1 nx1 (cM cL k) (fun i => nx0 (p i) (r i)) (nx0 t.1 t.2.1) t.2.2 h

/-- `pairSum` is the mean over signatures and target path `t` of the sum over all other paths `t'`. -/
theorem pairSum_paths (k : ℕ) (cL : (I → Owner) → Owner → Λ → ℚ) : pairSum n g k cL =
    umean (I → Own0 n g) fun p => umean (I → L16) fun r => umean (I → Wd0) fun v => umean ((I → L16) × (I → Wd1) × TpM I Λ k) fun h =>
      umean (Pth0 n g k) fun t => ∑ t', if t' = t then 0 else cov0 cL p r v h t * cov0 cL p r v h t' := by
  have eV : pairRound1 (n := n) (midV cL k) = pairF (ext frc1 nx1 (cM cL k)) := by
    funext p t t'; rw [pairF_ext, midV_eq]; rfl
  have eX : ownRound1 (n := n) (midV cL k) (midX cL k) = ownF (ext frc1 nx1 (cM cL k)) := by
    funext p t; rw [ownF_ext, midV_eq, midX_eq]
    unfold ownRound1 pairRound1
    refine umean_congr fun r => umean_congr fun v => umean_congr fun l => sum_congr rfl fun m _ => ?_
    have : nx1 t l = nx1 t m ↔ m = l := by rw [nx_eq]; simp [eq_comm]
    simp only [this]
  unfold pairSum pairRound0
  rw [eV, eX]
  refine umean_congr fun p => umean_congr fun r => umean_congr fun v => ?_
  have sw := swapAll (A := Own0 n g × L16) (S := L16 × PtM k) (Ω := (I → L16) × (I → Wd1) × TpM I Λ k) fun z z' s s' h =>
    if (z', s') = (z, s) then 0 else frc0 p z.1 z.2 r v * ext frc1 nx1 (cM cL k) (fun i => nx0 (p i) (r i)) (nx0 z.1 z.2) s h *
      (frc0 p z'.1 z'.2 r v * ext frc1 nx1 (cM cL k) (fun i => nx0 (p i) (r i)) (nx0 z'.1 z'.2) s' h)
  refine Eq.trans ?_ (sw.trans (umean_congr fun h => ?_))
  · refine Eq.trans ?_ (umean_prod _).symm
    refine umean_congr fun t => umean_congr fun l => ?_
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    refine sum_congr rfl fun t' _ => sum_congr rfl fun m _ => ?_
    by_cases e : t' = t ∧ m = l
    · obtain ⟨rfl, rfl⟩ := e
      simp only [and_self, if_true, ownF, Prod.mk.injEq, true_and, ← umean_mul_left, mul_sum]
      refine umean_congr fun h => umean_congr fun s => sum_congr rfl fun s' _ => ?_
      split_ifs <;> ring
    · rw [if_neg e]
      simp only [pairF, Prod.mk.injEq, e, false_and, if_false, ← umean_mul_left, mul_sum]
      exact umean_congr fun h => umean_congr fun s => sum_congr rfl fun s' _ => by ring
  · rw [← umean_equiv (Equiv.prodAssoc (Own0 n g) L16 (L16 × PtM k))]
    refine umean_congr fun z => ?_
    rw [← Equiv.sum_comp (Equiv.prodAssoc (Own0 n g) L16 (L16 × PtM k))]
    refine sum_congr rfl fun z' _ => ?_
    simp only [(Equiv.prodAssoc (Own0 n g) L16 (L16 × PtM k)).injective.eq_iff]
    rfl
end PWS
end

/-! ### `S2795/PairR0Load.lean` -/
section
/-! Round 1 on top of the round-2 bounds gives what round 0 needs; the theorem for one load. -/
namespace PWS
open P512S hiding APg Bd ChkL DW Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LW LW_ex LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq OO OO_sum PL PNok RCS_eq ScOK TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le TpM UU W4 W4_open W4p WL WL_eq Wd ZT base_ok cC cM card_wd cks_spec cksq_spec count count2 countQ countT countW cov0 cov0T covZ cov_tau cross cross1 d0_step dig dig_le expand fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep full_lt gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum gl_sum gps_sum gpt_wd gr gt21 gt_eq instNonemptyWd instTape instTpM inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok leaf2 load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole midV midV_eq midX midX_eq mom mom_split mom_succ mq_eq nG nG_eq nu_gpt okS okS_lv one oq_eq ot_eq own2 ownRound ownRound_self ownT own_cls own_fac own_leaf own_sum pairRound pairSum pairSum_paths pair_load pb_eq pbn pk pk_eq pk_slot pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 sbs_eq scQ scQ_ok scr sl7 sliceR_sound sp_eq step_ok sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tsA_spec tsQ tsQ_ok ts_ok tw tw_mob tw_sum two_moments ug_eq wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zTs zTs_eq zd zd_eq zpD_eq zp_eq
set_option linter.unusedSectionVars false
open Finset
open Function
variable {I : Type} [Fintype I] [DecidableEq I] {n g go : ℕ}

/-- **One load, all rounds.** If round 1 (for the exact later value) obeys the tables `X` (`r1_val`), the pair sum over all paths is at most `r0B`. -/
theorem pair_load (h2 : 2 ≤ go) (hg : 1 ≤ g) {q k : ℕ} (hI : Fintype.card I = q) {Λ : Type} [Fintype Λ] (cL : (I → Owner) → Owner → Λ → ℚ) {X : R1T} (hX : X.Ok q) {L : R0T} (hL : L.Ok q X)
    (hV : Val1 (n := go * 2) q X (pairRound1 (midV cL k)) (ownRound1 (midV cL k) (midX cL k))) :
    (ShrincsGolfCandidate.M167_2832.OccFirewall.umean (I → Own0 (go * 2) g) fun p => ShrincsGolfCandidate.M167_2832.OccFirewall.umean (I → L16) fun r =>
      ShrincsGolfCandidate.M167_2832.OccFirewall.umean (I → Wd0) fun v => ShrincsGolfCandidate.M167_2832.OccFirewall.umean ((I → L16) × (I → Wd1) × TpM I Λ k) fun h =>
      ShrincsGolfCandidate.M167_2832.OccFirewall.umean (Pth0 (go * 2) g k) fun t => ∑ t', if t' = t then 0 else cov0 cL p r v h t * cov0 cL p r v h t') ≤ r0B q go g X L :=
  (pairSum_paths k cL).symm.trans_le (r0_bound h2 hg hI hX hL hV)
end PWS
end

/-! ### `S2795/PairLastMid.lean` -/
section
/-! The values `midV cL`, `midX cL` of `pair_load` are the values that `Mid2` bounds. -/
namespace PWL
open P512L hiding HH S1 S2 SH SS TT TbOk U0 U0_le U1 U1_le U2 U2_le cA cH cL cL_eq cL_real cS ckT cka cnt_A cnt_H cnt_S covLast_iff dg dg_spec eA_eq eH_eq eS_eq gt lastP lastP_diff lastP_same lawC lst lst_dig lst_leaf mean_far mean_n mean_sib mean_sq meetL meet_iff nQ nQ_c0 nQ_full nQ_row nQ_sum nU nU_far nU_sib nU_z np np_ok num28 num_ok ownT_child owner_lt pb pt pts r1 r1_eq r1_nn r2 sA_ok sH_ok sS_ok sT start_ok sum_if t1 t2 t3 tN tNQ tN_U u0 u0_le u1 u1_le u2 u2_le u_sib w14
open P512S hiding APg Bd ChkL DW Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LW LW_ex LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq OO OO_sum PL PNok RCS_eq ScOK TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le TpM UU W4 W4_open W4p WL WL_eq Wd ZT base_ok cA cC cM card_wd cks_spec cksq_spec cnt count count2 countQ countT countW cov0 cov0T covZ cov_tau cross cross1 d0_step dig dig_le expand fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep full_lt gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum gl_sum gps_sum gpt_wd gr gt21 gt_eq instNonemptyWd instTape instTpM inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok leaf2 load lv m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole mean_prod mean_two midV midV_eq midX midX_eq mom mom_split mom_succ mq_eq nG nG_eq nQ nu_gpt okS okS_lv one oq_eq ot_eq own2 ownRound ownRound_self ownT own_cls own_fac own_leaf own_sum pairRound pairSum pairSum_paths pair_load pb_eq pbn pk pk_eq pk_slot pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 sbs_eq scQ scQ_ok scr sl7 sliceR_sound sp_eq step_ok sum_ind tS_eq tabC tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tsA_spec tsQ tsQ_ok ts_ok tw tw_mob tw_sum two_moments ug_eq wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zTs zTs_eq zd zd_eq zpD_eq zp_eq
open PWS
variable {I : Type} [Fintype I] [DecidableEq I]
theorem mid_valP : ∀ k, valP (I := I) lastP lastO k = (midV cL k, midX cL k)
  | 0 => rfl
  | k + 1 => by rw [valP, mid_valP k]; rfl
/-- **The interface at round 2**: `Mid2` for the values of `pair_load` with the real last round. -/
theorem mid2_iff {q : ℕ} {S : St} (h : Mid2 q S) (hI : Fintype.card I = q) : InvP q PDW.KT S (I := I) (midV cL 12) (midX cL 12) := by
  have := h I hI
  rwa [mid_valP] at this
/-- **What round 1 assumes** (`In2` of `r1_val`), from the integers at round 2: `W`, `X` are the stored tables raised until they are closed under one more `h`. -/
theorem in2_of {q : ℕ} {κ : ℚ} (hI : Fintype.card I = q) {S : St} {Φ : (I → Owner) → Owner → Owner → ℚ} {Ψ : (I → Owner) → Owner → ℚ} (h : InvP q PDW.KT S Φ Ψ) {W X : Tab} {u : Fam → ℚ}
    (w : ∀ a b h, a + b + h ≤ q → tabQ S.W S.eW a b h ≤ W a b h) (x : ∀ a b h, a + b + h ≤ q → tabQ S.X S.eG a b h ≤ X a b h)
    (yW : YOk q W) (yX : YOk q X) (cW : HClo q κ W) (cX : HClo q κ X) (e : 0 < S.f1.e0 ∧ 0 < S.f2.e0 ∧ 0 < S.n1.e0 ∧ 0 < S.n2.e0)
    (hu : ∀ f ∈ [famQ S.f1 S.g1, famQ S.f2 S.g2], f.u ≤ u f ∧ f.v ≤ κ * u f) :
    In2 q κ (k1Q PDW.KT) W X [famQ S.f1 S.g1, famQ S.f2 S.g2] u [famQ S.n1 S.h1, famQ S.n2 S.h2] Φ where
  k0 := fun a b x => k1N_nn _ a b x
  hf := by simpa using ⟨famN_ok q _ e.1, famN_ok q _ e.2.1⟩
  hg := by simpa using ⟨famN_ok q _ e.2.2.1, famN_ok q _ e.2.2.2⟩
  hu := hu
  yW := yW
  yX := yX
  cW := cW
  cX := cX
  d := d0_up hI (fun a b h => tabN_nn _ _ a b h) (fun a b h => tabN_nn _ _ a b h) w x h.dM
  m := h.m1
end PWL
end

/-! ### `S2795/PairLink.lean` -/
section
/-! # From the pair model to `PairLe` (`PairLink.lean`)

`cov_real`: the coverage `cov0` of the model is `pathCov`, for every signature list and every path. `pair_real`: the sum in `PairLe` is the sum that `pair_load` bounds (equality, so no case of two targets is lost). -/
set_option maxRecDepth 100000
namespace PWP
open P512P hiding Dt1.m Num1 Num1.cG Num1.cO Num1.cV Num1.cW Num1.dO Num1.dU Num1.dV Num1.mk Num1.ok Num1.pD Num1.pH Num1.rG Num1.rO Num1.rV Num1.rW Num1.rY Num1.u1 Num1.u2 Num1.v0 Num1.v1 Num1.v2 Num1.v3 Num1.v4 Num1.w Num1.w8 Num1.yG Num1.yW Num1.yb Num1.yh
set_option linter.unusedSectionVars false
open Finset
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_congr umean_mul_right umean_mul_left umean_nonneg umean_prod umean_equiv)
open ShrincsGolfCandidate.CodeW (Choice owner roundL roundN child pathCov ofPath PairLe)
open ShrincsGolfCandidate.CodeW.Mean (dgt owner_lt leaf_lt owner_succ leaf_eq digit_eq)
open P512S hiding APg Bd ChkL DW F2 Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LW LW_ex LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq OO OO_sum PL PNok RCS_eq ScOK TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le TpM UU W4 W4_open W4p WL WL_eq Wd ZT base_ok cC cM card_wd cks_spec cksq_spec count count2 countQ countT countW cov0 cov0T covZ cov_tau cross cross1 d0_step dig dig_le expand fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep full_lt gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum gl_sum gps_sum gpt_wd gr gt21 gt_eq instNonemptyWd instTape instTpM inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok leaf2 load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole midV midV_eq midX midX_eq mom mom_split mom_succ mq_eq nG nG_eq nu_gpt okS okS_lv one oq_eq ot_eq own2 ownRound ownRound_self ownT own_cls own_fac own_leaf own_sum pairRound pairSum pairSum_paths pair_load pb_eq pbn pk pk_eq pk_slot pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 sbs_eq scQ scQ_ok scr sl7 sliceR_sound sp_eq step_ok sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tsA_spec tsQ tsQ_ok ts_ok tw tw_mob tw_sum two_moments ug_eq wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zTs zTs_eq zd zd_eq zpD_eq zp_eq
open PWS
open P512L (ownT ownT_inj)
open PWL (ownT_child SigL cL lst)
open PWF (um_bij Cs um_fp Cn W0 W1 W0_dg W1_dg W0_bij W1_bij rs rs2 lf16 lf8 lf8_val wd0 wd1 wd2 pT rL14 pathCov_eq own_step dw de dat um_dat tp v16)

section
attribute [local instance 10] Classical.propDecidable
variable {I : Type} [Fintype I] [DecidableEq I]

/-! ### Rounds 0 and 1 -/
/-- One round with 16 leaves, for any coding `N` of the owners as numbers; `G` is the group. -/
theorem cn4 {O Om : Type} [DecidableEq O] (N : O → ℕ) (hN : Function.Injective N) (dg : Om → Fin 4 → ℕ) (p : I → O) (t : O) (G : Finset I) (hG : ∀ i, i ∈ G ↔ N (p i) % 32 = N t % 32) (M : Finset G) (hM : ∀ i, i ∈ M ↔ p i.val = t)
    (l : L16) (r : I → L16) (v : I → Om) (w : Om) (dv : I → ℕ → ℕ) (dk : ℕ → ℕ) (h1 : ∀ i (j : Fin 4), dg (v i) j = dv i j) (h2 : ∀ j : Fin 4, dg w j = dk j) :
    ((∀ j : Fin 4, (∃ i : M, agree1 j l (r i.val.val) ∧ (¬ agree1 (j + 1) l (r i.val.val) ∨ dg w j ≤ dg (v i.val.val) j)) ∨ ∀ x : L16, agree1 j l x → ¬ agree1 (j + 1) l x → ∃ i : G, r i.val = x) ∧
      (M.Nonempty ∨ ∃ i : G, r i.val = l)) ↔ Cn 4 (N t) l (fun i => N (p i)) (fun i => (r i).val) dv dk := by
  have op : ∀ x : L16, (∃ i : G, r i.val = x) ↔ ∃ i, (N (p i) * 2 ^ 4 + (r i).val) % 512 = (N t * 2 ^ 4 + x.val) % 512 := fun x => by
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      have := (hG i).mp hi
      exact ⟨i, by dsimp only; omega⟩
    · rintro ⟨i, hi⟩
      have a := (r i).isLt; have b := x.isLt
      exact ⟨⟨i, (hG i).mpr (by omega)⟩, Fin.ext (by dsimp only; omega)⟩
  have ow : ∀ P : I → Prop, (∃ i : M, P i.val.val) ↔ ∃ i, N (p i) = N t ∧ P i := fun P => by
    constructor
    · rintro ⟨⟨⟨i, hi⟩, hm⟩, h⟩; exact ⟨i, congrArg N ((hM _).mp hm), h⟩
    · rintro ⟨i, e, h⟩; exact ⟨⟨⟨i, (hG i).mpr (by rw [e])⟩, (hM _).mpr (hN e)⟩, h⟩
  unfold Cn
  refine and_congr ⟨fun h d hd => ?_, fun h j => ?_⟩ (or_congr ?_ (op l))
  · refine (h ⟨d, hd⟩).imp (fun a => ?_) fun a x hx e1 e2 => (op ⟨x, hx⟩).mp (a ⟨x, hx⟩ e1 e2)
    obtain ⟨i, e, a1, a2⟩ := (ow fun i => agree1 d l (r i) ∧ (¬ agree1 (d + 1) l (r i) ∨ dg w ⟨d, hd⟩ ≤ dg (v i) ⟨d, hd⟩)).mp a
    refine ⟨i, e, a1, a2.imp id fun a => ?_⟩
    rwa [h1, h2] at a
  · refine (h j.val j.isLt).imp (fun a => ?_) fun a x e1 e2 => (op x).mpr (a x.val x.isLt e1 e2)
    obtain ⟨i, e, a1, a2⟩ := a
    refine (ow fun i => agree1 j l (r i) ∧ (¬ agree1 (j + 1) l (r i) ∨ dg w j ≤ dg (v i) j)).mpr ⟨i, e, a1, a2.imp id fun a => ?_⟩
    rwa [h1, h2]
  · have := ow fun _ => True
    simp only [and_true] at this
    rw [← this]
    exact ⟨fun ⟨i, hi⟩ => ⟨⟨i, hi⟩, trivial⟩, fun ⟨i, _⟩ => ⟨i.val, i.2⟩⟩

variable {U m ng g k : ℕ} [NeZero U]
/-- First owner and round-1 owner of a choice in the model. -/
def ow0 (h : Cs U m ng g) (c : Choice) : Own0 ng g := (dw h c, de h c)
def N0 (t : Own0 ng g) : ℕ := t.1.val + 32 * t.2.val
def N1 (t : Own1 ng) : ℕ := t.1.val * 16 + t.2.val
theorem ng_le (h : Cs U m ng g) : ng ≤ 32 := by rcases h.e with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> norm_num
theorem N0_inj (h : ng ≤ 32) : Function.Injective (N0 (ng := ng) (g := g)) := fun a b e => by
  have := a.1.isLt; have := b.1.isLt; unfold N0 at e; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
theorem N1_inj : Function.Injective (N1 (ng := ng)) := fun a b e => by
  have := a.2.isLt; have := b.2.isLt; unfold N1 at e; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
theorem card_ptM : ∀ k, Fintype.card (PtM k) = 8 ^ k
  | 0 => rfl
  | k + 1 => by have e : Fintype.card (PtM (k + 1)) = Fintype.card (Leaf × PtM k) := rfl; rw [e, Fintype.card_prod, Fintype.card_fin, card_ptM k, pow_succ]; ring
theorem card_pth0 (ng g k : ℕ) : Fintype.card (Pth0 ng g k) = ng * g * (16 * (16 * 8 ^ k)) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, card_ptM]; simp only [Fintype.card_fin]
theorem N0_real (h : Cs U m ng g) (c : Choice) : N0 (ow0 h c) = owner U c 0 := by
  change c.u.val % U % 32 + 32 * (c.u.val % U / 32) = c.u.val % U; omega
theorem N1_real (h : Cs U m ng g) (c : Choice) : N1 (nx0 (ow0 h c) (lf16 c 0)) = owner U c 1 := by
  rw [← PWF.own1 h c]
  have := (dw h c).isLt; have := ng_le h; have := (lf16 c 0).isLt
  change (dw h c).val * 16 + (lf16 c 0).val = ((dw h c).val * 16 + (lf16 c 0).val) % 512; omega
theorem nx1_real (h : Cs U m ng g) (c : Choice) : nx1 (nx0 (ow0 h c) (lf16 c 0)) (lf16 c 1) = P512L.ownT (owner U c 2) := by
  have e : owner U c 2 = (owner U c 1 * 16 + (lf16 c 1).val) % 512 := by rw [owner_succ U c (by omega), v16 c (by omega)]; rfl
  rw [e, ← N1_real h c]
  have := (lf16 c 1).isLt; have := (lf16 c 0).isLt
  unfold nx1 N1 nx0 P512L.ownT
  simp only [Prod.mk.injEq, Fin.mk.injEq]
  omega

theorem rd0 (h : Cs U m ng g) (H : I → Choice) (T : Choice) : frc0 (fun i => ow0 h (H i)) (ow0 h T) (lf16 T 0) (fun i => lf16 (H i) 0) (fun i => wd0 (H i)) = rs U H (owner U T 0) (T.leaf 0) 0 := by
  have hn := ng_le h
  unfold frc0 frZ0 rs
  rw [um_bij W0_bij]
  refine umean_congr fun k => if_congr ?_ rfl rfl
  refine (cn4 N0 (N0_inj hn) dig0 (fun i => ow0 h (H i)) (ow0 h T) (c0G _ _) (fun i => ?_) (own0 _ _) (fun i => by simp [own0]) (lf16 T 0) (fun i => lf16 (H i) 0) (fun i => wd0 (H i)) (W0 k) (fun i d => (H i).digit 0 d) (dgt 0 k.val)
    (fun i j => (W0_dg _ j).trans (digit_eq (H i) 0 j).symm) fun j => W0_dg k j).trans ?_
  · have a := (ow0 h (H i)).1.isLt; have b := (ow0 h T).1.isLt
    simp only [c0G, mem_filter, mem_univ, true_and, N0, Fin.ext_iff]; omega
  · simp only [N0_real, v16 _ (show 0 < 2 by omega)]; rfl
theorem rd1 (h : Cs U m ng g) (H : I → Choice) (T : Choice) : frc1 (fun i => nx0 (ow0 h (H i)) (lf16 (H i) 0)) (nx0 (ow0 h T) (lf16 T 0)) (lf16 T 1) (fun i => lf16 (H i) 1) (fun i => wd1 (H i)) = rs U H (owner U T 1) (T.leaf 1) 1 := by
  unfold frc1 frZ1 rs
  rw [um_bij W1_bij]
  refine umean_congr fun k => if_congr ?_ rfl rfl
  refine (cn4 N1 N1_inj dig1 (fun i => nx0 (ow0 h (H i)) (lf16 (H i) 0)) (nx0 (ow0 h T) (lf16 T 0)) (c1G _ _) (fun i => ?_) (own1 _ _) (fun i => by simp [own1]) (lf16 T 1) (fun i => lf16 (H i) 1) (fun i => wd1 (H i)) (W1 k) (fun i d => (H i).digit 1 d) (dgt 1 k.val)
    (fun i j => (W1_dg _ j).trans (digit_eq (H i) 1 j).symm) fun j => W1_dg k j).trans ?_
  · have a := (nx0 (ow0 h (H i)) (lf16 (H i) 0)).2.isLt; have b := (nx0 (ow0 h T) (lf16 T 0)).2.isLt
    simp only [c1G, mem_filter, mem_univ, true_and, N1, Fin.ext_iff]; omega
  · simp only [N1_real, v16 _ (show 1 < 2 by omega)]; rfl

/-! ### Middle rounds and the last round -/
/-- Signatures and path of the rounds `r`, ..., 13 in the form of `cM`. -/
def tpM : (k r : ℕ) → (I → Choice) → TpM I (I → SigL) k
  | 0, _, H => fun i => lst (H i)
  | k + 1, r, H => (fun i => lf8 (H i) r, fun i => wd2 (H i) r, tpM k (r + 1) H)
def ptM : (k r : ℕ) → Choice → PtM k
  | 0, _, _ => ()
  | k + 1, r, c => (lf8 c r, ptM k (r + 1) c)
theorem cM_real (hU : U = 16 ∨ U = 32 ∨ U = 64) (H : I → Choice) (T : Choice) : ∀ (k r : ℕ), 2 ≤ r → r + k = 14 →
    cM cL k (fun i => P512L.ownT (owner U (H i) r)) (P512L.ownT (owner U T r)) (ptM k r T) (tpM k r H) =
      (∏ j ∈ range k, rs U H (owner U T (r + j)) (T.leaf (r + j)) (r + j)) * cL (fun i => P512L.ownT (owner U (H i) 14)) (P512L.ownT (owner U T 14)) fun i => lst (H i)
  | 0, r, _, h => by rw [add_zero] at h; subst h; rw [range_zero, prod_empty, one_mul]; rfl
  | k + 1, r, h2, h => by
    have ih := cM_real hU H T k (r + 1) (by omega) (by omega)
    have f := rs2 hU H ((owner_lt hU T).2.2 r) h2 (by omega) (lf8 T r)
    rw [lf8_val h2 (by omega)] at f
    rw [prod_range_succ', mul_comm (∏ _ ∈ _, _), mul_assoc]
    simp only [← own_step U _ h2 (show r < 14 by omega)] at ih
    refine Eq.trans (congrArg₂ (· * ·) f ih) ?_
    exact congrArg _ (congrArg (· * _) (prod_congr rfl fun j _ => by rw [show r + 1 + j = r + (j + 1) by omega]))

/-! ### A path in the model -/
/-- The path `p` in the model. -/
def mP (h : Cs U m ng g) (k : ℕ) (p : ShrincsGolfCandidate.CodeW.Pth U) : Pth0 ng g k := (ow0 h (pT p), lf16 (pT p) 0, lf16 (pT p) 1, ptM k 2 (pT p))
/-- **The model covers what the scheme covers**: opened owners, sent leaves and the guard are all in `pathCov`. -/
theorem cov_real (h : Cs U m ng g) (hk : 2 + k = 14) (H : I → Choice) (p : ShrincsGolfCandidate.CodeW.Pth U) :
    cov0 cL (fun i => ow0 h (H i)) (fun i => lf16 (H i) 0) (fun i => wd0 (H i)) (fun i => lf16 (H i) 1, fun i => wd1 (H i), tpM k 2 H) (mP h k p) = pathCov U (Set.range H) p := by
  rw [pathCov_eq]
  unfold cov0 P512S.ext mP
  dsimp only
  simp only [nx1_real h]
  rw [rd0 h, rd1 h, cM_real h.u H (pT p) k 2 le_rfl hk]
  have e : ∀ f : ℕ → ℚ, ∏ r ∈ range 14, f r = f 0 * (f 1 * ∏ j ∈ range k, f (2 + j)) := fun f => by rw [← hk, prod_range_add, prod_range_succ, prod_range_one, mul_assoc]
  rw [e]; unfold rL14; ring

theorem ptM_inj {c c' : Choice} : ∀ (k r : ℕ), 2 ≤ r → r + k = 14 → ptM k r c = ptM k r c' → ∀ s, r ≤ s → s < 14 → c.leaf s = c'.leaf s
  | 0, _, _, h, _, s, hs, hs' => by omega
  | k + 1, r, h2, h, e, s, hs, hs' => by
    have e1 : (lf8 c r, ptM k (r + 1) c) = (lf8 c' r, ptM k (r + 1) c') := e
    simp only [Prod.mk.injEq] at e1
    rcases Nat.eq_or_lt_of_le hs with rfl | hs
    · rw [← lf8_val h2 hs', ← lf8_val h2 hs', e1.1]
    · exact ptM_inj k (r + 1) (by omega) (by omega) e1.2 s hs hs'
theorem card_pth (U : ℕ) : Fintype.card (ShrincsGolfCandidate.CodeW.Pth U) = U * 2 ^ 44 := by
  have c : ∀ r : Fin 14, roundL r.val = if r.val < 2 then 4 else 3 := by decide
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
  simp only [Fintype.card_fin, c]
  simp [Fin.prod_univ_succ]
/-- Different paths of the scheme are different paths of the model, and the model has no others. -/
theorem mP_bij (h : Cs U m ng g) (hk : 2 + k = 14) : Function.Bijective (mP h k) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun p p' e => ?_, ?_⟩
  · simp only [mP, Prod.mk.injEq] at e
    obtain ⟨e0, l0, l1, t⟩ := e
    have t' := ptM_inj k 2 le_rfl hk t
    have u0 : owner U (pT p) 0 = owner U (pT p') 0 := by rw [← N0_real h, ← N0_real h, e0]
    have u1 : ∀ p : ShrincsGolfCandidate.CodeW.Pth U, owner U (pT p) 0 = p.1.val := fun p => by
      change p.1.val % 64 % U = _
      have := p.1.isLt
      rcases h.u with rfl | rfl | rfl <;> omega
    have lf : ∀ r : Fin 14, (pT p).leaf r = (pT p').leaf r := fun r => by
      rcases lt_or_ge r.val 2 with h2 | h2
      · rcases (show r.val = 0 ∨ r.val = 1 by omega) with e | e <;> rw [e]
        · rw [← v16 _ (by omega), ← v16 _ (by omega), l0]
        · rw [← v16 _ (by omega), ← v16 _ (by omega), l1]
      · exact t' r.val h2 r.isLt
    have l : ∀ (p : ShrincsGolfCandidate.CodeW.Pth U) (r : Fin 14), (pT p).leaf r = (p.2 r).val := fun p r => by
      unfold pT Choice.leaf ofPath; simp only [dif_pos (show r.val < 15 by omega), dif_pos r.isLt]
    exact Prod.ext (Fin.ext (by rw [← u1, ← u1, u0])) (funext fun r => Fin.ext (by rw [← l, ← l, lf]))
  · rw [card_pth, card_pth0, show k = 12 by omega]
    rcases h.e with ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ <;> norm_num

/-! ### The signatures in the model -/
/-- Rounds 2 to 14 of the model data, read per round. -/
def rdT : (k : ℕ) → (I → Tape k) → (I → SigL) → TpM I (I → SigL) k
  | 0, _, s => s
  | k + 1, d, s => (fun i => (d i).1.1, fun i => (d i).1.2, rdT k (fun i => (d i).2) s)
theorem rdT_tp (H : I → Choice) : ∀ k r, rdT k (fun i => tp k r (H i)) (fun i => lst (H i)) = tpM k r H
  | 0, _ => rfl
  | k + 1, r => by
    change (_, _, rdT k (fun i => tp k (r + 1) (H i)) _) = (_, _, tpM k (r + 1) H)
    rw [rdT_tp H k (r + 1)]; rfl
theorem um_rdT : ∀ (k : ℕ) (F : TpM I (I → SigL) k → ℚ), umean (I → Tape k) (fun d => umean (I → SigL) fun s => F (rdT k d s)) = umean (TpM I (I → SigL) k) F
  | 0, F => by
    have : Nonempty (I → Tape 0) := ⟨fun _ => ()⟩
    exact umean_const (I → Tape 0) (umean (I → SigL) F)
  | k + 1, F => by
    have e1 := um_fp (I := I) (A := Leaf × Wd) (B := Tape k) fun d => umean (I → SigL) fun s => F (rdT (k + 1) d s)
    have e2 := umean_prod (A := I → Leaf) (B := (I → Wd) × TpM I (I → SigL) k) F
    refine e1.trans (Eq.trans ?_ e2.symm)
    rw [um_fp]
    refine umean_congr fun r => ?_
    rw [umean_prod]
    exact umean_congr fun v => um_rdT k fun h => F (r, v, h)

/-- **The sum in `PairLe` is the pair sum of the model.** -/
theorem pair_real (h : Cs U m ng g) (hk : 2 + k = 14) : umean (I → Choice) (fun H => umean (ShrincsGolfCandidate.CodeW.Pth U) fun p => ∑ p', if p' = p then 0 else pathCov U (Set.range H) p * pathCov U (Set.range H) p') =
    umean (I → Own0 ng g) fun p => umean (I → L16) fun r => umean (I → Wd0) fun v => umean ((I → L16) × (I → Wd1) × TpM I (I → SigL) k) fun x =>
      umean (Pth0 ng g k) fun t => ∑ t', if t' = t then 0 else cov0 cL p r v x t * cov0 cL p r v x t' := by
  let G : (I → Own0 ng g) → (I → L16) → (I → Wd0) → (I → L16) × (I → Wd1) × TpM I (I → SigL) k → ℚ := fun p r v x =>
    umean (Pth0 ng g k) fun t => ∑ t', if t' = t then 0 else cov0 cL p r v x t * cov0 cL p r v x t'
  let F : (I → PWF.Dt ng g k) → ℚ := fun D => G (fun i => ((D i).1, (D i).2.2.1.1)) (fun i => (D i).2.1) (fun i => (D i).2.2.1.2)
    (fun i => (D i).2.2.2.1.1.1, fun i => (D i).2.2.2.1.1.2, rdT k (fun i => (D i).2.2.2.1.2) fun i => (D i).2.2.2.2)
  have b := mP_bij h hk
  have e : ∀ H : I → Choice, (umean (ShrincsGolfCandidate.CodeW.Pth U) fun p => ∑ p', if p' = p then 0 else pathCov U (Set.range H) p * pathCov U (Set.range H) p') = F fun i => dat h k (H i) := fun H => by
    change _ = G (fun i => ow0 h (H i)) (fun i => lf16 (H i) 0) (fun i => wd0 (H i)) (fun i => lf16 (H i) 1, fun i => wd1 (H i), rdT k (fun i => tp k 2 (H i)) fun i => lst (H i))
    rw [rdT_tp]
    refine Eq.trans ?_ (um_bij b _).symm
    refine umean_congr fun p => ?_
    rw [← (Equiv.ofBijective _ b).sum_comp]
    refine sum_congr rfl fun p' _ => ?_
    simp only [Equiv.ofBijective_apply, b.1.eq_iff, cov_real h hk]
  rw [umean_congr e, um_dat h hk F]
  -- order of the means
  have s1 : ∀ (A B C : Type) [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℚ), (umean A fun a => umean B fun b => umean C fun c => f a b c) = umean B fun b => umean A fun a => umean C fun c => f a b c := fun A B C _ _ _ f =>
    ShrincsGolfCandidate.M167_2832.OccDPBridge.umean_comm _
  have e3 : ∀ (w : I → Fin ng) (r : I → L16) (z : I → Fin g × Wd0), (umean (PWE.Th1 I k) fun θ => umean (I → SigL) fun s => F fun i => (w i, r i, z i, (θ.1 i, θ.2 i), s i)) =
      umean ((I → L16) × (I → Wd1) × TpM I (I → SigL) k) (G (fun i => (w i, (z i).1)) r fun i => (z i).2) := fun w r z => by
    rw [umean_prod, um_fp, umean_prod]
    refine umean_congr fun a => ?_
    rw [umean_prod]
    exact umean_congr fun c => um_rdT k fun x => G (fun i => (w i, (z i).1)) r (fun i => (z i).2) (a, c, x)
  refine (umean_congr fun w => umean_congr fun r => umean_congr fun z => e3 w r z).trans ?_
  rw [um_fp]
  refine umean_congr fun w => ?_
  refine Eq.trans (umean_congr fun r => um_fp _) ?_
  exact s1 _ _ _ _

/-- `PairLe` from the pair sum of the model. -/
theorem pairLe_model (h : Cs U m ng g) {q : ℕ} {B : ℚ} (hB : pairSum (I := Fin q) ng g 12 cL ≤ B) : PairLe U q B := by
  rw [pairSum_paths, ← pair_real h (k := 12) rfl] at hB
  unfold PairLe ShrincsGolfCandidate.CodeW.avgSig
  refine le_trans (le_of_eq ?_) hB
  unfold umean ShrincsGolfCandidate.CodeW.umean
  refine congrArg (· / _) (sum_congr rfl fun H _ => congrArg (· / _) (sum_congr rfl fun p _ => sum_congr rfl fun p' _ => ?_))
  congr
end
end PWP
end

/-! ### `S2795/PairLinkDef.lean` -/
section
/-! # What the kernel programs of rounds 0 and 1 must prove (`PairLinkDef.lean`)

`L1T.Ok`, `R0T.Ok 28`: local laws (`r1_*` and `L0_ok` of `ErAll.lean`). `Num1`: the numerical facts of round 1 at load `q`, for the integers `S2 q` of `PairMid.lean`. `Cert`: `Num1` and the round-0 sum `r0B`. All weights are the numbers of `ErAll.lean`. -/
namespace PWP
open P512P hiding Dt1.m Num1 Num1.cG Num1.cO Num1.cV Num1.cW Num1.dO Num1.dU Num1.dV Num1.mk Num1.ok Num1.pD Num1.pH Num1.rG Num1.rO Num1.rV Num1.rW Num1.rY Num1.u1 Num1.u2 Num1.v0 Num1.v1 Num1.v2 Num1.v3 Num1.v4 Num1.w Num1.w8 Num1.yG Num1.yW Num1.yb Num1.yh
open Finset
open P512S hiding APg Bd ChkL DW F2 Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LW LW_ex LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq OO OO_sum PL PNok RCS_eq ScOK TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le TpM UU W4 W4_open W4p WL WL_eq Wd ZT base_ok cC cM card_wd cks_spec cksq_spec count count2 countQ countT countW cov0 cov0T covZ cov_tau cross cross1 d0_step dig dig_le expand fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep full_lt gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum gl_sum gps_sum gpt_wd gr gt21 gt_eq instNonemptyWd instTape instTpM inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok leaf2 load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole midV midV_eq midX midX_eq mom mom_split mom_succ mq_eq nG nG_eq nu_gpt okS okS_lv one oq_eq ot_eq own2 ownRound ownRound_self ownT own_cls own_fac own_leaf own_sum pairRound pairSum pairSum_paths pair_load pb_eq pbn pk pk_eq pk_slot pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 sbs_eq scQ scQ_ok scr sl7 sliceR_sound sp_eq step_ok sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tsA_spec tsQ tsQ_ok ts_ok tw tw_mob tw_sum two_moments ug_eq wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zTs zTs_eq zd zd_eq zpD_eq zp_eq
open PWS

/-- The 15 other leaves of one group: `T` sums the 14 far leaves, `T8` is the leaf `l + 8`. -/
noncomputable def Dt1.m (D : Dt1) (S : St) (T T8 : ℕ → ℕ → ℚ) (s H O : ℕ) : ℚ := dmV (k1Q PDW.KT) D.W D.G [F1 S, F2 S] (D.u S) [G1 S, G2 S] T (fun _ => T8) s H O

/-- **Round 1 at load `q`, all numerical facts.** -/
structure Num1 (q : ℕ) (S : St) (L : L1T) (D : Dt1) : Prop where
  -- tables of round 2, raised
  rW : ∀ a b h, a + b + h ≤ q → tabQ S.W S.eW a b h ≤ D.W a b h
  rG : ∀ a b h, a + b + h ≤ q → tabQ S.X S.eG a b h ≤ D.G a b h
  rV : ∀ a b h, a + b + h ≤ q → tabQ S.V S.eV a b h ≤ D.VX a b h
  rO : ∀ a b h, a + b + h ≤ q → tabQ S.O S.eO a b h ≤ D.VO a b h
  rY : ∀ a b h, a + b + h ≤ q → tabQ S.Y S.eY a b h ≤ D.Y a b h
  yW : YOk q D.W
  yG : YOk q D.G
  cW : HClo q (1229 / 1024) D.W
  cG : HClo q (1229 / 1024) D.G
  cV : HClo q (1382 / 1024) D.VX
  cO : HClo q (1536 / 1024) D.VO
  yb : YClo q (3994 / 1024) D.Y
  yh : HClo q (1229 / 1024) D.Y
  u1 : (F1 S).u ≤ D.u1 ∧ (F1 S).v ≤ 1229 / 1024 * D.u1
  u2 : (F2 S).u ≤ D.u2 ∧ (F2 S).v ≤ 1229 / 1024 * D.u2
  w : Rt q (fun a b x z => ∑ e ∈ E14, L.S e a b x z) D.w
  w8 : Rt q L.S8 D.w8
  -- output of round 1
  ok : D.X.Ok q
  pH : PrOK q (14 / 16) L.KH D.Y D.PH
  pD : PrOK q ((12 + 2 * (1229 / 1024)) / 16) L.KD D.Y D.PD
  dO : ∀ a b h, a + b + h ≤ q → ∑ x ∈ range (a + b + 1), L.KO a b x * b16 (14 / 16) D.VO x h (q - a - b - h) +
    PWP.Dt1.m D S (fun x z => ∑ e ∈ E14, L.T e a b x z) (L.T8 a b) (a + b) h (q - a - b - h) ≤ D.MO a b h
  dV : ∀ a b h, a + b + h ≤ q → ∑ x ∈ range (a + b + 1), L.KV a b x * b16 (14 / 16) D.VX x h (q - a - b - h) +
    PWP.Dt1.m D S (fun x z => ∑ e ∈ E14, L.T e a b x z) (L.T8 a b) (a + b) h (q - a - b - h) ≤ D.MT a b h
  dU : ∀ a a' c H, a + a' + c + H ≤ q → ∑ x ∈ range (a + a' + c + 1), L.J a a' c x * b16 (14 / 16) D.VX x H (q - (a + a' + c) - H) +
    PWP.Dt1.m D S (D.w a a' c) (D.w8 a a' c) (a + a' + c) H (q - (a + a' + c) - H) ≤ D.U a a' c H
  v0 : ∀ a b a' b', a + b + a' + b' ≤ q → mg2 L.K0 (E2 S) a b a' b' ≤ D.V0 a b a' b'
  v1 : ∀ a b a' b', a + b + a' + b' ≤ q → mg2 L.B0 (G1 S).E a b a' b' ≤ D.V1 a b a' b'
  v2 : ∀ a b a' b', a + b + a' + b' ≤ q → mg2 L.B1 (G2 S).E a b a' b' ≤ D.V2 a b a' b'
  v3 : ∀ a b a' b', a + b + a' + b' ≤ q → 2 * mg2 L.F0 (G1 S).E a b a' b' ≤ D.V3 a b a' b'
  v4 : ∀ a b a' b', a + b + a' + b' ≤ q → 2 * mg2 L.F1 (G2 S).E a b a' b' ≤ D.V4 a b a' b'

end PWP
end

/-! ### `S2795/PairKLk.lean` -/
section
/-! # Local table of round 2, one leaf (`PairKLk.lean`) -/
namespace PWK
open P512K hiding K1r K1r_eq Lcr d1_ok dm_eq m14 num1_ok stM_ok
open P512G hiding ch cut e8 ev g2 pk pwL sI uP uT
open PWG
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
open Lean in
open Lean in
noncomputable def K1r : T3 := klit% rK PDW.KT
theorem K1r_eq : rK PDW.KT = K1r := e3_eq _ _ (by decide +kernel)
end PWK
end

/-! ### `S2795/PairKTb.lean` -/
section
/-! # Local tables as the programs of rounds 0 and 1 read them (`PairKTb.lean`) -/
namespace PWK
open P512K hiding K1r K1r_eq Lcr d1_ok dm_eq m14 num1_ok stM_ok
noncomputable def Lcr : Lc := ⟨KOr, KVr, [(4, KHr4), (2, KHr2), (1, KHr1), (4, KHr12), (2, KHr10), (1, KHr9)], [(4, KDr4), (2, KDr2), (1, KDr1), (4, KDr12), (2, KDr10), (1, KDr9)], Jr, T14r, T8r, S14r, S8r, K1r⟩
end PWK
end

/-! ### `S2795/PairKVa.lean` -/
section
/-! # What the literals of `PairKTb.lean` hold: statements (`PairKVa.lean`)

`Lr`, `P512G.L0`: the local tables that `table_pair_of` takes. `LcOk`: the literals for round 1 against these tables, scale `2 ^ 40`; proved in `PairKVb.lean` (`lc_ok : LcOk Lcr`).
Literals for round 0: `LcOK` and `LgOK` of `PairKZa.lean`, proved in `PairKVc.lean`. `Vi`: the tables `V0` to `V4`; closed by `ckV` (`PairKVe.lean`). -/
namespace PWV
open P512V hiding LcOk LcOk.j LcOk.k1 LcOk.kD LcOk.kH LcOk.kO LcOk.kV LcOk.mk LcOk.s LcOk.s8 LcOk.t LcOk.t8 lc_ok
open Finset
open P512S hiding APg Bd ChkL DW Fa Fa8 Fa_eq Fa_get G_eq Gd K1OK K2OKm KDOK KSOK LLg LSg LW LW_ex LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq OO OO_sum PL PNok RCS_eq ScOK TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le TpM UU W4 W4_open W4p WL WL_eq Wd ZT base_ok cC cM card_wd cks_spec cksq_spec count count2 countQ countT countW cov0 cov0T covZ cov_tau cross cross1 d0_step dig dig_le expand fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep full_lt gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum gl_sum gps_sum gpt_wd gr gt21 gt_eq instNonemptyWd instTape instTpM inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok leaf2 load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole midV midV_eq midX midX_eq mom mom_split mom_succ mq_eq nG nG_eq nu_gpt okS okS_lv one oq_eq ot_eq own2 ownRound ownRound_self ownT own_cls own_fac own_leaf own_sum pairRound pairSum pairSum_paths pair_load pb_eq pbn pk pk_eq pk_slot pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 sbs_eq scQ scQ_ok scr sl7 sliceR_sound sp_eq step_ok sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tsA_spec tsQ tsQ_ok ts_ok tw tw_mob tw_sum two_moments ug_eq wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zTs zTs_eq zd zd_eq zpD_eq zp_eq
open PWS
open P512P hiding Dt1.m Num1 Num1.cG Num1.cO Num1.cV Num1.cW Num1.dO Num1.dU Num1.dV Num1.mk Num1.ok Num1.pD Num1.pH Num1.rG Num1.rO Num1.rV Num1.rW Num1.rY Num1.u1 Num1.u2 Num1.v0 Num1.v1 Num1.v2 Num1.v3 Num1.v4 Num1.w Num1.w8 Num1.yG Num1.yW Num1.yb Num1.yh
open PWP
open P512K hiding K1r K1r_eq Lcr d1_ok dm_eq m14 num1_ok stM_ok
open PWK

/-! ### Rows and classes of leaves -/

/-! ### The literals -/
/-- Round 1. -/
structure LcOk (A : Lc) : Prop where
  kO : Rw1 A.KO Lr.KO
  kV : Rw1 A.KV Lr.KV
  kH : Gd Rw1 E14 Lr.KH A.KH
  kD : Gd Rw1 E14 Lr.KD A.KD
  j : ∀ a a' c, a + a' + c ≤ 28 → ∃ f : ℕ → ℕ, P512G.get 0 (P512G.get [] (P512G.get [] A.J (min a 8)) (min a' 8)) (a + a' + c - min a 8 - min a' 8) = P512K.pk B7 (P512G.tab (a + a' + c + 1) f) ∧
    ∀ x ≤ a + a' + c, f x ≤ 2 ^ 64 ∧ 0 ≤ Lr.J a a' c x ∧ Lr.J a a' c x * 2 ^ 40 ≤ f x
  t : Rw2 (14 * 2 ^ 64) A.T fun a b x z => ∑ e ∈ E14, Lr.T e a b x z
  t8 : Rw2 (2 ^ 64) A.T8 Lr.T8
  s : Rw2 (14 * 2 ^ 64) A.S fun a b x z => ∑ e ∈ E14, Lr.S e a b x z
  s8 : Rw2 (2 ^ 64) A.S8 Lr.S8
  k1 : ∀ a b x, a + b ≤ 28 → x ≤ a + b → k1Q PDW.KT a b x ≤ rd3 A.K1 a b x / 2 ^ 40

/-! ### The tables `V0` to `V4` that round 1 hands on -/
end PWV
end

/-! ### `S2795/PairKVb.lean` -/
section
/-! # The literals of round 1 hold the local tables (`PairKVb.lean`) -/
namespace PWV
open P512V hiding LcOk LcOk.j LcOk.k1 LcOk.kD LcOk.kH LcOk.kO LcOk.kV LcOk.mk LcOk.s LcOk.s8 LcOk.t LcOk.t8 lc_ok
open Finset
open P512S hiding APg Bd ChkL DW Fa Fa8 Fa_eq Fa_get G_eq Gd K1OK K2OKm KDOK KSOK LLg LSg LW LW_ex LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq OO OO_sum PL PNok RCS_eq ScOK TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le TpM UU W4 W4_open W4p WL WL_eq Wd ZT base_ok cC cM card_wd cks_spec cksq_spec count count2 countQ countT countW cov0 cov0T covZ cov_tau cross cross1 d0_step dig dig_le expand fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep full_lt gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum gl_sum gps_sum gpt_wd gr gt21 gt_eq instNonemptyWd instTape instTpM inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok leaf2 load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole midV midV_eq midX midX_eq mom mom_split mom_succ mq_eq nG nG_eq nu_gpt okS okS_lv one oq_eq ot_eq own2 ownRound ownRound_self ownT own_cls own_fac own_leaf own_sum pairRound pairSum pairSum_paths pair_load pb_eq pbn pk pk_eq pk_slot pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 sbs_eq scQ scQ_ok scr sl7 sliceR_sound sp_eq step_ok sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tsA_spec tsQ tsQ_ok ts_ok tw tw_mob tw_sum two_moments ug_eq wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zTs zTs_eq zd zd_eq zpD_eq zp_eq
open PWS
open P512P hiding Dt1.m Num1 Num1.cG Num1.cO Num1.cV Num1.cW Num1.dO Num1.dU Num1.dV Num1.mk Num1.ok Num1.pD Num1.pH Num1.rG Num1.rO Num1.rV Num1.rW Num1.rY Num1.u1 Num1.u2 Num1.v0 Num1.v1 Num1.v2 Num1.v3 Num1.v4 Num1.w Num1.w8 Num1.yG Num1.yW Num1.yb Num1.yh
open PWP
open P512K hiding K1r K1r_eq Lcr d1_ok dm_eq m14 num1_ok stM_ok
open PWK
open P512G (rd P64 Q40 t3 t4 get tab mp get_tab)
open ShrincsGolfCandidate.M167_2832.SplitFast (nth)
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
/-! ### One leaf -/
/-! ### Two leaves -/
/-! ### Two owners -/
/-! ### Round 2 -/
/-- **The literals of round 1.** -/
theorem lc_ok : LcOk Lcr where
  kO := by change Rw1 KOr _; rw [← KOr_eq]; exact r3_ok _
  kV := by change Rw1 KVr _; rw [← KVr_eq]; exact r3_ok _
  kH := gd14 _ _ _ _ _ _ ⟨KHr4_eq.symm, KHr2_eq.symm, KHr1_eq.symm, KHr12_eq.symm, KHr10_eq.symm, KHr9_eq.symm⟩
  kD := gd14 _ _ _ _ _ _ ⟨KDr4_eq.symm, KDr2_eq.symm, KDr1_eq.symm, KDr12_eq.symm, KDr10_eq.symm, KDr9_eq.symm⟩
  j a a' c h := by
    change ∃ f : ℕ → ℕ, get 0 (get [] (get [] Jr _) _) _ = _ ∧ _
    rw [← Jr_eq]
    exact ⟨_, rJ_ok _ _ h, fun x _ => ⟨(jI_s _ _ _ _ _ _).1, (jI_s _ _ _ _ _ _).2.1, (jI_s _ _ _ _ _ _).2.2.le⟩⟩
  t := by change Rw2 _ T14r _; rw [← T14r_eq]; exact r4_14 _ _ _ _ _ _
  t8 := by change Rw2 _ T8r _; rw [← T8r_eq]; exact r4_1 _
  s := by change Rw2 _ S14r _; rw [← S14r_eq]; exact r4_14 _ _ _ _ _ _
  s8 := by change Rw2 _ S8r _; rw [← S8r_eq]; exact r4_1 _
  k1 a b x h hx := by change _ ≤ (rd3 K1r a b x : ℚ) / _; rw [← K1r_eq]; exact (rK_ok _ h hx).le
end PWV
end

/-! ### `S2795/PairKRa.lean` -/
section
/-! # The steps of round 1 are right: the 15 other leaves (`PairKRa.lean`) -/
namespace PWK
open P512K hiding K1r K1r_eq Lcr d1_ok dm_eq m14 num1_ok stM_ok
open P512S hiding APg Bd ChkL DW Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LW LW_ex LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq OO OO_sum PL PNok RCS_eq ScOK T3 TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le TpM UU W4 W4_open W4p WL WL_eq Wd ZT b16_nn base_ok cC cM card_wd cks_spec cksq_spec cm count count2 countQ countT countW cov0 cov0T covZ cov_tau cross cross1 d0_step dL dig dig_le expand fG fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep full_lt gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum get_mem gl_sum gps_sum gpt_wd gr gt21 gt_eq instNonemptyWd instTape instTpM inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok leaf2 load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole midV midV_eq midX midX_eq mom mom_split mom_succ mq_eq mrg_nn nG nG_eq nu_gpt okS okS_lv one oq_eq ot_eq own2 ownRound ownRound_self ownT own_cls own_fac own_leaf own_sum pairRound pairSum pairSum_paths pair_load pb_eq pbn pk pk_eq pk_slot pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg pv roots_le round_law rounds_ok rt run_sound sH sT_le same same1 sbs_eq scQ scQ_ok scr sl7 sliceR_sound sp_eq stD stF stM step_ok stp sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tsA_spec tsQ tsQ_ok ts_ok tw tw_mob tw_sum two_moments ug_eq w2 wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zTs zTs_eq zd zd_eq zpD_eq zp_eq
open PWS
open Finset
open PowerSeries
open P512P hiding Dt1.m Num1 Num1.cG Num1.cO Num1.cV Num1.cW Num1.dO Num1.dU Num1.dV Num1.mk Num1.ok Num1.pD Num1.pH Num1.rG Num1.rO Num1.rV Num1.rW Num1.rY Num1.u1 Num1.u2 Num1.v0 Num1.v1 Num1.v2 Num1.v3 Num1.v4 Num1.w Num1.w8 Num1.yG Num1.yW Num1.yb Num1.yh
open PWP
open P512V hiding LcOk LcOk.j LcOk.k1 LcOk.kD LcOk.kH LcOk.kO LcOk.kV LcOk.mk LcOk.s LcOk.s8 LcOk.t LcOk.t8 lc_ok
open PWV
open P512G hiding an_eq ch cond_ble cut e8 ev g2 pk pwL sI uP uT
open PWG
open scoped Nat
set_option exponentiation.threshold 100000

/-! ### Two leaves in different pairs -/
/-- **Round 2 for two leaves in different pairs.** -/
theorem d1_ok {q : ℕ} {S : St} {L : Lc} {c : Ck} (hq : q ≤ 28) (hK : ∀ a b x, a + b ≤ 28 → x ≤ a + b → k1Q PDW.KT a b x ≤ rd3 L.K1 a b x / 2 ^ 40) (h : DOk q S L c) {D : Dt1} (h1 : D.u1 = (fU S.f1 : ℚ) / 2 ^ 19) (h2 : D.u2 = (fU S.f2 : ℚ) / 2 ^ 19) {s x z H : ℕ} (hx : x + z ≤ s) (hs : s + H ≤ q) :
    d1V (k1Q PDW.KT) (tabQ c.W S.eW) (tabQ c.G S.eG) [F1 S, F2 S] (D.u S) s x z H (q - s - H) ≤ (dv q S c s H (x, z) : ℚ) / 2 ^ eDq S := by
  obtain ⟨u1, u2⟩ := u_eq D S h1 h2
  have pB : 2 ^ 64 * 8 ^ 28 * 16 ^ 28 < 2 ^ 272 := by norm_num
  have B : ∀ {T b : P512K.T3} (e : ℕ), stB 272 1 14 16 q T b = true → bd3 (2 ^ 64) T = true → ∀ y ≤ s, b16 (14 / 16) (tabQ T e) y H (q - s - H) ≤ (g3 b y (q - s - H) H : ℚ) / 2 ^ e := fun e a b y hy =>
    (stB_ok a b hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) pB (by omega)).1
  have n : ∀ (T : P512K.T3) (e y : ℕ), 0 ≤ b16 (14 / 16) (tabQ T e) y H (q - s - H) := fun T e y => b16_nn (by norm_num) _ _ _ _ _
  unfold d1V dv
  rw [List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_nil, u1, u2, add_zero]
  have e : ∀ a b c d k : ℚ, (a + b + c + d) / k = a / k + b / k + c / k + d / k := by intros; ring
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, e, ← add_assoc]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · exact pr_ok (B S.eW h.bW h.W x (by omega)) (B S.eW h.bW h.W z (by omega)) (n _ _ _) (n _ _ _) rfl rfl
  · exact pr_ok (B S.eG h.bG h.G x (by omega)) (B S.eG h.bG h.G z (by omega)) (n _ _ _) (n _ _ _) rfl rfl
  · exact fam_ok (k1_nn _) hK hq h.F1 hx hs
  · exact fam_ok (k1_nn _) hK hq h.F2 hx hs
/-! ### The leaf `l + 8` -/
end PWK
end

/-! ### `S2795/PairKRb.lean` -/
section
/-! # The steps of round 1 are right: all numerical facts of one load (`PairKRb.lean`) -/
namespace PWK
open P512K hiding K1r K1r_eq Lcr d1_ok dm_eq m14 num1_ok stM_ok
open P512S hiding APg Bd ChkL DW Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LW LW_ex LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq OO OO_sum PL PNok RCS_eq ScOK T3 TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le TpM UU W4 W4_open W4p WL WL_eq Wd ZT b16_nn base_ok cC cM card_wd cks_spec cksq_spec cm count count2 countQ countT countW cov0 cov0T covZ cov_tau cross cross1 d0_step dL dig dig_le expand fG fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep full_lt gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum get_mem gl_sum gps_sum gpt_wd gr gt21 gt_eq instNonemptyWd instTape instTpM inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok leaf2 load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole midV midV_eq midX midX_eq mom mom_split mom_succ mq_eq mrg_nn nG nG_eq nu_gpt okS okS_lv one oq_eq ot_eq own2 ownRound ownRound_self ownT own_cls own_fac own_leaf own_sum pairRound pairSum pairSum_paths pair_load pb_eq pbn pk pk_eq pk_slot pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg pv roots_le round_law rounds_ok rt run_sound sH sT_le same same1 sbs_eq scQ scQ_ok scr sl7 sliceR_sound sp_eq stD stF stM step_ok stp sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tsA_spec tsQ tsQ_ok ts_ok tw tw_mob tw_sum two_moments ug_eq w2 wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zTs zTs_eq zd zd_eq zpD_eq zp_eq
open PWS
open Finset
open P512P hiding Dt1.m Num1 Num1.cG Num1.cO Num1.cV Num1.cW Num1.dO Num1.dU Num1.dV Num1.mk Num1.ok Num1.pD Num1.pH Num1.rG Num1.rO Num1.rV Num1.rW Num1.rY Num1.u1 Num1.u2 Num1.v0 Num1.v1 Num1.v2 Num1.v3 Num1.v4 Num1.w Num1.w8 Num1.yG Num1.yW Num1.yb Num1.yh
open PWP
open P512V hiding LcOk LcOk.j LcOk.k1 LcOk.kD LcOk.kH LcOk.kO LcOk.kV LcOk.mk LcOk.s LcOk.s8 LcOk.t LcOk.t8 lc_ok
open PWV
open P512G hiding an_eq ch cond_ble cut e8 ev g2 pk pwL sI uP uT
open PWG
set_option exponentiation.threshold 100000
theorem dm_eq (D : Dt1) (S : St) (T T8 : ℕ → ℕ → ℚ) (s H O : ℕ) : PWP.Dt1.m D S T T8 s H O = sT s T (fun x z => d1V (k1Q PDW.KT) D.W D.G [F1 S, F2 S] (D.u S) s x z H O) + sT s T8 (fun x z => m81 (G1 S) x z H O) + sT s T8 (fun x z => m81 (G2 S) x z H O) := by
  unfold Dt1.m dmV sT
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun z _ => by rw [List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_nil]; ring

/-! ### The checks of one load -/
section
variable {q : ℕ} {S : St} {L : Lc} {c : Ck}
end
end PWK
end

/-! ### `S2795/PairKRc.lean` -/
section
/-! # The steps of round 1 are right: output tables, and `Num1` (`PairKRc.lean`) -/
namespace PWK
open P512K hiding K1r K1r_eq Lcr d1_ok dm_eq m14 num1_ok stM_ok
open P512S hiding APg Bd ChkL DW Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LW LW_ex LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq OO OO_sum PL PNok RCS_eq ScOK T3 TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le TpM UU W4 W4_open W4p WL WL_eq Wd ZT b16_nn base_ok cC cM card_wd cks_spec cksq_spec cm count count2 countQ countT countW cov0 cov0T covZ cov_tau cross cross1 d0_step dL dig dig_le expand fG fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep full_lt gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum get_mem gl_sum gps_sum gpt_wd gr gt21 gt_eq instNonemptyWd instTape instTpM inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok leaf2 load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole midV midV_eq midX midX_eq mom mom_split mom_succ mq_eq mrg_nn nG nG_eq nu_gpt okS okS_lv one oq_eq ot_eq own2 ownRound ownRound_self ownT own_cls own_fac own_leaf own_sum pairRound pairSum pairSum_paths pair_load pb_eq pbn pk pk_eq pk_slot pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg pv roots_le round_law rounds_ok rt run_sound sH sT_le same same1 sbs_eq scQ scQ_ok scr sl7 sliceR_sound sp_eq stD stF stM step_ok stp sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tsA_spec tsQ tsQ_ok ts_ok tw tw_mob tw_sum two_moments ug_eq w2 wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zTs zTs_eq zd zd_eq zpD_eq zp_eq
open PWS
open Finset
open P512P hiding Dt1.m Num1 Num1.cG Num1.cO Num1.cV Num1.cW Num1.dO Num1.dU Num1.dV Num1.mk Num1.ok Num1.pD Num1.pH Num1.rG Num1.rO Num1.rV Num1.rW Num1.rY Num1.u1 Num1.u2 Num1.v0 Num1.v1 Num1.v2 Num1.v3 Num1.v4 Num1.w Num1.w8 Num1.yG Num1.yW Num1.yb Num1.yh
open PWP
open P512V hiding LcOk LcOk.j LcOk.k1 LcOk.kD LcOk.kH LcOk.kO LcOk.kV LcOk.mk LcOk.s LcOk.s8 LcOk.t LcOk.t8 lc_ok
open PWV
open P512G hiding an_eq ch cond_ble cut e8 ev g2 pk pwL sI uP uT
open PWG
set_option exponentiation.threshold 100000
section
variable {q : ℕ} {S : St} {L : Lc} {c : Ck}
theorem m14 (V : ℕ → Tb4) (hq : q ≤ 28) (hL : LcOk L) (h : StOk q S L c) {T : T2} {K : Tb4} (hT : Rw2 (14 * 2 ^ 64) T K) {a b H : ℕ} (hs : a + b + H ≤ q) :
    sT (a + b) (K a b) (fun x z => d1V (k1Q PDW.KT) (mkD S c V).W (mkD S c V).G [F1 S, F2 S] ((mkD S c V).u S) (a + b) x z H (q - (a + b) - H)) ≤ (d14 T c.d (min a 8) (a + b - min a 8) H : ℚ) / 2 ^ (eDq S + 40) := by
  obtain ⟨_, _, hf⟩ := hT a b (by omega)
  exact (sT_mono (fun x z hx => (hf x z hx).2.1) fun x z hx => d1_ok hq hL.k1 h.dk rfl rfl hx hs).trans (d14_ok hq h.dk hT le_rfl hs)
/-- One target. -/
theorem stM_ok (V : ℕ → Tb4) (hq : q ≤ 28) (hL : LcOk L) (h : StOk q S L c) {e κ : ℕ} {X b M : P512K.T3} {R : T2} {K : Tb3} (hM : stM q S e κ c.DT b R M = true) (hR : Rw1 R K) (hV : bd3 (2 ^ 64) X = true) (hb : stB 272 1 14 16 q X b = true) {a b' H : ℕ} (hs : a + b' + H ≤ q) :
    ∑ x ∈ range (a + b' + 1), K a b' x * b16 (14 / 16) (tabQ X e) x H (q - a - b' - H) + PWP.Dt1.m (mkD S c V) S (fun x z => ∑ e ∈ E14, Lr.T e a b' x z) (Lr.T8 a b') (a + b') H (q - a - b' - H) ≤ tabQ M (e + 40) a b' H := by
  have t := h.t
  have pB : 2 ^ 64 * 8 ^ 28 * 16 ^ 28 < 2 ^ 272 := by norm_num
  have d1 := dr_ok (γ := 14 / 16) (e := e) hq hR (by norm_num) (fun x H O hx => stB_ok hb hV hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) pB hx) hs
  have d2 := g2' (m14 V hq hL h hL.t hs) (k8v_ok hq t hL.t8 hs)
  rw [← t.dt hs] at d2
  unfold P512K.stM at hM
  rw [fN_eq, fLL_eq, fL3_eq] at hM
  have g := ckG_ok (cnd hM).1 hs
  rw [t3b_rd _ hs] at g
  rw [cm', dm_eq, tabQ_rd]
  refine le_trans ?_ (dv2 _ ((Nat.cast_le (α := ℚ)).mpr g))
  rw [add_assoc (sT _ _ _), add_comm]
  refine (add_le_add (d2.trans (rs_ok _ _ e)) d1).trans (le_of_eq ?_)
  rw [rd3, mn_eq, ← add_div, ← Nat.cast_add]; rfl
/-! ### Roots -/
/-! ### Two owners of one group -/
/-- **Round 1 at one load.** The five forms come from `PairKVe.lean`. -/
theorem num1_ok {V : ℕ → Tb4} (hq : q ≤ 28) (hL : LcOk L) (h : StOk q S L c) (e1 : ckS q S.n1.E = true) (e2 : ckS q S.n2.E = true) (hf : ∀ e, ∀ f ∈ (mkD S c V).X.fs e, f.Ok q)
    (v0 : ∀ a b a' b', a + b + a' + b' ≤ q → mg2 Lr.K0 (E2 S) a b a' b' ≤ V 0 a b a' b') (v1 : ∀ a b a' b', a + b + a' + b' ≤ q → mg2 Lr.B0 (G1 S).E a b a' b' ≤ V 1 a b a' b')
    (v2 : ∀ a b a' b', a + b + a' + b' ≤ q → mg2 Lr.B1 (G2 S).E a b a' b' ≤ V 2 a b a' b') (v3 : ∀ a b a' b', a + b + a' + b' ≤ q → 2 * mg2 Lr.F0 (G1 S).E a b a' b' ≤ V 3 a b a' b')
    (v4 : ∀ a b a' b', a + b + a' + b' ≤ q → 2 * mg2 Lr.F1 (G2 S).E a b a' b' ≤ V 4 a b a' b') : Num1 q S Lr (mkD S c V) := by
  obtain ⟨⟨b1, b2, b3, b4, b5⟩, ⟨g1, g2, g3', g4, g5⟩, m1, m2, m3, y1, k1, k2, k3, k4, k5⟩ := h.a
  have pB : 2 ^ 64 * 8 ^ 28 * 16 ^ 28 < 2 ^ 272 := by norm_num
  have pD : 2 ^ 64 * 8 ^ 28 * 16794 ^ 28 < 2 ^ 544 := by norm_num
  have pH := stP_ok (e := S.eY) (γ := 14 / 16) hq h.H hL.kH (by norm_num) fun x H O hx => stB_ok h.bH b5 hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) pB hx
  have pD := stP_ok (e := S.eY) (γ := (12 + 2 * (1229 / 1024)) / 16) hq h.D hL.kD (by norm_num) fun x H O hx => stB_ok h.bD b5 hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) pD hx
  have mO : ckH q 1382 c.o.MO = true := by have := h.O; unfold P512K.stM at this; rw [fN_eq, fLL_eq, fL3_eq] at this; exact (cnd this).2
  have mT : ckH q 1434 c.o.MT = true := by have := h.M; unfold P512K.stM at this; rw [fN_eq, fLL_eq, fL3_eq] at this; exact (cnd this).2
  have t := h.t
  refine { rW := ckG_q g1 _, rG := ckG_q g2 _, rV := ckG_q g3' _, rO := ckG_q g4 _, rY := ckG_q g5 _, yW := ckM_ok m1 _, yG := ckM_ok m2 _, cW := ckH_ok k1 (by norm_num) (by norm_num) _, cG := ckH_ok k2 (by norm_num) (by norm_num) _, cV := ckH_ok k3 (by norm_num) (by norm_num) _, cO := ckH_ok k4 (by norm_num) (by norm_num) _, yb := ckB_ok m3 y1 (by norm_num) (by norm_num) _, yh := ckH_ok k5 (by norm_num) (by norm_num) _, u1 := fU_ok _ _, u2 := fU_ok _ _, w := wR_ok hq _ hL.s, w8 := wR_ok hq _ hL.s8, ok := ?_, pH := pH.1, pD := pD.1, dO := fun a b H hs => stM_ok V hq hL h h.O hL.kO b4 h.bO hs, dV := fun a b H hs => stM_ok V hq hL h h.M hL.kV b3 h.bX hs, dU := ?_, v0 := v0, v1 := v1, v2 := v2, v3 := v3, v4 := v4 }
  · refine { o := ckH_ok mO (by norm_num [Dt1.X]) (by norm_num) _, m := ckH_ok mT (by norm_num [Dt1.X]) (by norm_num) _, u0 := fun a a' d H _ => ?_, uc := fun a a' d H hs => ?_, ku := by norm_num [Dt1.X], f := hf, b := fun e => ?_, h := fun e => ?_ }
    · change 0 ≤ P512Z.uQ c.o.U (S.eV + 40) a a' d H; unfold P512Z.uQ; positivity
    · obtain ⟨u, hu, h1, -⟩ := stU_ok h.U (show a + a' + d + H ≤ q by omega)
      change P512Z.uQ c.o.U (S.eV + 40) a a' d (H + 1) ≤ 1229 / 1024 * P512Z.uQ c.o.U (S.eV + 40) a a' d H
      rw [hu, hu]; exact k_up (by norm_num) _ h1
    · unfold R1T.P; split_ifs; exacts [pH.2.1, pD.2.1]
    · unfold R1T.P; split_ifs; exacts [pH.2.2.1, pD.2.2.1]
  · intro a a' d H hs
    obtain ⟨u, hu, -, h1⟩ := stU_ok h.U hs
    change _ ≤ P512Z.uQ c.o.U (S.eV + 40) a a' d H
    rw [hu, dm_eq]
    refine le_trans ?_ (dv2 _ ((Nat.cast_le (α := ℚ)).mpr h1))
    have q1 : a + (a' + d) = a + a' + d := by ring
    have q2 : a' + (a + d) = a + a' + d := by ring
    -- own rows
    obtain ⟨f, r, hf⟩ := hL.j a a' d (by omega)
    have j1 : ∑ x ∈ range (a + a' + d + 1), Lr.J a a' d x * b16 (14 / 16) (tabQ c.VX S.eV) x H (q - (a + a' + d) - H) ≤
        ((dt 144 (a + a' + d) (get 0 (get [] (get [] L.J (min a 8)) (min a' 8)) (a + a' + d - min a 8 - min a' 8)) (get 0 (get [] (rb q c.bX) (a + a' + d)) H) : ℕ) : ℚ) / 2 ^ (S.eV + 40) := by
      have hb : ∀ x H O, x + O + H ≤ q → b16 (14 / 16) (tabQ c.VX S.eV) x H O ≤ (g3 c.bX x O H : ℚ) / 2 ^ S.eV ∧ g3 c.bX x O H ≤ 2 ^ 74 := fun x H O hx => stB_ok h.bX b3 hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) pB hx
      have v : dt 144 (a + a' + d) (get 0 (get [] (get [] L.J (min a 8)) (min a' 8)) (a + a' + d - min a 8 - min a' 8)) (get 0 (get [] (rb q c.bX) (a + a' + d)) H) = ∑ x ∈ range (a + a' + d + 1), f x * g3 c.bX x (q - (a + a' + d) - H) H := by
        unfold rb sH
        nrm
        rw [r, get_tab _ _ (by omega), get_tab _ _ (by omega)]
        exact dt_tab B7e (fun x hx => (hf x hx).1) (fun x hx => (hb x H (q - (a + a' + d) - H) (by omega)).2) (by rw [B7e]; calc (a + a' + d + 1) * (2 ^ 64 * 2 ^ 74) ≤ 29 * (2 ^ 64 * 2 ^ 74) := by gcongr; omega
                                                                                                                              _ < 2 ^ 144 := by norm_num)
      rw [v, Nat.cast_sum, sum_div]
      refine sum_le_sum fun x hx => ?_
      have hx := Nat.lt_succ_iff.mp (mem_range.mp hx)
      obtain ⟨-, k0, k1⟩ := hf x hx
      have k1 : Lr.J a a' d x ≤ f x / 2 ^ 40 := by rwa [le_div_iff₀ (by positivity)]
      refine (mul_le_mul k1 (hb x H _ (by omega)).1 (b16_nn (by norm_num) _ _ _ _ _) (by positivity)).trans (le_of_eq ?_)
      push_cast; rw [pow_add]; field_simp
    -- far leaves
    have w0 : ∀ {T : P512K.T3} {m : ℕ} {R : T2} {K : Tb4}, Rw2 m R K → ∀ x z, x + z ≤ a + a' + d → 0 ≤ wR T K a a' d x z := fun hR x z hx => (wR_ok hq _ hR a a' d x z (by omega) hx).1
    have f1 := d14_ok hq h.dk hL.s le_rfl (show a + (a' + d) + H ≤ q by omega)
    have f2 := d14_ok hq h.dk hL.s le_rfl (show a' + (a + d) + H ≤ q by omega)
    rw [← t.ds (by omega), q1] at f1
    rw [← t.ds (by omega), q2] at f2
    have j2 : sT (a + a' + d) (wR c.DS (fun a b x z => ∑ e ∈ E14, Lr.S e a b x z) a a' d) (fun x z => d1V (k1Q PDW.KT) (mkD S c V).W (mkD S c V).G [F1 S, F2 S] ((mkD S c V).u S) (a + a' + d) x z H (q - (a + a' + d) - H)) ≤
        (hm (rd3 c.DS a (a' + d) 0) (rd3 c.DS a' (a + d) 0) (rd3 c.DS a (a' + d) H) (rd3 c.DS a' (a + d) H) (eDq S) S.eV : ℚ) / 2 ^ (S.eV + 40) := by
      refine (sT_mono (w0 hL.s) fun x z hx => d1_ok hq hL.k1 h.dk rfl rfl hx (by omega)).trans ?_
      refine le_trans (le_of_eq (sT_mix fun x z hx => by rw [dv_sym h.dk (by omega) hx])) (le_trans ?_ (hm_ok _ _ _ _ _ _))
      have t0 := th_pos c.DS a a' d
      exact div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left f1 t0.le) (mul_le_mul_of_nonneg_left f2 (inv_pos.mpr t0).le)) (by norm_num)
    -- the leaf `l + 8`
    have f1 := k8v_ok hq t hL.s8 (show a + (a' + d) + H ≤ q by omega)
    have f2 := k8v_ok hq t hL.s8 (show a' + (a + d) + H ≤ q by omega)
    rw [← t.d8 (by omega), q1] at f1
    rw [← t.d8 (by omega), q2] at f2
    have j3 : sT (a + a' + d) (wR c.D8 Lr.S8 a a' d) (fun x z => m81 (G1 S) x z H (q - (a + a' + d) - H)) + sT (a + a' + d) (wR c.D8 Lr.S8 a a' d) (fun x z => m81 (G2 S) x z H (q - (a + a' + d) - H)) ≤
        (hm (rd3 c.D8 a (a' + d) 0) (rd3 c.D8 a' (a + d) 0) (rd3 c.D8 a (a' + d) H) (rd3 c.D8 a' (a + d) H) (eDq S) S.eV : ℚ) / 2 ^ (S.eV + 40) := by
      refine le_trans (le_of_eq (congrArg₂ (· + ·) (sT_mix fun x z hx => m81_sym e1 _ _ _ (by omega)) (sT_mix fun x z hx => m81_sym e2 _ _ _ (by omega)))) (le_trans ?_ (show (th c.D8 a a' d * _ + (th c.D8 a a' d)⁻¹ * _) / 2 ≤ _ from hm_ok _ _ _ _ _ _))
      have t0 := th_pos c.D8 a a' d
      refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left f1 t0.le) (mul_le_mul_of_nonneg_left f2 (inv_pos.mpr t0).le)) (by norm_num))
      ring
    rw [add_assoc (sT _ _ _), ← add_assoc]
    exact g2' (g2' j1 j2) j3
end
end PWK
end
