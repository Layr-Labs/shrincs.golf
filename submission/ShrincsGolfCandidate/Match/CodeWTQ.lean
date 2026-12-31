import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.Match.CodeWPathG
import ShrincsGolfCandidate.Match.CodeWTB
import ShrincsGolfCandidate.Match.CodeWTC
import ShrincsGolfCandidate.S2795.PairKRc
import ShrincsGolfCandidate.Match.CodeWTD
import ShrincsGolfCandidate.Match.CodeWTG
import ShrincsGolfCandidate.Match.CodeWTL
import ShrincsGolfCandidate.S2795.PairKVb
set_option debug.skipKernelTC true
section
set_option Elab.async false
namespace PWF
open Finset
open ShrincsGolfCandidate.CodeW (roundL roundN digitsOf)
open ShrincsGolfCandidate.CodeW.Mean (dgt)
open P512S (Leaf agree ownM clG)
open PWS (Wd dig covZ)
open P512L (ownT ownT_inj)
def W2 (k : Fin 255) : Wd := k
theorem W2_dg : ∀ k j, dig (W2 k) j = dgt 2 k j := by decide +kernel
theorem mid_r {r : ℕ} (h : 2 ≤ r) (h' : r < 14) : roundL r = 3 ∧ roundN r = 255 ∧ ∀ k d, dgt r k d = dgt 2 k d := by
  have c : ShrincsGolfCandidate.CodeW.caps r = ShrincsGolfCandidate.CodeW.caps 2 ∧ ShrincsGolfCandidate.CodeW.roundE r = ShrincsGolfCandidate.CodeW.roundE 2 ∧ ShrincsGolfCandidate.CodeW.roundWt r = ShrincsGolfCandidate.CodeW.roundWt 2 := by
    unfold ShrincsGolfCandidate.CodeW.caps ShrincsGolfCandidate.CodeW.roundE ShrincsGolfCandidate.CodeW.roundWt
    simp only [if_neg (show ¬ r = 0 by omega), if_neg (show ¬ r = 1 by omega), if_neg (show ¬ r < 2 by omega), if_pos h']; exact ⟨rfl, rfl, rfl⟩
  refine ⟨by unfold roundL; rw [if_neg (by omega), if_pos h'], if_neg (by omega), fun k d => ?_⟩
  unfold dgt digitsOf ShrincsGolfCandidate.CodeW.words; rw [c.1, c.2.1, c.2.2]
section
attribute [local instance 10] Classical.propDecidable
variable {I : Type} [Fintype I] [DecidableEq I]
def Cn (L o l : ℕ) (p lf : I → ℕ) (dv : I → ℕ → ℕ) (dk : ℕ → ℕ) : Prop :=
  (∀ d < L, (∃ i, p i = o ∧ ShrincsGolfCandidate.CodeW.agr L d l (lf i) ∧ (¬ ShrincsGolfCandidate.CodeW.agr L (d + 1) l (lf i) ∨ dk d ≤ dv i d)) ∨
    ∀ x < 2 ^ L, ShrincsGolfCandidate.CodeW.agr L d l x → ¬ ShrincsGolfCandidate.CodeW.agr L (d + 1) l x → ∃ i, (p i * 2 ^ L + lf i) % 512 = (o * 2 ^ L + x) % 512) ∧
  ((∃ i, p i = o) ∨ ∃ i, (p i * 2 ^ L + lf i) % 512 = (o * 2 ^ L + l) % 512)
end
end PWF
end
section
namespace PWS
open P512S hiding APg Bd ChkL DW Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LW LW_ex LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq OO OO_sum PL PNok RCS_eq ScOK TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le TpM UU W4 W4_open W4p WL WL_eq Wd ZT base_ok cC cM card_wd cks_spec cksq_spec count count2 countQ countT countW cov0 cov0T covZ cov_tau cross cross1 d0_step dig dig_le expand fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep full_lt gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum gl_sum gps_sum gpt_wd gr gt21 gt_eq instNonemptyWd instTape instTpM inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok leaf2 load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole midV midV_eq midX midX_eq mom mom_split mom_succ mq_eq nG nG_eq nu_gpt okS okS_lv one oq_eq ot_eq own2 ownRound ownRound_self ownT own_cls own_fac own_leaf own_sum pairRound pairSum pairSum_paths pair_load pb_eq pbn pk pk_eq pk_slot pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 sbs_eq scQ scQ_ok scr sl7 sliceR_sound sp_eq step_ok sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tsA_spec tsQ tsQ_ok ts_ok tw tw_mob tw_sum two_moments ug_eq wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zTs zTs_eq zd zd_eq zpD_eq zp_eq
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm)
open Finset
open Function
variable {I : Type} [Fintype I] [DecidableEq I] {n g go : ℕ}
section
variable {O O' A W S Ω : Type} [Fintype A] [Fintype W] [Fintype S] [Fintype Ω] [DecidableEq A] [DecidableEq S]
end
variable {Λ : Type} [Fintype Λ]
abbrev TpM (I Λ : Type) : ℕ → Type
  | 0 => Λ
  | k + 1 => (I → Leaf) × (I → Wd) × TpM I Λ k
instance instTpM : (k : ℕ) → Fintype (TpM I Λ k)
  | 0 => inferInstanceAs (Fintype Λ)
  | k + 1 => letI := instTpM k; inferInstanceAs (Fintype ((I → Leaf) × (I → Wd) × TpM I Λ k))
noncomputable def cM (cL : (I → Owner) → Owner → Λ → ℚ) : (k : ℕ) → (I → Owner) → Owner → PtM k → TpM I Λ k → ℚ
  | 0 => fun p t _ h => cL p t h
  | k + 1 => ext frc shift (cM cL k)
noncomputable def midV (cL : (I → Owner) → Owner → Λ → ℚ) : ℕ → (I → Owner) → Owner → Owner → ℚ
  | 0 => fun p t t' => umean Λ fun h => cL p t h * cL p t' h
  | k + 1 => pairRound (midV cL k)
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
noncomputable def pairSum (n g k : ℕ) (cL : (I → Owner) → Owner → Λ → ℚ) : ℚ :=
  pairRound0 (n := n) g (pairRound1 (midV cL k)) (ownRound1 (midV cL k) (midX cL k))
noncomputable def cov0 {k : ℕ} (cL : (I → Owner) → Owner → Λ → ℚ) (p : I → Own0 n g) (r : I → L16) (v : I → Wd0) (h : (I → L16) × (I → Wd1) × TpM I Λ k) (t : Pth0 n g k) : ℚ :=
  frc0 p t.1 t.2.1 r v * ext frc1 nx1 (cM cL k) (fun i => nx0 (p i) (r i)) (nx0 t.1 t.2.1) t.2.2 h
end PWS
end
section
namespace PWS
open P512S hiding APg Bd ChkL DW Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LW LW_ex LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq OO OO_sum PL PNok RCS_eq ScOK TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le TpM UU W4 W4_open W4p WL WL_eq Wd ZT base_ok cC cM card_wd cks_spec cksq_spec count count2 countQ countT countW cov0 cov0T covZ cov_tau cross cross1 d0_step dig dig_le expand fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep full_lt gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum gl_sum gps_sum gpt_wd gr gt21 gt_eq instNonemptyWd instTape instTpM inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok leaf2 load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole midV midV_eq midX midX_eq mom mom_split mom_succ mq_eq nG nG_eq nu_gpt okS okS_lv one oq_eq ot_eq own2 ownRound ownRound_self ownT own_cls own_fac own_leaf own_sum pairRound pairSum pairSum_paths pair_load pb_eq pbn pk pk_eq pk_slot pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 sbs_eq scQ scQ_ok scr sl7 sliceR_sound sp_eq step_ok sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tsA_spec tsQ tsQ_ok ts_ok tw tw_mob tw_sum two_moments ug_eq wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zTs zTs_eq zd zd_eq zpD_eq zp_eq
set_option linter.unusedSectionVars false
open Finset
open Function
variable {I : Type} [Fintype I] [DecidableEq I] {n g go : ℕ}
end PWS
end
section
namespace PWL
open P512L hiding HH S1 S2 SH SS TT TbOk U0 U0_le U1 U1_le U2 U2_le cA cH cL cL_eq cL_real cS ckT cka cnt_A cnt_H cnt_S covLast_iff dg dg_spec eA_eq eH_eq eS_eq gt lastP lastP_diff lastP_same lawC lst lst_dig lst_leaf mean_far mean_n mean_sib mean_sq meetL meet_iff nQ nQ_c0 nQ_full nQ_row nQ_sum nU nU_far nU_sib nU_z np np_ok num28 num_ok ownT_child owner_lt pb pt pts r1 r1_eq r1_nn r2 sA_ok sH_ok sS_ok sT start_ok sum_if t1 t2 t3 tN tNQ tN_U u0 u0_le u1 u1_le u2 u2_le u_sib w14
open P512S hiding APg Bd ChkL DW Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LW LW_ex LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq OO OO_sum PL PNok RCS_eq ScOK TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le TpM UU W4 W4_open W4p WL WL_eq Wd ZT base_ok cA cC cM card_wd cks_spec cksq_spec cnt count count2 countQ countT countW cov0 cov0T covZ cov_tau cross cross1 d0_step dig dig_le expand fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep full_lt gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum gl_sum gps_sum gpt_wd gr gt21 gt_eq instNonemptyWd instTape instTpM inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok leaf2 load lv m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole mean_prod mean_two midV midV_eq midX midX_eq mom mom_split mom_succ mq_eq nG nG_eq nQ nu_gpt okS okS_lv one oq_eq ot_eq own2 ownRound ownRound_self ownT own_cls own_fac own_leaf own_sum pairRound pairSum pairSum_paths pair_load pb_eq pbn pk pk_eq pk_slot pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 sbs_eq scQ scQ_ok scr sl7 sliceR_sound sp_eq step_ok sum_ind tS_eq tabC tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tsA_spec tsQ tsQ_ok ts_ok tw tw_mob tw_sum two_moments ug_eq wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zTs zTs_eq zd zd_eq zpD_eq zp_eq
open PWS
variable {I : Type} [Fintype I] [DecidableEq I]
end PWL
end
section
namespace PWP
open P512P hiding Dt1.m Num1 Num1.cG Num1.cO Num1.cV Num1.cW Num1.dO Num1.dU Num1.dV Num1.mk Num1.ok Num1.pD Num1.pH Num1.rG Num1.rO Num1.rV Num1.rW Num1.rY Num1.u1 Num1.u2 Num1.v0 Num1.v1 Num1.v2 Num1.v3 Num1.v4 Num1.w Num1.w8 Num1.yG Num1.yW Num1.yb Num1.yh
open Finset
open P512S hiding APg Bd ChkL DW F2 Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LW LW_ex LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq OO OO_sum PL PNok RCS_eq ScOK TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le TpM UU W4 W4_open W4p WL WL_eq Wd ZT base_ok cC cM card_wd cks_spec cksq_spec count count2 countQ countT countW cov0 cov0T covZ cov_tau cross cross1 d0_step dig dig_le expand fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep full_lt gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum gl_sum gps_sum gpt_wd gr gt21 gt_eq instNonemptyWd instTape instTpM inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok leaf2 load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole midV midV_eq midX midX_eq mom mom_split mom_succ mq_eq nG nG_eq nu_gpt okS okS_lv one oq_eq ot_eq own2 ownRound ownRound_self ownT own_cls own_fac own_leaf own_sum pairRound pairSum pairSum_paths pair_load pb_eq pbn pk pk_eq pk_slot pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 sbs_eq scQ scQ_ok scr sl7 sliceR_sound sp_eq step_ok sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tsA_spec tsQ tsQ_ok ts_ok tw tw_mob tw_sum two_moments ug_eq wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zTs zTs_eq zd zd_eq zpD_eq zp_eq
open PWS
noncomputable def Dt1.m (D : Dt1) (S : St) (T T8 : ℕ → ℕ → ℚ) (s H O : ℕ) : ℚ := dmV (k1Q PDW.KT) D.W D.G [F1 S, F2 S] (D.u S) [G1 S, G2 S] T (fun _ => T8) s H O
end PWP
end
section
namespace PWK
open P512K hiding K1r K1r_eq d1_ok dm_eq
open P512G hiding ch cut e8 ev g2 pk pwL sI uP
open PWG
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
open Lean in
open Lean in
noncomputable def K1r : T3 := klit% rK PDW.KT
end PWK
end
section
namespace PWK
open P512K hiding K1r K1r_eq d1_ok dm_eq
open P512S hiding APg Bd ChkL DW Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LW LW_ex LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq OO OO_sum PL PNok RCS_eq ScOK T3 TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le TpM UU W4 W4_open W4p WL WL_eq Wd ZT b16_nn base_ok cC cM card_wd cks_spec cksq_spec cm count count2 countQ countT countW cov0 cov0T covZ cov_tau cross cross1 d0_step dL dig dig_le expand fG fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep full_lt gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum get_mem gl_sum gps_sum gpt_wd gr gt21 gt_eq instNonemptyWd instTape instTpM inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok leaf2 load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole midV midV_eq midX midX_eq mom mom_split mom_succ mq_eq mrg_nn nG nG_eq nu_gpt okS okS_lv one oq_eq ot_eq own2 ownRound ownRound_self ownT own_cls own_fac own_leaf own_sum pairRound pairSum pairSum_paths pair_load pb_eq pbn pk pk_eq pk_slot pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg pv roots_le round_law rounds_ok rt run_sound sH sT_le same same1 sbs_eq scQ scQ_ok scr sl7 sliceR_sound sp_eq stD stF stM step_ok stp sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tsA_spec tsQ tsQ_ok ts_ok tw tw_mob tw_sum two_moments ug_eq w2 wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zTs zTs_eq zd zd_eq zpD_eq zp_eq
open PWS
open Finset
open PowerSeries
open P512P hiding Dt1.m Num1 Num1.cG Num1.cO Num1.cV Num1.cW Num1.dO Num1.dU Num1.dV Num1.mk Num1.ok Num1.pD Num1.pH Num1.rG Num1.rO Num1.rV Num1.rW Num1.rY Num1.u1 Num1.u2 Num1.v0 Num1.v1 Num1.v2 Num1.v3 Num1.v4 Num1.w Num1.w8 Num1.yG Num1.yW Num1.yb Num1.yh
open PWP
open P512V
open P512G hiding an_eq ch cond_ble cut e8 ev g2 pk pwL sI uP
open PWG
open scoped Nat
set_option exponentiation.threshold 100000
end PWK
end
section
namespace PWK
open P512K hiding K1r K1r_eq d1_ok dm_eq
open P512S hiding APg Bd ChkL DW Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LW LW_ex LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq OO OO_sum PL PNok RCS_eq ScOK T3 TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le TpM UU W4 W4_open W4p WL WL_eq Wd ZT b16_nn base_ok cC cM card_wd cks_spec cksq_spec cm count count2 countQ countT countW cov0 cov0T covZ cov_tau cross cross1 d0_step dL dig dig_le expand fG fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep full_lt gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum get_mem gl_sum gps_sum gpt_wd gr gt21 gt_eq instNonemptyWd instTape instTpM inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok leaf2 load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole midV midV_eq midX midX_eq mom mom_split mom_succ mq_eq mrg_nn nG nG_eq nu_gpt okS okS_lv one oq_eq ot_eq own2 ownRound ownRound_self ownT own_cls own_fac own_leaf own_sum pairRound pairSum pairSum_paths pair_load pb_eq pbn pk pk_eq pk_slot pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg pv roots_le round_law rounds_ok rt run_sound sH sT_le same same1 sbs_eq scQ scQ_ok scr sl7 sliceR_sound sp_eq stD stF stM step_ok stp sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tsA_spec tsQ tsQ_ok ts_ok tw tw_mob tw_sum two_moments ug_eq w2 wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zTs zTs_eq zd zd_eq zpD_eq zp_eq
open PWS
open Finset
open P512P hiding Dt1.m Num1 Num1.cG Num1.cO Num1.cV Num1.cW Num1.dO Num1.dU Num1.dV Num1.mk Num1.ok Num1.pD Num1.pH Num1.rG Num1.rO Num1.rV Num1.rW Num1.rY Num1.u1 Num1.u2 Num1.v0 Num1.v1 Num1.v2 Num1.v3 Num1.v4 Num1.w Num1.w8 Num1.yG Num1.yW Num1.yb Num1.yh
open PWP
open P512V
open P512G hiding an_eq ch cond_ble cut e8 ev g2 pk pwL sI uP
open PWG
set_option exponentiation.threshold 100000
end PWK
end
