import ShrincsGolfCandidate.S2795.PairLoc
import ShrincsGolfCandidate.Match.CodeWPair0
import ShrincsGolfCandidate.Match.CodeWTF
import ShrincsGolfCandidate.S2795.PairD0Prog
import ShrincsGolfCandidate.S2795.PairKSGen

/-! Inlined from `ShrincsGolfCandidate.S2795.PairKS` (entry-count cut, TOP-C). -/
section
namespace PD0
noncomputable def KS : List (List (List ℕ)) := pairKS% 28
end PD0
end

/-! # Weighted middle code: local tables as numerals (`CodeWTG.lean`). Only what depends on the code; the rest is used from `S2795`. -/
/-! ### `S2795/PairKT.lean` -/
section
namespace PDW
open PD0 hiding KS KT M2.SQ M2.TJ MM.K2g MM.TS
noncomputable def KT : List (List (List ℕ)) := pairKTW% 28
end PDW
end

/-! ### `S2795/PairKS.lean` -/
section
namespace PDW
open PD0 hiding KS KT M2.SQ M2.TJ MM.K2g MM.TS
noncomputable def KS : List (List (List ℕ)) := pairKSW% 28
end PDW
end

/-! ### `S2795/PairSQ.lean` -/
section
namespace PDW.M2
open PD0 hiding KS KT M2.SQ M2.TJ MM.K2g MM.TS
noncomputable def SQ : List (List (List ℕ)) := pairSQW% 28
noncomputable def TJ : List (List ℕ) := pairTJW% 28
end PDW.M2
end

/-! ### `S2795/PairTS.lean` -/
section
namespace PDW.MM
open PD0 hiding KS KT M2.SQ M2.TJ MM.K2g MM.TS
/-- One owner, two targets at different leaves, generated. -/
noncomputable def TS : List (List (List ℕ)) := pairTSW% 28
end PDW.MM
end

/-! ### `S2795/PairK2Tab.lean` -/
section
namespace PDW.MM
open PD0 hiding KS KT M2.SQ M2.TJ MM.K2g MM.TS
/-- Two targets with one owner at the same leaf, generated. -/
noncomputable def K2g : List (List ℕ) := pairK2W% 28
end PDW.MM
end

/-! ### `S2795/PairLoc.lean` -/
section
/-! The local tables of the middle rounds, all generated, for loads up to 28. -/
namespace PWS
open P512S hiding APg Bd ChkL DW Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LW LW_ex LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq OO OO_sum PL PNok RCS_eq ScOK TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le UU W4 W4_open W4p WL WL_eq Wd ZT base_ok cC card_wd cks_spec cksq_spec count count2 countQ countT countW cov0T covZ cov_tau cross cross1 d0_step dig dig_le expand fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep full_lt gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum gl_sum gps_sum gpt_wd gr gt21 gt_eq instNonemptyWd instTape inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok leaf2 load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole mom mom_split mom_succ mq_eq nG nG_eq nu_gpt okS okS_lv one oq_eq ot_eq own2 ownRound ownRound_self ownT own_cls own_fac own_leaf own_sum pairRound pb_eq pbn pk pk_eq pk_slot pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 sbs_eq scQ scQ_ok scr sl7 sliceR_sound sp_eq step_ok sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tsA_spec tsQ tsQ_ok ts_ok tw tw_mob tw_sum two_moments ug_eq wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zTs zTs_eq zd zd_eq zpD_eq zp_eq
open PD0 hiding KS KT M2.SQ M2.TJ MM.K2g MM.TS cnt
open PDW
/-- The kernel checks of one round at load `q`, with the generated local tables. -/
abbrev ChkL (q : ℕ) (S' S : St) (P : Par) : Prop := Chk q KT MM.TS M2.SQ M2.TJ MM.K2g S' S P
end PWS
end
