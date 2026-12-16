-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairTSOk
import ShrincsGolfCandidate.S2795.PairLastInv
import ShrincsGolfCandidate.Match.CodeWLocA
import ShrincsGolfCandidate.Match.CodeWLocB
import ShrincsGolfCandidate.Match.CodeWLocC
import ShrincsGolfCandidate.Match.CodeWLocD
import ShrincsGolfCandidate.Match.CodeWLocE
import ShrincsGolfCandidate.Match.CodeWLocF
/-! # Weighted middle code: laws of the local tables, chain of the middle rounds (`CodeWTL.lean`). Only what depends on the code; the rest is used from `S2795`. -/
/-! ### `S2795/PairLaws.lean` -/
section
/-! The local laws of the generated tables, and the chain of the twelve middle rounds for any load up to 28. -/
namespace PWS
open P512S hiding APg Bd ChkL DW Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LW LW_ex LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq OO OO_sum PL PNok RCS_eq ScOK TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le UU W4 W4_open W4p WL WL_eq Wd ZT base_ok cC card_wd cks_spec cksq_spec count count2 countQ countT countW cov0T covZ cov_tau cross cross1 d0_step dig dig_le expand fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep full_lt gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum gl_sum gps_sum gpt_wd gr gt21 gt_eq instNonemptyWd instTape inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok leaf2 load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole mom mom_split mom_succ mq_eq nG nG_eq nu_gpt okS okS_lv one oq_eq ot_eq own2 ownRound ownRound_self ownT own_cls own_fac own_leaf own_sum pairRound pb_eq pbn pk pk_eq pk_slot pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 sbs_eq scQ scQ_ok scr sl7 sliceR_sound sp_eq step_ok sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tsA_spec tsQ tsQ_ok ts_ok tw tw_mob tw_sum two_moments ug_eq wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zTs zTs_eq zd zd_eq zpD_eq zp_eq
open PD0 hiding KS KT M2.SQ M2.TJ MM.K2g MM.TS cnt
open PDW
theorem kd28 : KDOK 28 (kdQ KT) := kd_ok (W := 150) (by norm_num) (by norm_num) fun d hd => by
  have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases this with rfl | rfl | rfl
  exacts [kdc0, kdc1, kdc2]
theorem ks28 : KSOK 28 (kdQ KS) := ks_ok (W := 216) (by norm_num) (by norm_num) fun d hd => by
  have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases this with rfl | rfl | rfl
  exacts [ksc0, ksc1, ksc2]
theorem sq28 : SQOK 28 (kdQ KS) M2.SQ := sq_ok sqc28
theorem tj28 : TJOK 28 (tjQ M2.TJ) := tj_ok (W := 216) (by norm_num) tjc28
theorem k2g28 : K2OKm 28 (k2Q MM.K2g) := k2_ok (W := 160) (by norm_num) k2c
theorem ts28 : TSlit 28 MM.TS := ts_ok (W := 160) (by norm_num) (by norm_num) (fun a ha => by
  have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [ts0, ts1, ts2, ts3, ts4, ts5, ts6, ts7]) ts8
/-- **All local laws, for every load up to 28.** -/
theorem loc {q : ℕ} (hq : q ≤ 28) : Loc 28 q KT MM.TS M2.SQ M2.TJ MM.K2g where
  kt := ktc
  sq := sqck
  mt := mtck
  lD := fun Z _ _ M l m x y h hZ => kd28 Z M l m x y h (hZ.trans hq)
  lJ := fun Z _ _ M M' l x h hZ => tj28 Z M M' l x h (hZ.trans hq)
  lS := ⟨kdQ KS, fun Z _ _ M l m x y h hZ => ks28 Z M l m x y h (hZ.trans hq), by
    obtain ⟨w, r, h⟩ := sq28
    exact ⟨w, fun a a' c x u hs => r a a' c x u (hs.trans hq), fun a a' c x u hs => h a a' c x u (hs.trans hq)⟩⟩
  l2 := fun Z _ _ M l x hZ => k2g28 Z M l x (hZ.trans hq)
  lT := by
    obtain ⟨T, r, h⟩ := ts28
    exact ⟨T, fun Z _ _ M l m x z hl hZ => r Z M l m x z hl (hZ.trans hq), fun a b x z hs => h a b x z (hs.trans hq)⟩

variable {I : Type} [Fintype I] [DecidableEq I]
/-- Value of the pair before `n` middle rounds, and its part with `t'` different from `t` for one owner. -/
noncomputable def valP (Φ : (I → Owner) → Owner → Owner → ℚ) (Ψ : (I → Owner) → Owner → ℚ) : ℕ → ((I → Owner) → Owner → Owner → ℚ) × ((I → Owner) → Owner → ℚ)
  | 0 => (Φ, Ψ)
  | n + 1 => (pairRound (valP Φ Ψ n).1, ownRound (valP Φ Ψ n).1 (valP Φ Ψ n).2)
/-- What the middle rounds hand over at round 2: the integers `S` bound the real value of rounds 2 to 14 in all four relations. -/
def Mid2 (q : ℕ) (S : St) : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = q → InvP q KT S (I := I) (valP PWL.lastP P512L.lastO 12).1 (valP PWL.lastP P512L.lastO 12).2
/-- **The last round and the twelve middle rounds at load `q`**, from kernel checks. -/
theorem mid2 {q : ℕ} (hq : q ≤ 28) {S : ℕ → St} {P : ℕ → Par} (s : PWL.startC q (S 12) = true) (c : ∀ r < 12, ChkL q (S (r + 1)) (S r) (P r)) : Mid2 q (S 0) := fun I _ _ hI => by
  have h : ∀ n ≤ 12, InvP q KT (S (12 - n)) (I := I) (valP PWL.lastP P512L.lastO n).1 (valP PWL.lastP P512L.lastO n).2 := by
    intro n
    induction n with
    | zero => exact fun _ => PWL.start_ok le_rfl hq s KT hI
    | succ n ih =>
      intro hn
      have := c (12 - (n + 1)) (by omega)
      rw [show 12 - (n + 1) + 1 = 12 - n by omega] at this
      exact inv_step hq le_rfl (loc hq) this hI (ih (by omega))
  exact h 12 le_rfl
end PWS
end
