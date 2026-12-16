-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.Match.CodeWPathG
import ShrincsGolfCandidate.Match.CodeWTB
import ShrincsGolfCandidate.Match.CodeWTC
import ShrincsGolfCandidate.S2795.PairKRc
import ShrincsGolfCandidate.Match.CodeWTD
import ShrincsGolfCandidate.Match.CodeWTG
import ShrincsGolfCandidate.Match.CodeWTL
import ShrincsGolfCandidate.S2795.PairKVb

section
set_option Elab.async false

/-! The middle ranks are still uniform on 255 values. The two 512-way
heads are interpreted separately by the route-dependent path law. -/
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

/-! ### One round in numbers -/
/-- Round `r < 14` covers word `k` of a target with owner `o` and leaf `l`; `p`, `lf`, `dv`: owners, leaves, digits of the signatures. -/
def Cn (L o l : ℕ) (p lf : I → ℕ) (dv : I → ℕ → ℕ) (dk : ℕ → ℕ) : Prop :=
  (∀ d < L, (∃ i, p i = o ∧ ShrincsGolfCandidate.CodeW.agr L d l (lf i) ∧ (¬ ShrincsGolfCandidate.CodeW.agr L (d + 1) l (lf i) ∨ dk d ≤ dv i d)) ∨
    ∀ x < 2 ^ L, ShrincsGolfCandidate.CodeW.agr L d l x → ¬ ShrincsGolfCandidate.CodeW.agr L (d + 1) l x → ∃ i, (p i * 2 ^ L + lf i) % 512 = (o * 2 ^ L + x) % 512) ∧
  ((∃ i, p i = o) ∨ ∃ i, (p i * 2 ^ L + lf i) % 512 = (o * 2 ^ L + l) % 512)

theorem cn8 (p : I → ℕ) (o : ℕ) (hp : ∀ i, p i < 512) (ho : o < 512) (l : Leaf) (r : I → Leaf) (v : I → Wd) (w : Wd) (dv : I → ℕ → ℕ) (dk : ℕ → ℕ) (h1 : ∀ i (j : Fin 3), dig (v i) j = dv i j) (h2 : ∀ j : Fin 3, dig w j = dk j) :
    covZ (ownM (fun i => ownT (p i)) (ownT o)) l (fun i => r i.val) (fun i => v i.val.val) w ↔ Cn 3 o l p (fun i => (r i).val) dv dk := by
  have g : ∀ a, (ownT a).2 = (ownT o).2 ↔ a % 64 = o % 64 := fun a => by unfold ownT; simp only [Prod.mk.injEq, Fin.mk.injEq]; omega
  have op : ∀ x : Leaf, (∃ i : clG (fun i => ownT (p i)) (ownT o), r i.val = x) ↔ ∃ i, (p i * 2 ^ 3 + (r i).val) % 512 = (o * 2 ^ 3 + x.val) % 512 := fun x => by
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      have := (g _).mp (mem_filter.mp hi).2
      exact ⟨i, by dsimp only; omega⟩
    · rintro ⟨i, hi⟩
      have a := (r i).isLt; have b := x.isLt
      exact ⟨⟨i, mem_filter.mpr ⟨mem_univ _, (g _).mpr (by omega)⟩⟩, Fin.ext (by dsimp only; omega)⟩
  have ow : ∀ P : I → Prop, (∃ i : ownM (fun i => ownT (p i)) (ownT o), P i.val.val) ↔ ∃ i, p i = o ∧ P i := fun P => by
    constructor
    · rintro ⟨⟨⟨i, hi⟩, hm⟩, h⟩; exact ⟨i, (ownT_inj (hp i) ho).mp (mem_filter.mp hm).2, h⟩
    · rintro ⟨i, e, h⟩; exact ⟨⟨⟨i, mem_filter.mpr ⟨mem_univ _, by beta_reduce; rw [e]⟩⟩, mem_filter.mpr ⟨mem_univ _, by beta_reduce; rw [e]⟩⟩, h⟩
  unfold covZ Cn
  refine and_congr ⟨fun h d hd => ?_, fun h j => ?_⟩ (or_congr ?_ (op l))
  · refine (h ⟨d, hd⟩).imp (fun a => ?_) fun a x hx e1 e2 => (op ⟨x, hx⟩).mp (a ⟨x, hx⟩ e1 e2)
    obtain ⟨i, e, a1, a2⟩ := (ow fun i => agree d l (r i) ∧ (¬ agree (d + 1) l (r i) ∨ dig w ⟨d, hd⟩ ≤ dig (v i) ⟨d, hd⟩)).mp a
    refine ⟨i, e, a1, a2.imp id fun a => ?_⟩
    rwa [h1, h2] at a
  · refine (h j.val j.isLt).imp (fun a => ?_) fun a x e1 e2 => (op x).mpr (a x.val x.isLt e1 e2)
    obtain ⟨i, e, a1, a2⟩ := a
    refine (ow fun i => agree j l (r i) ∧ (¬ agree (j + 1) l (r i) ∨ dig w j ≤ dig (v i) j)).mpr ⟨i, e, a1, a2.imp id fun a => ?_⟩
    rwa [h1, h2]
  · have := ow fun _ => True
    simp only [and_true] at this
    rw [← this]
    exact ⟨fun ⟨i, hi⟩ => ⟨⟨i, hi⟩, trivial⟩, fun ⟨i, _⟩ => ⟨i.val, i.2⟩⟩
end
end PWF
end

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

/-! ### `S2795/PairLinkDef.lean` -/
section
namespace PWP
open P512P hiding Dt1.m Num1 Num1.cG Num1.cO Num1.cV Num1.cW Num1.dO Num1.dU Num1.dV Num1.mk Num1.ok Num1.pD Num1.pH Num1.rG Num1.rO Num1.rV Num1.rW Num1.rY Num1.u1 Num1.u2 Num1.v0 Num1.v1 Num1.v2 Num1.v3 Num1.v4 Num1.w Num1.w8 Num1.yG Num1.yW Num1.yb Num1.yh
open Finset
open P512S hiding APg Bd ChkL DW F2 Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LW LW_ex LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq OO OO_sum PL PNok RCS_eq ScOK TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le TpM UU W4 W4_open W4p WL WL_eq Wd ZT base_ok cC cM card_wd cks_spec cksq_spec count count2 countQ countT countW cov0 cov0T covZ cov_tau cross cross1 d0_step dig dig_le expand fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep full_lt gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum gl_sum gps_sum gpt_wd gr gt21 gt_eq instNonemptyWd instTape instTpM inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok leaf2 load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole midV midV_eq midX midX_eq mom mom_split mom_succ mq_eq nG nG_eq nu_gpt okS okS_lv one oq_eq ot_eq own2 ownRound ownRound_self ownT own_cls own_fac own_leaf own_sum pairRound pairSum pairSum_paths pair_load pb_eq pbn pk pk_eq pk_slot pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 sbs_eq scQ scQ_ok scr sl7 sliceR_sound sp_eq step_ok sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tsA_spec tsQ tsQ_ok ts_ok tw tw_mob tw_sum two_moments ug_eq wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zTs zTs_eq zd zd_eq zpD_eq zp_eq
open PWS

/-- The 15 other leaves of one group: `T` sums the 14 far leaves, `T8` is the leaf `l + 8`. -/
noncomputable def Dt1.m (D : Dt1) (S : St) (T T8 : ℕ → ℕ → ℚ) (s H O : ℕ) : ℚ := dmV (k1Q PDW.KT) D.W D.G [F1 S, F2 S] (D.u S) [G1 S, G2 S] T (fun _ => T8) s H O

end PWP
end

/-! ### `S2795/PairKLk.lean` -/
section
/-! # Local table of round 2, one leaf (`PairKLk.lean`) -/
namespace PWK
open P512K hiding K1r K1r_eq d1_ok dm_eq
open P512G hiding ch cut e8 ev g2 pk pwL sI uP
open PWG
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
open Lean in
open Lean in
noncomputable def K1r : T3 := klit% rK PDW.KT
theorem K1r_eq : rK PDW.KT = K1r := e3_eq _ _ (by decide +kernel)
end PWK
end
/-! ### `S2795/PairKRa.lean` -/
section
/-! # The steps of round 1 are right: the 15 other leaves (`PairKRa.lean`) -/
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
theorem dm_eq (D : Dt1) (S : St) (T T8 : ℕ → ℕ → ℚ) (s H O : ℕ) : PWP.Dt1.m D S T T8 s H O = sT s T (fun x z => d1V (k1Q PDW.KT) D.W D.G [F1 S, F2 S] (D.u S) s x z H O) + sT s T8 (fun x z => m81 (G1 S) x z H O) + sT s T8 (fun x z => m81 (G2 S) x z H O) := by
  unfold Dt1.m dmV sT
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun z _ => by rw [List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_nil]; ring
end PWK
end
