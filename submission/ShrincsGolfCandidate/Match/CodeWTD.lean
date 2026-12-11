import ShrincsGolfCandidate.S2795.PairLastInv
import ShrincsGolfCandidate.Match.CodeWTC
import ShrincsGolfCandidate.Match.CodeWTB
/-! # Weighted middle code: same owner, same group, the step of all relations (`CodeWTD.lean`). Only what depends on the code; the rest is used from `S2795`. -/
/-! ### `S2795/PairM2Def.lean` -/
section
/-!
# Step M2: two targets in one group with different owners, one middle round (definitions)

State: `a`, `a'` signatures with the owner of `t`, `t'`; `c` more in the group; `H` more with the same last leaf. `s = a + a' + c`.
-/
namespace PWS
open P512S hiding Bd G_eq K1OK K2OKm KDOK KSOK LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq ScOK TJOK TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau cross cross1 d0_step dig dig_le expand frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep gG gJ gU gU_dep gU_le gU_nonneg gU_sum gt_eq instNonemptyWd instTape inv_r inv_step k1_of_kd k1_sum law8 lawC_spec law_ok load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole mom mom_split mom_succ okS one ownRound ownRound_self own_leaf own_sum pairRound pb_eq pbn pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 scQ scQ_ok scr sliceR_sound step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean)
open Finset
section
attribute [local instance 10] Classical.propDecidable
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Joint law of two owners of one group at the same leaf `l`, with `x` hits at `l`. -/
def TJOK (q : ℕ) (TJ : ℕ → ℕ → ℕ → ℕ → ℚ) : Prop :=
  ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (M M' : Finset Z) (l : Leaf) (x : ℕ), Disjoint M M' → Fintype.card Z ≤ q → x ≤ Fintype.card Z →
    (umean (Z → Leaf) fun r => if (univ.filter fun i => r i = l).card = x then
      (umean (M → Wd) fun v => frZ M l r v) * (umean (M' → Wd) fun v => frZ M' l r v) else 0) ≤
      TJ M.card M'.card (Fintype.card Z - M.card - M'.card) x

/-- Second-moment law of one target: the coverage is averaged over the words, then squared. -/
def KSOK (q : ℕ) (KS : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) : Prop :=
  ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (M : Finset Z) (l m : Leaf) (x y : ℕ), l ≠ m → Fintype.card Z ≤ q → x + y ≤ Fintype.card Z →
    (umean (Z → Leaf) fun r => if (univ.filter fun i => r i = l).card = x ∧ (univ.filter fun i => r i = m).card = y then
      (umean (M → Wd) fun v => frZ M l r v) ^ 2 else 0) ≤ KS (dvl l m) M.card (Fintype.card Z - M.card) x y

end
end PWS
end

/-! ### `S2795/PairM2Step.lean` -/
section
/-! Step M2: proof. -/
namespace PWS
open P512S hiding Bd G_eq K1OK K2OKm KDOK KSOK LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq ScOK TJOK TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau cross cross1 d0_step dig dig_le expand frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep gG gJ gU gU_dep gU_le gU_nonneg gU_sum gt_eq instNonemptyWd instTape inv_r inv_step k1_of_kd k1_sum law8 lawC_spec law_ok load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole mom mom_split mom_succ okS one ownRound ownRound_self own_leaf own_sum pairRound pb_eq pbn pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 scQ scQ_ok scr sliceR_sound step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_split_finset umean_restrict_finset)
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Leaf pair `l ≠ m`, with `x` and `u` hits of the group. -/
noncomputable def gJ (p : I → Owner) (t t' : Owner) (l m : Leaf) (x u : ℕ) (r : I → Leaf) : ℚ :=
  if hc (clG p t) l r = x ∧ hc (clG p t) m r = u then pr p t l r * pr p t' m r else 0

theorem pr_KS {q : ℕ} (hI : Fintype.card I = q) {KS : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} (hS : KSOK q KS) (p : I → Owner) (t : Owner) {l m : Leaf}
    (h : l ≠ m) {x y : ℕ} (hx : x + y ≤ (clG p t).card) :
    umean (I → Leaf) (fun r => if hc (clG p t) l r = x ∧ hc (clG p t) m r = y then pr p t l r ^ 2 else 0) ≤
      KS (dvl l m) (sA p t) (sB p t) x y := by
  have c : Fintype.card (clG p t) = (clG p t).card := Fintype.card_coe _
  have := hS (clG p t) (ownM p t) l m x y h (by rw [c, ← hI]; exact card_le_univ _) (by rw [c]; exact hx)
  rw [c, card_ownM] at this
  refine le_trans (le_of_eq ?_) this
  rw [← umean_restrict_finset (clG p t) (A := Leaf)]
  refine umean_congr fun r => ?_
  rw [pr_eq, card_in (clG p t) fun i => r i = l, card_in (clG p t) fun i => r i = m]
  rfl

/-- Sum over the other leaves, then Cauchy-Schwarz over leaf and signatures together. -/
theorem roots_le {q : ℕ} (hI : Fintype.card I = q) {KS w : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} (hS : KSOK q KS) (hw : RootOK q KS w) (p : I → Owner)
    {t t' : Owner} (ht : t.2 = t'.2) {c : ℕ} (hG : (clG p t).card = sA p t + sA p t' + c) (l : Leaf) {x u : ℕ} (hx : x + u ≤ (clG p t).card) :
    ∑ m ∈ univ.erase l, umean (I → Leaf) (gJ p t t' l m x u) ≤ w (sA p t) (sA p t') c x u := by
  have eG : clG p t' = clG p t := by unfold clG; rw [ht]
  have hq : (clG p t).card ≤ q := by rw [← hI]; exact card_le_univ _
  obtain ⟨w0, w1⟩ := hw (sA p t) (sA p t') c x u (by omega) (by omega)
  have b1 : sB p t = sA p t' + c := by have := card_G p t; omega
  have b2 : sB p t' = sA p t + c := by have := card_G p t'; rw [eG] at this; omega
  let i : Leaf → (I → Leaf) → ℚ := fun m r => if hc (clG p t) l r = x ∧ hc (clG p t) m r = u then 1 else 0
  have i0 : ∀ m r, 0 ≤ i m r := fun m r => by simp only [i]; split_ifs <;> norm_num
  have P : ∑ m ∈ univ.erase l, umean (I → Leaf) (fun r => i m r * pr p t l r ^ 2) ≤ ks7 KS (sA p t) (sA p t' + c) x u := by
    unfold ks7
    rw [← leaves l fun d => KS d (sA p t) (sA p t' + c) x u]
    refine sum_le_sum fun m hm => ?_
    have := pr_KS hI hS p t (ne_of_mem_erase hm).symm hx
    rw [b1] at this
    refine le_trans (le_of_eq (umean_congr fun r => ?_)) this
    simp only [i]; split_ifs <;> simp
  have P' : ∑ m ∈ univ.erase l, umean (I → Leaf) (fun r => i m r * pr p t' m r ^ 2) ≤ ks7 KS (sA p t') (sA p t + c) u x := by
    unfold ks7
    rw [← leaves l fun d => KS d (sA p t') (sA p t + c) u x]
    refine sum_le_sum fun m hm => ?_
    have := pr_KS hI hS p t' (ne_of_mem_erase hm) (x := u) (y := x) (by rw [eG]; omega)
    rw [b2, eG, dvl_comm m l] at this
    refine le_trans (le_of_eq (umean_congr fun r => ?_)) this
    simp only [i, and_comm]; split_ifs <;> simp
  refine abs_le_of_sq_le_sq' ?_ w0 |>.2
  have N0 : (0 : ℚ) ≤ (Fintype.card (I → Leaf) : ℚ) := by positivity
  have toS : ∀ f : Leaf → (I → Leaf) → ℚ, ∑ m ∈ univ.erase l, umean (I → Leaf) (f m) =
      ∑ z ∈ univ.erase l ×ˢ (univ : Finset (I → Leaf)), f z.1 z.2 / (Fintype.card (I → Leaf) : ℚ) := fun f => by
    rw [sum_product]; exact sum_congr rfl fun m _ => by unfold umean; rw [sum_div]
  have n0 : 0 ≤ ∑ m ∈ univ.erase l, umean (I → Leaf) (fun r => i m r * pr p t' m r ^ 2) :=
    sum_nonneg fun m _ => umean_nonneg fun r => mul_nonneg (i0 m r) (sq_nonneg _)
  have n1 : 0 ≤ ∑ m ∈ univ.erase l, umean (I → Leaf) (fun r => i m r * pr p t l r ^ 2) :=
    sum_nonneg fun m _ => umean_nonneg fun r => mul_nonneg (i0 m r) (sq_nonneg _)
  refine le_trans ?_ ((mul_le_mul P P' n0 (n1.trans P)).trans w1)
  rw [toS, toS fun m r => i m r * pr p t l r ^ 2, toS fun m r => i m r * pr p t' m r ^ 2]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun z _ => div_nonneg (mul_nonneg (i0 _ _) (sq_nonneg _)) N0)
    (fun z _ => div_nonneg (mul_nonneg (i0 _ _) (sq_nonneg _)) N0) fun z _ => le_of_eq ?_
  simp only [gJ, i]; split_ifs <;> ring

theorem pr_TJ {q : ℕ} (hI : Fintype.card I = q) {TJ : ℕ → ℕ → ℕ → ℕ → ℚ} (hJ : TJOK q TJ) (p : I → Owner)
    {t t' : Owner} (ht : t.2 = t'.2) (hne : t ≠ t') (l : Leaf) {x : ℕ} (hx : x ≤ (clG p t).card) :
    umean (I → Leaf) (fun r => if hc (clG p t) l r = x then pr p t l r * pr p t' l r else 0) ≤
      TJ (sA p t) (sA p t') ((clG p t).card - sA p t - sA p t') x := by
  let M' : Finset (clG p t) := univ.filter fun i => p i.val = t'
  have c : Fintype.card (clG p t) = (clG p t).card := Fintype.card_coe _
  have dM : Disjoint (ownM p t) M' := by
    rw [disjoint_left]; intro i; simp only [ownM, M', mem_filter, mem_univ, true_and]; intro h1 h2; exact hne (h1.symm.trans h2)
  have cM : M'.card = sA p t' := by
    refine card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi; simpa [M', clA] using hi
    · intro a _ b _ h; exact Subtype.ext h
    · intro i hi
      have hi' : p i = t' := by simpa [clA] using hi
      exact ⟨⟨i, by simp [clG, hi', ht]⟩, by simpa [M'] using hi', rfl⟩
  have key := hJ (clG p t) (ownM p t) M' l x dM (by rw [c, ← hI]; exact card_le_univ _) (by rw [c]; exact hx)
  rw [c, card_ownM, cM] at key
  refine le_trans (le_of_eq ?_) key
  rw [← umean_restrict_finset (clG p t) (A := Leaf)]
  refine umean_congr fun r => ?_
  rw [pr_eq, card_in (clG p t) fun i => r i = l]
  have e : pr p t' l r = umean (M' → Wd) fun v => frZ M' l (fun i : clG p t => r i.val) v := by
    have eG : clG p t' = clG p t := by unfold clG; rw [ht]
    rw [pr_eq]
    unfold ownM
    have gen : ∀ (S : Finset I), S = clG p t → umean ((univ.filter fun i : S => p i.val = t' : Finset S) → Wd)
        (fun v => frZ (univ.filter fun i : S => p i.val = t') l (fun i : S => r i.val) v) =
        umean ((univ.filter fun i : clG p t => p i.val = t' : Finset (clG p t)) → Wd)
        (fun v => frZ (univ.filter fun i : clG p t => p i.val = t') l (fun i : clG p t => r i.val) v) := by
      rintro S rfl; rfl
    exact gen _ eG
  rw [e]
  rfl

/-- **Step M2.** Two targets with the same group and different owners, one middle round. -/
theorem m2_step {q : ℕ} (hI : Fintype.card I = q) {TJ : ℕ → ℕ → ℕ → ℕ → ℚ} {KS w : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} (hJ : TJOK q TJ) (hS : KSOK q KS)
    (hw : RootOK q KS w) {VX Y : Tab} (v0 : ∀ a b h, a + b + h ≤ q → 0 ≤ VX a b h) (hY : YOk q Y) {Φ : (I → Owner) → Owner → Owner → ℚ}
    (d : D0OK q Φ fun a b h a' b' h' _ => Y a b h * Y a' b' h') (m : MOK Φ VX) : M2OK (pairRound Φ) (m2V TJ w VX Y q) := by
  intro p t t' ht hne
  have eG : clG p t' = clG p t := by unfold clG; rw [ht]
  have eL : clL p t' = clL p t := by unfold clL; rw [ht]
  set G := clG p t with hGd
  set H := clL p t \ clG p t with hHd
  set O := (clL p t)ᶜ with hOd
  have dGH : Disjoint G H := disjoint_sdiff
  have dHO : Disjoint H O := disjoint_of_subset_left sdiff_subset disjoint_compl_right
  have dGO : Disjoint G O := disjoint_of_subset_left (clG_sub p t) disjoint_compl_right
  have dG : Disjoint G (H ∪ O) := disjoint_union_right.mpr ⟨dGH, dGO⟩
  have cH : H.card = sH p t := card_H p t
  have aa : sA p t + sA p t' ≤ G.card := by
    unfold sA
    rw [← card_union_of_disjoint]
    · exact card_le_card (union_subset (clA_sub p t) (eG ▸ clA_sub p t'))
    · rw [disjoint_left]; intro i; simp only [clA, mem_filter, mem_univ, true_and]; intro h1 h2; exact hne (h1.symm.trans h2)
  obtain ⟨c, hc'⟩ := Nat.exists_eq_add_of_le aa
  have cc : G.card - sA p t - sA p t' = c := by omega
  have cL : (clL p t).card = G.card + H.card := by rw [cH, card_L, hGd, card_G]
  have cO : O.card = q - G.card - H.card := by rw [hOd, card_compl, hI, cL, Nat.sub_sub]
  have lL : G.card + H.card + O.card = q := by have := card_le_univ (clL p t); rw [hI] at this; omega
  rw [cc]
  unfold m2V
  rw [← hc', ← cH, ← cO]
  let V : Leaf → Leaf → ℚ := fun l m => umean (I → Leaf) fun r =>
    pr p t l r * pr p t' m r * Φ (fun i => shift (p i) (r i)) (shift t l) (shift t' m)
  have e : pairRound Φ p t t' = umean Leaf fun l => ∑ m, V l m := by
    unfold pairRound
    calc _ = umean (I → Leaf) fun r => umean Leaf fun l => ∑ m : Leaf,
          pr p t l r * pr p t' m r * Φ (fun i => shift (p i) (r i)) (shift t l) (shift t' m) := umean_congr fun r => by
          rw [umean_comm]
          refine umean_congr fun l => ?_
          rw [umean_sum]
          exact sum_congr rfl fun m _ => by rw [umean_mul_right, pr_pair p hne]
      _ = _ := by
          rw [umean_comm]; exact umean_congr fun l => umean_sum _ _
  rw [e]
  refine (umean_mono fun l => ?_).trans_eq (umean_const Leaf _)
  have pp : ∀ l m r, 0 ≤ pr p t l r * pr p t' m r := fun l m r => mul_nonneg (pr_nonneg _ _ _ _) (pr_nonneg _ _ _ _)
  have prD : ∀ m, Dep G (pr p t' m) := fun m => eG ▸ pr_dep p t' m
  rw [← add_sum_erase _ _ (mem_univ l)]
  refine add_le_add ?_ ?_
  · -- same leaf
    let g : ℕ → (I → Leaf) → ℚ := fun x r => if hc G l r = x then pr p t l r * pr p t' l r else 0
    have gD : ∀ x, Dep G (g x) := fun x r r' h => by simp only [g]; rw [hc_dep G l r r' h, pr_dep p t l r r' h, prD l r r' h]
    calc V l l ≤ umean (I → Leaf) fun r => ∑ x ∈ range (G.card + 1), g x r * VX x (hc H l r) (hc O l r) := by
          refine umean_mono fun r => ?_
          have es : shift t' l = shift t l := by unfold shift; rw [ht]
          have := m (fun i => shift (p i) (r i)) (shift t l)
          obtain ⟨a1, a2, a3, _⟩ := state p t l r
          rw [a1, a2, a3] at this
          rw [es, sum_eq_single (hc G l r)]
          · simp only [g, if_true]; exact mul_le_mul_of_nonneg_left this (pp l l r)
          · intro x _ h; simp [g, h.symm]
          · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_of_le (hc_le G l r))) h
      _ = ∑ x ∈ range (G.card + 1), umean (I → Leaf) (g x) * barK 1 VX x H.card O.card := by
          rw [umean_sum]
          refine sum_congr rfl fun x _ => ?_
          rw [barK_one, ← mean_hc2 dHO l]
          exact indep (gD x) (fun r r' h => by
            show VX x _ _ = VX x _ _
            rw [hc_dep H l r r' fun i hi => h i (mem_union_left _ hi), hc_dep O l r r' fun i hi => h i (mem_union_right _ hi)]) dG
      _ ≤ _ := by
          refine sum_le_sum fun x hx => ?_
          have hx' := mem_range.mp hx
          have := pr_TJ hI hJ p ht hne l (x := x) (by rw [← hGd]; omega)
          rw [← hGd, cc] at this
          refine mul_le_mul_of_nonneg_right this ?_
          rw [barK_one]
          exact mb_nonneg fun j hj k hk => v0 _ _ _ (by omega)
  · -- different leaves
    let B : ℕ → ℚ := fun x => barK 1 Y x H.card O.card
    have B0 : ∀ x ≤ G.card, 0 ≤ B x := fun x hx => by
      simp only [B]; rw [barK_one]; exact mb_nonneg fun j hj k hk => hY.nn _ _ _ (by omega)
    have gD : ∀ m x u, Dep G (gJ p t t' l m x u) := fun m x u r r' h => by
      unfold gJ; rw [hc_dep (clG p t) l r r' h, hc_dep (clG p t) m r r' h, pr_dep p t l r r' h, prD m r r' h]
    have g0 : ∀ m x u r, 0 ≤ gJ p t t' l m x u r := fun m x u r => by unfold gJ; have := pp l m r; split_ifs <;> simp [this]
    have one : ∀ m ∈ univ.erase l, V l m ≤ ∑ x ∈ range (G.card + 1), ∑ u ∈ range (G.card - x + 1),
        umean (I → Leaf) (gJ p t t' l m x u) * (B x * B u) := fun m hm => by
      have hlm : l ≠ m := (ne_of_mem_erase hm).symm
      calc V l m ≤ umean (I → Leaf) fun r => ∑ x ∈ range (G.card + 1), ∑ u ∈ range (G.card - x + 1), gJ p t t' l m x u r *
            (ext2 Y x H.card O.card (hc H l r) (hc O l r) * ext2 Y u H.card O.card (hc H m r) (hc O m r)) := by
            refine umean_mono fun r => ?_
            have := d (fun i => shift (p i) (r i)) (shift t l) (shift t' m) hlm
            obtain ⟨a1, a2, a3, _⟩ := state p t l r
            obtain ⟨b1, b2, b3, _⟩ := state p t' m r
            rw [eG, eL] at b2; rw [eG] at b1; rw [eL] at b3
            simp only [a1, a2, a3, b1, b2, b3] at this
            have h2 := hc_two G hlm r
            rw [sum_eq_single (hc G l r), sum_eq_single (hc G m r)]
            · simp only [gJ, ext2, ← hGd, and_self, if_true]
              rw [min_eq_left (hc_le H l r), min_eq_left (hc_le O l r), min_eq_left (hc_le H m r), min_eq_left (hc_le O m r)]
              exact mul_le_mul_of_nonneg_left this (pp l m r)
            · intro u _ h; simp [gJ, ← hGd, h.symm]
            · intro h; exact absurd (mem_range.mpr (by omega)) h
            · intro x _ h; exact sum_eq_zero fun u _ => by simp [gJ, ← hGd, h.symm]
            · intro h; exact absurd (mem_range.mpr (by omega)) h
        _ ≤ _ := by
            rw [umean_sum]
            refine sum_le_sum fun x hx => ?_
            rw [umean_sum]
            refine sum_le_sum fun u hu => ?_
            have hx' := mem_range.mp hx
            have hu' := mem_range.mp hu
            rw [indep (gD m x u) (T := H ∪ O) (g := fun r => ext2 Y x H.card O.card (hc H l r) (hc O l r) * ext2 Y u H.card O.card (hc H m r) (hc O m r))
              (fun r r' h => by
                have h1 : ∀ i ∈ H, r i = r' i := fun i hi => h i (mem_union_left _ hi)
                have h2 : ∀ i ∈ O, r i = r' i := fun i hi => h i (mem_union_right _ hi)
                simp only [hc_dep H l r r' h1, hc_dep O l r r' h2, hc_dep H m r r' h1, hc_dep O m r r' h2]) dG]
            refine mul_le_mul_of_nonneg_left ?_ (umean_nonneg (g0 m x u))
            obtain ⟨_, x2, x3⟩ := ext2_mono hY (x := x) (H := H.card) (O := O.card) (by omega)
            obtain ⟨_, y2, y3⟩ := ext2_mono hY (x := u) (H := H.card) (O := O.card) (by omega)
            have := neg2 dHO hlm x2 x3 y2 y3
            rw [mb_ext2, mb_ext2] at this
            exact this
    refine (sum_le_sum one).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun x hx => ?_
    rw [sum_comm]
    refine sum_le_sum fun u hu => ?_
    have hx' := mem_range.mp hx
    have hu' := mem_range.mp hu
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (roots_le hI hS hw p ht hc' l (by rw [← hGd]; omega)) (mul_nonneg (B0 x (by omega)) (B0 u (by omega)))

end PWS
end

/-! ### `S2795/PairM2Sound.lean` -/
section
/-! Soundness of the kernel program `m2R` of step M2. -/
set_option exponentiation.threshold 4000
set_option linter.unusedVariables false
namespace PWS
open P512S hiding Bd G_eq K1OK K2OKm KDOK KSOK LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq ScOK TJOK TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau cross cross1 d0_step dig dig_le expand frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep gG gJ gU gU_dep gU_le gU_nonneg gU_sum gt_eq instNonemptyWd instTape inv_r inv_step k1_of_kd k1_sum law8 lawC_spec law_ok load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole mom mom_split mom_succ okS one ownRound ownRound_self own_leaf own_sum pairRound pb_eq pbn pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 scQ scQ_ok scr sliceR_sound step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq
open PD0
open PDW
open P512
open PW
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_lt pack_mul pack_sum pack_add)
open ShrincsGolfCandidate.M167_2832.SplitFast (nth nth_eq nth_map mp mp_eq cond_ble forceL_eq sum_range_map)
open Finset

/-- **The kernel program of step M2 is sound.** Open: the laws of the local literals (`TJOK`, `KSOK`, `SQOK`) and the bounds after the round. -/
theorem m2R_sound {Q q : ℕ} (hQ : q ≤ Q) (hq : q ≤ 28) {TJ : List (List ℕ)} {SQ Y V : List (List (List ℕ))} (hC : SQchk Q TJ SQ = true)
    {KS : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} (lJ : TJOK q (tjQ TJ)) (lS : KSOK q KS) (lR : SQOK q KS SQ)
    {R pe np : List ℕ} {E : List (List ℕ)} {t eY eV g eE e2 e1 : ℕ} (hc : m2C q R pe np Y V = true) (hf : fitC q g R pe E e2 e1 = true) (ht : t ≤ 60)
    (te : 2 * eY = t + eV) (ee : 40 + 2 * eY = eE + 20 + g + 30) (run : m2R q (binL q) TJ SQ R pe np (Nat.pow 2 t) Y V = true)
    {I : Type} [Fintype I] [DecidableEq I] (hI : Fintype.card I = q) {Φ : (I → Owner) → Owner → Owner → ℚ}
    (d : D0OK q Φ fun a b h a' b' h' _ => tabQ Y eY a b h * tabQ Y eY a' b' h') (m : MOK Φ (tabQ V eV)) :
    M2OK (pairRound Φ) (m2E E eE e2 e1) := by
  obtain ⟨w, hw, hl⟩ := lR
  have mY : monC q Y = true := (cond_tt (cond_tt (cond_tt (cond_tt (cond_tt hc).2).2).2).2).1
  intro p u u' h1 h2
  have eG : clG p u' = clG p u := by unfold clG; rw [h1]
  have aa : sA p u + sA p u' ≤ (clG p u).card := by
    unfold sA
    rw [← card_union_of_disjoint]
    · exact card_le_card (union_subset (clA_sub p u) (eG ▸ clA_sub p u'))
    · rw [disjoint_left]; intro i; simp only [clA, mem_filter, mem_univ, true_and]; intro h3 h4; exact h2 (h3.symm.trans h4)
  have L := card_L p u
  have G := card_G p u
  have LU := card_le_univ (clL p u)
  rw [hI] at LU
  have hs : sA p u + sA p u' + ((clG p u).card - sA p u - sA p u') + sH p u ≤ q := by omega
  exact (m2_step hI lJ lS hw (fun _ _ _ _ => tabN_nn _ _ _ _ _) (monC_ok mY eY) d m p u u' h1 h2).trans
    ((m2R_val hQ hq hC hc ht te run hw hl hs).trans (fitC_ok hf ee hs))
end PWS
end

/-! ### `S2795/PairM1Step.lean` -/
section
/-! Step M1: proof. -/
namespace PWS
open P512S hiding Bd G_eq K1OK K2OKm KDOK KSOK LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq ScOK TJOK TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau cross cross1 d0_step dig dig_le expand frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep gG gJ gU gU_dep gU_le gU_nonneg gU_sum gt_eq instNonemptyWd instTape inv_r inv_step k1_of_kd k1_sum law8 lawC_spec law_ok load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole mom mom_split mom_succ okS one ownRound ownRound_self own_leaf own_sum pairRound pb_eq pbn pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 scQ scQ_ok scr sliceR_sound step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm)
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

theorem gU_sum (p : I → Owner) (t : Owner) (l m : Leaf) (κ : ℚ) (F : ℕ → ℚ) (r : I → Leaf) :
    pr p t l r * κ ^ hc (clG p t) m r * F (hc (clG p t) l r) = ∑ x ∈ range ((clG p t).card + 1), gU p t l m κ x r * F x := by
  rw [sum_eq_single (hc (clG p t) l r)]
  · simp [gU]
  · intro x _ h; simp [gU, h.symm]
  · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_of_le (hc_le _ l r))) h

/-- **Different next leaves**, one pair. -/
theorem cross1 {q : ℕ} (hI : Fintype.card I = q) {KD : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} (hD : KDOK q KD) (p : I → Owner) {t t' : Owner}
    (ht : t.2.2 = t'.2.2) (hg : t.2 ≠ t'.2) {l m : Leaf} (h : l ≠ m) {κ : ℚ} {Y : Tab} (T : YClo q κ Y) :
    umean (I → Leaf) (fun r => pr p t l r * pr p t' m r *
      (Y (hc (clG p t) l r) (hc (clL p t \ clG p t) l r) (hc (clL p t)ᶜ l r) *
        Y (hc (clG p t') m r) (hc (clL p t' \ clG p t') m r) (hc (clL p t')ᶜ m r))) ≤
      alM KD κ Y q (dvl l m) (sA p t) (sB p t) (clH p t t').card * alM KD κ Y q (dvl l m) (sA p t') (sB p t') (clH p t t').card := by
  have k0 : 0 ≤ κ := zero_le_one.trans T.k1
  -- one side
  let Z : Owner → Owner → ℕ → Leaf → (I → Leaf) → ℚ := fun t t' x l r =>
    ext2 Y x (clH p t t').card ((clL p t)ᶜ ∪ clG p t').card (hc (clH p t t') l r) (hc (clL p t)ᶜ l r)
  have dOG : ∀ t t' : Owner, t.2.2 = t'.2.2 → Disjoint (clL p t)ᶜ (clG p t') := fun t t' ht => by
    rw [disjoint_left]; intro i hi h2; exact (mem_compl.mp hi) (clL_eq p ht ▸ clG_sub p t' h2)
  have sz : ∀ t t' : Owner, t.2.2 = t'.2.2 → t.2 ≠ t'.2 → ((clL p t)ᶜ ∪ clG p t').card = q - sA p t - sB p t - (clH p t t').card ∧
      (clG p t).card + (clH p t t').card + ((clL p t)ᶜ ∪ clG p t').card ≤ q := fun t t' ht hg => by
    have a1 := card4 p ht hg
    have a2 := card_G p t
    have a3 : (clL p t).card ≤ q := hI ▸ card_le_univ _
    rw [card_union_of_disjoint (dOG t t' ht), card_compl, hI]
    omega
  have side : ∀ t t' : Owner, t.2.2 = t'.2.2 → t.2 ≠ t'.2 → ∀ (l : Leaf) (r : I → Leaf),
      0 ≤ Y (hc (clG p t) l r) (hc (clL p t \ clG p t) l r) (hc (clL p t)ᶜ l r) ∧
      Y (hc (clG p t) l r) (hc (clL p t \ clG p t) l r) (hc (clL p t)ᶜ l r) ≤ κ ^ hc (clG p t') l r * Z t t' (hc (clG p t) l r) l r := fun t t' ht hg l r => by
    have b1 := hc_le (clG p t) l r
    have b2 := hc_le (clG p t') l r
    have b3 := hc_le (clH p t t') l r
    have b4 := hc_le (clL p t)ᶜ l r
    have b5 : (clL p t)ᶜ.card = q - (clL p t).card := by rw [card_compl, hI]
    have b6 := card4 p ht hg
    have b7 : (clL p t).card ≤ q := hI ▸ card_le_univ _
    have b8 : (clL p t)ᶜ.card ≤ ((clL p t)ᶜ ∪ clG p t').card := card_le_card subset_union_left
    rw [rest_eq p ht hg, hc_union (dGH1 p t t'), add_comm (hc (clG p t') l r)]
    refine ⟨T.nn _ _ _ (by omega), ?_⟩
    simp only [Z, ext2]
    rw [min_eq_left b3, min_eq_left (b4.trans b8)]
    exact clo_add T _ (by omega)
  have Zm : ∀ t t' : Owner, t.2.2 = t'.2.2 → t.2 ≠ t'.2 → ∀ x ≤ (clG p t).card,
      (∀ k, Monotone fun j => ext2 Y x (clH p t t').card ((clL p t)ᶜ ∪ clG p t').card j k) ∧
      (∀ j, Monotone (ext2 Y x (clH p t t').card ((clL p t)ᶜ ∪ clG p t').card j)) ∧
      (∀ j k, 0 ≤ ext2 Y x (clH p t t').card ((clL p t)ᶜ ∪ clG p t').card j k) := fun t t' ht hg x hx => by
    obtain ⟨z0, z1, z2⟩ := ext2_mono T.toYOk (x := x) (H := (clH p t t').card) (O := ((clL p t)ᶜ ∪ clG p t').card) (by have := (sz t t' ht hg).2; omega)
    exact ⟨z1, z2, z0⟩
  let M : Owner → Owner → ℕ → ℚ := fun t t' x =>
    mb (ext2 Y x (clH p t t').card ((clL p t)ᶜ ∪ clG p t').card) (clH p t t').card (clL p t)ᶜ.card
  have M0 : ∀ t t' : Owner, t.2.2 = t'.2.2 → t.2 ≠ t'.2 → ∀ x ≤ (clG p t).card, 0 ≤ M t t' x := fun t t' ht hg x hx =>
    mb_nonneg fun j _ k _ => (Zm t t' ht hg x hx).2.2 j k
  have fin : ∀ t t' : Owner, t.2.2 = t'.2.2 → t.2 ≠ t'.2 → ∀ {l m : Leaf}, l ≠ m →
      ∑ x ∈ range ((clG p t).card + 1), umean (I → Leaf) (gU p t l m κ x) * M t t' x ≤
        alM KD κ Y q (dvl l m) (sA p t) (sB p t) (clH p t t').card := fun t t' ht hg l m h => by
    unfold alM
    rw [card_G]
    refine sum_le_sum fun x hx => ?_
    have hx' := mem_range.mp hx
    have hx2 : x ≤ (clG p t).card := by rw [card_G]; omega
    have u := gU_le hI hD p t h k0 hx2
    refine mul_le_mul u ?_ (M0 t t' ht hg x hx2) ((umean_nonneg fun r => gU_nonneg p t l m k0 x r).trans u)
    refine (mb_mono (subset_union_left (s₂ := clG p t')) (Zm t t' ht hg x hx2).2.1 _).trans_eq ?_
    rw [mb_ext2, (sz t t' ht hg).1]
  have f1 := fin t t' ht hg h
  have f2 := fin t' t ht.symm hg.symm h.symm
  rw [dvl_comm m l, clH_comm p ht] at f2
  have n2 : 0 ≤ ∑ x ∈ range ((clG p t').card + 1), umean (I → Leaf) (gU p t' m l κ x) * M t' t x := sum_nonneg fun x hx =>
    mul_nonneg (umean_nonneg fun r => gU_nonneg p t' m l k0 x r) (M0 t' t ht.symm hg.symm x (Nat.lt_succ_iff.mp (mem_range.mp hx)))
  have n1 : 0 ≤ ∑ x ∈ range ((clG p t).card + 1), umean (I → Leaf) (gU p t l m κ x) * M t t' x := sum_nonneg fun x hx =>
    mul_nonneg (umean_nonneg fun r => gU_nonneg p t l m k0 x r) (M0 t t' ht hg x (Nat.lt_succ_iff.mp (mem_range.mp hx)))
  refine le_trans ?_ (mul_le_mul f1 f2 n2 (n1.trans f1))
  calc _ ≤ umean (I → Leaf) (fun r => ∑ x ∈ range ((clG p t).card + 1), ∑ y ∈ range ((clG p t').card + 1),
          gU p t l m κ x r * gU p t' m l κ y r * (Z t t' x l r * Z t' t y m r)) := umean_mono fun r => by
        obtain ⟨p1, u1⟩ := side t t' ht hg l r
        obtain ⟨p2, u2⟩ := side t' t ht.symm hg.symm m r
        have := mul_le_mul_of_nonneg_left (mul_le_mul u1 u2 p2 (p1.trans u1)) (mul_nonneg (pr_nonneg p t l r) (pr_nonneg p t' m r))
        refine this.trans (le_of_eq ?_)
        have s1 := gU_sum p t l m κ (fun x => Z t t' x l r) r
        have s2 := gU_sum p t' m l κ (fun x => Z t' t x m r) r
        calc _ = (pr p t l r * κ ^ hc (clG p t) m r * Z t t' (hc (clG p t) l r) l r) *
              (pr p t' m r * κ ^ hc (clG p t') l r * Z t' t (hc (clG p t') m r) m r) := by ring
          _ = _ := by
              rw [s1, s2, sum_mul_sum]
              exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    _ = ∑ x ∈ range ((clG p t).card + 1), ∑ y ∈ range ((clG p t').card + 1), umean (I → Leaf) (fun r =>
          gU p t l m κ x r * gU p t' m l κ y r * (Z t t' x l r * Z t' t y m r)) := by
        rw [umean_sum]; exact sum_congr rfl fun x _ => umean_sum _ _
    _ ≤ _ := by
        rw [sum_mul_sum]
        refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
        have hx' := Nat.lt_succ_iff.mp (mem_range.mp hx)
        have hy' := Nat.lt_succ_iff.mp (mem_range.mp hy)
        have eO : (clL p t')ᶜ = (clL p t)ᶜ := by rw [clL_eq p ht]
        have D3 : Dep (clH p t t' ∪ (clL p t)ᶜ) fun r => Z t t' x l r * Z t' t y m r := fun r r' e => by
          have h1 : ∀ i ∈ clH p t t', r i = r' i := fun i hi => e i (mem_union_left _ hi)
          have h2 : ∀ i ∈ (clL p t)ᶜ, r i = r' i := fun i hi => e i (mem_union_right _ hi)
          simp only [Z, clH_comm p ht, eO]
          rw [hc_dep _ l r r' h1, hc_dep _ l r r' h2, hc_dep _ m r r' h1, hc_dep _ m r r' h2]
        rw [indep ((gU_dep p t l m κ x).mul (gU_dep p t' m l κ y)) D3 (dGO p ht), indep (gU_dep _ _ _ _ _ _) (gU_dep _ _ _ _ _ _) (dG1 p hg)]
        have g0 := mul_nonneg (umean_nonneg fun r => gU_nonneg p t l m k0 x r) (umean_nonneg fun r => gU_nonneg p t' m l k0 y r)
        obtain ⟨x1, x2, _⟩ := Zm t t' ht hg x hx'
        obtain ⟨y1, y2, _⟩ := Zm t' t ht.symm hg.symm y hy'
        have N := neg2 (dHO1 p t t') h x1 x2 y1 y2
        have N' : umean (I → Leaf) (fun r => Z t t' x l r * Z t' t y m r) ≤ M t t' x * M t' t y := by
          simp only [Z, M, clH_comm p ht, eO] at N ⊢; exact N
        refine (mul_le_mul_of_nonneg_left N' g0).trans_eq (by ring)

/-- **Same next leaf.** -/
theorem same1 {q : ℕ} (hI : Fintype.card I = q) {K1 : ℕ → ℕ → ℕ → ℚ} (h1 : K1OK q K1) (p : I → Owner) {t t' : Owner}
    (ht : t.2.2 = t'.2.2) (hg : t.2 ≠ t'.2) (l : Leaf) {E0 : ℕ → ℕ → ℚ} {e2 e1 : ℚ} (E00 : ∀ x y, x + y ≤ q → 0 ≤ E0 x y) (e20 : 0 ≤ e2) (e10 : 0 ≤ e1) :
    umean (I → Leaf) (fun r => pr p t l r * pr p t' l r * (E0 (hc (clG p t) l r) (hc (clG p t') l r) *
      e2 ^ hc (clH p t t') l r * e1 ^ hc (clL p t)ᶜ l r)) ≤
      mgM K1 E0 (sA p t) (sB p t) (sA p t') (sB p t') * ((7 + e2) / 8) ^ (clH p t t').card * ((7 + e1) / 8) ^ (clL p t)ᶜ.card := by
  set H := clH p t t'
  set O := (clL p t)ᶜ
  let g : Owner → ℕ → (I → Leaf) → ℚ := fun t X r => if hc (clG p t) l r = X then pr p t l r else 0
  have gD : ∀ t X, Dep (clG p t) (g t X) := fun t X r r' h => by simp only [g]; rw [hc_dep _ l r r' h, pr_dep p t l r r' h]
  have g0 : ∀ t X r, 0 ≤ g t X r := fun t X r => by simp only [g]; have := pr_nonneg p t l r; split_ifs <;> simp [this]
  let w : ℚ → Finset I → (I → Leaf) → ℚ := fun e S r => e ^ hc S l r
  have wD : ∀ e S, Dep S (w e S) := fun e S r r' h => by simp only [w]; rw [hc_dep _ l r r' h]
  have wM : ∀ e S, umean (I → Leaf) (w e S) = ((7 + e) / 8) ^ S.card := fun e S => by
    have := mean_pow S l e 1
    simpa [w] using this
  have key : ∀ r, pr p t l r * pr p t' l r * (E0 (hc (clG p t) l r) (hc (clG p t') l r) * e2 ^ hc H l r * e1 ^ hc O l r) =
      ∑ X ∈ range ((clG p t).card + 1), ∑ Y ∈ range ((clG p t').card + 1), E0 X Y * (g t X r * g t' Y r * (w e2 H r * w e1 O r)) := fun r => by
    rw [sum_eq_single (hc (clG p t) l r), sum_eq_single (hc (clG p t') l r)]
    · simp only [g, w, if_true]; ring
    · intro Y _ hY; simp [g, hY.symm]
    · intro hn; exact absurd (mem_range.mpr (Nat.lt_succ_of_le (hc_le _ l r))) hn
    · intro X _ hX; simp [g, hX.symm]
    · intro hn; exact absurd (mem_range.mpr (Nat.lt_succ_of_le (hc_le _ l r))) hn
  have c4 := card4 p ht hg
  have cq : (clL p t).card ≤ q := hI ▸ card_le_univ _
  rw [umean_congr key, umean_sum]
  unfold mgM
  rw [← card_G, ← card_G, sum_mul, sum_mul]
  refine sum_le_sum fun X hX => ?_
  rw [umean_sum, sum_mul, sum_mul]
  refine sum_le_sum fun Y hY => ?_
  have hX' := mem_range.mp hX
  have hY' := mem_range.mp hY
  rw [umean_mul_left, indep ((gD t X).mul (gD t' Y)) ((wD e2 H).mul (wD e1 O)) (dGO p ht), indep (gD t X) (gD t' Y) (dG1 p hg),
    indep (wD e2 H) (wD e1 O) (dHO1 p t t'), wM, wM]
  have k1 := pr_K1 hI h1 p t l (x := X) (by omega)
  have k2 := pr_K1 hI h1 p t' l (x := Y) (by omega)
  have kk := mul_le_mul k1 k2 (umean_nonneg (g0 t' Y)) ((umean_nonneg (g0 t X)).trans k1)
  have e := E00 X Y (by omega)
  calc _ = umean (I → Leaf) (g t X) * umean (I → Leaf) (g t' Y) * (E0 X Y * ((7 + e2) / 8) ^ H.card * ((7 + e1) / 8) ^ O.card) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right kk (by positivity)
    _ = _ := by ring

/-- **Step M1 before the fit.** Two targets with the same last leaf and different groups, one middle round. -/
theorem m1_val {q : ℕ} (hI : Fintype.card I = q) {K1 : ℕ → ℕ → ℕ → ℚ} {KD : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} (h1 : K1OK q K1) (hD : KDOK q KD)
    {κ : ℚ} {Y N : Tab} (hY : YClo q κ Y) (hN : NextM KD q κ Y N)
    {E0 : ℕ → ℕ → ℚ} {e2 e1 : ℚ} (E00 : ∀ x y, x + y ≤ q → 0 ≤ E0 x y) (e20 : 0 ≤ e2) (e10 : 0 ≤ e1) {Φ : (I → Owner) → Owner → Owner → ℚ}
    (d : D0OK q Φ fun a b h a' b' h' _ => Y a b h * Y a' b' h') (m : M2OK Φ fun a a' c H => E0 a a' * e2 ^ c * e1 ^ H) :
    M1OK q (pairRound Φ) (m1V K1 E0 e2 e1 N) := by
  intro p t t' ht hg
  have hne : t ≠ t' := fun h => hg (by rw [h])
  have c4 := card4 p ht hg
  have cq : (clL p t).card ≤ q := hI ▸ card_le_univ _
  have cH : (clL p t).card - (clG p t).card - (clG p t').card = (clH p t t').card := by omega
  have cO : q - (clL p t).card = (clL p t)ᶜ.card := by rw [card_compl, hI]
  rw [cH, cO]
  let V : Leaf → Leaf → ℚ := fun l m => umean (I → Leaf) fun r =>
    pr p t l r * pr p t' m r * Φ (fun i => shift (p i) (r i)) (shift t l) (shift t' m)
  have e : pairRound Φ p t t' = umean Leaf fun l => ∑ m, V l m := by
    unfold pairRound
    calc _ = umean (I → Leaf) fun r => umean Leaf fun l => ∑ m : Leaf,
          pr p t l r * pr p t' m r * Φ (fun i => shift (p i) (r i)) (shift t l) (shift t' m) := umean_congr fun r => by
          rw [umean_comm]
          refine umean_congr fun l => ?_
          rw [umean_sum]
          exact sum_congr rfl fun m _ => by rw [umean_mul_right, pr_pair p hne]
      _ = _ := by
          rw [umean_comm]; exact umean_congr fun l => umean_sum _ _
  rw [e]
  refine (umean_mono fun l => ?_).trans_eq (umean_const Leaf _)
  have pp : ∀ l m r, 0 ≤ pr p t l r * pr p t' m r := fun l m r => mul_nonneg (pr_nonneg _ _ _ _) (pr_nonneg _ _ _ _)
  rw [← add_sum_erase _ _ (mem_univ l)]
  unfold m1V
  refine add_le_add ?_ ?_
  · refine le_trans (umean_mono fun r => ?_) (same1 hI h1 p ht hg l E00 e20 e10)
    have s1 : (shift t l).2 = (shift t' l).2 := by unfold shift; rw [ht]
    have s2 : shift t l ≠ shift t' l := fun h => by
      have h1 : (shift t l).1 = (shift t' l).1 := by rw [h]
      exact hg (Prod.ext h1 ht)
    have := m (fun i => shift (p i) (r i)) (shift t l) (shift t' l) s1 s2
    obtain ⟨a1, a2, a3, _⟩ := state p t l r
    obtain ⟨b1, _, _, _⟩ := state p t' l r
    have hG := card_G (fun i => shift (p i) (r i)) (shift t l)
    rw [a1, a2, rest_eq p ht hg, hc_union (dGH1 p t t')] at hG
    rw [hG, a1, b1, a3, show hc (clG p t) l r + (hc (clG p t') l r + hc (clH p t t') l r) - hc (clG p t) l r - hc (clG p t') l r = hc (clH p t t') l r by omega] at this
    exact mul_le_mul_of_nonneg_left this (pp l l r)
  · have Dm : ∀ m ∈ univ.erase l, V l m ≤ alM KD κ Y q (dvl l m) (sA p t) (sB p t) (clH p t t').card *
        alM KD κ Y q (dvl l m) (sA p t') (sB p t') (clH p t t').card := fun m hm => by
      have hlm : l ≠ m := (ne_of_mem_erase hm).symm
      refine le_trans (umean_mono fun r => ?_) (cross1 hI hD p ht hg hlm hY)
      have := d (fun i => shift (p i) (r i)) (shift t l) (shift t' m) hlm
      obtain ⟨a1, a2, a3, _⟩ := state p t l r
      obtain ⟨b1, b2, b3, _⟩ := state p t' m r
      simp only [a1, a2, a3, b1, b2, b3] at this
      exact mul_le_mul_of_nonneg_left this (pp l m r)
    refine (sum_le_sum Dm).trans ?_
    rw [leaves l fun d => alM KD κ Y q d (sA p t) (sB p t) (clH p t t').card * alM KD κ Y q d (sA p t') (sB p t') (clH p t t').card]
    have g1 := card_G p t
    have g2 := card_G p t'
    obtain ⟨w0, w⟩ := hN (sA p t) (sB p t) (clH p t t').card (by omega)
    obtain ⟨w0', w'⟩ := hN (sA p t') (sB p t') (clH p t t').card (by omega)
    exact cs3 w0 w0' w w'

/-- **Step M1.** The value is at most the sum of the two families `f` (same next leaf) and `g` (different next leaves). -/
theorem m1_step {q : ℕ} (hI : Fintype.card I = q) {K1 : ℕ → ℕ → ℕ → ℚ} {KD : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} (h1 : K1OK q K1) (hD : KDOK q KD)
    (k0 : ∀ a b x, 0 ≤ K1 a b x) {κ : ℚ} {Y N : Tab} (hY : YClo q κ Y) (hN : NextM KD q κ Y N)
    {E0 : ℕ → ℕ → ℚ} {e2 e1 : ℚ} (E00 : ∀ x y, x + y ≤ q → 0 ≤ E0 x y) (e20 : 0 ≤ e2) (e10 : 0 ≤ e1)
    {f g : Fam} {u : ℕ → ℚ} {γ : ℚ} (hf : FitS q K1 E0 e2 e1 f) (hg : FitD q N u γ g) {Φ : (I → Owner) → Owner → Owner → ℚ}
    (d : D0OK q Φ fun a b h a' b' h' _ => Y a b h * Y a' b' h') (m : M2OK Φ fun a a' c H => E0 a a' * e2 ^ c * e1 ^ H) :
    M1OK q (pairRound Φ) (m1B [f, g]) := by
  intro p t t' ht hgt
  refine (m1_val hI h1 hD hY hN E00 e20 e10 d m p t t' ht hgt).trans ?_
  have c4 := card4 p ht hgt
  have cq : (clL p t).card ≤ q := hI ▸ card_le_univ _
  have g1 := card_G p t
  have g2 := card_G p t'
  have cH : (clL p t).card - (clG p t).card - (clG p t').card = (clH p t t').card := by omega
  rw [cH]
  generalize q - (clL p t).card = C
  have q1 : sA p t + sB p t + (clH p t t').card ≤ q := by omega
  have q2 : sA p t' + sB p t' + (clH p t t').card ≤ q := by omega
  have q3 : sA p t + sB p t + (sA p t' + sB p t') ≤ q := by omega
  generalize (clH p t t').card = H at *
  generalize sA p t = a at *
  generalize sB p t = b at *
  generalize sA p t' = a' at *
  generalize sB p t' = b' at *
  simp only [m1V, m1B, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  refine add_le_add ?_ ?_
  · have m0 : 0 ≤ mgM K1 E0 a b a' b' := sum_nonneg fun x hx => sum_nonneg fun y hy => by
      rw [mem_range] at hx hy
      exact mul_nonneg (mul_nonneg (k0 _ _ _) (k0 _ _ _)) (E00 x y (by omega))
    have F := hf.fit a b a' b' q3
    have p1 := pow_le_pow_left₀ (by positivity) hf.h1 H
    have p0 := pow_le_pow_left₀ (by positivity) hf.h0 C
    have z1 : 0 ≤ ((7 + e2) / 8) ^ H := by positivity
    have z0 : 0 ≤ ((7 + e1) / 8) ^ C := by positivity
    exact mul_le_mul (mul_le_mul F p1 z1 (m0.trans F)) p0 z0 (mul_nonneg (m0.trans F) (z1.trans p1))
  · have F1 := hg.fit a b H q1
    have F2 := hg.fit a' b' H q2
    have n2 := (hN a' b' H q2).1
    have n1 := (hN a b H q1).1
    have be0 := hg.be0
    have y0 := hg.y0
    have u1 := hg.g0 a
    have u2 := hg.g0 a'
    have E := hg.E a a' (by omega)
    have p1 := pow_le_pow_left₀ (by positivity) hg.h1 H
    have p0 := one_le_pow₀ (n := C) hg.h0
    calc _ ≤ (u a * g.be ^ b * γ ^ H) * (u a' * g.be ^ b' * γ ^ H) := mul_le_mul F1 F2 n2 (n1.trans F1)
      _ = u a * u a' * g.be ^ (b + b') * (γ ^ 2) ^ H * 1 := by rw [← pow_mul, two_mul, pow_add, pow_add]; ring
      _ ≤ _ := by
        have uu := mul_nonneg u1 u2
        have e0 := uu.trans E
        have y2 : 0 ≤ (γ ^ 2) ^ H := by positivity
        have b2 : 0 ≤ g.be ^ (b + b') := by positivity
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right E b2) p1 y2 (mul_nonneg e0 b2)) p0 zero_le_one
          (mul_nonneg (mul_nonneg e0 b2) (y2.trans p1))
end PWS
end

/-! ### `S2795/PairM1Sound.lean` -/
section
/-! Soundness of the kernel program of step M1. -/
set_option exponentiation.threshold 4000
set_option linter.unusedVariables false
namespace PWS
open P512S hiding Bd G_eq K1OK K2OKm KDOK KSOK LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq ScOK TJOK TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau cross cross1 d0_step dig dig_le expand frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep gG gJ gU gU_dep gU_le gU_nonneg gU_sum gt_eq instNonemptyWd instTape inv_r inv_step k1_of_kd k1_sum law8 lawC_spec law_ok load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole mom mom_split mom_succ okS one ownRound ownRound_self own_leaf own_sum pairRound pb_eq pbn pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 scQ scQ_ok scr sliceR_sound step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq
open PD0
open PDW
open P512
open PW
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_lt pack_mul pack_sum)
open ShrincsGolfCandidate.M167_2832.SplitFast (nth nth_eq nth_map mp mp_eq cond_ble forceL_eq sum_range_map)
open Finset

/-! ### Same next leaf -/

/-! ### Different next leaves -/

/-! ### Tables -/

/-- **The kernel program of step M1 is sound**, for loads up to 28. Open: the law of the local literal `KT` and the two bounds after the round
(`Y Y'` from step D0, `m2E` from step M2). The result is the bound M1 that step D0 uses. -/
theorem m1R_sound {Q q : ℕ} (hQ : q ≤ Q) (hq : q ≤ 28) {KT : List (List (List ℕ))} (hK : KTchk Q KT = true) (law : KDOK q (kdQ KT))
    {E : List (List ℕ)} {Y Yc : List (List (List ℕ))} {f g : FamL} {p v K t w ga tE t1 u e2 e1 eE eY eN gf gg : ℕ}
    (cS : shpC q Yc = true) (cM : monC q Yc = true) (cC : cloC q K Yc = true) (cY : domC q Y Yc = true) (cP : prdC q g = true) (cK : cstC K e2 e1 ga f g = true)
    (rS : m1S q tE t1 u KT E f = true) (rD : m1D q p v K t w ga KT Yc g ≠ 0)
    (su : 2 * gf + 40 + t1 + tE = 148 + eE + u) (sN : eN + t + v = eY + 33 + p) (sw : eN + w = gg + 80)
    {I : Type} [Fintype I] [DecidableEq I] (hI : Fintype.card I = q) {Φ : (I → Owner) → Owner → Owner → ℚ}
    (d : D0OK q Φ fun a b h a' b' h' _ => tabQ Y eY a b h * tabQ Y eY a' b' h') (m : M2OK Φ (m2E E eE e2 e1)) :
    M1OK q (pairRound Φ) (m1B [famQ f gf, famQ g gg]) := by
  unfold m1D at rD
  simp only [fn3_eq, fn2_eq] at rD
  obtain ⟨V, e, hN⟩ := nextM_ok hQ hq hK (shp_rep cS) rD
  rw [e] at rD
  obtain ⟨hG, -⟩ := cond_ne rD
  obtain ⟨k1, cK⟩ := cond_tt cK
  obtain ⟨k2, cK⟩ := cond_tt cK
  obtain ⟨k3, cK⟩ := cond_tt cK
  obtain ⟨k4, k5⟩ := cond_tt cK
  have k2' : ((458752 : ℕ) + e2 : ℚ) ≤ 8 * f.e1 := by exact_mod_cast Nat.le_of_ble_eq_true k2
  have k3' : ((458752 : ℕ) + e1 : ℚ) ≤ 8 * f.e0 := by exact_mod_cast Nat.le_of_ble_eq_true k3
  have k4' : (ga * ga : ℚ) ≤ 65536 * g.e1 := by exact_mod_cast Nat.le_of_ble_eq_true k4
  have k5' : (65536 : ℚ) ≤ g.e0 := by exact_mod_cast Nat.le_of_ble_eq_true k5
  push_cast at k2' k3'
  rw [famQ_eq, famQ_eq]
  have fS : FitS q (k1N KT) (fun x y => ((nth 0 (nth [] E x) y : ℕ) : ℚ) * 1048577 / 2 ^ (eE + 20)) ((e2 : ℚ) / 2 ^ 16) ((e1 : ℚ) / 2 ^ 16) (famN f gf) := by
    refine ⟨fun a b a' b' hs => m1S_ok hQ hq hK rS su hs, ?_, ?_⟩
    · change _ ≤ (f.e1 : ℚ) / 2 ^ 16; rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
    · change _ ≤ (f.e0 : ℚ) / 2 ^ 16; rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
  have fD : FitD q (tabN V eN) (gN g gg) ((ga : ℚ) / 2 ^ 16) (famN g gg) := by
    refine ⟨fun a b x hs => fitG_ok hG sw hs, fun a a' hs => ?_, fun a => ?_, ?_, ?_, ?_, ?_⟩
    · have h1 := Nat.le_of_ble_eq_true (allL_ok (allL_ok cP a (List.mem_range.mpr (Nat.lt_succ_of_le (by omega)))) a'
        (List.mem_range.mpr (Nat.lt_succ_of_le (show a' ≤ q - a by omega))))
      have h2 : ((nth 0 g.g a : ℕ) : ℚ) * (nth 0 g.g a' : ℕ) ≤ (nth 0 (nth [] g.E a) a' : ℕ) := by exact_mod_cast h1
      change _ ≤ ((nth 0 (nth [] g.E a) a' : ℕ) : ℚ) / 2 ^ (2 * gg)
      unfold gN
      rw [div_mul_div_comm, ← pow_add, ← two_mul]
      exact div_le_div_of_nonneg_right h2 (by positivity)
    · unfold gN; positivity
    · change 0 ≤ (g.be : ℚ) / 2 ^ 16; positivity
    · positivity
    · change _ ≤ (g.e1 : ℚ) / 2 ^ 16; rw [div_pow, div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
    · change _ ≤ (g.e0 : ℚ) / 2 ^ 16; rw [le_div_iff₀ (by norm_num)]; linarith
  have d' : D0OK q Φ fun a b h a' b' h' _ => tabN Yc eY a b h * tabN Yc eY a' b' h' := fun p t t' ht => by
    have lq : ∀ t, sA p t + sB p t + sH p t ≤ q := fun t => by rw [← card_L, ← hI]; exact card_le_univ _
    exact (d p t t' ht).trans (mul_le_mul (domC_ok cY eY (lq t)) (domC_ok cY eY (lq t')) (tabN_nn _ _ _ _ _) (tabN_nn _ _ _ _ _))
  have yc := cloC_ok cC cM (Nat.le_of_ble_eq_true k1) eY
  have n1 := hN eY eN sN
  have l1 : K1OK q (k1N KT) := k1_of_kd law
  have l2 : KDOK q (kdN KT) := law
  have E00 : ∀ x y, x + y ≤ q → 0 ≤ (fun x y => ((nth 0 (nth [] E x) y : ℕ) : ℚ) * 1048577 / 2 ^ (eE + 20)) x y := fun x y _ => by positivity
  exact m1_step hI l1 l2 (k1N_nn KT) yc n1 E00 (by positivity) (by positivity) fS fD d' m
end PWS
end

/-! ### `S2795/PairMDef.lean` -/
section
/-!
# Step M: two targets with the same owner, one middle round (definitions)

State: `a` signatures with the owner, `b` more in the group, `h` more with the same last leaf; `s = a + b`, `O = q - s - h`.
-/
namespace PWS
open P512S hiding Bd G_eq K1OK K2OKm KDOK KSOK LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq ScOK TJOK TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau cross cross1 d0_step dig dig_le expand frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep gG gJ gU gU_dep gU_le gU_nonneg gU_sum gt_eq instNonemptyWd instTape inv_r inv_step k1_of_kd k1_sum law8 lawC_spec law_ok load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole mom mom_split mom_succ okS one ownRound ownRound_self own_leaf own_sum pairRound pb_eq pbn pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 scQ scQ_ok scr sliceR_sound step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean)
open Finset
section
attribute [local instance 10] Classical.propDecidable
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Law of two targets with one owner at the same leaf `l` (two target words, the same signature words), `x` hits at `l`. -/
def K2OKm (q : ℕ) (K2 : ℕ → ℕ → ℕ → ℚ) : Prop :=
  ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : Leaf) (x : ℕ), Fintype.card Z ≤ q → x ≤ Fintype.card Z →
    (umean (Z → Leaf) fun r => umean (M → Wd) fun v => if (univ.filter fun i => r i = l).card = x then frZ M l r v * frZ M l r v else 0) ≤
      K2 M.card (Fintype.card Z - M.card) x

/-- Law of two targets with one owner at different leaves `l`, `m`, with `x` hits at `l` and `z` hits at `m`. -/
def TSOK (q : ℕ) (TS : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) : Prop :=
  ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (M : Finset Z) (l m : Leaf) (x z : ℕ), l ≠ m → Fintype.card Z ≤ q → x + z ≤ Fintype.card Z →
    (umean (Z → Leaf) fun r => umean (M → Wd) fun v =>
      if (univ.filter fun i => r i = l).card = x ∧ (univ.filter fun i => r i = m).card = z then frZ M l r v * frZ M m r v else 0) ≤
      TS (dvl l m) M.card (Fintype.card Z - M.card) x z

/-- One middle round for two targets with the same owner `t`. `Φ` is the value of the later rounds after different leaves, `Ψ` after the same leaf.
Whole value: `Ψ p t = Φ p t t`. Part with `t'` different from `t`: `Ψ` counts only the later paths of `t'` that differ from those of `t`. -/
noncomputable def ownRound (Φ : (I → Owner) → Owner → Owner → ℚ) (Ψ : (I → Owner) → Owner → ℚ) (p : I → Owner) (t : Owner) : ℚ :=
  umean (I → Leaf) fun r => umean (I → Wd) fun v => umean Leaf fun l => ∑ m : Leaf, frc p t l r v * frc p t m r v *
    if m = l then Ψ (fun i => shift (p i) (r i)) (shift t l) else Φ (fun i => shift (p i) (r i)) (shift t l) (shift t m)

end
end PWS
end

/-! ### `S2795/PairMStep.lean` -/
section
/-! Step M: proof. -/
namespace PWS
open P512S hiding Bd G_eq K1OK K2OKm KDOK KSOK LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq ScOK TJOK TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau cross cross1 d0_step dig dig_le expand frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep gG gJ gU gU_dep gU_le gU_nonneg gU_sum gt_eq instNonemptyWd instTape inv_r inv_step k1_of_kd k1_sum law8 lawC_spec law_ok load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole mom mom_split mom_succ okS one ownRound ownRound_self own_leaf own_sum pairRound pb_eq pbn pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 scQ scQ_ok scr sliceR_sound step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_split_finset umean_restrict_finset)
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

/-! ### Exact law of the hits at two leaves -/

/-! ### Coverage of two targets with one owner -/
/-- Mean over the signature words. -/
noncomputable def pr2M (p : I → Owner) (t : Owner) (l m : Leaf) (r : I → Leaf) : ℚ := umean (I → Wd) fun v => frc p t l r v * frc p t m r v

theorem pr2M_nonneg (p : I → Owner) (t : Owner) (l m : Leaf) (r : I → Leaf) : 0 ≤ pr2M p t l m r :=
  umean_nonneg fun _ => mul_nonneg (frZ_nonneg _ _ _ _) (frZ_nonneg _ _ _ _)

theorem pr2M_eq (p : I → Owner) (t : Owner) (l m : Leaf) (r : I → Leaf) : pr2M p t l m r =
    umean (ownM p t → Wd) fun v => frZ (ownM p t) l (fun i => r i.val) v * frZ (ownM p t) m (fun i => r i.val) v := by
  unfold pr2M frc
  rw [← umean_restrict_finset (ownM p t) (A := Wd), ← umean_restrict_finset (clG p t) (A := Wd)]

theorem pr2M_dep (p : I → Owner) (t : Owner) (l m : Leaf) : Dep (clG p t) (pr2M p t l m) := fun r r' h => by
  have : (fun i : clG p t => r i.val) = fun i => r' i.val := funext fun i => h i.val i.2
  rw [pr2M_eq, pr2M_eq, this]

theorem pr2_K2 {q : ℕ} (hI : Fintype.card I = q) {K2 : ℕ → ℕ → ℕ → ℚ} (h2 : K2OKm q K2) (p : I → Owner) (t : Owner) (l : Leaf) {x : ℕ}
    (hx : x ≤ (clG p t).card) :
    umean (I → Leaf) (fun r => if hc (clG p t) l r = x then pr2M p t l l r else 0) ≤ K2 (sA p t) (sB p t) x := by
  have c : Fintype.card (clG p t) = (clG p t).card := Fintype.card_coe _
  have := h2 (clG p t) (ownM p t) l x (by rw [c, ← hI]; exact card_le_univ _) (by rw [c]; exact hx)
  rw [c, card_ownM] at this
  refine le_trans (le_of_eq ?_) this
  rw [← umean_restrict_finset (clG p t) (A := Leaf)]
  refine umean_congr fun r => ?_
  rw [pr2M_eq, card_in (clG p t) fun i => r i = l]
  change (if ((clG p t).filter fun i => r i = l).card = x then _ else _) = _
  split_ifs
  · rfl
  · rw [umean_const]

theorem pr2_TS {q : ℕ} (hI : Fintype.card I = q) {TS : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} (hS : TSOK q TS) (p : I → Owner) (t : Owner) {l m : Leaf}
    (h : l ≠ m) {x z : ℕ} (hx : x + z ≤ (clG p t).card) :
    umean (I → Leaf) (fun r => if hc (clG p t) l r = x ∧ hc (clG p t) m r = z then pr2M p t l m r else 0) ≤
      TS (dvl l m) (sA p t) (sB p t) x z := by
  have c : Fintype.card (clG p t) = (clG p t).card := Fintype.card_coe _
  have := hS (clG p t) (ownM p t) l m x z h (by rw [c, ← hI]; exact card_le_univ _) (by rw [c]; exact hx)
  rw [c, card_ownM] at this
  refine le_trans (le_of_eq ?_) this
  rw [← umean_restrict_finset (clG p t) (A := Leaf)]
  refine umean_congr fun r => ?_
  rw [pr2M_eq, card_in (clG p t) fun i => r i = l, card_in (clG p t) fun i => r i = m]
  change (if ((clG p t).filter fun i => r i = l).card = x ∧ ((clG p t).filter fun i => r i = m).card = z then _ else _) = _
  split_ifs
  · rfl
  · rw [umean_const]

/-! ### Value after different leaves -/

/-- **Step M.** Two targets with the same owner, one middle round; `V` bounds the value `Ψ` after the same next leaf. -/
theorem m_step {q : ℕ} (hI : Fintype.card I = q) {K2 : ℕ → ℕ → ℕ → ℚ} {TS : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} {K1 : ℕ → ℕ → ℕ → ℚ} (h2 : K2OKm q K2)
    (hS : TSOK q TS) (k0 : ∀ a b x, 0 ≤ K1 a b x) {V : Tab} (v0 : ∀ a b h, a + b + h ≤ q → 0 ≤ V a b h) {Ws : List Tab} {fs : List Fam}
    (hW : ∀ W ∈ Ws, YOk q W) (hf : ∀ f ∈ fs, f.Ok q) {Φ : (I → Owner) → Owner → Owner → ℚ} {Ψ : (I → Owner) → Owner → ℚ}
    (d : D0OK q Φ (d0B K1 Ws fs)) (m : OwnOK Ψ V) : OwnOK (ownRound Φ Ψ) (mV K2 TS K1 Ws fs V q) := by
  intro p t
  set G := clG p t with hGd
  set H := clL p t \ clG p t with hHd
  set O := (clL p t)ᶜ with hOd
  have dGH : Disjoint G H := disjoint_sdiff
  have dHO : Disjoint H O := disjoint_of_subset_left sdiff_subset disjoint_compl_right
  have dGO : Disjoint G O := disjoint_of_subset_left (clG_sub p t) disjoint_compl_right
  have dG : Disjoint G (H ∪ O) := disjoint_union_right.mpr ⟨dGH, dGO⟩
  have cH : H.card = sH p t := card_H p t
  have cG : G.card = sA p t + sB p t := card_G p t
  have cL : (clL p t).card = G.card + H.card := by rw [cH, card_L, cG]
  have cO : O.card = q - sA p t - sB p t - sH p t := by rw [hOd, card_compl, hI, cL, cG, cH]; omega
  have lL : G.card + H.card + O.card = q := by have := card_le_univ (clL p t); rw [hI] at this; omega
  have hcL : ∀ (l : Leaf) (r : I → Leaf), hc univ l r = hc G l r + hc H l r + hc O l r := fun l r => by
    rw [← hc_L, ← hc_union disjoint_compl_right, union_compl]
  let N : (I → Leaf) → Leaf → Leaf → ℚ := fun r l m => if m = l then Ψ (fun i => shift (p i) (r i)) (shift t l) else
    Φ (fun i => shift (p i) (r i)) (shift t l) (shift t m)
  let U : Leaf → Leaf → ℚ := fun l m => umean (I → Leaf) fun r => pr2M p t l m r * N r l m
  have e : ownRound Φ Ψ p t = umean Leaf fun l => ∑ m, U l m := by
    unfold ownRound
    calc _ = umean (I → Leaf) fun r => umean Leaf fun l => ∑ m : Leaf, pr2M p t l m r * N r l m := umean_congr fun r => by
          rw [umean_comm]
          refine umean_congr fun l => ?_
          rw [umean_sum]
          exact sum_congr rfl fun m _ => by rw [umean_mul_right]; rfl
      _ = _ := by
          rw [umean_comm]; exact umean_congr fun l => umean_sum _ _
  rw [e]
  refine (umean_mono fun l => ?_).trans_eq (umean_const Leaf _)
  unfold mV
  rw [← cG, ← cO, ← cH, ← add_sum_erase _ _ (mem_univ l)]
  refine add_le_add ?_ ?_
  · -- same leaf
    let g : ℕ → (I → Leaf) → ℚ := fun x r => if hc G l r = x then pr2M p t l l r else 0
    have gD : ∀ x, Dep G (g x) := fun x r r' h => by simp only [g]; rw [hc_dep G l r r' h, pr2M_dep p t l l r r' h]
    calc U l l ≤ umean (I → Leaf) fun r => ∑ x ∈ range (G.card + 1), g x r * V x (hc H l r) (hc O l r) := by
          refine umean_mono fun r => ?_
          have := m (fun i => shift (p i) (r i)) (shift t l)
          obtain ⟨a1, a2, a3, _⟩ := state p t l r
          rw [a1, a2, a3] at this
          rw [sum_eq_single (hc G l r)]
          · simp only [g, N, if_true]; exact mul_le_mul_of_nonneg_left this (pr2M_nonneg _ _ _ _ _)
          · intro x _ h; simp [g, h.symm]
          · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_of_le (hc_le G l r))) h
      _ = ∑ x ∈ range (G.card + 1), umean (I → Leaf) (g x) * barK 1 V x H.card O.card := by
          rw [umean_sum]
          refine sum_congr rfl fun x _ => ?_
          rw [barK_one, ← mean_hc2 dHO l]
          exact indep (gD x) (fun r r' h => by
            show V x _ _ = V x _ _
            rw [hc_dep H l r r' fun i hi => h i (mem_union_left _ hi), hc_dep O l r r' fun i hi => h i (mem_union_right _ hi)]) dG
      _ ≤ _ := by
          refine sum_le_sum fun x hx => ?_
          have hx' := mem_range.mp hx
          refine mul_le_mul_of_nonneg_right (pr2_K2 hI h2 p t l (x := x) (by rw [← hGd]; omega)) ?_
          rw [barK_one]
          exact mb_nonneg fun j hj k hk => v0 _ _ _ (by omega)
  · -- different leaves
    let g : Leaf → ℕ → ℕ → (I → Leaf) → ℚ := fun m x z r => if hc G l r = x ∧ hc G m r = z then pr2M p t l m r else 0
    have gD : ∀ m x z, Dep G (g m x z) := fun m x z r r' h => by
      simp only [g]; rw [hc_dep G l r r' h, hc_dep G m r r' h, pr2M_dep p t l m r r' h]
    have g0 : ∀ m x z r, 0 ≤ g m x z r := fun m x z r => by simp only [g]; have := pr2M_nonneg p t l m r; split_ifs <;> simp [this]
    let B : ℕ → ℕ → Leaf → (I → Leaf) → ℚ := fun x z m r => d0B K1 Ws fs x (hc H l r) (hc O l r) z (hc H m r) (hc O m r)
      (G.card - x - z + (H.card - hc H l r - hc H m r) + (O.card - hc O l r - hc O m r))
    have one : ∀ m ∈ univ.erase l, U l m ≤ ∑ x ∈ range (G.card + 1), ∑ z ∈ range (G.card - x + 1),
        TS (dvl l m) (sA p t) (sB p t) x z * mD K1 Ws fs G.card x z H.card O.card := fun m hm => by
      have hlm : l ≠ m := (ne_of_mem_erase hm).symm
      calc U l m ≤ umean (I → Leaf) fun r => ∑ x ∈ range (G.card + 1), ∑ z ∈ range (G.card - x + 1), g m x z r * B x z m r := by
            refine umean_mono fun r => ?_
            have := d (fun i => shift (p i) (r i)) (shift t l) (shift t m) hlm
            obtain ⟨a1, a2, a3, a4⟩ := state p t l r
            obtain ⟨b1, b2, b3, b4⟩ := state p t m r
            have h2 := hc_two G hlm r
            have h3 := hc_two H hlm r
            have h4 := hc_two O hlm r
            have eC : q - hc univ l r - hc univ m r = G.card - hc G l r - hc G m r + (H.card - hc H l r - hc H m r) +
                (O.card - hc O l r - hc O m r) := by rw [hcL, hcL]; omega
            rw [a1, a2, a3, a4, b1, b2, b3, b4, eC] at this
            rw [sum_eq_single (hc G l r), sum_eq_single (hc G m r)]
            · simp only [g, N, and_self, if_true, if_neg hlm.symm]
              exact mul_le_mul_of_nonneg_left this (pr2M_nonneg _ _ _ _ _)
            · intro u _ h; simp [g, h.symm]
            · intro h; exact absurd (mem_range.mpr (by omega)) h
            · intro x _ h; exact sum_eq_zero fun u _ => by simp [g, h.symm]
            · intro h; exact absurd (mem_range.mpr (by omega)) h
        _ ≤ _ := by
            rw [umean_sum]
            refine sum_le_sum fun x hx => ?_
            rw [umean_sum]
            refine sum_le_sum fun z hz => ?_
            rw [mem_range] at hx hz
            rw [indep (gD m x z) (T := H ∪ O) (g := B x z m)
              (fun r r' h => by
                have h1 : ∀ i ∈ H, r i = r' i := fun i hi => h i (mem_union_left _ hi)
                have h2 : ∀ i ∈ O, r i = r' i := fun i hi => h i (mem_union_right _ hi)
                simp only [B, hc_dep H l r r' h1, hc_dep O l r r' h2, hc_dep H m r r' h1, hc_dep O m r r' h2]) dG]
            exact (mul_le_mul_of_nonneg_left (diff_mean K1 hW dHO hlm (by omega) (by omega)) (umean_nonneg (g0 m x z))).trans
              (mul_le_mul_of_nonneg_right (pr2_TS hI hS p t hlm (by rw [← hGd]; omega)) (mD_nonneg k0 hW hf (by omega) (by omega)))
    refine (sum_le_sum one).trans (le_of_eq ?_)
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [← sum_mul, leaves l fun d => TS d (sA p t) (sB p t) x z]
    rfl

theorem ownRound_self (Φ : (I → Owner) → Owner → Owner → ℚ) (p : I → Owner) (t : Owner) :
    ownRound Φ (fun p t => Φ p t t) p t = pairRound Φ p t t := by
  unfold ownRound pairRound
  refine umean_congr fun r => umean_congr fun v => umean_congr fun l => sum_congr rfl fun m _ => ?_
  by_cases h : m = l
  · subst h; rw [if_pos rfl]
  · rw [if_neg h]

/-- **Step M, whole value `VX`**, in the form that step M2 uses. -/
theorem m_step_whole {q : ℕ} (hI : Fintype.card I = q) {K2 : ℕ → ℕ → ℕ → ℚ} {TS : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} {K1 : ℕ → ℕ → ℕ → ℚ} (h2 : K2OKm q K2)
    (hS : TSOK q TS) (k0 : ∀ a b x, 0 ≤ K1 a b x) {VX : Tab} (v0 : ∀ a b h, a + b + h ≤ q → 0 ≤ VX a b h) {Ws : List Tab} {fs : List Fam}
    (hW : ∀ W ∈ Ws, YOk q W) (hf : ∀ f ∈ fs, f.Ok q) {Φ : (I → Owner) → Owner → Owner → ℚ}
    (d : D0OK q Φ (d0B K1 Ws fs)) (m : MOK Φ VX) : MOK (pairRound Φ) (mV K2 TS K1 Ws fs VX q) := fun p t => by
  rw [← ownRound_self]
  exact m_step hI h2 hS k0 v0 hW hf d (Ψ := fun p t => Φ p t t) m p t
end PWS
end

/-! ### `S2795/PairMFin.lean` -/
section
/-! Soundness of the kernel program of step M: values, same leaf, one whole round. -/
set_option exponentiation.threshold 4000
set_option linter.unusedVariables false
namespace PWS
open P512S hiding Bd G_eq K1OK K2OKm KDOK KSOK LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq ScOK TJOK TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau cross cross1 d0_step dig dig_le expand frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep gG gJ gU gU_dep gU_le gU_nonneg gU_sum gt_eq instNonemptyWd instTape inv_r inv_step k1_of_kd k1_sum law8 lawC_spec law_ok load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole mom mom_split mom_succ okS one ownRound ownRound_self own_leaf own_sum pairRound pb_eq pbn pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 scQ scQ_ok scr sliceR_sound step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq
open PD0
open PDW
open P512
open PW
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_lt pack_mul pack_sum pack_add pack_succ pack_congr)
open ShrincsGolfCandidate.M167_2832.SplitFast (nth nth_eq nth_map mp mp_eq cond_ble forceL_eq)
open Finset

/-! ### Laws of the literals -/
/-- `TS[s][x][z - x]` bounds the two-leaf law, summed over the seven other leaves, for `(x, z)` and `(z, x)` together (once if `x = z`). -/
def TSlit (q : ℕ) (L : List (List (List ℕ))) : Prop := ∃ TS, TSOK q TS ∧ ∀ a b x z, a + b ≤ q → x ≤ z → x + z ≤ a + b →
  ks7 TS a b x z + (if x < z then ks7 TS a b z x else 0) ≤ (tss L (a + b) x (z - x) (min (a + b) 8 - min a 8) : ℕ) / 2 ^ 40

/-! ### Different leaves -/

/-! ### Same leaf, next table -/

/-! ### One whole round -/

/-- **The kernel program of step M is sound** for every load `q ≤ 28`. Open: the laws of the local literals and the bounds after the round. -/
theorem mR_sound {Q q : ℕ} (hQ : q ≤ Q) (hq : q ≤ 28) {KT TS : List (List (List ℕ))} {K2 : List (List ℕ)} (hK : KTchk Q KT = true) (hC : mtC Q K2 TS = true)
    (l2 : K2OKm q (k2Q K2)) (lS : TSlit q TS) {z : MSc} {cV tV cO tO : ℕ} {f1 f2 : FamL} (p1 : 0 < f1.e0) (p2 : 0 < f2.e0) {W X V O : List (List (List ℕ))}
    {k : List (List (List ℕ)) → List (List (List ℕ)) → ℕ} {T eW eX g1 g2 eV eO eV' eO' : ℕ} (tA : T = 2 * eW + z.A) (tB : T = 2 * eX + z.B)
    (t1 : T + z.d1 = 48 + 2 * g1 + z.c1) (t2 : T + z.d2 = 48 + 2 * g2 + z.c2) (t3 : T = eV + cV) (t4 : T = eO + cO) (t5 : 40 + T = eV' + tV) (t6 : 40 + T = eO' + tO)
    (run : mR q z cV tV cO tO KT TS K2 f1 f2 W X V O k ≠ 0) : ∃ V' O', mR q z cV tV cO tO KT TS K2 f1 f2 W X V O k = k V' O' ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = q → ∀ Φ : (I → Owner) → Owner → Owner → ℚ,
        D0OK q Φ (d0B (k1Q KT) [tabQ W eW, tabQ X eX] [famQ f1 g1, famQ f2 g2]) →
        (MOK Φ (tabQ V eV) → MOK (pairRound Φ) (tabQ V' eV')) ∧ ∀ Ψ, OwnOK Ψ (tabQ O eO) → OwnOK (ownRound Φ Ψ) (tabQ O' eO') := by
  obtain ⟨TS', hS, hL⟩ := lS
  unfold mR at run ⊢
  simp only [fn2_eq, fn3_eq] at run ⊢
  obtain ⟨c1, run⟩ := cond_ne run
  rw [cond_tr _ _ c1]
  obtain ⟨hl, run⟩ := cond_ne run
  rw [cond_tr _ _ hl]
  obtain ⟨s1, c1⟩ := cond_tt c1
  obtain ⟨s2, c1⟩ := cond_tt c1
  obtain ⟨mW, mX⟩ := cond_tt c1
  have R : ∀ U ∈ [W, X, V, O], Rep q U (at3 U) := fun U hU => shp_rep (allL_ok s1 U hU)
  have B : ∀ U ∈ [W, X, V, O], ∀ c b h, c ≤ 8 → c + b + h ≤ q → at3 U c b h < 2 ^ 64 := fun U hU c b h _ _ => bigC_ok (allL_ok s2 U hU) c b h
  have rW := R W (by simp); have rX := R X (by simp); have rV := R V (by simp); have rO := R O (by simp)
  obtain ⟨e1, lt⟩ := mDD_ok hQ hq hC rW rX (B W (by simp)) (B X (by simp)) run
  rw [e1] at run ⊢
  obtain ⟨V', e2, rV'⟩ := mVV_ok hQ hq hC lt rV (B V (by simp)) run
  rw [e2] at run ⊢
  obtain ⟨O', e3, rO'⟩ := mVV_ok hQ hq hC lt rO (B O (by simp)) run
  rw [e3]
  refine ⟨V', O', rfl, fun {I} _ _ hI Φ d => ?_⟩
  have k0 := k1N_nn KT
  have o1 := famN_ok q g1 p1
  have o2 := famN_ok q g2 p2
  have d' := d0_sym (K1 := k1N KT) k0 o1 o2 d
  have hWs : ∀ F ∈ [tabN W eW, tabN X eX], YOk q F := fun F hF => by
    rcases List.mem_cons.mp hF with rfl | hF
    · exact monC_ok mW eW
    · rw [List.mem_singleton.mp hF]; exact monC_ok mX eX
  have hfs : ∀ f ∈ [symF (famN f1 g1), symF (famN f2 g2)], f.Ok q := fun f hf => by
    rcases List.mem_cons.mp hf with rfl | hf
    · exact symF_ok o1
    · rw [List.mem_singleton.mp hf]; exact symF_ok o2
  have lq : ∀ (p : I → Owner) t, sA p t + sB p t + sH p t ≤ q := fun p t => by rw [← card_L, ← hI]; exact card_le_univ _
  have val := fun (a b h : ℕ) (hs : a + b + h ≤ q) => diff_val (f1 := f1) (f2 := f2) hQ hq hK hl hL rW rX tA tB t1 t2 hs
  exact ⟨fun m p t => (m_step_whole hI l2 hS k0 (fun _ _ _ _ => tabN_nn _ _ _ _ _) hWs hfs d' m p t).trans (m_val rV rV' t3 t5 (lq p t) (val _ _ _ (lq p t))),
    fun Ψ m p t => (m_step hI l2 hS k0 (fun _ _ _ _ => tabN_nn _ _ _ _ _) hWs hfs d' m p t).trans (m_val rO rO' t4 t6 (lq p t) (val _ _ _ (lq p t)))⟩
end PWS
end

/-! ### `S2795/PairChain.lean` -/
section
/-!
# Chaining the four steps of one middle round (`Chain.lean`)

`St` holds the integer tables after some round. `InvP` says that they bound all four relations at once. `Chk` lists the kernel checks of one round, and
`inv_step` turns the bounds after the round into the bounds before it. Nothing about the closures of the new tables is assumed: each new table only has to be
at least what the program computed, and the next round checks its own side conditions (increasing, closed, small) on the stored integers.
-/
set_option exponentiation.threshold 4000
namespace PWS
open P512S hiding Bd G_eq K1OK K2OKm KDOK KSOK LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq ScOK TJOK TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau cross cross1 d0_step dig dig_le expand frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep gG gJ gU gU_dep gU_le gU_nonneg gU_sum gt_eq instNonemptyWd instTape inv_r inv_step k1_of_kd k1_sum law8 lawC_spec law_ok load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole mom mom_split mom_succ okS one ownRound ownRound_self own_leaf own_sum pairRound pb_eq pbn pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 scQ scQ_ok scr sliceR_sound step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq
open PD0
open PDW
open P512
open PW
open ShrincsGolfCandidate.M167_2832.SplitFast (nth)
open Finset

/-- The local literals, their static checks and their laws at load `q`. -/
structure Loc (Q q : ℕ) (KT TS SQ : T3) (TJ K2 : List (List ℕ)) : Prop where
  kt : KTchk Q KT = true
  sq : SQchk Q TJ SQ = true
  mt : mtC Q K2 TS = true
  lD : KDOK q (kdQ KT)
  lJ : TJOK q (tjQ TJ)
  lS : ∃ KS, KSOK q KS ∧ SQOK q KS SQ
  l2 : K2OKm q (k2Q K2)
  lT : TSlit q TS

variable {I : Type} [Fintype I] [DecidableEq I]

/-- **One round of the whole certificate**: bounds after the round and the checks give the bounds before it, over the same integers. -/
theorem inv_step {Q q : ℕ} (hQ : q ≤ Q) (h28 : Q ≤ 28) {KT TS SQ : T3} {TJ K2 : List (List ℕ)} (L : Loc Q q KT TS SQ TJ K2) {S' S : St} {P : Par}
    (c : Chk q KT TS SQ TJ K2 S' S P) (hI : Fintype.card I = q) {Φ : (I → Owner) → Owner → Owner → ℚ} {Ψ : (I → Owner) → Owner → ℚ} (h : InvP q KT S' Φ Ψ) :
    InvP q KT S (pairRound Φ) (ownRound Φ Ψ) := by
  have hq := hQ.trans h28
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩, ⟨d1, d2, d3⟩, u1, u2, u3⟩ := c.sc
  have ne : ∀ {n : ℕ}, Nat.beq n 1 = true → n ≠ 0 := fun h => by rw [Nat.eq_of_beq_eq_true h]; exact one_ne_zero
  have nn : ∀ (V : T3) (e a b h : ℕ), 0 ≤ tabQ V e a b h := fun V e a b h => tabN_nn V e a b h
  have cd := c.d0
  have cm := c.mm
  have c2 := c.m2
  have cs := c.m1S
  have c1 := c.m1D
  unfold bD0 at cd
  unfold bM at cm
  unfold bM2 at c2
  unfold bM1S at cs
  unfold bM1D at c1
  simp only [fn_eq, fn1_eq, fn2_eq, fn3_eq] at cd cm c2 cs c1
  obtain ⟨W', X', G', e0, -, -, D⟩ := sliceR_sound hQ h28 L.kt L.lD a1 a2 a3 a4 a5 a6 (ne cd)
  have r0 := ne cd
  rw [e0] at r0
  obtain ⟨dW, r0⟩ := cond_ne r0
  obtain ⟨dX, r0⟩ := cond_ne r0
  obtain ⟨dG, r0⟩ := cond_ne r0
  obtain ⟨dY, -⟩ := cond_ne r0
  obtain ⟨D1, D2⟩ := D hI Φ h.dG h.m1
  obtain ⟨V', O', e1, M⟩ := mR_sound hQ hq L.kt L.mt L.l2 L.lT b9 b10 b1 b2 b3 b4 b5 b6 b7 b8 (ne cm)
  have r1 := ne cm
  rw [e1] at r1
  obtain ⟨dV, r1⟩ := cond_ne r1
  obtain ⟨dO, -⟩ := cond_ne r1
  obtain ⟨M1, M2⟩ := M hI Φ h.dM
  obtain ⟨t2, c2⟩ := cond_tt c2
  obtain ⟨fit, r2⟩ := cond_tt c2
  obtain ⟨KS, lS, lR⟩ := L.lS
  obtain ⟨sY, c1⟩ := cond_tt c1
  obtain ⟨mY, c1⟩ := cond_tt c1
  obtain ⟨cY, c1⟩ := cond_tt c1
  obtain ⟨oY, c1⟩ := cond_tt c1
  obtain ⟨cP, c1⟩ := cond_tt c1
  obtain ⟨cK, rD⟩ := cond_tt c1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [c.fam.1, c.fam.2.1, c.fam.2.2.1, c.fam.2.2.2]
    exact d0_up hI (nn _ _) (nn _ _) (fun _ _ _ => dom_le dW _) (fun _ _ _ => dom_le dX _) D1
  · exact d0_up hI (nn _ _) (nn _ _) (fun _ _ _ => dom_le dW _) (fun _ _ _ => dom_le dG _) D2
  · intro p t t' ht
    refine (D2 p t t' ht).trans ?_
    have s := sq_le dY a7 a8 (lqI hI p t)
    have s' := sq_le dY a7 a8 (lqI hI p t')
    have := cs_list [()] (fun _ => tabQ G' S.eG (sA p t) (sB p t) (sH p t)) (fun _ => tabQ G' S.eG (sA p t') (sB p t') (sH p t')) (nn S.Y S.eY _ _ _) (nn S.Y S.eY _ _ _)
      (by simpa using s) (by simpa using s')
    simpa [d0B] using this
  · exact fun p t => (M1 h.mV p t).trans (dom_le dV _ (lqI hI p t))
  · exact fun p t => (M2 Ψ h.mO p t).trans (dom_le dO _ (lqI hI p t))
  · exact m2R_sound hQ hq L.sq L.lJ lS lR t2 fit d1 d2 d3 r2 hI h.dY h.mV
  · exact m1R_sound hQ hq L.kt L.lD sY mY cY oY cP cK cs (ne rD) u1 u2 u3 hI h.dY h.m2

theorem inv_r {Q q : ℕ} (hQ : q ≤ Q) (h28 : Q ≤ 28) {KT TS SQ : T3} {TJ K2 : List (List ℕ)} (L : Loc Q q KT TS SQ TJ K2) (hI : Fintype.card I = q)
    {S : ℕ → St} {P : ℕ → Par} {Φ : ℕ → (I → Owner) → Owner → Owner → ℚ} {Ψ : ℕ → (I → Owner) → Owner → ℚ} {r : ℕ}
    (eΦ : Φ r = pairRound (Φ (r + 1))) (eΨ : Ψ r = ownRound (Φ (r + 1)) (Ψ (r + 1))) (h : P512S.Inv q KT S Φ Ψ (r + 1)) (c : Chk q KT TS SQ TJ K2 (S (r + 1)) (S r) (P r)) :
    P512S.Inv q KT S Φ Ψ r := by
  unfold P512S.Inv
  rw [eΦ, eΨ]
  exact inv_step hQ h28 L c hI h
end PWS
end

/-! ### `S2795/PairLastInv.lean` -/
section
/-!
# Start integers of the pair table against the real last round (`LInv.lean`)

`startC Q S` compares the start tables `S` with the moments `lu`, `lv`. If it holds, `S` bounds the last round at every load `q ≤ Q` (`start_ok`).
-/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option linter.unusedSectionVars false
namespace PWL
open P512L hiding HH S1 S2 SH SS TT TbOk U0 U0_le U1 U1_le U2 U2_le cA cH cL cL_eq cL_real cS ckT cka cnt_A cnt_H cnt_S covLast_iff dg dg_spec eA_eq eH_eq eS_eq gt lastP lastP_diff lastP_same lawC lst lst_dig lst_leaf mean_far mean_n mean_sib mean_sq meetL meet_iff nQ nQ_c0 nQ_full nQ_row nQ_sum nU nU_far nU_sib nU_z np np_ok num28 num_ok ownT_child owner_lt pb pt pts r1 r1_eq r1_nn r2 sA_ok sH_ok sS_ok sT start_ok sum_if t1 t2 t3 tN tNQ tN_U u0 u0_le u1 u1_le u2 u2_le u_sib w14 NP SigL cnt eA eH eS ex3 lu lv mean3 mean_all mean_ind mean_prod mean_two npC numC num_ck startC upu upv
open P512S hiding Bd G_eq K1OK K2OKm KDOK KSOK LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq ScOK TJOK TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau cross cross1 d0_step dig dig_le expand frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep gG gJ gU gU_dep gU_le gU_nonneg gU_sum gt_eq instNonemptyWd instTape inv_r inv_step k1_of_kd k1_sum law8 lawC_spec law_ok load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole mean_prod mean_two mom mom_split mom_succ nQ okS one ownRound ownRound_self own_leaf own_sum pairRound pb_eq pbn pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 scQ scQ_ok scr sliceR_sound step_ok sum_ind tabC tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq
open PWS
open PD0 hiding cnt eS own
open PDW
open P512
open PW
open ShrincsGolfCandidate.M167_2832.SplitFast (nth)
open Finset

theorem upu : upC lu = true := by decide +kernel
theorem upv : upC lv = true := by decide +kernel
noncomputable def startC (Q : ℕ) (S : St) : Bool :=
  cond (tabC Q S.eW lu S.W) (cond (tabC Q S.eY lu S.Y) (cond (tabC Q S.eV lv S.V) (cond (prC Q (Nat.add S.eE 20) 1048577 lu S.E) (cond (prC Q (Nat.mul 2 S.h1) 1 lu S.n1.E)
    (cond (Nat.ble 65536 S.e2) (cond (Nat.ble 65536 S.e1) (cond (Nat.ble 65536 S.n1.be) (cond (Nat.ble 65536 S.n1.e1) (Nat.ble 65536 S.n1.e0) false) false) false) false) false) false) false) false) false

variable {I : Type} [Fintype I] [DecidableEq I]
/-- **The start integers bound the real last round** at every load `q ≤ Q ≤ 28`, for any local table `KT`. -/
theorem start_ok {Q q : ℕ} (hq : q ≤ Q) (hQ : Q ≤ 28) {S : St} (c : startC Q S = true) (KT : T3) (hI : Fintype.card I = q) : InvP q KT S (I := I) lastP lastO := by
  unfold startC at c
  obtain ⟨cW, c⟩ := cond_tt c
  obtain ⟨cY, c⟩ := cond_tt c
  obtain ⟨cV, c⟩ := cond_tt c
  obtain ⟨cE, c⟩ := cond_tt c
  obtain ⟨cN, c⟩ := cond_tt c
  obtain ⟨c2, c⟩ := cond_tt c
  obtain ⟨c1, c⟩ := cond_tt c
  obtain ⟨n1, c⟩ := cond_tt c
  obtain ⟨n2, n3⟩ := cond_tt c
  have lq : ∀ (p : I → Owner) t, sA p t + sB p t + sH p t ≤ Q := fun p t => (lqI hI p t).trans hq
  have l28 : ∀ (p : I → Owner) t, sA p t ≤ 28 := fun p t => by have := lq p t; omega
  have nn : ∀ (V : T3) (e a b h : ℕ), 0 ≤ tabQ V e a b h := fun V e a b h => tabN_nn V e a b h
  have lp : ∀ (l : List ℕ) a, 0 ≤ ((nth 0 l a : ℕ) : ℚ) / 2 ^ 96 := fun l a => by positivity
  have tab : ∀ {V : T3} {e : ℕ}, tabC Q e lu V = true → ∀ (p : I → Owner) {t t' : Owner}, t.2.2 ≠ t'.2.2 →
      lastP p t t' ≤ tabQ V e (sA p t) (sB p t) (sH p t) * tabQ V e (sA p t') (sB p t') (sH p t') := fun h p t t' ht => by
    rw [lastP_diff p fun e => ht (by rw [e])]
    have r0 : 0 ≤ r1 (sA p t') := r1_nn p t'
    exact mul_le_mul ((num28 (l28 p t)).1.trans (tab_ok upu h hQ (lq p t))) ((num28 (l28 p t')).1.trans (tab_ok upu h hQ (lq p t'))) r0 (nn _ _ _ _ _)
  have two : ∀ (p : I → Owner) {t t' : Owner}, t ≠ t' → lastP p t t' ≤ ((nth 0 lu (sA p t) : ℕ) : ℚ) / 2 ^ 96 * (((nth 0 lu (sA p t') : ℕ) : ℚ) / 2 ^ 96) := fun p t t' ht => by
    rw [lastP_diff p ht]
    exact mul_le_mul (num28 (l28 p t)).1 (num28 (l28 p t')).1 (r1_nn p t') (lp _ _)
  have sm : ∀ (p : I → Owner) {t t' : Owner}, t ≠ t' → sA p t + sA p t' ≤ Q := fun p t t' ht => by
    unfold sA
    rw [← card_union_of_disjoint (dA p ht)]
    exact (card_le_univ _).trans (hI.le.trans hq)
  have fv : ∀ (f : FamL) g a b a' b' (h C : ℕ), 0 ≤ mrg (k1Q KT) (famQ f g) a b a' b' * (famQ f g).v ^ h * (famQ f g).u ^ C := fun f g a b a' b' h C => by
    unfold mrg Fam.v Fam.u famQ k1Q kdQ; positivity
  refine ⟨fun p t t' ht => ?_, fun p t t' ht => ?_, fun p t t' ht => tab cY p ht, fun p t => ?_, fun p t => nn _ _ _ _ _, fun p t t' hg ht => ?_, fun p t t' hl hg => ?_⟩
  · refine (tab cW p ht).trans ?_
    simp only [d0B, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have x := mul_nonneg (nn S.X S.eG (sA p t) (sB p t) (sH p t)) (nn S.X S.eG (sA p t') (sB p t') (sH p t'))
    have y := fv S.f1 S.g1 (sA p t) (sB p t) (sA p t') (sB p t') (sH p t + sH p t') (q - (clL p t).card - (clL p t').card)
    have z := fv S.f2 S.g2 (sA p t) (sB p t) (sA p t') (sB p t') (sH p t + sH p t') (q - (clL p t).card - (clL p t').card)
    linarith
  · refine (tab cW p ht).trans ?_
    simp only [d0B, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have x := mul_nonneg (nn S.G S.eG (sA p t) (sB p t) (sH p t)) (nn S.G S.eG (sA p t') (sB p t') (sH p t'))
    linarith
  · rw [lastP_same]
    exact (num28 (l28 p t)).2.trans (tab_ok upv cV hQ (lq p t))
  · refine (two p ht).trans ((pr_ok cE (sm p ht)).trans ?_)
    unfold m2E
    have a := one_pw c2 ((clG p t).card - sA p t - sA p t')
    have b := one_pw c1 (sH p t)
    have z : 0 ≤ ((nth 0 (nth [] S.E (sA p t)) (sA p t') : ℕ) : ℚ) * 1048577 / 2 ^ (S.eE + 20) := by positivity
    rw [mul_assoc]
    exact le_mul_of_one_le_right z (one_le_mul_of_one_le_of_one_le a b)
  · refine (two p fun e => hg (by rw [e])).trans ((pr_ok cN (sm p fun e => hg (by rw [e]))).trans ?_)
    simp only [m1B, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have y : 0 ≤ (famQ S.n2 S.h2).E (sA p t) (sA p t') * (famQ S.n2 S.h2).be ^ (sB p t + sB p t') * (famQ S.n2 S.h2).e1 ^ ((clL p t).card - (clG p t).card - (clG p t').card) *
        (famQ S.n2 S.h2).e0 ^ (q - (clL p t).card) := by unfold famQ; positivity
    refine le_add_of_le_of_nonneg ?_ y
    have a := one_pw n1 (sB p t + sB p t')
    have b := one_pw n2 ((clL p t).card - (clG p t).card - (clG p t').card)
    have d := one_pw n3 (q - (clL p t).card)
    unfold famQ
    rw [Nat.cast_one, mul_one, mul_assoc, mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le a (one_le_mul_of_one_le_of_one_le b d))
end PWL
end
