import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairOneSaturatedV5
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairDistinctLocalV5

/-! Fixed-point local rows with one saturated source owner. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180

open Occ TransitionAverage
open ShrincsGolfCandidate.RhoB2.DeBruijn
open ShrincsGolfCandidate.Fable.T1.PairDP.V5
open ShrincsGolfCandidate.Fable.T1.BgsRhoTables (v5LocalTables)
open ShrincsGolfCandidate.RhoB2.V5 (exists_unique_divergesAt)
open scoped BigOperators
set_option maxRecDepth 8192

private theorem weightedSingle (d : ℕ) (g : ℕ → ℕ) :
    (∑ v ∈ Finset.Icc 1 d, ((g v : ℚ) / scale) * ((v5LocalTables.single d v : ℚ) / v5LocalTables.scale)) =
    (countSum d (fun v => v5LocalTables.single d v * g v) : ℚ) / v5LocalTables.scale / scale := by
  simp only [countSum_eq, Nat.cast_sum, Nat.cast_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun v _ => by ring

private theorem weightedCross (d : ℕ) (g : ℕ → ℕ → ℕ) :
    (∑ v ∈ Finset.Icc 1 d, ∑ x ∈ Finset.range (d - v + 1),
      ((g v x : ℚ) / scale) * ((v5LocalTables.cross d v x : ℚ) / v5LocalTables.scale)) =
    (countSum d (fun v => countSumZero (d - v) (fun x => v5LocalTables.cross d v x * g v x)) : ℚ) /
      v5LocalTables.scale / scale := by
  simp only [countSum_eq, countSumZero_eq, Nat.cast_sum, Nat.cast_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => by ring

private theorem mixLocal (a b d : ℕ) (hd : 0 < d) :
    ((a : ℚ) / d / scale + 31 * ((b : ℚ) / d / scale)) / 32 ≤ (ceilDiv (a + 31 * b) (32 * d) : ℚ) / scale := by
  refine le_trans (b := ((a + 31 * b : ℕ) : ℚ) / ((32 * d : ℕ) : ℚ) / scale) ?_ (ceilDiv_scaled _ _ (by positivity))
  apply Eq.le
  push_cast
  ring

set_option maxHeartbeats 1100000 in
theorem oneSaturated_local_row_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q s d hot : ℕ) (hn : Fintype.card ι = d) (hd : 0 < d) (hdMax : d ≤ 6) (hq : d + 7 ≤ q)
    (i : Fin 2) (W : Windows) (tagMatch : Prop) [Decidable tagMatch] :
    let F (l l' : Fin 32) := oneOwnerCoverageMean (ι := ι) l l' (oneSaturatedTerm W q d i tagMatch l l')
    let e := layerPairBranches v5LocalTables q s W hot (if i = 0 then d else 7) (if i = 0 then 7 else d)
    (∑ l : Fin 32, ∑ l' : Fin 32, F l l') / (32 * 32) ≤ (if tagMatch then (e.1 : ℚ) else (e.2 : ℚ)) / scale := by
  let F (l l' : Fin 32) := oneOwnerCoverageMean (ι := ι) l l' (oneSaturatedTerm W q d i tagMatch l l')
  let D := v5LocalTables.scale
  let e := layerPairBranches v5LocalTables q s W hot (if i = 0 then d else 7) (if i = 0 then 7 else d)
  let G (v : ℕ) := W.saturatedSingle (q - d) v
  let H (v x : ℕ) := if i = 0 then W.saturatedPair (d - (v + x)) (q - d) v x
    else W.saturatedPair (d - (x + v)) (q - d) x v
  let A := countSum d (fun v => v5LocalTables.single d v * G v)
  let B := countSum d (fun v => countSumZero (d - v) (fun x => v5LocalTables.cross d v x * H v x))
  let C := countSum d (fun v => v5LocalTables.single d v * H v 0)
  have hD : 0 < D := by change 0 < 2 ^ 96; decide
  have hd10 : d ≤ 10 := hdMax.trans (by decide)
  have he : e = (ceilDiv (A + 31 * B) (32 * D), ceilDiv C D) := by
    have hSum (v x : ℕ) : d - v - x = d - (x + v) := by omega
    have hcases : i = 0 ∨ i = 1 := by fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl
    rcases hcases with hi | hi
    · simp only [e, hi, if_true, layerPairBranches, hd.ne', Nat.reduceEqDiff,
        false_or, if_neg (by omega : ¬ q < d + 7), if_neg (by omega : d ≠ 7), and_true, or_true, if_true,
        Nat.min_eq_left (by omega : d ≤ 7), A, B, C, G, H, D, Nat.sub_sub, Nat.add_zero]
    · simp only [e, hi, if_neg (Ne.symm (Fin.zero_ne_one : (0 : Fin 2) ≠ 1)), layerPairBranches, hd.ne', Nat.reduceEqDiff,
        false_or, if_neg (by omega : ¬ q < 7 + d), if_neg (by omega : d ≠ 7), true_and, true_or, if_true,
        Nat.min_eq_right (by omega : d ≤ 7), A, B, C, G, H, D, hSum, Nat.zero_add]
  change (∑ l : Fin 32, ∑ l' : Fin 32, F l l') / (32 * 32) ≤ (if tagMatch then (e.1 : ℚ) else (e.2 : ℚ)) / scale
  rw [he]
  by_cases ht : tagMatch
  · rw [if_pos ht]
    refine (uniformLeafPair_bound F ((A : ℚ) / D / scale) ((B : ℚ) / D / scale) ?_ ?_).trans (mixLocal A B D hD)
    · intro l
      change F l l ≤ (countSum d (fun v => v5LocalTables.single d v * G v) : ℚ) / v5LocalTables.scale / scale
      rw [← weightedSingle d G]
      have hTerm : oneSaturatedTerm W q d i tagMatch l l = fun v _ => (G v : ℚ) / scale := by
        funext v x
        simp only [oneSaturatedTerm, if_pos ht, if_true, G]
      rw [show F l l = oneOwnerCoverageMean (ι := ι) l l (oneSaturatedTerm W q d i tagMatch l l) from rfl, hTerm]
      exact oneOwnerCoverage_single_pos_le d hn l l _ (fun v => div_nonneg (Nat.cast_nonneg (G v)) (by positivity)) hd10
    · intro l l' hl
      obtain ⟨depth, hDepth, _⟩ := exists_unique_divergesAt l l' (Ne.symm hl)
      change F l l' ≤ (countSum d (fun v => countSumZero (d - v) (fun x => v5LocalTables.cross d v x * H v x)) : ℚ) /
        v5LocalTables.scale / scale
      rw [← weightedCross d H]
      have hTerm : oneSaturatedTerm W q d i tagMatch l l' = fun v x => (H v x : ℚ) / scale := by
        funext v x
        simp only [oneSaturatedTerm, if_pos ht, if_neg hl, H]
      rw [show F l l' = oneOwnerCoverageMean (ι := ι) l l' (oneSaturatedTerm W q d i tagMatch l l') from rfl, hTerm]
      exact oneOwnerCoverage_cross_supported_le d hn l l' depth hDepth _
        (fun v x => div_nonneg (Nat.cast_nonneg (H v x)) (by positivity)) hd10
  · rw [if_neg ht]
    refine le_trans (b := (C : ℚ) / D / scale) ?_ (ceilDiv_scaled C D hD)
    have hF (l l' : Fin 32) : F l l' ≤ (C : ℚ) / D / scale := by
      change F l l' ≤ (countSum d (fun v => v5LocalTables.single d v * H v 0) : ℚ) / v5LocalTables.scale / scale
      rw [← weightedSingle d (fun v => H v 0)]
      have hTerm : oneSaturatedTerm W q d i tagMatch l l' = fun v _ => (H v 0 : ℚ) / scale := by
        funext v x
        simp only [oneSaturatedTerm, if_neg ht, H]
      rw [show F l l' = oneOwnerCoverageMean (ι := ι) l l' (oneSaturatedTerm W q d i tagMatch l l') from rfl, hTerm]
      exact oneOwnerCoverage_single_pos_le d hn l l' _ (fun v => div_nonneg (Nat.cast_nonneg (H v 0)) (by positivity)) hd10
    have h := uniformLeafPair_bound F _ _ (fun l => hF l l) (fun l l' _ => hF l l')
    generalize ((C : ℚ) / D / scale) = v at h ⊢
    exact h.trans_eq (by ring)

private theorem productMean_target_order (i j : Fin 2) (hij : i ≠ j) (K : LeafRank → LeafRank → ℚ) :
    productMean (fun _ : Fin 2 => uniformMass LeafRank) (fun fresh => K (fresh i) (fresh j)) =
      productMean (fun _ : Fin 2 => uniformMass LeafRank) (fun fresh => K (fresh 0) (fresh 1)) := by
  have h : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · let e := Equiv.swap (0 : Fin 2) 1
    have h0 : e 0 = 1 := by decide
    have h1 : e 1 = 0 := by decide
    symm
    simpa only [h0, h1] using productMean_index e (fun _ => uniformMass LeafRank) (fun fresh => K (fresh 0) (fresh 1))

set_option maxHeartbeats 1300000 in
theorem oneSaturated_run_row_le {q r s : ℕ} {target : Fin 2 → Owner} {p : ℚ}
    (law : PairOwnerLaw q target p) (hne : target 0 ≠ target 1) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (i j : Fin 2) (hij : i ≠ j) (hi₀ : 0 < (law.active i).card) (hi : (law.active i).card ≤ 6) (hj : 7 ≤ (law.active j).card)
    (g : ℕ → ℚ) (A B : ℕ → ℕ → ℕ → ℚ) (hg : Monotone g)
    (hf₁ : ∀ b k, Monotone (fun a => max (B a b k) ((A a b k + 3 * B a b k) / 4)))
    (hf₂ : ∀ a k, Monotone (fun b => max (B a b k) ((A a b k + 3 * B a b k) / 4)))
    (V : Values) (hV : V.pair.size = 11)
    (hgV : ∀ a ≤ q, g a ≤ (value1 V.single a : ℚ) / scale)
    (hfV : ∀ a b k, a + b + k ≤ q →
      max (B a b k) ((A a b k + 3 * B a b k) / 4) ≤ (value2 (V.atHot k) a b : ℚ) / scale)
    (hRun : ∀ (next : Fin 2 → Owner) (post : PairOwnerLaw q next (8 / 31)),
      (next 0 = next 1 → post.hot = ∅) → post.hot.card ≤ 10 →
      pairLawRun Occ2899.bodyDigits r post ≤
        ownerContinuationValue g A B next (post.active 0).card (post.active 1).card post.hot.card) :
    let e := layerPairBranches v5LocalTables q s (exactWindows q s V) law.hot.card
      (min (law.active 0).card 7) (min (law.active 1).card 7)
    pairLawRun Occ2899.bodyDigits (r + 1) law ≤ (if tagsMatch target then (e.1 : ℚ) else (e.2 : ℚ)) / scale := by
  classical
  let d := (law.active i).card
  let S := retainedIndices law (onlyKeep i)
  let W := exactWindows q s V
  let f (a b k : ℕ) := max (B a b k) ((A a b k + 3 * B a b k) / 4)
  let K (t u : LeafRank) := productMean (fun _ : S => uniformMass LeafRank) (fun ls =>
    if oneOwnerCoverage t.1 t.2 ls then oneSaturatedTerm W q d i (tagsMatch target) t.1 u.1
      (cohortHits ls t.1) (cohortHits ls u.1) else 0)
  have hOrder : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
  have hKeep : pairKeep law = onlyKeep i := by
    funext a
    have ha : a = i ∨ a = j := by
      rcases hOrder with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl
    rcases ha with rfl | rfl
    · rw [pairKeep, if_neg hne, onlyKeep, decide_eq_true hi]
      exact (decide_eq_true rfl).symm
    · rw [pairKeep, if_neg hne, onlyKeep, decide_eq_false (by omega), decide_eq_false (Ne.symm hij)]
  have hBound := posterior_pair_bound Occ2899.bodyDigits law g A B hRun
  rw [hKeep] at hBound
  refine (pair_owner_run_mixed_joint_le Occ2899.bodyDigits law.mass law.mass_nonneg target (onlyKeep i) g A B hBound).trans ?_
  refine (productMean_mono (g := fun fresh : Fin 2 → LeafRank => K (fresh i) (fresh j))
    (fun _ => uniformLeafRank_nonneg) ?_).trans ?_
  · intro fresh
    exact oneSaturated_cohort_le law hne hp hp₁ i j hij fresh g f hg hf₁ hf₂ V hV hgV hfV
  · rw [productMean_target_order i j hij K, targetPairMean_eq K]
    have hCard : Fintype.card S = d := (Fintype.card_coe S).trans (congrArg Finset.card (retainedIndices_onlyKeep law i))
    have hSize := law.active_hot_card_le hne
    have hq : d + 7 ≤ q := by
      rcases hOrder with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold d <;> omega
    have hl := oneSaturated_local_row_le q s d law.hot.card hCard hi₀ hi hq i W (tagsMatch target)
    have hN : (if i = 0 then d else 7) = min (law.active 0).card 7 := by
      rcases hOrder with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (Nat.min_eq_left (show (law.active 0).card ≤ 7 by omega)).symm
      · simpa only [if_neg (Ne.symm (Fin.zero_ne_one : (0 : Fin 2) ≠ 1))] using (Nat.min_eq_right hj).symm
    have hM : (if i = 0 then 7 else d) = min (law.active 1).card 7 := by
      rcases hOrder with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (Nat.min_eq_right hj).symm
      · simpa only [if_neg (Ne.symm (Fin.zero_ne_one : (0 : Fin 2) ≠ 1))] using (Nat.min_eq_left (hi.trans (by decide : 6 ≤ 7))).symm
    rw [hN,hM] at hl
    refine le_trans ?_ hl
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Finset.sum_le_sum
    intro l _
    apply Finset.sum_le_sum
    intro l' _
    unfold K oneOwnerCoverageMean cohortHits
    letI : Nonempty (Fin BGS_NK) := ⟨⟨0, by decide⟩⟩
    have hSum (v : ℚ) : (∑ r : Fin BGS_NK, uniformMass (Fin BGS_NK) r * v) = v := by
      rw [← Finset.sum_mul, uniformMass_total, one_mul]
    exact le_of_eq (Finset.sum_congr rfl fun rank _ => congrArg (uniformMass (Fin BGS_NK) rank * ·) (hSum _))

end ShrincsGolfCandidate.Bgs4.Ext2899.D180
