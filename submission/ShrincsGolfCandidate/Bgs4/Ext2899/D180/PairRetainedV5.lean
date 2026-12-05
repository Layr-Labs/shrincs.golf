import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairObservationAverageV5
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairCohortV5

/-! Coverage and successor hits after separating the retained cohort. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180

open Occ TransitionAverage
open ShrincsGolfCandidate.RhoB2.DeBruijn
open scoped BigOperators
set_option maxRecDepth 8192

/-- The prior indices whose local coverage classes are retained. -/
def retainedIndices {q : ℕ} {target : Fin 2 → Owner} {coldTag : ℚ}
    (law : PairOwnerLaw q target coldTag) (keep : Fin 2 → Bool) : Finset (Fin q) :=
  (if keep 0 then law.active 0 else ∅) ∪ (if keep 1 then law.active 1 else ∅)

def retainedSide {q : ℕ} {target : Fin 2 → Owner} {coldTag : ℚ}
    (law : PairOwnerLaw q target coldTag) {keep : Fin 2 → Bool} (a : retainedIndices law keep) : Fin 2 :=
  if a.val ∈ law.active 0 then 0 else 1

theorem retainedSide_active {q : ℕ} {target : Fin 2 → Owner} {coldTag : ℚ}
    (law : PairOwnerLaw q target coldTag) {keep : Fin 2 → Bool} (a : retainedIndices law keep) :
    a.val ∈ law.active (retainedSide law a) := by
  have ha := a.property
  unfold retainedIndices at ha
  unfold retainedSide
  split_ifs with h
  · exact h
  · rcases Finset.mem_union.mp ha with hl | hr
    · by_cases hk : keep 0 = true
      · exact (h (by simpa only [hk, ↓reduceIte] using hl)).elim
      · simp [hk] at hl
    · by_cases hk : keep 1 = true
      · simpa only [hk, ↓reduceIte] using hr
      · simp [hk] at hr

def retainedCovers {ι : Type*} (digits : Fin BGS_NK → Codebook.BgsDigits) (keep : Fin 2 → Bool)
    (target : Fin 2 → Owner) (side : ι → Fin 2) (fresh : Fin 2 → LeafRank) (xs : ι → LeafRank) : Prop :=
  ∀ i, keep i = true → ∀ j : Fin 6, ∃ a : ι, target (side a) = target i ∧
    BgsLocal.priorCoversReq ((fresh i).1, digits (fresh i).2) ((xs a).1, digits (xs a).2) j

noncomputable instance {ι : Type*} (digits : Fin BGS_NK → Codebook.BgsDigits) (keep : Fin 2 → Bool)
    (target : Fin 2 → Owner) (side : ι → Fin 2) (fresh : Fin 2 → LeafRank) (xs : ι → LeafRank) :
    Decidable (retainedCovers digits keep target side fresh xs) := Classical.propDecidable _

theorem retainedCovers_iff {q : ℕ} {target : Fin 2 → Owner} {coldTag : ℚ}
    (law : PairOwnerLaw q target coldTag) (digits : Fin BGS_NK → Codebook.BgsDigits) (keep : Fin 2 → Bool)
    (owners : Fin q → Owner) (hs : ∀ a, 0 < law.mass a (owners a)) (fresh : Fin 2 → LeafRank)
    (xs : Fin q → LeafRank) :
    (∀ i, keep i = true → coversOne digits owners (target i) (fresh i) xs) ↔
      retainedCovers digits keep target (retainedSide law (keep := keep)) fresh (fun a => xs a.val) := by
  have hOwner (a : retainedIndices law keep) : owners a.val = target (retainedSide law a) :=
    (law.support a.val (owners a.val) (hs a.val) (retainedSide law a)).mpr (retainedSide_active law a)
  unfold retainedCovers coversOne
  constructor
  · intro h i hi j
    obtain ⟨a, ha, hr⟩ := h i hi j
    have hr' : a ∈ retainedIndices law keep := by
      unfold retainedIndices
      rw [← retainedPriors_eq law keep owners hs]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hi, ha⟩⟩
    exact ⟨⟨a, hr'⟩, (hOwner ⟨a, hr'⟩).symm.trans ha, hr⟩
  · intro h i hi j
    obtain ⟨a, ha, hr⟩ := h i hi j
    exact ⟨a.val, (hOwner a).trans ha, hr⟩

/-- The physical coverage filter can be evaluated on the retained draws.
    The missed retained priors depend on the retained hits alone. -/
theorem maskedActualValue_eq_retained {q : ℕ} {target : Fin 2 → Owner} {coldTag : ℚ}
    (law : PairOwnerLaw q target coldTag) (digits : Fin BGS_NK → Codebook.BgsDigits) (keep : Fin 2 → Bool)
    (fresh : Fin 2 → LeafRank) (g : ℕ → ℚ) (f : ℕ → ℕ → ℕ → ℚ) (xs : Fin q → Owner × LeafRank)
    (hs : ∀ a, 0 < law.mass a (xs a).1) :
    let S := retainedIndices law keep
    let side := retainedSide law (keep := keep)
    let ls (a : S) := (xs a.val).2
    let hits (i : Fin 2) := ∑ a : S,
      if nextOwner (target (side a)) (ls a).1 = nextOwner (target i) (fresh i).1 then (1 : ℕ) else 0
    maskedActualValue digits keep target fresh g f xs =
      if retainedCovers digits keep target side fresh ls then
        observedPairValue g f target fresh (pairHitCount (target 0) (fresh 0).1 xs)
          (pairHitCount (target 1) (fresh 1).1 xs) (S.card - (hits 0 + hits 1))
      else 0 := by
  let owners (a : Fin q) := (xs a).1
  let leaves (a : Fin q) := (xs a).2
  let S := retainedIndices law keep
  let side := retainedSide law (keep := keep)
  let ls (a : S) := leaves a.val
  let hits (i : Fin 2) := ∑ a : S,
    if nextOwner (target (side a)) (ls a).1 = nextOwner (target i) (fresh i).1 then (1 : ℕ) else 0
  have hS : retainedPriors keep owners target = S := retainedPriors_eq law keep owners hs
  have hOwner (a : S) : owners a.val = target (side a) :=
    (law.support a.val (owners a.val) (hs a.val) (side a)).mpr (retainedSide_active law a)
  change maskedActualValue digits keep target fresh g f xs =
    (if retainedCovers digits keep target side fresh ls then
        observedPairValue g f target fresh (pairHitCount (target 0) (fresh 0).1 xs)
          (pairHitCount (target 1) (fresh 1).1 xs) (S.card - (hits 0 + hits 1))
      else 0)
  unfold maskedActualValue
  have he (i : Fin 2) :
      (∑ a : {a // a ∈ retainedPriors keep owners target},
        if nextOwner (owners a.val) (leaves a.val).1 = nextOwner (target i) (fresh i).1 then (1 : ℕ) else 0) =
      ∑ a : S, if nextOwner (target (side a)) (ls a).1 = nextOwner (target i) (fresh i).1 then (1 : ℕ) else 0 := by
    rw [hS]
    exact Finset.sum_congr rfl fun a _ => by rw [← hOwner a]
  have hf := retainedCovers_iff law digits keep owners hs fresh leaves
  by_cases hc : retainedCovers digits keep target side fresh ls
  · have hc' : ∀ i, keep i = true → coversOne digits owners (target i) (fresh i) leaves := hf.mpr hc
    rw [if_pos hc, if_pos hc']
    simp only [owners, leaves, he 0, he 1, hS, hits]
  · have hc' : ¬ (∀ i, keep i = true → coversOne digits owners (target i) (fresh i) leaves) := fun h => hc (hf.mp h)
    rw [if_neg hc, if_neg hc']

set_option maxHeartbeats 1200000 in
/-- Bound the free-prior contribution while retaining the exact joint
    local coverage event and hit counts at the recorded owners. -/
theorem maskedActualValue_cohort_le {q : ℕ} {target : Fin 2 → Owner} {coldTag : ℚ}
    (law : PairOwnerLaw q target coldTag) (h0 : 0 ≤ coldTag) (h1 : coldTag ≤ 1)
    (digits : Fin BGS_NK → Codebook.BgsDigits) (keep : Fin 2 → Bool)
    (fresh : Fin 2 → LeafRank) (g : ℕ → ℚ) (f : ℕ → ℕ → ℕ → ℚ)
    (hg : Monotone g) (hf₁ : ∀ b k, Monotone (fun a => f a b k)) (hf₂ : ∀ a k, Monotone (fun b => f a b k))
    (isHot : {a // a ∉ retainedIndices law keep} → Prop) [DecidablePred isHot]
    [Fintype {a // isHot a}] [Fintype {a // ¬ isHot a}]
    (hOutside : ∀ a, ¬ isHot a → a.val ∉ law.hot ∧ ∀ i, a.val ∉ law.active i) :
    let S := retainedIndices law keep
    let side := retainedSide law (keep := keep)
    let hits (ls : S → LeafRank) (i : Fin 2) := ∑ a : S,
      if nextOwner (target (side a)) (ls a).1 = nextOwner (target i) (fresh i).1 then (1 : ℕ) else 0
    productMean (fun a (z : Owner × LeafRank) => law.mass a z.1 * uniformMass LeafRank z.2)
      (maskedActualValue digits keep target fresh g f) ≤
      productMean (fun _ : S => uniformMass LeafRank) (fun ls =>
        if retainedCovers digits keep target side fresh ls then
          if distinctNext target fresh then
            pairAverage (Fintype.card {a // isHot a}) (fun _ => 1 / 32) (fun x y =>
              pairAverage (Fintype.card {a // ¬ isHot a}) (fun _ => coldTag / 32) (fun i j =>
                f (hits ls 0 + x + i) (hits ls 1 + y + j) (S.card - (hits ls 0 + hits ls 1))))
          else average (1 / 32) (Fintype.card {a // isHot a}) (fun x =>
            average (coldTag / 32) (Fintype.card {a // ¬ isHot a}) (fun y => g (hits ls 0 + x + y)))
        else 0) := by
  classical
  let S := retainedIndices law keep
  let side := retainedSide law (keep := keep)
  let mass (a : Fin q) (z : Owner × LeafRank) := law.mass a z.1 * uniformMass LeafRank z.2
  have hm (a : Fin q) (z : Owner × LeafRank) : 0 ≤ mass a z :=
    mul_nonneg (law.mass_nonneg _ _) (uniformLeafRank_nonneg _)
  let hit (ls : S → LeafRank) (i : Fin 2) := ∑ a : S,
    if nextOwner (target (side a)) (ls a).1 = nextOwner (target i) (fresh i).1 then (1 : ℕ) else 0
  let G (ls : S → LeafRank) (v : ℕ) := if retainedCovers digits keep target side fresh ls then g v else 0
  let F (ls : S → LeafRank) (v w : ℕ) := if retainedCovers digits keep target side fresh ls then
    f v w (S.card - (hit ls 0 + hit ls 1)) else 0
  let left := nextOwner (target 0) (fresh 0).1
  let right := nextOwner (target 1) (fresh 1).1
  have hActive (a : S) : a.val ∈ law.active (side a) := retainedSide_active law a
  by_cases hd : distinctNext target fresh
  · have hEq : productMean mass (maskedActualValue digits keep target fresh g f) =
        productMean mass (fun xs => F (fun a : S => (xs a.val).2)
          (∑ a, if distinctHit left right (xs a) = some false then 1 else 0)
          (∑ a, if distinctHit left right (xs a) = some true then 1 else 0)) := by
      apply productMean_eq_on_support hm
      intro xs hs
      have ho (a : Fin q) : 0 < law.mass a (xs a).1 := pos_of_mul_pos_left (hs a) (uniformLeafRank_nonneg _)
      rw [maskedActualValue_eq_retained law digits keep fresh g f xs ho]
      simp only [observedPairValue, if_pos hd, F, pairHitCount, left, right, distinctHit_left, distinctHit_right _ _ hd]
      rfl
    rw [hEq]
    have hF₁ (ls : S → LeafRank) (w : ℕ) : Monotone (fun v => F ls v w) := by
      intro a b hab
      unfold F
      split_ifs
      · exact hf₁ w _ hab
      · exact le_rfl
    have hF₂ (ls : S → LeafRank) (v : ℕ) : Monotone (F ls v) := by
      intro a b hab
      unfold F
      split_ifs
      · exact hf₂ v _ hab
      · exact le_rfl
    refine (distinct_owner_cohort_le law h0 h1 S side hActive isHot hOutside fresh hd F hF₁ hF₂).trans_eq ?_
    congr 1
    funext ls
    change _ = (if retainedCovers digits keep target side fresh ls then _ else 0)
    by_cases hc : retainedCovers digits keep target side fresh ls
    · rw [if_pos hc, if_pos hd]
      simp only [if_pos hc, F, distinctHit_left, distinctHit_right _ _ hd, hit]
      rfl
    · rw [if_neg hc]
      simp only [if_neg hc, F, pairAverage_const]
  · have hEq : productMean mass (maskedActualValue digits keep target fresh g f) =
        productMean mass (fun xs => G (fun a : S => (xs a.val).2)
          (∑ a, if nextOwner (xs a).1 (xs a).2.1 = left then 1 else 0)) := by
      apply productMean_eq_on_support hm
      intro xs hs
      have ho (a : Fin q) : 0 < law.mass a (xs a).1 := pos_of_mul_pos_left (hs a) (uniformLeafRank_nonneg _)
      rw [maskedActualValue_eq_retained law digits keep fresh g f xs ho]
      simp only [observedPairValue, if_neg hd, G, pairHitCount, left]
      rfl
    rw [hEq]
    have hG (ls : S → LeafRank) : Monotone (G ls) := by
      intro a b hab
      unfold G
      split_ifs
      · exact hg hab
      · exact le_rfl
    refine (coalesced_owner_cohort_le law h0 h1 S side hActive isHot hOutside 0 (fresh 0).1 G hG).trans_eq ?_
    congr 1
    funext ls
    change _ = (if retainedCovers digits keep target side fresh ls then _ else 0)
    by_cases hc : retainedCovers digits keep target side fresh ls
    · rw [if_pos hc, if_neg hd]
      simp only [if_pos hc, G, hit]
      rfl
    · rw [if_neg hc]
      simp only [if_neg hc, G, average_const]

end ShrincsGolfCandidate.Bgs4.Ext2899.D180
