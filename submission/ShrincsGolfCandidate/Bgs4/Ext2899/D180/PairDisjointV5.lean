import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairRetainedV5
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairLocalV5

/-! Separate the two local experiments when both recorded owners are retained. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180

open Occ TransitionAverage
open ShrincsGolfCandidate.RhoB2.DeBruijn
open scoped BigOperators

noncomputable def cohortHits {ι : Type*} [Fintype ι] (xs : ι → LeafRank) (l : Fin 32) : ℕ :=
  ∑ a, if (xs a).1 = l then 1 else 0

theorem cohortHits_le {ι : Type*} [Fintype ι] (xs : ι → LeafRank) (l : Fin 32) :
    cohortHits xs l ≤ Fintype.card ι := by
  classical
  calc
    _ ≤ ∑ _a : ι, (1 : ℕ) := Finset.sum_le_sum fun a _ => by split_ifs <;> omega
    _ = _ := by simp

theorem cohortHits_add_le {ι : Type*} [Fintype ι] (xs : ι → LeafRank) {l l' : Fin 32} (hne : l ≠ l') :
    cohortHits xs l + cohortHits xs l' ≤ Fintype.card ι := by
  classical
  unfold cohortHits
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _a : ι, (1 : ℕ) := Finset.sum_le_sum fun a _ => by
      split_ifs with h h'
      · exact (hne (h.symm.trans h')).elim
      · decide
      · decide
      · decide
    _ = _ := by simp

theorem split_retained_hits {ι : Type*} [Fintype ι] [DecidableEq ι]
    (target : Fin 2 → Owner) (side : ι → Fin 2)
    [Fintype {a // side a = 0}] [Fintype {a // side a ≠ 0}]
    (xs : ι → LeafRank) (l l' : Fin 32) :
    let L (a : {a // side a = 0}) := xs a.val
    let R (a : {a // side a ≠ 0}) := xs a.val
    let sameTag := OwnerTransition.tag (target 0).val = OwnerTransition.tag (target 1).val
    (∑ a : ι, if nextOwner (target (side a)) (xs a).1 = nextOwner (target 0) l then (1 : ℕ) else 0) =
      cohortHits L l + (if sameTag then cohortHits R l else 0) ∧
    (∑ a : ι, if nextOwner (target (side a)) (xs a).1 = nextOwner (target 1) l' then (1 : ℕ) else 0) =
      (if sameTag then cohortHits L l' else 0) + cohortHits R l' := by
  classical
  have hr (a : {a // side a ≠ 0}) : side a.val = 1 := by
    have h := a.property
    rcases (Fin.eq_zero_or_eq_succ (side a.val)) with h0 | ⟨i, hi⟩
    · exact (h h0).elim
    · rw [Fin.fin_one_eq_zero i] at hi
      exact hi.trans (by decide : Fin.succ (0 : Fin 1) = 1)
  have tagEq (x y : Owner) (t u : Fin 32) : nextOwner x t = nextOwner y u ↔
      OwnerTransition.tag x.val = OwnerTransition.tag y.val ∧ t = u := by
    simp only [nextOwner, Fin.mk.injEq, OwnerTransition.next_eq_iff]
  constructor
  · rw [sum_split (fun a => side a = 0)]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => by simp only [a.property, tagEq, true_and]
    · by_cases h : OwnerTransition.tag (target 0).val = OwnerTransition.tag (target 1).val
      · rw [if_pos h]
        exact Finset.sum_congr rfl fun a _ => by simp only [hr, tagEq, h.symm, true_and]
      · rw [if_neg h]
        exact Finset.sum_eq_zero fun a _ => by simp only [hr, tagEq, Ne.symm h, false_and, if_false]
  · rw [sum_split (fun a => side a = 0)]
    congr 1
    · by_cases h : OwnerTransition.tag (target 0).val = OwnerTransition.tag (target 1).val
      · rw [if_pos h]
        exact Finset.sum_congr rfl fun a _ => by simp only [a.property, tagEq, h, true_and]
      · rw [if_neg h]
        exact Finset.sum_eq_zero fun a _ => by simp only [a.property, tagEq, h, false_and, if_false]
    · exact Finset.sum_congr rfl fun a _ => by simp only [hr, tagEq, true_and]

theorem retainedSide_eq_zero_iff {q : ℕ} {target : Fin 2 → Owner} {coldTag : ℚ}
    (law : PairOwnerLaw q target coldTag) {keep : Fin 2 → Bool} (a : retainedIndices law keep) :
    retainedSide law a = 0 ↔ a.val ∈ law.active 0 := by
  unfold retainedSide
  split_ifs with h <;> simp [h]

theorem retainedSide_card_both {q : ℕ} {target : Fin 2 → Owner} {coldTag : ℚ}
    (law : PairOwnerLaw q target coldTag) (hne : target 0 ≠ target 1) :
    let S := retainedIndices law (fun _ => true)
    ∀ [Fintype {a : S // retainedSide law a = 0}] [Fintype {a : S // retainedSide law a ≠ 0}],
      Fintype.card {a : S // retainedSide law a = 0} = (law.active 0).card ∧
      Fintype.card {a : S // retainedSide law a ≠ 0} = (law.active 1).card := by
  classical
  intro S _ _
  have hS : S = law.active 0 ∪ law.active 1 := rfl
  have dis := law.active_disjoint_of_target_ne hne
  let eL : {a : S // retainedSide law a = 0} ≃ law.active 0 :=
    { toFun := fun a => ⟨a.val.val, (retainedSide_eq_zero_iff law a.val).mp a.property⟩
      invFun := fun a => ⟨⟨a.val, hS.symm ▸ Finset.mem_union_left _ a.property⟩,
        (retainedSide_eq_zero_iff law _).mpr a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hR (a : S) : retainedSide law a ≠ 0 ↔ a.val ∈ law.active 1 := by
    change (¬ retainedSide law a = 0) ↔ a.val ∈ law.active 1
    rw [not_congr (retainedSide_eq_zero_iff law a)]
    constructor
    · intro h
      exact (Finset.mem_union.mp (hS ▸ a.property)).resolve_left h
    · intro h ha
      exact Finset.disjoint_left.mp dis ha h
  let eR : {a : S // retainedSide law a ≠ 0} ≃ law.active 1 :=
    { toFun := fun a => ⟨a.val.val, (hR a.val).mp a.property⟩
      invFun := fun a => ⟨⟨a.val, hS.symm ▸ Finset.mem_union_right _ a.property⟩, (hR _).mpr a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨(Fintype.card_congr eL).trans (Fintype.card_coe _),
    (Fintype.card_congr eR).trans (Fintype.card_coe _)⟩

theorem retainedHot_card_both {q : ℕ} {target : Fin 2 → Owner} {coldTag : ℚ}
    (law : PairOwnerLaw q target coldTag) :
    let S := retainedIndices law (fun _ => true)
    let C := {a // a ∉ S}
    ∀ [Fintype {a : C // a.val ∈ law.hot}] [Fintype {a : C // a.val ∉ law.hot}],
      Fintype.card {a : C // a.val ∈ law.hot} = law.hot.card ∧
      Fintype.card {a : C // a.val ∉ law.hot} = q - S.card - law.hot.card := by
  classical
  intro S C _ _
  have hS : S = law.active 0 ∪ law.active 1 := rfl
  have hOut {a : Fin q} (ha : a ∈ law.hot) : a ∉ S := by
    rw [hS, Finset.mem_union]
    exact fun h => h.elim (law.hot_outside a ha 0) (law.hot_outside a ha 1)
  let eHot : {a : C // a.val ∈ law.hot} ≃ law.hot :=
    { toFun := fun a => ⟨a.val.val, a.property⟩
      invFun := fun a => ⟨⟨a.val, hOut a.property⟩, a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eCold : {a : C // a.val ∉ law.hot} ≃ (Finset.univ \ (S ∪ law.hot) : Finset (Fin q)) :=
    { toFun := fun a => ⟨a.val.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
        (Finset.mem_union.mp h).elim a.val.property a.property⟩⟩
      invFun := fun a =>
        let ha := (Finset.mem_sdiff.mp a.property).2
        ⟨⟨a.val, fun hs => ha (Finset.mem_union_left _ hs)⟩, fun hh => ha (Finset.mem_union_right _ hh)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hD : Disjoint S law.hot := Finset.disjoint_left.mpr fun _ hs hh => hOut hh hs
  refine ⟨(Fintype.card_congr eHot).trans (Fintype.card_coe _), ?_⟩
  rw [Fintype.card_congr eCold, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_union_of_disjoint hD, Finset.card_univ, Fintype.card_fin, Nat.sub_sub]

theorem retainedCovers_both_iff {ι : Type*} {target : Fin 2 → Owner} (hne : target 0 ≠ target 1)
    (side : ι → Fin 2) (fresh : Fin 2 → LeafRank) (xs : ι → LeafRank) :
    retainedCovers Occ2899.bodyDigits (fun _ => true) target side fresh xs ↔
      (oneOwnerCoverage (fresh 0).1 (fresh 0).2 (fun a : {a // side a = 0} => xs a.val) ∧
        oneOwnerCoverage (fresh 1).1 (fresh 1).2 (fun a : {a // side a ≠ 0} => xs a.val)) := by
  have hl (a : ι) : target (side a) = target 0 ↔ side a = 0 := by
    have h : ∀ i : Fin 2, target i = target 0 ↔ i = 0 := by
      intro i
      fin_cases i <;> simp [Ne.symm hne]
    exact h (side a)
  have hr (a : ι) : target (side a) = target 1 ↔ side a ≠ 0 := by
    have h : ∀ i : Fin 2, target i = target 1 ↔ i ≠ 0 := by
      intro i
      fin_cases i <;> simp [hne]
    exact h (side a)
  simp only [retainedCovers, oneOwnerCoverage, Fin.forall_fin_two, true_implies, hl, hr, Subtype.exists]
  simp only [exists_prop]

set_option maxHeartbeats 600000 in
/-- The two retained local coverage tests use independent ranks and prior draws. -/
theorem retained_both_average_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {target : Fin 2 → Owner} (hne : target 0 ≠ target 1) (side : ι → Fin 2)
    [Fintype {a // side a = 0}] [Fintype {a // side a ≠ 0}]
    (l l' : Fin 32) (G : ℕ → ℕ → ℕ → ℕ → ℚ) :
    let L := {a // side a = 0}
    let R := {a // side a ≠ 0}
    (∑ rank : Fin BGS_NK, uniformMass (Fin BGS_NK) rank *
      ∑ rank' : Fin BGS_NK, uniformMass (Fin BGS_NK) rank' *
        productMean (fun _ : ι => uniformMass LeafRank) (fun xs =>
          if retainedCovers Occ2899.bodyDigits (fun _ => true) target side
              (Fin.cases (l, rank) (fun _ => (l', rank'))) xs then
            G (cohortHits (fun a : L => xs a.val) l) (cohortHits (fun a : L => xs a.val) l')
              (cohortHits (fun a : R => xs a.val) l') (cohortHits (fun a : R => xs a.val) l) else 0)) =
      oneOwnerCoverageMean (ι := L) l l' (fun v x => oneOwnerCoverageMean (ι := R) l' l (G v x)) := by
  classical
  let L := {a // side a = 0}
  let R := {a // side a ≠ 0}
  let p (_ : ι) := uniformMass LeafRank
  let pL (_ : L) := uniformMass LeafRank
  let pR (_ : R) := uniformMass LeafRank
  let u := uniformMass (Fin BGS_NK)
  let F (a b : Fin BGS_NK) (xs : L → LeafRank) (ys : R → LeafRank) :=
    if oneOwnerCoverage l a xs then
      if oneOwnerCoverage l' b ys then
        G (cohortHits xs l) (cohortHits xs l') (cohortHits ys l') (cohortHits ys l) else 0 else 0
  have h (a b : Fin BGS_NK) :
      productMean p (fun xs =>
        if retainedCovers Occ2899.bodyDigits (fun _ => true) target side
            (Fin.cases (l, a) (fun _ => (l', b))) xs then
          G (cohortHits (fun i : L => xs i.val) l) (cohortHits (fun i : L => xs i.val) l')
            (cohortHits (fun i : R => xs i.val) l') (cohortHits (fun i : R => xs i.val) l) else 0) =
        productMean pL (fun xs => productMean pR (F a b xs)) := by
    rw [productMean_split (fun i => side i = 0)]
    congr 1
    funext xs
    congr 1
    funext ys
    have hL : (fun i : L => if h : side i.val = 0 then xs ⟨i.val, h⟩ else ys ⟨i.val, h⟩) = xs := by
      funext i
      exact dif_pos i.property
    have hR : (fun i : R => if h : side i.val = 0 then xs ⟨i.val, h⟩ else ys ⟨i.val, h⟩) = ys := by
      funext i
      exact dif_neg i.property
    have hOne : Fin.cases (l, a) (fun _ => (l', b)) (1 : Fin 2) = (l', b) := rfl
    simp only [retainedCovers_both_iff hne side, Fin.cases_zero, hOne, F, ite_and]
    rw [hL, hR]
  unfold oneOwnerCoverageMean
  refine Finset.sum_congr rfl fun a _ => congrArg (u a * ·) ?_
  calc
    _ = ∑ b, u b * productMean pL (fun xs => productMean pR (F a b xs)) :=
      Finset.sum_congr rfl fun b _ => congrArg (u b * ·) (h a b)
    _ = ∑ b, productMean pL (fun xs => u b * productMean pR (F a b xs)) :=
      Finset.sum_congr rfl fun b _ => (productMean_mul pL (fun xs => productMean pR (F a b xs)) (u b)).symm
    _ = productMean pL (fun xs => ∑ b, u b * productMean pR (F a b xs)) :=
      (productMean_sum pL (fun b xs => u b * productMean pR (F a b xs))).symm
    _ = _ := by
      apply congrArg (productMean pL)
      funext xs
      by_cases hx : oneOwnerCoverage l a xs
      · simp only [hx, if_true, F, cohortHits]
        rfl
      · simp only [hx, if_false, F, productMean, mul_zero, Finset.sum_const_zero]

end ShrincsGolfCandidate.Bgs4.Ext2899.D180
