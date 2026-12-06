import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairLawV5

/-! Separate the exact retained hits from the independent free-prior entries. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180

open Occ TransitionAverage
open ShrincsGolfCandidate.RhoB2.DeBruijn
open scoped BigOperators

/-- Average the exact hits at the retained owners and bound the two
    distinct successor counts of the free priors. -/
theorem distinct_owner_cohort_le {q : ℕ} {target : Fin 2 → Owner} {coldTag : ℚ}
    (law : PairOwnerLaw q target coldTag) (h0 : 0 ≤ coldTag) (h1 : coldTag ≤ 1)
    (S : Finset (Fin q)) (side : {a // a ∈ S} → Fin 2)
    (hActive : ∀ a : {a // a ∈ S}, a.val ∈ law.active (side a))
    (isHot : {a // a ∉ S} → Prop) [DecidablePred isHot]
    [Fintype {a // isHot a}] [Fintype {a // ¬ isHot a}]
    (hOutside : ∀ (a : {a // a ∉ S}), ¬ isHot a → a.val ∉ law.hot ∧ ∀ i, a.val ∉ law.active i)
    (fresh : Fin 2 → LeafRank)
    (hd : nextOwner (target 0) (fresh 0).1 ≠ nextOwner (target 1) (fresh 1).1)
    (G : ({a // a ∈ S} → LeafRank) → ℕ → ℕ → ℚ)
    (hg₁ : ∀ xs b, Monotone (fun a => G xs a b)) (hg₂ : ∀ xs a, Monotone (G xs a)) :
    let hit := distinctHit (nextOwner (target 0) (fresh 0).1) (nextOwner (target 1) (fresh 1).1)
    let count (xs : {a // a ∈ S} → LeafRank) (bit : Bool) :=
      ∑ a : {a // a ∈ S}, if hit (target (side a), xs a) = some bit then 1 else 0
    productMean (fun a (z : Owner × LeafRank) => law.mass a z.1 * uniformMass LeafRank z.2)
      (fun z => G (fun a => (z a.val).2) (∑ a, if hit (z a) = some false then 1 else 0)
        (∑ a, if hit (z a) = some true then 1 else 0)) ≤
    productMean (fun _ : {a // a ∈ S} => uniformMass LeafRank) (fun xs =>
      pairAverage (Fintype.card {a // isHot a}) (fun _ => 1 / 32) (fun x y =>
        pairAverage (Fintype.card {a // ¬ isHot a}) (fun _ => coldTag / 32)
          (fun i j => G xs (count xs false + x + i) (count xs true + y + j)))) := by
  classical
  let hit := distinctHit (nextOwner (target 0) (fresh 0).1) (nextOwner (target 1) (fresh 1).1)
  let U := {a // a ∈ S}
  let V := {a // a ∉ S}
  let splice (xs : U → LeafRank) (zs : V → Owner × LeafRank) (a : Fin q) :=
    if h : a ∈ S then (target (side ⟨a, h⟩), xs ⟨a, h⟩) else zs ⟨a, h⟩
  let count (xs : U → LeafRank) (bit : Bool) :=
    ∑ a : U, if hit (target (side a), xs a) = some bit then (1 : ℕ) else 0
  have hcount (xs : U → LeafRank) (zs : V → Owner × LeafRank) (bit : Bool) :
      (∑ a, if hit (splice xs zs a) = some bit then (1 : ℕ) else 0) =
        count xs bit + ∑ a : V, if hit (zs a) = some bit then 1 else 0 := by
    rw [sum_split (fun a => a ∈ S)]
    apply congrArg₂ (· + ·)
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp only [splice, dif_pos a.property]
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp only [splice, dif_neg a.property]
  have hx (xs : U → LeafRank) (zs : V → Owner × LeafRank) : (fun a : U => (splice xs zs a.val).2) = xs := by
    funext a
    simp only [splice, dif_pos a.property] <;> rfl
  change _ ≤ productMean (fun _ : U => uniformMass LeafRank) _
  rw [law.split_retained_prior_mean S side hActive]
  change productMean (fun _ : U => uniformMass LeafRank) (fun xs =>
    productMean (fun a : V => fun z : Owner × LeafRank => law.mass a.val z.1 * uniformMass LeafRank z.2)
      (fun zs => G (fun a : U => (splice xs zs a.val).2)
        (∑ a, if hit (splice xs zs a) = some false then 1 else 0)
        (∑ a, if hit (splice xs zs a) = some true then 1 else 0))) ≤ _
  apply productMean_mono (fun _ => uniformLeafRank_nonneg)
  intro xs
  simp only [hx, hcount]
  apply distinct_transitions_mixed_le (fun a : V => law.mass a.val)
    (fun a => law.mass_nonneg a.val) (fun a => law.mass_total a.val)
    isHot (target 0) (target 1) (fresh 0).1 (fresh 1).1 hd coldTag h0 h1 _ (G xs) (hg₁ xs) (hg₂ xs)
  intro a ha t ht
  obtain ⟨hHot, hActive'⟩ := hOutside a ha
  rcases Finset.mem_insert.mp ht with rfl | ht
  · exact law.cold_tag a.val hHot hActive' 0
  · rw [Finset.mem_singleton.mp ht]
    exact law.cold_tag a.val hHot hActive' 1

/-- Bound the free-prior hits when both target transitions lead to the
    same successor, retaining the exact local hit count. -/
theorem coalesced_owner_cohort_le {q : ℕ} {target : Fin 2 → Owner} {coldTag : ℚ}
    (law : PairOwnerLaw q target coldTag) (h0 : 0 ≤ coldTag) (h1 : coldTag ≤ 1)
    (S : Finset (Fin q)) (side : {a // a ∈ S} → Fin 2)
    (hActive : ∀ a : {a // a ∈ S}, a.val ∈ law.active (side a))
    (isHot : {a // a ∉ S} → Prop) [DecidablePred isHot]
    [Fintype {a // isHot a}] [Fintype {a // ¬ isHot a}]
    (hOutside : ∀ (a : {a // a ∉ S}), ¬ isHot a → a.val ∉ law.hot ∧ ∀ i, a.val ∉ law.active i)
    (i : Fin 2) (leaf : Fin 32)
    (G : ({a // a ∈ S} → LeafRank) → ℕ → ℚ) (hg : ∀ xs, Monotone (G xs)) :
    let hit (z : Owner × LeafRank) := nextOwner z.1 z.2.1 = nextOwner (target i) leaf
    let count (xs : {a // a ∈ S} → LeafRank) :=
      ∑ a : {a // a ∈ S}, if hit (target (side a), xs a) then 1 else 0
    productMean (fun a (z : Owner × LeafRank) => law.mass a z.1 * uniformMass LeafRank z.2)
      (fun z => G (fun a => (z a.val).2) (∑ a, if hit (z a) then 1 else 0)) ≤
    productMean (fun _ : {a // a ∈ S} => uniformMass LeafRank) (fun xs =>
      average (1 / 32) (Fintype.card {a // isHot a}) (fun x =>
        average (coldTag / 32) (Fintype.card {a // ¬ isHot a}) (fun y => G xs (count xs + x + y)))) := by
  classical
  let hit (z : Owner × LeafRank) := nextOwner z.1 z.2.1 = nextOwner (target i) leaf
  let U := {a // a ∈ S}
  let V := {a // a ∉ S}
  let splice (xs : U → LeafRank) (zs : V → Owner × LeafRank) (a : Fin q) :=
    if h : a ∈ S then (target (side ⟨a, h⟩), xs ⟨a, h⟩) else zs ⟨a, h⟩
  let count (xs : U → LeafRank) := ∑ a : U, if hit (target (side a), xs a) then (1 : ℕ) else 0
  have hcount (xs : U → LeafRank) (zs : V → Owner × LeafRank) :
      (∑ a, if hit (splice xs zs a) then (1 : ℕ) else 0) = count xs + ∑ a : V, if hit (zs a) then 1 else 0 := by
    rw [sum_split (fun a => a ∈ S)]
    apply congrArg₂ (· + ·)
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp only [splice, dif_pos a.property]
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp only [splice, dif_neg a.property]
  have hx (xs : U → LeafRank) (zs : V → Owner × LeafRank) : (fun a : U => (splice xs zs a.val).2) = xs := by
    funext a
    simp only [splice, dif_pos a.property] <;> rfl
  change _ ≤ productMean (fun _ : U => uniformMass LeafRank) _
  rw [law.split_retained_prior_mean S side hActive]
  change productMean (fun _ : U => uniformMass LeafRank) (fun xs =>
    productMean (fun a : V => fun z : Owner × LeafRank => law.mass a.val z.1 * uniformMass LeafRank z.2)
      (fun zs => G (fun a : U => (splice xs zs a.val).2) (∑ a, if hit (splice xs zs a) then 1 else 0))) ≤ _
  apply productMean_mono (fun _ => uniformLeafRank_nonneg)
  intro xs
  simp only [hx, hcount]
  apply coalesced_transitions_mixed_le (fun a : V => law.mass a.val)
    (fun a => law.mass_nonneg a.val) (fun a => law.mass_total a.val)
    isHot (target i) leaf coldTag h0 h1 _ (G xs) (hg xs)
  intro a ha
  obtain ⟨hHot, hActive'⟩ := hOutside a ha
  exact law.cold_tag a.val hHot hActive' i

end ShrincsGolfCandidate.Bgs4.Ext2899.D180
