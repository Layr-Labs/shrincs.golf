import ShrincsGolfCandidate.RhoB2.DeBruijnObservations

/-! Conditional owner laws after the observations of a single-target coverage experiment. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ

open ShrincsGolfCandidate.RhoB2.DeBruijn
open TransitionAverage
open scoped BigOperators
set_option maxRecDepth 8192

abbrev Owner := Fin 128

def nextOwner (owner : Owner) (leaf : Fin 32) : Owner :=
  ⟨OwnerTransition.next owner.val leaf, OwnerTransition.next_lt owner.val leaf⟩

/-- An independent owner law with fixed membership in the target owner.
    The remaining information on each outside owner bounds a tag match by a quarter. -/
structure OwnerLaw (q : ℕ) (target : Owner) where
  active : Finset (Fin q)
  mass : Fin q → Owner → ℚ
  mass_nonneg : ∀ a x, 0 ≤ mass a x
  mass_sum : ∀ a, ∑ x, mass a x = 1
  support : ∀ a x, 0 < mass a x → (x = target ↔ a ∈ active)
  tag_bound : ∀ a ∉ active,
    (∑ x : Owner, if OwnerTransition.tag x.val = OwnerTransition.tag target.val then mass a x else 0) ≤ 1 / 4

def observedHits {q : ℕ} (seen : Fin q → Observation) : Finset (Fin q) :=
  Finset.univ.filter (fun a => (seen a).hit = true)

theorem uniformLeafRank_nonneg (x : LeafRank) : 0 ≤ uniformMass LeafRank x := by
  unfold uniformMass
  positivity

theorem uniformMass_total {α : Type*} [Fintype α] [Nonempty α] :
    ∑ x : α, uniformMass α x = 1 := by
  simp only [uniformMass, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_pos.ne')

noncomputable def posteriorMass (record : Bool) (owner target : Owner) (leaf : Fin 32) (b : Observation)
    (x : Owner) : ℚ :=
  observationMass (conditionalMass (uniformMass LeafRank) (observe record owner.val target.val leaf) b)
    (fun lr => nextOwner owner lr.1) x

theorem posteriorMass_nonneg (record : Bool) (owner target : Owner) (leaf : Fin 32) (b : Observation)
    (x : Owner) : 0 ≤ posteriorMass record owner target leaf b x :=
  observationMass_nonneg (conditionalMass_nonneg uniformLeafRank_nonneg _ _) _ _

theorem posteriorMass_sum (record : Bool) (owner target : Owner) (leaf : Fin 32) (b : Observation)
    (hb : 0 < observationMass (uniformMass LeafRank) (observe record owner.val target.val leaf) b) :
    ∑ x : Owner, posteriorMass record owner target leaf b x = 1 := by
  simp only [posteriorMass, observationMass_sum]
  exact conditionalMass_sum uniformLeafRank_nonneg _ _ hb

theorem posteriorMass_support (record : Bool) (owner target : Owner) (leaf : Fin 32) (b : Observation)
    (hr : record = true → owner = target) {x : Owner}
    (hx : 0 < posteriorMass record owner target leaf b x) :
    x = nextOwner target leaf ↔ b.hit = true := by
  classical
  by_contra hn
  have hz : posteriorMass record owner target leaf b x = 0 := by
    unfold posteriorMass observationMass
    apply Finset.sum_eq_zero
    intro lr _
    unfold conditionalMass
    split_ifs with hnext hObs
    · exfalso
      apply hn
      rw [← hObs, observe_isHit record owner.val target.val leaf lr (fun h => congrArg Fin.val (hr h)), ← hnext]
      exact Fin.ext_iff
    · rfl
    · rfl
  rw [hz] at hx
  exact lt_irrefl _ hx

/-- A target's current local coverage observation leaves an independent
    owner law satisfying the cold tag bound for the next layer. -/
noncomputable def posteriorLaw {q : ℕ} (record : Fin q → Bool) (priorOwner : Fin q → Owner)
    (target : Owner) (leaf : Fin 32) (seen : Fin q → Observation)
    (hr : ∀ a, record a = true → priorOwner a = target)
    (hs : ∀ a, 0 < observationMass (uniformMass LeafRank) (observe (record a) (priorOwner a).val target.val leaf) (seen a)) :
    OwnerLaw q (nextOwner target leaf) where
  active := observedHits seen
  mass a := posteriorMass (record a) (priorOwner a) target leaf (seen a)
  mass_nonneg a := posteriorMass_nonneg _ _ _ _ _
  mass_sum a := posteriorMass_sum _ _ _ _ _ (hs a)
  support a x hx := by
    rw [posteriorMass_support _ _ _ _ _ (hr a) hx]
    simp [observedHits]
  tag_bound a ha := by
    have hMiss : (seen a).hit = false := by simpa [observedHits] using ha
    simp only [posteriorMass, observationMass_event]
    exact conditional_cold_tag_le (record a) (priorOwner a).val target.val leaf (seen a) hMiss (hs a)

theorem tagMass_next (p : Owner → ℚ) (target : Owner) (leaf : Fin 32) :
    (∑ z : Owner × LeafRank, if nextOwner z.1 z.2.1 = nextOwner target leaf
      then p z.1 * uniformMass LeafRank z.2 else 0) =
        (∑ x : Owner, if OwnerTransition.tag x.val = OwnerTransition.tag target.val then p x else 0) / 32 := by
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro own _
  simp only [nextOwner, Fin.mk.injEq, OwnerTransition.next_eq_iff]
  by_cases htag : OwnerTransition.tag own.val = OwnerTransition.tag target.val
  · simp only [htag, ↓reduceIte, true_and]
    have hmul :
        (∑ x : LeafRank, if x.1 = leaf then p own * uniformMass LeafRank x else 0) =
          p own * ∑ x : LeafRank, if x.1 = leaf then uniformMass LeafRank x else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> simp
    rw [hmul, uniformMass_event]
    have hcard : (Finset.univ.filter (fun x : LeafRank => x.1 = leaf)).card = 1120 := by
      have hset : Finset.univ.filter (fun x : LeafRank => x.1 = leaf) =
          {leaf} ×ˢ (Finset.univ : Finset (Fin BGS_NK)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_singleton, and_true]
      rw [hset, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ, Fintype.card_fin]
      rfl
    rw [hcard]
    norm_num [LeafRank, Fintype.card_prod, BGS_NK, div_eq_mul_inv]
  · simp [htag]

theorem OwnerLaw.coldHit_le {q : ℕ} {target : Owner} (law : OwnerLaw q target) (leaf : Fin 32)
    {a : Fin q} (ha : a ∉ law.active) :
    (∑ z : Owner × LeafRank, if nextOwner z.1 z.2.1 = nextOwner target leaf
      then law.mass a z.1 * uniformMass LeafRank z.2 else 0) ≤ 1 / 128 := by
  rw [tagMass_next]
  exact (div_le_div_of_nonneg_right (law.tag_bound a ha) (by norm_num : (0 : ℚ) ≤ 32)).trans_eq (by norm_num)

theorem OwnerLaw.anyHit_le {q : ℕ} {target : Owner} (law : OwnerLaw q target) (leaf : Fin 32) (a : Fin q) :
    (∑ z : Owner × LeafRank, if nextOwner z.1 z.2.1 = nextOwner target leaf
      then law.mass a z.1 * uniformMass LeafRank z.2 else 0) ≤ 1 / 32 := by
  rw [tagMass_next]
  apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℚ) ≤ 32)
  rw [← law.mass_sum a]
  exact Finset.sum_le_sum fun x _ => by split_ifs <;> first | exact le_rfl | exact law.mass_nonneg _ _

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ
