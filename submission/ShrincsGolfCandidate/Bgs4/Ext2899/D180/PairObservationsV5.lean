import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccConditionV5
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairTransitionsV5

/-! Observations that retain the exact two-target layer coverage event. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180

open Occ TransitionAverage
open ShrincsGolfCandidate.RhoB2.DeBruijn
open scoped BigOperators

abbrev PairObservation := Observation × Observation

noncomputable def observePair {q : ℕ} (owners : Fin q → Owner)
    (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank) (a : Fin q) (x : LeafRank) : PairObservation :=
  (observeAt owners (target 0) (fresh 0) a x, observeAt owners (target 1) (fresh 1) a x)

def pairObservationCovers {q : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits)
    (owners : Fin q → Owner) (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank)
    (seen : Fin q → PairObservation) : Prop :=
  coversObservation digits owners (target 0) (fresh 0).2 (fun a => (seen a).1) ∧
    coversObservation digits owners (target 1) (fresh 1).2 (fun a => (seen a).2)

noncomputable instance {q : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits)
    (owners : Fin q → Owner) (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank)
    (seen : Fin q → PairObservation) : Decidable (pairObservationCovers digits owners target fresh seen) :=
  Classical.propDecidable _

theorem pairObservationCovers_iff {q : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits)
    (owners : Fin q → Owner) (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank)
    (prior : Fin q → LeafRank) :
    pairObservationCovers digits owners target fresh (fun a => observePair owners target fresh a (prior a)) ↔
      coversLayer digits (fun a => (owners a).val) (fun t => (target t).val) prior fresh := by
  have hl := coversObservation_iff digits owners (target 0) (fresh 0) prior
  have hr := coversObservation_iff digits owners (target 1) (fresh 1) prior
  simp only [pairObservationCovers, observePair, hl, hr, coversLayer, Fin.forall_fin_two, coversOne, Fin.ext_iff]

theorem pairObservationCovers_hit {q : ℕ} {digits : Fin BGS_NK → Codebook.BgsDigits}
    {owners : Fin q → Owner} {target : Fin 2 → Owner} {fresh : Fin 2 → LeafRank} {seen : Fin q → PairObservation}
    (h : pairObservationCovers digits owners target fresh seen) :
    (observedHits (fun a => (seen a).1)).Nonempty ∧
      (observedHits (fun a => (seen a).2)).Nonempty :=
  ⟨coversObservation_hit h.1, coversObservation_hit h.2⟩

/-- Two misses from a prior outside both active owners retain precisely a
    restriction on the leaf coordinate. The rank remains unrestricted. -/
theorem observePair_cold_miss {q : ℕ} (owners : Fin q → Owner)
    (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank) (a : Fin q) (x : LeafRank)
    (h₁ : owners a ≠ target 0) (h₂ : owners a ≠ target 1) :
    observePair owners target fresh a x = (.inr false, .inr false) ↔
      missesBoth (owners a) (target 0) (target 1) (fresh 0).1 (fresh 1).1 x.1 = true := by
  rw [missesBoth_spec]
  simp only [observePair, observeAt, h₁, h₂, decide_false, observe, Prod.mk.injEq,
    Bool.false_eq_true, if_false, Sum.inr.injEq, child, nextOwner, ne_eq, Fin.ext_iff]
  exact and_congr decide_eq_false_iff_not decide_eq_false_iff_not

theorem pairMiss_cold_tag_le {β : Type*} [DecidableEq β] (obs : LeafRank → β) (b : β)
    (prior : Owner) (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank)
    (hobs : ∀ x : LeafRank, obs x = b ↔ missesBoth prior (target 0) (target 1) (fresh 0).1 (fresh 1).1 x.1 = true)
    (i : Fin 2) :
    (∑ x : LeafRank, if OwnerTransition.tag (nextOwner prior x.1).val =
        OwnerTransition.tag (nextOwner (target i) (fresh i).1).val
      then conditionalMass (uniformMass LeafRank) obs b x else 0) ≤ 8 / 31 := by
  let m := missesBoth prior (target 0) (target 1) (fresh 0).1 (fresh 1).1
  have hobs' (x : LeafRank) : obs x = b ↔ m x.1 = true := hobs x
  let u := uniformMass (Fin 32)
  let v := uniformMass (Fin BGS_NK)
  letI : Nonempty (Fin BGS_NK) := ⟨⟨0, by decide⟩⟩
  have hv : ∑ r, v r = 1 := uniformMass_total
  have hu (x : LeafRank) : uniformMass LeafRank x = u x.1 * v x.2 := by
    simp [uniformMass, Fintype.card_prod, Nat.cast_mul, u, v, mul_comm]
  have hmass : observationMass (uniformMass LeafRank) obs b = observationMass u m true := by
    simp only [observationMass, hobs', hu]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hm : m l = true
    · simp only [hm, if_true, ← Finset.mul_sum, hv, mul_one]
    · simp [hm]
  have hp (x : LeafRank) :
      conditionalMass (uniformMass LeafRank) obs b x = conditionalMass u m true x.1 * v x.2 := by
    simp only [conditionalMass, hobs', hmass, hu]
    split_ifs
    · ring
    · exact (zero_mul _).symm
  let E (l : Fin 32) := OwnerTransition.tag (nextOwner prior l).val =
      OwnerTransition.tag (nextOwner (target i) (fresh i).1).val
  have he : (∑ x : LeafRank, if E x.1 then conditionalMass (uniformMass LeafRank) obs b x else 0) =
      ∑ l : Fin 32, if E l then conditionalMass u m true l else 0 := by
    simp only [hp]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : E l
    · simp only [h, if_true, ← Finset.mul_sum, hv, mul_one]
    · simp [h]
  change (∑ x : LeafRank, if E x.1 then conditionalMass (uniformMass LeafRank) obs b x else 0) ≤ _
  rw [he]
  fin_cases i
  · exact missesBoth_conditional_tag_le prior (target 0) (target 1) (fresh 0).1 (fresh 1).1
  · have hm : m = missesBoth prior (target 1) (target 0) (fresh 1).1 (fresh 0).1 :=
      missesBoth_comm _ _ _ _ _
    rw [hm]
    exact missesBoth_conditional_tag_le prior (target 1) (target 0) (fresh 1).1 (fresh 0).1

/-- A prior outside both observed owners has the cold tag bound after
    missing both successors, averaged over its leaf and rank. -/
theorem observePair_cold_tag_le {q : ℕ} (owners : Fin q → Owner)
    (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank) (a : Fin q)
    (h₁ : owners a ≠ target 0) (h₂ : owners a ≠ target 1) (i : Fin 2) :
    (∑ x : LeafRank, if OwnerTransition.tag (nextOwner (owners a) x.1).val =
        OwnerTransition.tag (nextOwner (target i) (fresh i).1).val
      then conditionalMass (uniformMass LeafRank) (observePair owners target fresh a) (.inr false, .inr false) x
      else 0) ≤ 8 / 31 :=
  pairMiss_cold_tag_le _ _ _ _ _ (fun x => observePair_cold_miss owners target fresh a x h₁ h₂) i

end ShrincsGolfCandidate.Bgs4.Ext2899.D180
