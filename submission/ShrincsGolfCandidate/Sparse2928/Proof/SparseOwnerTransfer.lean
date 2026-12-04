import ShrincsGolfCandidate.Sparse2928.Proof.SparseFinalPrice
namespace ShrincsGolfCandidate.Sparse2928.SampleTape
open scoped BigOperators
open ShrincsGolfCandidate.Bgs4.Security.BgsOccupancy (binomPmf average)
attribute [local instance] Classical.decEq Classical.propDecidable
variable {I : Type*} [Fintype I]

theorem inner_history (a : LocalPrices I) (rs : List Rounds) (p : I→Owner) (t : Owner) :
    inner rs p t=history endMass (rs.map fun _=>middleModel a) p t := by
  induction rs generalizing p t with
  | nil => rfl
  | cons s rs ih =>
    simp only [inner,List.map_cons,history]
    change umean _ _=nibbleMean _
    unfold nibbleMean
    change (16:ℚ)⁻¹ * ∑e:Nibble,_ = _
    congr 1
    apply Finset.sum_congr rfl;intro e _
    rw [nibble_uniform]
    apply digitMean_congr;intro r
    rw [ih]
    rfl

/-- A literal finite-history registry event is dominated by the numerical
owner kernel and a separate degree-eight leaf average. -/
theorem registered_owner_dp (a : LocalPrices I) (pos : Position) (rs : List Rounds) (p : I→Owner) (t : Owner) :
    draw rs (fun k h=>if pass pos rs p t k h then 1 else 0) ≤
      bound (Fintype.card I) (lastUpper a) (rs.map fun _=>middleModel a) (sameRecent p t).card (sameOwner p t).card := by
  rw [registered_eq_inner,inner_history a]
  exact history_le_bound _ _ (final_nonnegative a) (final_bounded a) _ p t

end ShrincsGolfCandidate.Sparse2928.SampleTape
#print axioms ShrincsGolfCandidate.Sparse2928.SampleTape.registered_owner_dp
