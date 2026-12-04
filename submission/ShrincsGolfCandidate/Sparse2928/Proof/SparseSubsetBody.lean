import ShrincsGolfCandidate.Sparse2928.Proof.SparseWorldThinning
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSubsetPrice
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSubsetLow
import ShrincsGolfCandidate.Sparse2928.Proof.SparseBodyOne
namespace ShrincsGolfCandidate.Sparse2928.SampleTape
open ShrincsGolfCandidate.Sparse2928
open Numeric Numeric.Forecast Numeric.SubsetPrice RationalUnits
open ShrincsGolfCandidate.Bgs4.Security.BgsOccupancy (divCeil_spec)
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
attribute [local irreducible] Numeric.inside Forecast.predicted
variable {I : Type*} [Fintype I]

theorem subset_body (cert : TableCert) (forecast : Forecast.Valid) (u : Finset I) (pos : Position) :
    namedBody (I:=u) pos≤ min 1 (interp (anchored u.card)) := by
  have one:=body_one (I:=u) pos
  refine le_min one ?_
  by_cases small : u.card≤66
  · simpa only [anchored,if_pos small] using low_price cert forecast u pos small
  have cap : interp unit=1 := div_self (ne_of_gt unit_pos)
  have h := filtered_probability u 66 pos (by decide) (by omega)
  have step : (∑s∈u.powersetCard 66,namedBody (I:=s) pos)≤
      (u.card.choose 66:ℚ)*interp (predicted 66) := by
    calc
      _ ≤ ∑s∈u.powersetCard 66,interp (predicted 66) := by
        apply Finset.sum_le_sum;intro s hs
        have hs':s.card=66 := (Finset.mem_powersetCard.mp hs).2
        simpa only [hs'] using low_price cert forecast s pos hs'.le
      _ = _ := by simp [Finset.card_powersetCard]
  let den:=(u.card-54).choose 12
  have dp : 0<den := Nat.choose_pos (by omega)
  have div : namedBody (I:=u) pos≤(u.card.choose 66:ℚ)*interp (predicted 66)/(den:ℚ) := by
    apply (le_div_iff₀ (by exact_mod_cast dp : (0:ℚ)<den)).2
    rw [mul_comm];exact h.trans step
  have cn := div_le_div_of_nonneg_right (divCeil_spec (predicted 66*u.card.choose 66) den dp) unit_pos.le
  have final:namedBody (I:=u) pos≤ interp (ceilDiv (predicted 66*u.card.choose 66) den) := by
    apply div.trans;apply le_trans (le_of_eq ?_) cn
    unfold interp;push_cast;ring
  simp only [anchored,if_neg small,chooseFast_eq]
  change namedBody (I:=u) pos ≤ interp (min unit (ceilDiv (predicted 66*u.card.choose 66) den))
  by_cases k : unit≤ceilDiv (predicted 66*u.card.choose 66) den
  · simpa only [min_eq_left k,cap] using one
  · simpa only [min_eq_right (le_of_lt (lt_of_not_ge k))] using final
end ShrincsGolfCandidate.Sparse2928.SampleTape
#print axioms ShrincsGolfCandidate.Sparse2928.SampleTape.subset_body
