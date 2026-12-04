import ShrincsGolfCandidate.Sparse2928.Proof.SparseWorldThinning
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSubsetPrice
import ShrincsGolfCandidate.Sparse2928.Proof.SparseTableSpec
namespace ShrincsGolfCandidate.Sparse2928.SampleTape
open ShrincsGolfCandidate.Sparse2928
open Numeric Numeric.Forecast Numeric.SubsetPrice RationalUnits
open ShrincsGolfCandidate.Bgs4.Security.BgsOccupancy (divCeil_spec)
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
attribute [local irreducible] Numeric.inside Forecast.predicted
variable {I : Type*} [Fintype I]

theorem low_price (cert : TableCert) (forecast : Forecast.Valid) (u : Finset I) (pos : Position) (hq : u.card≤66) :
    namedBody (I:=u) pos≤ interp (predicted u.card) := by
  rw [←forecast u.card (by omega)]
  simpa only [Fintype.card_coe] using named_numeric (I:=u) cert pos

end ShrincsGolfCandidate.Sparse2928.SampleTape
#print axioms ShrincsGolfCandidate.Sparse2928.SampleTape.low_price
