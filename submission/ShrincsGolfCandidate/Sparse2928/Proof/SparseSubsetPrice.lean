import ShrincsGolfCandidate.Sparse2928.Proof.SparseForecast
namespace ShrincsGolfCandidate.Sparse2928.Numeric.SubsetPrice
open ShrincsGolfCandidate.Sparse2928.Numeric ShrincsGolfCandidate.Sparse2928.Numeric.Forecast
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def anchored (q : Nat) : Nat := if q≤66 then predicted q else min unit
  (ceilDiv (predicted 66*chooseFast q 66) (chooseFast (q-54) 12))
def upper := sum 114 (fun q=>round (mass q*anchored q))+tail

theorem checked_upper : upper=9852771977395581573705527073621469 := by decide +kernel
theorem priced :
    (2^85 * 1190^10 * 442 : Nat)*9562215499481*upper*2^128≤2^256*unit := by
  rw [checked_upper]
  decide +kernel
end ShrincsGolfCandidate.Sparse2928.Numeric.SubsetPrice
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.SubsetPrice.priced
