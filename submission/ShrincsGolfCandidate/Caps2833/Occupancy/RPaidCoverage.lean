import ShrincsGolfCandidate.Caps2833.Occupancy.RGlobalInvoices
import ShrincsGolfCandidate.Caps2833.Occupancy.RLive1J6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.Tape
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccFirewall
open F5Caps2833.WeightedMass F5Caps2839.BiasedLaw
theorem selected_price (pick:(Fin life→Hit)→BitVec 256→List Receipt) (sub:∀h u,pick h u⊆pool life h):
 umean (Fin life→Hit) (selectedCharge pick)≤F5Caps2833.Fees.parentFee*F5Caps2833.Fees.occupancy/1390:=
 selected_price_of_numeric pick sub Replay.real_submitted_local_prices GlobalInvoices.bounded
#print axioms selected_price
end F5Caps2833.Occupancy.Tape
