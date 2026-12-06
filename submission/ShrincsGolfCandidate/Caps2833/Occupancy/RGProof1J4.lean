import ShrincsGolfCandidate.Caps2833.Occupancy.StreamLaw
import ShrincsGolfCandidate.Caps2833.Occupancy.PackedCap
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK1J3A48
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK1J5A48
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK1J7A48
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK1J9A48

set_option Elab.async false

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.PKernel1J4
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
theorem bounded (q:Nat) (h:q≤63):KernelCorrect q (certifiedKernel true 4 q) Light.Bank1J4.cols:=by
  apply kernel_from_stream true 4 q (by omega) (Replay.every_weights_cap true ⟨4,by decide⟩) Light.Bank1J4.rows Light.Bank1J4.cols
  intro z hz m hm;exact Light.Bank1J4.bounded z (by omega) m hm
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.PKernel1J4
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.PKernel1J5
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
theorem bounded (q:Nat) (h:q≤63):KernelCorrect q (certifiedKernel true 5 q) Light.Bank1J5.cols:=by
  apply kernel_from_stream true 5 q (by omega) (Replay.every_weights_cap true ⟨5,by decide⟩) Light.Bank1J5.rows Light.Bank1J5.cols
  intro z hz m hm;exact Light.Bank1J5.bounded z (by omega) m hm
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.PKernel1J5
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.PKernel1J6
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
theorem bounded (q:Nat) (h:q≤63):KernelCorrect q (certifiedKernel true 6 q) Light.Bank1J6.cols:=by
  apply kernel_from_stream true 6 q (by omega) (Replay.every_weights_cap true ⟨6,by decide⟩) Light.Bank1J6.rows Light.Bank1J6.cols
  intro z hz m hm;exact Light.Bank1J6.bounded z (by omega) m hm
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.PKernel1J6
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.PKernel1J7
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
theorem bounded (q:Nat) (h:q≤63):KernelCorrect q (certifiedKernel true 7 q) Light.Bank1J7.cols:=by
  apply kernel_from_stream true 7 q (by omega) (Replay.every_weights_cap true ⟨7,by decide⟩) Light.Bank1J7.rows Light.Bank1J7.cols
  intro z hz m hm;exact Light.Bank1J7.bounded z (by omega) m hm
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.PKernel1J7
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.PKernel1J8
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
theorem bounded (q:Nat) (h:q≤63):KernelCorrect q (certifiedKernel true 8 q) Light.Bank1J8.cols:=by
  apply kernel_from_stream true 8 q (by omega) (Replay.every_weights_cap true ⟨8,by decide⟩) Light.Bank1J8.rows Light.Bank1J8.cols
  intro z hz m hm;exact Light.Bank1J8.bounded z (by omega) m hm
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.PKernel1J8
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.PKernel1J9
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
theorem bounded (q:Nat) (h:q≤63):KernelCorrect q (certifiedKernel true 9 q) Light.Bank1J9.cols:=by
  apply kernel_from_stream true 9 q (by omega) (Replay.every_weights_cap true ⟨9,by decide⟩) Light.Bank1J9.rows Light.Bank1J9.cols
  intro z hz m hm;exact Light.Bank1J9.bounded z (by omega) m hm
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.PKernel1J9
end
