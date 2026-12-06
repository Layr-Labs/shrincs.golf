import ShrincsGolfCandidate.Caps2833.Occupancy.StreamLaw
import ShrincsGolfCandidate.Caps2833.Occupancy.PackedCap
import ShrincsGolfCandidate.Caps2833.Occupancy.StreamKernel
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK0J1A32
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK0J3A48
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK0J6A0
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK0J8A32
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK1J0A48
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK1J1A48
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK1J3A48

set_option Elab.async false

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.PKernel0J0
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
theorem bounded (q:Nat) (h:q≤57):KernelCorrect q (certifiedKernel false 0 q) Light.Bank0J0.cols:=by
  apply kernel_from_stream false 0 q (by omega) (Replay.every_weights_cap false ⟨0,by decide⟩) Light.Bank0J0.rows Light.Bank0J0.cols
  intro z hz m hm;exact Light.Bank0J0.bounded z (by omega) m hm
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.PKernel0J0
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.PKernel0J1
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
theorem bounded (q:Nat) (h:q≤57):KernelCorrect q (certifiedKernel false 1 q) Light.Bank0J1.cols:=by
  apply kernel_from_stream false 1 q (by omega) (Replay.every_weights_cap false ⟨1,by decide⟩) Light.Bank0J1.rows Light.Bank0J1.cols
  intro z hz m hm;exact Light.Bank0J1.bounded z (by omega) m hm
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.PKernel0J1
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.PKernel0J10
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
theorem bounded (q:Nat) (h:q≤57):KernelCorrect q (certifiedKernel false 10 q) Light.Bank0J10.cols:=by
  apply kernel_from_stream false 10 q (by omega) (Replay.every_weights_cap false ⟨10,by decide⟩) Light.Bank0J10.rows Light.Bank0J10.cols
  intro z hz m hm;exact Light.Bank0J10.bounded z (by omega) m hm
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.PKernel0J10
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.PKernel0J2
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
theorem bounded (q:Nat) (h:q≤57):KernelCorrect q (certifiedKernel false 2 q) Light.Bank0J2.cols:=by
  apply kernel_from_stream false 2 q (by omega) (Replay.every_weights_cap false ⟨2,by decide⟩) Light.Bank0J2.rows Light.Bank0J2.cols
  intro z hz m hm;exact Light.Bank0J2.bounded z (by omega) m hm
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.PKernel0J2
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.PKernel0J3
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
theorem bounded (q:Nat) (h:q≤57):KernelCorrect q (certifiedKernel false 3 q) Light.Bank0J3.cols:=by
  apply kernel_from_stream false 3 q (by omega) (Replay.every_weights_cap false ⟨3,by decide⟩) Light.Bank0J3.rows Light.Bank0J3.cols
  intro z hz m hm;exact Light.Bank0J3.bounded z (by omega) m hm
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.PKernel0J3
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.PKernel0J4
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
theorem bounded (q:Nat) (h:q≤57):KernelCorrect q (certifiedKernel false 4 q) Light.Bank0J4.cols:=by
  apply kernel_from_stream false 4 q (by omega) (Replay.every_weights_cap false ⟨4,by decide⟩) Light.Bank0J4.rows Light.Bank0J4.cols
  intro z hz m hm;exact Light.Bank0J4.bounded z (by omega) m hm
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.PKernel0J4
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.PKernel0J5
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
theorem bounded (q:Nat) (h:q≤57):KernelCorrect q (certifiedKernel false 5 q) Light.Bank0J5.cols:=by
  apply kernel_from_stream false 5 q (by omega) (Replay.every_weights_cap false ⟨5,by decide⟩) Light.Bank0J5.rows Light.Bank0J5.cols
  intro z hz m hm;exact Light.Bank0J5.bounded z (by omega) m hm
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.PKernel0J5
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.PKernel0J6
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
theorem bounded (q:Nat) (h:q≤57):KernelCorrect q (certifiedKernel false 6 q) Light.Bank0J6.cols:=by
  apply kernel_from_stream false 6 q (by omega) (Replay.every_weights_cap false ⟨6,by decide⟩) Light.Bank0J6.rows Light.Bank0J6.cols
  intro z hz m hm;exact Light.Bank0J6.bounded z (by omega) m hm
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.PKernel0J6
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.PKernel0J7
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
theorem bounded (q:Nat) (h:q≤57):KernelCorrect q (certifiedKernel false 7 q) Light.Bank0J7.cols:=by
  apply kernel_from_stream false 7 q (by omega) (Replay.every_weights_cap false ⟨7,by decide⟩) Light.Bank0J7.rows Light.Bank0J7.cols
  intro z hz m hm;exact Light.Bank0J7.bounded z (by omega) m hm
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.PKernel0J7
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.PKernel0J8
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
theorem bounded (q:Nat) (h:q≤57):KernelCorrect q (certifiedKernel false 8 q) Light.Bank0J8.cols:=by
  apply kernel_from_stream false 8 q (by omega) (Replay.every_weights_cap false ⟨8,by decide⟩) Light.Bank0J8.rows Light.Bank0J8.cols
  intro z hz m hm;exact Light.Bank0J8.bounded z (by omega) m hm
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.PKernel0J8
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.PKernel0J9
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
theorem bounded (q:Nat) (h:q≤57):KernelCorrect q (certifiedKernel false 9 q) Light.Bank0J9.cols:=by
  apply kernel_from_stream false 9 q (by omega) (Replay.every_weights_cap false ⟨9,by decide⟩) Light.Bank0J9.rows Light.Bank0J9.cols
  intro z hz m hm;exact Light.Bank0J9.bounded z (by omega) m hm
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.PKernel0J9
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.PKernel1J0
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
theorem bounded (q:Nat) (h:q≤63):KernelCorrect q (certifiedKernel true 0 q) Light.Bank1J0.cols:=by
  apply kernel_from_stream true 0 q (by omega) (Replay.every_weights_cap true ⟨0,by decide⟩) Light.Bank1J0.rows Light.Bank1J0.cols
  intro z hz m hm;exact Light.Bank1J0.bounded z (by omega) m hm
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.PKernel1J0
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.PKernel1J1
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
theorem bounded (q:Nat) (h:q≤63):KernelCorrect q (certifiedKernel true 1 q) Light.Bank1J1.cols:=by
  apply kernel_from_stream true 1 q (by omega) (Replay.every_weights_cap true ⟨1,by decide⟩) Light.Bank1J1.rows Light.Bank1J1.cols
  intro z hz m hm;exact Light.Bank1J1.bounded z (by omega) m hm
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.PKernel1J1
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.PKernel1J10
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
theorem bounded (q:Nat) (h:q≤63):KernelCorrect q (certifiedKernel true 10 q) Light.Bank1J10.cols:=by
  apply kernel_from_stream true 10 q (by omega) (Replay.every_weights_cap true ⟨10,by decide⟩) Light.Bank1J10.rows Light.Bank1J10.cols
  intro z hz m hm;exact Light.Bank1J10.bounded z (by omega) m hm
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.PKernel1J10
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.PKernel1J2
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
theorem bounded (q:Nat) (h:q≤63):KernelCorrect q (certifiedKernel true 2 q) Light.Bank1J2.cols:=by
  apply kernel_from_stream true 2 q (by omega) (Replay.every_weights_cap true ⟨2,by decide⟩) Light.Bank1J2.rows Light.Bank1J2.cols
  intro z hz m hm;exact Light.Bank1J2.bounded z (by omega) m hm
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.PKernel1J2
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.PKernel1J3
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
theorem bounded (q:Nat) (h:q≤63):KernelCorrect q (certifiedKernel true 3 q) Light.Bank1J3.cols:=by
  apply kernel_from_stream true 3 q (by omega) (Replay.every_weights_cap true ⟨3,by decide⟩) Light.Bank1J3.rows Light.Bank1J3.cols
  intro z hz m hm;exact Light.Bank1J3.bounded z (by omega) m hm
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.PKernel1J3
end
