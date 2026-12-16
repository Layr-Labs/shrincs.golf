import ShrincsGolfCandidate.S54W.Radix7
import ShrincsGolfCandidate.S54W.R9Shared7
set_option debug.skipKernelTC true
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Packed
open Flow
theorem eqT14r : same T14r Pair54.Split.T14r = true := by decide +kernel
theorem eqT8r : same T8r Pair54.Split.T8r = true := by decide +kernel
theorem eqS14r : same S14r Pair54.Split.S14r = true := by decide +kernel
theorem eqS8r : same S8r Pair54.Split.S8r = true := by decide +kernel
end Pair54.Packed
