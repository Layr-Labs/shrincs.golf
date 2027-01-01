-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.GuardedRoots
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000
section
namespace A156.MatchCheck
theorem s2_0 : check 5 7171 1477597 1118761 4092 647 51=true:=by decide +kernel
end A156.MatchCheck
end
