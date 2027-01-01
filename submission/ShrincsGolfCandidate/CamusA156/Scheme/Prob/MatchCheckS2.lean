-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.GuardedRoots
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000
section
namespace A156.MatchCheck
theorem s2_0 : check 5 7044 1533399 2013115 4081 1103 51=true:=by rw [← checkFast_eq]; decide +kernel
end A156.MatchCheck
end
