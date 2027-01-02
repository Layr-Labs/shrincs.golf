-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.GuardedRoots
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000
section
namespace A156.MatchCheck
theorem s0_0 : check 5 6142 1165845 1715265 4079 926 39=true:=by rw [← checkFast_eq]; decide +kernel
end A156.MatchCheck
end
