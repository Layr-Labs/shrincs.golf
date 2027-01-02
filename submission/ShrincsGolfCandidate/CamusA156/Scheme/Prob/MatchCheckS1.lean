-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.GuardedRoots
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000
section
namespace A156.MatchCheck
theorem s1_0 : check 6 7748 927074 1005637 4072 585 46=true:=by rw [← checkFast_eq]; decide +kernel
end A156.MatchCheck
end
