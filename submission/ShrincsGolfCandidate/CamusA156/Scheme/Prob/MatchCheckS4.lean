-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.GuardedRoots
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000
section
namespace A156.MatchCheck
theorem s4_0 : check 5 5011 775119 1374267 4076 747 33=true:=by rw [← checkFast_eq]; decide +kernel
end A156.MatchCheck
end
