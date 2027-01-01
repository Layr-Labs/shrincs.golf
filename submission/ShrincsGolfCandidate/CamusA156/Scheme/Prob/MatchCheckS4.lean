-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.GuardedRoots
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000
section
namespace A156.MatchCheck
theorem s4_0 : check 6 6761 706166 846089 4070 514 33=true:=by decide +kernel
end A156.MatchCheck
end
