-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.GuardedRoots
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 40000
section
namespace A156.MatchCheck
theorem s2_0 : check 5 6502 1305550 1835414 4080 1012 50=true:=by rw [← checkFast_eq]; decide +kernel
end A156.MatchCheck
end
