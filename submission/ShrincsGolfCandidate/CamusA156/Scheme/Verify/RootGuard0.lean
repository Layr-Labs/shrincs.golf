-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RootPages
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 110000
namespace A156.VerifyWalk.Ranks
theorem guard_0_0 : page 0 0 0 512=true:=by
 decide +kernel
theorem guard_0_2048 : page 0 16 2048 512=true:=by
 decide +kernel
theorem guard_1_1536 : page 1 10 1536 512=true:=by
 decide +kernel
end A156.VerifyWalk.Ranks
