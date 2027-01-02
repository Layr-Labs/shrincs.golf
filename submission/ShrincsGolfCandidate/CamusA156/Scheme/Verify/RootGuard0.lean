-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RootPages
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 110000
namespace A156.VerifyWalk.Ranks
theorem guard_0_0 : page 0 0 0 512=true:=by
 decide +kernel
theorem guard_0_2048 : page 0 10 2048 512=true:=by
 decide +kernel
theorem guard_0_4096 : page 0 25 4096 512=true:=by
 decide +kernel
theorem guard_1_1536 : page 1 8 1536 512=true:=by
 decide +kernel
theorem guard_1_3584 : page 1 20 3584 512=true:=by
 decide +kernel
theorem guard_1_5632 : page 1 43 5632 113=true:=by
 decide +kernel
end A156.VerifyWalk.Ranks
