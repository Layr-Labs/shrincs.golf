-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RootPages
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 110000
namespace A156.VerifyWalk.Ranks
theorem guard_0_1536 : page 0 8 1536 512=true:=by
 decide +kernel
theorem guard_0_3584 : page 0 21 3584 512=true:=by
 decide +kernel
theorem guard_0_5632 : page 0 43 5632 113=true:=by
 decide +kernel
theorem guard_1_1024 : page 1 4 1024 512=true:=by
 decide +kernel
theorem guard_1_3072 : page 1 17 3072 512=true:=by
 decide +kernel
theorem guard_1_5120 : page 1 36 5120 512=true:=by
 decide +kernel
end A156.VerifyWalk.Ranks
