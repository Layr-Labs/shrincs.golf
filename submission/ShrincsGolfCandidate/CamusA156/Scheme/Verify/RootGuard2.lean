-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RootPages
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 110000
namespace A156.VerifyWalk.Ranks
theorem guard_0_1024 : page 0 4 1024 512=true:=by
 decide +kernel
theorem guard_0_3072 : page 0 15 3072 512=true:=by
 decide +kernel
theorem guard_0_5120 : page 0 28 5120 512=true:=by
 decide +kernel
theorem guard_0_7168 : page 0 45 7168 512=true:=by
 decide +kernel
theorem guard_0_9216 : page 0 75 9216 90=true:=by
 decide +kernel
theorem guard_1_1536 : page 1 7 1536 512=true:=by
 decide +kernel
theorem guard_1_3584 : page 1 18 3584 512=true:=by
 decide +kernel
theorem guard_1_5632 : page 1 31 5632 512=true:=by
 decide +kernel
theorem guard_1_7680 : page 1 50 7680 512=true:=by
 decide +kernel
end A156.VerifyWalk.Ranks
