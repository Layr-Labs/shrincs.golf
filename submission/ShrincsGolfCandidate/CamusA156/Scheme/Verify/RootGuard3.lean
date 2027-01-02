-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RootPages
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 110000
namespace A156.VerifyWalk.Ranks
theorem guard_0_1536 : page 0 7 1536 512=true:=by
 decide +kernel
theorem guard_0_3584 : page 0 18 3584 512=true:=by
 decide +kernel
theorem guard_0_5632 : page 0 31 5632 512=true:=by
 decide +kernel
theorem guard_0_7680 : page 0 50 7680 512=true:=by
 decide +kernel
theorem guard_1_0 : page 1 0 0 512=true:=by
 decide +kernel
theorem guard_1_2048 : page 1 10 2048 512=true:=by
 decide +kernel
theorem guard_1_4096 : page 1 21 4096 512=true:=by
 decide +kernel
theorem guard_1_6144 : page 1 36 6144 512=true:=by
 decide +kernel
theorem guard_1_8192 : page 1 56 8192 512=true:=by
 decide +kernel
end A156.VerifyWalk.Ranks
