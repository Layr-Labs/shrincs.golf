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
theorem guard_0_4096 : page 0 21 4096 512=true:=by
 decide +kernel
theorem guard_0_6144 : page 0 36 6144 512=true:=by
 decide +kernel
theorem guard_0_8192 : page 0 56 8192 512=true:=by
 decide +kernel
theorem guard_1_512 : page 1 2 512 512=true:=by
 decide +kernel
theorem guard_1_2560 : page 1 12 2560 512=true:=by
 decide +kernel
theorem guard_1_4608 : page 1 24 4608 512=true:=by
 decide +kernel
theorem guard_1_6656 : page 1 39 6656 512=true:=by
 decide +kernel
theorem guard_1_8704 : page 1 64 8704 512=true:=by
 decide +kernel
end A156.VerifyWalk.Ranks
