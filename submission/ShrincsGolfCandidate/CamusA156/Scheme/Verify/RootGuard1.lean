-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RootPages
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 110000
namespace A156.VerifyWalk.Ranks
theorem guard_0_512 : page 0 2 512 512=true:=by
 decide +kernel
theorem guard_0_2560 : page 0 12 2560 512=true:=by
 decide +kernel
theorem guard_0_4608 : page 0 24 4608 512=true:=by
 decide +kernel
theorem guard_0_6656 : page 0 39 6656 512=true:=by
 decide +kernel
theorem guard_0_8704 : page 0 64 8704 512=true:=by
 decide +kernel
theorem guard_1_1024 : page 1 4 1024 512=true:=by
 decide +kernel
theorem guard_1_3072 : page 1 15 3072 512=true:=by
 decide +kernel
theorem guard_1_5120 : page 1 28 5120 512=true:=by
 decide +kernel
theorem guard_1_7168 : page 1 45 7168 512=true:=by
 decide +kernel
theorem guard_1_9216 : page 1 75 9216 90=true:=by
 decide +kernel
end A156.VerifyWalk.Ranks
