-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RootPages
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 110000
namespace A156.VerifyWalk.Ranks
theorem guard_0_1024 : page 0 4 1024 512=true:=by
 decide +kernel
theorem guard_0_3072 : page 0 17 3072 512=true:=by
 decide +kernel
theorem guard_0_5120 : page 0 36 5120 512=true:=by
 decide +kernel
theorem guard_1_512 : page 1 1 512 512=true:=by
 decide +kernel
theorem guard_1_2560 : page 1 13 2560 512=true:=by
 decide +kernel
theorem guard_1_4608 : page 1 32 4608 512=true:=by
 decide +kernel
end A156.VerifyWalk.Ranks
