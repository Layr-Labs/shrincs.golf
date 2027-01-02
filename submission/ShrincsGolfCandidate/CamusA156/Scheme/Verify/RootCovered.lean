-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RootGuard0
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RootGuard1
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RootGuard2
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RootGuard3
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 110000
namespace A156.VerifyWalk.Ranks
theorem covered0 (i : Fin 9306) : ExactRow 0 i:=by
 by_cases h0 : i.val < 512
 · exact page_at guard_0_0 (by decide) (by decide) i (by omega) (by omega)
 by_cases h512 : i.val < 1024
 · exact page_at guard_0_512 (by decide) (by decide) i (by omega) (by omega)
 by_cases h1024 : i.val < 1536
 · exact page_at guard_0_1024 (by decide) (by decide) i (by omega) (by omega)
 by_cases h1536 : i.val < 2048
 · exact page_at guard_0_1536 (by decide) (by decide) i (by omega) (by omega)
 by_cases h2048 : i.val < 2560
 · exact page_at guard_0_2048 (by decide) (by decide) i (by omega) (by omega)
 by_cases h2560 : i.val < 3072
 · exact page_at guard_0_2560 (by decide) (by decide) i (by omega) (by omega)
 by_cases h3072 : i.val < 3584
 · exact page_at guard_0_3072 (by decide) (by decide) i (by omega) (by omega)
 by_cases h3584 : i.val < 4096
 · exact page_at guard_0_3584 (by decide) (by decide) i (by omega) (by omega)
 by_cases h4096 : i.val < 4608
 · exact page_at guard_0_4096 (by decide) (by decide) i (by omega) (by omega)
 by_cases h4608 : i.val < 5120
 · exact page_at guard_0_4608 (by decide) (by decide) i (by omega) (by omega)
 by_cases h5120 : i.val < 5632
 · exact page_at guard_0_5120 (by decide) (by decide) i (by omega) (by omega)
 by_cases h5632 : i.val < 6144
 · exact page_at guard_0_5632 (by decide) (by decide) i (by omega) (by omega)
 by_cases h6144 : i.val < 6656
 · exact page_at guard_0_6144 (by decide) (by decide) i (by omega) (by omega)
 by_cases h6656 : i.val < 7168
 · exact page_at guard_0_6656 (by decide) (by decide) i (by omega) (by omega)
 by_cases h7168 : i.val < 7680
 · exact page_at guard_0_7168 (by decide) (by decide) i (by omega) (by omega)
 by_cases h7680 : i.val < 8192
 · exact page_at guard_0_7680 (by decide) (by decide) i (by omega) (by omega)
 by_cases h8192 : i.val < 8704
 · exact page_at guard_0_8192 (by decide) (by decide) i (by omega) (by omega)
 by_cases h8704 : i.val < 9216
 · exact page_at guard_0_8704 (by decide) (by decide) i (by omega) (by omega)
 exact page_at guard_0_9216 (by decide) (by decide) i (by omega) (by omega)
theorem covered1 (i : Fin 9306) : ExactRow 1 i:=by
 by_cases h0 : i.val < 512
 · exact page_at guard_1_0 (by decide) (by decide) i (by omega) (by omega)
 by_cases h512 : i.val < 1024
 · exact page_at guard_1_512 (by decide) (by decide) i (by omega) (by omega)
 by_cases h1024 : i.val < 1536
 · exact page_at guard_1_1024 (by decide) (by decide) i (by omega) (by omega)
 by_cases h1536 : i.val < 2048
 · exact page_at guard_1_1536 (by decide) (by decide) i (by omega) (by omega)
 by_cases h2048 : i.val < 2560
 · exact page_at guard_1_2048 (by decide) (by decide) i (by omega) (by omega)
 by_cases h2560 : i.val < 3072
 · exact page_at guard_1_2560 (by decide) (by decide) i (by omega) (by omega)
 by_cases h3072 : i.val < 3584
 · exact page_at guard_1_3072 (by decide) (by decide) i (by omega) (by omega)
 by_cases h3584 : i.val < 4096
 · exact page_at guard_1_3584 (by decide) (by decide) i (by omega) (by omega)
 by_cases h4096 : i.val < 4608
 · exact page_at guard_1_4096 (by decide) (by decide) i (by omega) (by omega)
 by_cases h4608 : i.val < 5120
 · exact page_at guard_1_4608 (by decide) (by decide) i (by omega) (by omega)
 by_cases h5120 : i.val < 5632
 · exact page_at guard_1_5120 (by decide) (by decide) i (by omega) (by omega)
 by_cases h5632 : i.val < 6144
 · exact page_at guard_1_5632 (by decide) (by decide) i (by omega) (by omega)
 by_cases h6144 : i.val < 6656
 · exact page_at guard_1_6144 (by decide) (by decide) i (by omega) (by omega)
 by_cases h6656 : i.val < 7168
 · exact page_at guard_1_6656 (by decide) (by decide) i (by omega) (by omega)
 by_cases h7168 : i.val < 7680
 · exact page_at guard_1_7168 (by decide) (by decide) i (by omega) (by omega)
 by_cases h7680 : i.val < 8192
 · exact page_at guard_1_7680 (by decide) (by decide) i (by omega) (by omega)
 by_cases h8192 : i.val < 8704
 · exact page_at guard_1_8192 (by decide) (by decide) i (by omega) (by omega)
 by_cases h8704 : i.val < 9216
 · exact page_at guard_1_8704 (by decide) (by decide) i (by omega) (by omega)
 exact page_at guard_1_9216 (by decide) (by decide) i (by omega) (by omega)
end A156.VerifyWalk.Ranks
