-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RootGuard0
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RootGuard1
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RootGuard2
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RootGuard3
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 110000
namespace A156.VerifyWalk.Ranks
theorem covered0 (i : Fin 3264) : ExactRow 0 i:=by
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
 exact page_at guard_0_3072 (by decide) (by decide) i (by omega) (by omega)
theorem covered1 (i : Fin 3264) : ExactRow 1 i:=by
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
 exact page_at guard_1_3072 (by decide) (by decide) i (by omega) (by omega)
end A156.VerifyWalk.Ranks
