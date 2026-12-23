-- 2026-12-18, Kasimir. Split the paired coverage proofs by load.
-- Uses CodeWHighPack after PiHiker and matejbester (#974).
import ShrincsGolfCandidate.Match.CodeWHighPack
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Paired moments at loads 13 through 15.

namespace Pair54.Row.Live.High.Cache.Paired
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace Load13M
checkPaired cert 13 1
end Load13M

namespace Load13S
checkPaired cert 13 2
end Load13S

namespace Load14M
checkPaired cert 14 1
end Load14M

namespace Load14S
checkPaired cert 14 2
end Load14S

namespace Load15M
checkPaired cert 15 1
end Load15M

namespace Load15S
checkPaired cert 15 2
end Load15S

theorem range13 {q : ℕ} (lo : 13 ≤ q) (hi : q ≤ 15) : Within q 1 ∧ Within q 2 := by
  interval_cases q
  · exact ⟨Load13M.cert,Load13S.cert⟩
  · exact ⟨Load14M.cert,Load14S.cert⟩
  · exact ⟨Load15M.cert,Load15S.cert⟩

end Pair54.Row.Live.High.Cache.Paired
