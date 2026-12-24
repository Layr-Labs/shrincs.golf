-- 2026-12-18, Kasimir. Split the paired coverage proofs by load.
-- Uses CodeWHighPack after PiHiker and matejbester (#974).
import ShrincsGolfCandidate.Match.CodeWHighPack
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Paired moments at loads 9 through 12.

namespace Pair54.Row.Live.High.Cache.Paired
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace Load9M
checkPaired cert 9 1
end Load9M

namespace Load9S
checkPaired cert 9 2
end Load9S

namespace Load10M
checkPaired cert 10 1
end Load10M

namespace Load10S
checkPaired cert 10 2
end Load10S

namespace Load11M
checkPaired cert 11 1
end Load11M

namespace Load11S
checkPaired cert 11 2
end Load11S

namespace Load12M
checkPaired cert 12 1
end Load12M

namespace Load12S
checkPaired cert 12 2
end Load12S

theorem range9 {q : ℕ} (lo : 9 ≤ q) (hi : q ≤ 12) : Within q 1 ∧ Within q 2 := by
  interval_cases q
  · exact ⟨Load9M.cert,Load9S.cert⟩
  · exact ⟨Load10M.cert,Load10S.cert⟩
  · exact ⟨Load11M.cert,Load11S.cert⟩
  · exact ⟨Load12M.cert,Load12S.cert⟩

end Pair54.Row.Live.High.Cache.Paired
