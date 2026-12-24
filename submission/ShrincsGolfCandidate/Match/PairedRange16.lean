-- 2026-12-18, Kasimir. Split the paired coverage proofs by load.
-- Uses CodeWHighPack after PiHiker and matejbester (#974).
import ShrincsGolfCandidate.Match.CodeWHighPack
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Paired moments at loads 16 through 18.

namespace Pair54.Row.Live.High.Cache.Paired
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace Load16M
checkPaired cert 16 1
end Load16M

namespace Load16S
checkPaired cert 16 2
end Load16S

namespace Load17M
checkPaired cert 17 1
end Load17M

namespace Load17S
checkPaired cert 17 2
end Load17S

namespace Load18M
checkPaired cert 18 1
end Load18M

namespace Load18S
checkPaired cert 18 2
end Load18S

theorem range16 {q : ℕ} (lo : 16 ≤ q) (hi : q ≤ 18) : Within q 1 ∧ Within q 2 := by
  interval_cases q
  · exact ⟨Load16M.cert,Load16S.cert⟩
  · exact ⟨Load17M.cert,Load17S.cert⟩
  · exact ⟨Load18M.cert,Load18S.cert⟩

end Pair54.Row.Live.High.Cache.Paired
