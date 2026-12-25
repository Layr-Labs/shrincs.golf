-- 2026-12-18, Kasimir. Added paired finite averages for this table.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.CodeWHighBroad
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Removed the independent high-load decisions.
-- The corresponding paired checks are in PairedGroupA through
-- PairedGroupD, PairedBands52 and PairedCarry52.

-- 2026-12-18, Kasimir. Paired moments at loads 23 through 24.

namespace Pair54.Row.Live.High.Cache.Paired
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace Load23M
checkPaired cert 23 1
end Load23M

namespace Load23S
checkSplit cert 23
end Load23S

namespace Load24M
checkPaired cert 24 1
end Load24M

namespace Load24S
checkSplit cert 24
end Load24S

theorem range23 {q : ℕ} (lo : 23 ≤ q) (hi : q ≤ 24) : Within q 1 ∧ Within q 2 := by
  interval_cases q
  · exact ⟨Load23M.cert,Load23S.cert⟩
  · exact ⟨Load24M.cert,Load24S.cert⟩

end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Paired moments at loads 25 through 26.

namespace Pair54.Row.Live.High.Cache.Paired
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace Load25M
checkPaired cert 25 1
end Load25M

namespace Load25S
checkSplit cert 25
end Load25S

namespace Load26M
checkPaired cert 26 1
end Load26M

namespace Load26S
checkSplit cert 26
end Load26S

theorem range25 {q : ℕ} (lo : 25 ≤ q) (hi : q ≤ 26) : Within q 1 ∧ Within q 2 := by
  interval_cases q
  · exact ⟨Load25M.cert,Load25S.cert⟩
  · exact ⟨Load26M.cert,Load26S.cert⟩

end Pair54.Row.Live.High.Cache.Paired
