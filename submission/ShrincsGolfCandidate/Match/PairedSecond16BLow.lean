import ShrincsGolfCandidate.Match.PairedProposal
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Check second-column table entries
-- independently of the visitor load.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

theorem b16_114 : checkB 16 1 1 4 = true := by decide +kernel
theorem b16_123 : checkB 16 1 2 3 = true := by decide +kernel
theorem b16_132 : checkB 16 1 3 2 = true := by decide +kernel
theorem b16_141 : checkB 16 1 4 1 = true := by decide +kernel
end
end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
