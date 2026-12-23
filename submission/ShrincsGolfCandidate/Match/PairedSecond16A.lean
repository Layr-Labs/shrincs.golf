import ShrincsGolfCandidate.Match.PairedChecks
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Check second-column table entries
-- independently of the visitor load.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

theorem b16_110 : checkB 16 1 1 0 = true := by decide +kernel
theorem b16_111 : checkB 16 1 1 1 = true := by decide +kernel
theorem b16_112 : checkB 16 1 1 2 = true := by decide +kernel
theorem b16_113 : checkB 16 1 1 3 = true := by decide +kernel
theorem b16_120 : checkB 16 1 2 0 = true := by decide +kernel
theorem b16_121 : checkB 16 1 2 1 = true := by decide +kernel
theorem b16_122 : checkB 16 1 2 2 = true := by decide +kernel
theorem b16_130 : checkB 16 1 3 0 = true := by decide +kernel
theorem b16_131 : checkB 16 1 3 1 = true := by decide +kernel
theorem b16_140 : checkB 16 1 4 0 = true := by decide +kernel
theorem b16_220 : checkB 16 2 2 0 = true := by decide +kernel
theorem b16_221 : checkB 16 2 2 1 = true := by decide +kernel
theorem b16_230 : checkB 16 2 3 0 = true := by decide +kernel

end
end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
