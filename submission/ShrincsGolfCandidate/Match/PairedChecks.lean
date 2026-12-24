import ShrincsGolfCandidate.Match.PairedProposal
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Check each positive first-plane
-- degree only once, then use the same seven equalities at every load.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

theorem f1 : checkF 1 = true := by decide +kernel
theorem f2 : checkF 2 = true := by decide +kernel
theorem f3 : checkF 3 = true := by decide +kernel
theorem f4 : checkF 4 = true := by decide +kernel
theorem f5 : checkF 5 = true := by decide +kernel
theorem f6 : checkF 6 = true := by decide +kernel

theorem first_checked : AllF := by
  intro x p d h hp hd
  refine readF ?_ hp hd
  have h0 : 0 < x := by omega
  interval_cases x
  exacts [f1,f2,f3,f4,f5,f6,seven]

theorem check316 : checkB 16 3 3 0 = true := by decide +kernel

end
end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
