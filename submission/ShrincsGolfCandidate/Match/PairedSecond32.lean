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

theorem b32_110 : checkB 32 1 1 0 = true := by decide +kernel
theorem b32_111 : checkB 32 1 1 1 = true := by decide +kernel
theorem b32_112 : checkB 32 1 1 2 = true := by decide +kernel
theorem b32_113 : checkB 32 1 1 3 = true := by decide +kernel
theorem b32_120 : checkB 32 1 2 0 = true := by decide +kernel
theorem b32_121 : checkB 32 1 2 1 = true := by decide +kernel
theorem b32_122 : checkB 32 1 2 2 = true := by decide +kernel
theorem b32_130 : checkB 32 1 3 0 = true := by decide +kernel
theorem b32_131 : checkB 32 1 3 1 = true := by decide +kernel
theorem b32_140 : checkB 32 1 4 0 = true := by decide +kernel
theorem b32_220 : checkB 32 2 2 0 = true := by decide +kernel
theorem b32_221 : checkB 32 2 2 1 = true := by decide +kernel
theorem b32_230 : checkB 32 2 3 0 = true := by decide +kernel

end
end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal

-- 2026-12-18, Kasimir. Check second-column table entries
-- independently of the visitor load.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

theorem b32_114 : checkB 32 1 1 4 = true := by decide +kernel
theorem b32_123 : checkB 32 1 2 3 = true := by decide +kernel
theorem b32_132 : checkB 32 1 3 2 = true := by decide +kernel
theorem b32_141 : checkB 32 1 4 1 = true := by decide +kernel
theorem b32_150 : checkB 32 1 5 0 = true := by decide +kernel
theorem b32_222 : checkB 32 2 2 2 = true := by decide +kernel
theorem b32_231 : checkB 32 2 3 1 = true := by decide +kernel
theorem b32_240 : checkB 32 2 4 0 = true := by decide +kernel

end
end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal

-- 2026-12-18, Kasimir. The 22 admissible occupancy
-- triples cover every positive pair of incoming groups.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem second32 : AllB 32 := by
  intro x y z p d hx hy hl hp hd
  refine readB ?_ hp hd
  have hx' : x ≤ 3 := by omega
  have hy' : y ≤ 6-x := by omega
  have hz' : z ≤ 6-x-y := by omega
  interval_cases x <;> interval_cases y <;> interval_cases z
  exacts [b32_110,b32_111,b32_112,b32_113,b32_114,b32_120,b32_121,b32_122,b32_123,b32_130,b32_131,b32_132,b32_140,b32_141,b32_150,b32_220,b32_221,b32_222,b32_230,b32_231,b32_240,check332]

end
end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
