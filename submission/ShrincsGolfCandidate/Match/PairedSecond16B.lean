import ShrincsGolfCandidate.Match.PairedSecond16A
import ShrincsGolfCandidate.Match.PairedSecond16BLow
import ShrincsGolfCandidate.Match.PairedSecond16BHigh
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. The 22 admissible occupancy
-- triples cover every positive pair of incoming groups.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem second16 : AllB 16 := by
  intro x y z p d hx hy hl hp hd
  refine readB ?_ hp hd
  have hx' : x ≤ 3 := by omega
  have hy' : y ≤ 6-x := by omega
  have hz' : z ≤ 6-x-y := by omega
  interval_cases x <;> interval_cases y <;> interval_cases z
  exacts [b16_110,b16_111,b16_112,b16_113,b16_114,b16_120,b16_121,b16_122,b16_123,b16_130,b16_131,b16_132,b16_140,b16_141,b16_150,b16_220,b16_221,b16_222,b16_230,b16_231,b16_240,check316]

end
end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
