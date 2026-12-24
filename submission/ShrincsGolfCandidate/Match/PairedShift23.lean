import ShrincsGolfCandidate.Match.PairedOffset
import ShrincsGolfCandidate.Match.PairedQuoted23
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Check the distinct-residue product sums at load 23.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 420000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

shiftBook rates23 shifted23 23

theorem distinct23u16 : Pocket.Verified 23 16 rates23 shifted23 :=
  ⟨leafCuts%[3,4,5,6,7,8,9,10,11,12,13,14],by decide +kernel⟩

theorem distinct23u32 : Pocket.Verified 23 32 rates23 shifted23 :=
  ⟨leafCuts%[3,4,5,6,7,8,9,10,11,12,13,14],by decide +kernel⟩

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the distinct-residue product sums at load 24.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 420000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

shiftBook rates24 shifted24 24

theorem distinct24u16 : Pocket.Verified 24 16 rates24 shifted24 :=
  ⟨leafCuts%[3,4,5,6,7,8,9,10,11,12,13,14],by decide +kernel⟩

theorem distinct24u32 : Pocket.Verified 24 32 rates24 shifted24 :=
  ⟨leafCuts%[3,4,5,6,7,8,9,10,11,12,13,14],by decide +kernel⟩

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
