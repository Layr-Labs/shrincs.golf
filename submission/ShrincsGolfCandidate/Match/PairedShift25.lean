import ShrincsGolfCandidate.Match.PairedOffset
import ShrincsGolfCandidate.Match.PairedQuoted25
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Check the distinct-residue product sums at load 25.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 420000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

shiftBook rates25 shifted25 25

theorem distinct25u16 : Pocket.Verified 25 16 rates25 shifted25 :=
  ⟨leafCuts%[3,4,5,6,7,8,9,10,11,12,13,14],by decide +kernel⟩

theorem distinct25u32 : Pocket.Verified 25 32 rates25 shifted25 :=
  ⟨leafCuts%[3,4,5,6,7,8,9,10,11,12,13,14],by decide +kernel⟩

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the distinct-residue product sums at load 26.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 420000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

shiftBook rates26 shifted26 26

theorem distinct26u16 : Pocket.Verified 26 16 rates26 shifted26 :=
  ⟨leafCuts%[3,4,5,6,7,8,9,10,11,12,13,14],by decide +kernel⟩

theorem distinct26u32 : Pocket.Verified 26 32 rates26 shifted26 :=
  ⟨leafCuts%[3,4,5,6,7,8,9,10,11,12,13,14],by decide +kernel⟩

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
