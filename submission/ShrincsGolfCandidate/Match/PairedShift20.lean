import ShrincsGolfCandidate.Match.PairedOffset
import ShrincsGolfCandidate.Match.PairedQuoted20
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Check the distinct-residue product sums at load 20.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 420000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

shiftBook rates20 shifted20 20

theorem distinct20u16 : Pocket.Verified 20 16 rates20 shifted20 :=
  ⟨leafCuts%[3,4,5,6,7,8,9,10,11,12,13,14],by decide +kernel⟩

theorem distinct20u32 : Pocket.Verified 20 32 rates20 shifted20 :=
  ⟨leafCuts%[3,4,5,6,7,8,9,10,11,12,13,14],by decide +kernel⟩

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the distinct-residue product sums at load 21.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 420000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

shiftBook rates21 shifted21 21

theorem distinct21u16 : Pocket.Verified 21 16 rates21 shifted21 :=
  ⟨leafCuts%[3,4,5,6,7,8,9,10,11,12,13,14],by decide +kernel⟩

theorem distinct21u32 : Pocket.Verified 21 32 rates21 shifted21 :=
  ⟨leafCuts%[3,4,5,6,7,8,9,10,11,12,13,14],by decide +kernel⟩

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the distinct-residue product sums at load 22.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 420000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

shiftBook rates22 shifted22 22

theorem distinct22u16 : Pocket.Verified 22 16 rates22 shifted22 :=
  ⟨leafCuts%[3,4,5,6,7,8,9,10,11,12,13,14],by decide +kernel⟩

theorem distinct22u32 : Pocket.Verified 22 32 rates22 shifted22 :=
  ⟨leafCuts%[3,4,5,6,7,8,9,10,11,12,13,14],by decide +kernel⟩

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
