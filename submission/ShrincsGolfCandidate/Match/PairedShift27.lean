import ShrincsGolfCandidate.Match.PairedOffset
import ShrincsGolfCandidate.Match.PairedLeaf27
import ShrincsGolfCandidate.Match.PairedQuoted27
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Check the distinct-residue product sums at load 27.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 420000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

shiftBook rates27 shifted27 27

theorem distinct27u16 : Pocket.Verified 27 16 rates27 shifted27 :=
  ⟨leafCuts%[3,4,5,6,7,8,9,10,11,12,13,14],by decide +kernel⟩

theorem distinct27u32 : Pocket.Verified 27 32 rates27 shifted27 :=
  ⟨leafCuts%[3,4,5,6,7,8,9,10,11,12,13,14],by decide +kernel⟩

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the distinct-residue product sums at load 28.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 420000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

shiftBook rates28 shifted28 28

theorem distinct28u16 : Pocket.Verified 28 16 rates28 shifted28 :=
  ⟨leafCuts%[3,4,5,6,7,8,9,10,11,12,13,14],by decide +kernel⟩

theorem distinct28u32 : Pocket.Verified 28 32 rates28 shifted28 :=
  ⟨leafCuts%[3,4,5,6,7,8,9,10,11,12,13,14],by decide +kernel⟩

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
