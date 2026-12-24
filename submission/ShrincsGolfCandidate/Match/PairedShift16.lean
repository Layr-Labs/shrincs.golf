import ShrincsGolfCandidate.Match.PairedOffset
import ShrincsGolfCandidate.Match.PairedQuoted16
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Check the distinct-residue product sums at load 16.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 420000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

shiftBook rates16 shifted16 16

theorem distinct16u16 : Pocket.Verified 16 16 rates16 shifted16 :=
  ⟨leafCuts%[5,7,8,9,10,11,12,13,14],by decide +kernel⟩

theorem distinct16u32 : Pocket.Verified 16 32 rates16 shifted16 :=
  ⟨leafCuts%[5,7,8,9,10,11,12,13,14],by decide +kernel⟩

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the distinct-residue product sums at load 17.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 420000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

shiftBook rates17 shifted17 17

theorem distinct17u16 : Pocket.Verified 17 16 rates17 shifted17 :=
  ⟨leafCuts%[5,7,8,9,10,11,12,13,14],by decide +kernel⟩

theorem distinct17u32 : Pocket.Verified 17 32 rates17 shifted17 :=
  ⟨leafCuts%[5,7,8,9,10,11,12,13,14],by decide +kernel⟩

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the distinct-residue product sums at load 18.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 420000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

shiftBook rates18 shifted18 18

theorem distinct18u16 : Pocket.Verified 18 16 rates18 shifted18 :=
  ⟨leafCuts%[3,4,5,6,7,8,9,10,11,12,13,14],by decide +kernel⟩

theorem distinct18u32 : Pocket.Verified 18 32 rates18 shifted18 :=
  ⟨leafCuts%[3,4,5,6,7,8,9,10,11,12,13,14],by decide +kernel⟩

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the distinct-residue product sums at load 19.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 420000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

shiftBook rates19 shifted19 19

theorem distinct19u16 : Pocket.Verified 19 16 rates19 shifted19 :=
  ⟨leafCuts%[3,4,5,6,7,8,9,10,11,12,13,14],by decide +kernel⟩

theorem distinct19u32 : Pocket.Verified 19 32 rates19 shifted19 :=
  ⟨leafCuts%[3,4,5,6,7,8,9,10,11,12,13,14],by decide +kernel⟩

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
