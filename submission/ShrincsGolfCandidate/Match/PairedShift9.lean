import ShrincsGolfCandidate.Match.PairedOffset
import ShrincsGolfCandidate.Match.PairedQuoted9
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Check the distinct-residue product sums at load 9.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 420000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

shiftBook rates9 shifted9 9

theorem distinct9u16 : Pocket.Verified 9 16 rates9 shifted9 :=
  ⟨leafCuts%[],by decide +kernel⟩

theorem distinct9u32 : Pocket.Verified 9 32 rates9 shifted9 :=
  ⟨leafCuts%[],by decide +kernel⟩

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the distinct-residue product sums at load 10.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 420000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

shiftBook rates10 shifted10 10

theorem distinct10u16 : Pocket.Verified 10 16 rates10 shifted10 :=
  ⟨leafCuts%[5,7,9],by decide +kernel⟩

theorem distinct10u32 : Pocket.Verified 10 32 rates10 shifted10 :=
  ⟨leafCuts%[5,7,9],by decide +kernel⟩

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the distinct-residue product sums at load 11.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 420000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

shiftBook rates11 shifted11 11

theorem distinct11u16 : Pocket.Verified 11 16 rates11 shifted11 :=
  ⟨leafCuts%[5,7,9,11],by decide +kernel⟩

theorem distinct11u32 : Pocket.Verified 11 32 rates11 shifted11 :=
  ⟨leafCuts%[5,7,9,11],by decide +kernel⟩

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the distinct-residue product sums at load 12.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 420000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

shiftBook rates12 shifted12 12

theorem distinct12u16 : Pocket.Verified 12 16 rates12 shifted12 :=
  ⟨leafCuts%[5,7,9,11],by decide +kernel⟩

theorem distinct12u32 : Pocket.Verified 12 32 rates12 shifted12 :=
  ⟨leafCuts%[5,7,9,11],by decide +kernel⟩

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the distinct-residue product sums at load 13.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 420000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

shiftBook rates13 shifted13 13

theorem distinct13u16 : Pocket.Verified 13 16 rates13 shifted13 :=
  ⟨leafCuts%[5,7,9,11,13],by decide +kernel⟩

theorem distinct13u32 : Pocket.Verified 13 32 rates13 shifted13 :=
  ⟨leafCuts%[5,7,9,11,13],by decide +kernel⟩

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the distinct-residue product sums at load 14.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 420000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

shiftBook rates14 shifted14 14

theorem distinct14u16 : Pocket.Verified 14 16 rates14 shifted14 :=
  ⟨leafCuts%[5,7,8,9,10,11,12,13,14],by decide +kernel⟩

theorem distinct14u32 : Pocket.Verified 14 32 rates14 shifted14 :=
  ⟨leafCuts%[5,7,8,9,10,11,12,13,14],by decide +kernel⟩

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the distinct-residue product sums at load 15.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 420000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

shiftBook rates15 shifted15 15

theorem distinct15u16 : Pocket.Verified 15 16 rates15 shifted15 :=
  ⟨leafCuts%[5,7,8,9,10,11,12,13,14],by decide +kernel⟩

theorem distinct15u32 : Pocket.Verified 15 32 rates15 shifted15 :=
  ⟨leafCuts%[5,7,8,9,10,11,12,13,14],by decide +kernel⟩

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
