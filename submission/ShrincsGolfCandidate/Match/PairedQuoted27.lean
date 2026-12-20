import ShrincsGolfCandidate.Match.PairedLeaf27
import ShrincsGolfCandidate.Match.PairedEntryRates
import ShrincsGolfCandidate.Match.PairedEntry28
import ShrincsGolfCandidate.Match.PairedEntryPrice

-- 2026-12-19, Kasimir. Check both coincident leaf charges at load 28.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 170000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

leafBook step286 leaf28 28

theorem verified28 : Verified 28 step286 leaf28 :=
  Plan.leaf_verified (leafCuts%[4,5,6,7,8,9,10,11,12,13,15,17,19,21,23,25])

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the five initial active-count sums at load 28.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

initialBook leaf28 first28 28

theorem signed28 : Signed 28 leaf28 first28 :=
  leafCuts%[6,10,13,15,17,19,21,24,26]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the two common rate tables at load 28.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

rateBook leaf28 single28 rates28 28

theorem checked28 : Board.Valid 28 leaf28 rates28 Computed.batch28 :=
  leafCuts%[6,10,14,18,22,25]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check all diagonal moments and common charges at load 28.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

momentBook rates28 diag28 28

theorem confirmed28 : Ridge.Valid 28 rates28 diag28 :=
  leafCuts%[3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
