import ShrincsGolfCandidate.Match.PairedEntryRates
import ShrincsGolfCandidate.Match.PairedEntry27
import ShrincsGolfCandidate.Match.PairedEntryPrice

-- 2026-12-19, Kasimir. Check both coincident leaf charges at load 27.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 170000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

leafBook step276 leaf27 27

theorem verified27 : Verified 27 step276 leaf27 :=
  Plan.leaf_verified (leafCuts%[4,5,6,7,8,9,10,11,12,13,15,17,19,21,23,25])

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the five initial active-count sums at load 27.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

initialBook leaf27 first27 27

theorem signed27 : Signed 27 leaf27 first27 :=
  leafCuts%[6,10,13,15,17,19,21,24,26]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the two common rate tables at load 27.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

rateBook leaf27 single27 rates27 27

theorem checked27 : Board.Valid 27 leaf27 rates27 Computed.batch27 :=
  leafCuts%[6,10,14,18,22,25]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check all diagonal moments and common charges at load 27.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

momentBook rates27 diag27 27

theorem confirmed27 : Ridge.Valid 27 rates27 diag27 :=
  leafCuts%[3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
