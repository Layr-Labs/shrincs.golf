import ShrincsGolfCandidate.Match.PairedEntryRates
import ShrincsGolfCandidate.Match.PairedEntry23
import ShrincsGolfCandidate.Match.PairedEntryPrice
import ShrincsGolfCandidate.Match.PairedEntry24

-- 2026-12-19, Kasimir. Check both coincident leaf charges at load 23.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 170000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

leafBook step236 leaf23 23

theorem verified23 : Verified 23 step236 leaf23 :=
  Plan.leaf_verified (leafCuts%[4,5,6,7,8,9,10,11,12,13,15,17,19,21,23])

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the five initial active-count sums at load 23.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

initialBook leaf23 first23 23

theorem signed23 : Signed 23 leaf23 first23 :=
  leafCuts%[6,10,13,15,17,19,21]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the two common rate tables at load 23.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

rateBook leaf23 single23 rates23 23

theorem checked23 : Board.Valid 23 leaf23 rates23 Computed.batch23 :=
  leafCuts%[6,10,14,18,22]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check all diagonal moments and common charges at load 23.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

momentBook rates23 diag23 23

theorem confirmed23 : Ridge.Valid 23 rates23 diag23 :=
  leafCuts%[3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check both coincident leaf charges at load 24.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 170000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

leafBook step246 leaf24 24

theorem verified24 : Verified 24 step246 leaf24 :=
  Plan.leaf_verified (leafCuts%[4,5,6,7,8,9,10,11,12,13,15,17,19,21,23])

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the five initial active-count sums at load 24.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

initialBook leaf24 first24 24

theorem signed24 : Signed 24 leaf24 first24 :=
  leafCuts%[6,10,13,15,17,19,21,24]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the two common rate tables at load 24.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

rateBook leaf24 single24 rates24 24

theorem checked24 : Board.Valid 24 leaf24 rates24 Computed.batch24 :=
  leafCuts%[6,10,14,18,22]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check all diagonal moments and common charges at load 24.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

momentBook rates24 diag24 24

theorem confirmed24 : Ridge.Valid 24 rates24 diag24 :=
  leafCuts%[3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
