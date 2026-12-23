import ShrincsGolfCandidate.Match.PairedLeaf27
import ShrincsGolfCandidate.Match.PairedEntryRates
import ShrincsGolfCandidate.Match.PairedEntry28
import ShrincsGolfCandidate.Match.PairedEntryPrice
set_option debug.skipKernelTC true
-- based on entry 451bbe68 (PR 1071).

-- 2026-12-19, Kasimir. Check both coincident leaf charges at load 28.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Invoice.Fast Plan
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

leafBook step286 leaf28 28

theorem verified28 : Verified 28 step286 leaf28 :=
  Plan.leaf_verified (leafCuts%[4,6,7,8,9,10,11,12,13,18,23])

-- 2026-12-19, Kasimir. Check the five initial active-count sums at load 28.

initialBook leaf28 first28 28

theorem signed28 : Signed 28 leaf28 first28 :=
  splitWide27 (leafCuts%[]) (leafCuts%[]) (leafCuts%[]) (leafCuts%[14,21])

-- 2026-12-19, Kasimir. Check the two common rate tables at load 28.

rateBook leaf28 single28 rates28 28

theorem checked28 : Board.Valid 28 leaf28 rates28 Computed.batch28 :=
  leafCuts%[14]

-- 2026-12-19, Kasimir. Check all diagonal moments and common charges at load 28.

momentBook rates28 diag28 28

theorem confirmed28 : Ridge.Valid 28 rates28 diag28 :=
  splitRidge27 (leafCuts%[7,10,13,16,18,20,22,24]) (leafCuts%[7,10,13,16,18,20,22,24])

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
