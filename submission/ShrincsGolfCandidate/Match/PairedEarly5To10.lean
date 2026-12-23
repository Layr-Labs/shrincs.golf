import ShrincsGolfCandidate.Match.PairedShared
import ShrincsGolfCandidate.Match.PairedFees11To17
import ShrincsGolfCandidate.Match.PairedLoad05
import ShrincsGolfCandidate.Match.PairedLoad09
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Grouped opening inequalities for load 7.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry7
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace R16
noncomputable def fees := total 0 16 7 0 Q7K1.money16 Q7K2.money16 200 Q7K2.v6
noncomputable def unit := 8*unit24 16 7
markerTight account fees unit [0,0,0,1325603866586,0,0,0,0]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 7 16 Q7K1.money16 Q7K2.money16 :=
  reaches16 7 0 _ _ 200 Q7K2.test Q7K2.v6 (by decide) (by decide)
    (rules2 valid) Q7K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 7 0 Q7K1.money32 Q7K2.money32 200 Q7K2.v6
noncomputable def unit := unit24 32 7
markerTight account fees unit [0,0,0,0,0,0,0,0]

theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 7 32 Q7K1.money32 Q7K2.money32 :=
  reaches32 7 0 _ _ 200 Q7K2.test Q7K2.v6 (by decide) (by decide)
    (rules2 valid) Q7K2.row6.symm account (by decide +kernel)

end R32

theorem first_7 (valid : Valid allTables) :
    EarlyAt 0 7 16 Q7K1.money16 Q7K2.money16 ∧
    EarlyAt 1 7 32 Q7K1.money32 Q7K2.money32 ∧
    EarlyAt 2 7 64 Q7K1.money64 Q7K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=7) (d:=WinH.denom 2) Q7K1.money64 Q7K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry7

-- 2026-12-18, Kasimir. Grouped opening inequalities for load 8.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry8
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace R16
noncomputable def fees := total 0 16 8 0 Q8K1.money16 Q8K2.money16 214 Q8K2.v6
noncomputable def unit := 8*unit24 16 8
markerTight account fees unit [0,0,0,3532683620456,5289744407577,2167525281211,0,0,0,0]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 8 16 Q8K1.money16 Q8K2.money16 :=
  reaches16 8 0 _ _ 214 Q8K2.test Q8K2.v6 (by decide) (by decide)
    (rules2 valid) Q8K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 8 0 Q8K1.money32 Q8K2.money32 215 Q8K2.v6
noncomputable def unit := unit24 32 8
markerTight account fees unit [0,0,0,0,0,0,0,0,0,0]

theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 8 32 Q8K1.money32 Q8K2.money32 :=
  reaches32 8 0 _ _ 215 Q8K2.test Q8K2.v6 (by decide) (by decide)
    (rules2 valid) Q8K2.row6.symm account (by decide +kernel)

end R32

theorem first_8 (valid : Valid allTables) :
    EarlyAt 0 8 16 Q8K1.money16 Q8K2.money16 ∧
    EarlyAt 1 8 32 Q8K1.money32 Q8K2.money32 ∧
    EarlyAt 2 8 64 Q8K1.money64 Q8K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=8) (d:=WinH.denom 2) Q8K1.money64 Q8K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry8

-- 2026-12-18, Kasimir. Grouped opening inequalities for load 9.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry9
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace R16
noncomputable def fees := total 0 16 9 0 Q9K1.money16 Q9K2.money16 228 Q9K2.v6
noncomputable def unit := 8*unit24 16 9
markerTight account fees unit [0,0,0,5049126163488,14753603737289,18230783261058,6679024044353,0,0,0,0,0]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 9 16 Q9K1.money16 Q9K2.money16 :=
  reaches16 9 0 _ _ 228 Q9K2.test Q9K2.v6 (by decide) (by decide)
    (rules2 valid) Q9K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 9 0 Q9K1.money32 Q9K2.money32 230 Q9K2.v6
noncomputable def unit := unit24 32 9
markerTight account fees unit [0,0,0,0,0,0,0,0,0,0,0,0]

theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 9 32 Q9K1.money32 Q9K2.money32 :=
  reaches32 9 0 _ _ 230 Q9K2.test Q9K2.v6 (by decide) (by decide)
    (rules2 valid) Q9K2.row6.symm account (by decide +kernel)

end R32

theorem first_9 (valid : Valid allTables) :
    EarlyAt 0 9 16 Q9K1.money16 Q9K2.money16 ∧
    EarlyAt 1 9 32 Q9K1.money32 Q9K2.money32 ∧
    EarlyAt 2 9 64 Q9K1.money64 Q9K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=9) (d:=WinH.denom 2) Q9K1.money64 Q9K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry9

-- 2026-12-18, Kasimir. Grouped opening inequalities for load 10.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry10
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace R16
noncomputable def fees := total 0 16 10 0 Q10K1.money16 Q10K2.money16 241 Q10K2.v6
noncomputable def unit := 8*unit24 16 10
markerTight account fees unit [0,0,0,4794825851254,22309746918222,53005060835796,56118450832381,18739906253052,0,0,0,0,0,1198360004292]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 10 16 Q10K1.money16 Q10K2.money16 :=
  reaches16 10 0 _ _ 241 Q10K2.test Q10K2.v6 (by decide) (by decide)
    (rules2 valid) Q10K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 10 1 Q10K1.money32 Q10K2.money32 245 Q10K2.v6
noncomputable def unit := unit24 32 10
markerTight account fees unit [0,0,0,0,4870936237818,5441161364439,0,0,0,0,0,0]

theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 10 32 Q10K1.money32 Q10K2.money32 :=
  reaches32 10 1 _ _ 245 Q10K2.test Q10K2.v6 (by decide) (by decide)
    (rules2 valid) Q10K2.row6.symm account (by decide +kernel)

end R32

theorem first_10 (valid : Valid allTables) :
    EarlyAt 0 10 16 Q10K1.money16 Q10K2.money16 ∧
    EarlyAt 1 10 32 Q10K1.money32 Q10K2.money32 ∧
    EarlyAt 2 10 64 Q10K1.money64 Q10K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=10) (d:=WinH.denom 2) Q10K1.money64 Q10K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry10
