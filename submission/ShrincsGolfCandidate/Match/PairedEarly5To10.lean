import ShrincsGolfCandidate.Match.PairedShared
import ShrincsGolfCandidate.Match.PairedLoad05
import ShrincsGolfCandidate.Match.PairedLoad09

-- 2026-12-18, Kasimir. Grouped opening inequalities for load 5.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry5
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace R16
noncomputable def fees := total 0 16 5 0 Q5K1.money16 Q5K2.money16 170 Q5K2.v6
noncomputable def unit := 8*unit24 16 5
markerSum account fees unit [7707384677,40809493128,30965193160,151451257]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 5 16 Q5K1.money16 Q5K2.money16 :=
  reaches16 5 0 _ _ 170 Q5K2.test Q5K2.v6 (by decide) (by decide)
    (rules2 valid) Q5K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 5 0 Q5K1.money32 Q5K2.money32 169 Q5K2.v6
noncomputable def unit := unit24 32 5
markerSum account fees unit [796988971,4705033588,4022566411,13114409]

theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 5 32 Q5K1.money32 Q5K2.money32 :=
  reaches32 5 0 _ _ 169 Q5K2.test Q5K2.v6 (by decide) (by decide)
    (rules2 valid) Q5K2.row6.symm account (by decide +kernel)

end R32

theorem first_5 (valid : Valid allTables) :
    EarlyAt 0 5 16 Q5K1.money16 Q5K2.money16 ∧
    EarlyAt 1 5 32 Q5K1.money32 Q5K2.money32 ∧
    EarlyAt 2 5 64 Q5K1.money64 Q5K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=5) (d:=WinH.denom 2) Q5K1.money64 Q5K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry5

-- 2026-12-18, Kasimir. Grouped opening inequalities for load 6.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry6
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace R16
noncomputable def fees := total 0 16 6 0 Q6K1.money16 Q6K2.money16 185 Q6K2.v6
noncomputable def unit := 8*unit24 16 6
markerSum account fees unit [8892779387,97748401473,271395848642,154827445849,1149302000,496970173]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 6 16 Q6K1.money16 Q6K2.money16 :=
  reaches16 6 0 _ _ 185 Q6K2.test Q6K2.v6 (by decide) (by decide)
    (rules2 valid) Q6K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 6 0 Q6K1.money32 Q6K2.money32 185 Q6K2.v6
noncomputable def unit := unit24 32 6
markerSum account fees unit [827527839,9821098675,29905665432,18591016601,91452235,61670615]

theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 6 32 Q6K1.money32 Q6K2.money32 :=
  reaches32 6 0 _ _ 185 Q6K2.test Q6K2.v6 (by decide) (by decide)
    (rules2 valid) Q6K2.row6.symm account (by decide +kernel)

end R32

theorem first_6 (valid : Valid allTables) :
    EarlyAt 0 6 16 Q6K1.money16 Q6K2.money16 ∧
    EarlyAt 1 6 32 Q6K1.money32 Q6K2.money32 ∧
    EarlyAt 2 6 64 Q6K1.money64 Q6K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=6) (d:=WinH.denom 2) Q6K1.money64 Q6K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry6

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
markerSum account fees unit [6803335567,122277111668,687738315410,1325603866586,625497809167,6328116067,1078120202,6757914814]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 7 16 Q7K1.money16 Q7K2.money16 :=
  reaches16 7 0 _ _ 200 Q7K2.test Q7K2.v6 (by decide) (by decide)
    (rules2 valid) Q7K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 7 0 Q7K1.money32 Q7K2.money32 200 Q7K2.v6
noncomputable def unit := unit24 32 7
markerSum account fees unit [590910900,11174190121,67323148845,140485130948,70594722811,477295219,115720949,813966561]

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
markerSum account fees unit [3917072357,101417937457,923243399439,3532683620456,5289744407577,2167525281211,27864087135,1152522610,15893633544,50511470926]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 8 16 Q8K1.money16 Q8K2.money16 :=
  reaches16 8 0 _ _ 214 Q8K2.test Q8K2.v6 (by decide) (by decide)
    (rules2 valid) Q8K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 8 0 Q8K1.money32 Q8K2.money32 215 Q8K2.v6
noncomputable def unit := unit24 32 8
markerSum account fees unit [325791728,8698350654,82958638817,337806522058,541962027100,232667453159,2027875077,112854101,1672273599,5922166602]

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
markerSum account fees unit [1830816758,63050098131,822413707439,5049126163488,14753603737289,18230783261058,6679024044353,103900700342,826739545,18342574975,127576616245,273649090905]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 9 16 Q9K1.money16 Q9K2.money16 :=
  reaches16 9 0 _ _ 228 Q9K2.test Q9K2.v6 (by decide) (by decide)
    (rules2 valid) Q9K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 9 0 Q9K1.money32 Q9K2.money32 230 Q9K2.v6
noncomputable def unit := unit24 32 9
markerSum account fees unit [148382485,5194155612,69704234951,446721680009,1381464896450,1813655867455,687879049602,7377889182,76510022,1770925552,13181292261,31315674178]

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
markerSum account fees unit [729439829,31659678820,547615673509,4794825851254,22309746918222,53005060835796,56118450832381,18739906253052,340400219287,454296755,14138479187,157667219574,736770177651,1198360004292]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 10 16 Q10K1.money16 Q10K2.money16 :=
  reaches16 10 0 _ _ 241 Q10K2.test Q10K2.v6 (by decide) (by decide)
    (rules2 valid) Q10K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 10 1 Q10K1.money32 Q10K2.money32 245 Q10K2.v6
noncomputable def unit := unit24 32 10
markerSum account fees unit [2546190355,44710025972,401954333021,1946269491810,4870936237818,5441161364439,1864312648096,23759927576,1294520163,15026963711,74881538514,134192719289]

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
