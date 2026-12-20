import ShrincsGolfCandidate.Match.PairedShared
import ShrincsGolfCandidate.Match.PairedLoad25
import ShrincsGolfCandidate.Match.PairedLoad26

-- 2026-12-18, Kasimir. Grouped opening inequalities for load 25.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry25
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace R16
noncomputable def fees := total 0 16 25 10 Q25K1.money16 Q25K2.money16 439 Q25K2.v6
noncomputable def unit := 8*unit24 16 25
markerSum account fees unit [181043966250076,1499785513008293,10190575226075531,56491612174055580,253170581425015271,904735015633001112,2528088337754286764,5373483791482466125,8356554211424876286,8992600726783799542,6167116640898965448,2372958091182670413,412186271661297494,16333408172308298,264730365068103,1905155065818899,11032163762938032,50845160407136820,183285980484874378,503206876531598559,1009928140421441066,1386023970808038318,1150943467409958480,430746669772556453]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 25 16 Q25K1.money16 Q25K2.money16 :=
  reaches16 25 10 _ _ 439 Q25K2.test Q25K2.v6 (by decide) (by decide)
    (rules2 valid) Q25K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 25 10 Q25K1.money32 Q25K2.money32 458 Q25K2.v6
noncomputable def unit := unit24 32 25
markerSum account fees unit [14692747327689,119882132970118,803903625414846,4409039331560617,19609269885916475,69810243470970536,195255110835626637,417823108000177355,658558014961994556,723041172263862609,507671037176133094,198659141121050120,34326953750957342,1150408224224564,23077722570243,164064782475233,941224944573622,4313473684608782,15535411336800723,42883082912720180,87263199398283809,122821155104782340,106240337326338396,42293000278574646]

theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 25 32 Q25K1.money32 Q25K2.money32 :=
  reaches32 25 10 _ _ 458 Q25K2.test Q25K2.v6 (by decide) (by decide)
    (rules2 valid) Q25K2.row6.symm account (by decide +kernel)

end R32

theorem first_25 (valid : Valid allTables) :
    EarlyAt 0 25 16 Q25K1.money16 Q25K2.money16 ∧
    EarlyAt 1 25 32 Q25K1.money32 Q25K2.money32 ∧
    EarlyAt 2 25 64 Q25K1.money64 Q25K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=25) (d:=WinH.denom 2) Q25K1.money64 Q25K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry25

-- 2026-12-18, Kasimir. Grouped opening inequalities for load 26.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry26
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace R16
noncomputable def fees := total 0 16 26 11 Q26K1.money16 Q26K2.money16 452 Q26K2.v6
noncomputable def unit := 8*unit24 16 26
markerSum account fees unit [571481756157538,4341027712139958,27239150606527487,140301710754354303,587346887637357953,1970006293573249219,5188916042240926769,10438244697281700168,15423530526800845761,15833532789454528557,10406551895888156862,3861656741444136810,654266473498282733,26246708159545965,831093584152367,5484428597032067,29328891782075204,125592153388163198,422890261572655272,1089629022415657461,2061146359776787363,2676636234913679582,2111062825927350389,753145409128436360]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 26 16 Q26K1.money16 Q26K2.money16 :=
  reaches16 26 11 _ _ 452 Q26K2.test Q26K2.v6 (by decide) (by decide)
    (rules2 valid) Q26K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 26 11 Q26K1.money32 Q26K2.money32 472 Q26K2.v6
noncomputable def unit := unit24 32 26
markerSum account fees unit [46524532980311,348015649421662,2154786879720320,10978793573252352,45603498245993846,152347568460594253,401562890758573746,813008641933226446,1217011740750263444,1273913311401029591,856552348275283386,322998048692440150,54434115200061776,1861015814311479,72676638307743,473679822589494,2509063694486175,10681592651449257,35927002295021632,93047001690882583,178394828984899713,237471133239164470,194957725665541875,73903747115346427]

theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 26 32 Q26K1.money32 Q26K2.money32 :=
  reaches32 26 11 _ _ 472 Q26K2.test Q26K2.v6 (by decide) (by decide)
    (rules2 valid) Q26K2.row6.symm account (by decide +kernel)

end R32

theorem first_26 (valid : Valid allTables) :
    EarlyAt 0 26 16 Q26K1.money16 Q26K2.money16 ∧
    EarlyAt 1 26 32 Q26K1.money32 Q26K2.money32 ∧
    EarlyAt 2 26 64 Q26K1.money64 Q26K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=26) (d:=WinH.denom 2) Q26K1.money64 Q26K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry26
