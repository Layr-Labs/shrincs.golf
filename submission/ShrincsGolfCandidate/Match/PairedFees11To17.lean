import ShrincsGolfCandidate.Match.PairedShared
import ShrincsGolfCandidate.Match.PairedLoad09
import ShrincsGolfCandidate.Match.PairedLoad12
import ShrincsGolfCandidate.Match.PairedLoad14
import ShrincsGolfCandidate.Match.PairedLoad16
import ShrincsGolfCandidate.Match.PairedLoad17

-- 2026-12-18, Kasimir. Grouped opening inequalities for load 11.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry11
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace R16
noncomputable def fees := total 0 16 11 1 Q11K1.money16 Q11K2.money16 255 Q11K2.v6
noncomputable def unit := 8*unit24 16 11
markerSum account fees unit [13483374821,293392777845,3397312607624,22450668253360,84367952971398,169522552419504,157751501996764,48677045730622,1004871806985,8307789416,129686802881,968745951020,3419024802963,4493019601659]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 11 16 Q11K1.money16 Q11K2.money16 :=
  reaches16 11 1 _ _ 255 Q11K2.test Q11K2.v6 (by decide) (by decide)
    (rules2 valid) Q11K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 11 1 Q11K1.money32 Q11K2.money32 260 Q11K2.v6
noncomputable def unit := unit24 32 11
markerSum account fees unit [1070647433,23426563317,275084523600,1863310723194,7267316008636,15320393513755,14955288546848,4702694515116,69305996204,736863343,11758779201,91255002507,342392351491,493473406263]

theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 11 32 Q11K1.money32 Q11K2.money32 :=
  reaches32 11 1 _ _ 260 Q11K2.test Q11K2.v6 (by decide) (by decide)
    (rules2 valid) Q11K2.row6.symm account (by decide +kernel)

end R32

theorem first_11 (valid : Valid allTables) :
    EarlyAt 0 11 16 Q11K1.money16 Q11K2.money16 ∧
    EarlyAt 1 11 32 Q11K1.money32 Q11K2.money32 ∧
    EarlyAt 2 11 64 Q11K1.money64 Q11K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=11) (d:=WinH.denom 2) Q11K1.money64 Q11K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry11

-- 2026-12-18, Kasimir. Grouped opening inequalities for load 12.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry12
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace R16
noncomputable def fees := total 0 16 12 1 Q12K1.money16 Q12K2.money16 269 Q12K2.v6
noncomputable def unit := 8*unit24 16 12
markerSum account fees unit [5036574104,132786936240,1931110441243,16835831968339,89524942528630,282821658501884,493727789260096,411328120687582,118480703193096,2721713353483,4003399082,81007417647,845493782020,4757440197258,13518117530237,14936743473829]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 12 16 Q12K1.money16 Q12K2.money16 :=
  reaches16 12 1 _ _ 269 Q12K2.test Q12K2.v6 (by decide) (by decide)
    (rules2 valid) Q12K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 12 2 Q12K1.money32 Q12K2.money32 274 Q12K2.v6
noncomputable def unit := unit24 32 12
markerSum account fees unit [10480897506,153182138657,1352992260776,7363375600889,24086536082060,43963707851561,38235164528784,11164162856900,186192608260,7129560386,75989259121,443461770604,1335983529886,1612465534567]

theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 12 32 Q12K1.money32 Q12K2.money32 :=
  reaches32 12 2 _ _ 274 Q12K2.test Q12K2.v6 (by decide) (by decide)
    (rules2 valid) Q12K2.row6.symm account (by decide +kernel)

end R32

theorem first_12 (valid : Valid allTables) :
    EarlyAt 0 12 16 Q12K1.money16 Q12K2.money16 ∧
    EarlyAt 1 12 32 Q12K1.money32 Q12K2.money32 ∧
    EarlyAt 2 12 64 Q12K1.money64 Q12K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=12) (d:=WinH.denom 2) Q12K1.money64 Q12K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry12

-- 2026-12-18, Kasimir. Grouped opening inequalities for load 13.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry13
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace R16
noncomputable def fees := total 0 16 13 2 Q13K1.money16 Q13K2.money16 282 Q13K2.v6
noncomputable def unit := 8*unit24 16 13
markerSum account fees unit [52509833426,924290126685,10105362974041,70735861077484,315147600894714,860304620677636,1330614055897010,1006335831537544,272726059645870,6855515136606,41340487599,558659954469,4384960921484,19817654320151,47199227777717,45067727812034]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 13 16 Q13K1.money16 Q13K2.money16 :=
  reaches16 13 2 _ _ 282 Q13K2.test Q13K2.v6 (by decide) (by decide)
    (rules2 valid) Q13K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 13 2 Q13K1.money32 Q13K2.money32 289 Q13K2.v6
noncomputable def unit := unit24 32 13
markerSum account fees unit [4128552560,72560702491,796860518962,5646371730019,25712462949609,72531413775748,116941487937555,91947259530187,25155005674553,466521398134,3579405074,48829178836,391017332329,1830090456661,4610242812989,4791315774406]

theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 13 32 Q13K1.money32 Q13K2.money32 :=
  reaches32 13 2 _ _ 289 Q13K2.test Q13K2.v6 (by decide) (by decide)
    (rules2 valid) Q13K2.row6.symm account (by decide +kernel)

end R32

theorem first_13 (valid : Valid allTables) :
    EarlyAt 0 13 16 Q13K1.money16 Q13K2.money16 ∧
    EarlyAt 1 13 32 Q13K1.money32 Q13K2.money32 ∧
    EarlyAt 2 13 64 Q13K1.money64 Q13K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=13) (d:=WinH.denom 2) Q13K1.money64 Q13K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry13

-- 2026-12-18, Kasimir. Grouped opening inequalities for load 14.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry14
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace R16
noncomputable def fees := total 0 16 14 3 Q14K1.money16 Q14K2.money16 295 Q14K2.v6
noncomputable def unit := 8*unit24 16 14
markerSum account fees unit [385307267634,5093918209247,44654233340612,261363046942601,1003142570369746,2414236536423990,3357794054267388,2330481772095201,597958543520368,16225418991422,300642176730,3052130215758,19213208389381,72628227596282,149058066546141,125467915515111]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 14 16 Q14K1.money16 Q14K2.money16 :=
  reaches16 14 3 _ _ 295 Q14K2.test Q14K2.v6 (by decide) (by decide)
    (rules2 valid) Q14K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 14 3 Q14K1.money32 Q14K2.money32 303 Q14K2.v6
noncomputable def unit := unit24 32 14
markerSum account fees unit [30157565916,397982888155,3502827112982,20738752095685,81263742214893,201734700591166,291716194719467,209751730195633,54151012565585,1100808428201,25885495324,265146165462,1701462199494,6651841915968,14409397208040,13159772327336]

theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 14 32 Q14K1.money32 Q14K2.money32 :=
  reaches32 14 3 _ _ 303 Q14K2.test Q14K2.v6 (by decide) (by decide)
    (rules2 valid) Q14K2.row6.symm account (by decide +kernel)

end R32

theorem first_14 (valid : Valid allTables) :
    EarlyAt 0 14 16 Q14K1.money16 Q14K2.money16 ∧
    EarlyAt 1 14 32 Q14K1.money32 Q14K2.money32 ∧
    EarlyAt 2 14 64 Q14K1.money64 Q14K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=14) (d:=WinH.denom 2) Q14K1.money64 Q14K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry14

-- 2026-12-18, Kasimir. Grouped opening inequalities for load 15.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry15
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace R16
noncomputable def fees := total 0 16 15 3 Q15K1.money16 Q15K2.money16 309 Q15K2.v6
noncomputable def unit := 8*unit24 16 15
markerSum account fees unit [143356082046,2230432892817,23622168720323,172933674142670,870374691560135,2936894653727981,6327183710367631,8006014750635446,5143808147982983,1255921910374718,36378228410392,137960248199,1725708303356,14037487306071,73811084110532,239974099873633,433068648044929,326256596426052]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 15 16 Q15K1.money16 Q15K2.money16 :=
  reaches16 15 3 _ _ 309 Q15K2.test Q15K2.v6 (by decide) (by decide)
    (rules2 valid) Q15K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 15 3 Q15K1.money32 Q15K2.money32 317 Q15K2.v6
noncomputable def unit := unit24 32 15
markerSum account fees unit [11247856649,173889220532,1837920862547,13503890792520,68704817760404,236438711067056,524590209907088,688547428566400,456925569400469,111960143464653,2464992707636,11806524286,147866880220,1213031646234,6497197456020,21820811971789,41486209488835,33814770886326]

theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 15 32 Q15K1.money32 Q15K2.money32 :=
  reaches32 15 3 _ _ 317 Q15K2.test Q15K2.v6 (by decide) (by decide)
    (rules2 valid) Q15K2.row6.symm account (by decide +kernel)

end R32

theorem first_15 (valid : Valid allTables) :
    EarlyAt 0 15 16 Q15K1.money16 Q15K2.money16 ∧
    EarlyAt 1 15 32 Q15K1.money32 Q15K2.money32 ∧
    EarlyAt 2 15 64 Q15K1.money64 Q15K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=15) (d:=WinH.denom 2) Q15K1.money64 Q15K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry15

-- 2026-12-18, Kasimir. Grouped opening inequalities for load 16.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry16
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace R16
noncomputable def fees := total 0 16 16 4 Q16K1.money16 Q16K2.money16 322 Q16K2.v6
noncomputable def unit := 8*unit24 16 16
markerSum account fees unit [869402342968,10830003738848,95709805222062,601809245432919,2658351906231920,8009010411324986,15631978154960108,18164411225111741,10880742441485549,2538755712469063,77769789310689,829894353987,8312642418752,56431677733484,254895369167136,727436184483086,1172226555301782,799846171964685]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 16 16 Q16K1.money16 Q16K2.money16 :=
  reaches16 16 4 _ _ 322 Q16K2.test Q16K2.v6 (by decide) (by decide)
    (rules2 valid) Q16K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 16 4 Q16K1.money32 Q16K2.money32 331 Q16K2.v6
noncomputable def unit := unit24 32 16
markerSum account fees unit [67996148089,841536186118,7420518556397,46811853953056,208910695205608,641325858190335,1287309715242853,1548523082294460,955579795131184,223286600834123,5270730446635,70748394528,709349160771,4854525520732,22321465252300,65735545385116,111411716379989,82040715733160]

theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 16 32 Q16K1.money32 Q16K2.money32 :=
  reaches32 16 4 _ _ 331 Q16K2.test Q16K2.v6 (by decide) (by decide)
    (rules2 valid) Q16K2.row6.symm account (by decide +kernel)

end R32

theorem first_16 (valid : Valid allTables) :
    EarlyAt 0 16 16 Q16K1.money16 Q16K2.money16 ∧
    EarlyAt 1 16 32 Q16K1.money32 Q16K2.money32 ∧
    EarlyAt 2 16 64 Q16K1.money64 Q16K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=16) (d:=WinH.denom 2) Q16K1.money64 Q16K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry16

-- 2026-12-18, Kasimir. Grouped opening inequalities for load 17.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry17
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace R16
noncomputable def fees := total 0 16 17 4 Q17K1.money16 Q17K2.money16 335 Q17K2.v6
noncomputable def unit := 8*unit24 16 17
markerSum account fees unit [307275620973,4410296027721,45818423558884,347523770125855,1915791849903219,7544036538581141,20542086911823024,36676897136031347,39440805944532595,22157922811051496,4958118484934417,159374140626188,350216209133,4177532900847,34902334750890,203377799471426,805468797130787,2049375541405414,2984825628494549,1862388523530526]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 17 16 Q17K1.money16 Q17K2.money16 :=
  reaches16 17 4 _ _ 335 Q17K2.test Q17K2.v6 (by decide) (by decide)
    (rules2 valid) Q17K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 17 5 Q17K1.money32 Q17K2.money32 346 Q17K2.v6
noncomputable def unit := unit24 32 17
markerSum account fees unit [344037062393,3550678397596,26866234095972,148542701423049,590653796400958,1637454697162301,3002905166864133,3336885179404924,1926881663120559,431074283423081,10816347847198,355012818056,2968287973635,17430024865879,70230150155873,184217184769219,281766597708611,189303717007952]

theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 17 32 Q17K1.money32 Q17K2.money32 :=
  reaches32 17 5 _ _ 346 Q17K2.test Q17K2.v6 (by decide) (by decide)
    (rules2 valid) Q17K2.row6.symm account (by decide +kernel)

end R32

theorem first_17 (valid : Valid allTables) :
    EarlyAt 0 17 16 Q17K1.money16 Q17K2.money16 ∧
    EarlyAt 1 17 32 Q17K1.money32 Q17K2.money32 ∧
    EarlyAt 2 17 64 Q17K1.money64 Q17K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=17) (d:=WinH.denom 2) Q17K1.money64 Q17K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry17
