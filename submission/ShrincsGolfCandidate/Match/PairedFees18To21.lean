import ShrincsGolfCandidate.Match.PairedShared
import ShrincsGolfCandidate.Match.PairedLoad18
import ShrincsGolfCandidate.Match.PairedLoad19
import ShrincsGolfCandidate.Match.PairedLoad20
import ShrincsGolfCandidate.Match.PairedLoad21

-- 2026-12-18, Kasimir. Grouped opening inequalities for load 18.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry18
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace R16
noncomputable def fees := total 0 16 18 5 Q18K1.money16 Q18K2.money16 348 Q18K2.v6
noncomputable def unit := 8*unit24 16 18
markerSum account fees unit [1625043836295,19445250827287,173295106017898,1151566176474000,5653555497876514,20091704598690974,49934836702511927,82209586429176421,82341286098317379,43604076546654904,9385405139300075,314470503031290,1838392480507,18284334634304,131055524597492,669109644035864,2360148188481082,5419606098226516,7204241287198374,4143072307864485]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 18 16 Q18K1.money16 Q18K2.money16 :=
  reaches16 18 5 _ _ 348 Q18K2.test Q18K2.v6 (by decide) (by decide)
    (rules2 valid) Q18K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 18 5 Q18K1.money32 Q18K2.money32 360 Q18K2.v6
noncomputable def unit := unit24 32 18
markerSum account fees unit [127776096554,1513869654609,13401350527028,88822893529949,437231670422933,1568299623463316,3965429820245147,6697985744673770,6921338165787822,3759882340900301,808040272823436,21393290746130,156551704020,1550002592058,11115842112112,57171616221727,205054822972254,485021399695147,676169325554619,417848506873685]

theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 18 32 Q18K1.money32 Q18K2.money32 :=
  reaches32 18 5 _ _ 360 Q18K2.test Q18K2.v6 (by decide) (by decide)
    (rules2 valid) Q18K2.row6.symm account (by decide +kernel)

end R32

theorem first_18 (valid : Valid allTables) :
    EarlyAt 0 18 16 Q18K1.money16 Q18K2.money16 ∧
    EarlyAt 1 18 32 Q18K1.money32 Q18K2.money32 ∧
    EarlyAt 2 18 64 Q18K1.money64 Q18K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=18) (d:=WinH.denom 2) Q18K1.money64 Q18K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry18

-- 2026-12-18, Kasimir. Grouped opening inequalities for load 19.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry19
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace R16
noncomputable def fees := total 0 16 19 6 Q19K1.money16 Q19K2.money16 361 Q19K2.v6
noncomputable def unit := 8*unit24 16 19
markerSum account fees unit [7453071971805,76478448952242,596854634464435,3529859595556506,15625213982338467,50614464524384010,115752036938502853,176894484983019383,165929488638893824,83181497692641956,17267156167898573,599662564127173,8371984757846,71410609806829,448255824305064,2036931968496189,6478392533228072,13559568059931290,16583835655850180,8848525898580815]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 19 16 Q19K1.money16 Q19K2.money16 :=
  reaches16 19 6 _ _ 361 Q19K2.test Q19K2.v6 (by decide) (by decide)
    (rules2 valid) Q19K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 19 6 Q19K1.money32 Q19K2.money32 374 Q19K2.v6
noncomputable def unit := unit24 32 19
markerSum account fees unit [585261516864,5945832596961,46087419199844,271813476562341,1206078990383510,3941487448206300,9164251420037212,14354106998891595,13871165576005260,7121006837921219,1474390547533133,40926498866918,711755101567,6042785248494,37944141343042,173642131531537,561280731575675,1209159625368545,1549044897048700,886488655865360]

theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 19 32 Q19K1.money32 Q19K2.money32 :=
  reaches32 19 6 _ _ 374 Q19K2.test Q19K2.v6 (by decide) (by decide)
    (rules2 valid) Q19K2.row6.symm account (by decide +kernel)

end R32

theorem first_19 (valid : Valid allTables) :
    EarlyAt 0 19 16 Q19K1.money16 Q19K2.money16 ∧
    EarlyAt 1 19 32 Q19K1.money32 Q19K2.money32 ∧
    EarlyAt 2 19 64 Q19K1.money64 Q19K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=19) (d:=WinH.denom 2) Q19K1.money64 Q19K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry19

-- 2026-12-18, Kasimir. Grouped opening inequalities for load 20.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry20
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace R16
noncomputable def fees := total 0 16 20 6 Q20K1.money16 Q20K2.money16 374 Q20K2.v6
noncomputable def unit := 8*unit24 16 20
markerSum account fees unit [2617163874540,30431284096640,273366559387964,1897898002781012,10114237292548041,40773432480314139,121377490252180986,257164750439105047,366880371440487630,323806269489134393,154240822491628697,30948781680945294,1108576714039269,3426941738482,33952451420317,253545457365394,1415916787426492,5797907713533393,16793355176697941,32300398554745154,36592779981870207,18216707150519100]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 20 16 Q20K1.money16 Q20K2.money16 :=
  reaches16 20 6 _ _ 374 Q20K2.test Q20K2.v6 (by decide) (by decide)
    (rules2 valid) Q20K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 20 7 Q20K1.money32 Q20K2.money32 388 Q20K2.v6
noncomputable def unit := unit24 32 20
markerSum account fees unit [2387963576691,21236147759229,146417982237054,778004576343892,3143052175023487,9435735457745524,20312586797384402,29673637611571746,26946233603326159,13124362081582141,2624478390335717,75958277114533,2883649874495,21430716834694,119695015522843,493447673819595,1451926067618204,2872306895607400,3404663286451282,1814839570569795]

theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 20 32 Q20K1.money32 Q20K2.money32 :=
  reaches32 20 7 _ _ 388 Q20K2.test Q20K2.v6 (by decide) (by decide)
    (rules2 valid) Q20K2.row6.symm account (by decide +kernel)

end R32

theorem first_20 (valid : Valid allTables) :
    EarlyAt 0 20 16 Q20K1.money16 Q20K2.money16 ∧
    EarlyAt 1 20 32 Q20K1.money32 Q20K2.money32 ∧
    EarlyAt 2 20 64 Q20K1.money64 Q20K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=20) (d:=WinH.denom 2) Q20K1.money64 Q20K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry20

-- 2026-12-18, Kasimir. Grouped opening inequalities for load 21.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry21
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace R16
noncomputable def fees := total 0 16 21 7 Q21K1.money16 Q21K2.money16 388 Q21K2.v6
noncomputable def unit := 8*unit24 16 21
markerSum account fees unit [11076100251206,112721430274874,900539770893023,5631517688492508,27315768919905649,101114881909994680,278531260875038621,549891734171011448,735925718015423352,613641825982221535,278646546181910541,54151231064674348,1992179403998212,14408353344980,124950585516362,829880196088863,4174502092144782,15558511184295121,41379003323294426,73639883654848109,77721318290542074,36274291693144347]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 21 16 Q21K1.money16 Q21K2.money16 :=
  reaches16 21 7 _ _ 388 Q21K2.test Q21K2.v6 (by decide) (by decide)
    (rules2 valid) Q21K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 21 7 Q21K1.money32 Q21K2.money32 402 Q21K2.v6
noncomputable def unit := unit24 32 21
markerSum account fees unit [880123426712,8844360660377,69943042983824,434316542116988,2100147835665223,7788803740264455,21628767989186050,43361606718319854,59372891586515755,50877758448779231,23591211970265526,4566160490145924,137125439625853,1233991205055,10608647789863,70110240434979,352648730175990,1322862610863781,3572564226489131,6534978293995678,7209119988591433,3597159687333782]

theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 21 32 Q21K1.money32 Q21K2.money32 :=
  reaches32 21 7 _ _ 402 Q21K2.test Q21K2.v6 (by decide) (by decide)
    (rules2 valid) Q21K2.row6.symm account (by decide +kernel)

end R32

theorem first_21 (valid : Valid allTables) :
    EarlyAt 0 21 16 Q21K1.money16 Q21K2.money16 ∧
    EarlyAt 1 21 32 Q21K1.money32 Q21K2.money32 ∧
    EarlyAt 2 21 64 Q21K1.money64 Q21K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=21) (d:=WinH.denom 2) Q21K1.money64 Q21K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry21
