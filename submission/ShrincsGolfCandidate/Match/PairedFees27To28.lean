import ShrincsGolfCandidate.Match.PairedShared
import ShrincsGolfCandidate.Match.PairedLoad27
import ShrincsGolfCandidate.Match.PairedLoad28

-- 2026-12-18, Kasimir. Grouped opening inequalities for load 27.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry27
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace R16
noncomputable def fees := total 0 16 27 11 Q27K1.money16 Q27K2.money16 465 Q27K2.v6
noncomputable def unit := 8*unit24 16 27
markerSum account fees unit [202394725521209,1701041676860840,11931407377531175,69552584798057425,334576987044623982,1314218975850645095,4153385251871728229,10347701106908425243,19760714729301590873,27817100882984675504,27306728725552162145,17235398489934369725,6178414827134238414,1022067548932353109,41427668653535239,331924421885271,2460745648868084,14994806108457364,74494554923044468,297916718847509025,941193980787651561,2284841450133732493,4087534860271402140,5037977370447605017,3784041785113996033,1289921522553994087]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 27 16 Q27K1.money16 Q27K2.money16 :=
  reaches16 27 11 _ _ 465 Q27K2.test Q27K2.v6 (by decide) (by decide)
    (rules2 valid) Q27K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 27 11 Q27K1.money32 Q27K2.money32 485 Q27K2.v6
noncomputable def unit := unit24 32 27
markerSum account fees unit [16826395564250,138999814271084,959907263567898,5520419127908291,26263627615491966,102342424177377184,322080763296033086,802803950331119792,1542495871370694715,2198845144512359518,2199658816933018286,1419301215938203664,516653282340730950,85012781750232054,2957975587789874,29573510040719,215991478046596,1299644559679421,6394091660051166,25416376252696286,80189476289254095,195617336372762261,354578683463039768,447763468236044316,349837313023802997,126585843237565560]

theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 27 32 Q27K1.money32 Q27K2.money32 :=
  reaches32 27 11 _ _ 485 Q27K2.test Q27K2.v6 (by decide) (by decide)
    (rules2 valid) Q27K2.row6.symm account (by decide +kernel)

end R32

theorem first_27 (valid : Valid allTables) :
    EarlyAt 0 27 16 Q27K1.money16 Q27K2.money16 ∧
    EarlyAt 1 27 32 Q27K1.money32 Q27K2.money32 ∧
    EarlyAt 2 27 64 Q27K1.money64 Q27K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=27) (d:=WinH.denom 2) Q27K1.money64 Q27K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry27

-- 2026-12-18, Kasimir. Grouped opening inequalities for load 28.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry28
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace R16
noncomputable def fees := total 0 16 28 12 Q28K1.money16 Q28K2.money16 478 Q28K2.v6
noncomputable def unit := 8*unit24 16 28
markerSum account fees unit [618951118814281,4803183807268496,31295642453968707,170356432261446438,768770496097130204,2844534574996898093,8499828606556863522,20091724826346105885,36523219597127074111,49100362486810332496,46188928366025943356,28049328989286122398,9728215028637456835,1572758514325140240,64300166890091703,1009860428326984,6912818630747637,39130026616074589,181527534249508921,681012424312054583,2026552034207133426,4651141331217974096,7893473921361854307,9258832676247643575,6638806980676454475,2166966352237734969]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 28 16 Q28K1.money16 Q28K2.money16 :=
  reaches16 28 12 _ _ 478 Q28K2.test Q28K2.v6 (by decide) (by decide)
    (rules2 valid) Q28K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 28 12 Q28K1.money32 Q28K2.money32 499 Q28K2.v6
noncomputable def unit := unit24 32 28
markerSum account fees unit [51692521996479,394189189498930,2528140509788891,13573935537753739,60569711936769301,222285133196260524,661285497678624452,1563471274879600122,2858656266750378003,3890098943288803717,3727157642846736063,2312220457831416964,813809177851363857,130871772014846110,4624471555458686,90390812335492,609419604177907,3405517076969959,15641817880272620,58312973473664681,173253675480585255,399463762395320663,686651802027539408,824830068405639387,614792357929059234,212807963429535414]

theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 28 32 Q28K1.money32 Q28K2.money32 :=
  reaches32 28 12 _ _ 499 Q28K2.test Q28K2.v6 (by decide) (by decide)
    (rules2 valid) Q28K2.row6.symm account (by decide +kernel)

end R32

theorem first_28 (valid : Valid allTables) :
    EarlyAt 0 28 16 Q28K1.money16 Q28K2.money16 ∧
    EarlyAt 1 28 32 Q28K1.money32 Q28K2.money32 ∧
    EarlyAt 2 28 64 Q28K1.money64 Q28K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=28) (d:=WinH.denom 2) Q28K1.money64 Q28K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry28
