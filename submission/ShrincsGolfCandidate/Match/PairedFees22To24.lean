import ShrincsGolfCandidate.Match.PairedShared
import ShrincsGolfCandidate.Match.PairedLoad22
import ShrincsGolfCandidate.Match.PairedLoad23
import ShrincsGolfCandidate.Match.PairedLoad24

-- 2026-12-18, Kasimir. Grouped opening inequalities for load 22.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry22
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace R16
noncomputable def fees := total 0 16 22 8 Q22K1.money16 Q22K2.money16 401 Q22K2.v6
noncomputable def unit := 8*unit24 16 22
markerSum account fees unit [42455299240147,384182454012393,2763822775742367,15725152929930519,70001506947190248,239592548231903158,614286648524644533,1135705264813874035,1431877296181086320,1132027051364855526,491435163701746990,92659626964903255,3488261270518515,54881834940621,423214925166978,2531212044397606,11584701988610284,39624742751250519,97436311387666174,161378009411454439,159461280420490083,70068076553149104]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 22 16 Q22K1.money16 Q22K2.money16 :=
  reaches16 22 8 _ _ 401 Q22K2.test Q22K2.v6 (by decide) (by decide)
    (rules2 valid) Q22K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 22 8 Q22K1.money32 Q22K2.money32 416 Q22K2.v6
noncomputable def unit := unit24 32 22
markerSum account fees unit [3375530462577,30158284239547,214740481766396,1213060028064947,5382419293701059,18452692552950576,47676836049585440,89463053563010621,115311546372460270,93588074449988973,41437778665272378,7777873032555036,241330401223588,4702322655159,35942543820382,213871189486644,978575020163484,3367956548978359,8406220062183243,14301798377043705,14757156489053616,6922609043564669]

theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 22 32 Q22K1.money32 Q22K2.money32 :=
  reaches32 22 8 _ _ 416 Q22K2.test Q22K2.v6 (by decide) (by decide)
    (rules2 valid) Q22K2.row6.symm account (by decide +kernel)

end R32

theorem first_22 (valid : Valid allTables) :
    EarlyAt 0 22 16 Q22K1.money16 Q22K2.money16 ∧
    EarlyAt 1 22 32 Q22K1.money32 Q22K2.money32 ∧
    EarlyAt 2 22 64 Q22K1.money64 Q22K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=22) (d:=WinH.denom 2) Q22K1.money64 Q22K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry22

-- 2026-12-18, Kasimir. Grouped opening inequalities for load 23.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry23
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace R16
noncomputable def fees := total 0 16 23 8 Q23K1.money16 Q23K2.money16 413 Q23K2.v6
noncomputable def unit := 8*unit24 16 23
markerSum account fees unit [14773921977127,149511018086608,1218077772165658,7970731346546824,41605579054329820,171162591195411050,544877577452891404,1306845639053982469,2272429321955906591,2709117240883791786,2037126609722785098,847626665427784506,155300547698876789,5963366533753596,21853389424010,192107845649541,1333798024387889,7256315922322484,30467700004440923,96305773279484569,220241934618800580,341185933948859277,316994101932124700,131619691059031234]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 23 16 Q23K1.money16 Q23K2.money16 :=
  reaches16 23 8 _ _ 413 Q23K2.test Q23K2.v6 (by decide) (by decide)
    (rules2 valid) Q23K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 23 9 Q23K1.money32 Q23K2.money32 430 Q23K2.v6
noncomputable def unit := unit24 32 23
markerSum account fees unit [11901392930725,95720891246133,619885141443320,3212094348808768,13169024390409296,41981572834756568,101435144485747258,178929447485686054,217919358390822493,168058199679762661,71244537685611876,12990036632442851,414870024576333,16477509724386,113379557121133,613570487800718,2575052315464390,8187922922475805,18999235550442027,30216611411298970,29290503600267539,12966697059307924]

theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 23 32 Q23K1.money32 Q23K2.money32 :=
  reaches32 23 9 _ _ 430 Q23K2.test Q23K2.v6 (by decide) (by decide)
    (rules2 valid) Q23K2.row6.symm account (by decide +kernel)

end R32

theorem first_23 (valid : Valid allTables) :
    EarlyAt 0 23 16 Q23K1.money16 Q23K2.money16 ∧
    EarlyAt 1 23 32 Q23K1.money32 Q23K2.money32 ∧
    EarlyAt 2 23 64 Q23K1.money64 Q23K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=23) (d:=WinH.denom 2) Q23K1.money64 Q23K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry23

-- 2026-12-18, Kasimir. Grouped opening inequalities for load 24.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry24
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace R16
noncomputable def fees := total 0 16 24 9 Q24K1.money16 Q24K2.money16 426 Q24K2.v6
noncomputable def unit := 8*unit24 16 24
markerSum account fees unit [53691733477645,489133752982718,3624137138011627,21751606429962760,104892047789263943,401159210361281452,1193814620735503141,2690263550332326835,4416549634693987276,4995110897078756200,3582556152248894862,1432008774245155209,255305877852992986,9971308754041779,78955586483981,624842573384264,3945498693830967,19687668603465677,76367447403487284,224397300375493923,479685492984237003,698087948901976875,612148855014775362,240960410505354105]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 24 16 Q24K1.money16 Q24K2.money16 :=
  reaches16 24 9 _ _ 426 Q24K2.test Q24K2.v6 (by decide) (by decide)
    (rules2 valid) Q24K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 24 9 Q24K1.money32 Q24K2.money32 444 Q24K2.v6
noncomputable def unit := unit24 32 24
markerSum account fees unit [4346373760374,39005412569085,285265567672012,1694172121770115,8109002036150229,30900974412279683,92067510548811849,208943123716230644,347808849921899484,401594456704355340,295134184191012591,120078087860313712,21299355981368905,697862960056388,6865763029482,53684897483965,335899692070314,1666973519277091,6461765978370439,19095060395043102,41401466710376643,61823528537740012,56515420222062469,23689721875028721]

theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 24 32 Q24K1.money32 Q24K2.money32 :=
  reaches32 24 9 _ _ 444 Q24K2.test Q24K2.v6 (by decide) (by decide)
    (rules2 valid) Q24K2.row6.symm account (by decide +kernel)

end R32

theorem first_24 (valid : Valid allTables) :
    EarlyAt 0 24 16 Q24K1.money16 Q24K2.money16 ∧
    EarlyAt 1 24 32 Q24K1.money32 Q24K2.money32 ∧
    EarlyAt 2 24 64 Q24K1.money64 Q24K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=24) (d:=WinH.denom 2) Q24K1.money64 Q24K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry24
