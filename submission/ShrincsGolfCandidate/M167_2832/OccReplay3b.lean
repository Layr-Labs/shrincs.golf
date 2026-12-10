import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccReplay3a

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 3b (`q = 50..52`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay3b

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 50
def qCount : Nat := 3

def mainRows3b : List (List Nat) := [
  [2527795959987792523947521751842, 251388004859658470350853421421696, 33307236435406360556477757110222925, 4458259640046803651549558637240176136, 596790092243561956735037088453227833721, 79877224718376619579531404753900224856964, 10685829057070548344724927638549593092604415, 1394961577400061017792968764655021064590418388], -- q=50
  [4873855770828530144553720093585, 310918348973640851921856127717708, 39907907063661031462549736429367375, 5204737020006041594139043664843279790, 678872656579654890156469857237559713479, 88536427626904588568974529244728163237015, 11540643719269947905561117386865442009016793, 1467187145976969379042934574858387689340497163], -- q=51
  [9212899650348483411099797625675, 384531817920171839861886643487223, 47696503735046670860472593303806217, 6062735102443157799833827669333839403, 770781663950788234769763138080733858033, 97980001629443936256475455808276397383250, 12448249715765698853712680167586881446122611, 1541708949255899622429487062922867011235603952] -- q=52
]

def prefRows3b : List (List Nat) := [
  [14735020605714815828976758969710803623215892, 109987519582624572974177249325311689367414, 821572236808419124461446978352182354536, 6137362476391230322990511182471738947, 45850537940238592422627339527771827], -- q=50
  [16014848447538978504417686024267864853074322, 122680291527160503645976741606249204886982, 940466310137690971793269762769801117617, 7210175666369297978848017226830178129, 55282698261679396304970795211267228], -- q=51
  [17383688985233367692303186368338497774647280, 136619724834041352273863185828004022124516, 1074503665728790859171948765391069782219, 8451564024157950278011067249245271734, 66485755647768904028791331851607119] -- q=52
]

def checkShard3b : Bool :=
  let b16P := b16PmfTbl
  let b16T := b16TailTbl
  let k0 := buildKFast true b16P
  let km := buildKFast false b16P
  (List.range qCount).all fun i =>
    let q := qStart + i
    (runMainCached q k0 km b16P b16T == listGetListNat mainRows3b i) &&
    (runPrefCached q k0 km b16P b16T == listGetListNat prefRows3b i)

theorem checkShard3b_ok : checkShard3b = true := by decide +kernel

theorem main_eq_3b {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows3b i := by
  have h := List.all_eq_true.mp checkShard3b_ok i (List.mem_range.mpr hi)
  have hm : runMainCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat mainRows3b i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  rw [← runMainCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hm

theorem pref_eq_3b {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows3b i := by
  have h := List.all_eq_true.mp checkShard3b_ok i (List.mem_range.mpr hi)
  have hp : runPrefCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat prefRows3b i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  rw [← runPrefCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay3b
