import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccReplay0c

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 1 (`q = 26..28`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay1

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 26
def qCount : Nat := 3

def mainRows1 : List (List Nat) := [
  [41493770423053115044, 387943357256666763628054365573, 118373854998301334362415855767652, 36119633153443589009236495783767210, 11021270093959089623362799434091428624, 3362967139205038462104750649044262576106, 1026477825293487541792104646373988595654971, 311956389479578021304202888294506694040512472],
  [69531868090309736323, 538873363190713618702465159067, 158035315106577351524613273262710, 46347000070061315682270641729756591, 13592200288012923518510231543754982246, 3986199398384137187045027780179109437038, 1169398032467611976791105377090448425543357, 341364986477960061513417314515584303371195664],
  [135807548821977449251, 742156180350955042543560767825, 209381980131952216523083156634410, 59072225367835936789982562270622607, 16665866174324473769823704543076733888, 4701884345505313787767456819189460871029, 1326927293356717727657581654043081060828412, 372398330248190457011123838966945417904268018]
]

def prefRows1 : List (List Nat) := [
  [1041626166353587791504383917698955149085031, 3412291546221691374709862929527292124431, 11182283207807853183683099253777371629, 36647149276129401206358845641006992, 120102599467442735869561319511861],
  [1195925524570738720671252640173583046320928, 4075890607722866168274307378277914045291, 13897062957964613996120783581259764677, 47386254179619463519273694548606731, 161578877864428148407484472904493],
  [1367593032909572782350308041232875706566601, 4844704665363976169708945483875007601515, 17170698122726362030855817647428593342, 60861186621193147334702017900168737, 215722787929858492211648879116197]
]

def checkShard1 : Bool :=
  let b16P := b16PmfTbl
  let b16T := b16TailTbl
  let k0 := buildKFast true b16P
  let km := buildKFast false b16P
  (List.range qCount).all fun i =>
    let q := qStart + i
    (runMainCached q k0 km b16P b16T == listGetListNat mainRows1 i) &&
    (runPrefCached q k0 km b16P b16T == listGetListNat prefRows1 i)

theorem checkShard1_ok : checkShard1 = true := by decide +kernel

theorem main_eq_1 {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows1 i := by
  have h := List.all_eq_true.mp checkShard1_ok i (List.mem_range.mpr hi)
  have hm : runMainCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat mainRows1 i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  rw [← runMainCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hm

theorem pref_eq_1 {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows1 i := by
  have h := List.all_eq_true.mp checkShard1_ok i (List.mem_range.mpr hi)
  have hp : runPrefCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat prefRows1 i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  rw [← runPrefCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay1
