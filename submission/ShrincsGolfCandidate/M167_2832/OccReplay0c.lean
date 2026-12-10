import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccReplay0b

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 0c (`q = 23..25`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay0c

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 23
def qCount : Nat := 3

def mainRows0c : List (List Nat) := [
  [14179022365719588007, 180200213048492671058721681234, 58276399069789717493193690922903, 18846469179766577066270786557829737, 6094897833450850895182743184505305133, 1971023855130650466331921076549137870535, 637428525071652603729459397246268821104789, 204617683776023904889620510955638781533854881], -- q=23
  [24006709609768436626, 257149531864054372350762797946, 79738577708893427849907144148722, 24725841994383870629326190634413314, 7667126807909939155839086187370973035, 2377392660156694162816710896198698674444, 737185700979094199797972652856433570306403, 226702158865612625929071319510706505002028660], -- q=24
  [40049599676303409487, 363146988769530164836452359857, 108088174608344852916710051500769, 32171680944593600055011254558043518, 9575646185537147395849416343649009043, 2850013014413482255419733385408171264527, 848254806223442351627523648173397927666204, 250173732070122907234952848007910190746529250] -- q=25
]

def prefRows0c : List (List Nat) := [
  [741842585322585543775814015082788794684754, 2295620381507740414205695811798335235101, 7099003674040245619232569690467434195, 21951503683902424217350294314046801, 67877737488420631926542389838486], -- q=23
  [862920529639881375971259124653339350598846, 2784455696098036213971081090509577289596, 8980133958913559328627641810293429698, 28960309008430067776986012895259042, 93394390010187666036496701748718], -- q=24
  [998781835816741814541904266104332096534974, 3357086114792245555695758896180059237163, 11279343806276813101002054683802886122, 37895727371667944491478189849254377, 127319444961764236870377350659369] -- q=25
]

def checkShard0c : Bool :=
  let b16P := b16PmfTbl
  let b16T := b16TailTbl
  let k0 := buildKFast true b16P
  let km := buildKFast false b16P
  (List.range qCount).all fun i =>
    let q := qStart + i
    (runMainCached q k0 km b16P b16T == listGetListNat mainRows0c i) &&
    (runPrefCached q k0 km b16P b16T == listGetListNat prefRows0c i)

theorem checkShard0c_ok : checkShard0c = true := by decide +kernel

theorem main_eq_0c {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows0c i := by
  have h := List.all_eq_true.mp checkShard0c_ok i (List.mem_range.mpr hi)
  have hm : runMainCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat mainRows0c i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  rw [← runMainCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hm

theorem pref_eq_0c {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows0c i := by
  have h := List.all_eq_true.mp checkShard0c_ok i (List.mem_range.mpr hi)
  have hp : runPrefCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat prefRows0c i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  rw [← runPrefCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay0c
