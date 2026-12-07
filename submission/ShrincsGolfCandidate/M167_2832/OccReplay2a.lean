import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccReplay2

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 2a (`q = 38..40`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay2a

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 38
def qCount : Nat := 3

def mainRows2a : List (List Nat) := [
  [110064014035209863990495853, 10709485924079325096089018049685, 2136320936977756879439077585087862, 426156013085165610029465070616062439, 85009717337069108656924514557479120099, 16956443330059285366859446154302789058969, 3381863011410289245982621564289167272318530, 663124375011526277299267188104838240734971082], -- q=38
  [312202847195549046991573922, 13798578265434069508398188647570, 2667764858928474385179818311345109, 515787050868763047271823660399212680, 99722024469641487511246384977138513588, 19278645451969210287027561022770105000850, 3726569968120689092655516191572456313036773, 707814546654349421617483636879027086133471729], -- q=39
  [843385860449399574307436633, 17698390296548277195415366135297, 3317993884056750214153046852955192, 622068326077180279690969629009940769, 116626792945821065835819357414664258480, 21863613277153522708897607482484768494660, 4098123528900295334536414244317604557613704, 754381735733821279900984822699200948805466804] -- q=40
]

def prefRows2a : List (List Nat) := [
  [4175130561006095988765337213929227363894273, 20910864289197820694200517003304950410319, 104815022750936758868460046690079168440, 525432160887332651519255720553094849, 2633987795991881599508187245400915], -- q=38
  [4634966329724465437150142654029201959796921, 23950895140634683112012333017092324406476, 123866038149079750224434996916980762629, 640655501820872347769026754381968432, 3313606160103306797870680317025126], -- q=39
  [5134935276893387114166278141229215541516393, 27363089201511141982772301649019414660209, 145933753854883747876969125739749728527, 778374105322647769104055056648131371, 4151691424607166596789067346717775] -- q=40
]

def checkShard2a : Bool :=
  let b16P := b16PmfTbl
  let b16T := b16TailTbl
  let k0 := buildKFast true b16P
  let km := buildKFast false b16P
  (List.range qCount).all fun i =>
    let q := qStart + i
    (runMainCached q k0 km b16P b16T == listGetListNat mainRows2a i) &&
    (runPrefCached q k0 km b16P b16T == listGetListNat prefRows2a i)

theorem checkShard2a_ok : checkShard2a = true := by decide +kernel

theorem main_eq_2a {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows2a i := by
  have h := List.all_eq_true.mp checkShard2a_ok i (List.mem_range.mpr hi)
  have hm : runMainCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat mainRows2a i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  rw [← runMainCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hm

theorem pref_eq_2a {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows2a i := by
  have h := List.all_eq_true.mp checkShard2a_ok i (List.mem_range.mpr hi)
  have hp : runPrefCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat prefRows2a i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  rw [← runPrefCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay2a
