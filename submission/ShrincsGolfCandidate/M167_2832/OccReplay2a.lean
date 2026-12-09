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
  [110584346616599159238955731, 15991048401633939710435598783997, 3010220385754353177264575889437481, 566659709366114098560130164396741520, 106670283398300939888147209021714250915, 20078182456925237348876687908706466356155, 3778319816204388861200014386322079262715607, 698109511434474742589608609304632156921741636], -- q=38
  [313658277261750383471307630, 20541109639482673056922112954917, 3749336699085119362210706016432732, 684370591614199373385296976123320094, 124918062884961696198497064825405860206, 22799091366544917002365697357266906200677, 4160010606469053452413714382421477010337715, 744867492266083731561162545723186532264335572], -- q=39
  [847269957639031107902708664, 26267867295474393379339840192242, 4651322720751903003305096512917487, 823648572073677007441996486235428645, 145849314614740934419627536967598350674, 25824019666647339893375036465448708686378, 4571082567941117352790266443114370187629434, 793570454046435885637874689877611269129741669] -- q=40
]

def prefRows2a : List (List Nat) := [
  [4824277934745203970324400495564552987531699, 25614430225495785281652091266194362235775, 136060527682931955893202383270276362088, 722778126999154730247087742798849027, 3839549527494678671554462389242536], -- q=38
  [5345850583765498297349223921736147674851617, 29271282358562950482258776338491471490537, 160352261565047706441502401188331462859, 878486205172257423918355528357856203, 4812794756756789633605245364898631], -- q=39
  [5911987590448831383658388678626086308624887, 33366940800750656382766151486321936424983, 188416967208550291756788917999942704856, 1064023300157902296664687521677271160, 6008760943518619936170926150211235] -- q=40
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
