import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccReplay1a

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 1b (`q = 32..34`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay1b

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 32
def qCount : Nat := 3

def mainRows1b : List (List Nat) := [
  [52017282648851316020350, 2100961468900767216973583622389, 511641463762789148271892890718178, 124598606338922450092941017772162370, 30343039042481735681540686100868828684, 7388920599759048580301666516170694999383, 1799291988034644214137649122564188603724959, 432354237232506399984033270106070444426977797], -- q=32
  [230404751189936510462743, 2795584588723691376549473504857, 657515404896588852339141454299497, 154646126215008998088975125318878274, 36372276300025057599046287927558935627, 8554136750637273052897154648558294627118, 2011748689135521398455810450133411422612172, 466552936251169985817477371599178419081337365], -- q=33
  [924112452943091724459947, 3697381198020507627930181439597, 840425871844511651078060004345334, 191031276563291997483341669432845895, 43421793033965349885121523725651848304, 9869237278499063174406784056201834596325, 2243077039989384796754277834075779722577599, 502406885477086244288903829910028436023885352] -- q=34
]

def prefRows1b : List (List Nat) := [
  [2123721632016038646753546788678616659866845, 8713873833570519019978689523123172328926, 35778456314127593330994731994846898822, 146916219471500514139509814267594882, 603283732965087793883218628038129], -- q=32
  [2392433222850447309646494568795105004380586, 10163771762294078181832135403331428524828, 43209423660962289147880033829959858601, 183713410565953365635804538119199032, 781100738546719159141568980128338], -- q=33
  [2687662370999423249652915212091178030388652, 11814260727286008723547650840425882066845, 51970545303345522988964840543482559635, 228637588828100747669607607712375216, 1005869989987940627542460432519790] -- q=34
]

def checkShard1b : Bool :=
  let b16P := b16PmfTbl
  let b16T := b16TailTbl
  let k0 := buildKFast true b16P
  let km := buildKFast false b16P
  (List.range qCount).all fun i =>
    let q := qStart + i
    (runMainCached q k0 km b16P b16T == listGetListNat mainRows1b i) &&
    (runPrefCached q k0 km b16P b16T == listGetListNat prefRows1b i)

theorem checkShard1b_ok : checkShard1b = true := by decide +kernel

theorem main_eq_1b {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows1b i := by
  have h := List.all_eq_true.mp checkShard1b_ok i (List.mem_range.mpr hi)
  have hm : runMainCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat mainRows1b i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  rw [← runMainCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hm

theorem pref_eq_1b {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows1b i := by
  have h := List.all_eq_true.mp checkShard1b_ok i (List.mem_range.mpr hi)
  have hp : runPrefCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat prefRows1b i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  rw [← runPrefCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay1b
