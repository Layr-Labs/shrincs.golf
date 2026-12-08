import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccReplay3c

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 4 (`q = 56..58`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay4

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 56
def qCount : Nat := 3

def mainRows4 : List (List Nat) := [
  [99287308153938009889151239913341, 768058380724086326895075857443980, 80892931067100058649849619816784115, 9780224515680752838514990191880705889, 1183904028856400495347953728778962819762, 143300403067778266347454991054511710253864, 17341839387974374543307922609754187240283468, 2056245954735791725896020690954998729378833536],
  [172520625944292956841419966887041, 983846794776080148379225856375809, 95732095229815551104974342855926993, 11287535066922706831417174356929014577, 1333272387064220006868917799229266105171, 157471833267665133645006576967467228968632, 18594945854512223756780575414297447840578028, 2150250591808646206736271140392228518614773003],
  [295494409134758989045406230951088, 1277706627313812547799538646352123, 113078670146778648958010403063160660, 13002930474121786390410307541023087991, 1499102077134280141524193897383319295691, 172817365797789272952799164320676044206142, 19917866036759755596595580454720609348914486, 2246809081089182234214379417669024545049362812]
]

def prefRows4 : List (List Nat) := [
  [21911983761604803884675149812777204453845596, 180810068746626046160917363388113525739280, 1493476308174704387411620572400068157105, 12337369700892044971462875897430184256, 102015643339472094318027893608338620],
  [23653875515684405320258952073008940011009551, 200025816570541721578786429062490231614490, 1693196849699070880337249309724097944290, 14334383287960303906031525525016000856, 121523748231462887580018848594369858],
  [25506634750406080394732202803009928533453837, 220983924770688607569223505644923146642099, 1916499286588434209510067975762992817251, 16622992021702494229633946604403541962, 144473279297877887503192827842312990]
]

def checkShard4 : Bool :=
  let b16P := b16PmfTbl
  let b16T := b16TailTbl
  let k0 := buildKFast true b16P
  let km := buildKFast false b16P
  (List.range qCount).all fun i =>
    let q := qStart + i
    (runMainCached q k0 km b16P b16T == listGetListNat mainRows4 i) &&
    (runPrefCached q k0 km b16P b16T == listGetListNat prefRows4 i)

theorem checkShard4_ok : checkShard4 = true := by decide +kernel

theorem main_eq_4 {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows4 i := by
  have h := List.all_eq_true.mp checkShard4_ok i (List.mem_range.mpr hi)
  have hm : runMainCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat mainRows4 i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  rw [← runMainCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hm

theorem pref_eq_4 {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows4 i := by
  have h := List.all_eq_true.mp checkShard4_ok i (List.mem_range.mpr hi)
  have hp : runPrefCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat prefRows4 i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  rw [← runPrefCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay4
