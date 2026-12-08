import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccReplay4a

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 4b (`q = 62..64`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay4b

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 62
def qCount : Nat := 3

def mainRows4b : List (List Nat) := [
  [2231524934652235642233822646219111, 4305106791176627898000376405605647, 216694025567319263901358796415881427, 22498768893316759370695342420690320521, 2360133222476651823098060558543153623070, 247575991896270523408717502223429514838477, 25962410872514370008133913218722672275609127, 2658686524299806444463324217237362881841766425],
  [3590522006311876518103432835427297, 6081975216152259973503992610822154, 254230715912636898086797621356329144, 25696644960454947093787074791769480931, 2634261802840412517017285516945401601926, 270054809798004278902433096808601920325339, 27675843166967072817328502596900918548970556, 2768074536433927487722428868017854283836696411],
  [5714380382016096609608766337811356, 8705713968867445514019448094202652, 298104648303861742632099522139065700, 29302714970846056546913800434216136847, 2936230214782202392994625278369536666977, 294242484461320184279854863956637961991138, 29475977187738413596490055013399869592519442, 2880025899398817461872195265359217734599885942]
]

def prefRows4b : List (List Nat) := [
  [34134060358787390620626782035456584010285931, 324985273550585763144439928499754045394108, 3097353563394223356785692881235913838132, 29525335337359496621432921853959555849, 283640196499795398812879335806153444],
  [36623270752433323201045650643167186921793267, 356786097364226972699910225479609432180476, 3479467313827476256199241237052392947583, 33939649261950264229125670355547414408, 334580156676446095566664939563378068],
  [39257255970681623430102602472986340400190610, 391241097757352641156904403736585029904255, 3903244015110061724512244075721258798548, 38950588837523345789120907689491498113, 394293475104119759713211653816537628]
]

def checkShard4b : Bool :=
  let b16P := b16PmfTbl
  let b16T := b16TailTbl
  let k0 := buildKFast true b16P
  let km := buildKFast false b16P
  (List.range qCount).all fun i =>
    let q := qStart + i
    (runMainCached q k0 km b16P b16T == listGetListNat mainRows4b i) &&
    (runPrefCached q k0 km b16P b16T == listGetListNat prefRows4b i)

theorem checkShard4b_ok : checkShard4b = true := by decide +kernel

theorem main_eq_4b {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows4b i := by
  have h := List.all_eq_true.mp checkShard4b_ok i (List.mem_range.mpr hi)
  have hm : runMainCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat mainRows4b i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  rw [← runMainCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hm

theorem pref_eq_4b {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows4b i := by
  have h := List.all_eq_true.mp checkShard4b_ok i (List.mem_range.mpr hi)
  have hp : runPrefCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat prefRows4b i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  rw [← runPrefCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay4b
