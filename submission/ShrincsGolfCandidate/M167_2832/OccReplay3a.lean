import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccReplay3

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 3a (`q = 47..49`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay3a

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 47
def qCount : Nat := 3

def mainRows3a : List (List Nat) := [
  [311752299179449555358161791805, 105012690569232612056124851980304, 16021961311266337434839882855110883, 2451775222735570633500594450373337434, 375191036522529907627333501291790012615, 57410911664506929422719313160592990198470, 8784800077073084843413436317086774020825196, 1322944072995909553130922413052332706153340518],
  [642881665753286792187827604896, 130803246367656428502639434984200, 19379527938984964521359604608343647, 2885406553327115802499578836474638633, 429619048833580264622176445393907897349, 63963022657402965523604331439414761768640, 9522725492730523438837097391038411799201199, 1394622055294697199693446102140760760130680476],
  [1294466369782397639258981578288, 162593533355087190294801407633863, 23374902971296898160991265547387216, 3387395870776437917391653064271693262, 490912778069996366416570568945153784544, 71139440239687454839125191591395281276427, 10308482339594619764297205453270001815662194, 1468697589705127826589176994931445550315062403]
]

def prefRows3a : List (List Nat) := [
  [10428916496486659148007838301390486354666221, 68078332770270308791038795649861260768762, 444820704606180956288520073597857571363, 2906743170791223179507026715319231285, 18995011435734172749985142865618963],
  [11385348221278484669854937847646420125373547, 76384926057579003930324810065722779038275, 512954623479795666150728631671560027375, 3445052308641428569650951597094439977, 23138157686741517298513976611007808],
  [12411967772235488031760857997235756155678876, 85553265352680661580809983290745087942736, 590263475057800648347316267996374817709, 4072872640790578286614874685409078919, 28104744295354480364298743319492340]
]

def checkShard3a : Bool :=
  let b16P := b16PmfTbl
  let b16T := b16TailTbl
  let k0 := buildKFast true b16P
  let km := buildKFast false b16P
  (List.range qCount).all fun i =>
    let q := qStart + i
    (runMainCached q k0 km b16P b16T == listGetListNat mainRows3a i) &&
    (runPrefCached q k0 km b16P b16T == listGetListNat prefRows3a i)

theorem checkShard3a_ok : checkShard3a = true := by decide +kernel

theorem main_eq_3a {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows3a i := by
  have h := List.all_eq_true.mp checkShard3a_ok i (List.mem_range.mpr hi)
  have hm : runMainCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat mainRows3a i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  rw [← runMainCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hm

theorem pref_eq_3a {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows3a i := by
  have h := List.all_eq_true.mp checkShard3a_ok i (List.mem_range.mpr hi)
  have hp : runPrefCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat prefRows3a i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  rw [← runPrefCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay3a
