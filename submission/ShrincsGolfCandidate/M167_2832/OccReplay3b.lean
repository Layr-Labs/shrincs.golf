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
  [2548770536840344609170069130031, 201826698624966120696527786663942, 28117610389964284647505864306582465, 3967283029236591972581135494776214139, 559816147803994207582522816341161620249, 78988565961335087989226729441550256948394, 11144293035001538509531160591548920827209778, 1545196076015429145461305737985468018258352498],
  [4913973688995196023555239649393, 250389876453607853491408874369423, 33734199453028573935687393468894462, 4635774903338685626924640474492064225, 637140937893100638187581083115744220129, 87561698427972178023719551879588277969955, 12032437169255824888726780836562843385383229, 1624141026035476930791741829708076637230786089],
  [9288089930759879499796030882556, 310816566175706392433729940806407, 40370709035935637096290938071384886, 5404868648936367391748357243050852418, 723771799923764942571002501140398588784, 96913149014475932151659304445874136817219, 12975250709739429896574144278652066194629802, 1705553997208979194096397662012075552879011730]
]

def prefRows3b : List (List Nat) := [
  [13512702868542421046814288346097381386141752, 95657910201494727619197342832177483989022, 677822875497924904574479623622164672661, 4803493368426386400945945043773067209, 34043512900277753375726822342222954],
  [14691626783160860013839583827809396109544374, 106778599974735511548357969139006519417641, 776816472629270329702787424529626448467, 5651950674280989845255462909110226949, 41127618575313867634881872417304439],
  [15952959654390522515907034788659452317369173, 119000517802369592346769623805623616457162, 888544977432898123984381241148722436740, 6635228524362965916960638000838178153, 49558328266649321817038813229176115]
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
