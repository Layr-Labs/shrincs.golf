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
  [8824280803971437255, 136675573564721440075044503794, 47258191818141961105063289010940, 16340427227555190198847428059560818, 5650030300843127133010116422406131322, 1953640365259685671621373501271274292671, 675727059623734720389302786553310792314521, 233106064946436366374601902484439979789710231],
  [14990029944577333490, 195508772629133027795447984194, 64771583551246735508724444933755, 21458673841986438346925468053274504, 7109224467289173261801912405513463328, 2355303960223488494406607087260067735441, 780561880419981809990310829731884822425371, 257863574624485735925063327604673939669639021],
  [25088802652603937859, 276750298276031275046393712354, 87946144377108373114624046196301, 27947669262348703119941277471332957, 8881274065972426411920935129478008432, 2822338170806559414780692876572967143470, 897179623411122853362179253225506763061425, 284134911093272822463471509825671607310528253]
]

def prefRows0c : List (List Nat) := [
  [669780588386015842970178935287765801540071, 1936914034328565186560848022921678273053, 5601603256959942429592229858433831127, 16200375674644430847600156761920017, 46853147399583670915040014027348],
  [779791678799144665893839140899555334558141, 2353261874084479753544050513910404058079, 7102869230930137024137581158921351196, 21439457487912761379293128161479332, 64713565111544571703851719878489],
  [903340136986500019654755343661605956970417, 2841747090660677354978291948287989270368, 8941968502794464702160395533928935834, 28138574307569034161551066153733734, 88546850236233357612517509087636]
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
