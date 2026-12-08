import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccReplay0

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 0b (`q = 20..22`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay0b

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 20
def qCount : Nat := 3

def mainRows0b : List (List Nat) := [
  [2642229749030519695, 57751530346939415372679998450, 21341027519525712929725852002158, 7886187699448487789001248786208928, 2914194954845734789064002064230389927, 1076875950624170203278486530994082582137, 397961390767861954534023905470712124540718, 146344134363519525546632589431051558663644171], -- q=20
  [4710177261862534875, 85479185188212807652236077706, 30174758923812598938865260970757, 10651902312830199608492184992857121, 3760192385806291955574226473939538225, 1327353072741505676368686018394691534839, 468584090021738435302225373251013119443035, 164472466957041707956740593665853436474968717], -- q=21
  [8242525934313823325, 124865868151219560414302810845, 42163431530588058661446725990418, 14237314000678694086655233028557560, 4807502417803133792851124914498835084, 1623312956720730166256232141948054985936, 548156919186968797077312597375740779498905, 183885792006411434078558522991654625602726719] -- q=22
]

def prefRows0b : List (List Nat) := [
  [455455956755693089818666558953445428067561, 1234268497116824566611100113031868246315, 3340656628794371410005979746746319469, 9040435432291599741119897133760488, 24464631435323224205583267601755], -- q=20
  [539222957691665314529010736737146793956681, 1529290902391104143885195145714458874403, 4332768012254673987390972866759628037, 12274090766377482002294671204510662, 34770167521631290444312824574173], -- q=21
  [634326032438924227630320360243320595123891, 1880311313289498274931856501271275707375, 5569078700619158950752254877983543888, 16492891955718494124277999418865038, 48843331130258325693526032036467] -- q=22
]

def checkShard0b : Bool :=
  let b16P := b16PmfTbl
  let b16T := b16TailTbl
  let k0 := buildKFast true b16P
  let km := buildKFast false b16P
  (List.range qCount).all fun i =>
    let q := qStart + i
    (runMainCached q k0 km b16P b16T == listGetListNat mainRows0b i) &&
    (runPrefCached q k0 km b16P b16T == listGetListNat prefRows0b i)

theorem checkShard0b_ok : checkShard0b = true := by decide +kernel

theorem main_eq_0b {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows0b i := by
  have h := List.all_eq_true.mp checkShard0b_ok i (List.mem_range.mpr hi)
  have hm : runMainCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat mainRows0b i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  rw [← runMainCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hm

theorem pref_eq_0b {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows0b i := by
  have h := List.all_eq_true.mp checkShard0b_ok i (List.mem_range.mpr hi)
  have hp : runPrefCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat prefRows0b i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  rw [← runPrefCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay0b
