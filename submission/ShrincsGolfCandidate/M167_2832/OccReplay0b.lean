import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccDPFast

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

-- optimize-occdp: v2

private theorem check_main_i0 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + 0) == listGetListNat mainRows0b 0) = true := by
  decide +kernel

private theorem check_pref_i0 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + 0) == listGetListNat prefRows0b 0) = true := by
  decide +kernel

private theorem check_main_i1 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + 1) == listGetListNat mainRows0b 1) = true := by
  decide +kernel

private theorem check_pref_i1 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + 1) == listGetListNat prefRows0b 1) = true := by
  decide +kernel

private theorem check_main_i2 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + 2) == listGetListNat mainRows0b 2) = true := by
  decide +kernel

private theorem check_pref_i2 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + 2) == listGetListNat prefRows0b 2) = true := by
  decide +kernel


theorem main_eq_0b {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows0b i := by
  have hm : _root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + i) = listGetListNat mainRows0b i := by
    have hhi : i < 3 := by unfold qCount at hi; omega
    interval_cases i
    · exact beq_iff_eq.mp check_main_i0
    · exact beq_iff_eq.mp check_main_i1
    · exact beq_iff_eq.mp check_main_i2
  rw [_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast_eq (by unfold qStart qCount Q_CUT at *; omega)] at hm
  exact hm

theorem pref_eq_0b {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows0b i := by
  have hp : _root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + i) = listGetListNat prefRows0b i := by
    have hhi : i < 3 := by unfold qCount at hi; omega
    interval_cases i
    · exact beq_iff_eq.mp check_pref_i0
    · exact beq_iff_eq.mp check_pref_i1
    · exact beq_iff_eq.mp check_pref_i2
  rw [_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast_eq (by unfold qStart qCount Q_CUT at *; omega)] at hp
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay0b
