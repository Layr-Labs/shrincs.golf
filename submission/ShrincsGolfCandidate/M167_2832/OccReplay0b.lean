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
  [1627531680721948920, 43473752071211058623197038677, 17216378406335222611501704509484, 6817993787415714747524096867916748, 2700054350201145660577784546214849095, 1069291710718688039354211040186413806055, 423573394617672010812364895047698548873809, 167562830976432002735986517637827642003828506],
  [2911496872141400480, 64511878456545638417202933946, 24385656678971236193154665943713, 9217843886847195929106596815727238, 3484378910848140594580388330715689695, 1317131606705732465571010792969096515223, 498027075711802158566779838568096713382993, 187990472454023958364575667133021915918701486],
  [5112463836597651816, 94474139597003541140962941582, 34133345898858112946023112725187, 12332323220789666769198646127099216, 4455660089740942279737815224789788262, 1609854031425613099230156189947159009501, 581820131781407515891306655495851685667285, 209826715701176365224067316056505359197007677]
]

def prefRows0b : List (List Nat) := [
  [410031046781059792221824610922170126316826, 1035815869738246103256076934351552549077, 2615670059201678707209752760790055807, 6604962041050990760617513362621880, 16678458260481458386329506524772],
  [485926882708288443107489508354573186338004, 1285801427562827591261223720859006175103, 3401603654820452664251692393165157232, 8998906523461007864673535979052639, 23806473871280835664424557901561],
  [572178772315730115855878928491625103731379, 1583769437784654617253414848860032397988, 4383507424760599597979463273675525859, 12132648280179594145424518991767805, 33580694235905365584449153035201]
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
