import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccReplay2a

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 2b (`q = 41..43`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay2b

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 41
def qCount : Nat := 3

def mainRows2b : List (List Nat) := [
  [2179523745987968586967527871, 22602449291212504809035636143467, 4110792432298971381261805076780094, 747717868458428761587153930881245112, 136002766680838623989986034243427087287, 24735443795356858889086074995011459152573, 4498039314162885356597470511033000343176120, 802861217768333501287999121902015230429093207], -- q=41
  [5409018410414392164367015531, 28746567836268716056024033996792, 5074195509072702545200144343524696, 895841019171970081493357587525177163, 158158529503597017309591324903364894657, 27919968798144461096516662385316304451652, 4927887596045267714764640949799140493740282, 853287458557752104680926378272767699534096428], -- q=42
  [12934534682667805825016439520, 36417681647368724947184668018890, 6241163394462647403275796731362061, 1069978089973913039567591413178595825, 183435127721418334327864001621045448811, 31444844667060326777765092182586450053361, 5389293577048309513914058526208441554295154, 905693995289065008443372998672410957679968167] -- q=43
]

def prefRows2b : List (List Nat) := [
  [5677725786739500368338554566876112775228003, 31185300726656222208301193538397793297123, 171431493262408444845887225761244289204, 942482744412664643219973955215581690, 5181557923489377201597687662512724], -- q=41
  [6266154172260746943355722588227005105346476, 35458507960484293590420326297506895431117, 200821067248614386597372625267676041672, 1137470914664693850078286507153733176, 6442814861084196834934547588863499], -- q=42
  [6903167446056432973799527186425018983729743, 40227009662673003457376413520603281303518, 234617544911561683948293634251655824481, 1368502181557195920418121665453360085, 7982430528760597282136594012901116] -- q=43
]

def checkShard2b : Bool :=
  let b16P := b16PmfTbl
  let b16T := b16TailTbl
  let k0 := buildKFast true b16P
  let km := buildKFast false b16P
  (List.range qCount).all fun i =>
    let q := qStart + i
    (runMainCached q k0 km b16P b16T == listGetListNat mainRows2b i) &&
    (runPrefCached q k0 km b16P b16T == listGetListNat prefRows2b i)

theorem checkShard2b_ok : checkShard2b = true := by decide +kernel

theorem main_eq_2b {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows2b i := by
  have h := List.all_eq_true.mp checkShard2b_ok i (List.mem_range.mpr hi)
  have hm : runMainCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat mainRows2b i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  rw [← runMainCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hm

theorem pref_eq_2b {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows2b i := by
  have h := List.all_eq_true.mp checkShard2b_ok i (List.mem_range.mpr hi)
  have hp : runPrefCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat prefRows2b i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  rw [← runPrefCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay2b
