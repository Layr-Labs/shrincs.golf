import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccReplay2b

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 3 (`q = 44..46`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay3

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 44
def qCount : Nat := 3

def mainRows3 : List (List Nat) := [
  [29890268648514868959785861765, 45964843191915691879481249918219, 7650351060100418854236887110115056, 1274156986570465828410097720230763717, 212208870911973141270992725535764308052, 35339644375940756096834553712096884329989, 5883937560382751235155634110578902539080433, 960113321750908719357448724610621096942467162], -- q=44
  [66922860556349755881965568787, 57813258134629613914353444510963, 9346984333575028603231061200489086, 1512951217792500748152316038686805295, 244894318899439528872187303827493272596, 39635951624822908659411300858080727909438, 6413555012125573440430514233537984012267190, 1016576778583208390087265380336841822580935529], -- q=45
  [145504356120211338968909301998, 72482815727393927621941678189337, 11383856523363696624820253459040993, 1791543739801841475377488016517946983, 281947462983910418543140706471808091596, 44367457020086737080556288600309580555792, 6979936516011304362004800084786542507020919, 1075114449373371563350703810455869952805954638] -- q=46
]

def prefRows3 : List (List Nat) := [
  [7591845942530216277523637681299562209561921, 45538629269047503913140219896925783556285, 273394400729618667391321637529874036287, 1641502623371715434901129055428540980, 9855956644151636129350171630466561], -- q=44
  [8335405785220448905880512203580776275791576, 51444926695837220579498097288805988131301, 317789059671363568414972869381531220613, 1963259239423643030058454322524239112, 12128934383487602289065955711104677], -- q=45
  [9137201194106126717128397284595808796480887, 58001417786068805100237360929390450230583, 368508862471059417808352216370521673409, 2341529259734891409273455880841675653, 14878506555791899309092278144628600] -- q=46
]

def checkShard3 : Bool :=
  let b16P := b16PmfTbl
  let b16T := b16TailTbl
  let k0 := buildKFast true b16P
  let km := buildKFast false b16P
  (List.range qCount).all fun i =>
    let q := qStart + i
    (runMainCached q k0 km b16P b16T == listGetListNat mainRows3 i) &&
    (runPrefCached q k0 km b16P b16T == listGetListNat prefRows3 i)

theorem checkShard3_ok : checkShard3 = true := by decide +kernel

theorem main_eq_3 {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows3 i := by
  have h := List.all_eq_true.mp checkShard3_ok i (List.mem_range.mpr hi)
  have hm : runMainCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat mainRows3 i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  rw [← runMainCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hm

theorem pref_eq_3 {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows3 i := by
  have h := List.all_eq_true.mp checkShard3_ok i (List.mem_range.mpr hi)
  have hp : runPrefCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat prefRows3 i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  rw [← runPrefCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay3
