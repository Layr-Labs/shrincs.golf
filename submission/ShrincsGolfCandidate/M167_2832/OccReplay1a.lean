import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccReplay1

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 1a (`q = 29..31`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay1a

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 29
def qCount : Nat := 3

def mainRows1a : List (List Nat) := [
  [421482807900638733552, 1013962545054075450680173320263, 275433468799411255069261101938524, 74818936158515662623577750987100098, 20323885766050797228269846983089143170, 5520771627032085889515558805273151599477, 1500099628255100404026309750525509411841910, 405094668822414836188255537356573448382465227],
  [2036160366892185402479, 1374906460645110116143111667881, 359892326192762654322672654768325, 94204580988974326752881079996427801, 24658787960610059491173088469181179185, 6454573465423307116155467826353110967702, 1689997464554364473871067979958403566909117, 439492818647384498799188923490428648469602888],
  [10770033081301734273762, 1851130349037126481507416169770, 467278949208290485448516631921887, 117954745902509836794389110990974978, 29775204916074738295910116301624151067, 7516029945861767453847712725364481485871, 1897753025709481799347732578962215274170392, 475632095052031601043667454899903888162325246]
]

def prefRows1a : List (List Nat) := [
  [1558066135279878031641372452293869830550053, 5732156601502371761330911569158771084072, 21100128702850910270620946627394993578, 77675935494362011687169109698377095, 285950768521262215994560595951795],
  [1768868491287853380674836921670782618611274, 6753035407725629286436127035754934731029, 25796400239426854594540045803098665607, 98549775237925909514452979864428721, 376492002890935519313861560684177],
  [2001613587482162106690524569989930084107377, 7923606136421061067960006907264874368195, 31386378841229858433626636735579539974, 124336254513737727587813089440493221, 492558816061603867802312014732665]
]

def checkShard1a : Bool :=
  let b16P := b16PmfTbl
  let b16T := b16TailTbl
  let k0 := buildKFast true b16P
  let km := buildKFast false b16P
  (List.range qCount).all fun i =>
    let q := qStart + i
    (runMainCached q k0 km b16P b16T == listGetListNat mainRows1a i) &&
    (runPrefCached q k0 km b16P b16T == listGetListNat prefRows1a i)

theorem checkShard1a_ok : checkShard1a = true := by decide +kernel

theorem main_eq_1a {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows1a i := by
  have h := List.all_eq_true.mp checkShard1a_ok i (List.mem_range.mpr hi)
  have hm : runMainCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat mainRows1a i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  rw [← runMainCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hm

theorem pref_eq_1a {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows1a i := by
  have h := List.all_eq_true.mp checkShard1a_ok i (List.mem_range.mpr hi)
  have hp : runPrefCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat prefRows1a i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  rw [← runPrefCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay1a
