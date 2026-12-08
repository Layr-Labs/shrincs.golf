import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccReplay2

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 2a (`q = 38..40`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay2a

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 38
def qCount : Nat := 3

def mainRows2a : List (List Nat) := [
  [111549669510594233596330549, 12528161865861764208438987612816, 2499193345079306261084428384667505, 498558480074075693010923979504784981, 99456152325116138838183804940396187871, 19839469050155427229234876238079137711993, 3958203221968004337536116550717966089442230, 780720352373076773520547368259578493945939258],
  [316398099309062012133115324, 16124219635711932489963752722640, 3117371844070662081294086709749460, 602707937610994987659400343017447501, 116526424645481427538612472848363107565, 22528031513599375418182556300016907832099, 4355960290086453697017018232615486415107643, 832229961939438012630372079177780555570862203],
  [854663315801323612772230151, 20659291527223029596639999348992, 3872912859380157522388768521160455, 726068955604148595897522982999263639, 136118502375378371724696756390869257543, 25517391167927538326014722332236598887829, 4784199362834671318734499124350233127388623, 885839096553991004905447369323967200781718367]
]

def prefRows2a : List (List Nat) := [
  [4401280884070487968125664048136138229644078, 22042145551299260972769612223588917483870, 110481161898331084084898072718462593312, 553818034245598769991110532559668682, 2776196555154288979514214441983081],
  [4879612084103817408869803109237112499283016, 25214498814921102240210318996220043241288, 130401404350922001270190722322029627815, 674464392357130610985168607651892353, 3488510847215798181587749374818740],
  [5399034632521839582355725141176799902976805, 28770831954399268474833026950733395547610, 153448335959043817800771035612785941454, 818496884452238839770977648363110024, 4365924530010760877594799953109700]
]

def checkShard2a : Bool :=
  let b16P := b16PmfTbl
  let b16T := b16TailTbl
  let k0 := buildKFast true b16P
  let km := buildKFast false b16P
  (List.range qCount).all fun i =>
    let q := qStart + i
    (runMainCached q k0 km b16P b16T == listGetListNat mainRows2a i) &&
    (runPrefCached q k0 km b16P b16T == listGetListNat prefRows2a i)

theorem checkShard2a_ok : checkShard2a = true := by decide +kernel

theorem main_eq_2a {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows2a i := by
  have h := List.all_eq_true.mp checkShard2a_ok i (List.mem_range.mpr hi)
  have hm : runMainCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat mainRows2a i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  rw [← runMainCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hm

theorem pref_eq_2a {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows2a i := by
  have h := List.all_eq_true.mp checkShard2a_ok i (List.mem_range.mpr hi)
  have hp : runPrefCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat prefRows2a i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  rw [← runPrefCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay2a
