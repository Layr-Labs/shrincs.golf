import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccReplay1a

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 1b (`q = 32..34`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay1b

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 32
def qCount : Nat := 3

def mainRows1b : List (List Nat) := [
  [52765238191308621392638, 3198548835560634092055505780952, 732983856294498070045021382142150, 167971481016542601179702375217250371, 38492346417503254789827587214196014552, 8820291758895981085164682972865735992570, 2020860675777747930668705477406724834539951, 456323442017349608518371404823999338776290691], -- q=32
  [232270124700688196643049, 4241648768059359777885609068014, 939239878767504855850548693732646, 207978320018562591222733654081855232, 46052920674834065445311052051651978347, 10196807077144185006183004207639942985794, 2257395426247209814916173633896655672144157, 492195911916382056383745231445845054863808539], -- q=33
  [929689082829764819326616, 5591300202091987208554892232638, 1197118013940878695538279524049665, 256307243606232278260758099456411628, 54875975079416488877322963775461154719, 11748158151610197801511710678585979467164, 2514694493462252457115048178473564168992943, 529787603299507172985932283397885813352494387] -- q=34
]

def prefRows1b : List (List Nat) := [
  [2483659332725309588794762316963421681438043, 10835514543238115211532409270713456120057, 47281550528545641413628142190530494603, 206323498108677817461033761997574051, 900341048731412529153843696629275], -- q=32
  [2791898339354168823015530395522763054698302, 12604655647524952728198003262929567595482, 56920682046709569874974656588782080664, 257055200029614090964933164628948843, 1160871930863515278865777360328219], -- q=33
  [3129871513323156902145202228866770544218946, 14613435172345857767107415980964225806240, 68250639593893050509963337149940317877, 318772176143514354363235778593769041, 1488867038412361364734260347236342] -- q=34
]

def checkShard1b : Bool :=
  let b16P := b16PmfTbl
  let b16T := b16TailTbl
  let k0 := buildKFast true b16P
  let km := buildKFast false b16P
  (List.range qCount).all fun i =>
    let q := qStart + i
    (runMainCached q k0 km b16P b16T == listGetListNat mainRows1b i) &&
    (runPrefCached q k0 km b16P b16T == listGetListNat prefRows1b i)

theorem checkShard1b_ok : checkShard1b = true := by decide +kernel

theorem main_eq_1b {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows1b i := by
  have h := List.all_eq_true.mp checkShard1b_ok i (List.mem_range.mpr hi)
  have hm : runMainCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat mainRows1b i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  rw [← runMainCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hm

theorem pref_eq_1b {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows1b i := by
  have h := List.all_eq_true.mp checkShard1b_ok i (List.mem_range.mpr hi)
  have hp : runPrefCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat prefRows1b i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  rw [← runPrefCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay1b
