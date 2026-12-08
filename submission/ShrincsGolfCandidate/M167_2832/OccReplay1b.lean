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
  [52847711974611212555864, 2475625511872432080183009309979, 603089739528204903207821854906111, 146919319400872882626953335543055732, 35791168905817779985692871268334661778, 8718977270070404610876433507037350632348, 2124549662929984892657055080104865985932071, 513552226549867304770560579194934611314518752],
  [233727120925511740737353, 3289833121847542315873322179870, 773981946699953809794064464766505, 182090704589123689419996631207231454, 42839520362256401845746706261738725333, 10078418973051622021927663238074332357887, 2371623119297595458694403652514263435092900, 553293254963006494950179809752731275371707995],
  [936968186434345403283054, 4345578673611126997021217485410, 987989103922148664760208359657255, 224624293475311072314364294697969502, 51069434023696217889265926676892336166, 11610600087652103482241589740804298570445, 2640262716804216212831670990463478280026331, 594895423394132260555500445589886347376925402]
]

def prefRows1b : List (List Nat) := [
  [2258008350967619919888333238962809974405588, 9261726361132226724752137920870402449830, 38014638062197992047593404355090272603, 156044872094087138414248784932660456, 640548505485574934980969819250953],
  [2539856749735470490081438393408424101677915, 10786969307398036914977870329281009402529, 45845531016040593352655872285442313897, 194865761974257082281065483290698589, 828281681892575865096719130314918],
  [2849063364371388951758126520572188255392375, 12520753802763846985481878766026140578466, 55065461775707650732935185969799828268, 242197741135669259808141821214796652, 1065282906300327976041769860090180]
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
