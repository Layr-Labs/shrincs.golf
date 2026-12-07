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
  [6880407096083878547, 114361891753891146217692757056, 39500927772048231096889577005993, 13643732856760110242459152549132807, 4712580465100807750683415165402877011, 1627712251169244372224132556417439196996, 562266207680201902203907179989624451543184, 192948048847386401503923563407115371666694725], -- q=23
  [11729917651699665806, 163891587465810042814839924379, 54244789816900793202448399555261, 17953921723139036023857468927530958, 5942376212651308197760671168180888444, 1966764469760776955540776106782499936670, 651009246284957841226364916884150581277573, 213903437246865382595353341650240996703441834], -- q=24
  [19700053656034782903, 232403864840409874766256031448, 73789725934810135707496396577830, 23428708999692981202215429274746805, 7438753979103879155949943595829472428, 2361791109781589950658614412147562443243, 749931519395284487327965667359652838155286, 236188102975158562086427069074215608912624347] -- q=25
]

def prefRows0c : List (List Nat) := [
  [620019740655635120210383976606858305067239, 1794691845612152587376423746886470568913, 5195758990406722747914116519099633617, 15042551109376610977896682197681985, 43550720371898381376567904490263], -- q=23
  [723315501301230538605317568944824171837806, 2184696680000031772112806190221760378255, 6600387405577005911885743597014080779, 19941872859169546229148055091898144, 60251008530251008268037711383487], -- q=24
  [839543969565483659714866516193527155482714, 2643115395033723261319630981962400785495, 8324125749718754629234816627000457827, 26217029948415546588934858950362777, 82571587130940199705664318654914] -- q=25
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
