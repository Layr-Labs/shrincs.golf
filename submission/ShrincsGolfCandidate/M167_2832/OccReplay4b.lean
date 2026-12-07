import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccReplay4a

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 4b (`q = 62..64`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay4b

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 62
def qCount : Nat := 3

def mainRows4b : List (List Nat) := [
  [2208151526874074760741131885996932, 4043941347129836556661845690572803, 189454637357949053907240456342908739, 19652749188010173719657315627403033218, 2062773338643667175635832945720481486588, 216503614633776501338069078419236350989722, 22710613873959188072651351849687784936530254, 2312278590758164554192578987499928471277853374], -- q=62
  [3553491742917801945760766143637235, 5770898612431619412328505154725272, 222545760585674259009300858744742674, 22461735866673410264231905817479256255, 2303985675702711857596924810309264361323, 236330842482295431575768075935265192651490, 24227154570429607631923658635449432460742907, 2409112962611764511162269416672769319259066705], -- q=63
  [5656373552576737867055440902700102, 8335864405990907752607393699428751, 261313877587867388359923505053825972, 25631428595639327542175476699994702220, 2569871209673907522118162052017794370910, 257679585425986488899031056026309968782098, 25821499913219968502608242375023515915394799, 2508275626791110701511433560088785647234056085] -- q=64
]

def prefRows4b : List (List Nat) := [
  [33184993758255788131567129893690171269520388, 315779099433110878175072688876180148416318, 3007845767717680731518918893274569353171, 28655145981177267508166439213359611846, 275160436872833742304389649318823917], -- q=62
  [35631597145017634226543450296412998415321603, 346933119768263985671342353849295003073092, 3381346037549378933460649678492680345937, 32962597555571638780818936272422568091, 324818706182670021362613948305087756], -- q=63
  [38222066586190527879111298163279746468534239, 380708334926534386878873625924225835272557, 3795830783936844479838159422639974111766, 37855322135626691842217955936017826829, 383073443644346020598471079353138396] -- q=64
]

def checkShard4b : Bool :=
  let b16P := b16PmfTbl
  let b16T := b16TailTbl
  let k0 := buildKFast true b16P
  let km := buildKFast false b16P
  (List.range qCount).all fun i =>
    let q := qStart + i
    (runMainCached q k0 km b16P b16T == listGetListNat mainRows4b i) &&
    (runPrefCached q k0 km b16P b16T == listGetListNat prefRows4b i)

theorem checkShard4b_ok : checkShard4b = true := by decide +kernel

theorem main_eq_4b {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows4b i := by
  have h := List.all_eq_true.mp checkShard4b_ok i (List.mem_range.mpr hi)
  have hm : runMainCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat mainRows4b i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  rw [← runMainCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hm

theorem pref_eq_4b {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows4b i := by
  have h := List.all_eq_true.mp checkShard4b_ok i (List.mem_range.mpr hi)
  have hp : runPrefCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat prefRows4b i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  rw [← runPrefCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay4b
