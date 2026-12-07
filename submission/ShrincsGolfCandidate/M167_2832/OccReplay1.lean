import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccReplay0c

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 1 (`q = 26..28`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay1

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 26
def qCount : Nat := 3

def mainRows1 : List (List Nat) := [
  [32705493162673775517, 326329377343231227581163715294, 99496047778823181060447137674351, 30335794878743452922706942423250077, 9249199813018375690487961485221584915, 2819943612476548460848768497600075667318, 859826995732088374839971970935973149382094, 259836434237511794224395018844366013657893158], -- q=26
  [55356661344951419661, 454022655037882230499260064684, 133058694441602990759898273830782, 38994994721144769075398399988629328, 11428087732011995901105716638949519926, 3349066493738264396385943641684901638322, 981529495939816020977754088368149021639928, 284883356154393134492154525580747408155940376], -- q=27
  [112937247607475681986, 626270155205137067534963672435, 176578599188511317016782249350282, 49786807149334839864431516289507019, 14037489268586290498420580893542728564, 3957748024964255014517595179044020531885, 1115914065294970158262386800845371485122161, 311364322488797520307036852843973755497166671] -- q=28
]

def prefRows1 : List (List Nat) := [
  [969877179829201738744802297690013159479900, 3179494087651654359964021856703503735604, 10427484350713480909671543292248388538, 34200063070780267325577711612634788, 112170046512362887654824342206595], -- q=26
  [1115562994152815625877576785447099236166704, 3804429330469964563892050268971514425992, 12980508288034146345674542534083343380, 44291731817725005533564972765938139, 151132039762539838037314981651570], -- q=27
  [1277928703946316694907019817413035611649157, 4529659394646147995943530534089761911091, 16064024329664830109675676222308306681, 56973701528864797733559519718961689, 202068060661878224079759414574468] -- q=28
]

def checkShard1 : Bool :=
  let b16P := b16PmfTbl
  let b16T := b16TailTbl
  let k0 := buildKFast true b16P
  let km := buildKFast false b16P
  (List.range qCount).all fun i =>
    let q := qStart + i
    (runMainCached q k0 km b16P b16T == listGetListNat mainRows1 i) &&
    (runPrefCached q k0 km b16P b16T == listGetListNat prefRows1 i)

theorem checkShard1_ok : checkShard1 = true := by decide +kernel

theorem main_eq_1 {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows1 i := by
  have h := List.all_eq_true.mp checkShard1_ok i (List.mem_range.mpr hi)
  have hm : runMainCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat mainRows1 i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  rw [← runMainCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hm

theorem pref_eq_1 {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows1 i := by
  have h := List.all_eq_true.mp checkShard1_ok i (List.mem_range.mpr hi)
  have hp : runPrefCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat prefRows1 i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  rw [← runPrefCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay1
