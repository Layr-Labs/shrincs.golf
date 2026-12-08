import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccReplay1b

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 2 (`q = 35..37`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay2

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 35
def qCount : Nat := 3

def mainRows2 : List (List Nat) := [
  [3442653319500868069330083, 5707401774741762679769710210754, 1254771445298873551545401073752858, 275861436035122843095399643605046135, 60648070292611281992939659872270258838, 13333084231302052344505704223872824848093, 2931812457658208485882116995300045896813465, 638399054078565419854865008215809469674260686],
  [11715643683680754162012803, 7455353665560742753005085226337, 1585906229519818781484561855982477, 337355155259786283185848915259728008, 71762359099028973959038759373437040238, 15264833579190654643748548053271974155443, 3247672032107815738273390838185193142421988, 683844418124939996243766662244814667131807408],
  [37257533397941746149235909, 9688347466816850409412510769500, 1995223485464616850940906615563412, 410898879005257101837466360479905742, 84620923738963863207112199542790176600, 17426291678596002995994464320968725561407, 3589297725964970177239898579187013225901023, 731271599103846989358488765682452014971260328]
]

def prefRows2 : List (List Nat) := [
  [3187636916244554082225839043783606060361242, 14486481181369074913056853173630014965863, 65885370770717906835605093208106640138, 299680107075532046534474208955062596, 1363110201793269770112646921373263],
  [3557693737840131713905145110792676432468871, 16709679265081575358005545672203122680980, 78543449564349006062625270170994034683, 369228608291285702758164672150793679, 1735740902958399374581807219968817],
  [3961461171560103719225509656770103281305710, 19218153529689843244641802764583158728010, 93308101064726578226561476529042337013, 453076049465590434200873788422732019, 2200022290672007870127804430880044]
]

def checkShard2 : Bool :=
  let b16P := b16PmfTbl
  let b16T := b16TailTbl
  let k0 := buildKFast true b16P
  let km := buildKFast false b16P
  (List.range qCount).all fun i =>
    let q := qStart + i
    (runMainCached q k0 km b16P b16T == listGetListNat mainRows2 i) &&
    (runPrefCached q k0 km b16P b16T == listGetListNat prefRows2 i)

theorem checkShard2_ok : checkShard2 = true := by decide +kernel

theorem main_eq_2 {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows2 i := by
  have h := List.all_eq_true.mp checkShard2_ok i (List.mem_range.mpr hi)
  have hm : runMainCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat mainRows2 i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  rw [← runMainCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hm

theorem pref_eq_2 {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows2 i := by
  have h := List.all_eq_true.mp checkShard2_ok i (List.mem_range.mpr hi)
  have hp : runPrefCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat prefRows2 i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  rw [← runPrefCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay2
