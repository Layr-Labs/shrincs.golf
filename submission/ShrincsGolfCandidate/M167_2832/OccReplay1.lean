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
  [65977533348714942658, 507873790610471436489127054411, 145245590286599701387812504135741, 41538415342167341280242293756981857, 11879426711304934907858256060734164508, 3397216167072989829360004962647008765697, 971503206316452292957444103457155945366315, 275067450145698804814190755401278152376599606], -- q=26
  [109072835274311276078, 703856786478637413899656165079, 193595348709487870346796152084140, 53248248731179096327022306053867991, 14645835718084348755525587705337906736, 4028124639867304620717953481604495712257, 1107840721355630573779995639304919759234841, 301418904191065037609582777931319266580165687], -- q=27
  [198722786762525580349, 967205694181551531771008785947, 256083171268740949916765445948828, 67802078703578145647252282305219000, 17951603018343157180218851874426863769, 4752708756191592980833279832743015655631, 1258221070125507026407511861561388975262418, 329264221642003872446928687343623407154947942] -- q=28
]

def prefRows1 : List (List Nat) := [
  [1150726177948797265916795346126912048217562, 4024902001074597093450236449370466832650, 14074021235993912185411522605616114572, 49212153679229112475683154348330528, 172077996617065822470682626013641], -- q=26
  [1320134662160413484786284026295159062122815, 4800511607114015064300702792525061866115, 17453432999724657694149072620851630169, 63455734161190551884322166531486353, 230706748141289309993109842669996], -- q=27
  [1508473619454720853622814786954023371883083, 5697843830981066390779467418244959818453, 21520235689786727772661263866158007594, 81280218428426423567736110939330960, 306988876090429022457800049714736] -- q=28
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
