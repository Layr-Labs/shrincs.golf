import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccDPFast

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

-- optimize-occdp: v2

private theorem check_main_i0 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + 0) == listGetListNat mainRows1 0) = true := by
  decide +kernel

private theorem check_pref_i0 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + 0) == listGetListNat prefRows1 0) = true := by
  decide +kernel

private theorem check_main_i1 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + 1) == listGetListNat mainRows1 1) = true := by
  decide +kernel

private theorem check_pref_i1 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + 1) == listGetListNat prefRows1 1) = true := by
  decide +kernel

private theorem check_main_i2 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + 2) == listGetListNat mainRows1 2) = true := by
  decide +kernel

private theorem check_pref_i2 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + 2) == listGetListNat prefRows1 2) = true := by
  decide +kernel


theorem main_eq_1 {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows1 i := by
  have hm : _root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + i) = listGetListNat mainRows1 i := by
    have hhi : i < 3 := by unfold qCount at hi; omega
    interval_cases i
    · exact beq_iff_eq.mp check_main_i0
    · exact beq_iff_eq.mp check_main_i1
    · exact beq_iff_eq.mp check_main_i2
  rw [_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast_eq (by unfold qStart qCount Q_CUT at *; omega)] at hm
  exact hm

theorem pref_eq_1 {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows1 i := by
  have hp : _root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + i) = listGetListNat prefRows1 i := by
    have hhi : i < 3 := by unfold qCount at hi; omega
    interval_cases i
    · exact beq_iff_eq.mp check_pref_i0
    · exact beq_iff_eq.mp check_pref_i1
    · exact beq_iff_eq.mp check_pref_i2
  rw [_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast_eq (by unfold qStart qCount Q_CUT at *; omega)] at hp
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay1
