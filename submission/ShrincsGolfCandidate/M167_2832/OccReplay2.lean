import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccDPFast

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 2 (`q = 35..37`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay2

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 35
def qCount : Nat := 3

def mainRows2 : List (List Nat) := [
  [3414004771396058648110193, 7328567787085068999734702106756, 1518078905341666208288137198179717, 314462933050858839965301144895338494, 65139125587883815724013491782503025769, 13492078947405043124245223720476352861574, 2794056471757590459870344234698823406612013, 569136761176035430913447319570986769180914801], -- q=35
  [11615637530857224785403046, 9553776533240694969529024047413, 1915833830866911068899550077797727, 384185346258023929331504053400712777, 77040838543045834836074816511318409622, 15447709021983252526472771487824621531273, 3096833864857920976492170141537228628303115, 610281547704027390986926554940780761636279450], -- q=36
  [36936296064038133369322634, 12390618552945169964777860658719, 2406734245272625231894241544861137, 467481310834695646013084058370016149, 90802440980129312304289602682168867458, 17635676275125536436130929437693769348836, 3424433995952377852166647837941290365808995, 653259921226256108435602375676341142522630008] -- q=37
]

def prefRows2 : List (List Nat) := [
  [3499749591857982756027281720710363504867764, 16888480762703359432583193152385985810651, 81525176444105760319045820257562007199, 393562776972314693738138243685110675, 1899933023568765771852354581972354], -- q=35
  [3903819043888179368674864268360506281801501, 19458814993100054495775714720924860957536, 97030420619351106930905233487621160802, 483862713352923202388475788338167893, 2412895766268727121489741468567538], -- q=36
  [4344485643056541324669922731308987700161359, 22356023379566576207557978812961450110595, 115088343114100563004509742200183273526, 592505328839685447103171092246682486, 3050390803353356793940660967145006] -- q=37
]

-- optimize-occdp: v2

private theorem check_main_i0 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + 0) == listGetListNat mainRows2 0) = true := by
  decide +kernel

private theorem check_pref_i0 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + 0) == listGetListNat prefRows2 0) = true := by
  decide +kernel

private theorem check_main_i1 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + 1) == listGetListNat mainRows2 1) = true := by
  decide +kernel

private theorem check_pref_i1 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + 1) == listGetListNat prefRows2 1) = true := by
  decide +kernel

private theorem check_main_i2 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + 2) == listGetListNat mainRows2 2) = true := by
  decide +kernel

private theorem check_pref_i2 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + 2) == listGetListNat prefRows2 2) = true := by
  decide +kernel


theorem main_eq_2 {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows2 i := by
  have hm : _root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + i) = listGetListNat mainRows2 i := by
    have hhi : i < 3 := by unfold qCount at hi; omega
    interval_cases i
    · exact beq_iff_eq.mp check_main_i0
    · exact beq_iff_eq.mp check_main_i1
    · exact beq_iff_eq.mp check_main_i2
  rw [_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast_eq (by unfold qStart qCount Q_CUT at *; omega)] at hm
  exact hm

theorem pref_eq_2 {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows2 i := by
  have hp : _root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + i) = listGetListNat prefRows2 i := by
    have hhi : i < 3 := by unfold qCount at hi; omega
    interval_cases i
    · exact beq_iff_eq.mp check_pref_i0
    · exact beq_iff_eq.mp check_pref_i1
    · exact beq_iff_eq.mp check_pref_i2
  rw [_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast_eq (by unfold qStart qCount Q_CUT at *; omega)] at hp
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay2
