import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccDPFast

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 4a (`q = 59..61`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay4a

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 59
def qCount : Nat := 3

def mainRows4a : List (List Nat) := [
  [495486710647606186627479702721558, 1959374752069187515288977754539677, 156077892048253816195822675265797177, 16668914438031879889487570295246785940, 1785898490302842091333621427317677939263, 191317165243921232552744743953985906375588, 20480859307500741880732159795425802592884338, 2129021573472121908672469199162170907679596590], -- q=59
  [826358071556744195391861184675935, 2590920792544672357596498016096297, 183482160814295001237843484484027427, 19117350320157349571382950117712916310, 2000903346755702950971136078229040701986, 209400143495479622725072028157610869874241, 21898545847211249191956701673832727932268587, 2222440777353322201539659074861819891384070385], -- q=60
  [1361107415532082355421600434938198, 3485455575831009004847650947826589, 215383572694922027269714724530471149, 21888016992242429515309316984878283961, 2238510898544244581742622425506194880965, 228913584211739089350636412075089578015259, 23391699638734626576943612779807559784841549, 2318259138954938267225822114598342140020027348] -- q=61
]

def prefRows4a : List (List Nat) := [
  [29871098471390660744824959333062299661856583, 278535502800030799503543787192021431357884, 2599402578738193028204730474154634860231, 24261153089288842691416838120197271698, 226925954458576964034390587272651686], -- q=59
  [32133836153249926100893300123234819233293512, 306712609089599978167115205899227708837204, 2930012468741095010667319763097576619895, 27993442490723323047922155194077527265, 268262949085283663699808591472070820], -- q=60
  [34533398428185093639089938813421518368941840, 337318695286990766016461189768787144972499, 3297731646622861670926367688168067699694, 32243696537278598261448324625553096229, 316600914658964602119870763301828099] -- q=61
]

-- optimize-occdp: v2

private theorem check_main_i0 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + 0) == listGetListNat mainRows4a 0) = true := by
  decide +kernel

private theorem check_pref_i0 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + 0) == listGetListNat prefRows4a 0) = true := by
  decide +kernel

private theorem check_main_i1 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + 1) == listGetListNat mainRows4a 1) = true := by
  decide +kernel

private theorem check_pref_i1 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + 1) == listGetListNat prefRows4a 1) = true := by
  decide +kernel

private theorem check_main_i2 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + 2) == listGetListNat mainRows4a 2) = true := by
  decide +kernel

private theorem check_pref_i2 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + 2) == listGetListNat prefRows4a 2) = true := by
  decide +kernel


theorem main_eq_4a {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows4a i := by
  have hm : _root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + i) = listGetListNat mainRows4a i := by
    have hhi : i < 3 := by unfold qCount at hi; omega
    interval_cases i
    · exact beq_iff_eq.mp check_main_i0
    · exact beq_iff_eq.mp check_main_i1
    · exact beq_iff_eq.mp check_main_i2
  rw [_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast_eq (by unfold qStart qCount Q_CUT at *; omega)] at hm
  exact hm

theorem pref_eq_4a {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows4a i := by
  have hp : _root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + i) = listGetListNat prefRows4a i := by
    have hhi : i < 3 := by unfold qCount at hi; omega
    interval_cases i
    · exact beq_iff_eq.mp check_pref_i0
    · exact beq_iff_eq.mp check_pref_i1
    · exact beq_iff_eq.mp check_pref_i2
  rw [_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast_eq (by unfold qStart qCount Q_CUT at *; omega)] at hp
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay4a
