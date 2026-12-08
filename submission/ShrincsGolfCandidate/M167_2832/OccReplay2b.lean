import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccDPFast

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 2b (`q = 41..43`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay2b

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 41
def qCount : Nat := 3

def mainRows2b : List (List Nat) := [
  [2189444901171101020622712671, 33447668208577501613398226479426, 5748288998618863167403008287187593, 987960896131604582280511984196485735, 169800079870343456421855435229349186506, 29180430231355824579683757679364195697598, 5013169298402513058738983043378381849023817, 844254276288934352507343513415415054229679284], -- q=41
  [5433353610553545182158429755, 42416025298433527740810523623134, 7077988722421503526396053933059372, 1181260584000715959938577018376876533, 197141758848998400498466749407609135760, 32897727939395368204408203440606308865346, 5487962151670186281284931663798267662339655, 896954002456359469207494069014051048355516165], -- q=42
  [12992032388424143030679647191, 53579542886929133096323330614409, 8684696921324310222385402824837835, 1408045088676560854262727812952628092, 228284156626909420762253021872528726690, 37007357818731570632612307446587616023418, 5997210478754452144936238373856519184610331, 951703717872850924336696181758899386940197608] -- q=43
]

def prefRows2b : List (List Nat) := [
  [6525605364021524032607675659521262050574241, 37945080398876119000631450142461527466737, 220760995743481339559964088789027341643, 1284451208354757538344862541815684214, 7473356139601146590117500505436604], -- q=41
  [7189755643334183029650991122071906255122854, 43052897429141144257597295585160219892183, 257948803635872789808124246266115710967, 1545588403308028143496552526224471848, 9260984887356306634565032758026488], -- q=42
  [7907628256232949312387967202051248141086697, 48741325176184235308621056116998119369119, 300608534635739216659152431246624544462, 1854108737480581995612482737980331290, 11435953497972243580397121998053047] -- q=43
]

-- optimize-occdp: v2

private theorem check_main_i0 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + 0) == listGetListNat mainRows2b 0) = true := by
  decide +kernel

private theorem check_pref_i0 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + 0) == listGetListNat prefRows2b 0) = true := by
  decide +kernel

private theorem check_main_i1 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + 1) == listGetListNat mainRows2b 1) = true := by
  decide +kernel

private theorem check_pref_i1 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + 1) == listGetListNat prefRows2b 1) = true := by
  decide +kernel

private theorem check_main_i2 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + 2) == listGetListNat mainRows2b 2) = true := by
  decide +kernel

private theorem check_pref_i2 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + 2) == listGetListNat prefRows2b 2) = true := by
  decide +kernel


theorem main_eq_2b {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows2b i := by
  have hm : _root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + i) = listGetListNat mainRows2b i := by
    have hhi : i < 3 := by unfold qCount at hi; omega
    interval_cases i
    · exact beq_iff_eq.mp check_main_i0
    · exact beq_iff_eq.mp check_main_i1
    · exact beq_iff_eq.mp check_main_i2
  rw [_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast_eq (by unfold qStart qCount Q_CUT at *; omega)] at hm
  exact hm

theorem pref_eq_2b {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows2b i := by
  have hp : _root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + i) = listGetListNat prefRows2b i := by
    have hhi : i < 3 := by unfold qCount at hi; omega
    interval_cases i
    · exact beq_iff_eq.mp check_pref_i0
    · exact beq_iff_eq.mp check_pref_i1
    · exact beq_iff_eq.mp check_pref_i2
  rw [_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast_eq (by unfold qStart qCount Q_CUT at *; omega)] at hp
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay2b
