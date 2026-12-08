import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccDPFast

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 4 (`q = 56..58`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay4

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 56
def qCount : Nat := 3

def mainRows4 : List (List Nat) := [
  [98513992115442283613751915181337, 926072221161820255547074822049803, 95074953269617485801340916245106300, 10931706413335592314304498777695367032, 1258226940941281774407468838757177477452, 144801172201689094830243842725625919279140, 16653721823415645624282089341925872876439709, 1863112268755482524215043130711450312674685096], -- q=56
  [171191404251717291528704699788683, 1173918062885252740055275130463656, 112367066784264347083700677778632254, 12605472150458556823999055456019297691, 1416254465735432860002606054728794965122, 159098619562009739240587426535428374800169, 17861090125697832974581731990225750522067115, 1949363913498992759355661470869674008982086052], -- q=57
  [293243301615121086650463443676333, 1505858756169056252818413426267721, 132549591049957735810147927309871711, 14508578418271670439461377295478419577, 1591601639212994313506667606139005387070, 174577632135268801844005488523798012294657, 19135929364620932007189796004260267532260936, 2037997826994145520919919200122600386891417979] -- q=58
]

def prefRows4 : List (List Nat) := [
  [23845193394689527052542852758511722461565041, 206983176161878629592937973987635551927496, 1798110961961997461247254261920976687812, 15621979669201366335591512143784280343, 135821483702777974965157681201977961], -- q=56
  [25732483645010012469993649767728384901345810, 228821483912123126520168017281045068902781, 2036407780955956999008304121191116160926, 18124767305927573887714234288984812255, 161486333406904228161068863118234858], -- q=57
  [27739242753355555366714930140750778666295884, 252623457046857729901349010336963708613566, 2302560558157508682098539900998368227593, 20988933418289043711531816338874686071, 191613422609091569050512186661078224] -- q=58
]

-- optimize-occdp: v2

private theorem check_main_i0 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + 0) == listGetListNat mainRows4 0) = true := by
  decide +kernel

private theorem check_pref_i0 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + 0) == listGetListNat prefRows4 0) = true := by
  decide +kernel

private theorem check_main_i1 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + 1) == listGetListNat mainRows4 1) = true := by
  decide +kernel

private theorem check_pref_i1 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + 1) == listGetListNat prefRows4 1) = true := by
  decide +kernel

private theorem check_main_i2 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + 2) == listGetListNat mainRows4 2) = true := by
  decide +kernel

private theorem check_pref_i2 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + 2) == listGetListNat prefRows4 2) = true := by
  decide +kernel


theorem main_eq_4 {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows4 i := by
  have hm : _root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + i) = listGetListNat mainRows4 i := by
    have hhi : i < 3 := by unfold qCount at hi; omega
    interval_cases i
    · exact beq_iff_eq.mp check_main_i0
    · exact beq_iff_eq.mp check_main_i1
    · exact beq_iff_eq.mp check_main_i2
  rw [_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast_eq (by unfold qStart qCount Q_CUT at *; omega)] at hm
  exact hm

theorem pref_eq_4 {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows4 i := by
  have hp : _root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + i) = listGetListNat prefRows4 i := by
    have hhi : i < 3 := by unfold qCount at hi; omega
    interval_cases i
    · exact beq_iff_eq.mp check_pref_i0
    · exact beq_iff_eq.mp check_pref_i1
    · exact beq_iff_eq.mp check_pref_i2
  rw [_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast_eq (by unfold qStart qCount Q_CUT at *; omega)] at hp
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay4
