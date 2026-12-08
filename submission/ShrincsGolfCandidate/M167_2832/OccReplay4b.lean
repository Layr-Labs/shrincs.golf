import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccDPFast

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 4b (`q = 62..64`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay4b

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 62
def qCount : Nat := 3

def mainRows4b : List (List Nat) := [
  [2215351179396086890882775888297872, 4770434865991087303846855112946727, 252515598997743277594743042225461188, 25018611169032011435943006848087324275, 2500760634674050272293306813887370233911, 249948721502508518184275899040969882150255, 24963074701816868182864109185820347364252473, 2416478457165672476212721505730774106575636672], -- q=62
  [3564849812640820540447346400774518, 6636170242039703473945779917983659, 295752434720259422296302902790540462, 28550728517891461545404302884102575105, 2789845665628256111474748487210099445893, 272601130943548890957639198771063337652933, 26615466996501920636227295527601010723206075, 2517098658682433027243389621265583899206647758], -- q=63
  [5674092425618114296438853949184624, 9365183583452915342767420009312086, 346147238553719821134043555244816086, 32530228958988819898063058146862275984, 3108121944560095874603475507578941644915, 296970854826602274873196609995430574418049, 28351712978228426664390493043777786466579709, 2620117833384870750582052683846513522747757356] -- q=64
]

def prefRows4b : List (List Nat) := [
  [37075884750318775656981045653743142752011424, 370526969951133222554291012084146101410570, 3706182737691228868406929470190720377172, 37076275486942423854677716917751584983, 373081280848668199896287968591002085], -- q=62
  [39767550834769267494710240763045639727371293, 406520295500582886478391699000262409431114, 4159288990214283513129075049495812230179, 42562645453511543756029510378131544539, 439045598654474614798349123559698801], -- q=63
  [42614807989698807028229226192830047424930765, 445491559807313914331258413715342400043422, 4661294733624001397982739273497899765749, 48782078684489843709834612127991239633, 516081238286291893161723840583751958] -- q=64
]

-- optimize-occdp: v2

private theorem check_main_i0 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + 0) == listGetListNat mainRows4b 0) = true := by
  decide +kernel

private theorem check_pref_i0 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + 0) == listGetListNat prefRows4b 0) = true := by
  decide +kernel

private theorem check_main_i1 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + 1) == listGetListNat mainRows4b 1) = true := by
  decide +kernel

private theorem check_pref_i1 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + 1) == listGetListNat prefRows4b 1) = true := by
  decide +kernel

private theorem check_main_i2 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + 2) == listGetListNat mainRows4b 2) = true := by
  decide +kernel

private theorem check_pref_i2 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + 2) == listGetListNat prefRows4b 2) = true := by
  decide +kernel


theorem main_eq_4b {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows4b i := by
  have hm : _root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + i) = listGetListNat mainRows4b i := by
    have hhi : i < 3 := by unfold qCount at hi; omega
    interval_cases i
    · exact beq_iff_eq.mp check_main_i0
    · exact beq_iff_eq.mp check_main_i1
    · exact beq_iff_eq.mp check_main_i2
  rw [_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast_eq (by unfold qStart qCount Q_CUT at *; omega)] at hm
  exact hm

theorem pref_eq_4b {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows4b i := by
  have hp : _root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + i) = listGetListNat prefRows4b i := by
    have hhi : i < 3 := by unfold qCount at hi; omega
    interval_cases i
    · exact beq_iff_eq.mp check_pref_i0
    · exact beq_iff_eq.mp check_pref_i1
    · exact beq_iff_eq.mp check_pref_i2
  rw [_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast_eq (by unfold qStart qCount Q_CUT at *; omega)] at hp
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay4b
