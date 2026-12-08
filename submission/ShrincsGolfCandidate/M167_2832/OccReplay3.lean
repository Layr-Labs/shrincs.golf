import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccDPFast

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 3 (`q = 44..46`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay3

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 44
def qCount : Nat := 3

def mainRows3 : List (List Nat) := [
  [30021497911140031927168744922, 67430502765195692547998910953979, 10620210464863753024326270742945648, 1673420932457611004088770784570164202, 263678730755592261354880540158008828167, 41542905444573668030548306349461213152832, 6542721750118306029878067574467586272996704, 1008536431858770615344788062263895028078736635], -- q=44
  [67212911282674108143503017698, 84565072370245736307794457947199, 12944983711184734677781136586330538, 1983174816145314426068633698994788251, 303822049059185663851663664153522969078, 46540199489046950554369732585275446698281, 7126361559272779059868388718295795161153570, 1067483965042138092389959989311495156033842012], -- q=45
  [146126606096332107294703724157, 105706671199196912732676978046622, 15729416590559719462915111439539314, 2343851726024180202610681711460910423, 349259466291712515501791585953234625261, 52037416318166619349767162469452180891477, 7750053508747310415468137359103932225918293, 1128576842682091982178619373556946661976394232] -- q=46
]

def prefRows3 : List (List Nat) := [
  [8682553710093804497012125041057285866475725, 55065257474992840461325577135362188225814, 349438029810567996581970788094539830907, 2217651182554777918449430601401624046, 14074081756918319920219171442668814], -- q=44
  [9518005607280835102519343240183346213054962, 62083780192903347037282262275894143683557, 405211289133133320019205782148470059308, 2644941633850963599699530553499751970, 17264548034297575065439305016829074], -- q=45
  [10417602880524605609995668044421855330242831, 69860410618838610970946878774232476719655, 468785408769259755026279477379998258784, 3145927879738395191138248196327856307, 21111998183384877374120441736977412] -- q=46
]

-- optimize-occdp: v2

private theorem check_main_i0 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + 0) == listGetListNat mainRows3 0) = true := by
  decide +kernel

private theorem check_pref_i0 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + 0) == listGetListNat prefRows3 0) = true := by
  decide +kernel

private theorem check_main_i1 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + 1) == listGetListNat mainRows3 1) = true := by
  decide +kernel

private theorem check_pref_i1 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + 1) == listGetListNat prefRows3 1) = true := by
  decide +kernel

private theorem check_main_i2 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + 2) == listGetListNat mainRows3 2) = true := by
  decide +kernel

private theorem check_pref_i2 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + 2) == listGetListNat prefRows3 2) = true := by
  decide +kernel


theorem main_eq_3 {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows3 i := by
  have hm : _root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + i) = listGetListNat mainRows3 i := by
    have hhi : i < 3 := by unfold qCount at hi; omega
    interval_cases i
    · exact beq_iff_eq.mp check_main_i0
    · exact beq_iff_eq.mp check_main_i1
    · exact beq_iff_eq.mp check_main_i2
  rw [_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast_eq (by unfold qStart qCount Q_CUT at *; omega)] at hm
  exact hm

theorem pref_eq_3 {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows3 i := by
  have hp : _root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + i) = listGetListNat prefRows3 i := by
    have hhi : i < 3 := by unfold qCount at hi; omega
    interval_cases i
    · exact beq_iff_eq.mp check_pref_i0
    · exact beq_iff_eq.mp check_pref_i1
    · exact beq_iff_eq.mp check_pref_i2
  rw [_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast_eq (by unfold qStart qCount Q_CUT at *; omega)] at hp
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay3
