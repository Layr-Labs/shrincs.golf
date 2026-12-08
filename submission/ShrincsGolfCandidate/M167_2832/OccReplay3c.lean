import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccDPFast

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 3c (`q = 53..55`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay3c

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 53
def qCount : Nat := 3

def mainRows3c : List (List Nat) := [
  [17092127859855201599107707308447, 476136196788977459743107072289829, 56867063590470354960571874767906876, 7047008010886976760840725952164717115, 873527165336127676357398973174316984835, 108265635282102086817228663902253659816536, 13410964184246090129651741161700014405728815, 1618546086229681983632240115213096378709895764], -- q=53
  [31154037505066133920539903743192, 591169278799054955725213254596941, 67642766254642990504858525234937820, 8174019795658610727842907216349727181, 988206357548898822539947596060633024549, 119454262584112899986681774472039230381959, 14431157476125114278864905109539145813741584, 1697715787088459040495879377105313815462373331], -- q=54
  [55841491683845303064107343324174, 737385482090358837918896831123143, 80280282184945439462284560858528316, 9462115429854323864502981038188559958, 1116009633201897944279894021869453919957, 131610181280328202630411691008912482938021, 15511252138747062928136564310513931162229312, 1779233380362307402227449015615671356785992606] -- q=55
]

def prefRows3c : List (List Nat) := [
  [18846225428591420344123102062901226037519836, 151907713343172230625274944232081498965190, 1225362660982827048952142903535217343105, 9885183888428438317534701445005084541, 79762646795472464823789090968109126], -- q=53
  [20407297506786205345618299131158169263388298, 168652775727551896759675879468594899728825, 1394880495767949491899944746466706403956, 11537628005374613024828424817651301336, 95463776794926085685436869527962667], -- q=54
  [22071902048745642661518763034151558126137205, 186970363476927657368762021286556080899542, 1585065630882107624708852269701409384811, 13438743534297359681692723121704638078, 113994115261329767953394941125472787] -- q=55
]

-- optimize-occdp: v2

private theorem check_main_i0 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + 0) == listGetListNat mainRows3c 0) = true := by
  decide +kernel

private theorem check_pref_i0 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + 0) == listGetListNat prefRows3c 0) = true := by
  decide +kernel

private theorem check_main_i1 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + 1) == listGetListNat mainRows3c 1) = true := by
  decide +kernel

private theorem check_pref_i1 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + 1) == listGetListNat prefRows3c 1) = true := by
  decide +kernel

private theorem check_main_i2 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + 2) == listGetListNat mainRows3c 2) = true := by
  decide +kernel

private theorem check_pref_i2 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + 2) == listGetListNat prefRows3c 2) = true := by
  decide +kernel


theorem main_eq_3c {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows3c i := by
  have hm : _root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + i) = listGetListNat mainRows3c i := by
    have hhi : i < 3 := by unfold qCount at hi; omega
    interval_cases i
    · exact beq_iff_eq.mp check_main_i0
    · exact beq_iff_eq.mp check_main_i1
    · exact beq_iff_eq.mp check_main_i2
  rw [_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast_eq (by unfold qStart qCount Q_CUT at *; omega)] at hm
  exact hm

theorem pref_eq_3c {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows3c i := by
  have hp : _root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + i) = listGetListNat prefRows3c i := by
    have hhi : i < 3 := by unfold qCount at hi; omega
    interval_cases i
    · exact beq_iff_eq.mp check_pref_i0
    · exact beq_iff_eq.mp check_pref_i1
    · exact beq_iff_eq.mp check_pref_i2
  rw [_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast_eq (by unfold qStart qCount Q_CUT at *; omega)] at hp
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay3c
