import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccDPFast

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 1a (`q = 29..31`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay1a

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 29
def qCount : Nat := 3

def mainRows1a : List (List Nat) := [
  [519024292519579772266, 1318518619926536292234750739786, 336330603913519315031847735211221, 85791895672808081989193830792627855, 21883875989569735268054106198300433342, 5581846074831842289051942887001024880437, 1423643297571968364387856587339491276504411, 358640039116743741759575058627255376937604876], -- q=29
  [2176666391131517292425, 1783989696256210703666590636647, 438769933469324062608889900937186, 107914827163849484527844754242303462, 26541370075846888856446789351266738713, 6527383757920369157652021844928577956532, 1605153173608264506213367039862647807748635, 389583457543663224138524611958610029205662558], -- q=30
  [10921559047166170476372, 2396758629796248519159707499480, 568802492617600726898380105056844, 134989009058018524743444455456422340, 32035621152654972746543192975894834794, 7602203890720747338948883943743347297744, 1803844551643917652702505512081407331805611, 422131981152304062608181161989016466391573942] -- q=31
]

def prefRows1a : List (List Nat) := [
  [1717298445199245760156950886489101317808983, 6732257563671263407919405067305984588964, 26392145403424681245017894348078107079, 103465152800594289492624381184194129, 405614896924806512272249470002885], -- q=29
  [1948257467084601632372590335773516968043283, 7920657827509354712696783177689200188226, 32203779060992590400038770279382756680, 130936707710598530699780515316510638, 532373908400946760581265173903337], -- q=30
  [2203095823295020628392604681005370778696086, 9281618892694352524021314535849940109237, 39108681170517681865410542494573867195, 164791461879982795809155746317920661, 694380213698933355316982437993209] -- q=31
]

-- optimize-occdp: v2

private theorem check_main_i0 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + 0) == listGetListNat mainRows1a 0) = true := by
  decide +kernel

private theorem check_pref_i0 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + 0) == listGetListNat prefRows1a 0) = true := by
  decide +kernel

private theorem check_main_i1 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + 1) == listGetListNat mainRows1a 1) = true := by
  decide +kernel

private theorem check_pref_i1 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + 1) == listGetListNat prefRows1a 1) = true := by
  decide +kernel

private theorem check_main_i2 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + 2) == listGetListNat mainRows1a 2) = true := by
  decide +kernel

private theorem check_pref_i2 :
    (_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + 2) == listGetListNat prefRows1a 2) = true := by
  decide +kernel


theorem main_eq_1a {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows1a i := by
  have hm : _root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast (qStart + i) = listGetListNat mainRows1a i := by
    have hhi : i < 3 := by unfold qCount at hi; omega
    interval_cases i
    · exact beq_iff_eq.mp check_main_i0
    · exact beq_iff_eq.mp check_main_i1
    · exact beq_iff_eq.mp check_main_i2
  rw [_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runMainFast_eq (by unfold qStart qCount Q_CUT at *; omega)] at hm
  exact hm

theorem pref_eq_1a {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows1a i := by
  have hp : _root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast (qStart + i) = listGetListNat prefRows1a i := by
    have hhi : i < 3 := by unfold qCount at hi; omega
    interval_cases i
    · exact beq_iff_eq.mp check_pref_i0
    · exact beq_iff_eq.mp check_pref_i1
    · exact beq_iff_eq.mp check_pref_i2
  rw [_root_.ShrincsGolfCandidate.M167_2832.OccDPFast.runPrefFast_eq (by unfold qStart qCount Q_CUT at *; omega)] at hp
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay1a
