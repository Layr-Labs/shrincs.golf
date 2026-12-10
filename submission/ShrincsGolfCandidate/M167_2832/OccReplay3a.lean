import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccReplay3

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 3a (`q = 47..49`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay3a

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 47
def qCount : Nat := 3

def mainRows3a : List (List Nat) := [
  [309132705381093839928297961170, 131736989682832988533744900372287, 19055314348259247659127740098642095, 2762840596284745321788445559113172245, 400589028398939671092854438387651849748, 58075186529950589749480503485141163780718, 8415778980232805810242150641390311022278144, 1191844194723294250354638762022346240210102357], -- q=47
  [637514361201335324798575365999, 163738731603995744835292633376984, 23017541340904966346318934187886154, 3248468118955933530836323948618201050, 458465613212157859582084726432177238076, 64696703326577079738472270246666860314359, 9125576791404980331368477912467650454667749, 1257313663186558847367680373322204236208316511], -- q=48
  [1283734036631358740310646796978, 203056708988194983158131045656039, 27725895553523068887332569990755575, 3810101330047663035591002936613980983, 523605316482262570331212100853220143963, 71947832613402253476193027410279105265506, 9881542742593930488718107723379442010084186, 1325011317391257657859335110331377536512293489] -- q=49
]

def prefRows3a : List (List Nat) := [
  [11385111844438107979610204395724269306968734, 78463344717958735520327400780451596837030, 541108018888586698047831533343471212268, 3731928916491073867230484535234541133, 25738952648233041667947395984527903], -- q=47
  [12424448060586536915415418489179377658576720, 87965712202071640047271828467912017931961, 623225247500760062462765537755320863465, 4415799873269479642273059050630653593, 31288551119698152032199178919011620], -- q=48
  [13539678014695649697212533269830711610020453, 98445839359497193526646244750987518841523, 716290236502386184009383579956734925934, 5212113901283322766702810930968197951, 37927680252463744202848149499015558] -- q=49
]

def checkShard3a : Bool :=
  let b16P := b16PmfTbl
  let b16T := b16TailTbl
  let k0 := buildKFast true b16P
  let km := buildKFast false b16P
  (List.range qCount).all fun i =>
    let q := qStart + i
    (runMainCached q k0 km b16P b16T == listGetListNat mainRows3a i) &&
    (runPrefCached q k0 km b16P b16T == listGetListNat prefRows3a i)

theorem checkShard3a_ok : checkShard3a = true := by decide +kernel

theorem main_eq_3a {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows3a i := by
  have h := List.all_eq_true.mp checkShard3a_ok i (List.mem_range.mpr hi)
  have hm : runMainCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat mainRows3a i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  rw [← runMainCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hm

theorem pref_eq_3a {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows3a i := by
  have h := List.all_eq_true.mp checkShard3a_ok i (List.mem_range.mpr hi)
  have hp : runPrefCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat prefRows3a i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  rw [← runPrefCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay3a
