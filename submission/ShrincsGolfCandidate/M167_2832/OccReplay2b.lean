import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccReplay2a

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 2b (`q = 41..43`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay2b

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 41
def qCount : Nat := 3

def mainRows2b : List (List Nat) := [
  [2208509578899127339649088594, 26356320085188464404040317986989, 4793154725034686579981587140792987, 871754898082882781423497832685137928, 158550090730057493419658451117311439615, 28834799949219539752902767233370514941262, 5244609992613892633964214542285394067529134, 941585666623077560282559796017668854903568411],
  [5480524850814826115801718469, 33486628301981908514410500967386, 5910291041137516617086472229539664, 1043319425524701486623556048553231025, 184172579778975722351489377545782158170, 32509445683275112228436224691184137081817, 5738941189036208580543930718864988362875759, 999506683394656539036987325588865215654169928],
  [13104414403095946441936558523, 42379894853915040488184150690939, 7262136289634499276097594250667107, 1244810243069586434369067809133275653, 213373973769565420587579176779206336861, 36572550545092644303887492707995287826907, 6269001635091137160836417839900150076848726, 1059638121750785326246657116133289262077357615]
]

def prefRows2b : List (List Nat) := [
  [5962252034392772696191829586856457873448981, 32749719480389060562629932260522417101489, 180046315514951258584119906375467469996, 989933827674879883235129491616569298, 5442927248529404755167906183909960],
  [6572094303828645244565118788720942679369505, 37192880041176516557007860870888349447180, 210669004928938314709702995321069548367, 1193402337568967615391522783867210660, 6760483114363028216223763388020874],
  [7231520693350367007873326751804553533653520, 42145372249790087212885123317479205790129, 245844177075789185308682603711438406374, 1434218937782324807103719061866602883, 8367118191065222874837798528513077]
]

def checkShard2b : Bool :=
  let b16P := b16PmfTbl
  let b16T := b16TailTbl
  let k0 := buildKFast true b16P
  let km := buildKFast false b16P
  (List.range qCount).all fun i =>
    let q := qStart + i
    (runMainCached q k0 km b16P b16T == listGetListNat mainRows2b i) &&
    (runPrefCached q k0 km b16P b16T == listGetListNat prefRows2b i)

theorem checkShard2b_ok : checkShard2b = true := by decide +kernel

theorem main_eq_2b {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows2b i := by
  have h := List.all_eq_true.mp checkShard2b_ok i (List.mem_range.mpr hi)
  have hm : runMainCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat mainRows2b i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  rw [← runMainCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hm

theorem pref_eq_2b {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows2b i := by
  have h := List.all_eq_true.mp checkShard2b_ok i (List.mem_range.mpr hi)
  have hp : runPrefCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat prefRows2b i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  rw [← runPrefCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay2b
