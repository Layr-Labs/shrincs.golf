import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccReplay3b

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 3c (`q = 53..55`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay3c

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 53
def qCount : Nat := 3

def mainRows3c : List (List Nat) := [
  [17230372609965543569382198044923, 386603436368007389462587347810688, 48195517330949220659091688823898454, 6287985982798790836515825208436583267, 820671550147590460607077183725728660651, 107100359000098067171191597552049634464146, 13975125112954840374290274022934756523822265, 1789454536139003630574793398793832538733811164],
  [31403636952910201566067004404203, 482706559550709804127694943397413, 57402669880816044609977417950750271, 7300119323429604683237715619081965110, 928886749456753126736621629900320167388, 118184018032953485609949983464057124947383, 15034506350318133127275394108468294889732200, 1875860132053966505279920122510287000674263506],
  [56284441553101903552691569507937, 606316095912976233422301993468709, 68215815362258182455941935894536966, 8457990710780729699724576085894205409, 1049553580082312646851729983061475403753, 130228183835588403911738170365001346583430, 16155893853825879599967522955992810410595445, 1964786180158197001463466656962798292139015883]
]

def prefRows3c : List (List Nat) := [
  [17301069636184266001080484314662204833912415, 132414561959203915561235084137782141065156, 1014435791097290227788878706129931078953, 7772479305744645659777483451238890036, 59569285272965196887966287516213458],
  [18740473889816491175564759354608325791247127, 147117624665381194779007507211301723069176, 1156053255607956368560221011258258221351, 9085265973031511385926360989882492335, 71431455273015276740109394148566041],
  [20275839420290390548997509903712329544207782, 163212878265012579733069354889377094258698, 1315109556619226636446592306192532556270, 10597827513705069516530999250592651093, 85458907992939154675976461196527268]
]

def checkShard3c : Bool :=
  let b16P := b16PmfTbl
  let b16T := b16TailTbl
  let k0 := buildKFast true b16P
  let km := buildKFast false b16P
  (List.range qCount).all fun i =>
    let q := qStart + i
    (runMainCached q k0 km b16P b16T == listGetListNat mainRows3c i) &&
    (runPrefCached q k0 km b16P b16T == listGetListNat prefRows3c i)

theorem checkShard3c_ok : checkShard3c = true := by decide +kernel

theorem main_eq_3c {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows3c i := by
  have h := List.all_eq_true.mp checkShard3c_ok i (List.mem_range.mpr hi)
  have hm : runMainCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat mainRows3c i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  rw [← runMainCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hm

theorem pref_eq_3c {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows3c i := by
  have h := List.all_eq_true.mp checkShard3c_ok i (List.mem_range.mpr hi)
  have hp : runPrefCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat prefRows3c i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  rw [← runPrefCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay3c
