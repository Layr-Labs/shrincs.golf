import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccReplay4

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 4a (`q = 59..61`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay4a

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 59
def qCount : Nat := 3

def mainRows4a : List (List Nat) := [
  [499245521755089242683420093162158, 1686046358141972527007138957220712, 133334410416531795244634620922914407, 14951934119694780351463776402525835580, 1682952816688207232393988361828640154172, 189415749728464897046256083309246711666539, 21313301290333109042191565818936731155879528, 2345928266915203826949256668314373830820450462],
  [832550144922961328080375417085919, 2264054329284966736515797345599436, 156969220552050645474048177237863374, 17162825549624794658842561511516055332, 1886508130811665682674438889305950327127, 207349716597263400540057645015129646717202, 22784000187169487322674821712034525702060129, 2447612857808277082302473076286625665127559164],
  [1371176958474931801580357730689082, 3095186648841945046084941065433402, 184536576688658077035521134587594403, 19666902831118071652550089622552169477, 2111583223837223304680037975992481010792, 226706105990071956597722148401952232876679, 24332757119765403749877600765488383674790536, 2551865444257761400197404577418155789922258349]
]

def prefRows4a : List (List Nat) := [
  [27475533262728644757740022954339907217305738, 243815694301735294478111555874025414933420, 2165810306692791179908090971067897007573, 19241333121816751849629072758280512835, 171434418973855208745988043191975282],
  [29565994713451929699806844091519058235303559, 268660246606704134547337929351874064273505, 2443769806029978057885497572278596115156, 22231973209940286244248690673908091515, 203072664143856264876142009708936228],
  [31783594640594532402140553606799853157504868, 295664853385458713758346769267689758942880, 2753246358218336641213381549810295468553, 25642363092681538277342024086208409771, 240168098206504878010588357089590578]
]

def checkShard4a : Bool :=
  let b16P := b16PmfTbl
  let b16T := b16TailTbl
  let k0 := buildKFast true b16P
  let km := buildKFast false b16P
  (List.range qCount).all fun i =>
    let q := qStart + i
    (runMainCached q k0 km b16P b16T == listGetListNat mainRows4a i) &&
    (runPrefCached q k0 km b16P b16T == listGetListNat prefRows4a i)

theorem checkShard4a_ok : checkShard4a = true := by decide +kernel

theorem main_eq_4a {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows4a i := by
  have h := List.all_eq_true.mp checkShard4a_ok i (List.mem_range.mpr hi)
  have hm : runMainCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat mainRows4a i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  rw [← runMainCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hm

theorem pref_eq_4a {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows4a i := by
  have h := List.all_eq_true.mp checkShard4a_ok i (List.mem_range.mpr hi)
  have hp : runPrefCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat prefRows4a i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  rw [← runPrefCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay4a
