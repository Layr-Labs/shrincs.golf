import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccReplay3c

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 4 (`q = 56..58`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay4

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 56
def qCount : Nat := 3

def mainRows4 : List (List Nat) := [
  [98155700037504864426986766659991, 680458607201115578688499195518037, 70326099626772097883677001015862751, 8505300226059008913547552405862974317, 1030079744721589955242763779577286408678, 124738565235261494732174158355064603332203, 15098508967744645408630319611507061087986858, 1780120385683604500697971198969431700790264141], -- q=56
  [170579855652313284976752616069496, 878172434072468133216627676236803, 83296709014231658457038116949233891, 9823702062359537599809526060490311869, 1160956820441104210811456556455893677528, 137185120264312430058289954087853124229821, 16202888279101845917463366742002191611558514, 1863018345594602789766420086301937584617307626], -- q=57
  [292214721786011166777782737032601, 1150522609716470518531341168111755, 98474610967908399089647695208681929, 11325211364208108209209552506399595208, 1306364836742171223274331039052912763798, 150672917459347742592067927216407842816372, 17369665949178790780144009875690507634038188, 1948225850464632598292059381902478450899692795] -- q=58
]

def prefRows4 : List (List Nat) := [
  [21198564065024254242830569066667709195885930, 174846335565374827211722926661142691245439, 1443510946784164388533027371308946658257, 11918709394577153575785909973747630691, 98507197358064630279376537567604689], -- q=56
  [22903633217627348910846907984565066538957253, 193592860338138227192071069919932853571599, 1637912148119724747279927368654534975148, 13859233151939886810777923589719415182, 117438948718755838344790745266724796], -- q=57
  [24718572023727627962842026870978686896702854, 214054548952052884655399327980652396545681, 1855430571059676455050108488447424664584, 16084767011974844491706920159209626081, 139727550761195058795116904895662506] -- q=58
]

def checkShard4 : Bool :=
  let b16P := b16PmfTbl
  let b16T := b16TailTbl
  let k0 := buildKFast true b16P
  let km := buildKFast false b16P
  (List.range qCount).all fun i =>
    let q := qStart + i
    (runMainCached q k0 km b16P b16T == listGetListNat mainRows4 i) &&
    (runPrefCached q k0 km b16P b16T == listGetListNat prefRows4 i)

theorem checkShard4_ok : checkShard4 = true := by decide +kernel

theorem main_eq_4 {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows4 i := by
  have h := List.all_eq_true.mp checkShard4_ok i (List.mem_range.mpr hi)
  have hm : runMainCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat mainRows4 i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  rw [← runMainCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hm

theorem pref_eq_4 {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows4 i := by
  have h := List.all_eq_true.mp checkShard4_ok i (List.mem_range.mpr hi)
  have hp : runPrefCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat prefRows4 i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  rw [← runPrefCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay4
