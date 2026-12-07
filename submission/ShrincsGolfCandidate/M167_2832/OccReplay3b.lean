import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccReplay3a

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 3b (`q = 50..52`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay3b

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 50
def qCount : Nat := 3

def mainRows3b : List (List Nat) := [
  [2517638339820798419688922878436, 174867536207861027579367606236074, 24322438821713540464036265602339745, 3433010739372423775072540259322934583, 484602380099893522535940291310934756758, 68398561342281183169437902606590106967243, 9650832503969233075444300475583920154273427, 1330559698388354098501728359210284600114379322], -- q=50
  [4854574268831646009375962963979, 217358766273486808112739459233316, 29205944002962689710611314979486037, 4014978270313661259344104457664887358, 552032867679527274121368110282849056946, 75892130235331599654405320840285558743601, 10429805840114355769437897843241056319630641, 1399869292918796516988077372493869168208084547], -- q=51
  [9177032212228976601701712040688, 270459187582903511638646259071456, 34981118607754536899378399810194253, 4685078011118503912445863769858025501, 627641767696244378015722548456148947361, 84072907633628921192506045514904624042967, 11257428649070988713365527061332184766976071, 1471402276168325510460466591084326752537185121] -- q=52
]

def prefRows3b : List (List Nat) := [
  [12998771593866764520572895507170400926979771, 91991022513583216532840722773095868591477, 651605507666375142467035435363982439003, 4616007305022963228045027942945960522, 32702807004494798290007135314016187], -- q=50
  [14147032131035863119451034234768542046075277, 102785998242573488757765343563716218412327, 747483595734705645210348181932099941908, 5436406672402790698213866397112211436, 39543816029948462869816877826921074], -- q=51
  [15376661823283530547601977250114830167190702, 114660585123529869564115269990578166094357, 855792017169416463938978166698999100615, 6388002518397498329473678178518458147, 47692277886470951526092934059927406] -- q=52
]

def checkShard3b : Bool :=
  let b16P := b16PmfTbl
  let b16T := b16TailTbl
  let k0 := buildKFast true b16P
  let km := buildKFast false b16P
  (List.range qCount).all fun i =>
    let q := qStart + i
    (runMainCached q k0 km b16P b16T == listGetListNat mainRows3b i) &&
    (runPrefCached q k0 km b16P b16T == listGetListNat prefRows3b i)

theorem checkShard3b_ok : checkShard3b = true := by decide +kernel

theorem main_eq_3b {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows3b i := by
  have h := List.all_eq_true.mp checkShard3b_ok i (List.mem_range.mpr hi)
  have hm : runMainCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat mainRows3b i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  rw [← runMainCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hm

theorem pref_eq_3b {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows3b i := by
  have h := List.all_eq_true.mp checkShard3b_ok i (List.mem_range.mpr hi)
  have hp : runPrefCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat prefRows3b i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  rw [← runPrefCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay3b
