import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccKFastLit
import ShrincsGolfCandidate.M167_2832.OccReplay3

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 3b (`q = 52..55`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay3b

open ShrincsGolfCandidate.M167_2832.OccDP
open ShrincsGolfCandidate.M167_2832.OccKFastLit

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option Elab.async false

def qStart : Nat := 52
def qCount : Nat := 4

def mainRows3b : List (List Nat) := [
  [9242933459491102020102383707516, 334601937067593736183196734965836, 42710461530774423128975491826714566, 5607922077413269191677549080705667428, 736477549067952298108573505962464845005, 96705125701258498188113796389485279418806, 12689667436453024339072699038611642245704192, 1619454881917420133452951595606504364675198047], -- q=52
  [17148547381102841116037143645634, 415906001060576841971818978258391, 51013007476170623153630834597207356, 6528143082578697971888204166540995883, 835681027854120116854383834044952399495, 106960459546356707158994764295793826243115, 13680692003936225038287870613801622325253115, 1700999748306448501017389943161503654325926144], -- q=53
  [31257946322620602887422122081806, 518695677997753548414554260687627, 60783934488636300806782805765286287, 7583118518243718702457380369225685947, 946513465662318903136681236922933404156, 118123746557966703994889978785591956431214, 14731298022954649537602252232483099623044848, 1785032289543516302740550667493143510967713826], -- q=54
  [56029316785906723688317847067052, 650395003874256030014081308683025, 72260523698987360335771625575517917, 8790321107603730822163504522572461064, 1070144233268147042666742420236529085961, 130260069195635857309903492819543955129906, 15844004600573280540463460016889855820971493, 1871568403568171455713639592692073518318667589] -- q=55
]

def prefRows3b : List (List Nat) := [
  [16386918619910389729210616842254251165428223, 124634387773529807139914522122024961202705, 948900943003325709101139013614460644450, 7225245942020130584567346086360258962, 55025088792911568529748742307685344], -- q=52
  [17772231321281062686763333728273742351159222, 138670859537751844513552647799511268313950, 1083114570866989433527643024655028862135, 8460824269177889637645368937886914185, 66109878728046531337452580761421086], -- q=53
  [19251187628779688453692956169380217198057020, 154052423926158932194360271229080073752589, 1234039216230431526149474437708082402044, 9886417777510386475772706719523197761, 79235911685152269286944281046322382], -- q=54
  [20828550934785923809657318818514129170836311, 170886203052268338703359895178451243035302, 1403485024117623327730809155136720960294, 11528129970836894894831635809877030299, 94747356582820995059879024778988050] -- q=55
]

private def checkItem3b (i : Nat) : Bool :=
  let q := qStart + i
  (runMainCached q k0Lit kmLit b16PmfLit b16TailLit == listGetListNat mainRows3b i) &&
  (runPrefCached q k0Lit kmLit b16PmfLit b16TailLit == listGetListNat prefRows3b i)

def checkShard3b : Bool :=
  (List.range qCount).all checkItem3b

private theorem checkShard3b_c0 : ([0] : List Nat).all checkItem3b = true := by decide +kernel
private theorem checkShard3b_c1 : ([1] : List Nat).all checkItem3b = true := by decide +kernel
private theorem checkShard3b_c2 : ([2] : List Nat).all checkItem3b = true := by decide +kernel
private theorem checkShard3b_c3 : ([3] : List Nat).all checkItem3b = true := by decide +kernel

theorem checkShard3b_ok : checkShard3b = true := by
  unfold checkShard3b
  have hcat : List.range qCount = [0] ++ ([1] ++ ([2] ++ ([3]))) := by decide
  rw [hcat, List.all_append, List.all_append, List.all_append, checkShard3b_c0, checkShard3b_c1, checkShard3b_c2, checkShard3b_c3]
  rfl

theorem main_eq_3b {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows3b i := by
  have h := List.all_eq_true.mp checkShard3b_ok i (List.mem_range.mpr hi)
  have hm : runMainCached (qStart + i) k0Lit kmLit b16PmfLit b16TailLit = listGetListNat mainRows3b i :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  rw [← runMainCached_eq (by unfold qStart qCount Q_CUT at *; omega),
      buildKFast_true_eq_lit, buildKFast_false_eq_lit, b16PmfTbl_eq_lit, b16TailTbl_eq_lit]
  exact hm

theorem pref_eq_3b {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows3b i := by
  have h := List.all_eq_true.mp checkShard3b_ok i (List.mem_range.mpr hi)
  have hp : runPrefCached (qStart + i) k0Lit kmLit b16PmfLit b16TailLit = listGetListNat prefRows3b i :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  rw [← runPrefCached_eq (by unfold qStart qCount Q_CUT at *; omega),
      buildKFast_true_eq_lit, buildKFast_false_eq_lit, b16PmfTbl_eq_lit, b16TailTbl_eq_lit]
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay3b
