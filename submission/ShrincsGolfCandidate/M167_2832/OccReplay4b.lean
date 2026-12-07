import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccKFastLit
import ShrincsGolfCandidate.M167_2832.OccReplay4

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 4b (`q = 61..64`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay4b

open ShrincsGolfCandidate.M167_2832.OccDP
open ShrincsGolfCandidate.M167_2832.OccKFastLit

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option Elab.async false

def qStart : Nat := 61
def qCount : Nat := 4

def mainRows4b : List (List Nat) := [
  [1365760816163010157652134047094350, 3238624486166909545798626912391666, 195688998113203335119725573719720725, 20484900272834955995085328917908832778, 2159462242755356681263320524170916471934, 227619105767441819925925516823836034865791, 23972001731566811422398848295769210330482034, 2443994578426085050242438916271363433947199597], -- q=61
  [2222908966700654410658656006886069, 4479515157852957127023111587871860, 229781587699231419947780724695803154, 23440474055481430788169784459677646931, 2414583605019046102890038053673012561989, 248702755629599197608194664419895042414967, 25594278491677947789196032205210022042950312, 2548330230712417239441848093368020416223997250], -- q=62
  [3576971089036996351470311049245085, 6294370324713275849038121672180421, 269553893584199487092574348541094234, 26778218477638632531900149773600664497, 2696009014653014116072371476229390503252, 271418363610643038934191119490587276377414, 27300626225928270117483807825874202973215719, 2655223644412935172590753095285381694239483937], -- q=63
  [5693299621333596653689761721399788, 8964997405189964861532700385967387, 316005859503370750528745737690978145, 30542128270431588476626122227863660347, 3006064137184741642309860603688697819909, 295867487055951893054209917513329089256690, 29093998374537554097571701651022763880722734, 2764672655025305452973242616217134324352355921] -- q=64
]

def prefRows4b : List (List Nat) := [
  [32645195082554251317898086106596099167415186, 309276464895805305866818000292579713395369, 2933235726665617269401056402414278175377, 27823783833538740136324165499640819321, 265270596725093294433825033145489314], -- q=61
  [35057568851027999439467436078149342540939926, 339883328474210747988635129045388962323657, 3298781609196684544698187174247893524724, 32022485743429865711049206304645385854, 313037118002754275721340432774029807], -- q=62
  [37611939730382933141738504471186650904858519, 373069706091644805523912749827921678980621, 3704528931010359980735677344292156455678, 36793032445906682118956288668203221733, 368934855272667683413227118543888560], -- q=63
  [40314441363361155291052438735923328903071995, 409015257759752899685591581966521959314025, 4154322616857908288083902943505983935852, 42205253989211336077867774795808000304, 434360795158228913876742829694901793] -- q=64
]

private def checkItem4b (i : Nat) : Bool :=
  let q := qStart + i
  (runMainCached q k0Lit kmLit b16PmfLit b16TailLit == listGetListNat mainRows4b i) &&
  (runPrefCached q k0Lit kmLit b16PmfLit b16TailLit == listGetListNat prefRows4b i)

def checkShard4b : Bool :=
  (List.range qCount).all checkItem4b

private theorem checkShard4b_c0 : ([0] : List Nat).all checkItem4b = true := by decide +kernel
private theorem checkShard4b_c1 : ([1] : List Nat).all checkItem4b = true := by decide +kernel
private theorem checkShard4b_c2 : ([2] : List Nat).all checkItem4b = true := by decide +kernel
private theorem checkShard4b_c3 : ([3] : List Nat).all checkItem4b = true := by decide +kernel

theorem checkShard4b_ok : checkShard4b = true := by
  unfold checkShard4b
  have hcat : List.range qCount = [0] ++ ([1] ++ ([2] ++ ([3]))) := by decide
  rw [hcat, List.all_append, List.all_append, List.all_append, checkShard4b_c0, checkShard4b_c1, checkShard4b_c2, checkShard4b_c3]
  rfl

theorem main_eq_4b {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows4b i := by
  have h := List.all_eq_true.mp checkShard4b_ok i (List.mem_range.mpr hi)
  have hm : runMainCached (qStart + i) k0Lit kmLit b16PmfLit b16TailLit = listGetListNat mainRows4b i :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  rw [← runMainCached_eq (by unfold qStart qCount Q_CUT at *; omega),
      buildKFast_true_eq_lit, buildKFast_false_eq_lit, b16PmfTbl_eq_lit, b16TailTbl_eq_lit]
  exact hm

theorem pref_eq_4b {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows4b i := by
  have h := List.all_eq_true.mp checkShard4b_ok i (List.mem_range.mpr hi)
  have hp : runPrefCached (qStart + i) k0Lit kmLit b16PmfLit b16TailLit = listGetListNat prefRows4b i :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  rw [← runPrefCached_eq (by unfold qStart qCount Q_CUT at *; omega),
      buildKFast_true_eq_lit, buildKFast_false_eq_lit, b16PmfTbl_eq_lit, b16TailTbl_eq_lit]
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay4b
