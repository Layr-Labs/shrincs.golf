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
  [493780788599345308403176798217055, 1533316164363067297730628007394813, 116218029802295909140431574778173378, 13032433019808201608199932945716958106, 1467691625047681395726436585309659988636, 165272561182759172621274104253866064536792, 18601301268926071129785038923019795428152546, 2035750673686755537810416871278234545685130862], -- q=59
  [823566335958171982179620205969871, 2081042106427518624670971116843361, 136947681879454901516672277991725948, 14970431018372888250066782700253443374, 1646436163588609132971348275732695973444, 181058275639302925890204844998480811118579, 19900298535947894146624683708126156601271121, 2125598702393057975727720918036633467095930632], -- q=60
  [1356596715304427715385184073076128, 2876343949659410035121052714056396, 161161544744924475327163892018925972, 17166965040155594014379597663761676209, 1844215720422979392521155478938614678349, 198108021710814067902098594370856326740587, 21269205849805999883198029157586917995054202, 2217773952538147922158459008828357878995720711] -- q=61
]

def prefRows4a : List (List Nat) := [
  [26648664152846410013369597992544438382808694, 236361748054549629659604488158372043404731, 2098461252220825795333587967349618594132, 18632798263296493777960915915614962491, 165932057497616878182726689469106464], -- q=59
  [28699346405267803886735595502602201782904852, 260652619940130451297147084020602862069406, 2369610903300738330288785221607037391819, 21545190627934686096609044837170314861, 196705454642236225699911697003676225], -- q=60
  [30876208668832760031730261158196192094268018, 287073473020918844073848622958085286036757, 2671713336360202670909376393564186559271, 24868635536030183492723836094355172510, 232813730999619522854441173682997600] -- q=61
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
