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
  [307834371295689128155519390280, 90613509645313060317070988955957, 13822461384555912819147435178794551, 2115797113617913531907187859078993800, 323869109601425109457252197094700898535, 49570056213405577718172882019093368253040, 7584927622361882749204965219366459288159992, 1135755063297326461364779491867393804819481663], -- q=47
  [634874795988798875596896128894, 113001707145288555380411177020288, 16734281187643887617895495980473337, 2492330485113323576556692550067333142, 371208474697729921349010446832733542353, 55281949910747279763114108004738097616034, 8230428593295382342913765120291769069797648, 1198525904893356174013047980611916300767693428], -- q=48
  [1278496604594452493377508991169, 140653762961028882157533775742972, 20202252616677586078912156589021634, 2928603929658260372988100196347186791, 424566997203124368376875023361762214438, 61543745662050466362955843027556129707841, 8918394046945588385859487816772161963263261, 1263452731450127836590300211097449178338046621] -- q=49
]

def prefRows3a : List (List Nat) := [
  [10000726628823290674496723357445242106866902, 65267801388334594214352123007933013773239, 426337473972895506874853072744695163626, 2785161362588218591299562958014145613, 18195263836351379076319214589928357], -- q=47
  [10929618764798327358784471608203287576864751, 73308194050574617821295910281616550544737, 492141758139623172535826155272602103102, 3304229881101740874664960737444079577, 22185357281776416957149875653982493], -- q=48
  [11927658300354188711782103905492358103608711, 82191372304868763038295254303833950144820, 566879144019022690279211155524730806425, 3910183159521059922133411780067519815, 26972914860612574697666528581507591] -- q=49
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
