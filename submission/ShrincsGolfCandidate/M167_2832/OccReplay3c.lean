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
  [17026670352300424865338051367064, 337428432111217116213371846037036, 41796120302592153519259975120365995, 5455145585365713685880331837292463746, 712282227238877096883645762756964680274, 92992178868350721200357776782641811471033, 12135867520223891839492554090857614762616607, 1545177633880856861820396682476199467748933698], -- q=53
  [31036719074471818595917470670619, 422944630911721046417462287997696, 49821920797188336088977271043893218, 6338411459745733313182805446823352017, 806882271268271489773486387950028168470, 102704168687761775843872206906565633761872, 13067340236276515785414553648708782263589419, 1621212535721441131321836838150075677373873923], -- q=54
  [55634795529724439464230754009627, 533872624364004916270918352606878, 59255884796109455425646350585128970, 7349643202469051046499766495519493067, 912450112906355201138930233552067851295, 113266151904364926062929894883922794154651, 14054114896016295125219769884769357065924304, 1699522303139736622446941872183736797436170179] -- q=55
]

def prefRows3c : List (List Nat) := [
  [16692032139197464021259487344763111151982906, 127704773164968197829908747435453774417810, 977934830183062375862157579702150222895, 7489551371423182617907598655281747485, 57376283758625670004727971896350140], -- q=53
  [18097665071795377886396372949447147311270790, 142014536469821411024596870286256792049299, 1115451752443266283319010703649474904337, 8762184783747325371926855566204480428, 68860556012382816987704323799681045], -- q=54
  [19598233945194284557245849242102183097877940, 157692120317072076087498826086542903887023, 1270029023187021704869896506039341418715, 10229672270124530970687677422467754476, 82452151231334901622379376303397893] -- q=55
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
