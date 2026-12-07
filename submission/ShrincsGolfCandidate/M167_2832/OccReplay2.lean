import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccReplay1b

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 2 (`q = 35..37`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay2

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 35
def qCount : Nat := 3

def mainRows2 : List (List Nat) := [
  [3396070671786210773836591, 4862014228206532722320630783375, 1068725272568639645346553720047416, 234917839683328047655067395468794343, 51637358893826448305350523224649228055, 11349662564272855610046886908480739973113, 2494476484109874113005745230942830930064165, 539953637063386471512125252411796507678718460], -- q=35
  [11558205887465892574770999, 6358600683601242511889312384595, 1352434599828076808653566905244019, 287654743389893427988177098241773533, 61182160608729257343350161272123524540, 13012099644190980390741109436993489056389, 2767197263217055702559068024258239673567039, 579230667053691431194471157856677258042648474], -- q=36
  [36759209622759429152865837, 8272634859827565670117134009192, 1703537676786182529355150741147214, 350801403932842821725067968297110583, 72238515368368867545255334985821644611, 14874557228515098297877625740084348369638, 3062541303790532439759633346770700999687496, 620275257530360935936033213882791124682634644] -- q=37
]

def prefRows2 : List (List Nat) := [
  [3011395339759414329184656089280015642981525, 13688154271736377242373765638246816591419, 62265866635482377157447700599069855274, 283266672120905738271435611862108853, 1288679234139253037431027820588375], -- q=35
  [3365727060288250369687667379579223123515863, 15810369277483734957116049655314138991626, 74326081140459323979826206637713363269, 349446973701659623196338557989171863, 1642953501011110203379435464845401], -- q=36
  [3752864603163939733507780903742452997871137, 18208077473090988219797799539592422434222, 88411456585298043620115787189354962994, 429332973062241473491817210014367137, 2084893653449598067636320542821306] -- q=37
]

def checkShard2 : Bool :=
  let b16P := b16PmfTbl
  let b16T := b16TailTbl
  let k0 := buildKFast true b16P
  let km := buildKFast false b16P
  (List.range qCount).all fun i =>
    let q := qStart + i
    (runMainCached q k0 km b16P b16T == listGetListNat mainRows2 i) &&
    (runPrefCached q k0 km b16P b16T == listGetListNat prefRows2 i)

theorem checkShard2_ok : checkShard2 = true := by decide +kernel

theorem main_eq_2 {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows2 i := by
  have h := List.all_eq_true.mp checkShard2_ok i (List.mem_range.mpr hi)
  have hm : runMainCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat mainRows2 i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  rw [← runMainCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hm

theorem pref_eq_2 {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows2 i := by
  have h := List.all_eq_true.mp checkShard2_ok i (List.mem_range.mpr hi)
  have hp : runPrefCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat prefRows2 i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  rw [← runPrefCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay2
