import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccReplay0

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 0b (`q = 20..22`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay0b

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 20
def qCount : Nat := 3

def mainRows0b : List (List Nat) := [
  [1254142622481081793, 36155227705950310058175434823, 14298081121318605947981102362684, 5654372391070614521121523720916637, 2236099286156406102876384131631511317, 884292499407945302421375680290957586200, 349741733895919709572652045000616679189570, 137721331816884775561173209400076049696237626], -- q=20
  [2252794289187913872, 53766399940046717782295143631, 20297856603668346353757299092604, 7662833372706494306107560244381176, 2892867234074810274412800678909879462, 1092104898529824282476970398031571566943, 412332963726870607957071405067398656354274, 154890146020556935617016994891178250725063200], -- q=21
  [3971352338035661937, 78897804475585509536738597298, 28472425553328974269052399849621, 10275050795366700312931792300845155, 3708030379598052420115899517767973471, 1338128028032124671071935454499751823906, 482946909782977864255566801065217673646734, 173288074982354201165051847087932859682652086] -- q=22
]

def prefRows0b : List (List Nat) := [
  [377072099196639636977658452657585753855965, 953701952024841789037880446808029809637, 2411649363933503261887371615021542564, 6098297158618805873267507874334622, 15420627644931796484565965907661], -- q=20
  [447896207484038526075032905816847868905199, 1186484905157823174245890789280334405753, 3142838762661759413706496148148412949, 8324974338766179321966494884355618, 22051781362295937862349283440416], -- q=21
  [528556944832019393259761730043089346840949, 1464519855405185891926930564704597601495, 4058141734409313335340584496913463177, 11245190834650860100063429359157722, 31160697941178590519667564656179] -- q=22
]

def checkShard0b : Bool :=
  let b16P := b16PmfTbl
  let b16T := b16TailTbl
  let k0 := buildKFast true b16P
  let km := buildKFast false b16P
  (List.range qCount).all fun i =>
    let q := qStart + i
    (runMainCached q k0 km b16P b16T == listGetListNat mainRows0b i) &&
    (runPrefCached q k0 km b16P b16T == listGetListNat prefRows0b i)

theorem checkShard0b_ok : checkShard0b = true := by decide +kernel

theorem main_eq_0b {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows0b i := by
  have h := List.all_eq_true.mp checkShard0b_ok i (List.mem_range.mpr hi)
  have hm : runMainCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat mainRows0b i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  rw [← runMainCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hm

theorem pref_eq_0b {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows0b i := by
  have h := List.all_eq_true.mp checkShard0b_ok i (List.mem_range.mpr hi)
  have hp : runPrefCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat prefRows0b i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  rw [← runPrefCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay0b
