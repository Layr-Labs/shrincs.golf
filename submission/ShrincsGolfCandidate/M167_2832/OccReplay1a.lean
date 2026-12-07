import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccReplay1

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 1a (`q = 29..31`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay1a

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 29
def qCount : Nat := 3

def mainRows1a : List (List Nat) := [
  [382756058844527157568, 856916711445161173763891652753, 232647238937542436670218148841240, 63162168792181971219548711426944560, 17148059557789135546806644194345765984, 4655373578745184855390082846802324014238, 1263898330967110881168177065172127323697905, 339315288796321617394451464489085812255623511], -- q=29
  [1957441465310906121930, 1163634712448127314524043162296, 304446469381447155382508368241930, 79653532646580326623615224614426248, 20840005460443763547340414332781229331, 5452181672649252612227016674841446763337, 1426443832955637821897850230896361449954255, 368772668386086476460241252776126749645992361], -- q=30
  [10546371867654825671654, 1568864737643596275768997693097, 395866035200879129086723313738295, 99887419632394693355703947626479385, 25204141430377154505534003489411928346, 6359322734175289375305008924461539876262, 1604557318221842992328487543721226741003580, 399773272626111510953753054122470103809078192] -- q=31
]

def prefRows1a : List (List Nat) := [
  [1458384681297828085683896388165216238426575, 5368161491043688224632484727767728472523, 19771022451618527698111823904346753851, 72822579699860357845718755983935333, 268229373904448067417076148635717], -- q=29
  [1658428063712713674815009299699023125470148, 6334255229317509590222343909126999156412, 24208183415169654258160541026773073902, 92526039925054430714167403660850263, 353646407112026773816169397454763], -- q=30
  [1879646455868302272729931244358733013533093, 7443712482681903949089231925800074399328, 29497564521369228391521979774532253042, 116901296447332642976838121538925424, 463293408737044367224227747905557] -- q=31
]

def checkShard1a : Bool :=
  let b16P := b16PmfTbl
  let b16T := b16TailTbl
  let k0 := buildKFast true b16P
  let km := buildKFast false b16P
  (List.range qCount).all fun i =>
    let q := qStart + i
    (runMainCached q k0 km b16P b16T == listGetListNat mainRows1a i) &&
    (runPrefCached q k0 km b16P b16T == listGetListNat prefRows1a i)

theorem checkShard1a_ok : checkShard1a = true := by decide +kernel

theorem main_eq_1a {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows1a i := by
  have h := List.all_eq_true.mp checkShard1a_ok i (List.mem_range.mpr hi)
  have hm : runMainCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat mainRows1a i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  rw [← runMainCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hm

theorem pref_eq_1a {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows1a i := by
  have h := List.all_eq_true.mp checkShard1a_ok i (List.mem_range.mpr hi)
  have hp : runPrefCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat prefRows1a i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  rw [← runPrefCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay1a
