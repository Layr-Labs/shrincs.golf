import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccReplay2b

/-! # `M167_2832` 2^160 DP Replay Certificate Shard 3 (`q = 44..46`) -/

namespace ShrincsGolfCandidate.M167_2832.OccReplay3

open ShrincsGolfCandidate.M167_2832.OccDP

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def qStart : Nat := 44
def qCount : Nat := 3

def mainRows3 : List (List Nat) := [
  [30280075054926270505479118259, 53436475347392830123241746463065, 8892998134748540225551692636435980, 1480828398447807730732986823992785134, 246582016928547212874635915152185662319, 41057471832834649940913033156759261387249, 6836659781889594064146640494068575837969235, 1122014787804968269729229397100176750637061344],
  [67789006573545651971316643684, 67142984932490588741653050473160, 10854669778568177452192552118829888, 1756593596138742952580426001177433588, 284267524323278929123473159995249048554, 45999804960400779422475126156378673681478, 7443843822555440761339249300292999377678332, 1186670192369599411611163087429211875076913300],
  [147372301965919749879529062906, 84092625529742598848250719177456, 13207557562722941563527165349540947, 2078016024312098649647739249584733157, 326947926475144949729080529760440876941, 51437488570033043424718868593622950650185, 8092541546626701067138913346061163586239774, 1253636431225674925985702219906300599562438538]
]

def prefRows3 : List (List Nat) := [
  [7943622280590967185099577696402098097514414, 47655798100184883011532417374735733301322, 286158900436652494035828670497377025915, 1718479348192463019136483925798829636, 10320170607655033452557324909113482],
  [8711624406201282663185319061429190650208795, 53776513985341612862691455326179799782758, 332265122034494711666060488667609653722, 2053158324775317782560621527462233279, 12687225094920080133326538662044346],
  [9538888957878355186451376781176668744853571, 60563849320977821315568889742630895447065, 384885670851005304885279005957142155231, 2446220490975146484079300019142723169, 15547756638309258810291130777299455]
]

def checkShard3 : Bool :=
  let b16P := b16PmfTbl
  let b16T := b16TailTbl
  let k0 := buildKFast true b16P
  let km := buildKFast false b16P
  (List.range qCount).all fun i =>
    let q := qStart + i
    (runMainCached q k0 km b16P b16T == listGetListNat mainRows3 i) &&
    (runPrefCached q k0 km b16P b16T == listGetListNat prefRows3 i)

theorem checkShard3_ok : checkShard3 = true := by decide +kernel

theorem main_eq_3 {i : Nat} (hi : i < qCount) :
    [diagVal (qStart + i) 0, diagVal (qStart + i) 4, diagVal (qStart + i) 5,
     diagVal (qStart + i) 6, diagVal (qStart + i) 7, diagVal (qStart + i) 8,
     diagVal (qStart + i) 9, diagVal (qStart + i) 10] = listGetListNat mainRows3 i := by
  have h := List.all_eq_true.mp checkShard3_ok i (List.mem_range.mpr hi)
  have hm : runMainCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat mainRows3 i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  rw [← runMainCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hm

theorem pref_eq_3 {i : Nat} (hi : i < qCount) :
    [prefVal (qStart + i) 2, prefVal (qStart + i) 3, prefVal (qStart + i) 4,
     prefVal (qStart + i) 5, prefVal (qStart + i) 6] = listGetListNat prefRows3 i := by
  have h := List.all_eq_true.mp checkShard3_ok i (List.mem_range.mpr hi)
  have hp : runPrefCached (qStart + i) (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      listGetListNat prefRows3 i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  rw [← runPrefCached_eq (by unfold qStart qCount Q_CUT at *; omega)]
  exact hp

end ShrincsGolfCandidate.M167_2832.OccReplay3
