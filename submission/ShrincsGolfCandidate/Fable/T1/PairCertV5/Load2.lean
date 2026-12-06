import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairSuffixV5
import ShrincsGolfCandidate.Fable.T1.BgsRhoTables

/-! Kernel certificates for the V5 pair recurrence at load 2. -/

namespace ShrincsGolfCandidate.Fable.T1.PairCertV5.Load2

open PairDP.V5 BgsRhoTables
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private def values1 : Values :=
  ⟨#[0, 90145258407060424978754507120854457423888083171292321349108047544320, 317193740667712903857841374953899973487505303906868952751535447823351808, 0, 0, 0, 0, 0, 0, 0, 0, 0], (Array.replicate 11 #[#[0, 0, 0, 0, 0, 0, 0, 0], #[0, 90145258407060424978739740641460697966310505443652259650900961787904, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0]])⟩

private theorem step1 :
    layer v5LocalTables 2 8 initial = values1 := by
  decide +kernel

private def values2 : Values :=
  ⟨#[0, 2061051596940898431487157000564993966359507358257716109872228, 45234621639221426104947731513795321357906231054438136538444429362, 0, 0, 0, 0, 0, 0, 0, 0, 0], (Array.replicate 11 #[#[0, 0, 0, 0, 0, 0, 0, 0], #[0, 1998836826824470307329124244905313681074421801535278709982084, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0]])⟩

private theorem step2 :
    layer v5LocalTables 2 7 values1 = values2 := by
  decide +kernel

private def values3 : Values :=
  ⟨#[0, 285588296394556311807815393406283989990340835924603958, 6422757680366973182934730775283315966294597345028170202834, 0, 0, 0, 0, 0, 0, 0, 0, 0], (Array.replicate 11 #[#[0, 0, 0, 0, 0, 0, 0, 0], #[0, 276665747872591832669283460258418948868779670095747501, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0]])⟩

private theorem step3 :
    layer v5LocalTables 2 6 values2 = values3 := by
  decide +kernel

private def values4 : Values :=
  ⟨#[0, 40544562881747878072060308740801419550141708069, 911933865675005753616887890978642665610312748602894, 0, 0, 0, 0, 0, 0, 0, 0, 0], (Array.replicate 11 #[#[0, 0, 0, 0, 0, 0, 0, 0], #[0, 39277601183353591608050738972354830189140398845, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0]])⟩

private theorem step4 :
    layer v5LocalTables 2 5 values3 = values4 := by
  decide +kernel

private def values5 : Values :=
  ⟨#[0, 5756707451448451492454613203585973597335, 129480721354253288830473138454821213573388008, 0, 0, 0, 0, 0, 0, 0, 0, 0], (Array.replicate 11 #[#[0, 0, 0, 0, 0, 0, 0, 0], #[0, 5576818092899004170791902527434802529803, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0]])⟩

private theorem step5 :
    layer v5LocalTables 2 4 values4 = values5 := by
  decide +kernel

private def values6 : Values :=
  ⟨#[0, 817364788562590379721661543948969, 18384290600651719214338207753160690213, 0, 0, 0, 0, 0, 0, 0, 0, 0], (Array.replicate 11 #[#[0, 0, 0, 0, 0, 0, 0, 0], #[0, 791823239059177359513870394961550, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0]])⟩

private theorem step6 :
    layer v5LocalTables 2 3 values5 = values6 := by
  decide +kernel

private def values7 : Values :=
  ⟨#[0, 116053352516963611117137679, 2610289295221239604162597273047, 0, 0, 0, 0, 0, 0, 0, 0, 0], (Array.replicate 11 #[#[0, 0, 0, 0, 0, 0, 0, 0], #[0, 112426841453704510045273476, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0]])⟩

private theorem step7 :
    layer v5LocalTables 2 2 values6 = values7 := by
  decide +kernel

private def values8 : Values :=
  ⟨#[0, 16477808707985153653, 370621328434886207436642, 0, 0, 0, 0, 0, 0, 0, 0, 0], (Array.replicate 11 #[#[0, 0, 0, 0, 0, 0, 0, 0], #[0, 15962899364292987008, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0]])⟩

private theorem step8 :
    layer v5LocalTables 2 1 values7 = values8 := by
  decide +kernel

private def values9 : Values :=
  ⟨#[0, 1816074702300, 52622584532032718, 0, 0, 0, 0, 0, 0, 0, 0, 0], (Array.replicate 11 #[#[0, 0, 0, 0, 0, 0, 0, 0], #[0, 1815676345796, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0]])⟩

private theorem step9 :
    layer v5LocalTables 2 0 values8 = values9 := by
  decide +kernel

private theorem final_value : fromInitialOwners 2 values9 = 12873910415889 := by
  decide +kernel

theorem pairNum_eq : pairNum v5LocalTables 2 = 12873910415889 := by
  have hLayers : List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide
  simpa only [pairNum, hLayers, List.foldr_cons, List.foldr_nil, step1, step2, step3, step4, step5, step6, step7, step8, step9] using final_value


open ShrincsGolfCandidate.Bgs4.Ext2899.D180 (pairSuffix pairSuffix_succ suffixAdjacencyCheck
  SuffixMonotone suffixMonotone_of_check pairSuffix_mono_zero)

private theorem suffix0 : pairSuffix 2 0 = initial := rfl

private theorem suffix1 : pairSuffix 2 1 = values1 := by
  rw [show 1 = 0 + 1 from rfl, pairSuffix_succ 2 0 (by decide), suffix0]
  exact step1

private theorem monotone1 : SuffixMonotone 2 1 := by
  apply suffixMonotone_of_check
  change (singleAdjacencyCheck 2 (pairSuffix 2 1).single &&
    branchAdjacencyCheck v5LocalTables 2 8 (exactWindows 2 8 (pairSuffix 2 0))) = true
  rw [suffix1, suffix0]
  decide +kernel

private theorem suffix2 : pairSuffix 2 2 = values2 := by
  rw [show 2 = 1 + 1 from rfl, pairSuffix_succ 2 1 (by decide), suffix1]
  exact step2

private theorem monotone2 : SuffixMonotone 2 2 := by
  apply suffixMonotone_of_check
  change (singleAdjacencyCheck 2 (pairSuffix 2 2).single &&
    branchAdjacencyCheck v5LocalTables 2 7 (exactWindows 2 7 (pairSuffix 2 1))) = true
  rw [suffix2, suffix1]
  decide +kernel

private theorem suffix3 : pairSuffix 2 3 = values3 := by
  rw [show 3 = 2 + 1 from rfl, pairSuffix_succ 2 2 (by decide), suffix2]
  exact step3

private theorem monotone3 : SuffixMonotone 2 3 := by
  apply suffixMonotone_of_check
  change (singleAdjacencyCheck 2 (pairSuffix 2 3).single &&
    branchAdjacencyCheck v5LocalTables 2 6 (exactWindows 2 6 (pairSuffix 2 2))) = true
  rw [suffix3, suffix2]
  decide +kernel

private theorem suffix4 : pairSuffix 2 4 = values4 := by
  rw [show 4 = 3 + 1 from rfl, pairSuffix_succ 2 3 (by decide), suffix3]
  exact step4

private theorem monotone4 : SuffixMonotone 2 4 := by
  apply suffixMonotone_of_check
  change (singleAdjacencyCheck 2 (pairSuffix 2 4).single &&
    branchAdjacencyCheck v5LocalTables 2 5 (exactWindows 2 5 (pairSuffix 2 3))) = true
  rw [suffix4, suffix3]
  decide +kernel

private theorem suffix5 : pairSuffix 2 5 = values5 := by
  rw [show 5 = 4 + 1 from rfl, pairSuffix_succ 2 4 (by decide), suffix4]
  exact step5

private theorem monotone5 : SuffixMonotone 2 5 := by
  apply suffixMonotone_of_check
  change (singleAdjacencyCheck 2 (pairSuffix 2 5).single &&
    branchAdjacencyCheck v5LocalTables 2 4 (exactWindows 2 4 (pairSuffix 2 4))) = true
  rw [suffix5, suffix4]
  decide +kernel

private theorem suffix6 : pairSuffix 2 6 = values6 := by
  rw [show 6 = 5 + 1 from rfl, pairSuffix_succ 2 5 (by decide), suffix5]
  exact step6

private theorem monotone6 : SuffixMonotone 2 6 := by
  apply suffixMonotone_of_check
  change (singleAdjacencyCheck 2 (pairSuffix 2 6).single &&
    branchAdjacencyCheck v5LocalTables 2 3 (exactWindows 2 3 (pairSuffix 2 5))) = true
  rw [suffix6, suffix5]
  decide +kernel

private theorem suffix7 : pairSuffix 2 7 = values7 := by
  rw [show 7 = 6 + 1 from rfl, pairSuffix_succ 2 6 (by decide), suffix6]
  exact step7

private theorem monotone7 : SuffixMonotone 2 7 := by
  apply suffixMonotone_of_check
  change (singleAdjacencyCheck 2 (pairSuffix 2 7).single &&
    branchAdjacencyCheck v5LocalTables 2 2 (exactWindows 2 2 (pairSuffix 2 6))) = true
  rw [suffix7, suffix6]
  decide +kernel

private theorem suffix8 : pairSuffix 2 8 = values8 := by
  rw [show 8 = 7 + 1 from rfl, pairSuffix_succ 2 7 (by decide), suffix7]
  exact step8

private theorem monotone8 : SuffixMonotone 2 8 := by
  apply suffixMonotone_of_check
  change (singleAdjacencyCheck 2 (pairSuffix 2 8).single &&
    branchAdjacencyCheck v5LocalTables 2 1 (exactWindows 2 1 (pairSuffix 2 7))) = true
  rw [suffix8, suffix7]
  decide +kernel

private theorem suffix9 : pairSuffix 2 9 = values9 := by
  rw [show 9 = 8 + 1 from rfl, pairSuffix_succ 2 8 (by decide), suffix8]
  exact step9

private theorem monotone9 : SuffixMonotone 2 9 := by
  apply suffixMonotone_of_check
  change (singleAdjacencyCheck 2 (pairSuffix 2 9).single &&
    branchAdjacencyCheck v5LocalTables 2 0 (exactWindows 2 0 (pairSuffix 2 8))) = true
  rw [suffix9, suffix8]
  decide +kernel

theorem suffixMonotone (r : ℕ) (hr : r ≤ 9) : SuffixMonotone 2 r := by
  interval_cases r
  · exact pairSuffix_mono_zero 2
  · exact monotone1
  · exact monotone2
  · exact monotone3
  · exact monotone4
  · exact monotone5
  · exact monotone6
  · exact monotone7
  · exact monotone8
  · exact monotone9

end ShrincsGolfCandidate.Fable.T1.PairCertV5.Load2
