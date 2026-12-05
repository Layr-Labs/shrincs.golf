import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad44.Step1
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad44.Step2
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad44.Step3
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad44.Step4
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad44.Step5
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad44.Step6
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad44.Step7
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad44.Step8
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad44.Step9
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairCertifiedRowsV5

/-! Assemble the certified coverage bound for load 44. -/

namespace ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad44

open PairDP.V5
open ShrincsGolfCandidate.Bgs4.Ext2899.D180
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

private def entries : ℕ → RowTable
  | 0 => entries1
  | 1 => entries2
  | 2 => entries3
  | 3 => entries4
  | 4 => entries5
  | 5 => entries6
  | 6 => entries7
  | 7 => entries8
  | 8 => entries9
  | _ => entries9

private theorem checked : PairRowsCertified 44 entries := by
  constructor
  · intro r hr
    interval_cases r
    · exact ⟨exactWindows 44 8 initial, ⟨fun _ _ _ _ _ => le_rfl,
        fun _ _ _ _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ _ _ _ _ _ => le_rfl⟩, row_value1⟩
    · change ∃ W, WindowLE 44 7 (exactWindows 44 7 (entries1.values 8)) W ∧
        computeRowTable 44 7 W = entries2
      rw [entries_values1]
      exact row_value2
    · change ∃ W, WindowLE 44 6 (exactWindows 44 6 (entries2.values 7)) W ∧
        computeRowTable 44 6 W = entries3
      rw [entries_values2]
      exact row_value3
    · change ∃ W, WindowLE 44 5 (exactWindows 44 5 (entries3.values 6)) W ∧
        computeRowTable 44 5 W = entries4
      rw [entries_values3]
      exact row_value4
    · change ∃ W, WindowLE 44 4 (exactWindows 44 4 (entries4.values 5)) W ∧
        computeRowTable 44 4 W = entries5
      rw [entries_values4]
      exact row_value5
    · change ∃ W, WindowLE 44 3 (exactWindows 44 3 (entries5.values 4)) W ∧
        computeRowTable 44 3 W = entries6
      rw [entries_values5]
      exact row_value6
    · change ∃ W, WindowLE 44 2 (exactWindows 44 2 (entries6.values 3)) W ∧
        computeRowTable 44 2 W = entries7
      rw [entries_values6]
      exact row_value7
    · change ∃ W, WindowLE 44 1 (exactWindows 44 1 (entries7.values 2)) W ∧
        computeRowTable 44 1 W = entries8
      rw [entries_values7]
      exact row_value8
    · change ∃ W, WindowLE 44 0 (exactWindows 44 0 (entries8.values 1)) W ∧
        computeRowTable 44 0 W = entries9
      rw [entries_values8]
      exact row_value9
  · intro r hr
    interval_cases r
    · exact entries_adjacent1
    · exact entries_adjacent2
    · exact entries_adjacent3
    · exact entries_adjacent4
    · exact entries_adjacent5
    · exact entries_adjacent6
    · exact entries_adjacent7
    · exact entries_adjacent8
    · exact entries_adjacent9

private theorem numeric_value : fromInitialOwnersFastList 44 values9 ≤ 286419918152755429806999453222 := by
  decide +kernel

theorem certified : ∃ rows, PairRowsCertified 44 rows ∧
    fromInitialOwners 44 (certifiedValues rows 9) ≤ 286419918152755429806999453222 := by
  refine ⟨entries, checked, ?_⟩
  change fromInitialOwners 44 (entries9.values 0) ≤ 286419918152755429806999453222
  rw [entries_values9]
  exact (fromInitialOwners_le_fastList 44 values9).trans numeric_value

end ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad44
