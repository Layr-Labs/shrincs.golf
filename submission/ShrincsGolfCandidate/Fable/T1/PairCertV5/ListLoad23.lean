import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad23.Step1
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad23.Step2
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad23.Step3
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad23.Step4
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad23.Step5
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad23.Step6
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad23.Step7
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad23.Step8
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad23.Step9
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairCertifiedRowsV5

/-! Assemble the certified coverage bound for load 23. -/

namespace ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad23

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

private theorem checked : PairRowsCertified 23 entries := by
  constructor
  · intro r hr
    interval_cases r
    · exact ⟨exactWindows 23 8 initial, ⟨fun _ _ _ _ _ => le_rfl,
        fun _ _ _ _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ _ _ _ _ _ => le_rfl⟩, row_value1⟩
    · change ∃ W, WindowLE 23 7 (exactWindows 23 7 (entries1.values 8)) W ∧
        computeRowTable 23 7 W = entries2
      rw [entries_values1]
      exact row_value2
    · change ∃ W, WindowLE 23 6 (exactWindows 23 6 (entries2.values 7)) W ∧
        computeRowTable 23 6 W = entries3
      rw [entries_values2]
      exact row_value3
    · change ∃ W, WindowLE 23 5 (exactWindows 23 5 (entries3.values 6)) W ∧
        computeRowTable 23 5 W = entries4
      rw [entries_values3]
      exact row_value4
    · change ∃ W, WindowLE 23 4 (exactWindows 23 4 (entries4.values 5)) W ∧
        computeRowTable 23 4 W = entries5
      rw [entries_values4]
      exact row_value5
    · change ∃ W, WindowLE 23 3 (exactWindows 23 3 (entries5.values 4)) W ∧
        computeRowTable 23 3 W = entries6
      rw [entries_values5]
      exact row_value6
    · change ∃ W, WindowLE 23 2 (exactWindows 23 2 (entries6.values 3)) W ∧
        computeRowTable 23 2 W = entries7
      rw [entries_values6]
      exact row_value7
    · change ∃ W, WindowLE 23 1 (exactWindows 23 1 (entries7.values 2)) W ∧
        computeRowTable 23 1 W = entries8
      rw [entries_values7]
      exact row_value8
    · change ∃ W, WindowLE 23 0 (exactWindows 23 0 (entries8.values 1)) W ∧
        computeRowTable 23 0 W = entries9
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

private theorem numeric_value : fromInitialOwnersFastList 23 values9 ≤ 114574488163699121894179 := by
  decide +kernel

theorem certified : ∃ rows, PairRowsCertified 23 rows ∧
    fromInitialOwners 23 (certifiedValues rows 9) ≤ 114574488163699121894179 := by
  refine ⟨entries, checked, ?_⟩
  change fromInitialOwners 23 (entries9.values 0) ≤ 114574488163699121894179
  rw [entries_values9]
  exact (fromInitialOwners_le_fastList 23 values9).trans numeric_value

end ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad23
