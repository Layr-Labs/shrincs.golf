import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad18.Data

/-! Accelerated V5 pair recurrence certificate for load 18 at layer 7. -/

namespace ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad18

open PairDP.V5 BgsRhoTables
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

private theorem row_value_check2 : computeFastRows 18 7 values1 = compactEntries2 := by
  decide +kernel

theorem row_value2 : ∃ W, WindowLE 18 7 (exactWindows 18 7 values1) W ∧
    computeRowTable 18 7 W = entries2 := by
  obtain ⟨W, hW, hrow⟩ := computeRowTableFastList_sound 18 7 values1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨W, hW, hrow.trans (congrArg (CompactRows.expand 7) row_value_check2)⟩

theorem entries_values2 : (entries2).values 7 = values2 := by
  decide +kernel

theorem entries_adjacent2 : (entries2).adjacencyCheck 18 = true := by
  decide +kernel

end ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad18
