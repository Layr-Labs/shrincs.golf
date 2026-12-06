import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad40.Data

/-! Accelerated V5 pair recurrence certificate for load 40 at layer 7. -/

namespace ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad40

open PairDP.V5 BgsRhoTables
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

private theorem row_value_check2 : computeFastRows 40 7 values1 = compactEntries2 := by
  decide +kernel

theorem row_value2 : ∃ W, WindowLE 40 7 (exactWindows 40 7 values1) W ∧
    computeRowTable 40 7 W = entries2 := by
  obtain ⟨W, hW, hrow⟩ := computeRowTableFastList_sound 40 7 values1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨W, hW, hrow.trans (congrArg (CompactRows.expand 7) row_value_check2)⟩

theorem entries_values2 : (entries2).values 7 = values2 := by
  decide +kernel

theorem entries_adjacent2 : (entries2).adjacencyCheck 40 = true := by
  decide +kernel

end ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad40
