import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad30.Data

/-! Accelerated V5 pair recurrence certificate for load 30 at layer 4. -/

namespace ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad30

open PairDP.V5 BgsRhoTables
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

private theorem row_value_check5 : computeFastRows 30 4 values4 = compactEntries5 := by
  decide +kernel

theorem row_value5 : ∃ W, WindowLE 30 4 (exactWindows 30 4 values4) W ∧
    computeRowTable 30 4 W = entries5 := by
  obtain ⟨W, hW, hrow⟩ := computeRowTableFastList_sound 30 4 values4
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨W, hW, hrow.trans (congrArg (CompactRows.expand 4) row_value_check5)⟩

theorem entries_values5 : (entries5).values 4 = values5 := by
  decide +kernel

theorem entries_adjacent5 : (entries5).adjacencyCheck 30 = true := by
  decide +kernel

end ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad30
