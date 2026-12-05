import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad66.Data

/-! Accelerated V5 pair recurrence certificate for load 66 at layer 4. -/

namespace ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad66

open PairDP.V5 BgsRhoTables
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

private theorem row_value_check5 : computeFastRows 66 4 values4 = compactEntries5 := by
  decide +kernel

theorem row_value5 : ∃ W, WindowLE 66 4 (exactWindows 66 4 values4) W ∧
    computeRowTable 66 4 W = entries5 := by
  obtain ⟨W, hW, hrow⟩ := computeRowTableFastList_sound 66 4 values4
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨W, hW, hrow.trans (congrArg (CompactRows.expand 4) row_value_check5)⟩

theorem entries_values5 : (entries5).values 4 = values5 := by
  decide +kernel

theorem entries_adjacent5 : (entries5).adjacencyCheck 66 = true := by
  decide +kernel

end ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad66
