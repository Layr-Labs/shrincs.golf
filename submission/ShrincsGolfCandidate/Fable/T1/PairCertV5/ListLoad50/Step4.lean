import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad50.Data

/-! Accelerated V5 pair recurrence certificate for load 50 at layer 5. -/

namespace ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad50

open PairDP.V5 BgsRhoTables
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

private theorem row_value_check4 : computeFastRows 50 5 values3 = compactEntries4 := by
  decide +kernel

theorem row_value4 : ∃ W, WindowLE 50 5 (exactWindows 50 5 values3) W ∧
    computeRowTable 50 5 W = entries4 := by
  obtain ⟨W, hW, hrow⟩ := computeRowTableFastList_sound 50 5 values3
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨W, hW, hrow.trans (congrArg (CompactRows.expand 5) row_value_check4)⟩

theorem entries_values4 : (entries4).values 5 = values4 := by
  decide +kernel

theorem entries_adjacent4 : (entries4).adjacencyCheck 50 = true := by
  decide +kernel

end ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad50
