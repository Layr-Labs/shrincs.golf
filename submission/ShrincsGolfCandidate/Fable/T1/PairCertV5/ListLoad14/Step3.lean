import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad14.Data

/-! Accelerated V5 pair recurrence certificate for load 14 at layer 6. -/

namespace ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad14

open PairDP.V5 BgsRhoTables
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

private theorem row_value_check3 : computeFastRows 14 6 values2 = compactEntries3 := by
  decide +kernel

theorem row_value3 : ∃ W, WindowLE 14 6 (exactWindows 14 6 values2) W ∧
    computeRowTable 14 6 W = entries3 := by
  obtain ⟨W, hW, hrow⟩ := computeRowTableFastList_sound 14 6 values2
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨W, hW, hrow.trans (congrArg (CompactRows.expand 6) row_value_check3)⟩

theorem entries_values3 : (entries3).values 6 = values3 := by
  decide +kernel

theorem entries_adjacent3 : (entries3).adjacencyCheck 14 = true := by
  decide +kernel

end ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad14
