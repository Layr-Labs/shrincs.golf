import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad21.Data

/-! Accelerated V5 pair recurrence certificate for load 21 at layer 5. -/

namespace ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad21

open PairDP.V5 BgsRhoTables
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

private theorem row_value_check4 : computeFastRows 21 5 values3 = compactEntries4 := by
  decide +kernel

theorem row_value4 : ∃ W, WindowLE 21 5 (exactWindows 21 5 values3) W ∧
    computeRowTable 21 5 W = entries4 := by
  obtain ⟨W, hW, hrow⟩ := computeRowTableFastList_sound 21 5 values3
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨W, hW, hrow.trans (congrArg (CompactRows.expand 5) row_value_check4)⟩

theorem entries_values4 : (entries4).values 5 = values4 := by
  decide +kernel

theorem entries_adjacent4 : (entries4).adjacencyCheck 21 = true := by
  decide +kernel

end ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad21
