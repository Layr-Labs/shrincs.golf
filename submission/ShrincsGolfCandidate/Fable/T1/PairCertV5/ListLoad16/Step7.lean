import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad16.Data

/-! Accelerated V5 pair recurrence certificate for load 16 at layer 2. -/

namespace ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad16

open PairDP.V5 BgsRhoTables
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

private theorem row_value_check7 : computeFastRows 16 2 values6 = compactEntries7 := by
  decide +kernel

theorem row_value7 : ∃ W, WindowLE 16 2 (exactWindows 16 2 values6) W ∧
    computeRowTable 16 2 W = entries7 := by
  obtain ⟨W, hW, hrow⟩ := computeRowTableFastList_sound 16 2 values6
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨W, hW, hrow.trans (congrArg (CompactRows.expand 2) row_value_check7)⟩

theorem entries_values7 : (entries7).values 2 = values7 := by
  decide +kernel

theorem entries_adjacent7 : (entries7).adjacencyCheck 16 = true := by
  decide +kernel

end ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad16
