import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad24.Data

/-! Accelerated V5 pair recurrence certificate for load 24 at layer 0. -/

namespace ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad24

open PairDP.V5 BgsRhoTables
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

private theorem row_value_check9 : computeFastRows 24 0 values8 = compactEntries9 := by
  decide +kernel

theorem row_value9 : ∃ W, WindowLE 24 0 (exactWindows 24 0 values8) W ∧
    computeRowTable 24 0 W = entries9 := by
  obtain ⟨W, hW, hrow⟩ := computeRowTableFastList_sound 24 0 values8
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨W, hW, hrow.trans (congrArg (CompactRows.expand 0) row_value_check9)⟩

theorem entries_values9 : (entries9).values 0 = values9 := by
  decide +kernel

theorem entries_adjacent9 : (entries9).adjacencyCheck 24 = true := by
  decide +kernel

end ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad24
