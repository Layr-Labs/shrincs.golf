import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad60.Data

/-! Accelerated V5 pair recurrence certificate for load 60 at layer 0. -/

namespace ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad60

open PairDP.V5 BgsRhoTables
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

private theorem row_value_check9 : computeFastRows 60 0 values8 = compactEntries9 := by
  decide +kernel

theorem row_value9 : ∃ W, WindowLE 60 0 (exactWindows 60 0 values8) W ∧
    computeRowTable 60 0 W = entries9 := by
  obtain ⟨W, hW, hrow⟩ := computeRowTableFastList_sound 60 0 values8
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨W, hW, hrow.trans (congrArg (CompactRows.expand 0) row_value_check9)⟩

theorem entries_values9 : (entries9).values 0 = values9 := by
  decide +kernel

theorem entries_adjacent9 : (entries9).adjacencyCheck 60 = true := by
  decide +kernel

end ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad60
