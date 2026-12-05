import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad44.Data

/-! Accelerated V5 pair recurrence certificate for load 44 at layer 3. -/

namespace ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad44

open PairDP.V5 BgsRhoTables
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

private theorem row_value_check6 : computeFastRows 44 3 values5 = compactEntries6 := by
  decide +kernel

theorem row_value6 : ∃ W, WindowLE 44 3 (exactWindows 44 3 values5) W ∧
    computeRowTable 44 3 W = entries6 := by
  obtain ⟨W, hW, hrow⟩ := computeRowTableFastList_sound 44 3 values5
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨W, hW, hrow.trans (congrArg (CompactRows.expand 3) row_value_check6)⟩

theorem entries_values6 : (entries6).values 3 = values6 := by
  decide +kernel

theorem entries_adjacent6 : (entries6).adjacencyCheck 44 = true := by
  decide +kernel

end ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad44
