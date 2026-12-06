import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad20.Data

/-! Accelerated V5 pair recurrence certificate for load 20 at layer 3. -/

namespace ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad20

open PairDP.V5 BgsRhoTables
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

private theorem row_value_check6 : computeFastRows 20 3 values5 = compactEntries6 := by
  decide +kernel

theorem row_value6 : ∃ W, WindowLE 20 3 (exactWindows 20 3 values5) W ∧
    computeRowTable 20 3 W = entries6 := by
  obtain ⟨W, hW, hrow⟩ := computeRowTableFastList_sound 20 3 values5
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨W, hW, hrow.trans (congrArg (CompactRows.expand 3) row_value_check6)⟩

theorem entries_values6 : (entries6).values 3 = values6 := by
  decide +kernel

theorem entries_adjacent6 : (entries6).adjacencyCheck 20 = true := by
  decide +kernel

end ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad20
