import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad22.Data

/-! Accelerated V5 pair recurrence certificate for load 22 at layer 1. -/

namespace ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad22

open PairDP.V5 BgsRhoTables
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

private theorem row_value_check8 : computeFastRows 22 1 values7 = compactEntries8 := by
  decide +kernel

theorem row_value8 : ∃ W, WindowLE 22 1 (exactWindows 22 1 values7) W ∧
    computeRowTable 22 1 W = entries8 := by
  obtain ⟨W, hW, hrow⟩ := computeRowTableFastList_sound 22 1 values7
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨W, hW, hrow.trans (congrArg (CompactRows.expand 1) row_value_check8)⟩

theorem entries_values8 : (entries8).values 1 = values8 := by
  decide +kernel

theorem entries_adjacent8 : (entries8).adjacencyCheck 22 = true := by
  decide +kernel

end ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad22
