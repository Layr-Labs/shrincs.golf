import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad60.Data

/-! Accelerated V5 pair recurrence certificate for load 60 at layer 8. -/

namespace ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad60

open PairDP.V5 BgsRhoTables
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem row_value1 : computeRowTable 60 8 (exactWindows 60 8 initial) = entries1 :=
  TerminalRowsV5.row_value1 60 (by decide)

theorem entries_values1 : (entries1).values 8 = values1 := by
  decide +kernel

theorem entries_adjacent1 : (entries1).adjacencyCheck 60 = true := by
  decide +kernel

end ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad60
