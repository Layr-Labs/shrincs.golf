import ShrincsGolfCandidate.BigRung.Sec.LayerStatements

namespace ShrincsGolfCandidate.BigRung.Sec.LayerEarly

open OracleComp OracleSpec TapeSearch TapeSplit LayerStatements

theorem splitSearchPublic : LayerStatements.SplitSearchPublic := by
  intro accept inst pts n
  induction n generalizing pts with
  | zero => rfl
  | succ n ih =>
    rw [splitSearch, searchProgram, simulateQ_bind, simulateQ_spec_query]
    apply bind_congr
    intro y
    by_cases hy : accept y
    · simp only [hy, if_true, simulateQ_pure]
    · simp only [hy, if_false, simulateQ_map, ih]

end ShrincsGolfCandidate.BigRung.Sec.LayerEarly

#print axioms ShrincsGolfCandidate.BigRung.Sec.LayerEarly.splitSearchPublic
