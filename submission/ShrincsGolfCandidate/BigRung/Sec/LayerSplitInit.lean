import ShrincsGolfCandidate.BigRung.Sec.LayerStatements

namespace ShrincsGolfCandidate.BigRung.Sec.LayerSplit

open LayerStatements TapeDigest

theorem merge3Init : Merge3Init := by
  unfold Merge3Init merge3
  rw [TapeSplit.merge_init]
  funext input
  cases input <;> simp [layerInput, layerPart]

end ShrincsGolfCandidate.BigRung.Sec.LayerSplit

#print axioms ShrincsGolfCandidate.BigRung.Sec.LayerSplit.merge3Init
