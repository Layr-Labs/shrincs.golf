import ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyExports
import ShrincsGolfCandidate.Bgs4.Machine.WidthForestFinal

namespace ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyComplete

open ShrincsGolf OracleComp OracleSpec Scheme WidthImages Security.FiniteTable

/-- Native verification from the initial registers to the charged HALT for every public input and hash. -/
theorem joined_verify (h : Hash) (i : Message × PublicKey × WidthWire.Short) :
    (evalWithAnswerFn h (submission.run .verify i)).output = evalWithAnswerFn h (WidthPublic.verify i) ∧
    (evalWithAnswerFn h (submission.run .verify i)).cycles ≤ 597800 ∧
    (evalWithAnswerFn h (submission.run .verify i)).compressions = compBlocks h (WidthPublic.verify i) ∧
    Security.FiniteTable.calls h (WidthPublic.verify i) ≤ Security.FiniteTable.calls h (submission.run .verify i) := by
  have f : WidthVerifyTop.Forest := WidthVerifyForest.physical
  exact ⟨WidthVerifyExports.output f h i, WidthVerifyExports.cycles f h i,
    WidthVerifyExports.compressions f h i, WidthVerifyExports.calls f h i⟩

theorem compressionLimit : submission.VerificationCompressionLimit :=
  WidthVerifyExports.limit WidthVerifyForest.physical

#print axioms joined_verify
#print axioms compressionLimit

end ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyComplete
