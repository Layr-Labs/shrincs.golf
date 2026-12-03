import ShrincsGolf
import ShrincsGolfCandidate.V1.Images
import ShrincsGolfCandidate.V1.Budgets
import ShrincsGolfCandidate.V1.KeygenRefinement
import ShrincsGolfCandidate.V1.SignRefinement
import ShrincsGolfCandidate.V1.VerifyRefinement
import ShrincsGolfCandidate.V1.SecFinish

namespace ShrincsGolf.Challenge

open ShrincsGolfCandidate.V1

def submission : ShrincsGolf.Submission := Images.submission

theorem signature_bytes : submission.sizes.signature = 4874 := rfl

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 128 } := rfl

set_option maxRecDepth 10000 in
theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 3664 := by
  change Images.keygenImage.byteSize + Images.signImage.byteSize + Images.verifyImage.byteSize = 3664
  rw [Images.keygen_bytes, Images.sign_bytes, Images.verify_bytes]

private theorem output_refines : Budgets.V1OutputRefines :=
  ⟨KeygenRefinement.keygen_output, SignRefinement.sign_output, VerifyRefinement.verify_output⟩

private theorem security_output_refines : Security.V1OutputRefines :=
  ⟨KeygenRefinement.keygen_output, SignRefinement.sign_output, VerifyRefinement.verify_output⟩

private theorem compression_bounds : Budgets.V1CompressionBounds :=
  ⟨KeygenRefinement.keygen_compressions, SignRefinement.sign_compressions⟩

private theorem queries_bounded : Budgets.V1QueriesBounded := by
  intro p input
  cases p with
  | keygen => exact KeygenRefinement.keygen_queries_bounded input
  | sign => exact SignRefinement.sign_queries_bounded input
  | verify => exact VerifyRefinement.verify_queries_bounded input

private theorem calls_lower_bound : Security.V1CallsLowerBound :=
  ⟨KeygenRefinement.keygen_calls, SignRefinement.sign_calls, VerifyRefinement.verify_calls⟩

theorem certificate : ShrincsGolf.Certificate submission 650000 where
  admission := Images.admission
  completeness := Budgets.v1_completeness output_refines queries_bounded
  compressionBudgets := Budgets.v1_compressionBudgets output_refines compression_bounds queries_bounded
  verificationCycles := VerifyRefinement.verify_cycles
  verificationCycleLimit := by decide
  verificationCompressionLimit := by
    intro h input
    have hcomp := VerifyRefinement.verify_compressions h input
    change 5024 * (evalWithAnswerFn h (Images.submission.run .verify input)).compressions ≤ 4121 * 4874
    omega
  security := SecFinish.v1_security security_output_refines calls_lower_bound
  termination := by
    intro h p input
    cases p with
    | keygen => exact KeygenRefinement.keygen_cycles h input
    | sign => exact SignRefinement.sign_cycles h input
    | verify => exact Nat.lt_of_le_of_lt (VerifyRefinement.verify_cycles h input) (by decide)

end ShrincsGolf.Challenge

#print axioms ShrincsGolf.Challenge.signature_bytes
#print axioms ShrincsGolf.Challenge.layout_offsets
#print axioms ShrincsGolf.Challenge.algorithm_bytes
#print axioms ShrincsGolf.Challenge.certificate
