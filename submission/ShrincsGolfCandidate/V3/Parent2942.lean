import ShrincsGolf
import ShrincsGolfCandidate.V3.Images
import ShrincsGolfCandidate.V3.Budgets
import ShrincsGolfCandidate.V3.KeygenRefinement
import ShrincsGolfCandidate.V3.SignRefinement
import ShrincsGolfCandidate.V3.VerifyRefinement
import ShrincsGolfCandidate.V3.SecFinish

namespace ShrincsGolfCandidate.V3.Parent2942
open ShrincsGolf

open ShrincsGolfCandidate.V3

def submission : ShrincsGolf.Submission := Images.submission

theorem signature_bytes : submission.sizes.signature = 2940 := rfl

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 128 } := rfl

set_option maxRecDepth 10000 in
theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 8188 := by
  change Images.keygenImage.byteSize + Images.signImage.byteSize + Images.verifyImage.byteSize = 8188
  rw [Images.keygen_bytes, Images.sign_bytes, Images.verify_bytes]

private theorem output_refines : Budgets.V3OutputRefines :=
  ⟨KeygenRefinement.keygen_output, SignRefinement.sign_output, VerifyRefinement.verify_output⟩

private theorem security_output_refines : Security.V3OutputRefines :=
  ⟨KeygenRefinement.keygen_output, SignRefinement.sign_output, VerifyRefinement.verify_output⟩

private theorem compression_bounds : Budgets.V3CompressionBounds :=
  ⟨KeygenRefinement.keygen_compressions, SignRefinement.sign_compressions⟩

private theorem queries_bounded : Budgets.V3QueriesBounded := by
  intro p input
  cases p with
  | keygen => exact KeygenRefinement.keygen_queries_bounded input
  | sign => exact SignRefinement.sign_queries_bounded input
  | verify => exact VerifyRefinement.verify_queries_bounded input

private theorem calls_lower_bound : Security.V3CallsLowerBound :=
  ⟨KeygenRefinement.keygen_calls, SignRefinement.sign_calls, VerifyRefinement.verify_calls⟩

theorem certificate : ShrincsGolf.Certificate submission 588000 where
  admission := Images.admission
  completeness := Budgets.v3_completeness output_refines queries_bounded
  compressionBudgets := Budgets.v3_compressionBudgets output_refines compression_bounds queries_bounded
  verificationCycles := VerifyRefinement.verify_cycles
  verificationCycleLimit := by decide
  verificationCompressionLimit := by
    intro h input
    have hcomp := VerifyRefinement.verify_compressions h input
    change 5024 * (evalWithAnswerFn h (Images.submission.run .verify input)).compressions ≤ 4121 * 2940
    omega
  security := SecFinish.v3_security security_output_refines calls_lower_bound
  termination := by
    intro h p input
    cases p with
    | keygen => exact KeygenRefinement.keygen_cycles h input
    | sign => exact SignRefinement.sign_cycles h input.1 input.2
    | verify => exact Nat.lt_of_le_of_lt (VerifyRefinement.verify_cycles h input) (by decide)

end ShrincsGolfCandidate.V3.Parent2942

#print axioms ShrincsGolfCandidate.V3.Parent2942.signature_bytes
#print axioms ShrincsGolfCandidate.V3.Parent2942.layout_offsets
#print axioms ShrincsGolfCandidate.V3.Parent2942.algorithm_bytes
#print axioms ShrincsGolfCandidate.V3.Parent2942.certificate
