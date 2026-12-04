import ShrincsGolf
import ShrincsGolfCandidate.V3.Images
import ShrincsGolfCandidate.V3.Budgets
import ShrincsGolfCandidate.V3.KeygenRefinement
import ShrincsGolfCandidate.V3.SignRefinement
import ShrincsGolfCandidate.V3.VerifyRefinement
import ShrincsGolfCandidate.V3.SecFinish
import ShrincsGolfCandidate.V3.CompactCertificate

namespace ShrincsGolf.Challenge

open ShrincsGolfCandidate.V3

def submission : ShrincsGolf.Submission := CompactImages.submission

theorem signature_bytes : submission.sizes.signature = 2935 := rfl

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 128 } := rfl

set_option maxRecDepth 10000 in
theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 9800 := by
  change CompactImages.keygenImage.byteSize + Images.signImage.byteSize + Images.verifyImage.byteSize = 9800
  rw [CompactImages.keygen_bytes, Images.sign_bytes, Images.verify_bytes]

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

private theorem baseline_certificate : ShrincsGolf.Certificate Images.submission 587000 where
  admission := Images.admission
  completeness := Budgets.v3_completeness output_refines queries_bounded
  compressionBudgets := Budgets.v3_compressionBudgets output_refines compression_bounds queries_bounded
  verificationCycles := VerifyRefinement.verify_cycles
  verificationCycleLimit := by decide
  verificationCompressionLimit := by
    intro h input
    have hcomp := VerifyRefinement.verify_compressions h input
    change 5024 * (evalWithAnswerFn h (Images.submission.run .verify input)).compressions ≤ 4121 * 2935
    omega
  security := SecFinish.v3_security security_output_refines calls_lower_bound
  termination := by
    intro h p input
    cases p with
    | keygen => exact KeygenRefinement.keygen_cycles h input
    | sign => exact SignRefinement.sign_cycles h input.1 input.2
    | verify => exact Nat.lt_of_le_of_lt (VerifyRefinement.verify_cycles h input) (by decide)

theorem certificate : ShrincsGolf.Certificate submission 587000 :=
  CompactCertificate.certificate baseline_certificate

end ShrincsGolf.Challenge

#print axioms ShrincsGolf.Challenge.signature_bytes
#print axioms ShrincsGolf.Challenge.layout_offsets
#print axioms ShrincsGolf.Challenge.algorithm_bytes
#print axioms ShrincsGolf.Challenge.certificate
