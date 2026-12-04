import ShrincsGolf
import ShrincsGolfCandidate.RiscvRefinement

namespace ShrincsGolf.Challenge

def submission : ShrincsGolf.Submission := ShrincsGolfCandidate.RiscvPrograms.submission

theorem signature_bytes : submission.sizes.signature = 4414 :=
  ShrincsGolfCandidate.RiscvPrograms.signature_bytes

theorem layout_offsets : submission.layout =
  { message := 32, secretKey := 0, publicKey := 64, signature := 80 } :=
  ShrincsGolfCandidate.RiscvPrograms.layout_offsets

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 4448 := by
  unfold submission
  exact ShrincsGolfCandidate.RiscvPrograms.algorithm_bytes

theorem certificate : ShrincsGolf.Certificate submission 471733 := by
  unfold submission
  have hC : ShrincsGolfCandidate.RiscvVerifyProof.VERIFY_CYCLE_BOUND = 471733 := by decide
  rw [← hC]
  exact ShrincsGolfCandidate.RiscvRefinement.certificate

end ShrincsGolf.Challenge

#print axioms ShrincsGolf.Challenge.signature_bytes
#print axioms ShrincsGolf.Challenge.layout_offsets
#print axioms ShrincsGolf.Challenge.algorithm_bytes
#print axioms ShrincsGolf.Challenge.certificate
