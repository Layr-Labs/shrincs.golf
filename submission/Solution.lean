import ShrincsGolf
import ShrincsGolfCandidate.W2.Res.PreCert
import ShrincsGolfCandidate.W2.Sec.Proof

namespace ShrincsGolf.Challenge

def submission : ShrincsGolf.Submission := ShrincsGolfCandidate.W2.Prog.W2_SUBMISSION

theorem signature_bytes : submission.sizes.signature = 4243 :=
  ShrincsGolfCandidate.W2.Prog.W2_signature_bytes

theorem layout_offsets : submission.layout =
  { message := 0, secretKey := 32, publicKey := 64, signature := 128 } :=
  ShrincsGolfCandidate.W2.Prog.W2_layout_offsets

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 4800 := by
  unfold submission
  exact ShrincsGolfCandidate.W2.Prog.W2_algorithm_bytes

theorem certificate : ShrincsGolf.Certificate submission 508712 := by
  unfold submission
  exact ShrincsGolfCandidate.W2.Res.W2_certificate_of_spec_security
    ShrincsGolfCandidate.W2.Sec.Proof.spec_security

end ShrincsGolf.Challenge

#print axioms ShrincsGolf.Challenge.submission
#print axioms ShrincsGolf.Challenge.signature_bytes
#print axioms ShrincsGolf.Challenge.layout_offsets
#print axioms ShrincsGolf.Challenge.algorithm_bytes
#print axioms ShrincsGolf.Challenge.certificate
