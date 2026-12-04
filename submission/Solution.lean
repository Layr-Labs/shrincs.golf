import ShrincsGolf
import ShrincsGolfCandidate.W3.Res.PreCert
import ShrincsGolfCandidate.W3.Sec.Proof

namespace ShrincsGolf.Challenge

def submission : ShrincsGolf.Submission := ShrincsGolfCandidate.W3.Prog.W3_SUBMISSION

theorem signature_bytes : submission.sizes.signature = 3939 :=
  ShrincsGolfCandidate.W3.Prog.W3_signature_bytes

theorem layout_offsets : submission.layout =
  { message := 0, secretKey := 32, publicKey := 64, signature := 128 } :=
  ShrincsGolfCandidate.W3.Prog.W3_layout_offsets

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 5620 := by
  unfold submission
  exact ShrincsGolfCandidate.W3.Prog.W3_algorithm_bytes

theorem certificate : ShrincsGolf.Certificate submission 477817 := by
  unfold submission
  exact ShrincsGolfCandidate.W3.Res.W3_certificate_of_spec_security
    ShrincsGolfCandidate.W3.Sec.Proof.spec_security

end ShrincsGolf.Challenge

#print axioms ShrincsGolf.Challenge.submission
#print axioms ShrincsGolf.Challenge.signature_bytes
#print axioms ShrincsGolf.Challenge.layout_offsets
#print axioms ShrincsGolf.Challenge.algorithm_bytes
#print axioms ShrincsGolf.Challenge.certificate
