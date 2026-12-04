import ShrincsGolf
import ShrincsGolfCandidate.BigRung.Certificate

namespace ShrincsGolf.Challenge

noncomputable def submission : ShrincsGolf.Submission :=
  ShrincsGolfCandidate.BigRung.Certificate.submission

theorem signature_bytes : submission.sizes.signature = 3312 :=
  ShrincsGolfCandidate.BigRung.Certificate.signature_bytes

theorem layout_offsets : submission.layout =
    { message := 0, secretKey := 32, publicKey := 64, signature := 2048 } :=
  ShrincsGolfCandidate.BigRung.Certificate.layout_offsets

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
      (submission.image .verify).byteSize = 6976 := by
  unfold submission
  exact ShrincsGolfCandidate.BigRung.Certificate.algorithm_bytes

theorem certificate : ShrincsGolf.Certificate submission 662400 :=
  ShrincsGolfCandidate.BigRung.Certificate.certificate

end ShrincsGolf.Challenge

#print axioms ShrincsGolf.Challenge.signature_bytes
#print axioms ShrincsGolf.Challenge.layout_offsets
#print axioms ShrincsGolf.Challenge.algorithm_bytes
#print axioms ShrincsGolf.Challenge.certificate
