import ShrincsGolf
import ShrincsGolfCandidate.BigRung.GroupedCertificate
import ShrincsGolfCandidate.BigRung.M.Grouped.Verify

namespace ShrincsGolf.Challenge

noncomputable def submission : ShrincsGolf.Submission :=
  ShrincsGolfCandidate.BigRung.GroupedCertificate.submission

theorem signature_bytes : submission.sizes.signature = 3308 :=
  ShrincsGolfCandidate.BigRung.GroupedCertificate.signature_bytes

theorem layout_offsets : submission.layout =
    { message := 0, secretKey := 32, publicKey := 64, signature := 2048 } :=
  ShrincsGolfCandidate.BigRung.GroupedCertificate.layout_offsets

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
      (submission.image .verify).byteSize = 6708 := by
  unfold submission
  exact ShrincsGolfCandidate.BigRung.GroupedCertificate.algorithm_bytes

theorem certificate : ShrincsGolf.Certificate submission 661600 :=
  ShrincsGolfCandidate.BigRung.GroupedCertificate.of_verifier ShrincsGolfCandidate.BigRung.M.Grouped.Verify.facts

end ShrincsGolf.Challenge

#print axioms ShrincsGolf.Challenge.signature_bytes
#print axioms ShrincsGolf.Challenge.layout_offsets
#print axioms ShrincsGolf.Challenge.algorithm_bytes
#print axioms ShrincsGolf.Challenge.certificate
