import ShrincsGolfCandidate.BigRung.Skeleton.Streams

namespace ShrincsGolfCandidate.BigRung.Certificate

noncomputable def submission : ShrincsGolf.Submission := Skeleton.Challenge.submission

theorem signature_bytes : submission.sizes.signature = 3312 :=
  Skeleton.Challenge.signature_bytes

theorem layout_offsets : submission.layout =
    { message := 0, secretKey := 32, publicKey := 64, signature := 2048 } :=
  Skeleton.Challenge.layout_offsets

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
      (submission.image .verify).byteSize = 6344 := by
  unfold submission
  exact Skeleton.Challenge.algorithm_bytes

theorem certificate : ShrincsGolf.Certificate submission 662400 :=
  Skeleton.Challenge.certificate

end ShrincsGolfCandidate.BigRung.Certificate
