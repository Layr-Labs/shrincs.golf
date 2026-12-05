import ShrincsGolf
import ShrincsGolfCandidate.Bgs4.CarryMachine.Certificate

namespace ShrincsGolf.Challenge

set_option maxRecDepth 16000

def submission : ShrincsGolf.Submission :=
  ShrincsGolfCandidate.Bgs4.CarryMachine.PublicImages.submission

theorem signature_bytes : submission.sizes.signature = 2890 := rfl

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
      (submission.image .verify).byteSize = 20328 :=
  ShrincsGolfCandidate.Bgs4.CarryMachine.PublicImages.algorithm_bytes

theorem certificate : ShrincsGolf.Certificate submission 578000 :=
  ShrincsGolfCandidate.Bgs4.CarryMachine.Certificate.certificate

end ShrincsGolf.Challenge
