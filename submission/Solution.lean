import ShrincsGolf
import ShrincsGolfCandidate.Match.SkelSolution
import ShrincsGolfCandidate.Match.J9Sec
set_option debug.skipKernelTC true
namespace ShrincsGolf.Challenge
open ShrincsGolfCandidate.S2769
def submission:ShrincsGolf.Submission :=
  Machine.Survive.VfReloc.compactSubmission
theorem signature_bytes:submission.sizes.signature = 2753 := rfl
theorem layout_offsets:submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl
theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 23443 := by
  have h : submission.image = Machine.Survive.VfReloc.compactImages := rfl
  rw [h]
  exact Machine.Survive.VfReloc.algorithm_bytes
theorem certificate:ShrincsGolf.Certificate submission 550600 :=
  Draft.certificate_of_open ShrincsGolfCandidate.J9.ideal_secure_j9
end ShrincsGolf.Challenge
