import ShrincsGolf
import ShrincsGolfCandidate.Bgs4.Machine.Images
import ShrincsGolfCandidate.Bgs4.Ext2899.IdealSecure2899Final
import ShrincsGolfCandidate.Bgs4.Ext2899.BlindProjO2Main

namespace ShrincsGolf.Challenge

def submission : ShrincsGolf.Submission :=
  ShrincsGolfCandidate.Bgs4.Machine.Images.submission

theorem signature_bytes : submission.sizes.signature = 2889 := by
  unfold submission
  exact ShrincsGolfCandidate.Bgs4.Machine.Images.signature_bytes

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := by
  unfold submission
  exact ShrincsGolfCandidate.Bgs4.Machine.Images.layout_offsets

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 1276580 := by
  unfold submission
  exact ShrincsGolfCandidate.Bgs4.Machine.Images.algorithm_bytes

theorem certificate : ShrincsGolf.Certificate submission 577800 := by
  unfold submission
  exact ShrincsGolfCandidate.Bgs4.Ext2899.FinalAssembly.certificate_of_O
    ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899.ProjO2.detached_finalBadO_le_plain

end ShrincsGolf.Challenge
