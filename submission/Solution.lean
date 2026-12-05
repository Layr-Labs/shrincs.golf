import ShrincsGolf
import ShrincsGolfCandidate.Bgs4.Machine.Images
import ShrincsGolfCandidate.Bgs4.Ext2899.IdealSecure2899Final
import ShrincsGolfCandidate.Bgs4.Ext2899.BlindProjO2Main
import ShrincsGolfCandidate.CompactKeygenBgs4.Certificate
import ShrincsGolfCandidate.Bgs4.TV.VerifySwap

namespace ShrincsGolf.Challenge

def submission : ShrincsGolf.Submission :=
  ShrincsGolfCandidate.Bgs4.TV.VerifySwap.submission

theorem signature_bytes : submission.sizes.signature = 2888 := by
  unfold submission
  exact ShrincsGolfCandidate.Bgs4.Machine.Images.signature_bytes

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := by
  unfold submission
  exact ShrincsGolfCandidate.Bgs4.Machine.Images.layout_offsets

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 17980 := by
  have hk := ShrincsGolfCandidate.CompactKeygenBgs4.Compact.keygen_bytes
  have ⟨_, hs, _⟩ := ShrincsGolfCandidate.Bgs4.Machine.Images.image_sizes
  have ⟨_, _, hv⟩ := ShrincsGolfCandidate.Bgs4.TV.Machine.Images.image_sizes
  have h1 : submission.image .keygen = ShrincsGolfCandidate.CompactKeygenBgs4.Compact.keygenImage := rfl
  have h2 : submission.image .sign = ShrincsGolfCandidate.Bgs4.Machine.Images.signImage := rfl
  have h3 : submission.image .verify = ShrincsGolfCandidate.Bgs4.TV.Machine.Images.verifyImage := rfl
  rw [h1, h2, h3, hk, hs, hv]

theorem certificate : ShrincsGolf.Certificate submission 577600 := by
  unfold submission
  exact ShrincsGolfCandidate.Bgs4.TV.VerifySwap.certificate
    (ShrincsGolfCandidate.CompactKeygenBgs4.Certificate.certificate
      (ShrincsGolfCandidate.Bgs4.Ext2899.FinalAssembly.certificate_of_O
        ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899.ProjO2.detached_finalBadO_le_plain))

end ShrincsGolf.Challenge
