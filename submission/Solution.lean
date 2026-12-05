import ShrincsGolf
import ShrincsGolfCandidate.Bgs4.Machine.Images
import ShrincsGolfCandidate.Bgs4.Ext2899.IdealSecure2899Final
import ShrincsGolfCandidate.Bgs4.Ext2899.BlindProjO2Main
import ShrincsGolfCandidate.CompactKeygenBgs4.Certificate

namespace ShrincsGolf.Challenge

def submission : ShrincsGolf.Submission :=
  ShrincsGolfCandidate.CompactKeygenBgs4.Compact.submission

theorem signature_bytes : submission.sizes.signature = 2887 := by
  unfold submission
  exact ShrincsGolfCandidate.Bgs4.Machine.Images.signature_bytes

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := by
  unfold submission
  exact ShrincsGolfCandidate.Bgs4.Machine.Images.layout_offsets

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 20442 := by
  have hk := ShrincsGolfCandidate.CompactKeygenBgs4.Compact.keygen_bytes
  have ⟨_, hs, hv⟩ := ShrincsGolfCandidate.Bgs4.Machine.Images.image_sizes
  have h1 : submission.image .keygen = ShrincsGolfCandidate.CompactKeygenBgs4.Compact.keygenImage := rfl
  have h2 : submission.image .sign = ShrincsGolfCandidate.Bgs4.Machine.Images.signImage := rfl
  have h3 : submission.image .verify = ShrincsGolfCandidate.Bgs4.Machine.Images.verifyImage := rfl
  rw [h1, h2, h3, hk, hs, hv]

private theorem parentCycleBound : ShrincsGolf.Certificate submission 577400 := by
  unfold submission
  exact ShrincsGolfCandidate.CompactKeygenBgs4.Certificate.certificate
    (ShrincsGolfCandidate.Bgs4.Ext2899.FinalAssembly.certificate_of_O
      ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899.ProjO2.detached_finalBadO_le_plain)

theorem certificate : ShrincsGolf.Certificate submission 572112 := by
  have h := parentCycleBound
  refine ⟨h.admission, h.completeness, h.compressionBudgets, ?_, ?_,
    h.verificationCompressionLimit, h.security, h.termination⟩
  · intro hash input
    exact ShrincsGolfCandidate.Bgs4.Machine.VerifyProof.verify_cycles_tight hash input
  · change 572112 ≤ 2887 * 200
    decide

end ShrincsGolf.Challenge
