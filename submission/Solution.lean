import ShrincsGolf
import ShrincsGolfCandidate.Bgs4.Ext2899.IdealSecure2899Final
import ShrincsGolfCandidate.Bgs4.Ext2899.BlindProjO2Main
import ShrincsGolfCandidate.CompactKeygenBgs4.Certificate

namespace ShrincsGolf.Challenge

open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.CompactKeygenBgs4

def submission : ShrincsGolf.Submission := Compact.submission

theorem signature_bytes : submission.sizes.signature = 2889 := rfl

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

set_option maxRecDepth 100000 in
theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
      (submission.image .verify).byteSize = 34836 := by decide +kernel

theorem certificate : ShrincsGolf.Certificate submission 577800 :=
  ShrincsGolfCandidate.CompactKeygenBgs4.Certificate.certificate
    (ShrincsGolfCandidate.Bgs4.Ext2899.FinalAssembly.certificate_of_O
      ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899.ProjO2.detached_finalBadO_le_plain)

end ShrincsGolf.Challenge

#print axioms ShrincsGolf.Challenge.signature_bytes
#print axioms ShrincsGolf.Challenge.layout_offsets
#print axioms ShrincsGolf.Challenge.algorithm_bytes
#print axioms ShrincsGolf.Challenge.certificate
