import ShrincsGolf
import ShrincsGolfCandidate.Match.SkelSolution
import ShrincsGolfCandidate.Match.Machine.USearch

/- The weighted signature construction comes from suredesigntshirts and the PR 722 startup tables from ty-perbole.
   The image composition combines Captain Ahab's keygen return sharing, Davy Jones's signer search return,
   Long John Silver's nibble cursor comparison, and Captain Nemo's signer bootstrap relocation. -/

namespace ShrincsGolf.Challenge

def submission : ShrincsGolf.Submission := ShrincsGolfCandidate.S2769.Machine.submission69

theorem signature_bytes : submission.sizes.signature = 2760 := rfl

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

attribute [local irreducible]
  ShrincsGolfCandidate.S2769.Machine.keygenImage
  ShrincsGolfCandidate.S2769.Machine.signImage
  ShrincsGolfCandidate.S2769.Machine.verifyImage in
theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 24468 := by
  open ShrincsGolfCandidate.S2769.Machine in
  change keygenImage.byteSize + signImage.byteSize + verifyImage.byteSize = 24468
  rw [keygen_byteSize, sign_byteSize, verify_byteSize]

theorem certificate : ShrincsGolf.Certificate submission 552000 :=
  ShrincsGolfCandidate.S2769.Draft.certificate_of_open ShrincsGolfCandidate.S2769.Machine.Sr.UO.msU

end ShrincsGolf.Challenge
