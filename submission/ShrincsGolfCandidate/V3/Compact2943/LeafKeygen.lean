import ShrincsGolfCandidate.V3.CompactCertificate
import ShrincsGolfCandidate.V3.Compact2943.Admission

set_option maxRecDepth 24000

namespace ShrincsGolfCandidate.V3.Compact2943.LeafKeygen
open ShrincsGolf

def submission := KeygenTransfer.replace VerifyImage.submission CompactImages.keygenImage

open private keygen_equivalent from ShrincsGolfCandidate.V3.CompactCertificate in
private theorem matching : KeygenTransfer.Equivalent VerifyImage.submission CompactImages.keygenImage where
  output := keygen_equivalent.output
  compressions := keygen_equivalent.compressions
  calls := keygen_equivalent.calls

theorem certificate {C : Nat} (base : Certificate VerifyImage.submission C) :
    Certificate submission C :=
  KeygenTransfer.certificate matching base (by decide +kernel) CompactKeygenRefinement.keygen_cycles

theorem bytes : (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 10584 := by
  change CompactImages.keygenImage.byteSize + SignImage.image.byteSize + VerifyImage.image.byteSize = 10584
  rw [CompactImages.keygen_bytes,SignImage.size,VerifyImage.size]
end ShrincsGolfCandidate.V3.Compact2943.LeafKeygen

#print axioms ShrincsGolfCandidate.V3.Compact2943.LeafKeygen.certificate
#print axioms ShrincsGolfCandidate.V3.Compact2943.LeafKeygen.bytes
