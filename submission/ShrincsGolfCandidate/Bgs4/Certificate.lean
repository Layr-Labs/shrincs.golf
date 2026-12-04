import ShrincsGolfCandidate.Bgs4.CompactCertificate
import ShrincsGolfCandidate.Bgs4.Machine.CompactPack
import ShrincsGolfCandidate.Bgs4.Machine.CompactUnpack

namespace ShrincsGolfCandidate.Bgs4.Certificate
open Machine.Images Machine.CompactCodec

theorem certificate : ShrincsGolf.Certificate shortSubmission 596200 :=
  CompactCertificate.of_codecs packCtrs_spec unpackCtrs_spec

end ShrincsGolfCandidate.Bgs4.Certificate
