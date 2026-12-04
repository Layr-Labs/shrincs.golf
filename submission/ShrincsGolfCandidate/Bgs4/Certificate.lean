import ShrincsGolfCandidate.Bgs4.Scan.Master
import ShrincsGolfCandidate.Bgs4.Machine.CompactPack
import ShrincsGolfCandidate.Bgs4.Machine.CompactUnpack

namespace ShrincsGolfCandidate.Bgs4.Certificate
open Machine.Images Machine.CompactCodec

theorem certificate : ShrincsGolf.Certificate shortSubmission 599200 :=
  ScanMaster.certificateOf packCtrs_spec unpackCtrs_spec

end ShrincsGolfCandidate.Bgs4.Certificate
