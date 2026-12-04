import ShrincsGolfCandidate.Bgs4.CompactMaster
import ShrincsGolfCandidate.Bgs4.CompactFits
import ShrincsGolfCandidate.Bgs4.Security.BlindBound
namespace ShrincsGolfCandidate.Bgs4.CompactCertificate
open ShrincsGolf Machine.Images Machine.CompactContracts

theorem of_codecs (pack : Pack) (unpack : Unpack) :
    ShrincsGolf.Certificate shortSubmission 596200 :=
  CompactMaster.certificateOf Security.BlindBound.ideal_secure pack unpack CompactIdeal.goodFits

end ShrincsGolfCandidate.Bgs4.CompactCertificate
#print axioms ShrincsGolfCandidate.Bgs4.CompactCertificate.of_codecs
