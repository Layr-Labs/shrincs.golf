import ShrincsGolfCandidate.V3.KeygenRefinement
import ShrincsGolfCandidate.V3.CompactKeygenRefinement
import ShrincsGolfCandidate.V3.KeygenTransfer

namespace ShrincsGolfCandidate.V3.CompactCertificate
open ShrincsGolf

open private keygen_summary from ShrincsGolfCandidate.V3.KeygenRefinement in
private theorem keygen_equivalent : KeygenTransfer.Equivalent Images.submission CompactImages.keygenImage where
  output h sk := (CompactKeygenRefinement.keygen_summary h sk).1.trans (keygen_summary h sk).1.symm
  compressions h sk := (CompactKeygenRefinement.keygen_summary h sk).2.1.trans (keygen_summary h sk).2.1.symm
  calls h sk := (CompactKeygenRefinement.keygen_summary h sk).2.2.1.trans (keygen_summary h sk).2.2.1.symm

theorem certificate (base : Certificate Images.submission 588000) : Certificate CompactImages.submission 588000 :=
  KeygenTransfer.certificate keygen_equivalent base
    CompactImages.admission CompactKeygenRefinement.keygen_cycles

end ShrincsGolfCandidate.V3.CompactCertificate
