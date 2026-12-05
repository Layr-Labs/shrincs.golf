import ShrincsGolfCandidate.CompactKeygenR2a.Refinement

namespace ShrincsGolfCandidate.CompactKeygenR2a.Certificate
open ShrincsGolf ShrincsGolfCandidate.R2a

open private keygen_summary from ShrincsGolfCandidate.R2a.KeygenRefinement in
private theorem keygen_equivalent :
    Transfer.Equivalent V3.Images.submission Compact.keygenImage where
  output h sk := (Refinement.keygen_summary h sk).1.trans (keygen_summary h sk).1.symm
  compressions h sk :=
    (Refinement.keygen_summary h sk).2.1.trans (keygen_summary h sk).2.1.symm
  calls h sk :=
    (Refinement.keygen_summary h sk).2.2.1.trans (keygen_summary h sk).2.2.1.symm

theorem certificate (parent : ShrincsGolf.Certificate V3.Images.submission 584000) :
    ShrincsGolf.Certificate Compact.submission 584000 :=
  Transfer.certificate keygen_equivalent parent Compact.admission Refinement.keygen_cycles

end ShrincsGolfCandidate.CompactKeygenR2a.Certificate
