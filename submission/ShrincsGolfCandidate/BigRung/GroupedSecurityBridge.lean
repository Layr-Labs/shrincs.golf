import ShrincsGolfCandidate.BigRung.GroupedSecureOf
import ShrincsGolfCandidate.BigRung.GroupedSound

namespace ShrincsGolfCandidate.BigRung.GroupedSpec

theorem secure_of_blind (blind : ∃ E : Skeleton.BlindExperiment, Skeleton.BlindFacts E) :
    ShrincsSecurityGame.Secure programs :=
  GroupedSecureOf.secure GroupedWire.pack expand expand_sound blind

end ShrincsGolfCandidate.BigRung.GroupedSpec
