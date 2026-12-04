import ShrincsGolfCandidate.BigRung.GroupedSecurityBridge
import ShrincsGolfCandidate.BigRung.Sec.BlindExperimentClosed

namespace ShrincsGolfCandidate.BigRung.GroupedSpec

theorem secure : ShrincsSecurityGame.Secure programs :=
  secure_of_blind Sec.BlindExperimentClosed.blind_experiment

end ShrincsGolfCandidate.BigRung.GroupedSpec
