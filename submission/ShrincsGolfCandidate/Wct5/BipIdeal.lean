import ShrincsGolfCandidate.Wct5.BipIdealPrograms
import ShrincsGolfCandidate.Wct5.Security.BlindBound

namespace ShrincsGolfCandidate.Wct5.BipIdeal
open ShrincsGolfCandidate.Wct5 Scheme Security Security.FiniteTable

theorem ideal_secure : IdealSecure programs :=
  PartialWire.secure idealProgram BipWire.pack BipWire.expand
    (fun _ _ h => BipWire.pack_expand h) BlindBound.ideal_secure

end ShrincsGolfCandidate.Wct5.BipIdeal
