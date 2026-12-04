import ShrincsGolfCandidate.Wct5.GroupedSound
import ShrincsGolfCandidate.Wct5.GroupedPrograms
import ShrincsGolfCandidate.Wct5.Security.H42Application

namespace ShrincsGolfCandidate.Wct5.GroupedIdeal
set_option backward.isDefEq.respectTransparency false
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5
open Scheme GroupedScheme GroupedWire Security.FiniteTable

theorem ideal_secure : IdealSecure programs := by
  apply GroupedTransfer.h42_grouped_secure (fun w => some (pack w)) expand
  · intro h m pk s w hit
    exact congrArg some (expand_sound h m pk s w hit).1
  · intro h m pk s w hit
    rw [(expand_sound h m pk s w hit).2]
    rfl

end ShrincsGolfCandidate.Wct5.GroupedIdeal
