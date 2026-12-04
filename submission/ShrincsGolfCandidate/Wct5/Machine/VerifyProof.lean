import ShrincsGolfCandidate.Wct5.Machine.GroupedVerifyOuter
import ShrincsGolfCandidate.Wct5.Machine.GroupedVerifyMiddle
import ShrincsGolfCandidate.Wct5.Machine.GroupedVerifyHt
import ShrincsGolfCandidate.Wct5.Machine.GroupedWotsTrial

namespace ShrincsGolfCandidate.Wct5.Machine.VerifyProof

private theorem verify_simRun_aux : GroupedVerifyOuter.Inner :=
  grouped_inner verHt_loop_fast

/-- Outer entry, wire-to-memory refinement and termination. -/
abbrev verify_execSim := GroupedVerifyOuter.verify_execSim verify_simRun_aux

abbrev verify_output := GroupedVerifyOuter.verify_output verify_simRun_aux

abbrev verify_compressions := GroupedVerifyOuter.verify_compressions verify_simRun_aux

abbrev verify_calls := GroupedVerifyOuter.verify_calls verify_simRun_aux

abbrev verify_cycles := GroupedVerifyOuter.verify_cycles verify_simRun_aux

abbrev verify_compressionLimit := GroupedVerifyOuter.verify_compressionLimit verify_simRun_aux

abbrev verify_termination := GroupedVerifyOuter.verify_termination verify_simRun_aux


end ShrincsGolfCandidate.Wct5.Machine.VerifyProof
