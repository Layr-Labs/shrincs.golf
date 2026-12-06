import ShrincsGolfCandidate.Caps2833.PhysicalEndpoints
import ShrincsGolfCandidate.Caps2833.KG.Whole
import ShrincsGolfCandidate.Caps2833.Forest.VerifyProgram
import ShrincsGolfCandidate.Caps2833.Signer.TopPhysical
import ShrincsGolfCandidate.Caps2833.Signer.ForestParse
import ShrincsGolfCandidate.Caps2833.Signer.TopPhysical

set_option Elab.async false

namespace ShrincsGolfCandidate.Caps2833.PhysicalEndpoints
open ShrincsGolf
set_option autoImplicit false

theorem assemble_runs {sf cf : Nat} (sign : Signer.Reachable.Results.Routines)
    (forest : Forest.ForestVerifyCallExact sf cf) (steps : sf+394857≤CYCLE_LIMIT) (cycles : cf≤171743) : Routines :=
  ⟨KG.Whole.physical, sign, Verify.ForestEndpoint.calls forest steps cycles⟩

theorem assemble_sign (sign : Signer.Reachable.Results.Routines) : Routines :=
  assemble_runs sign Forest.Physical.VerifiedPrefix.physical (by decide) (by decide)

theorem assemble_forest {fs fc : Nat} (forest : Signer.Reachable.ForestCall fs fc)
    (steps : 8+fs+2280300094≤CYCLE_LIMIT) (cycles : 8+fc+10800300094<CYCLE_LIMIT) : Routines :=
  assemble_sign (Signer.Reachable.Results.routines_of_forest forest steps cycles)

theorem assemble_rows (rows : Forest.Physical.SignerRows.RowsCall) : Routines :=
  assemble_forest (Signer.ForestRun.call_of_rows rows) (by decide) (by decide)

theorem physical : Routines := assemble_sign Signer.Reachable.Results.physicalRoutines

theorem all_resources : Benchmark.Resources := resources physical

theorem physical_certificate (security : submission.Security) : Certificate submission 566600 :=
  certificate physical security

#print axioms assemble_sign
#print axioms assemble_forest
#print axioms assemble_rows
#print axioms physical
#print axioms physical_certificate
end ShrincsGolfCandidate.Caps2833.PhysicalEndpoints
