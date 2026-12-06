import ShrincsGolfCandidate.Caps2833.Signer.Stage.GroupTopTail296
import ShrincsGolfCandidate.Caps2833.Signer.Stage.LowBeginLength
import ShrincsGolfCandidate.Caps2833.Signer.Stage.TapeArguments
import ShrincsGolfCandidate.Caps2833.Signer.Caller.Controller
import ShrincsGolfCandidate.Caps2833.Signer.KGLayerLeafLength
import ShrincsGolfCandidate.Caps2833.Signer.ForestParse
import ShrincsGolfCandidate.Caps2833.Forest.TreeGuardPrepare
import ShrincsGolfCandidate.Caps2833.Forest.InnerSideChain
import ShrincsGolfCandidate.Caps2833.Forest.TreeForkFinishSpec

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Signer
open ShrincsGolf ShrincsGolf.Riscv
set_option autoImplicit false

theorem Stage.physical : Stage.Run := Stage.run_of Stage.low_begin Stage.top_exit Stage.lower_exit

theorem Reachable.ht_actual : Reachable.HtCall 2280300094 10800300094 :=
  Caller.Controller.htCall Stage.physical

theorem Reachable.Results.routines_of_forest {fs fc:Nat} (forest:Reachable.ForestCall fs fc)
    (steps:8+fs+2280300094≤CYCLE_LIMIT)(cycles:8+fc+10800300094<CYCLE_LIMIT):Reachable.Results.Routines :=
  ⟨fs,fc,2280300094,10800300094,forest,Reachable.ht_actual,steps,cycles⟩

#print axioms Stage.physical
#print axioms Reachable.ht_actual
#print axioms Reachable.Results.routines_of_forest
end ShrincsGolfCandidate.Caps2833.Signer
end

section

namespace ShrincsGolfCandidate.Caps2833
open ShrincsGolf ShrincsGolf.Riscv Forest.Physical
set_option autoImplicit false

theorem Forest.Physical.SignerRows.rows_of_tree (tree:TreeCall.TopCall):SignerRows.RowsCall :=
  SignerRows.rows_of_row (SignerRows.runRow tree GuardFill.guard_call)

theorem Signer.Reachable.Results.routines_of_tree (tree:TreeCall.TopCall):Signer.Reachable.Results.Routines :=
  Signer.Reachable.Results.routines_of_forest (Signer.ForestRun.call_of_rows (SignerRows.rows_of_tree tree)) (by decide) (by decide)

#print axioms Forest.Physical.SignerRows.rows_of_tree
#print axioms Signer.Reachable.Results.routines_of_tree
end ShrincsGolfCandidate.Caps2833
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer.Reachable.Results
/-- The corrected 2,833-byte signer runs on the stock RV64IM semantics for arbitrary oracle answers. -/
theorem physicalRoutines : Routines := routines_of_tree Forest.Physical.TreeCall.top

#print axioms physicalRoutines
#print axioms sign_calls
#print axioms sign_bounded
#print axioms sign_result
end ShrincsGolfCandidate.Caps2833.Signer.Reachable.Results
end
