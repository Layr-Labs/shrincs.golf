import ShrincsGolfCandidate.Match.Machine.SignTop
import ShrincsGolfCandidate.Match.Machine.SparseTree
import ShrincsGolfCandidate.Match.Machine.KeygenTopOk
import ShrincsGolfCandidate.Match.Machine.VerifyOk
import ShrincsGolfCandidate.Match.UnsentAgain

namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolfCandidate.S2769.Top

/-- The signer constructs the sparse cache once and reuses it on each attempt. -/
theorem sign_all : ProgOkP layout69 images69 .sign :=
  sign_ok sparseTree_spec SgTop.mainCode htSign_spec

theorem programs_ok : ∀ p, ProgOkP layout69 images69 p
  | .keygen => keygen_ok
  | .sign => sign_all
  | .verify => verify_ok rfl

theorem output_refines : OutputRefines layout69 images69 :=
  outputRefinesP programs_ok

theorem calls_dom : CallsDom layout69 images69 :=
  callsDomP programs_ok

theorem termination69 : submission69.Termination :=
  fun h p i => (programs_ok p h i).2.2.2

end ShrincsGolfCandidate.S2769.Machine
