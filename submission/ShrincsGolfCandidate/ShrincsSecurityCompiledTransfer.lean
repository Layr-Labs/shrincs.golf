import ShrincsGolfCandidate.ShrincsSecurityGameCostTransfer
import ShrincsGolfCandidate.ShrincsSecuritySignCosts
import ShrincsGolfCandidate.ShrincsSecurityVerifyCosts
import ShrincsGolfCandidate.ShrincsKeygenRefinement
import ShrincsGolfCandidate.ShrincsSignRefinement

/-! For every adversary the bytecode contest game inherits the ideal candidate’s strong unforgeability bound under the bytecode game's own total hash budget. -/
namespace ShrincsGolfCandidate.ShrincsSecurityCompiledTransfer
open ShrincsGolf ShrincsGolf.Riscv
open ShrincsSecurityFixedCosts (calls)

theorem costs (h : Hash) (p : Program) (x : Input ShrincsMachine.submission.sizes p) :
    calls h (ShrincsSecurityGame.candidate p x) ≤ calls h (ShrincsSecurityGame.machinePrograms ShrincsMachine.submission p x) := by
  cases p with
  | keygen => exact ShrincsSecurityKeygenCosts.cost h x
  | sign => rcases x with ⟨sk,msg⟩; exact ShrincsSecuritySignCosts.cost h sk msg
  | verify => rcases x with ⟨msg,pk,sig⟩; exact ShrincsSecurityVerifyCosts.domination h msg pk sig

theorem outputs : ShrincsCertification.OutputRefines := by
  intro h p x
  cases p with
  | keygen => exact ShrincsKeygenRefinement.keygen_output h x
  | sign => exact ShrincsSignRefinement.sign_output h x
  | verify => exact ShrincsVerifyRefinement.verify_output h x

theorem security (ideal : ShrincsSecurityGame.Secure ShrincsSecurityGame.candidate) : ShrincsMachine.submission.Security :=
  ShrincsSecurityGameCostTransfer.candidate_security ideal outputs costs
end ShrincsGolfCandidate.ShrincsSecurityCompiledTransfer
#print axioms ShrincsGolfCandidate.ShrincsSecurityCompiledTransfer.security
