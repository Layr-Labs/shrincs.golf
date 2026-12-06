import ShrincsGolfCandidate.Caps2833.Security.JournalSaltRowFacts
import ShrincsGolfCandidate.Caps2833.Security.JournalInteractInventory
import ShrincsGolfCandidate.Caps2833.Security.JournalSaltContract

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.JournalSalt
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins Forest CacheWalk Chronology
open F5_2871.SecPlanting F5_2871.SecTransfer F5Caps2833.Occupancy GameLog
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

/-- Every residual strong forgery in the real bounded game has the fully
specified charged-transcript event. All earlier signatures on the same
message, repeated digest reads and both forest routes are included. -/
theorem sign_implication (E:Finset Query)(all:structuredQueries⊆E)(plan:SharedCoins.Plan)(Q:Nat):
 SignImplication E (NoFailedSessions.cleanPlan plan) Q forgeryReceipt:=by
 apply receipt_of_cases E all plan Q
 · intro t g z rs f out s actual;exact actual.physical_challenge all
 · intro t g z rs win;obtain ⟨len,include_,exhaust⟩:=rowFacts E all t g z plan rs win
   exact ⟨len,include_,exhaust⟩

#print axioms sign_implication
end
end ShrincsGolfCandidate.Caps2833.Security.JournalSalt
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.JournalSalt
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins Forest CacheWalk Chronology
open F5_2871.SecPlanting F5_2871.SecTransfer F5Caps2833.Occupancy GameLog
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

/-- Every cryptographic, replay and disclosure implication is discharged in
this candidate. Only the probability of the specified finite-tape event is
left to its separate occupancy analysis. -/
theorem security_of_probability (runs:LabelSession.Runs)
    (bound:∀ (a:Adversary sizes) (plan:SharedCoins.Plan) (Q:Nat),393497≤Q→
        ReceiptBound (LabelSession.domain a) (NoFailedSessions.cleanPlan plan) Q forgeryReceipt):submission.Security:=
 security_of_tape runs sign_implication bound

#print axioms security_of_probability
end
end ShrincsGolfCandidate.Caps2833.Security.JournalSalt
end
