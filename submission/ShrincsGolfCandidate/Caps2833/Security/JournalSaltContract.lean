import ShrincsGolfCandidate.Caps2833.Security.JournalSaltRowFacts

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.JournalSalt
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins Forest CacheWalk Chronology
open F5_2871.SecPlanting F5_2871.SecTransfer F5Caps2833.Occupancy GameLog
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
attribute [local irreducible] LabelSession.domain NoFailedSessions.cleanPlan Journal.remaining
attribute [local irreducible] SignImplication ReceiptBound forgeryReceipt

/-- The probability and deterministic reductions use the same event on the
same capped public transcript for every independent adversarial random plan. -/
theorem security_of_tape (runs:LabelSession.Runs)
    (logical:∀(E:Finset Query),structuredQueries⊆E→∀(plan:SharedCoins.Plan)(Q:Nat),
        SignImplication E (NoFailedSessions.cleanPlan plan) Q forgeryReceipt)
    (tape:∀ (a:Adversary sizes) (plan:SharedCoins.Plan) (Q:Nat),393497≤Q→
        ReceiptBound (LabelSession.domain a) (NoFailedSessions.cleanPlan plan) Q forgeryReceipt):submission.Security:=by
 apply Journal.security_of_remaining runs
 intro a plan Q large
 let E:=LabelSession.domain a
 have all:structuredQueries⊆E:=(LabelSession.domain_spec a).2.2.1
 have inside:withinRow E:=CacheWalk.rows_inside E all
 apply remaining_of_receipt E inside (NoFailedSessions.cleanPlan plan) Q forgeryReceipt
 · exact logical E all plan Q
 · exact tape a plan Q large

#print axioms security_of_tape
end
end ShrincsGolfCandidate.Caps2833.Security.JournalSalt
