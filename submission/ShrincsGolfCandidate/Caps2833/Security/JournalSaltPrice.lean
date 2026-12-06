import ShrincsGolfCandidate.Caps2833.Security.JournalSaltState
import ShrincsGolfCandidate.Caps2833.Security.JournalSaltState

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.JournalSalt
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins Forest CacheWalk
open F5_2871.SecPlanting F5_2871.SecFinalTransfer F5_2871.SecTransfer
open AdaptiveBalance
open scoped ENNReal Classical
open private expectedValue_bind expectedValue_pure expectedValue_const same_mean from ShrincsGolfCandidate.Caps2833.Security.Ledger
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

abbrev session [DecidableEq Vertex](E:Finset Query)(t:Table Vertex)(plan:SharedCoins.Plan)(Q:Nat)(u:Aux E):=
  play (SaltAccount.step E) (active E t u plan Q) SaltAccount.start

theorem flag_fee [DecidableEq Vertex](E:Finset Query)(rows:withinRow E)(t:Table Vertex)
    (plan:SharedCoins.Plan)(Q:Nat):
    expectedValue ($ᵗ Aux E) (fun u=>Pr[fun o=>o.flagged=true|session E t plan Q u])≤
    expectedValue ($ᵗ CacheWalk.SeedTable) (fun z=>expectedValue (billed t (Journal.program E (Issued.completeGame z plan) Q))
      (fun v=>Journal.saltFee v.1.1.2)):=by
  let k:=fun (_:CacheWalk.SeedTable) (_:Hash) (_:Aux E) (v:Option Bool×Log)=> (pure v.2.machine.qs:ProbComp (List Query))
  have law:=same_mean (joint E rows t plan Q k) Journal.saltFee
  simp only [k,expectedValue_bind,expectedValue_pure,expectedValue_const] at law
  refine (expectedValue_mono _ (fun u=>(SaltAccount.session_bill E _).trans
    (expectedValue_mono_of_support (fun o ho=>HmsgBill.active_credit E t u plan Q o ho)))).trans ?_
  refine law.symm.le.trans ?_
  apply expectedValue_mono;intro z
  have P:=Hazard.billed_eval E t (Issued.completeGame z plan) Q (fun v=>Journal.saltFee v.1.2)
  refine le_trans ?_ P.le
  apply expectedValue_mono;intro g
  exact (congrArg Journal.saltFee (actual t g z rows plan Q).2.1).symm.le
#print axioms flag_fee
end
end ShrincsGolfCandidate.Caps2833.Security.JournalSalt
