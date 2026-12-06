import ShrincsGolfCandidate.Caps2833.Security.PhysicalEvent
import ShrincsGolfCandidate.Caps2833.Verify.LayerProduct

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.LabelSession
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist F5_2871.SecTransfer GameLog
open F5Caps2833.OracleSites F5Caps2833.PublicOracle
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false
attribute [local irreducible] JointCells.gameDomain
noncomputable section

def verifier : Verifier := fun msg pk bytes=>Verify.OracleProgram.program pk msg bytes

theorem verified (h:Hash) (m:Message) (p:PublicKey) (s:Bytes 2833) :
    evalWithAnswerFn h (verifier m p s)=Logical.verify h p m s :=
  Verify.OracleProgram.verify_eval h p m s

theorem measured_hybrid (refines:∀h,EntryRefines h submission (GameLog.entries h (policy h verifier)))
    (a:Adversary sizes) (Q:Nat) :
     Pr[fun z=>z.1=true ∧ z.2≤Q | submission.securityExperiment a] ≤
       expectedValue (CoinFamily.draw (response verifier a)) (fun g=>CoinFamily.liftRate
        (CoinFamily.ideal (JointCells.gameDomain a).val g (win Q)+F5Caps2833.PublicOracle.invoice)) :=
  physical_hybrid verifier verified refines a Q _ (JointCells.domain_contains a).1 (JointCells.domain_contains a).2

#print axioms measured_hybrid
end
end ShrincsGolfCandidate.Caps2833.Security.LabelSession
