import ShrincsGolfCandidate.V3.Compact2943.Base
import ShrincsGolfCandidate.V3.Compact2943.Master
import ShrincsGolfCandidate.V3.Compact2943.Admission
import ShrincsGolfCandidate.V3.Compact2943.VerifyPublic
import ShrincsGolfCandidate.V3.Compact2943.SignQueryBounds
import ShrincsGolfCandidate.V3.Compact2943.SignRefinement

namespace ShrincsGolfCandidate.V3.Compact2943.Join
open ShrincsGolf OracleComp OracleSpec Spec
open _root_.ShrincsGolfCandidate.V3.Compact2943.Ideal
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
private theorem old : Master.Original :=
  ⟨ShrincsGolf.Compact2943Base.certificate.security,KeygenRefinement.keygen_output,
    KeygenRefinement.keygen_compressions,_root_.ShrincsGolfCandidate.V3.SignRefinement.sign_output,
    VerifyRefinement.verify_output⟩

private theorem props : Master.Properties where
  bounded := by
    intro p input
    cases p with
    | keygen => change SecretKey at input; rw [Master.keyRun input];exact KeygenRefinement.keygen_queries_bounded input
    | sign =>
      obtain ⟨sk,m⟩ := input
      rw [Master.signRun]
      exact SignQueryBounds.sign_queries_bounded _
    | verify => exact VerifyRole.bounded VerifyPrefix.recover _
  output := by
    intro h p input
    cases p with
    | keygen => change SecretKey at input; rw [Master.keyRun input,Ideal.key]
    | sign =>
      obtain ⟨sk,m⟩ := input
      rw [Master.signRun,SignRefinement.sign_output,Ideal.sign,old.sign]
      cases v3SignStructF h sk m <;> rfl
    | verify => exact VerifyRole.output VerifyPrefix.recover h input.1 input.2.1 input.2.2
  calls := by
    intro h p input
    cases p with
    | keygen => change SecretKey at input; rw [Ideal.key_calls,Master.keyRun input];rfl
    | sign =>
      obtain ⟨sk,m⟩ := input
      rw [Master.signRun,Ideal.sign_calls,SignRefinement.sign_calls_eq]
      rfl
    | verify => exact VerifyRole.calls VerifyPrefix.recover h input.1 input.2.1 input.2.2
  signCost := by intro h sk m;rw [Master.signRun];exact SignRefinement.sign_compressions h sk m
  verifyCost := VerifyPublic.blocks
  verifyCycles := VerifyPublic.cycles
  termination := by
    intro h p input
    cases p with
    | keygen => change SecretKey at input; rw [Master.keyRun input];exact KeygenRefinement.keygen_cycles h input
    | sign => obtain ⟨sk,m⟩ := input;rw [Master.signRun];exact SignRefinement.sign_cycles h sk m
    | verify =>
      obtain ⟨m,pk,s⟩ := input
      exact lt_of_le_of_lt (VerifyRole.evaluated VerifyPrefix.recover h m pk s).2.1 (by decide)

theorem certificate : Certificate sub 544400 := Master.make old props Admission.valid
end ShrincsGolfCandidate.V3.Compact2943.Join
