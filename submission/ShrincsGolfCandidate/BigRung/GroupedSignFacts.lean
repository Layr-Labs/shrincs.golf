import ShrincsGolfCandidate.BigRung.GroupedMachine
import ShrincsGolfCandidate.BigRung.M.Main.Sign

namespace ShrincsGolfCandidate.BigRung.GroupedCertificate
open ShrincsGolf OracleComp OracleSpec

private theorem oldSign (h : Hash) (sk : SecretKey) (m : Message) :
    evalWithAnswerFn h (GroupedSpec.programs .sign (sk,m)) =
      (evalWithAnswerFn h (Skeleton.Spec.program .sign (sk,m))).map GroupedWire.pack := by
  change evalWithAnswerFn h ((fun y => y.bind (fun w => some (GroupedWire.pack w))) <$>
    Skeleton.Spec.program .sign (sk,m)) = _
  rw [evalWithAnswerFn_map]
  cases evalWithAnswerFn h (Skeleton.Spec.program .sign (sk,m)) <;> rfl

theorem signFacts : ProgramFacts .sign where
  output h x := (M.Main.SIGN.sign_output h x.1 x.2).trans (oldSign h x.1 x.2).symm
  trace h x := by
    change Skeleton.queryTrace h (submission.run .sign x) = Skeleton.queryTrace h
      ((fun y => y.bind (fun w => some (GroupedWire.pack w))) <$> Skeleton.Spec.program .sign x)
    rw [Skeleton.queryTrace_map]
    exact M.Main.SIGN.sign_trace h x.1 x.2
  termination h x := M.Main.SIGN.sign_cycles h x.1 x.2

end ShrincsGolfCandidate.BigRung.GroupedCertificate
