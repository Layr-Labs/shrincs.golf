import ShrincsGolfCandidate.V3.Compact2943.Projection
import ShrincsGolfCandidate.V3.Compact2943.Recover
import ShrincsGolfCandidate.V3.Compact2943.VerifyImage
import ShrincsGolfCandidate.V3.Compact2943.Lifetime

namespace ShrincsGolfCandidate.V3.Compact2943.Ideal
open ShrincsGolf OracleSpec OracleComp Table
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

abbrev sub := VerifyImage.submission
abbrev base := Images.submission
def programs : Programs sub.sizes :=
  Projection.projected (machinePrograms base) Wire.pack Recover.expand

theorem secure (hbase : base.Security) : IdealSecure programs := by
  apply Projection.secure _ _ _ Recover.expand_inv
  intro adv Q hQ
  rw [machine_experiment]
  exact hbase adv Q hQ

theorem key (h : Hash) (sk : SecretKey) :
    evalWithAnswerFn h (programs .keygen sk) = (evalWithAnswerFn h (base.run .keygen sk)).output := by
  change evalWithAnswerFn h ((·.output) <$> base.run .keygen sk) = _
  rw [evalWithAnswerFn_map]

theorem sign (h : Hash) (m : Message) (sk : SecretKey) :
    evalWithAnswerFn h (programs .sign (sk,m)) =
    (evalWithAnswerFn h (base.run .sign (sk,m))).output.bind Wire.pack := by
  rw [programs,Projection.eval_sign]
  simp only [machinePrograms,evalWithAnswerFn_map]

theorem verify (h : Hash) (m : Message) (pk : PublicKey) (s : Wire.Short) :
    evalWithAnswerFn h (programs .verify (m,pk,s)) =
      (evalWithAnswerFn h (Recover.expand m s)).bind
        (fun w => (evalWithAnswerFn h (base.run .verify (m,pk,w))).output) := by
  simp only [programs,Projection.projected,evalWithAnswerFn_bind]
  cases evalWithAnswerFn h (Recover.expand m s) <;> simp [machinePrograms,evalWithAnswerFn_map]

theorem key_calls (h : Hash) (sk : SecretKey) :
    Table.calls h (programs .keygen sk) = Spec.hashCalls h (base.run .keygen sk) := by
  change Table.calls h ((·.output) <$> base.run .keygen sk) = _
  rw [Table.calls_map]
  rfl

theorem sign_calls (h : Hash) (sk : SecretKey) (m : Message) :
    Table.calls h (programs .sign (sk,m)) = Spec.hashCalls h (base.run .sign (sk,m)) := by
  rw [programs,Projection.calls_sign]
  simp only [machinePrograms,Table.calls_map]
  rfl

theorem verify_calls (h : Hash) (m : Message) (pk : PublicKey) (s : Wire.Short) :
    Table.calls h (programs .verify (m,pk,s)) = Table.calls h (Recover.expand m s) +
      ((evalWithAnswerFn h (Recover.expand m s)).elim 0
        (fun w => Spec.hashCalls h (base.run .verify (m,pk,w)))) := by
  simp only [programs,Projection.projected,Table.calls_bind]
  cases evalWithAnswerFn h (Recover.expand m s) <;>
    simp only [machinePrograms,Table.calls_pure,Table.calls_map] <;> rfl
end ShrincsGolfCandidate.V3.Compact2943.Ideal
