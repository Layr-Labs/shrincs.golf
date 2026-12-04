import ShrincsGolfCandidate.V3.Compact2942.Projection
import ShrincsGolfCandidate.V3.Compact2942.Recover
import ShrincsGolfCandidate.V3.Compact2942.VerifyImage
import ShrincsGolfCandidate.V3.Compact2942.Lifetime
import ShrincsGolfCandidate.V3.Compact2942.Base

namespace ShrincsGolfCandidate.V3.Compact2942.Ideal
open ShrincsGolf OracleSpec OracleComp Table
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

abbrev sub := VerifyImage.submission
abbrev base := Images.submission

def programs : Programs sub.sizes :=
  Projection.projected2942 (machinePrograms base) Wire.pack Recover.expandWithRoot

theorem secure : IdealSecure programs := by
  apply Projection.secure_slack (machinePrograms base) Wire.pack Recover.expandWithRoot 2390 Spec.KEYGEN_CALLS
  · exact Recover.expandWithRoot_inv
  · intro h m pk s w r3 he hr
    change (evalWithAnswerFn h (RunResult.output <$> base.run .verify (m, pk, w))).isSome = true
    rw [evalWithAnswerFn_map, VerifyRefinement.verify_output, Recover.expandWithRoot_root h m pk s w r3 he, hr]
    simp
  · intro h m pk w
    change Table.calls h (RunResult.output <$> base.run .verify (m, pk, w)) ≤ 2390
    rw [Table.calls_map]
    exact VerifyRefinement.verify_calls_upper h m pk w
  · intro h sk
    change Spec.KEYGEN_CALLS ≤ Table.calls h (RunResult.output <$> base.run .keygen sk)
    rw [Table.calls_map]
    exact KeygenRefinement.keygen_calls h sk
  · intro adv Q hQ
    rw [machine_experiment]
    exact ShrincsGolf.Compact2942Base.security_slack 2390 (by decide) adv Q hQ

theorem key (h : Hash) (sk : SecretKey) :
    evalWithAnswerFn h (programs .keygen sk) = (evalWithAnswerFn h (base.run .keygen sk)).output := by
  change evalWithAnswerFn h (RunResult.output <$> base.run .keygen sk) = _
  rw [evalWithAnswerFn_map]

theorem sign (h : Hash) (m : Message) (sk : SecretKey) :
    evalWithAnswerFn h (programs .sign (sk, m)) =
    (evalWithAnswerFn h (base.run .sign (sk, m))).output.bind Wire.pack := by
  rw [programs, Projection.eval_sign]
  simp only [machinePrograms, evalWithAnswerFn_map]

theorem verify (h : Hash) (m : Message) (pk : PublicKey) (s : Wire.Short) :
    evalWithAnswerFn h (programs .verify (m, pk, s)) =
      match evalWithAnswerFn h (Recover.expandWithRoot m s) with
      | none => none
      | some (_, r3) => if r3 = Spec.unpackNode16 pk then some () else none := by
  simp only [programs, Projection.projected2942, evalWithAnswerFn_bind]
  cases evalWithAnswerFn h (Recover.expandWithRoot m s) <;> simp [evalWithAnswerFn_pure]

theorem key_calls (h : Hash) (sk : SecretKey) :
    Table.calls h (programs .keygen sk) = Spec.hashCalls h (base.run .keygen sk) := by
  change Table.calls h (RunResult.output <$> base.run .keygen sk) = _
  rw [Table.calls_map]; rfl

theorem sign_calls (h : Hash) (sk : SecretKey) (m : Message) :
    Table.calls h (programs .sign (sk, m)) = Spec.hashCalls h (base.run .sign (sk, m)) := by
  rw [programs, Projection.calls_sign]
  simp only [machinePrograms, Table.calls_map]; rfl

theorem verify_calls (h : Hash) (m : Message) (pk : PublicKey) (s : Wire.Short) :
    Table.calls h (programs .verify (m, pk, s)) = Table.calls h (Recover.expandWithRoot m s) := by
  simp only [programs, Projection.projected2942, Table.calls_bind]
  cases evalWithAnswerFn h (Recover.expandWithRoot m s) <;> simp [Table.calls_pure]

end ShrincsGolfCandidate.V3.Compact2942.Ideal
