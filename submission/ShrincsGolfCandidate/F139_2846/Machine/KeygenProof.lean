import ShrincsGolfCandidate.F139_2846.Machine.KeygenLeaf
import ShrincsGolfCandidate.F139_2846.Machine.KeygenRoot

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenProof

open ShrincsGolf ShrincsGolf.Riscv OracleComp
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub

theorem keygen_execSim (sk : SecretKey) :
    ExecSim (fun e pk _ _ =>
      e.exit = .success ∧ readOutput submission.sizes submission.layout .keygen e.state = pk ∧
        e.compressions ≤ KEYGEN_COMPS ∧ e.cycles < CYCLE_LIMIT)
      (Riscv.execute keygenImage CYCLE_LIMIT (initialState submission .keygen sk))
      (KeygenIdeal.keygen sk) :=
  KeygenAssemble.execute sk (KeygenRoot.root KeygenLeaf.run sk)

theorem keygen_output (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (submission.run .keygen sk)).output = some (keygenF h sk) := by
  obtain ⟨hExit, hOutput, _, _⟩ := (keygen_execSim sk).eval h
  have he := eval_run_output submission .keygen sk h
  have hi : submission.image .keygen = keygenImage := rfl
  rw [hi] at he
  rw [he]
  dsimp only
  rw [hExit, if_pos rfl, hOutput]
  exact congrArg (fun pk : PublicKey => some pk) (KeygenIdeal.eval_keygen h sk)

theorem keygen_compressions (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (submission.run .keygen sk)).compressions ≤ Spec.KEYGEN_COMPS := by
  have he := eval_run_compressions submission .keygen sk h
  have hi : submission.image .keygen = keygenImage := rfl
  rw [hi] at he
  exact he ▸ ((keygen_execSim sk).eval h).2.2.1

theorem keygen_calls (h : Hash) (sk : SecretKey) :
    Spec.KEYGEN_CALLS ≤ Spec.hashCalls h (submission.run .keygen sk) := by
  have he := hashCalls_run submission .keygen sk h
  have hi : submission.image .keygen = keygenImage := rfl
  rw [hi] at he
  rw [he, (keygen_execSim sk).hashCalls_eq h]
  exact le_of_eq (KeygenIdeal.keygen_cost h sk).2.symm

theorem keygen_cycles (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (submission.run .keygen sk)).cycles < CYCLE_LIMIT := by
  have he := eval_run_cycles submission .keygen sk h
  have hi : submission.image .keygen = keygenImage := rfl
  rw [hi] at he
  exact he ▸ ((keygen_execSim sk).eval h).2.2.2

theorem keygen_bounded (sk : SecretKey) :
    AllQueriesBounded (submission.run .keygen sk) := by
  apply allQueriesBounded_run submission .keygen sk
  have hi : submission.image .keygen = keygenImage := rfl
  rw [hi]
  exact (keygen_execSim sk).allQueriesBounded (KeygenIdeal.keygen_bounded sk)

theorem keygen_termination (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (Riscv.execute (submission.image .keygen) CYCLE_LIMIT
      (initialState submission .keygen sk))).exit = .success :=
  ((keygen_execSim sk).eval h).1

end ShrincsGolfCandidate.F139_2846.Machine.KeygenProof
