import ShrincsGolfCandidate.F139_2846.Machine.CommonHelpers
import ShrincsGolfCandidate.F139_2846.Machine.VerifyIdeal

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Wire
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub

/-- The machine proof must match the verifier's oracle trace and verdict,
    preserve the compression count, and account for all ordinary and HASH cycles. -/
def Refinement (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) : Prop :=
  ExecSim (fun e ok blocks _ =>
    e.exit = (if ok then .success else .failure) ∧ e.cycles ≤ 569200 ∧ e.compressions = blocks)
    (Riscv.execute verifyImage CYCLE_LIMIT (initialState submission .verify (msg, pk, raw)))
    (VerifyIdeal.verifyWire msg pk raw)

/-- Close the simulation at the HALT instruction and include its cycle charge. -/
theorem refinement_of_run (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES)
    (run : SimRun verifyImage (initialState submission .verify (msg, pk, raw))
      (VerifyIdeal.verifyWire msg pk raw) 569199 (fun t ok c =>
        fetch verifyImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
        t.getReg .x10 = (if ok then 0#64 else 1#64) ∧ c.cycles ≤ 569199)) :
    Refinement msg pk raw := by
  refine run.halt (by decide : 569199 + 1 ≤ CYCLE_LIMIT) ?_
  rintro t ok c ⟨hf, ht0, ha0, hcyc⟩ _
  refine ⟨hf, ht0, ?_, Nat.succ_le_succ hcyc, rfl⟩
  rw [ha0]
  cases ok <;> rfl

theorem output_of_refinement (h : Hash) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES)
    (refines : Refinement msg pk raw) :
    (evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).output =
      if verifyWireF h pk msg raw then some () else none := by
  have he := eval_run_output submission .verify (msg, pk, raw) h
  have hi : Riscv.execute (submission.image .verify) = Riscv.execute verifyImage := execute_verify
  rw [hi] at he
  have hx := (refines.eval h).1
  rw [he]
  dsimp only
  rw [hx, VerifyIdeal.eval_verifyWire]
  cases verifyWireF h pk msg raw <;> rfl

theorem cycles_of_refinement (h : Hash) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES)
    (refines : Refinement msg pk raw) :
    (evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).cycles ≤ 569200 := by
  have he := eval_run_cycles submission .verify (msg, pk, raw) h
  have hi : Riscv.execute (submission.image .verify) = Riscv.execute verifyImage := execute_verify
  rw [hi] at he
  exact he ▸ (refines.eval h).2.1

theorem compressions_of_refinement (h : Hash) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES)
    (refines : Refinement msg pk raw) :
    (evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).compressions ≤ Spec.VERIFY_COMPS := by
  have he := eval_run_compressions submission .verify (msg, pk, raw) h
  have hi : Riscv.execute (submission.image .verify) = Riscv.execute verifyImage := execute_verify
  rw [hi] at he
  rw [he, (refines.eval h).2.2]
  exact VerifyIdeal.blocks_verifyWire h msg pk raw

theorem calls_of_refinement (h : Hash) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES)
    (refines : Refinement msg pk raw) :
    Spec.verifyWireCallsF h msg raw ≤ Spec.hashCalls h (submission.run .verify (msg, pk, raw)) := by
  have he := hashCalls_run submission .verify (msg, pk, raw) h
  have hi : Riscv.execute (submission.image .verify) = Riscv.execute verifyImage := execute_verify
  rw [hi] at he
  rw [he, refines.hashCalls_eq h, VerifyIdeal.calls_verifyWire]

theorem bounded_of_refinement (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES)
    (refines : Refinement msg pk raw) :
    AllQueriesBounded (submission.run .verify (msg, pk, raw)) := by
  apply allQueriesBounded_run submission .verify (msg, pk, raw)
  have hi : Riscv.execute (submission.image .verify) = Riscv.execute verifyImage := execute_verify
  rw [hi]
  exact refines.allQueriesBounded (VerifyIdeal.wire_bounded msg pk raw)

end ShrincsGolfCandidate.F139_2846.Machine.VerifyProof
