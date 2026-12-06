import ShrincsGolfCandidate.F139_2846.Machine.SignFinish

namespace ShrincsGolfCandidate.F139_2846.Machine.SignProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Wire
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub

/-- The signer has returned to the wrapper with its exit code and, on
    success, the encoded signature in the submission's output buffer. -/
def Returned (t : MachineState) (sig : Option Sig) (c : ExecCost) : Prop :=
  t.pc = 0x1008#64 ∧ t.getReg .x10 = (if sig.isSome then 0#64 else 1#64) ∧
  (∀ a, sig = some a → readOutput submission.sizes submission.layout .sign t = WireCodec.encodeSig a) ∧
  c.cycles + 2 < CYCLE_LIMIT

private abbrev executionPost (e : Execution) (sig : Option Sig) (blocks : Nat) (_ : Nat) : Prop :=
  e.exit = (if sig.isSome then .success else .failure) ∧
    (∀ a, sig = some a → readOutput submission.sizes submission.layout .sign e.state = WireCodec.encodeSig a) ∧
    e.cycles < CYCLE_LIMIT ∧ e.compressions = blocks

/-- Charge the wrapper and HALT after the C entry point has returned. -/
theorem execute_of_return (sk : SecretKey) (msg : Message) (ideal : OracleComp HashSpec (Option Sig))
    (m : Nat) (hm : m + 2 ≤ CYCLE_LIMIT)
    (run : SimRun signImage (initialState submission .sign (sk, msg)) ideal m Returned) :
    ExecSim executionPost
      (Riscv.execute signImage CYCLE_LIMIT (initialState submission .sign (sk, msg))) ideal := by
  let Post (t : MachineState) (sig : Option Sig) (c : ExecCost) : Prop :=
    fetch signImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
    t.getReg .x10 = (if sig.isSome then 0#64 else 1#64) ∧
    (∀ a, sig = some a → readOutput submission.sizes submission.layout .sign t = WireCodec.encodeSig a) ∧
    c.cycles + 1 < CYCLE_LIMIT
  have hrun := run.then_steps_var (M := 1) (Q := Post) (by
    rintro s sig c ⟨hpc, hcode, houtput, hcycles⟩ _
    obtain ⟨t, hst, htFetch, htSys, htCode, htMem⟩ := SignFinish.enter_halt s hpc
    refine ⟨1, 1, t, le_rfl, hst, htFetch, htSys, htCode.trans hcode, ?_, ?_⟩
    · intro a ha
      simpa only [readOutput, Riscv.readBuffer, MachineState.getByte, MachineState.getMem, htMem]
        using houtput a ha
    · simpa only [ExecCost.add, Nat.add_assoc] using hcycles)
  refine hrun.halt hm ?_
  rintro t sig c ⟨htFetch, htSys, htCode, houtput, hcycles⟩ _
  refine ⟨htFetch, htSys, ?_, houtput, hcycles, rfl⟩
  rw [htCode]
  cases sig <;> rfl

/-- Connect a signing oracle computation to the frozen image, including the
    encoded output and the compression and call bounds of the specification. -/
structure Refinement (sk : SecretKey) (msg : Message) where
  ideal : OracleComp HashSpec (Option Sig)
  execution : ExecSim executionPost
    (Riscv.execute signImage CYCLE_LIMIT (initialState submission .sign (sk, msg))) ideal
  output : ∀ h : Hash, evalWithAnswerFn h ideal = signStructF h sk msg
  compressions : ∀ h : Hash, qBlocks h ideal ≤ Spec.signCompBoundF h sk msg
  calls : ∀ h : Hash, Spec.signCallsF h sk msg ≤ Spec.hashCalls h ideal
  bounded : AllQueriesBounded ideal

theorem output_of_refinement (h : Hash) (sk : SecretKey) (msg : Message) (r : Refinement sk msg) :
    (evalWithAnswerFn h (submission.run .sign (sk, msg))).output =
      (signStructF h sk msg).map WireCodec.encodeSig := by
  have he := eval_run_output submission .sign (sk, msg) h
  have hi : Riscv.execute (submission.image .sign) = Riscv.execute signImage := execute_sign
  rw [hi] at he
  obtain ⟨hexit, hbuf, _, _⟩ := r.execution.eval h
  rw [he]
  dsimp only
  rw [hexit, ← r.output h]
  cases hs : evalWithAnswerFn h r.ideal with
  | none => rfl
  | some sig =>
    simp only [Option.isSome_some, if_pos rfl, Option.map_some]
    exact congrArg some (hbuf sig hs)

theorem compressions_of_refinement (h : Hash) (sk : SecretKey) (msg : Message) (r : Refinement sk msg) :
    (evalWithAnswerFn h (submission.run .sign (sk, msg))).compressions ≤ Spec.signCompBoundF h sk msg := by
  have he := eval_run_compressions submission .sign (sk, msg) h
  have hi : Riscv.execute (submission.image .sign) = Riscv.execute signImage := execute_sign
  rw [hi] at he
  rw [he, (r.execution.eval h).2.2.2]
  exact r.compressions h

theorem calls_of_refinement (h : Hash) (sk : SecretKey) (msg : Message) (r : Refinement sk msg) :
    Spec.signCallsF h sk msg ≤ Spec.hashCalls h (submission.run .sign (sk, msg)) := by
  have he := hashCalls_run submission .sign (sk, msg) h
  have hi : Riscv.execute (submission.image .sign) = Riscv.execute signImage := execute_sign
  rw [hi] at he
  rw [he, r.execution.hashCalls_eq h]
  exact r.calls h

theorem cycles_of_refinement (h : Hash) (sk : SecretKey) (msg : Message) (r : Refinement sk msg) :
    (evalWithAnswerFn h (submission.run .sign (sk, msg))).cycles < CYCLE_LIMIT := by
  have he := eval_run_cycles submission .sign (sk, msg) h
  have hi : Riscv.execute (submission.image .sign) = Riscv.execute signImage := execute_sign
  rw [hi] at he
  exact he ▸ (r.execution.eval h).2.2.1

theorem bounded_of_refinement (sk : SecretKey) (msg : Message) (r : Refinement sk msg) :
    AllQueriesBounded (submission.run .sign (sk, msg)) := by
  apply allQueriesBounded_run submission .sign (sk, msg)
  have hi : Riscv.execute (submission.image .sign) = Riscv.execute signImage := execute_sign
  rw [hi]
  exact r.execution.allQueriesBounded r.bounded

end ShrincsGolfCandidate.F139_2846.Machine.SignProof
