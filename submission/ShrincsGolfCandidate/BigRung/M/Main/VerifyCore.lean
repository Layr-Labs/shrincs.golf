import ShrincsGolfCandidate.BigRung.M.Ver.StartProgram
import ShrincsGolfCandidate.BigRung.M.Ver.Blocks._start
import ShrincsGolfCandidate.BigRung.Skeleton.Trace

namespace ShrincsGolfCandidate.BigRung.M.Main.VERIFY

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Image (verifyImage)
open Ver.Start (Inputs TreeHyp)

abbrev blocks := Ver.Blocks.Verify.start
abbrev TreeContract := TreeHyp verifyImage blocks.vtree

theorem initial_pc (v : Inputs) : v.init.pc = blocks.entry := by
  simp only [Inputs.init, Ver.Input.S0, initialState, inputBuffers, List.foldl_cons, List.foldl_nil,
    MachineState.pc_setReg, MachineState.pc_writeBytesAsWords, initialMachine]; rfl

def verdictExit (b : Bool) : Exit := if b then .success else .failure

theorem verify_exec_of_tree (tree : TreeContract) (H : Hash) (v : Inputs) : ∃ t c,
    evalWithAnswerFn H (Riscv.execute verifyImage CYCLE_LIMIT v.init) =
      { exit := verdictExit (Spec.eval H (Spec.verifyF v.msg v.pk v.sig)), state := t, cycles := c,
        compressions := Base.traceBlocks (Spec.qtrace H (Spec.verifyF v.msg v.pk v.sig)) } ∧
    Base.queryTrace H (Riscv.execute verifyImage CYCLE_LIMIT v.init) = Spec.qtrace H (Spec.verifyF v.msg v.pk v.sig) ∧
    c ≤ 660779 := by
  obtain ⟨t, ⟨k,c,r,hk,hc⟩, pc,x5,x10⟩ := Ver.Start.contract blocks tree H v (initial_pc v)
  have f := blocks.halt t pc
  let rest := CYCLE_LIMIT - (1+k)
  have fuel : CYCLE_LIMIT = rest+1+k := by unfold rest CYCLE_LIMIT; omega
  have out : (if t.getReg .x10 = 0 then Exit.success else .failure) = verdictExit (Spec.eval H (Spec.verifyF v.msg v.pk v.sig)) := by
    rw [x10]; change (if (if Spec.eval H (Spec.verifyF v.msg v.pk v.sig) then (0 : Word) else 1) = 0 then _ else _) = _
    cases Spec.eval H (Spec.verifyF v.msg v.pk v.sig) <;> rfl
  refine ⟨t,c+1,?_,?_,by omega⟩
  · rw [fuel, r.run, Rv.Reaches.halt_eval f x5, out]; simp only [Execution.charge, Nat.add_zero]; rfl
  · rw [fuel, r.trace, Rv.Reaches.halt_trace f x5, List.append_nil]; rfl

theorem run_unfold (v : Inputs) : Skeleton.submission.run .verify (v.msg,v.pk,v.sig) = (do
    let e ← Riscv.execute verifyImage CYCLE_LIMIT v.init
    return ⟨if e.exit = .success then some () else none, e.cycles, e.compressions⟩) := by
  rfl

theorem verify_output_of_tree (tree : TreeContract) (H : Hash) (input : Input Skeleton.submission.sizes .verify) :
    (evalWithAnswerFn H (Skeleton.submission.run .verify input)).output = evalWithAnswerFn H (Skeleton.Spec.program .verify input) := by
  rcases input with ⟨msg,pk,sig⟩; let v : Inputs := ⟨msg,pk,sig⟩
  obtain ⟨t,c,run,_,_⟩ := verify_exec_of_tree tree H v
  rw [run_unfold v, evalWithAnswerFn_bind, run, evalWithAnswerFn_pure]
  change (if verdictExit (Spec.eval H (Spec.verifyF msg pk sig)) = .success then some () else none) =
    evalWithAnswerFn H ((Spec.verifyF msg pk sig) >>= fun b => pure (if b then some () else none))
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  change _ = if Spec.eval H (Spec.verifyF msg pk sig) then some () else none
  cases Spec.eval H (Spec.verifyF msg pk sig) <;> rfl

theorem verify_trace_of_tree (tree : TreeContract) (H : Hash) (input : Input Skeleton.submission.sizes .verify) :
    Skeleton.queryTrace H (Skeleton.submission.run .verify input) = Skeleton.queryTrace H (Skeleton.Spec.program .verify input) := by
  rcases input with ⟨msg,pk,sig⟩; let v : Inputs := ⟨msg,pk,sig⟩
  obtain ⟨_,_,_,trace,_⟩ := verify_exec_of_tree tree H v
  rw [run_unfold v, Skeleton.queryTrace_bind, Skeleton.queryTrace_pure, List.append_nil]
  simp only [Skeleton.Spec.program, Skeleton.queryTrace_bind, Skeleton.queryTrace_pure, List.append_nil]
  exact trace

theorem verify_bound_of_tree (tree : TreeContract) (H : Hash) (input : Input Skeleton.submission.sizes .verify) :
    (evalWithAnswerFn H (Skeleton.submission.run .verify input)).cycles ≤ 660779 := by
  rcases input with ⟨msg,pk,sig⟩; let v : Inputs := ⟨msg,pk,sig⟩
  obtain ⟨_,_,run,_,hc⟩ := verify_exec_of_tree tree H v
  rw [run_unfold v, evalWithAnswerFn_bind, run, evalWithAnswerFn_pure]; exact hc

theorem verify_cycles_of_tree (tree : TreeContract) : Skeleton.submission.VerificationCycles Skeleton.CYCLE_CLAIM :=
  fun H input => (verify_bound_of_tree tree H input).trans (by decide)

theorem verify_termination_of_tree (tree : TreeContract) (H : Hash) (input : Input Skeleton.submission.sizes .verify) :
    (evalWithAnswerFn H (Skeleton.submission.run .verify input)).cycles < CYCLE_LIMIT :=
  Nat.lt_of_le_of_lt (verify_bound_of_tree tree H input) (by decide)

end ShrincsGolfCandidate.BigRung.M.Main.VERIFY

#print axioms ShrincsGolfCandidate.BigRung.M.Main.VERIFY.verify_exec_of_tree
#print axioms ShrincsGolfCandidate.BigRung.M.Main.VERIFY.verify_output_of_tree
#print axioms ShrincsGolfCandidate.BigRung.M.Main.VERIFY.verify_trace_of_tree
#print axioms ShrincsGolfCandidate.BigRung.M.Main.VERIFY.verify_cycles_of_tree
#print axioms ShrincsGolfCandidate.BigRung.M.Main.VERIFY.verify_termination_of_tree
