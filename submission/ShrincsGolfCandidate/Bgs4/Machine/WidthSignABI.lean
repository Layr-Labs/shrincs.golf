import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.Security.FiniteTable
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthSignABI
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Rv Base Scheme
open Security.FiniteTable (calls calls_bind calls_pure)
private theorem cc {α : Type} (h : Hash) (p : OracleComp HashSpec α) : calls h p=hashCalls h p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change 1+calls h (k (h q))=1+hashCalls h (k (h q))
    rw [ih]

theorem fields (sub : Submission) (i : SecretKey × Message) (p : OracleComp HashSpec (Option (Bytes sub.sizes.signature)))
    (sim : ExecSim (fun e v blks _ => e.cycles<CYCLE_LIMIT ∧ e.compressions=blks ∧
      (if e.exit=.success then some (readOutput sub.sizes sub.layout .sign e.state) else none)=v)
      (Riscv.execute (sub.image .sign) CYCLE_LIMIT (initialState sub .sign i)) p) (h : Hash) :
    (evalWithAnswerFn h (sub.run .sign i)).output=evalWithAnswerFn h p ∧
    (evalWithAnswerFn h (sub.run .sign i)).cycles<CYCLE_LIMIT ∧
    (evalWithAnswerFn h (sub.run .sign i)).compressions=compBlocks h p ∧
    calls h p≤calls h (sub.run .sign i) := by
  obtain ⟨cy,bl,out⟩ := sim.eval h
  have eqcalls : calls h (sub.run .sign i)=hashCalls h (Riscv.execute (sub.image .sign) CYCLE_LIMIT (initialState sub .sign i)) := by
    unfold Submission.run
    rw [calls_bind,calls_pure,Nat.add_zero]
    exact cc h _
  have ca := ((cc h p).trans (sim.hashCalls_eq h).symm).trans eqcalls.symm
  refine ⟨?_,?_,?_,ca.le⟩
  · unfold Submission.run;rw [evalWithAnswerFn_bind,evalWithAnswerFn_pure];exact out
  · unfold Submission.run;rw [evalWithAnswerFn_bind,evalWithAnswerFn_pure];exact cy
  · unfold Submission.run;rw [evalWithAnswerFn_bind,evalWithAnswerFn_pure];exact bl
#print axioms fields
end ShrincsGolfCandidate.Bgs4.Machine.WidthSignABI
