/-
Base.Trace (INFRA). Promoted from Skeleton/Trace (checked there): query traces under a fixed hash
function and the two contract facts behind D2: run_compressions (compressions charged = blocks of the
inputs asked, any image) and callCount_eq_length. The scheme-level interface (TraceFacts, SpecCounts,
machineFacts_of) stays with the skeleton / certificate since it mentions Spec.
-/
import ShrincsGolf

namespace ShrincsGolfCandidate.BigRung.Base

open ShrincsGolf OracleComp OracleSpec

/-- Oracle calls of a hash-only program on the branch that one hash function selects, repeated inputs
included (the skeleton's `Machine.callCount`; the reference's `ShrincsSecurityFixedCosts.calls`). -/
def callCount {α : Type} (hash : Hash) (prog : OracleComp HashSpec α) : ℕ :=
  OracleComp.construct (fun _ => 0) (fun q _ next => 1 + next (hash q)) prog

/-! ### Query traces under a fixed hash function -/

/-- The oracle inputs a hash-only program asks, in order, on the branch one hash function selects. -/
def queryTrace {α : Type} (hash : Hash) (prog : OracleComp HashSpec α) : List Query :=
  OracleComp.construct (fun _ => []) (fun q _ next => q :: next (hash q)) prog

theorem queryTrace_pure {α : Type} (hash : Hash) (a : α) :
    queryTrace hash (pure a : OracleComp HashSpec α) = [] := rfl

theorem queryTrace_query_bind {α : Type} (hash : Hash) (q : Query)
    (k : BitVec 256 → OracleComp HashSpec α) :
    queryTrace hash ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= k) =
      q :: queryTrace hash (k (hash q)) := rfl

theorem queryTrace_bind {α β : Type} (hash : Hash) (p : OracleComp HashSpec α)
    (k : α → OracleComp HashSpec β) :
    queryTrace hash (p >>= k) = queryTrace hash p ++ queryTrace hash (k (evalWithAnswerFn hash p)) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [queryTrace_pure]
  | query_bind q f ih =>
    rw [bind_assoc, evalWithAnswerFn_bind]
    change q :: queryTrace hash (f (hash q) >>= k) =
      (q :: queryTrace hash (f (hash q))) ++ queryTrace hash (k (evalWithAnswerFn hash (f (hash q))))
    rw [ih, List.cons_append]

theorem queryTrace_map {α β : Type} (hash : Hash) (p : OracleComp HashSpec α) (f : α → β) :
    queryTrace hash (f <$> p) = queryTrace hash p := by
  rw [map_eq_bind_pure_comp, queryTrace_bind]
  simp [queryTrace_pure]

theorem callCount_eq_length {α : Type} (hash : Hash) (p : OracleComp HashSpec α) :
    callCount hash p = (queryTrace hash p).length := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q f ih =>
    change 1 + callCount hash (f (hash q)) = (q :: queryTrace hash (f (hash q))).length
    rw [ih, List.length_cons, Nat.add_comm]

/-- Blocks of a trace. -/
def traceBlocks (qs : List Query) : ℕ := (qs.map Query.blocks).sum

theorem charge_compressions (e : Riscv.Execution) (c b : ℕ) :
    (e.charge c b).compressions = b + e.compressions := rfl

theorem charge_cycles (e : Riscv.Execution) (c b : ℕ) :
    (e.charge c b).cycles = c + e.cycles := rfl

/-- Under a fixed hash function, the compressions the interpreter charges are the blocks of the inputs
it asks. A fact about the contract's `Riscv.execute`, for every image. -/
theorem execute_compressions (image : Riscv.Image) (hash : Hash) :
    ∀ (fuel : ℕ) (s : RiscvZkvm.Rv64.MachineState),
      (evalWithAnswerFn hash (Riscv.execute image fuel s)).compressions =
        traceBlocks (queryTrace hash (Riscv.execute image fuel s)) := by
  intro fuel
  induction fuel with
  | zero => intro s; simp [Riscv.execute, queryTrace_pure, traceBlocks]
  | succ fuel ih =>
    intro s
    simp only [Riscv.execute]
    split
    · simp [queryTrace_pure, traceBlocks]
    · split
      · rw [queryTrace_query_bind]
        have he : ∀ k : BitVec 256 → OracleComp HashSpec Riscv.Execution,
            evalWithAnswerFn hash ((liftM (HashSpec.query (Riscv.hashInput s)) :
              OracleComp HashSpec _) >>= k) = evalWithAnswerFn hash (k (hash (Riscv.hashInput s))) := by
          intro k
          rw [evalWithAnswerFn_bind]
          rfl
        rw [he, evalWithAnswerFn_bind, evalWithAnswerFn_pure, queryTrace_bind, queryTrace_pure,
          List.append_nil, charge_compressions, ih]
        simp [traceBlocks]
      · split <;> simp [queryTrace_pure, traceBlocks]
    · split
      · simp [queryTrace_pure, traceBlocks]
      · rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure, queryTrace_bind, queryTrace_pure,
          List.append_nil, charge_compressions, ih, Nat.zero_add]

/-- The same for a whole run of a submission's program. -/
theorem run_compressions (submission : Submission) (hash : Hash) (p : Program)
    (input : Input submission.sizes p) :
    (evalWithAnswerFn hash (submission.run p input)).compressions =
      traceBlocks (queryTrace hash (submission.run p input)) := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure, queryTrace_bind, queryTrace_pure, List.append_nil]
  exact execute_compressions _ hash _ _

end ShrincsGolfCandidate.BigRung.Base

#print axioms ShrincsGolfCandidate.BigRung.Base.run_compressions
#print axioms ShrincsGolfCandidate.BigRung.Base.callCount_eq_length
