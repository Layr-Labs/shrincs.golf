/-
PLANNING SKELETON (ARCH stream). Never submitted. No `sorry` in this file.

The machine streams' contract, sharpened: an image refines the functional program when, under every
fixed hash function, it returns the same output and asks the SAME oracle inputs in the same order
(`TraceFacts`). Everything the certificate needs about compressions and calls then follows from
statements about the FUNCTIONAL programs (`SpecCounts`), proved by induction over clean recursive
definitions and not over machine code:

    TraceFacts (machine) + SpecCounts (functional)  ⟹  MachineFacts            (`machineFacts_of`)

The glue is two facts about the contract's interpreter, proved here for every image:
`run_compressions` (compressions charged = blocks of the inputs asked) and `callCount_eq_length`.
The hand-written images of `big/rv` make exactly the functional calls (`big/rv/CONTRACTS.md` section 4:
"the whole input sequence equals the reference's"), so equality of traces is the natural statement.
-/
import ShrincsGolfCandidate.BigRung.Skeleton.Machine

namespace ShrincsGolfCandidate.BigRung.Skeleton

open ShrincsGolf OracleComp OracleSpec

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

/-! ### The sharpened interface -/

/-- What the machine streams owe, in trace form. -/
structure TraceFacts : Prop where
  /-- Sizes, image sizes, layout. -/
  admission : submission.Admission
  /-- Same output, failures and rejections included. -/
  output :
    ∀ (hash : Hash) (p : Program) (input : Input submission.sizes p),
      (evalWithAnswerFn hash (submission.run p input)).output =
        evalWithAnswerFn hash (Spec.program p input)
  /-- Same oracle inputs, in the same order. One frame lemma per call class and one loop invariant per
  loop of `big/rv/CONTRACTS.md` behind this field. -/
  trace :
    ∀ (hash : Hash) (p : Program) (input : Input submission.sizes p),
      queryTrace hash (submission.run p input) = queryTrace hash (Spec.program p input)
  /-- Verification cycles on every input: at most 662,400 (measured: 327,506). -/
  verifyCycles : submission.VerificationCycles CYCLE_CLAIM
  /-- Every program on every input halts below `2^36` cycles. -/
  termination : submission.Termination

/-- Compression counts of the FUNCTIONAL programs, under every hash function. Owner: SPEC (counts). -/
structure SpecCounts : Prop where
  /-- Key generation asks 385,023 blocks (exactly; `≤` is what the budget needs). -/
  keygen :
    ∀ (hash : Hash) (sk : SecretKey),
      traceBlocks (queryTrace hash (Spec.program .keygen sk)) ≤ KEYGEN_BLOCKS
  /-- Signing asks 3,423,740 blocks plus one per search try (fewer when a search fails). -/
  sign :
    ∀ (hash : Hash) (sk : SecretKey) (msg : Message),
      traceBlocks (queryTrace hash (Spec.program .sign (sk, msg))) ≤
        SIGN_FIXED_BLOCKS + signTries hash sk msg
  /-- Verification asks at most 2,185 blocks on every input. -/
  verify :
    ∀ (hash : Hash) (input : Input sizes .verify),
      traceBlocks (queryTrace hash (Spec.program .verify input)) ≤ VERIFY_BLOCKS

/-- **Machine facts from trace refinement and functional counts.** -/
theorem machineFacts_of (t : TraceFacts) (c : SpecCounts) : MachineFacts where
  admission := t.admission
  output := t.output
  calls hash p input := by
    rw [callCount_eq_length, callCount_eq_length, queryTrace_map]
    exact (congrArg List.length (t.trace hash p input)).ge
  keygenBlocks hash sk :=
    ((run_compressions submission hash .keygen sk).trans
      (congrArg traceBlocks (t.trace hash .keygen sk))).le.trans (c.keygen hash sk)
  signBlocks hash sk msg :=
    ((run_compressions submission hash .sign (sk, msg)).trans
      (congrArg traceBlocks (t.trace hash .sign (sk, msg)))).le.trans (c.sign hash sk msg)
  verifyBlocks hash input :=
    ((run_compressions submission hash .verify input).trans
      (congrArg traceBlocks (t.trace hash .verify input))).le.trans (c.verify hash input)
  verifyCycles := t.verifyCycles
  termination := t.termination

end ShrincsGolfCandidate.BigRung.Skeleton

#print axioms ShrincsGolfCandidate.BigRung.Skeleton.run_compressions
#print axioms ShrincsGolfCandidate.BigRung.Skeleton.machineFacts_of
