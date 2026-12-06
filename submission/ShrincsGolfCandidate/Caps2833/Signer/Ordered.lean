import ShrincsGolfCandidate.Caps2833.Logical.Count

set_option Elab.async false

noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer
open ShrincsGolf OracleComp OracleSpec
set_option autoImplicit false

abbrev ask (q : Query) : OracleComp HashSpec (BitVec 256) := HashSpec.query q

@[simp] theorem eval_ask (h : Hash) (q : Query) : evalWithAnswerFn h (ask q) = h q := rfl

/-- Issue one computation per index, from the left endpoint upwards. -/
def batch {α : Type} (f : Nat → OracleComp HashSpec α) :
    Nat → Nat → OracleComp HashSpec (List α)
  | 0, _ => pure []
  | n+1, first => do
    let x ← f first
    let xs ← batch f n (first+1)
    pure (x :: xs)

theorem eval_batch {α : Type} (h : Hash) (f : Nat → OracleComp HashSpec α) (n i : Nat) :
    evalWithAnswerFn h (batch f n i) =
      List.ofFn (fun j : Fin n => evalWithAnswerFn h (f (i+j.val))) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ]
    simp only [batch, evalWithAnswerFn_bind, evalWithAnswerFn_pure, ih]
    simp [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

/-- Number of charged blocks in the actual ordered computation. -/
def blocks {α : Type} (h : Hash) (p : OracleComp HashSpec α) : Nat :=
  OracleComp.construct (fun _ => 0) (fun q _ next => q.blocks + next (h q)) p

@[simp] theorem blocks_pure {α : Type} (h : Hash) (a : α) : blocks h (pure a) = 0 := rfl
@[simp] theorem blocks_ask (h : Hash) (q : Query) : blocks h (ask q) = q.blocks := rfl

theorem blocks_bind {α β : Type} (h : Hash) (p : OracleComp HashSpec α)
    (f : α → OracleComp HashSpec β) : blocks h (p >>= f) = blocks h p + blocks h (f (evalWithAnswerFn h p)) := by
  induction p using OracleComp.inductionOn with
  | pure x => simp [blocks]
  | query_bind q cont ih =>
    rw [bind_assoc,evalWithAnswerFn_bind]
    change q.blocks + blocks h (cont (h q) >>= f) =
      (q.blocks + blocks h (cont (h q))) + blocks h (f (evalWithAnswerFn h (cont (h q))))
    rw [ih,Nat.add_assoc]

#print axioms eval_batch
#print axioms blocks_bind
end ShrincsGolfCandidate.Caps2833.Signer
