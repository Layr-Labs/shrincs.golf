import ShrincsGolfCandidate.Caps2833.Signer.ForestCanonicalDomain

set_option Elab.async false

section

noncomputable section
namespace ShrincsGolfCandidate.Caps2833.TreeCharges
open ShrincsGolf OracleComp OracleSpec Signer Logical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def bill (b : Bool) (q : Query) := if b then q.blocks else 1

def charge {α : Type} (b : Bool) (h : Hash) (p : OracleComp HashSpec α) : Nat :=
  OracleComp.construct (fun _ => 0) (fun q _ next => bill b q + next (h q)) p

@[simp] theorem charge_pure {α : Type} (b : Bool) (h : Hash) (x : α) : charge b h (pure x) = 0 := rfl
@[simp] theorem charge_ask (b : Bool) (h : Hash) (q : Query) : charge b h (ask q) = bill b q := by
  cases b <;> rfl

theorem charge_blocks {α : Type} (h : Hash) (p : OracleComp HashSpec α) : charge true h p = Signer.blocks h p := rfl

theorem charge_bind {α β : Type} (b : Bool) (h : Hash) (p : OracleComp HashSpec α) (f : α → OracleComp HashSpec β) :
  charge b h (p >>= f) = charge b h p + charge b h (f (evalWithAnswerFn h p)) := by
  induction p using OracleComp.inductionOn with
  | pure x => simp
  | query_bind q cont ih =>
    rw [bind_assoc,evalWithAnswerFn_bind]
    change bill b q+charge b h (cont (h q) >>= f) = (bill b q+charge b h (cont (h q)))+charge b h (f (evalWithAnswerFn h (cont (h q))))
    rw [ih,Nat.add_assoc]

def seq (f : Nat → Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,i => f i + seq f n (i+1)

theorem batch_charge {α : Type} (b : Bool) (h : Hash) (f : Nat → OracleComp HashSpec α) (cost : Nat → Nat)
  (hf : ∀ i, charge b h (f i) = cost i) (n i : Nat) : charge b h (batch f n i) = seq cost n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [batch,seq,charge_bind,hf,ih,charge_pure,Nat.add_zero]

theorem seq_one (n i : Nat) : seq (fun _=>1) n i = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [seq,ih]; omega

theorem chain (b : Bool) (h : Hash) (l tree lf c n j x : Nat) :
   charge b h (chainProgram l tree lf c n j x) = n := by
  induction n generalizing j x with
  | zero => rfl
  | succ n ih =>
    have hb : ∀ j x, bill b (chainQuery l lf tree c j x) = 1 := fun _ _ => by cases b <;> rfl
    simp only [chainProgram,charge_bind,charge_ask,hb,charge_pure,Nat.add_zero,ih]; omega

def leafCost (b : Bool) (r : Bool) (l lf : Nat) :=
  let p:=params (leafRoute r l lf) l
  seq p.cap p.len 0 + if b then 6 else 1

theorem leaf (b : Bool) (h : Hash) (seed : StartFn) (r : Bool) (l tree lf : Nat) :
  charge b h (leafProgram seed r l tree lf) = leafCost b r l lf := by
  have hb : ∀ es, bill b (leafQuery l lf tree es) = if b then 6 else 1 := fun _ => by cases b <;> rfl
  simp only [leafProgram,leafCost,charge_bind,charge_ask,hb,charge_pure,Nat.add_zero]
  rw [batch_charge _ _ _ _ (fun _ => chain ..)]

def rowCost (r : Bool) (l : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => rowCost r l d + rowWidth r l (d+1)

theorem rows (b : Bool) (h : Hash) (r : Bool) (l tree : Nat) (leaves : List LeafResult) (d : Nat) :
  charge b h (rowsProgram r l tree leaves d) = rowCost r l d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hb : ∀ a i x y, charge b h (ask (mergeQuery l a i tree x y)) = 1 := fun _ _ _ _ => by cases b <;> rfl
    simp only [rowsProgram,rowCost,charge_bind,charge_pure,Nat.add_zero,ih]
    rw [batch_charge _ _ _ (fun _=>1) (fun _ => hb ..),seq_one]

def treeCost (b : Bool) (r : Bool) (l : Nat) :=
  tapeLength r l + seq (leafCost b r l) (leafCount r l) 0 + rowCost r l (height r l)

theorem tree (b : Bool) (h : Hash) (sk : SecretKey) (r : Bool) (l treeIdx : Nat) (sel : Option Nat) :
  charge b h (treeProgram sk r l treeIdx sel) = treeCost b r l := by
  have hp : ∀ i, charge b h (ask (privateQuery sk 45 l treeIdx i)) = 1 := fun _ => by cases b <;> rfl
  cases sel <;> simp only [treeProgram,treeCost,charge_bind,charge_pure,Nat.add_zero,rows,
    batch_charge _ _ _ _ hp, seq_one, batch_charge _ _ _ _ (fun _ => leaf ..),Nat.add_assoc]

set_option maxHeartbeats 0 in
theorem top_cost : treeCost false false 3 = 393497 ∧ treeCost true false 3 = 395087 := by decide +kernel

theorem keygen_cost (h : Hash) (sk : SecretKey) :
  charge false h (treeProgram sk false 3 0 none) = 393497 ∧ Signer.blocks h (treeProgram sk false 3 0 none) = 395087 := by
  rw [←charge_blocks,tree,tree]; exact top_cost

#print axioms tree
#print axioms keygen_cost
end ShrincsGolfCandidate.Caps2833.TreeCharges
end
end

section
namespace ShrincsGolfCandidate.Caps2833.TreeCharges
open ShrincsGolf Logical Signer
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- Exact calls and blocks for the chronological layer computation, in physical execution order. -/
def totals (r : Bool) (l : Fin 4) : Nat × Nat :=
  if r then ![(845403,850523),(954455,959575),(571177,573737),(393497,395087)] l else ![(951383,956503),(951383,956503),(566569,569129),(393497,395087)] l

theorem exact_layers (r : Bool) (l : Fin 4) :
  treeCost false r l.val = (totals r l).1 ∧ treeCost true r l.val = (totals r l).2 := by
  cases r <;> fin_cases l <;> decide +kernel

theorem program_cost (h : Hash) (sk : SecretKey) (r : Bool) (l : Fin 4) (site : Nat) (sel : Option Nat) :
  charge false h (treeProgram sk r l.val site sel) = (totals r l).1 ∧
  Signer.blocks h (treeProgram sk r l.val site sel) = (totals r l).2 := by
  rw [← charge_blocks,tree,tree]; exact exact_layers r l
#print axioms program_cost
end ShrincsGolfCandidate.Caps2833.TreeCharges
end
