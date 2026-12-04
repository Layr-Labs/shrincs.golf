import ShrincsGolfCandidate.Sparse2928.Proof.SparsePublicKeygen

namespace ShrincsGolfCandidate.Sparse2928.QueryCost
open ShrincsGolf OracleComp PublicVerify

/-- A postcondition on every possible sequence of replies, including inconsistent repeated replies. -/
def All {α : Type} (weight : Query → Nat) (p : M α) (post : α → Nat → Prop) : Prop :=
  OracleComp.construct (fun x k => k x 0)
    (fun q _ next k => ∀ a, next a (fun x n => k x (weight q+n))) p post

theorem mono {α : Type} (w : Query→Nat) (p : M α) {A B : α→Nat→Prop}
    (h : All w p A) (le : ∀ x n, A x n→B x n) : All w p B := by
  induction p using OracleComp.inductionOn generalizing A B with
  | pure x => exact le x 0 h
  | query_bind q f ih => exact fun a => ih a (h a) fun x n ha => le x (w q+n) ha

theorem bind_iff {α β : Type} (w : Query→Nat) (p : M α) (f : α→M β) (A : β→Nat→Prop) :
    All w (p >>= f) A ↔ All w p (fun x n => All w (f x) (fun y m => A y (n+m))) := by
  induction p using OracleComp.inductionOn generalizing A with
  | pure x => simp only [pure_bind];change _ ↔ All w (f x) (fun y m => A y (0+m));simp
  | query_bind q g ih =>
    rw [bind_assoc]
    change (∀ a,All w (g a >>= f) (fun y m => A y (w q+m))) ↔
      ∀ a,All w (g a) (fun x n => All w (f x) (fun y m => A y ((w q+n)+m)))
    simp only [ih,Nat.add_assoc]

def Exact {α : Type} (w : Query→Nat) (p : M α) (n : Nat) := All w p (fun _ k => k=n)
def Cap {α : Type} (w : Query→Nat) (p : M α) (n : Nat) := All w p (fun _ k => k≤n)

theorem exact_pure {α : Type} (w : Query→Nat) (x : α) : Exact w (pure x) 0 := rfl

theorem exact_query (w : Query→Nat) (q : Query) : Exact w (V3.Spec.queryH q) (w q) := by
  intro v; change w q+0=w q; rfl

theorem exact_bind {α β : Type} {w : Query→Nat} {p : M α} {n m : Nat} {f : α→M β}
    (hp : Exact w p n) (hf : ∀ x,Exact w (f x) m) : Exact w (p >>= f) (n+m) := by
  apply (bind_iff _ _ _ _).mpr
  apply mono w p hp
  intro x k hk
  exact mono w (f x) (hf x) fun _ j hj => congrArg₂ Nat.add hk hj

theorem cap_of_exact {α : Type} {w : Query→Nat} {p : M α} {n : Nat} (hp : Exact w p n) : Cap w p n :=
  mono w p hp fun _ _ eq => Nat.le_of_eq eq

theorem raise {α : Type} {w : Query→Nat} {p : M α} {n m : Nat} (hp : Cap w p n) (hle : n≤m) : Cap w p m :=
  mono w p hp fun _ _ h => Nat.le_trans h hle

theorem cap_bind {α β : Type} {w : Query→Nat} {p : M α} {n m : Nat} {f : α→M β}
    (hp : Cap w p n) (hf : ∀ x,Cap w (f x) m) : Cap w (p >>= f) (n+m) := by
  apply (bind_iff _ _ _ _).mpr
  apply mono w p hp
  intro x k hk
  exact mono w (f x) (hf x) fun _ j hj => Nat.add_le_add hk hj

theorem exact_gather {α : Type} (w : Query→Nat) (n : Nat) (f : Fin n→M α) (rate : Fin n→Nat)
    (each : ∀ i,Exact w (f i) (rate i)) : Exact w (gather n f) (∑ i, rate i) := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty,Finset.sum_empty]; exact exact_pure _ _
  | succ n ih =>
    rw [gather,Fin.sum_univ_succ]
    simpa only [Nat.add_zero] using
      exact_bind (each 0) fun x =>
        exact_bind (ih (fun i => f i.succ) (fun i => rate i.succ) (fun i => each i.succ))
          fun xs => exact_pure w (Fin.cases (motive:=fun _ => α) x xs)

theorem exact_fold {α β : Type} (w : Query→Nat) (f : α→β→M α) (rate : β→Nat)
    (each : ∀ x i,Exact w (f x i) (rate i)) (xs : List β) (init : α) :
    Exact w (xs.foldlM f init) ((xs.map rate).sum) := by
  induction xs generalizing init with
  | nil => exact exact_pure w init
  | cons x xs ih => exact exact_bind (each init x) fun y => ih y

theorem cap_fold {α β : Type} (w : Query→Nat) (f : α→β→M α) (rate : β→Nat)
    (each : ∀ x i,Cap w (f x i) (rate i)) (xs : List β) (init : α) :
    Cap w (xs.foldlM f init) ((xs.map rate).sum) := by
  induction xs generalizing init with
  | nil => exact cap_of_exact (exact_pure w init)
  | cons x xs ih => exact cap_bind (each init x) fun y => ih y

end ShrincsGolfCandidate.Sparse2928.QueryCost
