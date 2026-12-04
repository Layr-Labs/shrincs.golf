import ShrincsGolfCandidate.Sparse2928.Proof.SparseQueryCost

namespace ShrincsGolfCandidate.Sparse2928.KeygenCost
open ShrincsGolf OracleComp V3.Requests PublicVerify PublicKeygen QueryCost

/-- Select compression blocks or raw hash queries without requiring consistent replies. -/
def weight (blocks : Bool) (q : Query) := if blocks then q.blocks else 1
set_option maxHeartbeats 500000
set_option maxRecDepth 10000
attribute [local irreducible] Exact Cap All

def leafRate (blocks : Bool) := if blocks then 6 else 1

theorem packet {b : Bool} (q : Query) (c : Nat) (eq : weight b q=c) :
    Exact (weight b) (V3.Spec.queryH q) c := eq ▸ exact_query (weight b) q

theorem walk_cost (b : Bool) (kind layer index digit : Nat) (a : BitVec 64)
    (start : Nat) (x : Node129) (n : Nat) : Exact (weight b) (walk kind layer index digit a start x n) n := by
  induction n generalizing start x with
  | zero => exact exact_pure _ _
  | succ n ih =>
    rw [walk,show n+1=1+n by omega]
    apply exact_bind (packet _ 1 (by cases b <;> rfl))
    intro y;exact ih _ _

theorem tip_cost (b : Bool) (sk : SecretKey) (i : Nat) (j : Fin 20) : Exact (weight b) (tip sk i j) 71 :=
  exact_bind (packet _ 1 (by cases b <;> rfl)) fun _ => walk_cost _ _ _ _ _ _ _ _ _

theorem leaf_cost (b : Bool) (sk : SecretKey) (i : Nat) :
    Exact (weight b) (leaf sk i) (20*71+leafRate b) := by
  unfold leaf
  have ends : Exact (weight b) (gather 20 (tip sk i)) (∑ _j : Fin 20,71) :=exact_gather (weight b) 20 (tip sk i) (fun _ => 71) (tip_cost b sk i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at ends
  simpa only [Nat.add_zero] using exact_bind ends fun roots =>
    exact_bind (packet (Frames.leafRequest 3 i 0 roots) (leafRate b) (by cases b <;> rfl)) fun y =>
      exact_pure (weight b) (loNode y)

theorem reduce_cost (b : Bool) (n level : Nat) (row : Fin (2^n)→Node) :
    Exact (weight b) (reduce level n row) (2^n-1) := by
  induction n generalizing level with
  | zero => exact exact_pure (weight b) _
  | succ n ih =>
    have sum : 2^(n+1)-1=(∑ _j : Fin (2^n), 1)+(2^n-1) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_one,pow_succ]
      have := Nat.two_pow_pos n
      omega
    unfold reduce
    rw [sum]
    apply exact_bind
    · apply exact_gather;intro j
      apply exact_bind (m:=0) (n:=1)
      · exact packet _ 1 (by cases b <;> rfl)
      · exact fun _ => exact_pure _ _
    · intro next;exact ih _ _

theorem constant_gather {α : Type} (b : Bool) {n : Nat} (r : Nat) (f : Fin n → M α)
    (each : ∀ j,Exact (weight b) (f j) r) : Exact (weight b) (gather n f) (n*r) := by
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
    exact_gather (weight b) n f (fun _ => r) each

attribute [local irreducible] leaf gather reduce

theorem keygen_cost (b : Bool) (sk : SecretKey) :
    Exact (weight b) (keygen sk) (256*(20*71+leafRate b)+255) := by
  unfold keygen
  have leaves := constant_gather b (n:=256) (20*71+leafRate b) (fun j => leaf sk j.val) (fun j => leaf_cost b sk j.val)
  simpa only [Nat.add_zero,show 2^8-1=255 by decide] using exact_bind leaves fun row =>
    exact_bind (reduce_cost b 8 0 row) fun z => exact_pure (weight b) (V3.Spec.packNode16 z)

theorem compressions (sk : SecretKey) : Exact (weight true) (keygen sk) 365311 := by
  rw [show 365311=256*(20*71+leafRate true)+255 by decide]
  exact keygen_cost true sk

theorem calls (sk : SecretKey) : Exact (weight false) (keygen sk) 364031 := by
  rw [show 364031=256*(20*71+leafRate false)+255 by decide]
  exact keygen_cost false sk

end ShrincsGolfCandidate.Sparse2928.KeygenCost
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenCost.compressions
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenCost.calls
