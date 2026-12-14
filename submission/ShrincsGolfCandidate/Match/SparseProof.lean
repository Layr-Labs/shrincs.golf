import ShrincsGolfCandidate.Match.SkelScheme

/-! # Checkpointing the top tree. Erasure preserves the entire oracle computation. -/

namespace ShrincsGolfCandidate.S2769.Scheme.Sparse

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (seqM compBlocks compBlocks_pure compBlocks_hQuery compBlocks_bind compBlocks_seqM eval_seqM)
open ShrincsGolfCandidate.S2769.Fold (foldA)

theorem cost_run (h : Hash) (lf c : Nat) (es : List Node) :
    ∀ n st x, compBlocks h ((if c < foldA 3 then htChainM 3 0 lf c else Fold.foldChainM 3 0 lf c es) st n x) = n := by
  intro n
  induction n with
  | zero => intro st x; split <;> rfl
  | succ n ih =>
    intro st x
    by_cases hc : c < foldA 3 <;> simp only [hc, if_true, if_false] at ih ⊢
    · rw [htChainM, compBlocks_bind, compBlocks_hQuery, ih]
      exact Nat.add_comm 1 n
    · rw [Fold.foldChainM, compBlocks_bind, compBlocks_hQuery, ih]
      exact Nat.add_comm 1 n

theorem cost_openM (h : Hash) (lf : Nat) (s : Slots) (ds : List Nat) :
    compBlocks h (openM lf s ds) ≤ 154 := by
  rw [openM, compBlocks_seqM]
  refine (Finset.sum_le_sum (g := fun _ => 7) fun c _ => ?_).trans ?_
  · rw [resumeM, cost_run]
    omega
  · rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    decide

theorem cost_signTopM (h : Hash) (seed : BitVec 128) (t3 : Top) (p : HTPos) (ds : List Nat) :
    compBlocks h (signTopM seed t3 p ds) ≤ 154 := by
  rw [signTopM, compBlocks_bind, compBlocks_pure, Nat.add_zero]
  exact cost_openM ..

/-- A chain can be split at an arbitrary step, including step zero. -/
structure Chain (run : Run) : Prop where
  zero : ∀ st x, run st 0 x = pure x
  add : ∀ a b st x, run st (a + b) x = run st a x >>= fun y => run (st + a) b y

theorem lowChain (l tree lf c : Nat) : Chain (htChainM l tree lf c) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro a
  induction a with
  | zero => intro b st x; simp [htChainM]
  | succ a ih =>
    intro b st x
    rw [Nat.succ_add]
    simp only [htChainM, bind_assoc]
    refine bind_congr fun ans => ?_
    rw [ih, show st + 1 + a = st + (a + 1) by omega]

theorem highChain (l tree lf c : Nat) (es : List Node) : Chain (Fold.foldChainM l tree lf c es) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro a
  induction a with
  | zero => intro b st x; simp [Fold.foldChainM]
  | succ a ih =>
    intro b st x
    rw [Nat.succ_add]
    simp only [Fold.foldChainM, bind_assoc]
    refine bind_congr fun ans => ?_
    rw [ih, show st + 1 + a = st + (a + 1) by omega]

theorem low (lf c : Nat) : Chain (htChainM 3 0 lf c) := lowChain 3 0 lf c
theorem high (lf c : Nat) (es : List Node) : Chain (Fold.foldChainM 3 0 lf c es) :=
  highChain 3 0 lf c es

variable {α β : Type}

/-- Forgetting auxiliary data commutes with any continuation. -/
def Erases (a : OracleComp HashSpec α) (f : α → β) (b : OracleComp HashSpec β) : Prop :=
  ∀ {δ : Type} (k : β → OracleComp HashSpec δ), (b >>= k) = (a >>= fun x => k (f x))

theorem Erases.seq {a : Nat → OracleComp HashSpec α} {b : Nat → OracleComp HashSpec β} {f : α → β}
    (e : ∀ i, Erases (a i) f (b i)) (n i : Nat) : Erases (seqM a n i) (List.map f) (seqM b n i) := by
  induction n generalizing i with
  | zero => intro δ k; simp [seqM]
  | succ n ih =>
    intro δ k
    rw [seqM, seqM, bind_assoc, bind_assoc, e i]
    refine bind_congr fun x => ?_
    rw [bind_assoc, bind_assoc, ih (i + 1)]
    simp only [pure_bind, List.map_cons]

theorem trace_false {run : Run} (hr : Chain run) (n st : Nat) (x : Node) :
    traceM run false n st x = (run st n x >>= fun y => pure (y, [])) := by
  induction n generalizing st x with
  | zero => rw [traceM, hr.zero, pure_bind]; rfl
  | succ n ih =>
    have step := hr.add 1 n st x
    rw [Nat.one_add] at step
    rw [traceM, step, bind_assoc]
    refine bind_congr fun y => ?_
    rw [ih, bind_assoc]
    simp only [pure_bind, Bool.false_eq_true, if_false]

theorem erase_save {run : Run} (hr : Chain run) (x : Node) :
    Erases (saveM run x) (fun p => (p.1, [])) (traceM run false (htW 3 - 1) 0 x) := by
  intro δ k
  rw [trace_false hr]
  simp only [pure_bind, saveM, bind_assoc]
  have e : htW 3 - 1 = 8 + (8 + (8 + (8 + (8 + 2)))) := rfl
  rw [e, hr.add 8, bind_assoc]
  refine bind_congr fun a => ?_
  rw [hr.add 8, bind_assoc]
  refine bind_congr fun b => ?_
  rw [hr.add 8, bind_assoc]
  refine bind_congr fun c => ?_
  rw [hr.add 8, bind_assoc]
  refine bind_congr fun d => ?_
  rw [hr.add 8, bind_assoc]

theorem erase_leaf (lf : Nat) (co : List Nat) :
    Erases (leafM lf co) (fun p => (p.1, [])) (htLeafM 3 0 lf co false) := by
  intro δ k
  unfold leafM htLeafM
  rw [bind_assoc, bind_assoc, Erases.seq (fun c => erase_save (low lf c) (startOf co lf c))]
  refine bind_congr fun cs => ?_
  simp only [List.map_map, Function.comp_def]
  rw [bind_assoc, bind_assoc, Erases.seq (fun c => erase_save (high lf c (cs.map Prod.fst)) (startOf co lf c))]
  refine bind_congr fun ts => ?_
  simp only [List.map_map, List.map_append, Function.comp_def, pure_bind, Bool.false_eq_true, if_false]

theorem erase_leaves (seed : BitVec 128) :
    Erases (leavesM seed) (fun ps => (ps.map Prod.fst, [])) (htLeavesM seed 3 0 none) := by
  intro δ k
  have eg : ∀ g, Erases (do
      let co ← coefsM seed 3 0 g
      seqM (fun j => leafM (12 * g + j) co) (grpLeaves 3 g) 0)
      (List.map (fun p => (p.1, []))) (do
      let co ← coefsM seed 3 0 g
      seqM (fun j => htLeafM 3 0 (12 * g + j) co (none == some (12 * g + j))) (grpLeaves 3 g) 0) := by
    intro g δ' k'
    rw [bind_assoc, bind_assoc]
    exact bind_congr fun co => Erases.seq (fun j => erase_leaf (12 * g + j) co) _ _ _
  rw [leavesM, htLeavesM, bind_assoc, bind_assoc, Erases.seq eg]
  have flat (xs : List (List (List Node × Slots))) :
      (xs.map (List.map fun p => (p.1, ([] : Active)))).flatten =
      xs.flatten.map (fun p => (p.1, [])) := List.map_flatten.symm
  simp only [pure_bind, flat, List.map_map, List.flatMap_map, Function.comp_def]
  have empty (xs : List (List Node × Slots)) : xs.flatMap (fun _ => ([] : Active)) = [] :=
    List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
  simp only [empty]

theorem erase_tree (seed : BitVec 128) :
    Prod.fst <$> treeM searchM seed = htTreeM seed 3 0 := by
  rw [map_eq_bind_pure_comp, treeM, htTreeM, bind_assoc, erase_leaves seed]
  simp only [bind_assoc, pure_bind, Function.comp_def]

end ShrincsGolfCandidate.S2769.Scheme.Sparse
