-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.SkelScheme

/-! # Checkpointing the top tree. Erasure preserves the entire oracle computation. -/

namespace ShrincsGolfCandidate.S2769.Scheme.Sparse

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (seqM compBlocks compBlocks_pure compBlocks_hQuery compBlocks_bind compBlocks_seqM eval_seqM)

theorem cost_openM (h : Hash) (lf : Nat) (s : Slots) (ds : List Nat) :
    compBlocks h (openM lf s ds) = 0 := rfl

theorem cost_signTopM (h : Hash) (seed : BitVec 128) (t3 : Top) (p : HTPos) (ds : List Nat) :
    compBlocks h (signTopM seed t3 p ds) = 0 := by
  rw [signTopM, compBlocks_bind, cost_openM, compBlocks_pure]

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

theorem erase_leaf (lf : Nat) (co : List Nat) :
    Erases (leafM lf co) (fun p => (p.1, [])) (htLeafM 3 0 lf co false) := by
  intro δ k
  simp only [leafM, htLeafM, bind_assoc, pure_bind, Bool.false_eq_true, if_false]

theorem erase_leaves (seed : BitVec 128) :
    Erases (leavesM seed) (fun ps => (ps.map Prod.fst, [])) (htLeavesM seed 3 0 none) := by
  intro δ k
  rw [leavesM, htLeavesM, bind_assoc, bind_assoc]
  refine bind_congr fun co => ?_
  rw [bind_assoc]
  have e (lf : Nat) : Erases (leafM lf co) (fun p => (p.1, []))
      (htLeafM 3 0 lf co (none == some lf)) := erase_leaf lf co
  rw [Erases.seq e]
  simp only [pure_bind, List.map_map, List.flatMap_map, Function.comp_def]
  have empty (xs : List (List Node × Slots)) : xs.flatMap (fun _ => ([] : Active)) = [] :=
    List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
  simp only [empty]

theorem erase_tree (seed : BitVec 128) :
    Prod.fst <$> treeM searchM seed = htTreeM seed 3 0 := by
  rw [map_eq_bind_pure_comp, treeM, htTreeM, bind_assoc, erase_leaves seed]
  simp only [bind_assoc, pure_bind, Function.comp_def]

end ShrincsGolfCandidate.S2769.Scheme.Sparse
