-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.SparseCorrect

/-! # Active traces and stride-one saves open the same chains. -/

namespace ShrincsGolfCandidate.S2769.Corr

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Fold (row)
open ShrincsGolfCandidate.S2795.Red (eval_seqM_range getD_map_range)

variable (h : Hash)

def nodesL (seed : BitVec 128) (l tree : Nat) : List (List Node) :=
  (List.range (htN l)).map (leafEnds h seed l tree)

/-- Exactly one leaf contributes a trace on an active run. -/
theorem eval_leaves (seed : BitVec 128) {l : Nat} (hl : l < 4) (tree : Nat) (a : Option Nat)
    (ha : ∀ i, a = some i → i < htN l) :
    evalWithAnswerFn h (htLeavesM seed l tree a) =
      (nodesL h seed l tree, (a.map (activeAt h seed l tree)).getD []) := by
  let out := fun lf => (leafEnds h seed l tree lf,
    if a == some lf then activeAt h seed l tree lf else [])
  have rows : ((List.range (htN l)).map fun lf =>
      evalWithAnswerFn h (htLeafM l tree lf (evalWithAnswerFn h (coefsM seed l tree)) (a == some lf))) =
      (List.range (htN l)).map out := List.map_congr_left fun i _ => eval_leaf h seed l tree i _
  rw [htLeavesM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, eval_seqM_range, evalWithAnswerFn_pure, rows]
  refine Prod.ext List.map_map ?_
  change ((List.range (htN l)).map out).flatMap Prod.snd = _
  rw [List.flatMap_map]
  cases a with
  | none => exact List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
  | some i =>
    have hi := ha i rfl
    have split : List.range (htN l) = List.range i ++ [i] ++ List.range' (i+1) (htN l - (i+1)) := by
      rw [← List.range_succ, List.range_eq_range' (n := i.succ), show i + 1 = 0 + i.succ by omega, List.range'_append_1]
      rw [Nat.zero_add, Nat.add_sub_of_le hi, List.range_eq_range']
    have empty (xs : List Nat) (hx : i ∉ xs) : xs.flatMap (fun x => (out x).2) = [] := by
      refine List.flatMap_eq_nil_iff.mpr fun j hj => ?_
      have ne : i ≠ j := by rintro rfl; contradiction
      simp [out, ne]
    rw [split, List.flatMap_append, List.flatMap_append, empty _ (by simp),
      empty (List.range' (i+1) (htN l - (i+1))) (by simp [List.mem_range']; omega)]
    simp [out]

theorem eval_tree (seed : BitVec 128) {l : Nat} (hl : l < 4) (tree : Nat) :
    evalWithAnswerFn h (htTreeM seed l tree) =
      ⟨evalWithAnswerFn h (searchM (htCtx l tree (nodesL h seed l tree)) (htShape l) (htHeight l))⟩ := by
  rw [htTreeM, evalWithAnswerFn_bind, eval_leaves h seed hl tree none (by simp),
    evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem eval_openLayer (seed : BitVec 128) (p : HTPos) (l : Nat) (w : Selected) (ds : List Nat) :
    (openLayer p l w (activeAt h seed l (htTree l p.nat) (p.leafAt l)) ds).chains =
      opened h seed l (htTree l p.nat) ds (p.leafAt l) := active_open h seed l _ _ ds

theorem eval_signTopM (seed : BitVec 128) (pair : VT × VT)
    (p : HTPos) (hlf : p.leafAt 3 < htN 3) (ds : List Nat) :
    evalWithAnswerFn h (signTopM seed ⟨pair, cache3 h seed⟩ p ds) =
    let path := authPath 3 (p.leafAt 3) pair
    (⟨0, path.2, opened h seed 3 0 ds (p.leafAt 3), path.1, (0, 0)⟩ : LayerOut) := by
  rw [signTopM, evalWithAnswerFn_bind, eval_openM h seed _ hlf, evalWithAnswerFn_pure]

private theorem run_congr (r : S54F.Row) (a : S54F.Address) (d : S54F.Digits)
    {x y : S54F.Sends} (n : Nat) (hx : ∀ i < n, x i = y i) :
    r.runM a d x n = r.runM a d y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [S54F.Row.runM, S54F.Row.runM, ih (fun i hi => hx i (by omega)), hx n (by omega)]

/-- Applying the fold to a cached opening yields the generated leaf, even
when some digits are zero and the cache directly supplies the endpoints. -/
theorem fold_opened (seed : BitVec 128) {l : Nat} (hl : l < 4) (tree lf n : Nat)
    (hn : n < mNonce l) {ds : List Nat} (hv : WotsOK l ds) (hs : skipOK l ds = true)
    {x : Nat → Node} (hx : ∀ i < htL l, x i = (opened h seed l tree ds lf).getD i 0) :
    evalWithAnswerFn h (Scheme.Fold.foldLeafM l tree lf n ds x) =
    evalWithAnswerFn h ((row l).leafM (Scheme.Fold.address tree lf) n (cval h seed l tree lf)) := by
  let r := row l
  let a := Scheme.Fold.address tree lf
  let d := fun c => ds.getD c 0
  let z := startOf l (coef h seed l tree) lf
  rw [skipOK, decide_eq_true_eq] at hs
  have hd : r.Admissible d := ⟨hv.2, hs⟩
  have hn' : n < mNonce r.layer := by rw [show r.layer.val = l from (row_shape hl).2.2]; exact hn
  have e := (S54F.Row.honest hd a n h z hn').2
  rw [S54F.Row.verifyM, if_pos (And.intro hn' hd), evalWithAnswerFn_bind, evalWithAnswerFn_pure,
    Option.some.injEq] at e
  have eq : r.foldM a n d x = r.foldM a n d (r.reveal (cval h seed l tree lf) d) := by
    unfold S54F.Row.foldM
    refine congrArg (fun m => m >>= fun v => r.leafM a n v) (run_congr r a d _ ?_)
    intro i hi
    have hc : i < htL l := hi.trans_eq (row_shape hl).1
    rw [hx i hc, opened, getD_map_range _ _ hc, S54F.Row.reveal, S54F.Row.start, S54F.Row.top,
      show r.width = htWidth l from (row_shape hl).2.1]
  change evalWithAnswerFn h (r.foldM a n d x) = _
  rw [eq]
  simp only [S54F.Row.keygenM, S54F.Row.generateM, evalWithAnswerFn_bind, evalWithAnswerFn_pure] at e
  exact e

end ShrincsGolfCandidate.S2769.Corr
