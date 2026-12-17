import ShrincsGolfCandidate.Match.SparseCorrect

/-! # Active traces and sparse checkpoints open the same chains. -/

namespace ShrincsGolfCandidate.S2769.Corr

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Fold (foldA)
open ShrincsGolfCandidate.S2795.Red (eval_seqM_range getD_map_range)

variable (h : Hash)

/-- Trace positions are absolute chain values, including the start and the end. -/
theorem eval_trace {run : Sparse.Run} (hr : Sparse.Chain run) (save : Bool) (n st : Nat) (x : Node) :
    evalWithAnswerFn h (traceM run save n st x) =
      (evalWithAnswerFn h (run st n x),
       if save then (List.range (n + 1)).map fun i => evalWithAnswerFn h (run st i x) else []) := by
  induction n generalizing st x with
  | zero =>
    simp [traceM, hr.zero, List.range_succ]
  | succ n ih =>
    have step (i : Nat) : evalWithAnswerFn h (run st (i + 1) x) =
        evalWithAnswerFn h (run (st + 1) i (evalWithAnswerFn h (run st 1 x))) := by
      rw [Nat.add_comm i, hr.add, evalWithAnswerFn_bind]
    rw [traceM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, ih, evalWithAnswerFn_pure,
      step n, List.range_succ_eq_map (n := n + 1), List.map_cons, hr.zero, evalWithAnswerFn_pure, List.map_map]
    cases save
    · rfl
    · simp only [if_true, Prod.mk.injEq, true_and, List.cons.injEq, Function.comp_def]
      exact List.map_congr_left fun j _ => (step j).symm

def leafEnds (seed : BitVec 128) (l tree lf : Nat) : List Node :=
  (List.range 3).map fun j => cval h seed l tree lf (foldA l + j) (htW l - 1)

def activeAt (seed : BitVec 128) (l tree lf : Nat) : Active :=
  (List.range (htL l)).map fun c => (List.range (htW l - 1 + 1)).map (cval h seed l tree lf c)

/-- Endpoint computation is independent of the save flag. -/
theorem eval_leaf (seed : BitVec 128) (l tree lf : Nat) (save : Bool) :
    evalWithAnswerFn h (htLeafM l tree lf (coef h seed l tree (lf / 12)) save) =
    (leafEnds h seed l tree lf, if save then activeAt h seed l tree lf else []) := by
  let f := fun c => (cval h seed l tree lf c (htW l - 1),
    if save then (List.range (htW l - 1 + 1)).map (cval h seed l tree lf c) else [])
  let x := fun c => startOf (coef h seed l tree (lf / 12)) lf c
  have lo : ((List.range (foldA l)).map fun c => evalWithAnswerFn h
      (traceM (htChainM l tree lf c) save (htW l - 1) 0 (x c))) =
      (List.range (foldA l)).map f := by
    refine List.map_congr_left fun c hc => ?_
    rw [eval_trace h (Sparse.lowChain l tree lf c)]
    have he : cval h seed l tree lf c = lowV h seed l tree lf c := by
      funext i; rw [cval, if_pos (List.mem_range.mp hc)]
    unfold f
    rw [he]
    rfl
  have es : ((List.range (foldA l)).map f).map Prod.fst = lowEs h seed l tree lf := by
    rw [List.map_map]; exact lowEs_eq h seed l tree lf
  have hi : ((List.range 3).map fun i => evalWithAnswerFn h
      (traceM (Scheme.Fold.foldChainM l tree lf (foldA l + i) (lowEs h seed l tree lf))
        save (htW l - 1) 0 (x (foldA l + i)))) = (List.range 3).map fun i => f (foldA l + i) := by
    refine List.map_congr_left fun i _ => ?_
    rw [eval_trace h (Sparse.highChain l tree lf (foldA l + i) (lowEs h seed l tree lf))]
    have he : cval h seed l tree lf (foldA l + i) = fun j => evalWithAnswerFn h
        (Scheme.Fold.foldChainM l tree lf (foldA l + i) (lowEs h seed l tree lf) 0 j
          (x (foldA l + i))) := by
      funext j; rw [cval, if_neg (by omega)]
    unfold f
    rw [he]
  rw [htLeafM, evalWithAnswerFn_bind, eval_seqM_range, lo, es, evalWithAnswerFn_bind,
    eval_seq7, hi, evalWithAnswerFn_pure]
  refine Prod.ext (by rw [List.map_map]; rfl) ?_
  cases save
  · rfl
  · simp only [if_true, activeAt, ← foldA_seven l, List.range_add, List.map_append,
      List.map_map, Function.comp_def, f]

theorem active_open (seed : BitVec 128) (l tree lf : Nat) (ds : List Nat) :
    ((List.range (htL l)).map fun c =>
      ((activeAt h seed l tree lf).getD c []).getD (htW l - 1 - ds.getD c 0) 0) =
      opened h seed l tree ds lf := by
  refine List.map_congr_left fun c hc => ?_
  rw [activeAt, getD_map_range _ _ (List.mem_range.mp hc), getD_map_range _ _ (by omega)]

def nodesL (seed : BitVec 128) (l tree : Nat) : List (List Node) :=
  (List.range (htN l)).map (leafEnds h seed l tree)

/-- Exactly one leaf contributes a trace on an active run. -/
theorem eval_leaves (seed : BitVec 128) {l : Nat} (hl : l < 4) (tree : Nat) (a : Option Nat)
    (ha : ∀ i, a = some i → i < htN l) :
    evalWithAnswerFn h (htLeavesM seed l tree a) =
      (nodesL h seed l tree, (a.map (activeAt h seed l tree)).getD []) := by
  let out := fun lf => (leafEnds h seed l tree lf,
    if a == some lf then activeAt h seed l tree lf else [])
  have rows : ((List.range (nGrps l)).map fun g => evalWithAnswerFn h (do
      let co ← coefsM seed l tree g
      S2795.Scheme.seqM (fun j => htLeafM l tree (12 * g + j) co (a == some (12 * g + j)))
        (grpLeaves l g) 0)).flatten = (List.range (htN l)).map out := by
    rw [← groups_flatten l hl, List.map_flatten, List.map_map]
    refine congrArg List.flatten (List.map_congr_left fun g _ => ?_)
    simp only [Function.comp_apply, evalWithAnswerFn_bind, eval_seqM_range, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have eg : (12 * g + j) / 12 = g := by
      have := List.mem_range.mp hj; unfold grpLeaves at this; omega
    have e := eval_leaf h seed l tree (12 * g + j) (a == some (12 * g + j))
    rw [eg] at e
    exact e
  rw [htLeavesM, evalWithAnswerFn_bind, eval_seqM_range, evalWithAnswerFn_pure, rows]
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

end ShrincsGolfCandidate.S2769.Corr
