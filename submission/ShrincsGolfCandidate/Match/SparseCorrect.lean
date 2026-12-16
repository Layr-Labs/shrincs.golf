-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.SparseProof
import ShrincsGolfCandidate.S2795.RedCircuitEval

import ShrincsGolfCandidate.S54F.Correct

/-! # Stride-one cache and three-tier openings. -/

namespace ShrincsGolfCandidate.S2769.Corr

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Red (eval_seqM_range getD_map_range)
open ShrincsGolfCandidate.S2769.Fold (row)

variable (h : Hash)

open ShrincsGolfCandidate.S2795.Scheme (seqM)

theorem eval_seq7 {α : Type} (f : Nat → OracleComp HashSpec α) (n a : Nat) : evalWithAnswerFn h (seqM f n a) = (List.range n).map fun j => evalWithAnswerFn h (f (a + j)) := by
  rw [S2795.Scheme.eval_seqM, List.range'_eq_map_range, List.map_map]; rfl

def coef (seed : BitVec 128) (l tree : Nat) : List Nat := evalWithAnswerFn h (coefsM seed l tree)

def cval (seed : BitVec 128) (l tree lf : Nat) : S54F.Table :=
  let r := row l
  evalWithAnswerFn h (r.runM (Scheme.Fold.address tree lf) r.top
    (startOf l (coef h seed l tree) lf) r.size)

def leafEnds (seed : BitVec 128) (l tree lf : Nat) : List Node :=
  (row l).roots (cval h seed l tree lf)
def opened (seed : BitVec 128) (l tree : Nat) (ds : List Nat) (lf : Nat) : List Node :=
  (List.range (htL l)).map fun c => cval h seed l tree lf c (htWidth l c - 1 - ds.getD c 0)
def activeAt (seed : BitVec 128) (l tree lf : Nat) : Active :=
  saved l (cval h seed l tree lf)
def slots3 (seed : BitVec 128) (lf : Nat) := activeAt h seed 3 0 lf
def cache3 (seed : BitVec 128) : Sparse.Cache := (List.range (htN 3)).map (slots3 h seed)

theorem row_shape {l : Nat} (hl : l < 4) :
    (row l).size = htL l ∧ (row l).width = htWidth l ∧ (row l).layer.val = l := by
  interval_cases l <;> exact ⟨rfl,rfl,rfl⟩

theorem active_open (seed : BitVec 128) (l tree lf : Nat) (ds : List Nat) :
    ((List.range (htL l)).map fun c =>
      ((activeAt h seed l tree lf).getD c []).getD (htWidth l c - 1 - ds.getD c 0) 0) =
      opened h seed l tree ds lf := by
  refine List.map_congr_left fun c hc => ?_
  have hw : 0 < htWidth l c := by unfold htWidth; split <;> unfold htW <;> split <;> decide
  rw [activeAt, saved, getD_map_range _ _ (List.mem_range.mp hc), getD_map_range _ _ (by omega)]

theorem eval_openM (seed : BitVec 128) (lf : Nat) (hlf : lf < htN 3) (ds : List Nat) :
    evalWithAnswerFn h (Sparse.openM lf ((cache3 h seed).getD lf []) ds) = opened h seed 3 0 ds lf := by
  rw [cache3, getD_map_range _ _ hlf, Sparse.openM, evalWithAnswerFn_pure]
  exact active_open h seed 3 0 lf ds

theorem eval_leaf (seed : BitVec 128) (l tree lf : Nat) (save : Bool) :
    evalWithAnswerFn h (htLeafM l tree lf (coef h seed l tree) save) =
    (leafEnds h seed l tree lf, if save then activeAt h seed l tree lf else []) := by
  simp only [htLeafM, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  rfl

theorem eval_leaf_slots (seed : BitVec 128) (lf : Nat) :
    (evalWithAnswerFn h (Sparse.leafM lf (coef h seed 3 0))).2 = slots3 h seed lf := by
  rw [Sparse.leafM, eval_leaf]; rfl

theorem eval_cache3 (seed : BitVec 128) :
    (evalWithAnswerFn h (Sparse.leavesM seed)).map Prod.snd = cache3 h seed := by
  rw [Sparse.leavesM, evalWithAnswerFn_bind, eval_seqM_range, List.map_map, cache3]
  exact List.map_congr_left fun i _ => eval_leaf_slots h seed i

private theorem split_tree {α β : Type} (x : OracleComp HashSpec (α × β))
    (y : OracleComp HashSpec α) (z : β)
    (e : Prod.fst <$> x = y) (f : (evalWithAnswerFn h x).2 = z) :
    evalWithAnswerFn h x = (evalWithAnswerFn h y, z) := by
  rw [← e, evalWithAnswerFn_map, ← f]

theorem eval_sparse_tree (seed : BitVec 128) :
    evalWithAnswerFn h (Sparse.treeM searchM seed) =
      (evalWithAnswerFn h (htTreeM seed 3 0), cache3 h seed) := by
  refine split_tree h (Sparse.treeM searchM seed) _ _ (Sparse.erase_tree seed) ?_
  rw [Sparse.treeM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  dsimp only
  exact eval_cache3 h seed

end ShrincsGolfCandidate.S2769.Corr
