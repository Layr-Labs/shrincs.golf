import ShrincsGolfCandidate.Match.SparseProof
import ShrincsGolfCandidate.S2795.RedCircuitEval

/-! # The table produced by the top tree and the node returned at every height -/

namespace ShrincsGolfCandidate.S2769.Corr

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Red (eval_seqM_range getD_map_range)
open ShrincsGolfCandidate.S2769.Fold (foldA)

variable (h : Hash)

open ShrincsGolfCandidate.S2795.Scheme (seqM)

/-! ### Leaves -/

theorem hchain_add (l tree lf c : Nat) : ∀ a st b x, evalWithAnswerFn h (htChainM l tree lf c st (a + b) x) =
    evalWithAnswerFn h (htChainM l tree lf c (st + a) b (evalWithAnswerFn h (htChainM l tree lf c st a x)))
  | 0, st, b, x => by simp [htChainM]
  | a + 1, st, b, x => by
    rw [show a + 1 + b = (a + b) + 1 by omega, htChainM, htChainM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, hchain_add l tree lf c a (st + 1) b,
      show st + 1 + a = st + (a + 1) by omega]

theorem foldchain_add (l tree lf c : Nat) (es : List Node) : ∀ a st b x, evalWithAnswerFn h (Scheme.Fold.foldChainM l tree lf c es st (a + b) x) =
    evalWithAnswerFn h (Scheme.Fold.foldChainM l tree lf c es (st + a) b (evalWithAnswerFn h (Scheme.Fold.foldChainM l tree lf c es st a x)))
  | 0, st, b, x => by simp [Scheme.Fold.foldChainM]
  | a + 1, st, b, x => by
    rw [show a + 1 + b = (a + b) + 1 by omega, Scheme.Fold.foldChainM, Scheme.Fold.foldChainM, evalWithAnswerFn_bind, evalWithAnswerFn_bind,
      foldchain_add l tree lf c es a (st + 1) b, show st + 1 + a = st + (a + 1) by omega]

theorem foldA_seven : ∀ l, foldA l + 3 = htL l
  | 0 | 1 | 2 | _ + 3 => rfl

/-- The 3 absorbing chains, as a sequence that starts at `foldA l`. -/
theorem eval_seq7 {α : Type} (f : Nat → OracleComp HashSpec α) (n a : Nat) : evalWithAnswerFn h (seqM f n a) = (List.range n).map fun j => evalWithAnswerFn h (f (a + j)) := by
  rw [S2795.Scheme.eval_seqM, List.range'_eq_map_range, List.map_map]; rfl

def coef (seed : BitVec 128) (l tree g : Nat) : List Nat := evalWithAnswerFn h (coefsM seed l tree g)
/-- Ordinary chain `c` of leaf `lf` after `st` steps. -/
def lowV (seed : BitVec 128) (l tree lf c st : Nat) : Node := evalWithAnswerFn h (htChainM l tree lf c 0 st (startOf (coef h seed l tree (lf / 12)) lf c))
def lowEs (seed : BitVec 128) (l tree lf : Nat) : List Node := (List.range (foldA l)).map fun c => lowV h seed l tree lf c (htW l - 1)
/-- Chain `c` of leaf `lf` after `st` steps. -/
def cval (seed : BitVec 128) (l tree lf c st : Nat) : Node :=
  if c < foldA l then lowV h seed l tree lf c st
  else evalWithAnswerFn h (Scheme.Fold.foldChainM l tree lf c (lowEs h seed l tree lf) 0 st (startOf (coef h seed l tree (lf / 12)) lf c))
def opened (seed : BitVec 128) (l tree : Nat) (ds : List Nat) (lf : Nat) : List Node := (List.range (htL l)).map fun c => cval h seed l tree lf c (htW l - 1 - ds.getD c 0)

theorem low_end (seed : BitVec 128) (l tree lf c : Nat) {d : Nat} (hc : c < foldA l) (hd : d ≤ htW l - 1) :
    evalWithAnswerFn h (htChainM l tree lf c (htW l - 1 - d) d (cval h seed l tree lf c (htW l - 1 - d))) = cval h seed l tree lf c (htW l - 1) := by
  have e := hchain_add h l tree lf c (htW l - 1 - d) 0 d (startOf (coef h seed l tree (lf / 12)) lf c)
  rw [Nat.sub_add_cancel hd, Nat.zero_add] at e
  rw [cval, cval, if_pos hc, if_pos hc]
  exact e.symm
theorem high_end (seed : BitVec 128) (l tree lf c : Nat) {d : Nat} (hc : foldA l ≤ c) (hd : d ≤ htW l - 1) :
    evalWithAnswerFn h (Scheme.Fold.foldChainM l tree lf c (lowEs h seed l tree lf) (htW l - 1 - d) d (cval h seed l tree lf c (htW l - 1 - d))) =
      cval h seed l tree lf c (htW l - 1) := by
  have e := foldchain_add h l tree lf c (lowEs h seed l tree lf) (htW l - 1 - d) 0 d (startOf (coef h seed l tree (lf / 12)) lf c)
  rw [Nat.sub_add_cancel hd, Nat.zero_add] at e
  rw [cval, cval, if_neg (Nat.not_lt.2 hc), if_neg (Nat.not_lt.2 hc)]
  exact e.symm

theorem lowEs_eq (seed : BitVec 128) (l tree lf : Nat) : ((List.range (foldA l)).map fun c => cval h seed l tree lf c (htW l - 1)) = lowEs h seed l tree lf :=
  List.map_congr_left fun c hc => by rw [cval, if_pos (List.mem_range.1 hc)]

theorem groups_flatten : ∀ l < 4, ((List.range (nGrps l)).map fun g => (List.range (grpLeaves l g)).map fun j => 12 * g + j).flatten = List.range (htN l) := by
  decide +kernel

attribute [local irreducible] htChainM Scheme.Fold.foldChainM coefsM searchM htTreeM htShape startOf
  Sparse.treeM Sparse.leavesM Sparse.leafM Sparse.saveM Sparse.openM
  evalWithAnswerFn

def marks (f : Nat → Node) : List Node := [f 0, f 8, f 16, f 24, f 32, f 40, f 42]
def slots3 (seed : BitVec 128) (lf : Nat) : Sparse.Slots :=
  (List.range (htL 3)).map fun c => marks (cval h seed 3 0 lf c)
def cache3 (seed : BitVec 128) : Sparse.Cache := (List.range (htN 3)).map (slots3 h seed)

theorem eval_save {run : Sparse.Run} (hr : Sparse.Chain run) (x : Node) :
    evalWithAnswerFn h (Sparse.saveM run x) =
      (evalWithAnswerFn h (run 0 42 x), marks fun i => evalWithAnswerFn h (run 0 i x)) := by
  have step (i n : Nat) : evalWithAnswerFn h (run i n (evalWithAnswerFn h (run 0 i x))) =
      evalWithAnswerFn h (run 0 (i + n) x) := by
    rw [hr.add, evalWithAnswerFn_bind, Nat.zero_add]
  have z : evalWithAnswerFn h (run 0 0 x) = x := by rw [hr.zero, evalWithAnswerFn_pure]
  simp only [Sparse.saveM, evalWithAnswerFn_bind, evalWithAnswerFn_pure, marks, z]
  rw [step 8 8, step 16 8, step 24 8, step 32 8, step 40 2]

/-- The selected chain can be ordinary or absorbing. Its fold inputs must
be the same at save time and at opening time. -/
theorem eval_resume {run : Sparse.Run} (hr : Sparse.Chain run) (s : Sparse.Slots) (c t : Nat)
    (x : Node) (ht : t ≤ 42) (hc : s.getD c [] = (evalWithAnswerFn h (Sparse.saveM run x)).2) :
    evalWithAnswerFn h (Sparse.resumeM run s c t) = evalWithAnswerFn h (run 0 t x) := by
  have pick (i : Nat) (hi : i ≤ 5) : Sparse.read s c i = evalWithAnswerFn h (run 0 (8 * i) x) := by
    rw [Sparse.read, hc, eval_save h hr]
    interval_cases i <;> rfl
  have e := hr.add (8 * (t / 8)) (t % 8) 0 x
  rw [Nat.div_add_mod, Nat.zero_add] at e
  rw [Sparse.resumeM, pick (t / 8) (by omega), e, evalWithAnswerFn_bind]

theorem eval_openM (seed : BitVec 128) (lf : Nat) (hlf : lf < htN 3) (ds : List Nat) :
    evalWithAnswerFn h (Sparse.openM lf ((cache3 h seed).getD lf []) ds) = opened h seed 3 0 ds lf := by
  have rd (c : Nat) (hc : c < htL 3) (i : Nat) :
      Sparse.read (slots3 h seed lf) c i = (marks (cval h seed 3 0 lf c)).getD i 0 := by
    rw [Sparse.read, slots3, getD_map_range _ _ hc]
  have es : ((List.range (foldA 3)).map fun c => Sparse.read (slots3 h seed lf) c 6) = lowEs h seed 3 0 lf := by
    rw [← lowEs_eq]
    refine List.map_congr_left fun c hc => ?_
    rw [rd c ((List.mem_range.mp hc).trans_le (by decide : foldA 3 ≤ htL 3))]
    rfl
  rw [cache3, getD_map_range _ _ hlf, Sparse.openM]
  simp only [es, eval_seqM_range, opened]
  refine List.map_congr_left fun c hc => ?_
  let t := htW 3 - 1 - ds.getD c 0
  have w : htW 3 - 1 = 42 := by decide
  have ht : t ≤ 42 := (Nat.sub_le (htW 3 - 1) (ds.getD c 0)).trans w.le
  have hb : t / 8 ≤ 5 := by omega
  have pick (i : Nat) (hi : i ≤ 5) : Sparse.read (slots3 h seed lf) c i = cval h seed 3 0 lf c (8 * i) := by
    rw [rd c (List.mem_range.mp hc)]
    interval_cases i <;> rfl
  change evalWithAnswerFn h (Sparse.resumeM (if c < foldA 3 then htChainM 3 0 lf c else Scheme.Fold.foldChainM 3 0 lf c (lowEs h seed 3 0 lf)) (slots3 h seed lf) c t) = cval h seed 3 0 lf c t
  rw [Sparse.resumeM, pick (t / 8) hb]
  have splitT : 8 * (t / 8) + t % 8 = t := Nat.div_add_mod t 8
  split
  · rename_i hlow
    have e := hchain_add h 3 0 lf c (8 * (t / 8)) 0 (t % 8) (startOf (coef h seed 3 0 (lf / 12)) lf c)
    rw [splitT, Nat.zero_add] at e
    simp only [cval, if_pos hlow]
    exact e.symm
  · rename_i hhigh
    have e := foldchain_add h 3 0 lf c (lowEs h seed 3 0 lf) (8 * (t / 8)) 0 (t % 8) (startOf (coef h seed 3 0 (lf / 12)) lf c)
    rw [splitT, Nat.zero_add] at e
    simp only [cval, if_neg hhigh]
    exact e.symm

theorem eval_leaf_slots (seed : BitVec 128) (lf : Nat) :
    (evalWithAnswerFn h (Sparse.leafM lf (coef h seed 3 0 (lf / 12)))).2 = slots3 h seed lf := by
  let f := fun c => (cval h seed 3 0 lf c 42, marks (cval h seed 3 0 lf c))
  let x := fun c => startOf (coef h seed 3 0 (lf / 12)) lf c
  have lo : ((List.range (foldA 3)).map fun c => evalWithAnswerFn h (Sparse.saveM (htChainM 3 0 lf c) (x c))) =
      (List.range (foldA 3)).map f := by
    refine List.map_congr_left fun c hc => ?_
    rw [eval_save h (Sparse.low lf c)]
    simp only [f, marks, cval, if_pos (List.mem_range.mp hc), lowV, x]
  have es : ((List.range (foldA 3)).map f).map Prod.fst = lowEs h seed 3 0 lf := by
    rw [List.map_map]; exact lowEs_eq h seed 3 0 lf
  have hi : ((List.range 3).map fun i => evalWithAnswerFn h (Sparse.saveM
      (Scheme.Fold.foldChainM 3 0 lf (foldA 3 + i) (lowEs h seed 3 0 lf)) (x (foldA 3 + i)))) =
      (List.range 3).map fun i => f (foldA 3 + i) := by
    refine List.map_congr_left fun i _ => ?_
    rw [eval_save h (Sparse.high lf (foldA 3 + i) (lowEs h seed 3 0 lf))]
    simp only [f, marks, cval, if_neg (show ¬foldA 3 + i < foldA 3 by omega), x]
  rw [Sparse.leafM, evalWithAnswerFn_bind, eval_seqM_range, lo, es, evalWithAnswerFn_bind, eval_seq7, hi]
  simp only [evalWithAnswerFn_pure, List.map_append, List.map_map]
  rw [slots3, ← foldA_seven 3, List.range_add, List.map_append, List.map_map]
  rfl

theorem eval_cache3 (seed : BitVec 128) :
    (evalWithAnswerFn h (Sparse.leavesM seed)).map Prod.snd = cache3 h seed := by
  rw [Sparse.leavesM, evalWithAnswerFn_bind, eval_seqM_range, evalWithAnswerFn_pure,
    cache3, ← groups_flatten 3 (by decide), List.map_flatten, List.map_flatten, List.map_map, List.map_map]
  apply congrArg List.flatten
  refine List.map_congr_left fun g _ => ?_
  simp only [Function.comp_apply, evalWithAnswerFn_bind, eval_seqM_range, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  have eq : (12 * g + j) / 12 = g := by
    have := List.mem_range.1 hj; unfold grpLeaves at this; omega
  have e := eval_leaf_slots h seed (12 * g + j)
  rw [eq] at e
  exact e

theorem eval_sparse_tree (seed : BitVec 128) :
    evalWithAnswerFn h (Sparse.treeM searchM seed) =
      (evalWithAnswerFn h (htTreeM seed 3 0), cache3 h seed) := by
  apply Prod.ext
  · exact (evalWithAnswerFn_map h Prod.fst (Sparse.treeM searchM seed)).symm.trans
      (congrArg (evalWithAnswerFn h) (Sparse.erase_tree seed))
  · simp only [Sparse.treeM, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_cache3]

end ShrincsGolfCandidate.S2769.Corr
