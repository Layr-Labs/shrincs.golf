import ShrincsGolfCandidate.Match.SkelCorrBits
import ShrincsGolfCandidate.Match.SkelCorrWire
import ShrincsGolfCandidate.S2795.CorrectSign

/-! # Hypertree leaf evaluation (`SkelCorrHt.lean`): `eval_leafTips`, `eval_leafSaveAll`, `extractMids_eq`, `eval_leafOpen`, `eval_leaves`, `eval_tree` -/

namespace ShrincsGolfCandidate.S2769.Corr

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Wire (wireHWots)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order evalWithAnswerFn_hQuery searchSkipM)
open ShrincsGolfCandidate.S2795.Red (eval_seqM_range getD_map_range xor_one_eq)
open ShrincsGolfCandidate.S2795.Correct (searchSkipM_spec)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM FoldOK)
open ShrincsGolfCandidate.S2769.Bind (lvls sibOf leafIdx_top leafAt_lt topM restM verifyLayerM_eq decode_spec wotsOK_getD)

variable (h : Hash)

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

theorem eval_hchainAll (l tree lf c : Nat) : ∀ steps st x,
    evalWithAnswerFn h (htChainAllM l tree lf c st steps x) =
      (evalWithAnswerFn h (htChainM l tree lf c st steps x),
       (List.range (steps + 1)).map fun j => evalWithAnswerFn h (htChainM l tree lf c st j x))
  | 0, st, x => by simp [htChainAllM, htChainM]
  | steps + 1, st, x => by
    rw [htChainAllM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_bind, eval_hchainAll l tree lf c steps,
      evalWithAnswerFn_pure, htChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    refine Prod.ext rfl ?_
    dsimp only
    rw [List.range_succ_eq_map (n := steps + 1), List.map_cons, List.map_map]
    refine congrArg (x :: ·) (List.map_congr_left fun j _ => ?_)
    simp only [Function.comp, htChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]

theorem eval_foldchainAll (l tree lf c : Nat) (es : List Node) : ∀ steps st x,
    evalWithAnswerFn h (Scheme.Fold.foldChainAllM l tree lf c es st steps x) =
      (evalWithAnswerFn h (Scheme.Fold.foldChainM l tree lf c es st steps x),
       (List.range (steps + 1)).map fun j => evalWithAnswerFn h (Scheme.Fold.foldChainM l tree lf c es st j x))
  | 0, st, x => by simp [Scheme.Fold.foldChainAllM, Scheme.Fold.foldChainM]
  | steps + 1, st, x => by
    rw [Scheme.Fold.foldChainAllM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_bind, eval_foldchainAll l tree lf c es steps,
      evalWithAnswerFn_pure, Scheme.Fold.foldChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    refine Prod.ext rfl ?_
    dsimp only
    rw [List.range_succ_eq_map (n := steps + 1), List.map_cons, List.map_map]
    refine congrArg (x :: ·) (List.map_congr_left fun j _ => ?_)
    simp only [Function.comp, Scheme.Fold.foldChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]

theorem foldA_seven : ∀ l, foldA l + 3 = htL l
  | 0 | 1 | 2 | _ + 3 => rfl

/-- The 3 absorbing chains, as a sequence that starts at `foldA l`. -/
theorem eval_seq7 {α : Type} (f : Nat → OracleComp HashSpec α) (n a : Nat) : evalWithAnswerFn h (seqM f n a) = (List.range n).map fun j => evalWithAnswerFn h (f (a + j)) := by
  rw [S2795.Scheme.eval_seqM, List.range'_eq_map_range, List.map_map]; rfl

def coef (seed : BitVec 128) (l tree g : Nat) : List Nat := evalWithAnswerFn h (coefsM seed l tree g)
/-- Ordinary chain `c` of leaf `lf` after `st` steps. -/
def lowV (seed : BitVec 128) (l tree lf c st : Nat) : Node := evalWithAnswerFn h (htChainM l tree lf c 0 st (startOf (coef h seed l tree (lf / 4)) lf c))
def lowEs (seed : BitVec 128) (l tree lf : Nat) : List Node := (List.range (foldA l)).map fun c => lowV h seed l tree lf c (htW l - 1)
/-- Chain `c` of leaf `lf` after `st` steps. -/
def cval (seed : BitVec 128) (l tree lf c st : Nat) : Node :=
  if c < foldA l then lowV h seed l tree lf c st
  else evalWithAnswerFn h (Scheme.Fold.foldChainM l tree lf c (lowEs h seed l tree lf) 0 st (startOf (coef h seed l tree (lf / 4)) lf c))
/-- The 3 absorbing chain ends of leaf `lf`. -/
def tipsV (seed : BitVec 128) (l tree lf : Nat) : List Node :=
  (List.range 3).map fun j => cval h seed l tree lf (foldA l + j) (htW l - 1)
/-- Leaf node for nonce `n`. -/
def leafN (seed : BitVec 128) (l tree lf n : Nat) : Node :=
  merkleNodeOf (h (Scheme.Fold.wireFoldLeafN l tree lf n (tipsV h seed l tree lf)))
/-- All intermediate chain values of leaf `lf`. -/
def allVals (seed : BitVec 128) (l tree lf : Nat) : List (List Node) :=
  (List.range (htL l)).map fun c => (List.range (htW l)).map fun st => cval h seed l tree lf c st
def opened (seed : BitVec 128) (l tree : Nat) (ds : List Nat) (lf : Nat) : List Node :=
  (List.range (htL l)).map fun c => cval h seed l tree lf c (htW l - 1 - ds.getD c 0)

theorem low_end (seed : BitVec 128) (l tree lf c : Nat) {d : Nat} (hc : c < foldA l) (hd : d ≤ htW l - 1) :
    evalWithAnswerFn h (htChainM l tree lf c (htW l - 1 - d) d (cval h seed l tree lf c (htW l - 1 - d))) = cval h seed l tree lf c (htW l - 1) := by
  have e := hchain_add h l tree lf c (htW l - 1 - d) 0 d (startOf (coef h seed l tree (lf / 4)) lf c)
  rw [Nat.sub_add_cancel hd, Nat.zero_add] at e
  rw [cval, cval, if_pos hc, if_pos hc]
  exact e.symm
theorem high_end (seed : BitVec 128) (l tree lf c : Nat) {d : Nat} (hc : foldA l ≤ c) (hd : d ≤ htW l - 1) :
    evalWithAnswerFn h (Scheme.Fold.foldChainM l tree lf c (lowEs h seed l tree lf) (htW l - 1 - d) d (cval h seed l tree lf c (htW l - 1 - d))) =
      cval h seed l tree lf c (htW l - 1) := by
  have e := foldchain_add h l tree lf c (lowEs h seed l tree lf) (htW l - 1 - d) 0 d (startOf (coef h seed l tree (lf / 4)) lf c)
  rw [Nat.sub_add_cancel hd, Nat.zero_add] at e
  rw [cval, cval, if_neg (Nat.not_lt.2 hc), if_neg (Nat.not_lt.2 hc)]
  exact e.symm

theorem lowEs_eq (seed : BitVec 128) (l tree lf : Nat) : ((List.range (foldA l)).map fun c => cval h seed l tree lf c (htW l - 1)) = lowEs h seed l tree lf :=
  List.map_congr_left fun c hc => by rw [cval, if_pos (List.mem_range.1 hc)]

theorem eval_leafTips (seed : BitVec 128) (l tree lf : Nat) :
    evalWithAnswerFn h (htLeafTipsM l tree lf (coef h seed l tree (lf / 4))) = tipsV h seed l tree lf := by
  rw [htLeafTipsM, evalWithAnswerFn_bind, eval_seqM_range]
  have e1 : ((List.range (foldA l)).map fun c => evalWithAnswerFn h (htChainM l tree lf c 0 (htW l - 1) (startOf (coef h seed l tree (lf / 4)) lf c))) =
      lowEs h seed l tree lf := rfl
  rw [e1, eval_seq7]
  refine List.map_congr_left fun j _ => ?_
  rw [cval, if_neg (Nat.not_lt.2 (Nat.le_add_right _ _))]

theorem htW_pos (l : Nat) : 0 < htW l := by unfold htW; split <;> decide

theorem eval_leafSaveAll (seed : BitVec 128) (l tree lf : Nat) :
    evalWithAnswerFn h (htLeafSaveAllM l tree lf (coef h seed l tree (lf / 4))) =
      (tipsV h seed l tree lf, allVals h seed l tree lf) := by
  have hW : htW l - 1 + 1 = htW l := Nat.sub_add_cancel (htW_pos l)
  have e1 : evalWithAnswerFn h (seqM (fun c => htChainAllM l tree lf c 0 (htW l - 1) (startOf (coef h seed l tree (lf / 4)) lf c)) (foldA l) 0) =
      (List.range (foldA l)).map fun c =>
        (cval h seed l tree lf c (htW l - 1), (List.range (htW l)).map fun st => cval h seed l tree lf c st) := by
    rw [eval_seqM_range]
    refine List.map_congr_left fun c hc => ?_
    have hc := List.mem_range.1 hc
    rw [eval_hchainAll, hW]
    refine Prod.ext (by rw [cval, if_pos hc]; rfl) (List.map_congr_left fun st _ => by rw [cval, if_pos hc]; rfl)
  have e1f : ((List.range (foldA l)).map fun c =>
      (cval h seed l tree lf c (htW l - 1), (List.range (htW l)).map fun st => cval h seed l tree lf c st)).map Prod.fst =
      lowEs h seed l tree lf := by
    rw [List.map_map]; exact lowEs_eq h seed l tree lf
  have e2 : evalWithAnswerFn h (seqM (fun c => Scheme.Fold.foldChainAllM l tree lf c (lowEs h seed l tree lf) 0 (htW l - 1) (startOf (coef h seed l tree (lf / 4)) lf c)) 3 (foldA l)) =
      (List.range 3).map fun j =>
        (cval h seed l tree lf (foldA l + j) (htW l - 1), (List.range (htW l)).map fun st => cval h seed l tree lf (foldA l + j) st) := by
    rw [eval_seq7]
    refine List.map_congr_left fun j _ => ?_
    have hc : ¬ foldA l + j < foldA l := Nat.not_lt.2 (Nat.le_add_right _ _)
    rw [eval_foldchainAll, hW]
    refine Prod.ext (by rw [cval, if_neg hc]) (List.map_congr_left fun st _ => by rw [cval, if_neg hc])
  rw [htLeafSaveAllM, evalWithAnswerFn_bind, e1, e1f, evalWithAnswerFn_bind, e2, evalWithAnswerFn_pure]
  refine Prod.ext (by rw [List.map_map]; rfl) ?_
  rw [List.map_append, List.map_map, List.map_map, allVals, ← foldA_seven l, List.range_add, List.map_append, List.map_map]; rfl

theorem extractMids_eq (seed : BitVec 128) (l tree lf : Nat) {ds : List Nat} :
    extractMids l (allVals h seed l tree lf) ds = opened h seed l tree ds lf := by
  have hW := htW_pos l
  unfold extractMids opened
  refine List.map_congr_left fun c hc => ?_
  have hc := List.mem_range.1 hc
  rw [allVals, getD_map_range _ _ hc, getD_map_range _ _ (by omega : htW l - 1 - ds.getD c 0 < htW l)]

theorem eval_leafOpen (seed : BitVec 128) (l tree lf : Nat) {ds : List Nat} (hd : ∀ c, ds.getD c 0 ≤ htW l - 1) :
    evalWithAnswerFn h (htLeafOpenM l tree lf (coef h seed l tree (lf / 4)) ds) = opened h seed l tree ds lf := by
  have e1 : ((List.range (foldA l)).map fun c => evalWithAnswerFn h (do
      let mid ← htChainM l tree lf c 0 (htW l - 1 - ds.getD c 0) (startOf (coef h seed l tree (lf / 4)) lf c)
      let fin ← htChainM l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid
      pure (fin, mid))) = (List.range (foldA l)).map fun c => (cval h seed l tree lf c (htW l - 1), cval h seed l tree lf c (htW l - 1 - ds.getD c 0)) := by
    refine List.map_congr_left fun c hc => ?_
    have hc := List.mem_range.1 hc
    have hv : evalWithAnswerFn h (htChainM l tree lf c 0 (htW l - 1 - ds.getD c 0) (startOf (coef h seed l tree (lf / 4)) lf c)) =
        cval h seed l tree lf c (htW l - 1 - ds.getD c 0) := by rw [cval, if_pos hc, lowV]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, hv, low_end h seed l tree lf c hc (hd c)]
  have e2 : ((List.range 3).map fun j => evalWithAnswerFn h (do
      let mid ← Scheme.Fold.foldChainM l tree lf (foldA l + j) (lowEs h seed l tree lf) 0 (htW l - 1 - ds.getD (foldA l + j) 0) (startOf (coef h seed l tree (lf / 4)) lf (foldA l + j))
      let fin ← Scheme.Fold.foldChainM l tree lf (foldA l + j) (lowEs h seed l tree lf) (htW l - 1 - ds.getD (foldA l + j) 0) (ds.getD (foldA l + j) 0) mid
      pure (fin, mid))) = (List.range 3).map fun j => (cval h seed l tree lf (foldA l + j) (htW l - 1), cval h seed l tree lf (foldA l + j) (htW l - 1 - ds.getD (foldA l + j) 0)) := by
    refine List.map_congr_left fun j _ => ?_
    have hc : foldA l ≤ foldA l + j := Nat.le_add_right _ _
    have hv : evalWithAnswerFn h (Scheme.Fold.foldChainM l tree lf (foldA l + j) (lowEs h seed l tree lf) 0 (htW l - 1 - ds.getD (foldA l + j) 0)
        (startOf (coef h seed l tree (lf / 4)) lf (foldA l + j))) = cval h seed l tree lf (foldA l + j) (htW l - 1 - ds.getD (foldA l + j) 0) := by
      rw [cval, if_neg (Nat.not_lt.2 hc)]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, hv, high_end h seed l tree lf _ hc (hd _)]
  have e3 : ((List.range (foldA l)).map fun c => (cval h seed l tree lf c (htW l - 1), cval h seed l tree lf c (htW l - 1 - ds.getD c 0))).map Prod.fst = lowEs h seed l tree lf := by
    rw [List.map_map]; exact lowEs_eq h seed l tree lf
  rw [htLeafOpenM, evalWithAnswerFn_bind, eval_seqM_range, e1, e3, evalWithAnswerFn_bind, eval_seq7, e2, evalWithAnswerFn_pure]
  rw [List.map_append, List.map_map, List.map_map, opened, ← foldA_seven l, List.range_add, List.map_append, List.map_map]; rfl

theorem groups_flatten : ∀ l < 4, ((List.range (nGrps l)).map fun g => (List.range (grpLeaves l g)).map fun j => 4 * g + j).flatten = List.range (htN l) := by
  decide +kernel

/-- Absorbing chain tips of all leaves of a tree. -/
def tipsL (seed : BitVec 128) (l tree : Nat) : List (List Node) := (List.range (htN l)).map (tipsV h seed l tree)

def leafEntry (seed : BitVec 128) (l tree : Nat) (saveLf : Option Nat) (lf : Nat) : List Node × List (List Node) :=
  (tipsV h seed l tree lf, if saveLf == some lf then allVals h seed l tree lf else [])

theorem eval_leaves (seed : BitVec 128) {l : Nat} (hl : l < 4) (tree : Nat) (saveLf : Option Nat)
    (hs : ∀ lf, saveLf = some lf → lf < htN l) :
    evalWithAnswerFn h (htLeavesM seed l tree saveLf) =
      (tipsL h seed l tree, match saveLf with | some lf => allVals h seed l tree lf | none => []) := by
  have hflat : (evalWithAnswerFn h (seqM (fun g => do
      let co ← coefsM seed l tree g
      seqM (fun j =>
        let lf := 4 * g + j
        if saveLf == some lf then htLeafSaveAllM l tree lf co
        else do let ts ← htLeafTipsM l tree lf co; pure (ts, [])) (grpLeaves l g) 0) (nGrps l) 0)).flatten =
      (List.range (htN l)).map (leafEntry h seed l tree saveLf) := by
    rw [eval_seqM_range, ← groups_flatten l hl, List.map_flatten, List.map_map]
    congr 1
    refine List.map_congr_left fun g _ => ?_
    have hmap : (List.map (leafEntry h seed l tree saveLf) ∘ fun g => (List.range (grpLeaves l g)).map fun j => 4 * g + j) g =
        (List.range (grpLeaves l g)).map fun j => leafEntry h seed l tree saveLf (4 * g + j) := List.map_map
    have hj4 {j : Nat} (hj : j ∈ List.range (grpLeaves l g)) : (4 * g + j) / 4 = g := by
      have := List.mem_range.1 hj; unfold grpLeaves at this; omega
    rw [hmap, evalWithAnswerFn_bind, eval_seqM_range]
    refine List.map_congr_left fun j hj => ?_
    change evalWithAnswerFn h (if saveLf == some (4 * g + j) then htLeafSaveAllM l tree (4 * g + j) (coef h seed l tree g)
      else do let ts ← htLeafTipsM l tree (4 * g + j) (coef h seed l tree g); pure (ts, [])) = _
    have es := eval_leafSaveAll h seed l tree (4 * g + j)
    have et := eval_leafTips h seed l tree (4 * g + j)
    rw [hj4 hj] at es et
    unfold leafEntry
    split_ifs with heq
    · exact es
    · rw [evalWithAnswerFn_bind, et, evalWithAnswerFn_pure]
  rw [htLeavesM, evalWithAnswerFn_bind, evalWithAnswerFn_pure, hflat]
  refine Prod.ext (by rw [List.map_map]; rfl) ?_
  rcases saveLf with _ | lf
  · rfl
  · dsimp only
    rw [getD_map_range _ _ (hs lf rfl), leafEntry]
    simp

theorem eval_tree (seed : BitVec 128) {l : Nat} (hl : l < 4) (tree : Nat) :
    evalWithAnswerFn h (htTreeM seed l tree) =
      ⟨tipsL h seed l tree, evalWithAnswerFn h (searchM (htCtx l tree (tipsL h seed l tree)) (htShape l) (htHeight l))⟩ := by
  rw [htTreeM, evalWithAnswerFn_bind, eval_leaves h seed hl tree none (fun _ hp => by cases hp)]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

end ShrincsGolfCandidate.S2769.Corr
