import ShrincsGolfCandidate.Match.SkelCorrBits
import ShrincsGolfCandidate.Match.SkelCorrWire
import ShrincsGolfCandidate.S2795.CorrectSign

/-! # One layer: the verifier's values are the signer's (`SkelCorrHt.lean`): `signLayerM_made`, `layer_fwd` -/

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

theorem foldA_seven : ∀ l, foldA l + 7 = htL l
  | 0 | 1 | 2 | _ + 3 => rfl

/-- The 7 absorbing chains, as a sequence that starts at `foldA l`. -/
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
def leafN (seed : BitVec 128) (l tree lf : Nat) : Node :=
  merkleNodeOf (h (Scheme.Fold.wireFoldLeaf l tree lf ((List.range 7).map fun j => cval h seed l tree lf (foldA l + j) (htW l - 1))))
def opened (seed : BitVec 128) (l tree : Nat) (ds : List Nat) (lf : Nat) : List Node := (List.range (htL l)).map fun c => cval h seed l tree lf c (htW l - 1 - ds.getD c 0)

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

theorem eval_leaf (seed : BitVec 128) (l tree lf : Nat) {ds : List Nat} (hd : ∀ c, ds.getD c 0 ≤ htW l - 1) :
    evalWithAnswerFn h (htLeafM l tree lf (coef h seed l tree (lf / 4)) ds) = (leafN h seed l tree lf, opened h seed l tree ds lf) := by
  have e1 : ((List.range (foldA l)).map fun c => evalWithAnswerFn h (do
      let mid ← htChainM l tree lf c 0 (htW l - 1 - ds.getD c 0) (startOf (coef h seed l tree (lf / 4)) lf c)
      let fin ← htChainM l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid
      pure (fin, mid))) = (List.range (foldA l)).map fun c => (cval h seed l tree lf c (htW l - 1), cval h seed l tree lf c (htW l - 1 - ds.getD c 0)) := by
    refine List.map_congr_left fun c hc => ?_
    have hc := List.mem_range.1 hc
    have hv : evalWithAnswerFn h (htChainM l tree lf c 0 (htW l - 1 - ds.getD c 0) (startOf (coef h seed l tree (lf / 4)) lf c)) =
        cval h seed l tree lf c (htW l - 1 - ds.getD c 0) := by rw [cval, if_pos hc, lowV]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, hv, low_end h seed l tree lf c hc (hd c)]
  have e2 : ((List.range 7).map fun j => evalWithAnswerFn h (do
      let mid ← Scheme.Fold.foldChainM l tree lf (foldA l + j) (lowEs h seed l tree lf) 0 (htW l - 1 - ds.getD (foldA l + j) 0) (startOf (coef h seed l tree (lf / 4)) lf (foldA l + j))
      let fin ← Scheme.Fold.foldChainM l tree lf (foldA l + j) (lowEs h seed l tree lf) (htW l - 1 - ds.getD (foldA l + j) 0) (ds.getD (foldA l + j) 0) mid
      pure (fin, mid))) = (List.range 7).map fun j => (cval h seed l tree lf (foldA l + j) (htW l - 1), cval h seed l tree lf (foldA l + j) (htW l - 1 - ds.getD (foldA l + j) 0)) := by
    refine List.map_congr_left fun j _ => ?_
    have hc : foldA l ≤ foldA l + j := Nat.le_add_right _ _
    have hv : evalWithAnswerFn h (Scheme.Fold.foldChainM l tree lf (foldA l + j) (lowEs h seed l tree lf) 0 (htW l - 1 - ds.getD (foldA l + j) 0)
        (startOf (coef h seed l tree (lf / 4)) lf (foldA l + j))) = cval h seed l tree lf (foldA l + j) (htW l - 1 - ds.getD (foldA l + j) 0) := by
      rw [cval, if_neg (Nat.not_lt.2 hc)]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, hv, high_end h seed l tree lf _ hc (hd _)]
  have e3 : ((List.range (foldA l)).map fun c => (cval h seed l tree lf c (htW l - 1), cval h seed l tree lf c (htW l - 1 - ds.getD c 0))).map Prod.fst = lowEs h seed l tree lf := by
    rw [List.map_map]; exact lowEs_eq h seed l tree lf
  rw [htLeafM, evalWithAnswerFn_bind, eval_seqM_range, e1]
  rw [e3, evalWithAnswerFn_bind, eval_seq7, e2]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, List.map_map, List.map_append]
  rw [leafN, opened, ← foldA_seven l, List.range_add, List.map_append, List.map_map]; rfl

theorem groups_flatten : ∀ l < 4, ((List.range (nGrps l)).map fun g => (List.range (grpLeaves l g)).map fun j => 4 * g + j).flatten = List.range (htN l) := by
  decide +kernel

def leafOut (seed : BitVec 128) (l tree : Nat) (pre : Option Pre) (ds : List Nat) (lf : Nat) : Node × List Node :=
  (leafN h seed l tree lf, if pre.map Pre.lf = some lf then [] else opened h seed l tree ds lf)

theorem eval_leaves (seed : BitVec 128) {l : Nat} (hl : l < 4) (tree : Nat) (pre : Option Pre) {ds : List Nat} (hd : ∀ c, ds.getD c 0 ≤ htW l - 1)
    (hp : ∀ p, pre = some p → p.coefs = coef h seed l tree (p.lf / 4) ∧ p.nd = leafN h seed l tree p.lf) :
    evalWithAnswerFn h (htLeavesM seed l tree pre ds) = (List.range (htN l)).map (leafOut h seed l tree pre ds) := by
  rw [htLeavesM, evalWithAnswerFn_bind, eval_seqM_range, evalWithAnswerFn_pure, ← groups_flatten l hl, List.map_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun g _ => ?_
  have hmap : (List.map (leafOut h seed l tree pre ds) ∘ fun g => (List.range (grpLeaves l g)).map fun j => 4 * g + j) g =
      (List.range (grpLeaves l g)).map fun j => leafOut h seed l tree pre ds (4 * g + j) := List.map_map
  have hj4 {j : Nat} (hj : j ∈ List.range (grpLeaves l g)) : (4 * g + j) / 4 = g := by
    have := List.mem_range.1 hj; unfold grpLeaves at this; omega
  rw [hmap]
  rcases pre with _ | p
  · change evalWithAnswerFn h (coefsM seed l tree g >>= fun co => seqM (fun j => htLeafM l tree (4 * g + j) co ds) (grpLeaves l g) 0) = _
    rw [evalWithAnswerFn_bind, eval_seqM_range]
    refine List.map_congr_left fun j hj => ?_
    have e := eval_leaf h seed l tree (4 * g + j) hd
    rw [hj4 hj] at e
    exact e
  · obtain ⟨h1, h2⟩ := hp p rfl
    have hco : evalWithAnswerFn h (if p.lf / 4 = g then pure p.coefs else coefsM seed l tree g) = coef h seed l tree g := by
      split_ifs with hg
      · rw [evalWithAnswerFn_pure, h1, hg]
      · rfl
    trans evalWithAnswerFn h ((if p.lf / 4 = g then pure p.coefs else coefsM seed l tree g) >>= fun co =>
      seqM (fun j => if p.lf = 4 * g + j then pure (p.nd, []) else htLeafM l tree (4 * g + j) co ds) (grpLeaves l g) 0)
    · dsimp only; split_ifs <;> rfl
    rw [evalWithAnswerFn_bind, hco, eval_seqM_range]
    refine List.map_congr_left fun j hj => ?_
    have e := eval_leaf h seed l tree (4 * g + j) hd
    rw [hj4 hj] at e
    unfold leafOut
    simp only [Option.map_some, Option.some.injEq]
    split_ifs with hlf
    · rw [evalWithAnswerFn_pure, h2, hlf]
    · exact e

/-- Leaves of a tree. -/
def nodesL (seed : BitVec 128) (l tree : Nat) : List Node := (List.range (htN l)).map (leafN h seed l tree)

theorem eval_tree (seed : BitVec 128) {l : Nat} (hl : l < 4) (tree : Nat) (pre : Option Pre) {ds : List Nat} (hd : ∀ c, ds.getD c 0 ≤ htW l - 1)
    (hp : ∀ p, pre = some p → p.coefs = coef h seed l tree (p.lf / 4) ∧ p.nd = leafN h seed l tree p.lf) :
    evalWithAnswerFn h (htTreeM seed l tree pre ds) = ⟨nodesL h seed l tree, (List.range (htN l)).map fun lf => (leafOut h seed l tree pre ds lf).2,
      evalWithAnswerFn h (searchM (htCtx l tree (nodesL h seed l tree)) (htShape l) (htHeight l))⟩ := by
  have e1 : ((List.range (htN l)).map (leafOut h seed l tree pre ds)).map Prod.fst = nodesL h seed l tree := List.map_map
  have e2 : ((List.range (htN l)).map (leafOut h seed l tree pre ds)).map Prod.snd = (List.range (htN l)).map fun lf => (leafOut h seed l tree pre ds lf).2 := List.map_map
  rw [htTreeM, evalWithAnswerFn_bind, eval_leaves h seed hl tree pre hd hp]
  simp only [e1, e2, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

end ShrincsGolfCandidate.S2769.Corr
