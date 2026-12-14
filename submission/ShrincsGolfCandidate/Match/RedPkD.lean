import ShrincsGolfCandidate.Match.UnsentPlantEval
import ShrincsGolfCandidate.Match.SparseEquiv

/-! The three absorbing ends on the planted hash. Active traces do not
change any of the inputs of a folded leaf. -/

namespace ShrincsGolfCandidate.S2769.Red.PkACD

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2795 (joinAns)
open ShrincsGolfCandidate.S2795.Wire (wireF wirePrfHt wireWotsLeaf)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM eval_seqM evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Red (eval_seqM_range getD_map_range map_finRange)

/-! ### Leaves -/

def SiteAgrees (h : Hash) (v : CircuitVals) : Prop :=
  ∀ s, s.inSearch = false → siteAns h v s = v.av s

/-- Coefficients of group `g`. -/
def coefsAt (h : Hash) (sk : BitVec 128) (l tree g : Nat) : List Nat :=
  coefsOf (grpCoefs l g) (joinAns ((List.range (grpCalls l g)).map fun c => h (wirePrfHt l tree g c sk)))
theorem eval_coefsM (h : Hash) (sk : BitVec 128) (l tree g : Nat) : evalWithAnswerFn h (coefsM sk l tree g) = coefsAt h sk l tree g := by
  rw [coefsM, evalWithAnswerFn_bind, eval_seqM_range]; rfl

/-- Chain starts of one tree are the ones that the scheme derives from the PRF. -/
def TreeStarts (h : Hash) (sk : BitVec 128) (v : CircuitVals) (l : Fin 4) (tree : TreeN l.val) : Prop :=
  ∀ lf ci, v.st ⟨l, tree, lf, ci⟩ = startOf (coefsAt h sk l.val tree.val (lf.val / 12)) lf.val ci.val

open ShrincsGolfCandidate.S2795 (KIND_F_HT nodeHiBit nodeLo0 nodeLo1) in
open ShrincsGolfCandidate.S2795.Wire (wireCircuit hiMaskOf nodesPayloadWord) in
/-- A missing end and a zero node give the same bytes. -/
private theorem wireFold_zero (l tree lf c st : Nat) (x a : Node) :
    Scheme.Fold.wireFold l tree lf c st x (a, 0) = wireCircuit 1 (by decide) KIND_F_HT l tree lf c st [x, a] := by
  have h0 : hiMaskOf [x, a, 0] = hiMaskOf [x, a] := by simp [hiMaskOf, List.zipIdx, nodeHiBit]
  have h1 : ∀ j, nodesPayloadWord [x, a, 0] j = nodesPayloadWord [x, a] j := fun j => by
    unfold nodesPayloadWord
    rcases hj : j / 2 with _ | _ | _ | k <;> simp [nodeLo0, nodeLo1]
  unfold Scheme.Fold.wireFold wireCircuit
  simp only [h0, h1]

section
variable {h : Hash} {v : CircuitVals} (ha : SiteAgrees h v)
include ha

theorem eval_htChainM (l : Fin 4) (tree : TreeN l.val) (lf : Fin (htN l.val)) (ci : Fin (htL l.val)) (hc : ci.val < Fold.foldA l.val) :
    ∀ n st (hn : st + n ≤ htW l.val - 1),
      evalWithAnswerFn h (htChainM l.val tree.val lf.val ci.val st n (labelNode v (chainLabel l tree lf ci st (by omega)))) =
        labelNode v (chainLabel l tree lf ci (st + n) hn)
  | 0, _, _ => rfl
  | n + 1, st, hn => by
    rw [htChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have q : canonicalQuery v (.htF l tree lf ci ⟨st, by omega⟩) = wireF l.val tree.val lf.val ci.val st (labelNode v (chainLabel l tree lf ci st (by omega))) := by
      unfold canonicalQuery parents; dsimp only; rw [if_pos hc]; rfl
    have e : h (canonicalQuery v (.htF l tree lf ci ⟨st, by omega⟩)) = _ := ha (.htF l tree lf ci ⟨st, by omega⟩) rfl
    rw [q] at e
    rw [e]
    have ih := eval_htChainM l tree lf ci hc n (st + 1) (by omega)
    simp only [show st + (n + 1) = st + 1 + n by omega]
    exact ih

/-- An absorbing chain, with the honest ends of the ordinary ones. -/
theorem eval_foldChainM (l : Fin 4) (tree : TreeN l.val) (lf : Fin (htN l.val)) (ci : Fin (htL l.val)) (hc : Fold.foldA l.val ≤ ci.val) (es : List Node)
    (hl : es.length = Fold.foldA l.val) (he : ∀ c (hc : c < Fold.foldA l.val), es.getD c 0 = labelNode v (endLabel l tree lf ⟨c, hc.trans_le (Nat.sub_le _ _)⟩)) :
    ∀ n st (hn : st + n ≤ htW l.val - 1),
      evalWithAnswerFn h (Scheme.Fold.foldChainM l.val tree.val lf.val ci.val es st n (labelNode v (chainLabel l tree lf ci st (by omega)))) =
        labelNode v (chainLabel l tree lf ci (st + n) hn)
  | 0, _, _ => rfl
  | n + 1, st, hn => by
    rw [Scheme.Fold.foldChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have q : canonicalQuery v (.htF l tree lf ci ⟨st, by omega⟩) = Scheme.Fold.wireFold l.val tree.val lf.val ci.val st
        (labelNode v (chainLabel l tree lf ci st (by omega))) (Scheme.Fold.pairOf es (Scheme.Fold.foldIx l.val ci.val st)) := by
      unfold canonicalQuery parents foldEnds Scheme.Fold.pairOf; dsimp only
      rw [if_neg (Nat.not_lt.2 hc), he _ (foldIx_lt l ci.val st)]
      by_cases h1 : 2 * Scheme.Fold.foldIx l.val ci.val st + 1 < Fold.foldA l.val
      · rw [dif_pos h1, he _ h1]; rfl
      · rw [dif_neg h1, List.getD_eq_default _ _ (by omega), wireFold_zero]; rfl
    have e : h (canonicalQuery v (.htF l tree lf ci ⟨st, by omega⟩)) = _ := ha (.htF l tree lf ci ⟨st, by omega⟩) rfl
    rw [q] at e
    rw [e]
    have ih := eval_foldChainM l tree lf ci hc es hl he n (st + 1) (by omega)
    simp only [show st + (n + 1) = st + 1 + n by omega]
    exact ih

end

theorem coefsOf_length : ∀ n X, (coefsOf n X).length = n
  | 0, _ => rfl
  | n + 1, _ => congrArg (· + 1) (coefsOf_length n _)
theorem coefsOf_lt : ∀ n X, ∀ c ∈ coefsOf n X, c < P_F
  | 0, _, _, h => by cases h
  | n + 1, _, c, h => by
    rcases List.mem_cons.1 h with rfl | h
    exacts [Nat.mod_lt _ pF_pos, coefsOf_lt n _ c h]
theorem ofFn_coefsOf (n X : Nat) : (List.ofFn fun j : Fin n => (coefsOf n X).getD j.val 0 % P_F) = coefsOf n X := by
  refine List.ext_getElem (by rw [List.length_ofFn, coefsOf_length]) fun i h1 h2 => ?_
  rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h2, Nat.mod_eq_of_lt (coefsOf_lt n X _ (List.getElem_mem h2))]

variable (sk : SecretKey) (t : HTab) (base : Hash)

local notation "oracle" => planted sk t base

theorem starts (l : Fin 4) (tree : TreeN l.val) : TreeStarts oracle (skSeedOf sk) t.vals l tree := fun lf ci => by
  have hg : lf.val / 12 < nGrps l.val := by have := lf.isLt; unfold nGrps; omega
  change startOf (List.ofFn fun j : Fin (grpCoefs l.val (lf.val / 12)) => (coefsOf (grpCoefs l.val (lf.val / 12))
    (joinAns (List.ofFn fun c : Fin (grpCalls l.val (lf.val / 12)) => t (.prf (.ht l tree ⟨lf.val / 12, hg⟩ c))))).getD j.val 0 % P_F) lf.val ci.val = _
  rw [ofFn_coefsOf, coefsAt, ← map_finRange, List.ofFn_eq_map]
  congr 3
  exact List.map_congr_left fun c _ => (PlantU.prf sk t base (.ht l tree ⟨lf.val / 12, hg⟩ c)).symm


open ShrincsGolfCandidate.S2769.Corr (coef lowV lowEs cval leafEnds nodesL)

theorem low_val (l : Fin 4) (tr : TreeN l.val) (lf : Fin (htN l.val))
    (ci : Fin (htL l.val)) (hc : ci.val < Fold.foldA l.val)
    (n : Nat) (hn : n ≤ htW l.val - 1) :
    lowV oracle (skSeedOf sk) l.val tr.val lf.val ci.val n =
      labelNode t.vals (chainLabel l tr lf ci n hn) := by
  unfold lowV coef
  rw [eval_coefsM, ← starts sk t base l tr lf ci]
  have e := eval_htChainM (PlantU.sites sk t base) l tr lf ci hc n 0 (by omega)
  simp only [Nat.zero_add] at e
  exact e

theorem chain_val (l : Fin 4) (tr : TreeN l.val) (lf : Fin (htN l.val))
    (ci : Fin (htL l.val)) (n : Nat) (hn : n ≤ htW l.val - 1) :
    cval oracle (skSeedOf sk) l.val tr.val lf.val ci.val n =
      labelNode t.vals (chainLabel l tr lf ci n hn) := by
  unfold cval
  split
  · exact low_val sk t base l tr lf ci (by assumption) n hn
  · rename_i hc
    rw [coef, eval_coefsM, ← starts sk t base l tr lf ci]
    have e := eval_foldChainM (PlantU.sites sk t base) l tr lf ci (by omega)
      (lowEs oracle (skSeedOf sk) l.val tr.val lf.val)
      (by rw [lowEs, List.length_map, List.length_range])
      (fun c h => by
        rw [lowEs, getD_map_range _ _ h]
        exact low_val sk t base l tr lf ⟨c,h.trans_le (Nat.sub_le _ _)⟩ h _ le_rfl) n 0 (by omega)
    simp only [Nat.zero_add] at e
    exact e

theorem ends_eq (l : Fin 4) (tr : TreeN l.val) :
    nodesL oracle (skSeedOf sk) l.val tr.val = leafVals t.vals l tr := by
  rw [nodesL, leafVals, ← map_finRange]
  refine List.map_congr_left fun lf _ => ?_
  rw [leafEnds, parents, List.map_map, ← map_finRange]
  exact List.map_congr_left fun j _ =>
    chain_val sk t base l tr lf ⟨Fold.foldA l.val + j.val, by have := (foldShape l).1; omega⟩ _ le_rfl

theorem active_ends (h : Hash) (seed : BitVec 128) {l : Nat} (hl : l < 4)
    (tree : Nat) (a : Option Nat) :
    (evalWithAnswerFn h (htLeavesM seed l tree a)).1 = nodesL h seed l tree := by
  let out := fun lf => (leafEnds h seed l tree lf,
    if a == some lf then Corr.activeAt h seed l tree lf else [])
  have rows : ((List.range (nGrps l)).map fun g => evalWithAnswerFn h (do
      let co ← coefsM seed l tree g
      seqM (fun j => htLeafM l tree (12 * g + j) co (a == some (12 * g + j)))
        (grpLeaves l g) 0)).flatten = (List.range (htN l)).map out := by
    rw [← Corr.groups_flatten l hl, List.map_flatten, List.map_map]
    refine congrArg List.flatten (List.map_congr_left fun g _ => ?_)
    simp only [Function.comp_apply, evalWithAnswerFn_bind, eval_seqM_range, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have eg : (12 * g + j) / 12 = g := by
      have := List.mem_range.mp hj; unfold grpLeaves at this; omega
    have e := Corr.eval_leaf h seed l tree (12 * g + j) (a == some (12 * g + j))
    rw [eg] at e
    exact e
  rw [htLeavesM, evalWithAnswerFn_bind, eval_seqM_range, evalWithAnswerFn_pure, rows]
  exact List.map_map

theorem eval_htLeavesM (l : Fin 4) (tr : TreeN l.val) (a : Option Nat) :
    (evalWithAnswerFn oracle (htLeavesM (skSeedOf sk) l.val tr.val a)).1 = leafVals t.vals l tr :=
  (active_ends _ _ l.isLt _ _).trans (ends_eq sk t base l tr)

end ShrincsGolfCandidate.S2769.Red.PkACD
