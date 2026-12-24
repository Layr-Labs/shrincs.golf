-- Modified 2026-12-18 by Kasimir. Paired HT0 and two-book signer completeness.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.Bind2Ht
import ShrincsGolfCandidate.Match.UnsentPlantEval
import ShrincsGolfCandidate.Match.SparseEquiv
set_option debug.skipKernelTC true

/-! The three absorbing ends on the planted hash. Active traces do not
change any of the inputs of a folded leaf. -/

namespace ShrincsGolfCandidate.S2769.Red.PkACD

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2795 (joinAns)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM eval_seqM evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Red (eval_seqM_range getD_map_range map_finRange)

/-! ### Leaves -/

def SiteAgrees (h : Hash) (v : CircuitVals) : Prop :=
  ∀ s, s.inSearch = false → siteAns h v s = v.av s

open ShrincsGolfCandidate.S2769.PairedVerify (row)
open ShrincsGolfCandidate.S2769.PairedVerify.NewRow (coef cval leafEnds nodesL)
open ShrincsGolfCandidate.S54F (Row Table)

theorem paired_top (l : Fin 4) (c : Nat) :
    (row l).top c = PairedVerify.NewRow.width l c - 1 := by
  rw [Row.top, PairedVerify.NewRow.width_eq l.isLt]

/-- All leaves in this tree read the same coefficient vector. -/
def coefsAt (h : Hash) (sk : BitVec 128) (l tree : Nat) : List Nat :=
  coefsOf (PairedVerify.NewRow.count l) (joinAns ((List.range (PairedVerify.NewRow.calls l)).map fun c => h (wireHtCall l tree c sk)))

theorem eval_coefsM (h : Hash) (sk : BitVec 128) (l tree : Nat) :
    evalWithAnswerFn h (PairedVerify.NewRow.coefsM sk l tree) = coefsAt h sk l tree := by
  rw [PairedVerify.NewRow.coefsM, evalWithAnswerFn_bind, eval_seqM_range]; rfl

def TreeStarts (h : Hash) (sk : BitVec 128) (v : CircuitVals) (l : Fin 4) (tree : TreeN l) : Prop :=
  ∀ (lf : Fin (htN l)) (ci : Fin (htL l)),
    v.st ⟨l,tree,lf,ci⟩ = startOf l (coefsAt h sk l tree) lf ci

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
  change startOf l (List.ofFn fun j : Fin (PairedVerify.NewRow.count l) => (coefsOf (PairedVerify.NewRow.count l)
    (joinAns (List.ofFn fun c : Fin (PairedVerify.NewRow.calls l) => t (.prf (.ht l tree c))))).getD j.val 0 % P_F) lf ci = _
  rw [ofFn_coefsOf, coefsAt, ← map_finRange, List.ofFn_eq_map]
  congr 3
  exact List.map_congr_left fun c _ => (PlantU.prf sk t base (.ht l tree c)).symm

section
variable (v : CircuitVals) (l : Fin 4) (tr : TreeN l) (lf : Fin (htN l))

def chainTable : Table := fun c j =>
  if hc : c < htL l then
    if hj : j ≤ PairedVerify.NewRow.width l c - 1 then labelNode v (chainLabel l tr lf ⟨c,hc⟩ j hj)
    else 0
  else 0

theorem chain_entry (c : Fin (htL l)) (j : Nat) (hj : j ≤ PairedVerify.NewRow.width l c - 1) :
    chainTable v l tr lf c j = labelNode v (chainLabel l tr lf c j hj) := by
  rw [chainTable, dif_pos c.isLt, dif_pos hj]

theorem chain_end (c : Nat) (hc : c < htL l) :
    (row l).endAt (chainTable v l tr lf) c = labelNode v (endLabel l tr lf ⟨c,hc⟩) := by
  rw [Row.endAt, paired_top]
  exact chain_entry v l tr lf ⟨c,hc⟩ _ le_rfl

/-- The order of the two ends is the order in the physical query.
The padded lane has no corresponding parent. -/
theorem chain_step_query (c : Fin (htL l)) (j : Nat) (hj : j < PairedVerify.NewRow.width l c - 1) :
    (row l).query (Scheme.Fold.address tr lf) (chainTable v l tr lf) c j
      (chainTable v l tr lf c j) = canonicalQuery v (.htF l tr lf c ⟨j,hj⟩) := by
  have ht : (Scheme.Fold.address tr lf).tree.val = tr.val := Nat.mod_eq_of_lt (tree_lt l tr)
  have hf : (Scheme.Fold.address tr lf).leaf.val = lf.val :=
    Nat.mod_eq_of_lt (lf.isLt.trans_le ((htN_le _).trans (by decide)))
  have hl : (row l).layer.val = l.val := PairedVerify.row_layer l.isLt
  rw [Row.query, ht, hf, hl, chain_entry v l tr lf c j hj.le]
  simp only [canonicalQuery, parents, siteQuery, List.map_cons]
  split
  · rfl
  · rename_i h
    have he := (row l).earlier (Nat.le_of_not_gt h) ((row l).top c - 1 - j)
    simp only [foldEnds, Row.pair, List.map_cons]
    rw [chain_end v l tr lf ((row l).left ((row l).ix c j)) (he.2.1.trans c.isLt)]
    split
    · exact Bind2.wire_pad _ _ _ _ _ _ _
    · rename_i hp
      rw [chain_end v l tr lf ((row l).left ((row l).ix c j) + 1) ((he.2.2 hp).trans c.isLt)]
      rfl

theorem table_runs (h : Hash) (seed : BitVec 128) (hs : TreeStarts h seed v l tr)
    (ha : SiteAgrees h v) :
    (row l).Runs (Scheme.Fold.address tr lf) h (fun _ => True) (row l).top
      (startOf l (coef h seed l tr) lf) (row l).size (chainTable v l tr lf) := by
  intro c hc
  have hsize : (row l).size = htL l := (foldShape l).1
  let i : Fin (htL l) := ⟨c,hc.trans_eq hsize⟩
  constructor
  · rw [Row.start, Nat.sub_self, coef, eval_coefsM]
    exact (chain_entry v l tr lf i 0 (Nat.zero_le _)).trans (hs lf i)
  intro j _ hj
  rw [paired_top] at hj
  refine ⟨trivial, ?_⟩
  rw [chain_step_query v l tr lf i j hj, chain_entry v l tr lf i (j+1) hj]
  have e : h (canonicalQuery v (.htF l tr lf i ⟨j,hj⟩)) = v.av (.htF l tr lf i ⟨j,hj⟩) :=
    ha (.htF l tr lf i ⟨j,hj⟩) rfl
  rw [e]
  rfl
end

theorem chain_val (l : Fin 4) (tr : TreeN l) (lf : Fin (htN l))
    (ci : Fin (htL l)) (n : Nat) (hn : n ≤ PairedVerify.NewRow.width l ci - 1) :
    cval oracle (skSeedOf sk) l tr lf ci n = labelNode t.vals (chainLabel l tr lf ci n hn) := by
  have e := table_runs t.vals l tr lf oracle (skSeedOf sk) (starts sk t base l tr) (PlantU.sites sk t base)
  refine (CosetNTT.unique_run _ _ _ _ _ _ e
    (S54F.Row.run_spec (fun _ _ => le_rfl) (fun _ _ => trivial)) ci
    (ci.isLt.trans_eq (foldShape l).1.symm) n ?_).trans (chain_entry t.vals l tr lf ci n hn)
  rwa [paired_top]

theorem ends_eq (l : Fin 4) (tr : TreeN l) :
    nodesL oracle (skSeedOf sk) l tr = leafVals t.vals l tr := by
  rw [nodesL, leafVals, ← map_finRange]
  refine List.map_congr_left fun lf _ => ?_
  have he (j : Nat) (hj : j < htL l) :
      (row l).endAt (cval oracle (skSeedOf sk) l tr lf) j =
        labelNode t.vals (endLabel l tr lf ⟨j,hj⟩) := by
    rw [Row.endAt, paired_top]
    exact chain_val sk t base l tr lf ⟨j,hj⟩ _ le_rfl
  have hs := (foldShape l).1
  rw [leafEnds, Row.roots, he _ (by omega), he _ (by omega), he _ (by omega)]
  rfl

theorem active_ends (h : Hash) (seed : BitVec 128) {l : Nat} (_hl : l < 4)
    (tree : Nat) (a : Option Nat) :
    (evalWithAnswerFn h (PairedVerify.NewRow.htLeavesM seed l tree a)).1 = nodesL h seed l tree := by
  rw [PairedVerify.NewRow.htLeavesM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, eval_seqM_range,
    evalWithAnswerFn_pure]
  rw [List.map_map]
  exact List.map_congr_left fun x _ => congrArg Prod.fst (PairedVerify.NewRow.eval_leaf h seed l tree x _)

theorem eval_htLeavesM (l : Fin 4) (tr : TreeN l.val) (a : Option Nat) :
    (evalWithAnswerFn oracle (PairedVerify.NewRow.htLeavesM (skSeedOf sk) l.val tr.val a)).1 = leafVals t.vals l tr :=
  (active_ends _ _ l.isLt _ _).trans (ends_eq sk t base l tr)

end ShrincsGolfCandidate.S2769.Red.PkACD
