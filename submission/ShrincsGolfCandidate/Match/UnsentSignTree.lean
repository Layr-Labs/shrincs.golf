import ShrincsGolfCandidate.Match.UnsentSignFts
import ShrincsGolfCandidate.Match.Bind

/-!
# The signer on the planted hash when three counters are not sent (`UnsentSignTree.lean`): few-time signature, trees

`signTreeM` in tree `l` fails exactly if the leaf above it has no word.
-/

namespace ShrincsGolfCandidate.S2769.Red.SignU

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2769.Red.PkACD (SiteAgrees coefsAt eval_coefsM eval_htLeavesM savedAt openedAt extractMids_savedAt)
open ShrincsGolfCandidate.S2795.Wire (wireHWots)
open ShrincsGolfCandidate.S2795.Scheme (hQuery searchSkipM evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Red (getD_map_range eval_searchSkipM searchV searchV_congr searchV_some)

theorem tops_eq (v : CircuitVals) (pos : PosN) : (List.range (nOwners (posU pos.val) 0)).map (topAt v pos 0) = ownerTops v pos := by
  unfold ownerTops
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < nOwners (posU pos.val) 0 := by simpa using h1
  rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_finRange]
  unfold topAt; rw [dif_pos ⟨Nat.succ_pos 14, hi⟩]; rfl

theorem decodeHWotsTarget_ok {l t : Nat} (hl : l < 4) {a : BitVec 256} {ds : List Nat} (h : decodeHWotsTarget l t a = some ds) : WotsOK l ds := by
  unfold decodeHWotsTarget at h
  split at h
  · rename_i v c e
    split_ifs at h
    exact Option.some.inj h ▸ (Bind.decode_spec hl e).1
  · cases h

/-- Every layer: counter 0, and the word of the search in the tree below (layer 0: the few-time top). -/
theorem wordsOf_eq (sr : SrchTab) (raw : CtrTab) (f : WotsLeaf) : wordsOf sr raw f = (wordU (skipOK f.l.val) (stream (sr f.sub)) f).map fun ds => (0, ds) := rfl
theorem wordsOf_zero (sr : SrchTab) (raw : CtrTab) {f : WotsLeaf} (_h : f.l.val = 0) :
    wordsOf sr raw f = (wordU (skipOK f.l.val) (stream (sr f.sub)) f).map fun ds => (0, ds) := rfl
theorem wordsOf_up (sr : SrchTab) (raw : CtrTab) {f : WotsLeaf} (_h : f.l.val ≠ 0) :
    wordsOf sr raw f = (wordU (skipOK f.l.val) (stream (sr f.sub)) f).map fun ds => (0, ds) := rfl

theorem wordsOf_ok {sr : SrchTab} {raw : CtrTab} {f : WotsLeaf} {x : Nat × List Nat} (e : wordsOf sr raw f = some x) :
    WotsOK f.l.val x.2 ∧ startsOf f.l.val x.2 ≤ START_MAX := by
  rw [wordsOf_eq] at e
  obtain ⟨ds, hd, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨h3, _, _, -, -, h2⟩ := wordU_spec ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩ hd
  exact ⟨decodeHWotsTarget_ok f.l.isLt h2, (of_decide_eq_true h3).1⟩
theorem words_digit {sr : SrchTab} {raw : CtrTab} {f : WotsLeaf} {x : Nat × List Nat} (hx : wordsOf sr raw f = some x) (c : Nat) : x.2.getD c 0 ≤ htW f.l.val - 1 := by
  have h := (wordsOf_ok hx).1
  by_cases hc : c < x.2.length
  · rw [List.getD_eq_getElem _ _ hc]; have := h.2.1 _ (List.getElem_mem hc); omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.zero_le _

/-- What the signer keeps of the top tree. -/
noncomputable def topOf (w : Plant) : Top := ⟨(pairOf (w.sr topTree) topTree).getD default⟩

/-- The `TreeSignOut` produced by layer `l` (`l < 3`) when the leaf above has word `dsUp`. -/
noncomputable def treeOutOf (w : Plant) (p : HTPos) {l : Nat} (hl : l < 3) (dsUp : List Nat) : TreeSignOut :=
  let f := wotsLeafAt ⟨l, by omega⟩ p
  let q := (pairA (w.sr (.ht f.l f.tree)) (.ht f.l f.tree)).getD default
  ⟨q, some (savedAt w.vals f.l f.tree f.leaf), dsUp⟩

/-- The `TreeCache` produced by layer `l` (`l < 3`) when the leaf above has word `dsUp`. -/
noncomputable def treeCacheOf (w : Plant) (p : HTPos) {l : Nat} (hl : l < 3) (dsUp : List Nat) : TreeCache :=
  let f := wotsLeafAt ⟨l, by omega⟩ p
  ⟨(pairA (w.sr (.ht f.l f.tree)) (.ht f.l f.tree)).getD default, dsUp⟩

theorem treeOutOf_auth0 (w : Plant) (p : HTPos) {l : Nat} (hl : l < 3) (dsUp : List Nat) :
    (authPath l (p.leafAt l) (treeOutOf w p hl dsUp).pair).1.getD 0 0 = auth0Node w.sr (wotsLeafAt ⟨l, by omega⟩ p) := rfl

theorem treeCacheOf_auth0 (w : Plant) (p : HTPos) {l : Nat} (hl : l < 3) (dsUp : List Nat) :
    (authPath l (p.leafAt l) (treeCacheOf w p hl dsUp).pair).1.getD 0 0 = auth0Node w.sr (wotsLeafAt ⟨l, by omega⟩ p) := rfl

theorem eval_openLayerM {w : Plant} {pa : PrfTab} (hpa : pa ∈ support (prfGiven w)) (pm : MsgTab) (raw : CtrTab) (base : Hash)
    (p : HTPos) {l : Nat} (hl : l < 3) (t : TreeSignOut) (ds : List Nat)
    (hp : t.pair = (pairA (w.sr (.ht ⟨l, by omega⟩ (wotsLeafAt ⟨l, by omega⟩ p).tree)) (.ht ⟨l, by omega⟩ (wotsLeafAt ⟨l, by omega⟩ p).tree)).getD default)
    (hsv : ∀ sv, t.saved = some sv → sv = savedAt w.vals ⟨l, by omega⟩ (wotsLeafAt ⟨l, by omega⟩ p).tree (wotsLeafAt ⟨l, by omega⟩ p).leaf)
    (hd : ∀ c < htL l, ds.getD c 0 ≤ htW l - 1) :
    evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (openLayerM (skSeedOf w.key) p l t ds) =
      layerOut w (wotsLeafAt ⟨l, by omega⟩ p) (0, ds) := by
  have hv := PlantU.tab_vals hpa pm raw
  have S := PlantU.sites w.key (w.tab pa pm raw) base
  have hst := PlantU.starts w.key (w.tab pa pm raw) base ⟨l, by omega⟩ (wotsLeafAt ⟨l, by omega⟩ p).tree
  rw [hv] at S hst
  unfold openLayerM
  cases hs : t.saved with
  | some sv =>
    dsimp only
    rw [evalWithAnswerFn_pure, hsv sv hs,
      show extractMids l (savedAt w.vals ⟨l, by omega⟩ (wotsLeafAt ⟨l, by omega⟩ p).tree (wotsLeafAt ⟨l, by omega⟩ p).leaf) ds =
        openedAt w.vals (wotsLeafAt ⟨l, by omega⟩ p).l (wotsLeafAt ⟨l, by omega⟩ p).tree (wotsLeafAt ⟨l, by omega⟩ p).leaf ds from extractMids_savedAt .., hp]
    unfold layerOut
    have hne3 : (wotsLeafAt ⟨l, by omega⟩ p).l.val ≠ 3 := by change l ≠ 3; omega
    simp only [hne3, ↓reduceIte]; rfl
  | none =>
    dsimp only
    have hopen := PkACD.eval_htLeafOpenM S ⟨l, by omega⟩ (wotsLeafAt ⟨l, by omega⟩ p).tree (wotsLeafAt ⟨l, by omega⟩ p).leaf
      (coefsAt (planted w.key (w.tab pa pm raw) base) (skSeedOf w.key) l (htTree l p.nat) (p.leafAt l / 4)) ds
      (fun c => (hst (wotsLeafAt ⟨l, by omega⟩ p).leaf c).symm) hd
    change evalWithAnswerFn (planted w.key (w.tab pa pm raw) base)
      (htLeafOpenM l (htTree l p.nat) (p.leafAt l)
        (coefsAt (planted w.key (w.tab pa pm raw) base) (skSeedOf w.key) l (htTree l p.nat) (p.leafAt l / 4)) ds) = _ at hopen
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
      eval_coefsM (planted w.key (w.tab pa pm raw) base) (skSeedOf w.key) l (htTree l p.nat) (p.leafAt l / 4),
      hopen, hp]
    unfold layerOut
    have hne3 : (wotsLeafAt ⟨l, by omega⟩ p).l.val ≠ 3 := by change l ≠ 3; omega
    simp only [hne3, ↓reduceIte]; rfl

section
variable {w : Plant} {pa : PrfTab} (hpa : pa ∈ support (prfGiven w)) (pm : MsgTab) (raw : CtrTab) (base : Hash)

theorem guardStarts (pos : PosN) (sk : SecretKey) : GuardStarts (planted sk (w.tab pa pm raw) base) (skSeedOf sk) (w.tab pa pm raw).vals pos := fun o x => by
  have e := planted_prf sk (w.tab pa pm raw) base (.guard pos o ⟨x.val / 2, by omega⟩)
  change (w.tab pa pm raw (.prf (.guard pos o ⟨x.val / 2, by omega⟩))).extractLsb' _ _ = _
  rw [← e]; rfl

include hpa

/-- **Tree `l`, 2 down to 0**: it fails exactly if the leaf above it has no word. -/
theorem eval_signTree (p : HTPos) {l : Nat} (hl : l < 3) (auth0Up : Node)
    (hu : auth0Up = auth0Node w.sr (wotsLeafAt ⟨l + 1, by omega⟩ p)) :
    evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signTreeM (skSeedOf w.key) p l auth0Up) =
      (wordsOf w.sr raw (wotsLeafAt ⟨l + 1, by omega⟩ p)).elim (.inl (l + 1)) (fun x => .inr (treeOutOf w p hl x.2)) := by
  have hv := PlantU.tab_vals hpa pm raw
  have S := PlantU.sites w.key (w.tab pa pm raw) base
  have hst := PlantU.starts w.key (w.tab pa pm raw) base ⟨l, by omega⟩ (wotsLeafAt ⟨l, by omega⟩ p).tree
  have U := PlantU.unsent w.key (w.tab pa pm raw) base (wotsLeafAt ⟨l + 1, by omega⟩ p) (Nat.succ_ne_zero l)
  have V := fun q => PlantU.word w.key (w.tab pa pm raw) base (wotsLeafAt ⟨l + 1, by omega⟩ p) (Nat.succ_ne_zero l) (p := q)
  rw [hv] at S hst U
  rw [show (w.tab pa pm raw).sr = w.sr from rfl] at U V
  generalize planted w.key (w.tab pa pm raw) base = h at S hst U V ⊢
  have hf : p.leafAt l < htN l := (wotsLeafAt ⟨l, by omega⟩ p).leaf.isLt
  have hL := eval_htLeavesM S (skSeedOf w.key) ⟨l, by omega⟩ (wotsLeafAt ⟨l, by omega⟩ p).tree (some (p.leafAt l)) hst
  have hL' : evalWithAnswerFn h (htLeavesM (skSeedOf w.key) l (htTree l p.nat) (some (p.leafAt l))) =
      (tipsVals w.vals ⟨l, by omega⟩ (wotsLeafAt ⟨l, by omega⟩ p).tree,
       savedAt w.vals ⟨l, by omega⟩ (wotsLeafAt ⟨l, by omega⟩ p).tree (wotsLeafAt ⟨l, by omega⟩ p).leaf) := by
    exact hL.trans (by dsimp only; rw [dif_pos hf]; rfl)
  have hc : (auth0Strip (l + 1) auth0Up).2 = auth0CarryOf w.sr (wotsLeafAt ⟨l + 1, by omega⟩ p) := by rw [hu]; rfl
  have es : pairA (w.sr (.ht ⟨l, by omega⟩ (wotsLeafAt ⟨l, by omega⟩ p).tree)) (.ht ⟨l, by omega⟩ (wotsLeafAt ⟨l, by omega⟩ p).tree) =
      pairU (skipOK (l + 1)) (stream (w.sr (wotsLeafAt ⟨l + 1, by omega⟩ p).sub)) (wotsLeafAt ⟨l + 1, by omega⟩ p) := by
    rw [← sub_succ p hl]; exact pairA_some (sub_up _)
  have hs := wordU_isSome (wotsLeafAt ⟨l + 1, by omega⟩ p) (stream (w.sr (wotsLeafAt ⟨l + 1, by omega⟩ p).sub))
  have hR := search_real w.vals w.sr p hl
  unfold signTreeM
  rw [evalWithAnswerFn_bind, hL', evalWithAnswerFn_bind]
  rw [hc, hR, show evalWithAnswerFn h (realU (skipOK (l + 1)) w.vals w.sr (wotsLeafAt ⟨l + 1, by omega⟩ p)) = _ from U, wordsOf_eq]
  have es' : pairA (w.sr (.ht (wotsLeafAt ⟨l, by omega⟩ p).l (wotsLeafAt ⟨l, by omega⟩ p).tree)) (.ht (wotsLeafAt ⟨l, by omega⟩ p).l (wotsLeafAt ⟨l, by omega⟩ p).tree) =
      pairU (skipOK (wotsLeafAt ⟨l + 1, by omega⟩ p).l.val) (stream (w.sr (wotsLeafAt ⟨l + 1, by omega⟩ p).sub)) (wotsLeafAt ⟨l + 1, by omega⟩ p) := es
  clear es U hL hL' hR
  generalize pairU (skipOK (wotsLeafAt ⟨l + 1, by omega⟩ p).l.val) (stream (w.sr (wotsLeafAt ⟨l + 1, by omega⟩ p).sub)) (wotsLeafAt ⟨l + 1, by omega⟩ p) = z at hs es' V ⊢
  rcases z with _ | q
  · rw [Option.isSome_eq_false_iff.1 hs |> Option.isNone_iff_eq_none.1]; rfl
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
    have V' := V q rfl
    rw [hx] at V' ⊢
    dsimp only
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
    have V'' : decodeHWotsTarget (l + 1) (auth0CarryOf w.sr (wotsLeafAt ⟨l + 1, by omega⟩ p)) (h (wireHWots (l + 1) (htTree (l + 1) p.nat) (p.leafAt (l + 1)) 0 q.1.val q.2.val)) = some x := V'
    rw [V'']
    unfold treeOutOf
    dsimp only
    rw [es']
    rfl
end

end ShrincsGolfCandidate.S2769.Red.SignU
