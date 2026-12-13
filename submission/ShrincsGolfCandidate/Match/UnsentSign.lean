import ShrincsGolfCandidate.Match.UnsentSignTree
import ShrincsGolfCandidate.Match.RedPlantOver4

/-!
# The signer on the planted hash when three counters are not sent (`UnsentSign.lean`)

`eval_sign_planted` is E2 of `RedBillDet7.lean`. `eval_attempt`: an attempt fails at the first leaf, from below, that has no word. The lists of failed leaves hold only leaves
without a word, so a skipped digest is not alive.

**2,760**: layer 0 has no counter search; the few-time top offers its pairs (`ftsOfferM`). On the plant it returns the word of the table (`eval_offer`,
from `eval_unsent_planted` and `eval_word_planted` at the leaf of layer 0), so `Zero0` holds (`zero0_planted`).
-/

namespace ShrincsGolfCandidate.S2769.Red.SignU

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2769.Red.PkACD (coefsAt eval_coefsM eval_htLeafM openedAt)
open ShrincsGolfCandidate.S2795.Wire (wireHMsg wirePrfMsg wireHWots)
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Red (eval_searchSkipM)

section
open ShrincsGolfCandidate.S2795.Red (asked asked_bind asked_pure eval_seqM_range getD_map_range)
open ShrincsGolfCandidate.S2795.Scheme (seqM)

/-- A middle round visits each child once, in order, even when some top pairs coincide. -/
theorem asked_merge_row (h : Hash) (pos r : Nat) (tops : List (Node × Node)) (hr : 2 ≤ r ∧ r < 14) :
    asked h (ftsMergeRowM pos r tops) =
      (List.range 512).flatMap fun t => asked h (ftsGroupM pos r t (tops.getD t 0)) := by
  have calls (f : Nat → OracleComp HashSpec (List Node)) : ∀ n i,
      asked h (seqM f n i) = (List.range' i n).flatMap (fun t => asked h (f t)) := by
    intro n
    induction n with
    | zero => intro i; rfl
    | succ n ih =>
      intro i
      rw [seqM, asked_bind, asked_bind, asked_pure, List.append_nil, ih, List.range'_succ,
        List.flatMap_cons]
  rw [ftsMergeRowM, if_pos hr, calls, List.range_eq_range']

/-- Middle-round owners read the completed row without issuing any more merge calls. -/
theorem asked_leaves_middle (h : Hash) (seed : BitVec 128) (pos r ow : Nat)
    (tops : List (Node × Node)) (mg : List (List Node)) (e : Nat) (hr : 2 ≤ r ∧ r < 14) :
    asked h (ftsLeavesM seed pos r ow tops mg e) = [] := by
  rw [ftsLeavesM, if_neg hr.2.ne, if_pos hr.1, asked_pure]

/-- Run one signer pass, then verify every lane of a child against the same lazy cache.
Both shared and ordinary groups agree, for arbitrary initial cache contents. -/
theorem lazy_row_all (cache : HashSpec.QueryCache) (pos r : Nat) (tops : List (Node × Node))
    (hr : 2 ≤ r ∧ r < 14) (t : Fin 512) :
    let run : OracleComp HashSpec (List Node × List Node) := do
      let row ← ftsMergeRowM pos r tops
      let checks ← seqM (fun j => ftsVerifyMergeM pos r (smOwner t.val j) (t.val % 8)
        (tops.getD t.val 0)) 8 0
      pure (row.getD t.val [], checks)
    Pr[fun z => z.1.1 = z.1.2 | (simulateQ HashSpec.randomOracle run).run cache] = 1 := by
  intro run
  refine (probEvent_eq_one_simulateQ_randomOracle_run_iff run cache
    (fun z => z.1 = z.2)).2 fun h _ => ?_
  simp only [run, evalWithAnswerFn_bind, ftsMergeRowM, if_pos hr, eval_seqM_range,
    evalWithAnswerFn_pure, getD_map_range _ _ t.isLt]
  apply List.ext_getElem
  · unfold ftsGroupM
    split <;> simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_seqM_range,
      List.length_map, List.length_range]
  intro j hj hj'
  have hj8 : j < 8 := by simpa using hj'
  have ht := t.isLt
  have hw : roundL r = 3 := by simp [CodeW.roundL, Nat.not_lt.mpr hr.1, hr.2]
  have ho : smOwner t.val j < 512 := by unfold smOwner; omega
  have hx : t.val % 8 < 2 ^ roundL r := by rw [hw]; exact Nat.mod_lt _ (by decide)
  have hc : child r (smOwner t.val j) (t.val % 8) = t.val := by
    unfold CodeW.child smOwner
    rw [hw]
    omega
  have hl : smLane (smOwner t.val j) = j := by unfold smLane smOwner; omega
  rw [← List.getD_eq_getElem _ 0 hj, List.getElem_map, List.getElem_range]
  have e := Corr.group_lane h (pos := pos) (tops.getD t.val 0) hr.1 hr.2 ho hx
  rw [hc, hl] at e
  exact e

end

theorem mkSig_congr (r : MRVal) (p : HTPos) (f : FtsOut) {o o' : Nat → LayerOut} (h : ∀ l < 4, o l = o' l) : mkSig r p f o = mkSig r p f o' := by
  have hs : sentNodes f o = sentNodes f o' := by
    unfold sentNodes; rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  have hc : (fun l : Fin 4 => (o l.val).ctr) = fun l => (o' l.val).ctr := funext fun l => by rw [h _ l.isLt]
  have ha : (fun l : Fin 4 => (auth0Strip l.val ((o l.val).path.getD 0 0)).1) = fun l => (auth0Strip l.val ((o' l.val).path.getD 0 0)).1 :=
    funext fun l => by rw [h _ l.isLt]
  unfold mkSig
  rw [hs, hc, ha, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  congr 1
  funext t
  split_ifs with ht
  · rw [h _ ht]
  · rfl

theorem leaf3_eq {p q : HTPos} (h : p.lf3.val = q.lf3.val) : wotsLeafAt 3 p = wotsLeafAt 3 q := by
  have e : (wotsLeafAt 3 p).tree = (wotsLeafAt 3 q).tree :=
    Fin.ext ((Nat.lt_one_iff.1 (wotsLeafAt 3 p).tree.isLt).trans (Nat.lt_one_iff.1 (wotsLeafAt 3 q).tree.isLt).symm)
  have e' : (wotsLeafAt 3 p).leaf = (wotsLeafAt 3 q).leaf := Fin.ext h
  exact congrArg₂ (fun t l => (⟨3, t, l⟩ : WotsLeaf)) e e'
theorem leaf2_eq {p q : HTPos} (h3 : p.lf3.val = q.lf3.val) (h2 : p.lf2.val = q.lf2.val) : wotsLeafAt 2 p = wotsLeafAt 2 q := by
  have ht : ∀ p : HTPos, htTree 2 p.nat = p.lf3.val := fun p => by
    have h0 : p.lf0.val < 512 := p.lf0.isLt
    have h1 : p.lf1.val < 1024 := lt_of_lt_of_le p.lf1.isLt (by decide)
    have h2 : p.lf2.val < 512 := p.lf2.isLt
    simp only [htTree, HTPos.nat, htBitOffset, htHeight]; omega
  have e : (wotsLeafAt 2 p).tree = (wotsLeafAt 2 q).tree := Fin.ext ((ht p).trans (h3.trans (ht q).symm))
  have e' : (wotsLeafAt 2 p).leaf = (wotsLeafAt 2 q).leaf := Fin.ext h2
  exact congrArg₂ (fun t l => (⟨2, t, l⟩ : WotsLeaf)) e e'

theorem carry_top (w : Plant) : (fun lf3 => (authTopStrip (topSib (topOf w) lf3)).2) = l3CarryOf w.sr := by
  have drop (n : List Node) (p : VT × VT) (c : Sparse.Cache) (lf : Nat) :
      (authTopStrip (topSib ⟨n, p, c⟩ lf)).2 = (authTopStrip (topSib ⟨[], p, []⟩ lf)).2 :=
    congrArg (fun x => (authTopStrip x).2) (topSib_nds n [] p lf)
  funext lf
  unfold l3CarryOf topOf
  exact drop _ _ _ lf

/-- The first layer, from below, whose leaf on the route of `p` has no word. -/
def failAt (W : CWords) (p : HTPos) : Option (Fin 4) := (List.finRange 4).find? fun l => (W (wotsLeafAt l p)).isNone
theorem failAt_some {W : CWords} {p : HTPos} {l : Fin 4} (h : failAt W p = some l) : W (wotsLeafAt l p) = none := by
  have := List.find?_some h; simpa using this
theorem failAt_none {W : CWords} {p : HTPos} (h : failAt W p = none) : AliveAt W p := fun l => by
  have := List.find?_eq_none.1 h l (List.mem_finRange l); simpa [Option.isSome_iff_ne_none] using this
theorem failAt_eq (W : CWords) (p : HTPos) : failAt W p = if (W (wotsLeafAt 0 p)).isNone then some 0 else if (W (wotsLeafAt 1 p)).isNone then some 1 else
    if (W (wotsLeafAt 2 p)).isNone then some 2 else if (W (wotsLeafAt 3 p)).isNone then some 3 else none := by
  change [(0 : Fin 4), 1, 2, 3].find? _ = _
  simp only [List.find?_cons, List.find?_nil]
  split_ifs with h0 h1 h2 h3 <;> simp [*]

/-- What a tree returns, if the leaf above has the word `X`. -/
def stepOut (c : Nat) (L : LayerOut) (X : Option (Nat × List Nat)) : Nat ⊕ (LayerOut × List Nat) := match X with | none => .inl c | some y => .inr (L, y.2)
/-- The layer of leaf `l` on the route of `p`. -/
noncomputable def lay (w : Plant) (p : HTPos) (l : Nat) (x : Nat × List Nat) : LayerOut := if h : l < 4 then layerOut w (wotsLeafAt ⟨l, h⟩ p) x else ⟨0, 0, [], [], 0⟩

theorem lay_eq (w : Plant) (p : HTPos) (l : Fin 4) (x : Nat × List Nat) : lay w p l.val x = layerOut w (wotsLeafAt l p) x := dif_pos l.isLt

/-- The branches of an attempt. `X0` is the word of leaf 0, and `F` the few-time part of the signature. -/
theorem attempt_run (h : Hash) (seed : BitVec 128) (t3 : Top) (r : MRVal) (g : GoodDigest) (F : FtsOut) (s0 s1 s2 s3 : Pre) (X0 X1 X2 X3 : Option (Nat × List Nat))
    (L : Nat → Nat × List Nat → LayerOut) (e0 : evalWithAnswerFn h (sibM seed t3 g.pos 0) = s0)
    (e1 : evalWithAnswerFn h (sibM seed t3 g.pos 1) = s1) (e2 : evalWithAnswerFn h (sibM seed t3 g.pos 2) = s2) (e3 : evalWithAnswerFn h (sibM seed t3 g.pos 3) = s3)
    (hf : evalWithAnswerFn h (ftsOfferM seed g s0.nd) = X0.map fun x => (F, x.2))
    (t0 : ∀ x, X0 = some x → evalWithAnswerFn h (signTreeM seed g.pos 0 0 s0 s1 x.2) = stepOut 1 (L 0 x) X1)
    (t1 : ∀ x, X1 = some x → evalWithAnswerFn h (signTreeM seed g.pos 1 0 s1 s2 x.2) = stepOut 2 (L 1 x) X2)
    (t2 : ∀ x, X2 = some x → evalWithAnswerFn h (signTreeM seed g.pos 2 0 s2 s3 x.2) = stepOut 3 (L 2 x) X3)
    (h3 : ∀ x, X3 = some x → evalWithAnswerFn h (signTopM seed t3 g.pos x.2) = L 3 x) :
    evalWithAnswerFn h (signAttemptM seed t3 r g) = if X0.isNone then .inl 0 else if X1.isNone then .inl 1 else if X2.isNone then .inl 2 else if X3.isNone then .inl 3 else
      .inr (encodeSig (mkSig r g.pos F fun l => [L 0 (X0.getD (0, [])), L 1 (X1.getD (0, [])), L 2 (X2.getD (0, [])), L 3 (X3.getD (0, []))].getD l (L 3 (X3.getD (0, []))))) := by
  unfold signAttemptM
  simp only [evalWithAnswerFn_bind, e0, hf]
  rcases X0 with _ | x0
  · simp
  simp only [Option.map_some, evalWithAnswerFn_bind, e1, t0 x0 rfl]
  rcases X1 with _ | x1
  · simp [stepOut]
  dsimp only [stepOut]
  simp only [evalWithAnswerFn_bind, e2, t1 x1 rfl]
  rcases X2 with _ | x2
  · simp [stepOut]
  dsimp only [stepOut]
  simp only [evalWithAnswerFn_bind, e3, t2 x2 rfl]
  rcases X3 with _ | x3
  · simp [stepOut]
  dsimp only [stepOut]
  simp only [evalWithAnswerFn_bind, h3 x3 rfl, evalWithAnswerFn_pure, Option.isNone_some, Bool.false_eq_true, if_false, Option.getD_some]

section
variable {w : Plant} {pa : PrfTab} (hpa : pa ∈ support (prfGiven w)) (pm : MsgTab) (raw : CtrTab) (base : Hash)

attribute [local irreducible] leafVals pairOf in
theorem layerOut_top (p : HTPos) (x : Nat × List Nat) : layerOut w (wotsLeafAt 3 p) x =
    ⟨x.1, (authPath 3 (p.leafAt 3) (topOf w).nds (topOf w).pair).2, openedAt w.vals 3 ⟨0, by decide⟩ (wotsLeafAt 3 p).leaf x.2,
      (authPath 3 (p.leafAt 3) (topOf w).nds (topOf w).pair).1, (0, 0)⟩ := by
  have etr : (wotsLeafAt 3 p).tree = (⟨0, by decide⟩ : TreeN (3 : Fin 4).val) := Fin.ext (Nat.lt_one_iff.1 (wotsLeafAt 3 p).tree.isLt)
  have e : (⟨3, (wotsLeafAt 3 p).tree, (wotsLeafAt 3 p).leaf⟩ : WotsLeaf) = ⟨3, ⟨0, by decide⟩, (wotsLeafAt 3 p).leaf⟩ := congrArg (fun t => (⟨3, t, (wotsLeafAt 3 p).leaf⟩ : WotsLeaf)) etr
  change layerOut w ⟨3, (wotsLeafAt 3 p).tree, (wotsLeafAt 3 p).leaf⟩ x = _
  rw [e]
  have ep : pairA (w.sr (.ht 3 ⟨0, by decide⟩)) (.ht 3 ⟨0, by decide⟩) = pairOf (w.sr topTree) topTree := pairA_none up_top
  unfold layerOut
  dsimp only
  rw [ep, if_pos (show (3 : Fin 4).val = 3 from rfl)]
  rfl

/-- Counter 0 at layers 1 to 3. -/
theorem words_ctr {sr : SrchTab} {f : WotsLeaf} (h0 : f.l.val ≠ 0) {x : Nat × List Nat} (hx : wordsOf sr raw f = some x) : x = (0, x.2) := by
  rw [wordsOf_up _ _ h0] at hx
  obtain ⟨ds, -, rfl⟩ := Option.map_eq_some_iff.1 hx; rfl

/-- **Layer 0 of the plant**: the few-time top of the planted signer, which offers its pairs to the message hash of leaf 0, returns the word of the table
with the few-time part `ftsOut w g`, and that word has counter 0. Proved below (`zero0_planted`). -/
def Zero0 (w : Plant) (pa : PrfTab) (pm : MsgTab) (raw : CtrTab) (base : Hash) : Prop := ∀ g : GoodDigest,
  evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (ftsOfferM (skSeedOf w.key) g (labelNode w.vals (.inr (auth0Site (wotsLeafAt 0 g.pos))))) =
    (wordsOf w.sr raw (wotsLeafAt 0 g.pos)).map (fun x => (ftsOut w g, x.2)) ∧ ∀ x, wordsOf w.sr raw (wotsLeafAt 0 g.pos) = some x → x.1 = 0

/-- **The signer's search in the few-time top is `realU` of leaf 0**, once the owner tops have their honest values. As `search_real` for trees 0 to 2. -/
theorem search_real0 (v : CircuitVals) (p : HTPos) :
    fullU (upCtx (ftsCtx p.nat (ownerTops v (posFin p))) p.uLog 0 (htTree 0 p.nat) (p.leafAt 0))
      (accU (skipOK 0) 0 (auth0Strip 0 (labelNode v (.inr (auth0Site (wotsLeafAt 0 p))))).2) (ftsShape p.uLog) p.uLog =
    realU (skipOK (wotsLeafAt 0 p).l.val) v (wotsLeafAt 0 p) := by
  rw [← posULog_nat p]
  unfold realU ctxU
  rw [sub_zero]
  rfl

include hpa

/-- **Layer 0**: the planted few-time top offers its pairs and returns the word of the table, with the few-time part `ftsOut`. -/
theorem eval_offer (g : GoodDigest) :
    evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (ftsOfferM (skSeedOf w.key) g (labelNode w.vals (.inr (auth0Site (wotsLeafAt 0 g.pos))))) =
      (wordsOf w.sr raw (wotsLeafAt 0 g.pos)).map (fun x => (ftsOut w g, x.2)) := by
  have hv := PlantU.tab_vals hpa pm raw
  have h1 := eval_ftsRoundsM (PlantU.sites w.key (w.tab pa pm raw) base) (skSeedOf w.key) g (guardStarts pm raw base (posFin g.pos) w.key) 15 le_rfl [] (fun h => absurd h (lt_irrefl 15)) (by decide)
  have hU : posU (posFin g.pos).val = g.pos.U := posU_nat g.pos
  have ht : (List.range g.pos.U).map (topAt (w.tab pa pm raw).vals (posFin g.pos) 0) = ownerTops (w.tab pa pm raw).vals (posFin g.pos) := by
    rw [← tops_eq, hU]; rfl
  have U := eval_unsent_planted w.key (w.tab pa pm raw) base (wotsLeafAt 0 g.pos)
  have V := fun q => eval_word_planted w.key (w.tab pa pm raw) base (wotsLeafAt 0 g.pos) (p := q)
  rw [hv, show (w.tab pa pm raw).sr = w.sr from rfl] at U V
  have hR := search_real0 w.vals g.pos
  have es : pairA (w.sr (.fts (posFin g.pos))) (.fts (posFin g.pos)) =
      pairU (skipOK (wotsLeafAt 0 g.pos).l.val) (stream (w.sr (wotsLeafAt 0 g.pos).sub)) (wotsLeafAt 0 g.pos) := by
    rw [← sub_zero g.pos]; exact pairA_some (sub_up _)
  have hs := wordU_isSome (wotsLeafAt 0 g.pos) (stream (w.sr (wotsLeafAt 0 g.pos).sub))
  have he : ∀ r d, edgeAt w.vals (posFin g.pos) r (g.owner r) (g.ch.leaf r) (g.ch.digits r) d = edgeOut w.vals g r d := fun r d => by
    unfold edgeAt edgeOut edgeVal
    dsimp only
    by_cases h : r < 15 ∧ g.owner r < nOwners (posU (posFin g.pos).val) r ∧ d < roundL r
    · rw [dif_pos ⟨h.1, h.2⟩]
      by_cases hi : g.ch.leaf r / 2 ^ (roundL r - 1 - d) ^^^ 1 < 2 ^ (d + 1)
      · rw [dif_pos ⟨hi, Nat.sub_le _ _⟩, dif_pos ⟨h.1, h.2.1, h.2.2, hi⟩]
      · rw [dif_neg fun a => hi a.1, dif_neg fun a => hi a.2.2.2]
    · rw [dif_neg fun a => h ⟨a.1, a.2⟩, dif_neg fun a => h ⟨a.1, a.2.1, a.2.2.1⟩]
  have hF : ∀ q, pairA (w.sr (.fts (posFin g.pos))) (.fts (posFin g.pos)) = some q →
      (⟨nodesOf q, guardVal w.vals (posFin g.pos) (g.owner 14) (g.ch.leaf 14) (19 - (g.ch.digits 14).getD 2 0),
        (List.range 15).flatMap fun r => (List.range (roundL r)).map (edgeAt w.vals (posFin g.pos) r (g.owner r) (g.ch.leaf r) (g.ch.digits r)),
        (openPair q (route g.pos.uLog (g.owner 0))).1, (openPair q (route g.pos.uLog (g.owner 0))).2⟩ : FtsOut) = ftsOut w g := fun q hq => by
    unfold ftsOut
    dsimp only
    rw [hq, Option.getD_some]
    congr 1
    exact List.flatMap_congr fun r _ => List.map_congr_left fun d _ => he r d
  rw [ftsOfferM, evalWithAnswerFn_bind, show ROUNDS = 15 from rfl, h1]
  dsimp only
  rw [ht, hv, evalWithAnswerFn_bind, hR, U, wordsOf_eq]
  clear U hR h1 ht
  generalize pairU (skipOK (wotsLeafAt 0 g.pos).l.val) (stream (w.sr (wotsLeafAt 0 g.pos).sub)) (wotsLeafAt 0 g.pos) = z at hs es V ⊢
  rcases z with _ | q
  · rw [Option.isSome_eq_false_iff.1 hs |> Option.isNone_iff_eq_none.1]; rfl
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
    have V' := V q rfl
    rw [hx] at V' ⊢
    dsimp only
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
    have V'' : decodeHWotsTarget 0 (auth0Strip 0 (labelNode w.vals (.inr (auth0Site (wotsLeafAt 0 g.pos))))).2
        (planted w.key (w.tab pa pm raw) base (wireHWots 0 (htTree 0 g.pos.nat) (g.pos.leafAt 0) 0 q.1.val q.2.val)) = some x := V'
    rw [V'', ← hF q es]
    rfl

/-- **`Zero0` holds on the plant.** -/
theorem zero0_planted : Zero0 w pa pm raw base := fun g => ⟨eval_offer hpa pm raw base g, fun x hx => by
  rw [wordsOf_eq] at hx
  obtain ⟨ds, -, rfl⟩ := Option.map_eq_some_iff.1 hx
  rfl⟩

/-- **Layer 3.** -/
theorem eval_signTop (p : HTPos) {x : Nat × List Nat} (hx : wordsOf w.sr raw (wotsLeafAt 3 p) = some x) :
    evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signTopM (skSeedOf w.key) (topOf w) p x.2) = layerOut w (wotsLeafAt 3 p) x := by
  have hv := PlantU.tab_vals hpa pm raw
  have S := PlantU.sites w.key (w.tab pa pm raw) base
  have hst := PlantU.starts w.key (w.tab pa pm raw) base 3 ⟨0, by decide⟩
  rw [hv] at S hst
  generalize planted w.key (w.tab pa pm raw) base = h at S hst ⊢
  have h0 : x.1 = 0 := by
    rw [wordsOf_up _ _ (show (3 : Nat) ≠ 0 by decide)] at hx
    obtain ⟨ds, -, rfl⟩ := Option.map_eq_some_iff.1 hx; rfl
  have hc : evalWithAnswerFn h (Sparse.openM (p.leafAt 3) ((topOf w).cache.getD (p.leafAt 3) []) x.2) = _ :=
    PkACD.eval_open_top S hst (wotsLeafAt 3 p).leaf x.2 (words_digit hx)
  rw [layerOut_top, signTopM, evalWithAnswerFn_bind, hc, evalWithAnswerFn_pure, h0]

/-- `eval_signTree`, with the counter that the table holds. -/
theorem eval_tree_ctr (p : HTPos) (l l' : Fin 4) (hl : l'.val = l.val + 1) (up : Pre) (hu : up.nd = labelNode w.vals (.inr (auth0Site (wotsLeafAt l' p)))) {x : Nat × List Nat}
    (hx : wordsOf w.sr raw (wotsLeafAt l p) = some x) :
    evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signTreeM (skSeedOf w.key) p l.val x.1 (preOf w (planted w.key (w.tab pa pm raw) base) p l) up x.2) =
      stepOut l'.val (lay w p l.val x) (wordsOf w.sr raw (wotsLeafAt l' p)) := by
  obtain ⟨l, h4⟩ := l
  obtain ⟨l', h4'⟩ := l'
  obtain rfl : l' = l + 1 := hl
  have e : lay w p l x = layerOut w (wotsLeafAt ⟨l, h4⟩ p) x := dif_pos h4
  have E := eval_signTree hpa pm raw base p (by omega) x.1 up hu x.2 (words_digit hx)
  dsimp only
  rw [e]
  rcases h : wordsOf w.sr raw (wotsLeafAt ⟨l + 1, h4'⟩ p) with _ | y
  · rw [h] at E; exact E
  · rw [h] at E; exact E

/-- **One attempt**: the signature of the plant, or the first layer without a word. -/
theorem eval_attempt (hZ : Zero0 w pa pm raw base) (r : MRVal) (g : GoodDigest) :
    evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signAttemptM (skSeedOf w.key) (topOf w) r g) =
      match failAt (wordsOf w.sr raw) g.pos with
      | none => .inr (sigOf w (wordsOf w.sr raw) r g)
      | some l => .inl l.val := by
  have c := fun (l : Fin 4) (h0 : l.val ≠ 0) (x : Nat × List Nat) (hx : wordsOf w.sr raw (wotsLeafAt l g.pos) = some x) => congrArg Prod.fst (words_ctr raw h0 hx)
  have T1 := fun x (hx : wordsOf w.sr raw (wotsLeafAt 1 g.pos) = some x) => eval_tree_ctr hpa pm raw base g.pos 1 2 rfl (preOf w (planted w.key (w.tab pa pm raw) base) g.pos 2) rfl hx
  have T2 := fun x (hx : wordsOf w.sr raw (wotsLeafAt 2 g.pos) = some x) => eval_tree_ctr hpa pm raw base g.pos 2 3 rfl _ (eval_sib_top (w := w) (planted w.key (w.tab pa pm raw) base) g.pos) hx
  have R := attempt_run (planted w.key (w.tab pa pm raw) base) (skSeedOf w.key) (topOf w) r g (ftsOut w g) (preOf w (planted w.key (w.tab pa pm raw) base) g.pos 0)
    (preOf w (planted w.key (w.tab pa pm raw) base) g.pos 1) (preOf w (planted w.key (w.tab pa pm raw) base) g.pos 2) _
    (wordsOf w.sr raw (wotsLeafAt 0 g.pos)) (wordsOf w.sr raw (wotsLeafAt 1 g.pos)) (wordsOf w.sr raw (wotsLeafAt 2 g.pos)) (wordsOf w.sr raw (wotsLeafAt 3 g.pos)) (lay w g.pos)
    (eval_sib hpa pm raw base g.pos 0 (by decide) _) (eval_sib hpa pm raw base g.pos 1 (by decide) _)
    (eval_sib hpa pm raw base g.pos 2 (by decide) _) rfl (hZ g).1
    (fun x hx => by
      have := eval_tree_ctr hpa pm raw base g.pos 0 1 rfl (preOf w (planted w.key (w.tab pa pm raw) base) g.pos 1) rfl hx
      rw [(hZ g).2 x hx] at this; exact this)
    (fun x hx => by have := T1 x hx; rw [c 1 (by decide) x hx] at this; exact this)
    (fun x hx => by have := T2 x hx; rw [c 2 (by decide) x hx] at this; exact this) (fun x hx => eval_signTop hpa pm raw base g.pos hx)
  have M : sigOf w (wordsOf w.sr raw) r g = encodeSig (mkSig r g.pos (ftsOut w g) fun l => [lay w g.pos 0 ((wordsOf w.sr raw (wotsLeafAt 0 g.pos)).getD (0, [])),
      lay w g.pos 1 ((wordsOf w.sr raw (wotsLeafAt 1 g.pos)).getD (0, [])), lay w g.pos 2 ((wordsOf w.sr raw (wotsLeafAt 2 g.pos)).getD (0, [])),
      lay w g.pos 3 ((wordsOf w.sr raw (wotsLeafAt 3 g.pos)).getD (0, []))].getD l (lay w g.pos 3 ((wordsOf w.sr raw (wotsLeafAt 3 g.pos)).getD (0, [])))) := by
    refine congrArg encodeSig (mkSig_congr r g.pos _ fun l hl => ?_)
    rw [dif_pos hl]
    rcases l with _ | _ | _ | _ | l
    · exact (lay_eq w g.pos 0 _).symm
    · exact (lay_eq w g.pos 1 _).symm
    · exact (lay_eq w g.pos 2 _).symm
    · exact (lay_eq w g.pos 3 _).symm
    · omega
  rw [R, failAt_eq, M]
  split_ifs <;> rfl

attribute [local irreducible] decodeHMsg decodeHMsgTarget encodeSig in
set_option maxRecDepth 4000 in
/-- **The loop** returns the signature of the first usable digest. -/
theorem eval_loop (hZ : Zero0 w pa pm raw base) (m : Message) (r0 : MRVal) (s : Sig) : ∀ fuel trial rej b3 b2,
    (∀ p : HTPos, p.lf3.val ∈ b3 → wordsOf w.sr raw (wotsLeafAt 3 p) = none) → (∀ p : HTPos, (p.lf3.val, p.lf2.val) ∈ b2 → wordsOf w.sr raw (wotsLeafAt 2 p) = none) →
    evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signLoopM (skSeedOf w.key) m (topOf w) r0 fuel trial rej b3 b2) = some s →
    ∃ i g, trial ≤ i ∧ i < trial + fuel ∧ decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg (widen (rAtM r0 i)) m)) = some g ∧ AliveAt (wordsOf w.sr raw) g.pos ∧
      s = sigOf w (wordsOf w.sr raw) (rAtM r0 i) g ∧
      ∀ j, trial ≤ j → j < i → ∀ g', decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg (widen (rAtM r0 j)) m)) = some g' → ¬ AliveAt (wordsOf w.sr raw) g'.pos
  | 0, _, _, _, _, _, _, h => by rw [signLoopM, evalWithAnswerFn_pure] at h; cases h
  | fuel + 1, trial, rej, b3, b2, h3, h2, h => by
    rw [signLoopM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, planted_hMsg, carry_top] at h
    have next : ∀ rej' b3' b2', (∀ p : HTPos, p.lf3.val ∈ b3' → wordsOf w.sr raw (wotsLeafAt 3 p) = none) →
        (∀ p : HTPos, (p.lf3.val, p.lf2.val) ∈ b2' → wordsOf w.sr raw (wotsLeafAt 2 p) = none) →
        (∀ g', decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg (widen (rAtM r0 trial)) m)) = some g' → ¬ AliveAt (wordsOf w.sr raw) g'.pos) →
        evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signLoopM (skSeedOf w.key) m (topOf w) r0 fuel (trial + 1) rej' b3' b2') = some s →
        ∃ i g, trial ≤ i ∧ i < trial + (fuel + 1) ∧ decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg (widen (rAtM r0 i)) m)) = some g ∧ AliveAt (wordsOf w.sr raw) g.pos ∧
          s = sigOf w (wordsOf w.sr raw) (rAtM r0 i) g ∧
          ∀ j, trial ≤ j → j < i → ∀ g', decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg (widen (rAtM r0 j)) m)) = some g' → ¬ AliveAt (wordsOf w.sr raw) g'.pos := by
      intro rej' b3' b2' h3' h2' hn h'
      obtain ⟨i, g, a1, a2, a3, a4, a5, a6⟩ := eval_loop hZ m r0 s fuel (trial + 1) rej' b3' b2' h3' h2' h'
      refine ⟨i, g, by omega, by omega, a3, a4, a5, fun j j1 j2 => ?_⟩
      rcases Nat.eq_or_lt_of_le j1 with rfl | j1
      exacts [hn, a6 j j1 j2]
    have dead : ∀ {g : GoodDigest} {l : Fin 4}, wordsOf w.sr raw (wotsLeafAt l g.pos) = none → ¬ AliveAt (wordsOf w.sr raw) g.pos := fun {_ l} e a => by
      have := a l; rw [e] at this; cases this
    rcases hd : decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg (widen (rAtM r0 trial)) m)) with _ | g
    · rw [hd] at h
      exact next rej b3 b2 h3 h2 (fun g' e => by rw [hd] at e; cases e) h
    rw [hd] at h
    have only : ¬ AliveAt (wordsOf w.sr raw) g.pos →
        ∀ g', decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg (widen (rAtM r0 trial)) m)) = some g' → ¬ AliveAt (wordsOf w.sr raw) g'.pos := fun a g' e => by
      rw [hd] at e; exact Option.some.inj e ▸ a
    dsimp only at h
    by_cases hb : (b3.contains g.pos.lf3.val || b2.contains (g.pos.lf3.val, g.pos.lf2.val)) = true
    · rw [if_pos hb] at h
      refine next rej b3 b2 h3 h2 (only ?_) h
      simp only [Bool.or_eq_true, List.contains_iff_mem] at hb
      exact hb.elim (fun a => dead (h3 _ a)) fun a => dead (h2 _ a)
    · have ha := eval_attempt hpa pm raw base hZ (rAtM r0 trial) g
      rw [if_neg hb, evalWithAnswerFn_bind] at h
      rw [ha] at h
      rcases hz : failAt (wordsOf w.sr raw) g.pos with _ | l
      swap
      · rw [hz] at h
        have hl := failAt_some hz
        dsimp only at h
        rw [if_neg (show ¬ 3 < l.val by omega)] at h
        by_cases hc : rej + 1 > REJ_CAP
        · rw [if_pos hc] at h; cases h
        rw [if_neg hc] at h
        refine next _ _ _ (fun p hp => ?_) (fun p hp => ?_) (only (dead hl)) h
        · split_ifs at hp with h3l
          · rcases List.mem_cons.1 hp with e | hp
            · obtain rfl : l = 3 := Fin.ext h3l
              rw [leaf3_eq e]; exact hl
            · exact h3 p hp
          · exact h3 p hp
        · split_ifs at hp with h2l
          · rcases List.mem_cons.1 hp with e | hp
            · obtain rfl : l = 2 := Fin.ext h2l
              rw [leaf2_eq (Prod.ext_iff.1 e).1 (Prod.ext_iff.1 e).2]; exact hl
            · exact h2 p hp
          · exact h2 p hp
      · rw [hz] at h
        obtain rfl := Option.some.inj h
        exact ⟨trial, g, le_rfl, by omega, hd, failAt_none hz, rfl, fun j j1 j2 => by omega⟩

attribute [local irreducible] leafVals pairOf in
/-- E2. **The real signer** sends `sigOf` of the first usable digest, if every search succeeds. -/
theorem eval_sign_planted (hT : TreesOk w.sr) (hZ : Zero0 w pa pm raw base) {m : Message} {s : Sig} (h : evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signIdeal w.key m) = some s) :
    ∃ i g, i < M_FTS ∧ decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg (widen (rAtM (rOfAnsM (pm m)) i)) m)) = some g ∧ AliveAt (wordsOf w.sr raw) g.pos ∧
      s = sigOf w (wordsOf w.sr raw) (rAtM (rOfAnsM (pm m)) i) g ∧
      ∀ j < i, ∀ g', decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg (widen (rAtM (rOfAnsM (pm m)) j)) m)) = some g' → ¬ AliveAt (wordsOf w.sr raw) g'.pos := by
  have ht := PlantU.tree w.key (w.tab pa pm raw) base 3 ⟨0, by decide⟩ up_top none [] (fun _ _ => Nat.zero_le _) (fun _ hp => by cases hp)
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hT
  have hq' : pairOf ((w.tab pa pm raw).sr (.ht 3 ⟨0, by decide⟩)) (.ht 3 ⟨0, by decide⟩) = some q := hq
  rw [hq', PlantU.tab_vals hpa pm raw] at ht
  have sites := PlantU.sites w.key (w.tab pa pm raw) base
  have starts := PlantU.starts w.key (w.tab pa pm raw) base 3 ⟨0, by decide⟩
  rw [PlantU.tab_vals hpa pm raw] at sites starts
  have e3 : (⟨leafVals w.vals 3 ⟨0, by decide⟩, q, PkACD.topCache w.vals⟩ : Top) = topOf w := by unfold topOf; rw [hq]; rfl
  rw [signIdeal, signWithFuel, evalWithAnswerFn_bind, Corr.eval_sparse_tree, PkACD.cache_eq sites starts,
    show evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (htTreeM (skSeedOf w.key) 3 0 none []) = _ from ht] at h
  dsimp only at h
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, planted_msg, e3] at h
  obtain ⟨i, g, -, a2, a3, a4, a5, a6⟩ := eval_loop hpa pm raw base hZ m (rOfAnsM (pm m)) s M_FTS 0 0 [] [] (fun _ h => by cases h) (fun _ h => by cases h) h
  exact ⟨i, g, by omega, a3, a4, a5, fun j hj => a6 j (Nat.zero_le _) hj⟩

end

end ShrincsGolfCandidate.S2769.Red.SignU
