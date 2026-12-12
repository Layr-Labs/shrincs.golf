import ShrincsGolfCandidate.Match.UnsentSignTree
import ShrincsGolfCandidate.Match.RedPlantOver4

/-!
# The signer on the planted hash when three counters are not sent (`UnsentSign.lean`)

`eval_sign_planted` is E2 of `RedBillDet7.lean`. `eval_attempt`: an attempt fails at the first leaf, top-down (`3, 2, 1, 0`), that has no word.
The lists of failed leaves hold only leaves without a word, so a skipped digest is not alive.
-/

namespace ShrincsGolfCandidate.S2769.Red.SignU

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2769.Red.PkACD (coefsAt eval_coefsM eval_htLeafOpenM savedAt openedAt)
open ShrincsGolfCandidate.S2795.Wire (wirePrfMsg wireHWots)
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Red (eval_searchSkipM)

theorem mkSig_congr (r : RVal) (p : HTPos) (f : FtsOut) {o o' : Nat → LayerOut} (h : ∀ l < 4, o l = o' l) : mkSig r p f o = mkSig r p f o' := by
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

theorem carry_top (w : Plant) : (fun lf3 => (authTopStrip (topSib (topOf w) lf3)).2) = l3CarryOf w.sr := rfl

/-- The first layer, top-down (`3, 2, 1, 0`), whose leaf on the route of `p` has no word. -/
def failAt (W : CWords) (p : HTPos) : Option (Fin 4) := [(3 : Fin 4), 2, 1, 0].find? fun l => (W (wotsLeafAt l p)).isNone
theorem failAt_some {W : CWords} {p : HTPos} {l : Fin 4} (h : failAt W p = some l) : W (wotsLeafAt l p) = none := by
  have := List.find?_some h; simpa using this
theorem failAt_none {W : CWords} {p : HTPos} (h : failAt W p = none) : AliveAt W p := fun l => by
  have hm : l ∈ [(3 : Fin 4), 2, 1, 0] := by fin_cases l <;> simp
  have := List.find?_eq_none.1 h l hm; simpa [Option.isSome_iff_ne_none] using this
theorem failAt_eq (W : CWords) (p : HTPos) : failAt W p = if (W (wotsLeafAt 3 p)).isNone then some 3 else if (W (wotsLeafAt 2 p)).isNone then some 2 else
    if (W (wotsLeafAt 1 p)).isNone then some 1 else if (W (wotsLeafAt 0 p)).isNone then some 0 else none := by
  change [(3 : Fin 4), 2, 1, 0].find? _ = _
  simp only [List.find?_cons, List.find?_nil]
  split_ifs with h3 h2 h1 h0 <;> simp [*]

/-- The layer of leaf `l` on the route of `p`. -/
noncomputable def lay (w : Plant) (p : HTPos) (l : Nat) (x : Nat × List Nat) : LayerOut := if h : l < 4 then layerOut w (wotsLeafAt ⟨l, h⟩ p) x else ⟨0, 0, [], [], 0⟩

theorem lay_eq (w : Plant) (p : HTPos) (l : Fin 4) (x : Nat × List Nat) : lay w p l.val x = layerOut w (wotsLeafAt l p) x := dif_pos l.isLt

section
variable {w : Plant} {pa : PrfTab} (hpa : pa ∈ support (prfGiven w)) (pm : MsgTab) (raw : CtrTab) (base : Hash)

attribute [local irreducible] pairOf in
theorem layerOut_top (p : HTPos) (x : Nat × List Nat) : layerOut w (wotsLeafAt 3 p) x =
    ⟨x.1, (authPath 3 (p.leafAt 3) (topOf w).pair).2, openedAt w.vals 3 ⟨0, by decide⟩ (wotsLeafAt 3 p).leaf x.2,
      (authPath 3 (p.leafAt 3) (topOf w).pair).1, (0, 0)⟩ := by
  have etr : (wotsLeafAt 3 p).tree = (⟨0, by decide⟩ : TreeN (3 : Fin 4).val) := Fin.ext (Nat.lt_one_iff.1 (wotsLeafAt 3 p).tree.isLt)
  have e : (⟨3, (wotsLeafAt 3 p).tree, (wotsLeafAt 3 p).leaf⟩ : WotsLeaf) = ⟨3, ⟨0, by decide⟩, (wotsLeafAt 3 p).leaf⟩ := congrArg (fun t => (⟨3, t, (wotsLeafAt 3 p).leaf⟩ : WotsLeaf)) etr
  change layerOut w ⟨3, (wotsLeafAt 3 p).tree, (wotsLeafAt 3 p).leaf⟩ x = _
  rw [e]
  have ep : pairA (w.sr (.ht 3 ⟨0, by decide⟩)) (.ht 3 ⟨0, by decide⟩) = pairOf (w.sr topTree) topTree := pairA_none up_top
  unfold layerOut
  dsimp only
  rw [ep, if_pos (show (3 : Fin 4).val = 3 from rfl)]
  rfl

theorem topOf_auth0 (p : HTPos) : (authPath 3 (p.leafAt 3) (topOf w).pair).1.getD 0 0 = auth0Node w.sr (wotsLeafAt 3 p) := by
  have etr : (wotsLeafAt 3 p).tree = (⟨0, by decide⟩ : TreeN (3 : Fin 4).val) := Fin.ext (Nat.lt_one_iff.1 (wotsLeafAt 3 p).tree.isLt)
  have ep : pairA (w.sr (.ht (wotsLeafAt 3 p).l (wotsLeafAt 3 p).tree)) (.ht (wotsLeafAt 3 p).l (wotsLeafAt 3 p).tree) = pairOf (w.sr topTree) topTree := by
    change pairA (w.sr (.ht 3 (wotsLeafAt 3 p).tree)) (.ht 3 (wotsLeafAt 3 p).tree) = _
    rw [etr]; exact pairA_none up_top
  unfold topOf auth0Node
  dsimp only
  rw [ep]; rfl

/-- Counter 0 at layers 1 to 3. -/
theorem words_ctr {sr : SrchTab} {f : WotsLeaf} (h0 : f.l.val ≠ 0) {x : Nat × List Nat} (hx : wordsOf sr raw f = some x) : x = (0, x.2) := by
  rw [wordsOf_up _ _ h0] at hx
  obtain ⟨ds, -, rfl⟩ := Option.map_eq_some_iff.1 hx; rfl

/-- **Layer 0 of the plant**: the few-time top of the planted signer, which offers its pairs to the message hash of leaf 0, returns the word of the table
with the few-time part `ftsOut w g`, and that word has counter 0. Proved below (`zero0_planted`). -/
def Zero0 (w : Plant) (pa : PrfTab) (pm : MsgTab) (raw : CtrTab) (base : Hash) : Prop := ∀ g : GoodDigest,
  evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (ftsOfferM (skSeedOf w.key) g (auth0Node w.sr (wotsLeafAt 0 g.pos))) =
    (wordsOf w.sr raw (wotsLeafAt 0 g.pos)).map (fun x => (ftsOut w g, x.2)) ∧ ∀ x, wordsOf w.sr raw (wotsLeafAt 0 g.pos) = some x → x.1 = 0

/-- **The signer's search in the few-time top is `realU` of leaf 0**, once the owner tops have their honest values. As `search_real` for trees 0 to 2. -/
theorem search_real0 (v : CircuitVals) (sr : SrchTab) (p : HTPos) :
    fullU (upCtx (ftsCtx p.nat (ownerTops v (posFin p))) p.uLog 0 (htTree 0 p.nat) (p.leafAt 0))
      (accU (skipOK 0) 0 (auth0Strip 0 (auth0Node sr (wotsLeafAt 0 p))).2) (ftsShape p.uLog) p.uLog =
    realU (skipOK (wotsLeafAt 0 p).l.val) v sr (wotsLeafAt 0 p) := by
  rw [← posULog_nat p]
  unfold realU ctxU
  rw [sub_zero]
  rfl

include hpa

/-- **Layer 0**: the planted few-time top offers its pairs and returns the word of the table, with the few-time part `ftsOut`. -/
theorem eval_offer (g : GoodDigest) :
    evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (ftsOfferM (skSeedOf w.key) g (auth0Node w.sr (wotsLeafAt 0 g.pos))) =
      (wordsOf w.sr raw (wotsLeafAt 0 g.pos)).map (fun x => (ftsOut w g, x.2)) := by
  have hv := PlantU.tab_vals hpa pm raw
  have h1 := eval_ftsRoundsM (PlantU.sites w.key (w.tab pa pm raw) base) (skSeedOf w.key) g (guardStarts pm raw base (posFin g.pos) w.key) 15 le_rfl [] (fun h => absurd h (lt_irrefl 15)) (by decide)
  have hU : posU (posFin g.pos).val = g.pos.U := posU_nat g.pos
  have ht : (List.range g.pos.U).map (topAt (w.tab pa pm raw).vals (posFin g.pos) 0) = ownerTops (w.tab pa pm raw).vals (posFin g.pos) := by
    rw [← tops_eq, hU]; rfl
  have U := eval_unsent_planted w.key (w.tab pa pm raw) base (wotsLeafAt 0 g.pos)
  have V := fun q => eval_word_planted w.key (w.tab pa pm raw) base (wotsLeafAt 0 g.pos) (p := q)
  rw [hv] at U
  rw [show (w.tab pa pm raw).sr = w.sr from rfl] at U V
  have hR := search_real0 w.vals w.sr g.pos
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
    have V'' : decodeHWotsTarget 0 (auth0Strip 0 (auth0Node w.sr (wotsLeafAt 0 g.pos))).2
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
  have hc : evalWithAnswerFn h (htLeafOpenM 3 0 (p.leafAt 3) (coefsAt h (skSeedOf w.key) 3 0 (p.leafAt 3 / 4)) x.2) = _ :=
    eval_htLeafOpenM S 3 ⟨0, by decide⟩ (wotsLeafAt 3 p).leaf (coefsAt h (skSeedOf w.key) 3 0 (p.leafAt 3 / 4)) x.2
      (fun c => (hst (wotsLeafAt 3 p).leaf c).symm) (fun c _ => words_digit hx c)
  rw [layerOut_top, signTopM, evalWithAnswerFn_bind, eval_coefsM, evalWithAnswerFn_bind, hc, evalWithAnswerFn_pure, h0]

/-- A cached tree 2 entry for `lf3` matches the planted tree 2 and layer-3 word. -/
def PlantC2 (w : Plant) (raw : CtrTab) (lf3 : Nat) (tc : TreeCache) : Prop :=
  ∀ p : HTPos, p.lf3.val = lf3 → ∃ x3, wordsOf w.sr raw (wotsLeafAt 3 p) = some x3 ∧ tc = treeCacheOf w p (by decide : 2 < 3) x3.2

/-- A cached tree 1 entry for `(lf3, lf2)` matches the planted tree 1 and layer-2 word. -/
def PlantC1 (w : Plant) (raw : CtrTab) (k : Nat × Nat) (tc : TreeCache) : Prop :=
  ∀ p : HTPos, p.lf3.val = k.1 → p.lf2.val = k.2 → ∃ x2, wordsOf w.sr raw (wotsLeafAt 2 p) = some x2 ∧ tc = treeCacheOf w p (by decide : 1 < 3) x2.2

omit hpa in
theorem treeCacheOf_congr2 (w : Plant) {p q : HTPos} (h3 : p.lf3.val = q.lf3.val) (ds : List Nat) :
    treeCacheOf w p (by decide : 2 < 3) ds = treeCacheOf w q (by decide : 2 < 3) ds := by
  unfold treeCacheOf; dsimp only
  have e : (wotsLeafAt ⟨2, by decide⟩ p).tree = (wotsLeafAt ⟨2, by decide⟩ q).tree := by
    have hp := HTPos.lt p; have hq := HTPos.lt q
    apply Fin.ext
    change htTree 2 p.nat = htTree 2 q.nat
    simp only [htTree, htBitOffset, htHeight, HTPos.nat]; omega
  rw [e]; rfl

omit hpa in
theorem treeCacheOf_congr1 (w : Plant) {p q : HTPos} (h3 : p.lf3.val = q.lf3.val) (h2 : p.lf2.val = q.lf2.val) (ds : List Nat) :
    treeCacheOf w p (by decide : 1 < 3) ds = treeCacheOf w q (by decide : 1 < 3) ds := by
  unfold treeCacheOf; dsimp only
  have e : (wotsLeafAt ⟨1, by decide⟩ p).tree = (wotsLeafAt ⟨1, by decide⟩ q).tree := by
    have hp := HTPos.lt p; have hq := HTPos.lt q
    apply Fin.ext
    change htTree 1 p.nat = htTree 1 q.nat
    simp only [htTree, htBitOffset, htHeight, HTPos.nat]; omega
  rw [e]; rfl

omit hpa in
theorem getTreeM_none (seed : BitVec 128) (p : HTPos) (l : Nat) (a : Node) :
    getTreeM seed p l a none = signTreeM seed p l a := rfl

omit hpa in
theorem getTreeM_some (seed : BitVec 128) (p : HTPos) (l : Nat) (a : Node) (tc : TreeCache) :
    getTreeM seed p l a (some tc) = pure (.inr ⟨tc.pair, none, tc.dsUp⟩) := rfl

omit hpa in
/-- Abstract execution of `signAttemptM` on any hash `h` and four optional layer words `x3, x2, x1, x0`. -/
theorem attempt_run (h : Hash) (seed : BitVec 128) (t3 : Top) (c2 c1 : Option TreeCache) (r : RVal) (g : GoodDigest)
    (f0 : FtsOut) (x3 x2 x1 x0 : Option (Nat × List Nat)) (P2 P1 : TreeCache → Prop) (o : Nat → LayerOut)
    (h2 : match x3 with
      | none => evalWithAnswerFn h (getTreeM seed g.pos 2 ((authPath 3 (g.pos.leafAt 3) t3.pair).1.getD 0 0) c2) = .inl 3
      | some _ => ∃ t2 : TreeSignOut,
          evalWithAnswerFn h (getTreeM seed g.pos 2 ((authPath 3 (g.pos.leafAt 3) t3.pair).1.getD 0 0) c2) = .inr t2 ∧
          P2 ⟨t2.pair, t2.dsUp⟩ ∧
          evalWithAnswerFn h (signTopM seed t3 g.pos t2.dsUp) = o 3 ∧
          match x2 with
          | none => evalWithAnswerFn h (getTreeM seed g.pos 1 ((authPath 2 (g.pos.leafAt 2) t2.pair).1.getD 0 0) c1) = .inl 2
          | some _ => ∃ t1 : TreeSignOut,
              evalWithAnswerFn h (getTreeM seed g.pos 1 ((authPath 2 (g.pos.leafAt 2) t2.pair).1.getD 0 0) c1) = .inr t1 ∧
              P1 ⟨t1.pair, t1.dsUp⟩ ∧
              evalWithAnswerFn h (openLayerM seed g.pos 2 t2 t1.dsUp) = o 2 ∧
              match x1 with
              | none => evalWithAnswerFn h (signTreeM seed g.pos 0 ((authPath 1 (g.pos.leafAt 1) t1.pair).1.getD 0 0)) = .inl 1
              | some _ => ∃ t0 : TreeSignOut,
                  evalWithAnswerFn h (signTreeM seed g.pos 0 ((authPath 1 (g.pos.leafAt 1) t1.pair).1.getD 0 0)) = .inr t0 ∧
                  evalWithAnswerFn h (openLayerM seed g.pos 1 t1 t0.dsUp) = o 1 ∧
                  match x0 with
                  | none => evalWithAnswerFn h (ftsOfferM seed g ((authPath 0 (g.pos.leafAt 0) t0.pair).1.getD 0 0)) = none
                  | some v0 => evalWithAnswerFn h (ftsOfferM seed g ((authPath 0 (g.pos.leafAt 0) t0.pair).1.getD 0 0)) = some (f0, v0.2) ∧
                      evalWithAnswerFn h (openLayerM seed g.pos 0 t0 v0.2) = o 0) :
    match (if x3.isNone then some (3 : Fin 4) else if x2.isNone then some 2 else if x1.isNone then some 1 else if x0.isNone then some 0 else none) with
    | none => evalWithAnswerFn h (signAttemptM seed t3 c2 c1 r g) = .inr (encodeSig (mkSig r g.pos f0 fun l => [o 0, o 1, o 2, o 3].getD l (o 3)))
    | some l => ∃ tc2? tc1?,
        evalWithAnswerFn h (signAttemptM seed t3 c2 c1 r g) = .inl (l.val, tc2?, tc1?) ∧
        (∀ tc, tc2? = some tc → P2 tc) ∧ (∀ tc, tc1? = some tc → P1 tc) := by
  unfold signAttemptM
  rcases x3 with _ | v3
  · refine ⟨none, none, ?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    rw [evalWithAnswerFn_bind, h2]; exact evalWithAnswerFn_pure _ _
  obtain ⟨t2, hr2, hp2, ho3, h1⟩ := h2
  rcases x2 with _ | v2
  · refine ⟨some ⟨t2.pair, t2.dsUp⟩, none, ?_, (fun _ e => Option.some.inj e ▸ hp2), (fun _ h => by cases h)⟩
    rw [evalWithAnswerFn_bind, hr2]; dsimp only; rw [evalWithAnswerFn_bind, h1]; exact evalWithAnswerFn_pure _ _
  obtain ⟨t1, hr1, hp1, ho2, h0⟩ := h1
  rcases x1 with _ | v1
  · refine ⟨some ⟨t2.pair, t2.dsUp⟩, some ⟨t1.pair, t1.dsUp⟩, ?_, (fun _ e => Option.some.inj e ▸ hp2), (fun _ e => Option.some.inj e ▸ hp1)⟩
    rw [evalWithAnswerFn_bind, hr2]; dsimp only; rw [evalWithAnswerFn_bind, hr1]; dsimp only; rw [evalWithAnswerFn_bind, h0]; exact evalWithAnswerFn_pure _ _
  obtain ⟨t0, hr0, ho1, hf⟩ := h0
  rcases x0 with _ | v0
  · refine ⟨some ⟨t2.pair, t2.dsUp⟩, some ⟨t1.pair, t1.dsUp⟩, ?_, (fun _ e => Option.some.inj e ▸ hp2), (fun _ e => Option.some.inj e ▸ hp1)⟩
    rw [evalWithAnswerFn_bind, hr2]; dsimp only; rw [evalWithAnswerFn_bind, hr1]; dsimp only
    rw [evalWithAnswerFn_bind, hr0]; dsimp only; rw [evalWithAnswerFn_bind, hf]; exact evalWithAnswerFn_pure _ _
  obtain ⟨hf0, ho0⟩ := hf
  rw [evalWithAnswerFn_bind, hr2]; dsimp only; rw [evalWithAnswerFn_bind, hr1]; dsimp only
  rw [evalWithAnswerFn_bind, hr0]; dsimp only; rw [evalWithAnswerFn_bind, hf0]; dsimp only
  rw [evalWithAnswerFn_bind, ho3, evalWithAnswerFn_bind, ho2, evalWithAnswerFn_bind, ho1, evalWithAnswerFn_bind, ho0, evalWithAnswerFn_pure]
  simp only [Option.isNone_some, Bool.false_eq_true, if_false]

attribute [local irreducible] decodeHMsg decodeHMsgTarget encodeSig pairOf treeOutOf treeCacheOf signTreeM ftsOfferM signTopM openLayerM planted wordsOf sigOf in
/-- **One attempt (top-down, with `c2`/`c1` cache)**: the signature of the plant, or the first layer (`3, 2, 1, 0`) without a word (plus valid new cache entries). -/
theorem eval_attempt_spec (hZ : Zero0 w pa pm raw base) (c2 c1 : Option TreeCache) (r : RVal) (g : GoodDigest)
    (hc2 : ∀ tc, c2 = some tc → PlantC2 w raw g.pos.lf3.val tc)
    (hc1 : ∀ tc, c1 = some tc → PlantC1 w raw (g.pos.lf3.val, g.pos.lf2.val) tc) :
    match failAt (wordsOf w.sr raw) g.pos with
    | none => evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signAttemptM (skSeedOf w.key) (topOf w) c2 c1 r g) =
        .inr (sigOf w (wordsOf w.sr raw) r g)
    | some l => ∃ tc2? tc1?,
        evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signAttemptM (skSeedOf w.key) (topOf w) c2 c1 r g) = .inl (l.val, tc2?, tc1?) ∧
        (∀ tc, tc2? = some tc → PlantC2 w raw g.pos.lf3.val tc) ∧
        (∀ tc, tc1? = some tc → PlantC1 w raw (g.pos.lf3.val, g.pos.lf2.val) tc) := by
  have hds : ∀ l (hl : l < 3) ds, (treeOutOf w g.pos hl ds).dsUp = ds := fun _ _ _ => by unfold treeOutOf; rfl
  have hp_out : ∀ l (hl : l < 3) ds, (treeOutOf w g.pos hl ds).pair =
      (pairA (w.sr (.ht ⟨l, by omega⟩ (wotsLeafAt ⟨l, by omega⟩ g.pos).tree)) (.ht ⟨l, by omega⟩ (wotsLeafAt ⟨l, by omega⟩ g.pos).tree)).getD default := fun _ _ _ => by unfold treeOutOf; rfl
  have hsv_out : ∀ l (hl : l < 3) ds sv, (treeOutOf w g.pos hl ds).saved = some sv →
      sv = savedAt w.vals ⟨l, by omega⟩ (wotsLeafAt ⟨l, by omega⟩ g.pos).tree (wotsLeafAt ⟨l, by omega⟩ g.pos).leaf := fun _ _ _ _ h => by unfold treeOutOf at h; exact (Option.some.inj h).symm
  have hp_tc : ∀ l (hl : l < 3) ds, (treeCacheOf w g.pos hl ds).pair =
      (pairA (w.sr (.ht ⟨l, by omega⟩ (wotsLeafAt ⟨l, by omega⟩ g.pos).tree)) (.ht ⟨l, by omega⟩ (wotsLeafAt ⟨l, by omega⟩ g.pos).tree)).getD default := fun _ _ _ => by unfold treeCacheOf; rfl
  have hds_tc : ∀ l (hl : l < 3) ds, (treeCacheOf w g.pos hl ds).dsUp = ds := fun _ _ _ => by unfold treeCacheOf; rfl
  have htc_out : ∀ l (hl : l < 3) ds, (⟨(treeOutOf w g.pos hl ds).pair, (treeOutOf w g.pos hl ds).dsUp⟩ : TreeCache) = treeCacheOf w g.pos hl ds := fun _ _ _ => by unfold treeOutOf treeCacheOf; rfl
  let o : Nat → LayerOut := fun l =>
    if hl : l < 4 then layerOut w (wotsLeafAt ⟨l, hl⟩ g.pos) ((wordsOf w.sr raw (wotsLeafAt ⟨l, hl⟩ g.pos)).getD (0, [])) else ⟨0, 0, [], [], (0, 0)⟩
  have ho_sig : encodeSig (mkSig r g.pos (ftsOut w g) fun l => [o 0, o 1, o 2, o 3].getD l (o 3)) = sigOf w (wordsOf w.sr raw) r g := by
    unfold sigOf
    refine congrArg encodeSig (mkSig_congr r g.pos _ fun l hl => ?_)
    rcases l with _ | _ | _ | _ | l
    · simp only [List.getD_cons_zero, o, dif_pos hl]
    · simp only [List.getD_cons_succ, List.getD_cons_zero, o, dif_pos hl]
    · simp only [List.getD_cons_succ, List.getD_cons_zero, o, dif_pos hl]
    · simp only [List.getD_cons_succ, List.getD_cons_zero, o, dif_pos hl]
    · omega
  rw [failAt_eq]
  have R := attempt_run (planted w.key (w.tab pa pm raw) base) (skSeedOf w.key) (topOf w) c2 c1 r g (ftsOut w g)
    (wordsOf w.sr raw (wotsLeafAt 3 g.pos)) (wordsOf w.sr raw (wotsLeafAt 2 g.pos))
    (wordsOf w.sr raw (wotsLeafAt 1 g.pos)) (wordsOf w.sr raw (wotsLeafAt 0 g.pos))
    (PlantC2 w raw g.pos.lf3.val) (PlantC1 w raw (g.pos.lf3.val, g.pos.lf2.val)) o ?_
  · rw [ho_sig] at R; exact R
  -- Prove the 4 nested steps cleanly without any `match` rewrites:
  cases hX3 : wordsOf w.sr raw (wotsLeafAt 3 g.pos) with
  | none =>
    dsimp only
    cases hcc2 : c2 with
    | some tc => obtain ⟨x3, hx3, -⟩ := hc2 tc hcc2 g.pos rfl; rw [hX3] at hx3; cases hx3
    | none =>
      have e := eval_signTree hpa pm raw base g.pos (l := 2) (by decide) _ (topOf_auth0 g.pos)
      rw [show (⟨2 + 1, by decide⟩ : Fin 4) = 3 from rfl, hX3, Option.elim_none] at e
      rw [getTreeM_none]; exact e
  | some x3 =>
    dsimp only
    have ⟨t2, hr2, hp2, hsv2, hds2, htc2⟩ : ∃ t2 : TreeSignOut,
        evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (getTreeM (skSeedOf w.key) g.pos 2 ((authPath 3 (g.pos.leafAt 3) (topOf w).pair).1.getD 0 0) c2) = .inr t2 ∧
        t2.pair = (pairA (w.sr (.ht ⟨2, by decide⟩ (wotsLeafAt ⟨2, by decide⟩ g.pos).tree)) (.ht ⟨2, by decide⟩ (wotsLeafAt ⟨2, by decide⟩ g.pos).tree)).getD default ∧
        (∀ sv, t2.saved = some sv → sv = savedAt w.vals ⟨2, by decide⟩ (wotsLeafAt ⟨2, by decide⟩ g.pos).tree (wotsLeafAt ⟨2, by decide⟩ g.pos).leaf) ∧
        t2.dsUp = x3.2 ∧ (⟨t2.pair, t2.dsUp⟩ : TreeCache) = treeCacheOf w g.pos (by decide : 2 < 3) x3.2 := by
      cases hcc2 : c2 with
      | some tc =>
        obtain ⟨x3', hx3', rfl⟩ := hc2 tc hcc2 g.pos rfl
        rw [hX3, Option.some.injEq] at hx3'; subst hx3'
        exact ⟨⟨(treeCacheOf w g.pos (by decide : 2 < 3) x3.2).pair, none, (treeCacheOf w g.pos (by decide : 2 < 3) x3.2).dsUp⟩,
          by rw [getTreeM_some, evalWithAnswerFn_pure], hp_tc 2 (by decide) x3.2, (fun _ h => by cases h), hds_tc 2 (by decide) x3.2, rfl⟩
      | none =>
        have e := eval_signTree hpa pm raw base g.pos (l := 2) (by decide) _ (topOf_auth0 g.pos)
        rw [show (⟨2 + 1, by decide⟩ : Fin 4) = 3 from rfl, hX3, Option.elim_some] at e
        exact ⟨treeOutOf w g.pos (by decide : 2 < 3) x3.2, by rw [getTreeM_none]; exact e, hp_out 2 (by decide) x3.2, hsv_out 2 (by decide) x3.2, hds 2 (by decide) x3.2, htc_out 2 (by decide) x3.2⟩
    refine ⟨t2, hr2, fun p hp => by rw [leaf3_eq hp, hX3, htc2]; exact ⟨x3, rfl, treeCacheOf_congr2 w hp.symm x3.2⟩, ?_, ?_⟩
    · rw [hds2, eval_signTop hpa pm raw base g.pos hX3]; simp only [o, dif_pos (by decide : 3 < 4), show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, hX3, Option.getD_some]
    have ha2 : (authPath 2 (g.pos.leafAt 2) t2.pair).1.getD 0 0 = auth0Node w.sr (wotsLeafAt ⟨1 + 1, by decide⟩ g.pos) := by rw [hp2]; rfl
    cases hX2 : wordsOf w.sr raw (wotsLeafAt 2 g.pos) with
    | none =>
      dsimp only
      cases hcc1 : c1 with
      | some tc => obtain ⟨x2, hx2, -⟩ := hc1 tc hcc1 g.pos rfl rfl; rw [hX2] at hx2; cases hx2
      | none =>
        have e := eval_signTree hpa pm raw base g.pos (l := 1) (by decide) _ ha2
        rw [show (⟨1 + 1, by decide⟩ : Fin 4) = 2 from rfl, hX2, Option.elim_none] at e
        rw [getTreeM_none]; exact e
    | some x2 =>
      dsimp only
      have ⟨t1, hr1, hp1, hsv1, hds1, htc1⟩ : ∃ t1 : TreeSignOut,
          evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (getTreeM (skSeedOf w.key) g.pos 1 ((authPath 2 (g.pos.leafAt 2) t2.pair).1.getD 0 0) c1) = .inr t1 ∧
          t1.pair = (pairA (w.sr (.ht ⟨1, by decide⟩ (wotsLeafAt ⟨1, by decide⟩ g.pos).tree)) (.ht ⟨1, by decide⟩ (wotsLeafAt ⟨1, by decide⟩ g.pos).tree)).getD default ∧
          (∀ sv, t1.saved = some sv → sv = savedAt w.vals ⟨1, by decide⟩ (wotsLeafAt ⟨1, by decide⟩ g.pos).tree (wotsLeafAt ⟨1, by decide⟩ g.pos).leaf) ∧
          t1.dsUp = x2.2 ∧ (⟨t1.pair, t1.dsUp⟩ : TreeCache) = treeCacheOf w g.pos (by decide : 1 < 3) x2.2 := by
        cases hcc1 : c1 with
        | some tc =>
          obtain ⟨x2', hx2', rfl⟩ := hc1 tc hcc1 g.pos rfl rfl
          rw [hX2, Option.some.injEq] at hx2'; subst hx2'
          exact ⟨⟨(treeCacheOf w g.pos (by decide : 1 < 3) x2.2).pair, none, (treeCacheOf w g.pos (by decide : 1 < 3) x2.2).dsUp⟩,
            by rw [getTreeM_some, evalWithAnswerFn_pure], hp_tc 1 (by decide) x2.2, (fun _ h => by cases h), hds_tc 1 (by decide) x2.2, rfl⟩
        | none =>
          have e := eval_signTree hpa pm raw base g.pos (l := 1) (by decide) _ ha2
          rw [show (⟨1 + 1, by decide⟩ : Fin 4) = 2 from rfl, hX2, Option.elim_some] at e
          exact ⟨treeOutOf w g.pos (by decide : 1 < 3) x2.2, by rw [getTreeM_none]; exact e, hp_out 1 (by decide) x2.2, hsv_out 1 (by decide) x2.2, hds 1 (by decide) x2.2, htc_out 1 (by decide) x2.2⟩
      have e2 : x2 = (0, x2.2) := words_ctr raw (show (2 : Nat) ≠ 0 by decide) hX2
      refine ⟨t1, hr1, fun p hp3 hp2' => by rw [leaf2_eq hp3 hp2', hX2, htc1]; exact ⟨x2, rfl, treeCacheOf_congr1 w hp3.symm hp2'.symm x2.2⟩, ?_, ?_⟩
      · rw [hds1, eval_openLayerM hpa pm raw base g.pos (by decide) t2 x2.2 hp2 hsv2 (fun c _ => words_digit hX2 c)]
        simp only [o, dif_pos (by decide : 2 < 4), show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, hX2, Option.getD_some, ← e2]
      have ha1 : (authPath 1 (g.pos.leafAt 1) t1.pair).1.getD 0 0 = auth0Node w.sr (wotsLeafAt ⟨0 + 1, by decide⟩ g.pos) := by rw [hp1]; rfl
      have hr0 := eval_signTree hpa pm raw base g.pos (by decide) _ ha1
      rw [show (⟨0 + 1, by decide⟩ : Fin 4) = 1 from rfl] at hr0
      cases hX1 : wordsOf w.sr raw (wotsLeafAt 1 g.pos) with
      | none => dsimp only; rw [hX1, Option.elim_none] at hr0; exact hr0
      | some x1 =>
        dsimp only
        rw [hX1, Option.elim_some] at hr0
        have e1 : x1 = (0, x1.2) := words_ctr raw (show (1 : Nat) ≠ 0 by decide) hX1
        refine ⟨treeOutOf w g.pos (by decide : 0 < 3) x1.2, hr0, ?_, ?_⟩
        · rw [hds 0 (by decide) x1.2, eval_openLayerM hpa pm raw base g.pos (by decide) t1 x1.2 hp1 hsv1 (fun c _ => words_digit hX1 c)]
          simp only [o, dif_pos (by decide : 1 < 4), show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, hX1, Option.getD_some, ← e1]
        cases hX0 : wordsOf w.sr raw (wotsLeafAt 0 g.pos) with
        | none =>
          dsimp only
          rw [treeOutOf_auth0 w g.pos (by decide) x1.2, show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, (hZ g).1, hX0]; rfl
        | some x0 =>
          dsimp only
          have e0 : x0 = (0, x0.2) := Prod.ext ((hZ g).2 x0 hX0) rfl
          refine ⟨?_, ?_⟩
          · rw [treeOutOf_auth0 w g.pos (by decide) x1.2, show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, (hZ g).1, hX0]; rfl
          · rw [eval_openLayerM hpa pm raw base g.pos (by decide) (treeOutOf w g.pos (by decide) x1.2) x0.2 (hp_out 0 (by decide) x1.2) (hsv_out 0 (by decide) x1.2) (fun c _ => words_digit hX0 c)]
            simp only [o, dif_pos (by decide : 0 < 4), show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, hX0, Option.getD_some, ← e0]

attribute [local irreducible] decodeHMsg decodeHMsgTarget encodeSig signAttemptM planted wordsOf sigOf in
set_option maxRecDepth 4000 in
/-- **The loop** returns the signature of the first usable digest. -/
theorem eval_loop (hZ : Zero0 w pa pm raw base) (m : Message) (r0 : RVal) (s : Sig) : ∀ fuel trial rej b3 b2 c2 c1,
    (∀ p : HTPos, p.lf3.val ∈ b3 → wordsOf w.sr raw (wotsLeafAt 3 p) = none) →
    (∀ p : HTPos, (p.lf3.val, p.lf2.val) ∈ b2 → wordsOf w.sr raw (wotsLeafAt 2 p) = none) →
    (∀ k tc, c2.lookup k = some tc → PlantC2 w raw k tc) →
    (∀ k tc, c1.lookup k = some tc → PlantC1 w raw k tc) →
    evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signLoopM (skSeedOf w.key) m (topOf w) r0 fuel trial rej b3 b2 c2 c1) = some s →
    ∃ i g, trial ≤ i ∧ i < trial + fuel ∧ decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg96 (rAt r0 i) m)) = some g ∧ AliveAt (wordsOf w.sr raw) g.pos ∧
      s = sigOf w (wordsOf w.sr raw) (rAt r0 i) g ∧
      ∀ j, trial ≤ j → j < i → ∀ g', decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg96 (rAt r0 j) m)) = some g' → ¬ AliveAt (wordsOf w.sr raw) g'.pos
  | 0, _, _, _, _, _, _, _, _, _, _, h => by rw [signLoopM, evalWithAnswerFn_pure] at h; cases h
  | fuel + 1, trial, rej, b3, b2, c2, c1, h3, h2, hc2, hc1, h => by
    rw [signLoopM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, planted_hMsg, carry_top] at h
    have next : ∀ rej' b3' b2' c2' c1',
        (∀ p : HTPos, p.lf3.val ∈ b3' → wordsOf w.sr raw (wotsLeafAt 3 p) = none) →
        (∀ p : HTPos, (p.lf3.val, p.lf2.val) ∈ b2' → wordsOf w.sr raw (wotsLeafAt 2 p) = none) →
        (∀ k tc, c2'.lookup k = some tc → PlantC2 w raw k tc) →
        (∀ k tc, c1'.lookup k = some tc → PlantC1 w raw k tc) →
        (∀ g', decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg96 (rAt r0 trial) m)) = some g' → ¬ AliveAt (wordsOf w.sr raw) g'.pos) →
        evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signLoopM (skSeedOf w.key) m (topOf w) r0 fuel (trial + 1) rej' b3' b2' c2' c1') = some s →
        ∃ i g, trial ≤ i ∧ i < trial + (fuel + 1) ∧ decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg96 (rAt r0 i) m)) = some g ∧ AliveAt (wordsOf w.sr raw) g.pos ∧
          s = sigOf w (wordsOf w.sr raw) (rAt r0 i) g ∧
          ∀ j, trial ≤ j → j < i → ∀ g', decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg96 (rAt r0 j) m)) = some g' → ¬ AliveAt (wordsOf w.sr raw) g'.pos := by
      intro rej' b3' b2' c2' c1' h3' h2' hc2' hc1' hn h'
      obtain ⟨i, g, a1, a2, a3, a4, a5, a6⟩ := eval_loop hZ m r0 s fuel (trial + 1) rej' b3' b2' c2' c1' h3' h2' hc2' hc1' h'
      refine ⟨i, g, by omega, by omega, a3, a4, a5, fun j j1 j2 => ?_⟩
      rcases Nat.eq_or_lt_of_le j1 with rfl | j1
      exacts [hn, a6 j j1 j2]
    have dead : ∀ {g : GoodDigest} {l : Fin 4}, wordsOf w.sr raw (wotsLeafAt l g.pos) = none → ¬ AliveAt (wordsOf w.sr raw) g.pos := fun {_ l} e a => by
      have := a l; rw [e] at this; cases this
    rcases hd : decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg96 (rAt r0 trial) m)) with _ | g
    · rw [hd] at h
      exact next rej b3 b2 c2 c1 h3 h2 hc2 hc1 (fun g' e => by rw [hd] at e; cases e) h
    rw [hd] at h
    have only : ¬ AliveAt (wordsOf w.sr raw) g.pos →
        ∀ g', decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg96 (rAt r0 trial) m)) = some g' → ¬ AliveAt (wordsOf w.sr raw) g'.pos := fun a g' e => by
      rw [hd] at e; exact Option.some.inj e ▸ a
    dsimp only at h
    by_cases hb : (b3.contains g.pos.lf3.val || b2.contains (g.pos.lf3.val, g.pos.lf2.val)) = true
    · rw [if_pos hb] at h
      refine next rej b3 b2 c2 c1 h3 h2 hc2 hc1 (only ?_) h
      simp only [Bool.or_eq_true, List.contains_iff_mem] at hb
      exact hb.elim (fun a => dead (h3 _ a)) fun a => dead (h2 _ a)
    · have ha := eval_attempt_spec hpa pm raw base hZ (c2.lookup g.pos.lf3.val) (c1.lookup (g.pos.lf3.val, g.pos.lf2.val)) (rAt r0 trial) g
        (fun tc htc => hc2 _ tc htc) (fun tc htc => hc1 _ tc htc)
      rw [if_neg hb, evalWithAnswerFn_bind] at h
      rcases hz : failAt (wordsOf w.sr raw) g.pos with _ | l
      swap
      · rw [hz] at ha
        obtain ⟨tc2?, tc1?, hae, htc2, htc1⟩ := ha
        rw [hae] at h
        have hl := failAt_some hz
        dsimp only at h
        rw [if_neg (show ¬ 3 < l.val by omega)] at h
        by_cases hc : rej + 1 > REJ_CAP
        · rw [if_pos hc] at h; cases h
        rw [if_neg hc] at h
        refine next _ _ _ _ _ (fun p hp => ?_) (fun p hp => ?_) (fun k tc htc => ?_) (fun k tc htc => ?_) (only (dead hl)) h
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
        · cases h2e : tc2? with
          | none => rw [h2e] at htc; exact hc2 k tc htc
          | some tc2 =>
            rw [h2e] at htc; simp only [List.lookup_cons] at htc
            by_cases hk : (k == g.pos.lf3.val) = true
            · rw [hk] at htc; obtain rfl := Option.some.inj htc; rw [beq_iff_eq.1 hk]; exact htc2 tc2 h2e
            · rw [Bool.eq_false_iff.2 hk] at htc; exact hc2 k tc htc
        · cases h1e : tc1? with
          | none => rw [h1e] at htc; exact hc1 k tc htc
          | some tc1 =>
            rw [h1e] at htc; simp only [List.lookup_cons] at htc
            by_cases hk : (k == (g.pos.lf3.val, g.pos.lf2.val)) = true
            · rw [hk] at htc; obtain rfl := Option.some.inj htc; rw [beq_iff_eq.1 hk]; exact htc1 tc1 h1e
            · rw [Bool.eq_false_iff.2 hk] at htc; exact hc1 k tc htc
      · rw [hz] at ha; rw [ha] at h
        obtain rfl := Option.some.inj h
        exact ⟨trial, g, le_rfl, by omega, hd, failAt_none hz, rfl, fun j j1 j2 => by omega⟩

attribute [local irreducible] pairOf in
/-- E2. **The real signer** sends `sigOf` of the first usable digest, if every search succeeds. -/
theorem eval_sign_planted (hT : TreesOk w.sr) (hZ : Zero0 w pa pm raw base) {m : Message} {s : Sig} (h : evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signIdeal w.key m) = some s) :
    ∃ i g, i < M_FTS ∧ decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg96 (rAt (rOfAns (pm m)) i) m)) = some g ∧ AliveAt (wordsOf w.sr raw) g.pos ∧
      s = sigOf w (wordsOf w.sr raw) (rAt (rOfAns (pm m)) i) g ∧
      ∀ j < i, ∀ g', decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg96 (rAt (rOfAns (pm m)) j) m)) = some g' → ¬ AliveAt (wordsOf w.sr raw) g'.pos := by
  have ht := PlantU.tree w.key (w.tab pa pm raw) base 3 ⟨0, by decide⟩ up_top
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hT
  have hq' : pairOf ((w.tab pa pm raw).sr (.ht 3 ⟨0, by decide⟩)) (.ht 3 ⟨0, by decide⟩) = some q := hq
  rw [hq', PlantU.tab_vals hpa pm raw] at ht
  have e3 : (⟨q⟩ : Top) = topOf w := by unfold topOf; rw [hq]; rfl
  rw [signIdeal, signWithFuel, evalWithAnswerFn_bind,
    show evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (htTreeM (skSeedOf w.key) 3 0) = _ from ht] at h
  dsimp only at h
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, planted_msg, e3] at h
  obtain ⟨i, g, -, a2, a3, a4, a5, a6⟩ := eval_loop hpa pm raw base hZ m (rOfAns (pm m)) s M_FTS 0 0 [] [] [] []
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h) h
  exact ⟨i, g, by omega, a3, a4, a5, fun j hj => a6 j (Nat.zero_le _) hj⟩

end

end ShrincsGolfCandidate.S2769.Red.SignU
