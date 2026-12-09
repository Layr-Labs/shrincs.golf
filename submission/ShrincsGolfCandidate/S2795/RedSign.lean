import ShrincsGolfCandidate.S2795.RedCircuitSign
import ShrincsGolfCandidate.S2795.RedOverWots
import Mathlib.Data.List.GetD

/-!
# The honest signer outputs circuit values (`RedSign.lean`)

`leafWord h v w` is the counter and word that leaf `w` finds for the pair of
the circuit. It depends on the leaf only, so a leaf opens one word, whatever the order of the messages.

`eval_signLayerM`, `eval_signAttemptM`, `eval_signLoopM`, `signIdeal_circuit`: for every hash, key and message, a signature is the encoding
of `sigVals`, which holds circuit values only, for the first digest whose four leaves all find a word.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-! ### Counter search -/

/-- Every word before the one that the search returns is skipped. -/
theorem searchV_first {β : Type} {dec : BitVec 256 → Option β} {ok : β → Bool} {f : Nat → BitVec 256} {c : Nat} {v : β} : ∀ {fuel ctr k},
    searchV dec ok f fuel ctr k = some (c, v) → ∀ j, ctr ≤ j → j < c → ∀ u, dec (f j) = some u → ok u = false
  | 0, _, _, h => by cases h
  | fuel + 1, ctr, k, h => by
    intro j h1 h2 u hu
    unfold searchV at h
    rcases hd : dec (f ctr) with _ | w
    · rw [hd] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · rw [hd] at hu; cases hu
      · exact searchV_first h j h1 h2 u hu
    · rw [hd] at h
      dsimp only at h
      split_ifs at h with hw
      · have := congrArg Prod.fst (Option.some.inj h); dsimp only at this; omega
      · rcases Nat.eq_or_lt_of_le h1 with rfl | h1
        · rw [hd] at hu; rw [← Option.some.inj hu]; simpa using hw
        · rcases k with _ | k
          · cases h
          · exact searchV_first h j h1 h2 u hu

theorem decodeHWots_ok {l : Nat} (hl : l < 4) {a : BitVec 256} {x : List Nat × Nat} (h : decodeHWots l a = some x) : WotsOK l x.1 := by
  simp only [decodeHWots] at h
  split_ifs at h
  obtain rfl := Option.some.inj h
  exact unrankWots_ok hl (Nat.mod_lt _ (by interval_cases l <;> decide))

theorem decodeHWotsTarget_iff {l t : Nat} {a : BitVec 256} {ds : List Nat} : decodeHWotsTarget l t a = some ds ↔ decodeHWots l a = some (ds, t) := by
  unfold decodeHWotsTarget
  rcases decodeHWots l a with _ | ⟨v, c⟩
  · simp
  · by_cases hc : c = t <;> simp [hc]

theorem decodeHWotsTarget_ok {l t : Nat} (hl : l < 4) {a : BitVec 256} {ds : List Nat} (h : decodeHWotsTarget l t a = some ds) : WotsOK l ds :=
  decodeHWots_ok hl (decodeHWotsTarget_iff.1 h)

theorem wotsOK_getD_le {l : Nat} {ds : List Nat} (h : WotsOK l ds) (c : Nat) : ds.getD c 0 ≤ htW l - 1 := by
  by_cases hc : c < ds.length
  · rw [List.getD_eq_getElem _ _ hc]; have := h.2.1 _ (List.getElem_mem hc); omega
  · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _

/-! ### One layer -/

/-- Rows of the tree of leaf `w` below the root, and of the top tree. -/
def rowsOf (v : CircuitVals) (w : WotsLeaf) : List (List Node) := (List.range (htHeight w.l.val)).map (htRow v w.l w.tree)
def topRows (v : CircuitVals) : List (List Node) := (List.range 9).map (htRow v 3 ⟨0, by decide⟩)

/-- **Counter and word of leaf `w`.** -/
def leafWord (h : Hash) (v : CircuitVals) (w : WotsLeaf) : Option (Nat × List Nat) :=
  searchV (decodeHWotsTarget w.l.val (auth0CarryOf v w)) (skipOK w.l.val) (fun c => h (wotsQuery w c (msgPair v w).1 (msgPair v w).2))
    (htMaxCtr w.l.val) 0 SKIP_K

theorem leafWord_spec {h : Hash} {v : CircuitVals} {w : WotsLeaf} {x : Nat × List Nat} (hx : leafWord h v w = some x) : x.1 < htMaxCtr w.l.val ∧
    decodeHWots w.l.val (h (wotsQuery w x.1 (msgPair v w).1 (msgPair v w).2)) = some (x.2, auth0CarryOf v w) ∧
    WotsOK w.l.val x.2 ∧ startsOf w.l.val x.2 ≤ START_MAX := by
  obtain ⟨n, hn, e, -, h2, h3, -⟩ := searchV_some hx
  exact ⟨by omega, decodeHWotsTarget_iff.1 h2, decodeHWotsTarget_ok w.l.isLt h2, of_decide_eq_true h3⟩

/-- What the layer of leaf `w` adds to a signature, for counter and word `x`: circuit values only. -/
def layerOut (v : CircuitVals) (w : WotsLeaf) (x : Nat × List Nat) : LayerOut :=
  ⟨x.1, (auth0Strip w.l.val (labelNode v (.inr (auth0Site w)))).1, openedAt v w.l w.tree w.leaf x.2, authPath (rowsOf v w) w.l.val w.leaf.val,
    if w.l.val = 3 then (0, 0) else topPair (rowsOf v w) w.l.val⟩

theorem wotsLeafAt_three (p : HTPos) : wotsLeafAt 3 p = ⟨3, ⟨0, by decide⟩, p.lf3⟩ := by
  have e : (⟨htTree 3 p.nat, htTree_lt (by decide) p.nat_lt⟩ : TreeN 3) = ⟨0, by decide⟩ := by
    have := htTree_lt (l := 3) (by decide) p.nat_lt
    apply Fin.ext; change htTree 3 p.nat < 1 at this; dsimp only; omega
  unfold wotsLeafAt
  exact congrArg (fun t : TreeN 3 => (⟨3, t, p.lf3⟩ : WotsLeaf)) e

theorem rowsOf_three (v : CircuitVals) (p : HTPos) : rowsOf v (wotsLeafAt 3 p) = topRows v := by rw [wotsLeafAt_three]; rfl

/-- The next leaf signs the top pair of this tree. -/
theorem layerOut_top (v : CircuitVals) (p : HTPos) {l : Nat} (hl : l < 3) (x : Nat × List Nat) :
    (layerOut v (wotsLeafAt ⟨l, by omega⟩ p) x).top = msgPair v (wotsLeafAt ⟨l + 1, by omega⟩ p) := by
  rw [msgPair_succ p l hl]
  unfold layerOut
  rw [if_neg (by change ¬ l = 3; omega)]
  exact topPair_rows _ _

/-- All chain starts and guard starts are the ones that the scheme derives from `sk`. -/
structure Starts (h : Hash) (sk : BitVec 128) (v : CircuitVals) : Prop where
  tree : ∀ l tree, TreeStarts h sk v l tree
  guard : ∀ pos, GuardStarts h sk v pos

theorem starts_honestVals (h : Hash) (sk : BitVec 128) : Starts h sk (honestVals h sk) := ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

section
variable {h : Hash} {v : CircuitVals} (ha : SiteAgrees h v)
include ha

theorem eval_signLayer_three (sk : BitVec 128) (p : HTPos) (hst : Starts h sk v) :
    evalWithAnswerFn h (signLayerM sk (topRows v) p 3 (msgPair v (wotsLeafAt 3 p))) =
      (leafWord h v (wotsLeafAt 3 p)).map (layerOut v (wotsLeafAt 3 p)) := by
  have ht : htTree 3 p.nat = 0 := congrArg (fun w : WotsLeaf => w.tree.val) (wotsLeafAt_three p)
  have h0 := authPath_auth0 (v := v) (wotsLeafAt 3 p)
  have hs : evalWithAnswerFn h (searchSkipM (fun ctr => wireHWots 3 (htTree 3 p.nat) (p.leafAt 3) ctr (msgPair v (wotsLeafAt 3 p)).1
      (msgPair v (wotsLeafAt 3 p)).2) (decodeHWotsTarget 3 (auth0Strip 3 ((authPath (topRows v) 3 (p.leafAt 3)).getD 0 0)).2) (skipOK 3)
      (htMaxCtr 3) 0 SKIP_K) = leafWord h v (wotsLeafAt 3 p) := by
    rw [eval_searchSkipM, ← rowsOf_three v p]
    unfold rowsOf
    rw [show (authPath ((List.range (htHeight (wotsLeafAt 3 p).l.val)).map (htRow v (wotsLeafAt 3 p).l (wotsLeafAt 3 p).tree)) 3 (p.leafAt 3)).getD 0 0 = _ from h0]
    rfl
  unfold signLayerM
  dsimp only
  rw [if_pos rfl, evalWithAnswerFn_bind, hs]
  rcases hx : leafWord h v (wotsLeafAt 3 p) with _ | x
  · rfl
  have hds := (leafWord_spec hx).2.2.1
  have hch : evalWithAnswerFn h (seqM (fun c => htChainM 3 0 (p.leafAt 3) c 0 (htW 3 - 1 - x.2.getD c 0)
      (startOf (coefsAt h sk 3 0 (p.leafAt 3 / 4)) (p.leafAt 3) c)) (htL 3) 0) = openedAt v (wotsLeafAt 3 p).l (wotsLeafAt 3 p).tree (wotsLeafAt 3 p).leaf x.2 := by
    rw [wotsLeafAt_three, eval_seqM_range, ← map_finRange]
    refine List.map_congr_left fun c _ => ?_
    have e1 := eval_htChainM ha 3 ⟨0, by decide⟩ p.lf3 c (htW 3 - 1 - x.2.getD c.val 0) 0 (by change 0 + _ ≤ htW 3 - 1; omega)
    simp only [Nat.zero_add] at e1
    have e0 := hst.tree 3 ⟨0, by decide⟩ p.lf3 c
    rw [show labelNode v (chainLabel 3 ⟨0, by decide⟩ p.lf3 c 0 (Nat.zero_le _)) = _ from e0] at e1
    exact e1
  change evalWithAnswerFn h (coefsM sk 3 0 (p.leafAt 3 / 4) >>= fun co => seqM (fun c => htChainM 3 0 (p.leafAt 3) c 0 (htW 3 - 1 - x.2.getD c 0)
      (startOf co (p.leafAt 3) c)) (htL 3) 0 >>= fun chains => pure (some (⟨x.1, (auth0Strip 3 ((authPath (topRows v) 3 (p.leafAt 3)).getD 0 0)).1,
        chains, authPath (topRows v) 3 (p.leafAt 3), (0, 0)⟩ : LayerOut))) = _
  rw [evalWithAnswerFn_bind, eval_coefsM, evalWithAnswerFn_bind, hch, evalWithAnswerFn_pure, Option.map_some]
  unfold layerOut
  rw [← h0, if_pos (show (wotsLeafAt 3 p).l.val = 3 from rfl)]
  change _ = some (⟨x.1, (auth0Strip 3 ((authPath (rowsOf v (wotsLeafAt 3 p)) 3 (p.leafAt 3)).getD 0 0)).1, _, authPath (rowsOf v (wotsLeafAt 3 p)) 3 (p.leafAt 3), (0, 0)⟩ : LayerOut)
  rw [rowsOf_three]

theorem eval_signLayer_low (sk : BitVec 128) (lv3 : List (List Node)) (p : HTPos) (l : Fin 4) (hl : l.val < 3) (hst : Starts h sk v) :
    evalWithAnswerFn h (signLayerM sk lv3 p l.val (msgPair v (wotsLeafAt l p))) = (leafWord h v (wotsLeafAt l p)).map (layerOut v (wotsLeafAt l p)) := by
  have hf := HTPos.leafAt_lt p l.isLt
  have h2 : htN l.val % 4 = 0 := by
    have : ∀ l < 3, htN l % 4 = 0 := by decide
    exact this _ hl
  have hxor := xor_one_eq (p.leafAt l.val)
  have hf' : p.leafAt l.val ^^^ 1 < htN l.val := by rw [hxor]; split_ifs <;> omega
  have hq : (p.leafAt l.val ^^^ 1) / 4 = p.leafAt l.val / 4 := by rw [hxor]; split_ifs <;> omega
  have h0 : labelNode v (.inr (auth0Site (wotsLeafAt l p))) = labelNode v (.inr (.htLeaf l (treeAt l p) ⟨p.leafAt l.val ^^^ 1, hf'⟩)) := by
    rw [auth0_leaf (wotsLeafAt l p) hl]; exact dif_pos hf'
  have hsib := eval_htLeafM ha l (treeAt l p) ⟨p.leafAt l.val ^^^ 1, hf'⟩ (coefsAt h sk l.val (htTree l.val p.nat) (p.leafAt l.val / 4)) []
    (fun c => by rw [hst.tree l (treeAt l p)]; unfold prfStarts; dsimp only; rw [hq]; rfl) (fun _ _ => Nat.zero_le _)
  have hd : signLayerM sk lv3 p l.val (msgPair v (wotsLeafAt l p)) = (coefsM sk l.val (htTree l.val p.nat) (p.leafAt l.val / 4) >>= fun co =>
      htLeafM l.val (htTree l.val p.nat) (p.leafAt l.val ^^^ 1) co [] >>= fun s =>
      searchSkipM (fun ctr => wotsQuery (wotsLeafAt l p) ctr (msgPair v (wotsLeafAt l p)).1 (msgPair v (wotsLeafAt l p)).2)
        (decodeHWotsTarget l.val (auth0Strip l.val s.1).2) (skipOK l.val) (htMaxCtr l.val) 0 SKIP_K >>= fun o => match o with
        | none => pure none
        | some (ctr, ds) => htTreeM sk l.val (htTree l.val p.nat) (some ⟨p.leafAt l.val ^^^ 1, co, s.1⟩) ds >>= fun t =>
          pure (some ⟨ctr, (auth0Strip l.val s.1).1, t.2.getD (p.leafAt l.val) [], authPath t.1 l.val (p.leafAt l.val), topPair t.1 l.val⟩)) := by
    unfold signLayerM; dsimp only; rw [if_neg (by omega)]; rfl
  rw [hd, evalWithAnswerFn_bind, eval_coefsM, evalWithAnswerFn_bind]
  rw [show evalWithAnswerFn h (htLeafM l.val (htTree l.val p.nat) (p.leafAt l.val ^^^ 1) (coefsAt h sk l.val (htTree l.val p.nat) (p.leafAt l.val / 4)) []) = _ from hsib]
  dsimp only
  rw [← h0, evalWithAnswerFn_bind, eval_searchSkipM]
  rw [show searchV (decodeHWotsTarget l.val (auth0Strip l.val (labelNode v (.inr (auth0Site (wotsLeafAt l p))))).2) (skipOK l.val)
    (fun c => h (wotsQuery (wotsLeafAt l p) c (msgPair v (wotsLeafAt l p)).1 (msgPair v (wotsLeafAt l p)).2)) (htMaxCtr l.val) 0 SKIP_K =
      leafWord h v (wotsLeafAt l p) from rfl]
  rcases hx : leafWord h v (wotsLeafAt l p) with _ | x
  · rfl
  have hds := (leafWord_spec hx).2.2.1
  have ht := eval_htTreeM ha sk l (treeAt l p) (some ⟨p.leafAt l.val ^^^ 1, coefsAt h sk l.val (htTree l.val p.nat) (p.leafAt l.val / 4),
    labelNode v (.inr (auth0Site (wotsLeafAt l p)))⟩) x.2 (hst.tree _ _) (fun c _ => wotsOK_getD_le hds c) (fun q e => by
      obtain rfl := Option.some.inj e
      exact ⟨by dsimp only; rw [hq]; rfl, auth0_leaf (wotsLeafAt l p) hl⟩)
  dsimp only
  rw [evalWithAnswerFn_bind, show evalWithAnswerFn h (htTreeM sk l.val (htTree l.val p.nat) _ x.2) = _ from ht, evalWithAnswerFn_pure, Option.map_some]
  dsimp only
  rw [getD_map_range _ _ hf]
  unfold layerOut
  rw [if_neg (show ¬ (wotsLeafAt l p).l.val = 3 by change ¬ l.val = 3; omega)]
  have hne : ¬ (some (p.leafAt l.val ^^^ 1) = some (p.leafAt l.val)) := fun e => xor_one_ne _ (Option.some.inj e)
  have ho : ∀ co nd, (leafOut v l (treeAt l p) (some ⟨p.leafAt l.val ^^^ 1, co, nd⟩) x.2 (p.leafAt l.val)).2 = openedVal v l (treeAt l p) x.2 (p.leafAt l.val) :=
    fun co nd => if_neg hne
  rw [ho]
  unfold openedVal
  rw [dif_pos hf]
  rfl

/-- **One layer**: the circuit's values at the word of the leaf, or failure if the leaf finds no word. -/
theorem eval_signLayerM (sk : BitVec 128) (p : HTPos) (l : Fin 4) (hst : Starts h sk v) :
    evalWithAnswerFn h (signLayerM sk (topRows v) p l.val (msgPair v (wotsLeafAt l p))) = (leafWord h v (wotsLeafAt l p)).map (layerOut v (wotsLeafAt l p)) := by
  by_cases hl : l.val < 3
  · exact eval_signLayer_low ha sk _ p l hl hst
  · obtain rfl : l = 3 := Fin.ext (by have := l.isLt; change l.val = 3; omega)
    exact eval_signLayer_three ha sk p hst

/-! ### One attempt -/

omit ha in
/-- Counters and words of the four leaves on the route of `p`, if all four find one. -/
def routeWords (h : Hash) (v : CircuitVals) (p : HTPos) : Option (Fin 4 → Nat × List Nat) :=
  if hw : ∀ l, (leafWord h v (wotsLeafAt l p)).isSome then some fun l => (leafWord h v (wotsLeafAt l p)).get (hw l) else none

omit ha in
theorem routeWords_iff {p : HTPos} {x : Fin 4 → Nat × List Nat} : routeWords h v p = some x ↔ ∀ l, leafWord h v (wotsLeafAt l p) = some (x l) := by
  unfold routeWords
  constructor
  · intro e l
    split_ifs at e with hw
    rw [← Option.some.inj e]; exact (Option.some_get _).symm
  · intro e
    rw [dif_pos fun l => by rw [e l]; rfl]
    congr 1; funext l; exact Option.some.inj ((Option.some_get _).trans (e l))

omit ha in
theorem routeWords_none {p : HTPos} : routeWords h v p = none ↔ ∃ l, leafWord h v (wotsLeafAt l p) = none := by
  unfold routeWords
  split_ifs with hw
  · exact ⟨fun e => (nomatch e), fun ⟨l, e⟩ => by have := hw l; rw [e] at this; cases this⟩
  · refine ⟨fun _ => ?_, fun _ => rfl⟩
    obtain ⟨l, hl⟩ := not_forall.1 hw
    exact ⟨l, Option.not_isSome_iff_eq_none.1 hl⟩

omit ha in
/-- Few-time part of a signature: edges and path. -/
def ftsEdges (v : CircuitVals) (gd : GoodDigest) : List Node :=
  (List.range 15).flatMap fun r => (List.range (roundL r)).map (edgeOut v (posFin gd.pos) r (gd.owner r) (gd.ch.leaf r) (gd.ch.digits r))
omit ha in
def ftsPath (v : CircuitVals) (gd : GoodDigest) : List Node := (List.range gd.pos.uLog).map fun j => ownerVal v (posFin gd.pos) j (gd.owner 0 / 2 ^ j ^^^ 1)

omit ha in
/-- **Signature of the digest `gd` with salt `r` and the counters and words `x`: circuit values only.** -/
def sigVals (v : CircuitVals) (r : RVal) (gd : GoodDigest) (x : Fin 4 → Nat × List Nat) : ParsedSig :=
  mkSig r (topSib (topRows v) gd.pos.lf3.val) (guardVal v (posFin gd.pos) (gd.owner 14) (gd.ch.leaf 14) (19 - (gd.ch.digits 14).getD 2 0))
    (fun l => [layerOut v (wotsLeafAt 0 gd.pos) (x 0), layerOut v (wotsLeafAt 1 gd.pos) (x 1), layerOut v (wotsLeafAt 2 gd.pos) (x 2),
      layerOut v (wotsLeafAt 3 gd.pos) (x 3)].getD l (layerOut v (wotsLeafAt 3 gd.pos) (x 3)))
    (ftsEdges v gd) (ftsPath v gd)

omit ha in
/-- Result of one attempt, from the words `W` of the leaves: all four counters and words, or the first layer that fails. -/
def attemptV (W : WotsLeaf → Option (Nat × List Nat)) (p : HTPos) : Nat ⊕ (Fin 4 → Nat × List Nat) :=
  match W (wotsLeafAt 0 p) with
  | none => .inl 0
  | some x0 => match W (wotsLeafAt 1 p) with
    | none => .inl 1
    | some x1 => match W (wotsLeafAt 2 p) with
      | none => .inl 2
      | some x2 => match W (wotsLeafAt 3 p) with
        | none => .inl 3
        | some x3 => .inr ![x0, x1, x2, x3]

omit ha in
theorem attemptV_spec (W : WotsLeaf → Option (Nat × List Nat)) (p : HTPos) :
    (∃ x, attemptV W p = .inr x ∧ ∀ l, W (wotsLeafAt l p) = some (x l)) ∨ ∃ l : Fin 4, attemptV W p = .inl l.val ∧ W (wotsLeafAt l p) = none := by
  unfold attemptV
  rcases e0 : W (wotsLeafAt 0 p) with _ | x0
  · exact .inr ⟨0, rfl, e0⟩
  rcases e1 : W (wotsLeafAt 1 p) with _ | x1
  · exact .inr ⟨1, rfl, e1⟩
  rcases e2 : W (wotsLeafAt 2 p) with _ | x2
  · exact .inr ⟨2, rfl, e2⟩
  rcases e3 : W (wotsLeafAt 3 p) with _ | x3
  · exact .inr ⟨3, rfl, e3⟩
  refine .inl ⟨_, rfl, fun l => ?_⟩
  fin_cases l
  exacts [e0, e1, e2, e3]

/-- **One attempt, exactly.** -/
theorem eval_signAttempt_eq (sk : BitVec 128) (r : RVal) (gd : GoodDigest) (hst : Starts h sk v) :
    evalWithAnswerFn h (signAttemptM sk (topRows v) r gd) = (attemptV (leafWord h v) gd.pos).map id fun x => encodeSig (sigVals v r gd x) := by
  have hL := fun l => eval_signLayerM ha sk gd.pos l hst
  have h0 := hL 0; have h1 := hL 1; have h2 := hL 2; have h3 := hL 3
  rw [msgPair_zero] at h0
  unfold signAttemptM attemptV
  rw [evalWithAnswerFn_bind, eval_ftsSignM ha sk gd (hst.guard _)]
  dsimp only
  rw [evalWithAnswerFn_bind, show evalWithAnswerFn h (signLayerM sk (topRows v) gd.pos 0 _) = _ from h0]
  rcases leafWord h v (wotsLeafAt 0 gd.pos) with _ | x0
  · rfl
  dsimp only [Option.map_some]
  rw [evalWithAnswerFn_bind, show (layerOut v (wotsLeafAt 0 gd.pos) x0).top = msgPair v (wotsLeafAt 1 gd.pos) from layerOut_top v gd.pos (l := 0) (by decide) x0]
  rw [show evalWithAnswerFn h (signLayerM sk (topRows v) gd.pos 1 _) = _ from h1]
  rcases leafWord h v (wotsLeafAt 1 gd.pos) with _ | x1
  · rfl
  dsimp only [Option.map_some]
  rw [evalWithAnswerFn_bind, show (layerOut v (wotsLeafAt 1 gd.pos) x1).top = msgPair v (wotsLeafAt 2 gd.pos) from layerOut_top v gd.pos (l := 1) (by decide) x1]
  rw [show evalWithAnswerFn h (signLayerM sk (topRows v) gd.pos 2 _) = _ from h2]
  rcases leafWord h v (wotsLeafAt 2 gd.pos) with _ | x2
  · rfl
  dsimp only [Option.map_some]
  rw [evalWithAnswerFn_bind, show (layerOut v (wotsLeafAt 2 gd.pos) x2).top = msgPair v (wotsLeafAt 3 gd.pos) from layerOut_top v gd.pos (l := 2) (by decide) x2]
  rw [show evalWithAnswerFn h (signLayerM sk (topRows v) gd.pos 3 _) = _ from h3]
  rcases leafWord h v (wotsLeafAt 3 gd.pos) with _ | x3 <;> rfl

/-- **One attempt**: the signature if all four leaves find a word, else a layer whose leaf finds none. -/
theorem eval_signAttemptM (sk : BitVec 128) (r : RVal) (gd : GoodDigest) (hst : Starts h sk v) :
    (∃ x, routeWords h v gd.pos = some x ∧ evalWithAnswerFn h (signAttemptM sk (topRows v) r gd) = .inr (encodeSig (sigVals v r gd x))) ∨
    ∃ l : Fin 4, leafWord h v (wotsLeafAt l gd.pos) = none ∧ evalWithAnswerFn h (signAttemptM sk (topRows v) r gd) = .inl l.val := by
  rw [eval_signAttempt_eq ha sk r gd hst]
  rcases attemptV_spec (leafWord h v) gd.pos with ⟨x, e, hx⟩ | ⟨l, e, hl⟩
  · exact .inl ⟨x, routeWords_iff.2 hx, by rw [e]; rfl⟩
  · exact .inr ⟨l, hl, by rw [e]; rfl⟩

/-! ### All attempts -/

omit ha in
/-- Digest of trial `i`. -/
def trialDigest (h : Hash) (v : CircuitVals) (r0 : RVal) (msg : Message) (i : Nat) : Option GoodDigest :=
  decodeHMsgTarget (l3CarryOf v) (h (wireHMsg (rAt r0 i) msg))

omit ha in
/-- Trial `i` gives the signature `sig`. -/
def TrialOk (h : Hash) (v : CircuitVals) (r0 : RVal) (msg : Message) (i : Nat) (sig : Sig) : Prop :=
  ∃ gd x, trialDigest h v r0 msg i = some gd ∧ routeWords h v gd.pos = some x ∧ sig = encodeSig (sigVals v (rAt r0 i) gd x)
omit ha in
/-- Trial `i` gives no digest, or a digest with a leaf that finds no word. -/
def TrialBad (h : Hash) (v : CircuitVals) (r0 : RVal) (msg : Message) (i : Nat) : Prop :=
  ∀ gd, trialDigest h v r0 msg i = some gd → routeWords h v gd.pos = none

omit ha in
theorem trialOk_or_bad (r0 : RVal) (msg : Message) (i : Nat) : (∃ sig, TrialOk h v r0 msg i sig) ∨ TrialBad h v r0 msg i := by
  rcases hd : trialDigest h v r0 msg i with _ | gd
  · exact .inr fun gd e => by rw [hd] at e; cases e
  · rcases hx : routeWords h v gd.pos with _ | x
    · exact .inr fun gd' e => by rw [hd] at e; rw [← Option.some.inj e]; exact hx
    · exact .inl ⟨_, gd, x, hd, hx, rfl⟩

omit ha in
theorem trialOk_not_bad {r0 : RVal} {msg : Message} {i : Nat} {sig : Sig} (a : TrialOk h v r0 msg i sig) : ¬ TrialBad h v r0 msg i := by
  obtain ⟨gd, x, hd, hx, -⟩ := a
  intro b; rw [b gd hd] at hx; cases hx

omit ha in
/-- The lists of failed leaves are right. -/
structure BadOk (h : Hash) (v : CircuitVals) (bad3 : List Nat) (bad2 : List (Nat × Nat)) : Prop where
  three : ∀ p : HTPos, p.lf3.val ∈ bad3 → leafWord h v (wotsLeafAt 3 p) = none
  two : ∀ p : HTPos, (p.lf3.val, p.lf2.val) ∈ bad2 → leafWord h v (wotsLeafAt 2 p) = none

omit ha in
theorem wotsLeafAt_three_congr {p q : HTPos} (e : p.lf3.val = q.lf3.val) : wotsLeafAt 3 p = wotsLeafAt 3 q := by
  rw [wotsLeafAt_three, wotsLeafAt_three, Fin.ext e]
omit ha in
theorem wotsLeafAt_two_congr {p q : HTPos} (e3 : p.lf3.val = q.lf3.val) (e2 : p.lf2.val = q.lf2.val) : wotsLeafAt 2 p = wotsLeafAt 2 q := by
  have ht : ∀ p : HTPos, htTree 2 p.nat = p.lf3.val := fun p => by
    have := p.lt; change p.nat / 2 ^ 28 = _; unfold HTPos.nat; omega
  have : htTree 2 p.nat = htTree 2 q.nat := by rw [ht, ht, e3]
  unfold wotsLeafAt
  exact congrArg₂ (fun (t : TreeN 2) (f : Fin (htN 2)) => (⟨2, t, f⟩ : WotsLeaf)) (Fin.ext this) (Fin.ext e2)

omit ha in
theorem decodeHMsgTarget_congr {f g : Nat → Nat} (e : ∀ lf < htN 3, f lf = g lf) (a : BitVec 256) : decodeHMsgTarget f a = decodeHMsgTarget g a := by
  unfold decodeHMsgTarget
  rcases decodeHMsg a with _ | ⟨gd, c⟩
  · rfl
  · dsimp only; rw [e _ gd.pos.lf3.isLt]

omit ha in
/-- Result of the trials `[a, a + n)` after `rej` failed attempts: the first good trial; or nothing, and then every trial is bad or more than
`REJ_CAP` attempts failed. -/
structure LoopRes (h : Hash) (v : CircuitVals) (r0 : RVal) (msg : Message) (a n rej : Nat) (o : Option Sig) : Prop where
  ofSome : ∀ sig, o = some sig → ∃ i, a ≤ i ∧ i < a + n ∧ TrialOk h v r0 msg i sig ∧ ∀ j, a ≤ j → j < i → TrialBad h v r0 msg j
  ofNone : o = none → (∀ j, a ≤ j → j < a + n → TrialBad h v r0 msg j) ∨
    ∃ S : Finset Nat, REJ_CAP < rej + S.card ∧ ∀ j ∈ S, a ≤ j ∧ j < a + n ∧ TrialBad h v r0 msg j ∧ (trialDigest h v r0 msg j).isSome

omit ha in
/-- A bad trial, then the rest. -/
theorem LoopRes.step {r0 : RVal} {msg : Message} {a n rej rej' : Nat} (ht : TrialBad h v r0 msg a)
    (hr : rej' ≤ rej + if (trialDigest h v r0 msg a).isSome then 1 else 0) {o : Option Sig} (H : LoopRes h v r0 msg (a + 1) n rej' o) :
    LoopRes h v r0 msg a (n + 1) rej o := by
  refine ⟨fun sig e => ?_, fun e => ?_⟩
  swap
  · rcases H.ofNone e with ih | ⟨S, hS, ih⟩
    · refine .inl fun j h1 h2 => ?_
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact ht
      · exact ih j h1 (by omega)
    · refine .inr ?_
      by_cases hs : (trialDigest h v r0 msg a).isSome
      · rw [if_pos hs] at hr
        have hn : a ∉ S := fun hm => by have := (ih _ hm).1; omega
        refine ⟨insert a S, by rw [Finset.card_insert_of_notMem hn]; omega, fun j hj => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact ⟨le_rfl, by omega, ht, hs⟩
        · obtain ⟨a, b, c⟩ := ih j hj; exact ⟨by omega, by omega, c⟩
      · rw [if_neg hs] at hr
        exact ⟨S, by omega, fun j hj => by obtain ⟨a, b, c⟩ := ih j hj; exact ⟨by omega, by omega, c⟩⟩
  · obtain ⟨i, h1, h2, h3, h4⟩ := H.ofSome sig e
    refine ⟨i, by omega, by omega, h3, fun j a b => ?_⟩
    rcases Nat.eq_or_lt_of_le a with rfl | a
    · exact ht
    · exact h4 j a b

/-- **All attempts.** -/
theorem eval_signLoopM (sk : BitVec 128) (msg : Message) (r0 : RVal) (hst : Starts h sk v) : ∀ fuel trial rej bad3 bad2, BadOk h v bad3 bad2 →
    LoopRes h v r0 msg trial fuel rej (evalWithAnswerFn h (signLoopM sk msg (topRows v) r0 fuel trial rej bad3 bad2))
  | 0, trial, _, _, _, _ => ⟨fun _ e => (nomatch (show none = some _ from e)), fun _ => .inl fun j _ _ => by omega⟩
  | fuel + 1, trial, rej, bad3, bad2, hb => by
    have step := fun rej' b3 b2 (hb' : BadOk h v b3 b2) (ht : TrialBad h v r0 msg trial)
      (hr : rej' ≤ rej + if (trialDigest h v r0 msg trial).isSome then 1 else 0) =>
      LoopRes.step ht hr (eval_signLoopM sk msg r0 hst fuel (trial + 1) rej' b3 b2 hb')
    have hdec : decodeHMsgTarget (fun lf3 => (authTopStrip (topSib (topRows v) lf3)).2) (h (wireHMsg (rAt r0 trial) msg)) = trialDigest h v r0 msg trial :=
      decodeHMsgTarget_congr (fun lf hf => l3CarryOf_eq hf) _
    rw [signLoopM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, hdec]
    rcases hd : trialDigest h v r0 msg trial with _ | gd
    · exact step rej bad3 bad2 hb (fun gd e => by rw [hd] at e; cases e) (Nat.le_add_right _ _)
    have hbad : ∀ l : Fin 4, leafWord h v (wotsLeafAt l gd.pos) = none → TrialBad h v r0 msg trial := fun l e gd' e' => by
      rw [hd] at e'; rw [← Option.some.inj e']; exact routeWords_none.2 ⟨l, e⟩
    dsimp only
    by_cases hc : (bad3.contains gd.pos.lf3.val || bad2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true
    · rw [if_pos hc]
      refine step rej bad3 bad2 hb ?_ (Nat.le_add_right _ _)
      rcases Bool.or_eq_true_iff.1 hc with hc | hc
      · exact hbad 3 (hb.three _ (List.contains_iff_mem.1 hc))
      · exact hbad 2 (hb.two _ (List.contains_iff_mem.1 hc))
    rw [if_neg hc, evalWithAnswerFn_bind]
    rcases eval_signAttemptM ha sk (rAt r0 trial) gd hst with ⟨x, hx, e⟩ | ⟨l, hl, e⟩
    · rw [e]
      refine ⟨fun sig e => ?_, fun e => (nomatch (show some _ = none from e))⟩
      obtain rfl := Option.some.inj (show some _ = some sig from e)
      exact ⟨trial, le_rfl, by omega, ⟨gd, x, hd, hx, rfl⟩, fun j a b => by omega⟩
    · rw [e]
      dsimp only
      have hT := hbad l hl
      by_cases hcap : rej + 1 > REJ_CAP
      · rw [if_pos hcap]
        exact ⟨fun _ e => (nomatch (show none = some _ from e)), fun _ => .inr ⟨{trial}, by rw [Finset.card_singleton]; exact hcap, fun j hj => by
          rw [Finset.mem_singleton.1 hj]; exact ⟨le_rfl, by omega, hT, by rw [hd]; rfl⟩⟩⟩
      · rw [if_neg hcap]
        refine step (rej + 1) _ _ ⟨fun p hp => ?_, fun p hp => ?_⟩ hT (by rw [hd]; exact le_rfl)
        · split_ifs at hp with h3
          · rcases List.mem_cons.1 hp with hp | hp
            · obtain rfl : l = 3 := Fin.ext h3
              rw [wotsLeafAt_three_congr hp]; exact hl
            · exact hb.three p hp
          · exact hb.three p hp
        · split_ifs at hp with h2
          · rcases List.mem_cons.1 hp with hp | hp
            · obtain rfl : l = 2 := Fin.ext h2
              rw [wotsLeafAt_two_congr (congrArg Prod.fst hp) (congrArg Prod.snd hp)]; exact hl
            · exact hb.two p hp
          · exact hb.two p hp

/-- Salt that the signer starts from. -/
def saltOf (h : Hash) (sk : SecretKey) (msg : Message) : RVal := rOfAns (h (wirePrfMsg (skPrfOf sk) msg))

theorem eval_signWithFuel (fuel : Nat) (sk : SecretKey) (msg : Message) (hst : Starts h (skSeedOf sk) v) :
    evalWithAnswerFn h (signWithFuel fuel sk msg) =
      evalWithAnswerFn h (signLoopM (skSeedOf sk) msg (topRows v) (saltOf h sk msg) fuel 0 0 [] []) := by
  have ht := eval_htTreeM ha (skSeedOf sk) 3 ⟨0, by decide⟩ none [] (hst.tree _ _) (fun _ _ => Nat.zero_le _) (fun _ hp => by cases hp)
  have hs : signWithFuel fuel sk msg = htTreeM (skSeedOf sk) (3 : Fin 4).val (⟨0, by decide⟩ : TreeN (3 : Fin 4).val).val none [] >>= fun t =>
    hQuery (wirePrfMsg (skPrfOf sk) msg) >>= fun a => signLoopM (skSeedOf sk) msg t.1 (rOfAns a) fuel 0 0 [] [] := rfl
  rw [hs, evalWithAnswerFn_bind, ht, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  rfl

/-- **The signer on any hash that agrees with the circuit `v`.** -/
theorem eval_signWithFuel_res (fuel : Nat) (sk : SecretKey) (msg : Message) (hst : Starts h (skSeedOf sk) v) :
    LoopRes h v (saltOf h sk msg) msg 0 fuel 0 (evalWithAnswerFn h (signWithFuel fuel sk msg)) := by
  rw [eval_signWithFuel ha fuel sk msg hst]
  exact eval_signLoopM ha (skSeedOf sk) msg (saltOf h sk msg) hst fuel 0 0 [] [] ⟨fun _ hp => (nomatch hp), fun _ hp => (nomatch hp)⟩

theorem eval_signIdeal (sk : SecretKey) (msg : Message) (hst : Starts h (skSeedOf sk) v) :
    LoopRes h v (saltOf h sk msg) msg 0 M_FTS 0 (evalWithAnswerFn h (signIdeal sk msg)) := by
  unfold signIdeal; exact eval_signWithFuel_res ha M_FTS sk msg hst

end

/-- **For every hash, key and message, a signature holds the values of the honest circuit** for the first good trial. -/
theorem signIdeal_circuit (h : Hash) (sk : SecretKey) (msg : Message) {sig : Sig} (hs : evalWithAnswerFn h (signIdeal sk msg) = some sig) :
    ∃ i < M_FTS, TrialOk h (honestVals h (skSeedOf sk)) (saltOf h sk msg) msg i sig ∧
      ∀ j < i, TrialBad h (honestVals h (skSeedOf sk)) (saltOf h sk msg) msg j := by
  have e := eval_signIdeal (circuitOf_agrees h _ _) sk msg (starts_honestVals h (skSeedOf sk))
  obtain ⟨i, -, h2, h3, h4⟩ := e.ofSome sig hs
  exact ⟨i, by omega, h3, fun j hj => h4 j (Nat.zero_le _) hj⟩

end ShrincsGolfCandidate.S2795.Red
