import ShrincsGolfCandidate.Match.RedPlantSite2
import ShrincsGolfCandidate.Match.RedBillDet1
import ShrincsGolfCandidate.Match.RedPkC
import ShrincsGolfCandidate.Match.RedPlantUp2

/-!
# Package C: places of the planted answers (`PkC2.lean`)

P1 of `PlantOver.lean`. `SearchFacts` collects what package B proves about programs on a stream (T1 to T4); everything here takes it as a hypothesis, so
the proof is independent of the search implementation. `PkLink.lean` gives the statements of the outline.
-/

namespace ShrincsGolfCandidate.S2769.Red.PkACD

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2795.Wire (wireBgsPrf wirePrfHt wirePrfMsg wirePrfMsg_inj bgsWord1_lt wirePrf_inj queryTag queryTag_wirePrf queryTag_wirePrfMsg)
open ShrincsGolfCandidate.S2795.Red (readsFrom_congr ctrN CtrN)

/-- T1 to T4 of `PlantTree.lean`. -/
structure SearchFacts : Prop where
  dep : ∀ {α : Type} (p : OracleComp HashSpec α) {f g : Nat → BitVec 256} {n : Nat}, (∀ i < n, f i = g i) → (runS f p 0).2[n]? = (runS g p 0).2[n]?
  eval : ∀ {α : Type} (p : OracleComp HashSpec α) {f : Nat → BitVec 256} {h : Hash},
    (∀ (i : Nat) (q : Query), (runS f p 0).2[i]? = some q → h q = f i) → evalWithAnswerFn h p = (runS f p 0).1
  ctx : ∀ (c c' : Ctx) (tr : Tr) (k : Nat) (f : Nat → BitVec 256), (runS f (searchM c tr k) 0).1 = (runS f (searchM c' tr k) 0).1
  len : ∀ (v : CircuitVals) (f : TimeN → BitVec 256) (t : STree), (srchCalls v f t).length ≤ TIMES
  once : ∀ (v : CircuitVals) (f : TimeN → BitVec 256) (t : STree), (srchCalls v f t).Nodup

theorem stream_val (f : TimeN → BitVec 256) {i : Nat} (h : i < TIMES) : stream f i = f ⟨i, h⟩ := congrArg f (Fin.ext (Nat.mod_eq_of_lt h))

/-! ### A place depends on smaller keys -/

section
variable {t t' : HTab}

theorem vals_dep (h : ∀ j, keyRk j < 5000 → t j = t' j) : t.vals = t'.vals := by
  have h1 : (fun c => t (.prf c)) = fun c => t' (.prf c) := funext fun c => h _ (by show (0 : Nat) < 5000; decide)
  have h2 : (fun s => t (.site s)) = fun s => t' (.site s) := funext fun s => h _ (by
    have := labelDepth_le s
    change 2 * labelDepth (.inr s) + 2 < 5000; omega)
  unfold HTab.vals; rw [h1, h2]

theorem labelNode_congr (hp : ∀ c, t (.prf c) = t' (.prf c)) : ∀ u : Label, (∀ s, u = .inr s → ∀ a ∈ s.readSites, t (.site a) = t' (.site a)) →
    labelNode t.vals u = labelNode t'.vals u := by
  have e : (fun c => t (.prf c)) = fun c => t' (.prf c) := funext hp
  rintro ((g | c) | s) h
  · change seedNode ((prfPlant fun c => t (.prf c)).1 g) = seedNode ((prfPlant fun c => t' (.prf c)).1 g); rw [e]
  · change startNode (prfPlant fun c => t (.prf c)).2 c = startNode (prfPlant fun c => t' (.prf c)).2 c; rw [e]
  · exact siteValue_congr (f := t.vals.av) (f' := t'.vals.av) s (h s rfl)

variable {k : HKey} (h : ∀ j, keyRk j < keyRk k → t j = t' j)
include h

theorem sr_dep (hk : 5000 + TIMES ≤ keyRk k) : t.sr = t'.sr :=
  funext fun x => funext fun i => h (.srch x i) (lt_of_lt_of_le (Nat.add_lt_add_left i.isLt 5000) hk)

theorem carry_dep (w : WotsLeaf) (hk : 5000 ≤ keyRk k) : auth0CarryOf t.vals w = auth0CarryOf t'.vals w := by
  rw [vals_dep fun j hj => h j (lt_of_lt_of_le hj hk)]

theorem canon_dep (s : Site) (hk : 2 * labelDepth (.inr s) + 1 ≤ keyRk k) : canonicalQuery t.vals s = canonicalQuery t'.vals s := by
  exact canonicalQuery_dep s fun j hj => h j (hj.trans_le hk)

theorem keyLoc_dep (B : SearchFacts) (sk : SecretKey) : keyLoc sk t k = keyLoc sk t' k := by
  cases k with
  | prf c => rfl
  | msg m => rfl
  | mid m => exact congrArg some (canon_dep h m.site le_rfl)
  | site s =>
    have hc := canon_dep h s (by show _ ≤ 2 * labelDepth (.inr s) + 2; omega)
    rw [keyLoc_site, keyLoc_site]
    split
    · rfl
    refine congrArg some ?_
    cases s with
    | htLeaf l tree lf =>
      by_cases hd : DBL l.val = true
      · simp only [HTab.siteQ, dif_pos hd]
        rw [h (.mid ⟨⟨l, hd⟩, tree, lf⟩) (by show 2 * labelDepth (.inr (Site.htLeaf l tree lf)) + 1 < 2 * labelDepth (.inr (Site.htLeaf l tree lf)) + 2; omega)]
      · simp only [HTab.siteQ, dif_neg hd]; exact hc
    | _ => exact hc
  | srch x i =>
    have e := vals_dep fun j hj => h j (lt_of_lt_of_le hj (Nat.le_add_right _ _))
    dsimp only [keyLoc]
    rw [e]
    refine callsOf_dep fun j hj => ?_
    have hj' : j < TIMES := hj.trans i.isLt
    rw [stream_val _ hj', stream_val _ hj']
    exact h (.srch x ⟨j, hj'⟩) (Nat.add_lt_add_left hj 5000)
  | root => dsimp only [keyLoc]; rw [sr_dep h le_rfl]
  | rootRep j =>
    fin_cases j
    · exact congrArg (fun x => some (rootRepQuery 0 x)) (h .root (by decide))
    · exact congrArg (fun x => some (rootRepQuery 1 x)) (h (.rootRep 0) (by decide))
  | wots w c => rfl
end

/-! ### Two keys never share a place -/

theorem grpCalls_le (l g : Nat) : grpCalls l g ≤ 13 := by unfold grpCalls grpLeaves; omega
theorem nGrps_le (l : Nat) : nGrps l ≤ 248 := by have := htN_le l; unfold nGrps; omega

/-- A PRF query names its key and its call. -/
theorem prfQuery_inj {sk sk' : BitVec 128} {a b : PrfCall} (h : prfQuery sk a = prfQuery sk' b) : sk = sk' ∧ a = b := by
  have e1 := fun (l : Fin 4) (g : Fin (nGrps l.val)) => (lt_of_lt_of_le g.isLt (nGrps_le l.val)).trans (by decide : 248 < 4096)
  have e2 := fun (l g : Nat) (c : Fin (grpCalls l g)) => (lt_of_lt_of_le c.isLt (grpCalls_le l g)).trans (by decide : 13 < 32)
  cases a with
  | guard p o x => cases b with
    | guard p' o' x' =>
      obtain ⟨_, _, hw, hx, _, hk⟩ := wirePrf_inj (by decide) (by decide) (bgsWord1_lt _ _ _) (bgsWord1_lt _ _ _)
        (x.isLt.trans (by decide)) (x'.isLt.trans (by decide)) (by decide) (by decide) h
      obtain ⟨rfl, ho⟩ := w1_inj (o.isLt.trans (by decide)) (o'.isLt.trans (by decide)) hw
      obtain rfl := Fin.ext ho; obtain rfl := Fin.ext hx; exact ⟨hk, rfl⟩
    | ht l t g c =>
      exact absurd (wirePrf_inj (by decide) (l.isLt.trans (by decide)) (bgsWord1_lt _ _ _) (tree_lt _ t)
        (x.isLt.trans (by decide)) (e1 l g) (by decide) (e2 _ _ c) h).1 (by decide)
  | ht l t g c => cases b with
    | guard p o x =>
      exact absurd (wirePrf_inj (l.isLt.trans (by decide)) (by decide) (tree_lt _ t) (bgsWord1_lt _ _ _)
        (e1 l g) (x.isLt.trans (by decide)) (e2 _ _ c) (by decide) h).1 (by decide)
    | ht l' t' g' c' =>
      obtain ⟨_, hl, ht, hg, hc, hk⟩ := wirePrf_inj (l.isLt.trans (by decide)) (l'.isLt.trans (by decide)) (tree_lt _ t) (tree_lt _ t')
        (e1 l g) (e1 l' g') (e2 _ _ c) (e2 _ _ c') h
      obtain rfl := Fin.ext hl
      obtain rfl := Fin.ext ht; obtain rfl := Fin.ext hg; obtain rfl := Fin.ext hc; exact ⟨hk, rfl⟩
theorem queryTag_prfQuery (sk : BitVec 128) (a : PrfCall) : queryTag (prfQuery sk a) = TAG_PRF := by
  cases a <;> exact queryTag_wirePrf _ _ _ _ _ _

/-! #### The second call of a doubled leaf -/

theorem leaf2_ne_site (s : Site) (xs : List Node) (hx : xs.length = (parents s).length) (l tree lf : Nat) (x : BitVec 256) :
    siteQuery s xs ≠ Scheme.Fold.wireLeaf2 l tree lf x := by
  rw [siteQuery_eq s xs (hx.trans (parents_length s))]; unfold Scheme.Fold.wireLeaf2
  exact S2795.Wire.wireCircuit_ne_wireRep (siteAddr_ok s).kind (by decide)
theorem leaf2_ne_node {c : NodeCall} (hc : c.Ok) (l tree lf : Nat) (x : BitVec 256) : c.q ≠ Scheme.Fold.wireLeaf2 l tree lf x := by
  rw [nodeCall_q c]; unfold Scheme.Fold.wireLeaf2
  exact S2795.Wire.wireCircuit_ne_wireRep (nodeCall_addr_ok hc).kind (by decide)
theorem leaf2_ne_root (a b : Node) (l tree lf : Nat) (x : BitVec 256) : rootQuery a b ≠ Scheme.Fold.wireLeaf2 l tree lf x := by
  unfold rootQuery wireHN Scheme.Fold.wireLeaf2
  exact S2795.Wire.wireCircuit_ne_wireRep (by decide) (by decide)
theorem queryTag_wireLeaf2 (l tree lf : Nat) (x : BitVec 256) : queryTag (Scheme.Fold.wireLeaf2 l tree lf x) = TAG_CIRCUIT :=
  S2795.Wire.queryTag_wireRep _ _ _ _ _ _ _

theorem midN_site_inj {m m' : MidN} (e : m.site = m'.site) : m = m' := by
  obtain ⟨⟨l, hl⟩, tr, lf⟩ := m
  obtain ⟨⟨l', hl'⟩, tr', lf'⟩ := m'
  simp only [MidN.site, Site.htLeaf.injEq] at e
  obtain ⟨rfl, e2, e3⟩ := e
  cases e2; cases e3; rfl

theorem leaf2_inj {m m' : MidN} {x x' : BitVec 256}
    (h : Scheme.Fold.wireLeaf2 m.1.1.val m.2.1.val m.2.2.val x = Scheme.Fold.wireLeaf2 m'.1.1.val m'.2.1.val m'.2.2.val x') : m = m' ∧ x = x' := by
  obtain ⟨⟨l, hl⟩, tr, lf⟩ := m
  obtain ⟨⟨l', hl'⟩, tr', lf'⟩ := m'
  unfold Scheme.Fold.wireLeaf2 at h
  obtain ⟨-, e1, e2, e3, -, -, ex⟩ := S2795.Wire.wireRep_inj (by decide) (by decide) (l.isLt.trans (by decide)) (l'.isLt.trans (by decide))
    (tree_lt _ tr) (tree_lt _ tr') (lf.isLt.trans_le ((htN_le _).trans (by decide))) (lf'.isLt.trans_le ((htN_le _).trans (by decide)))
    (by decide) (by decide) (by decide) (by decide) h
  obtain rfl := Fin.ext e1
  obtain rfl := Fin.ext e2
  obtain rfl := Fin.ext e3
  exact ⟨rfl, ex⟩

/-- Where a site answer is asked: its canonical query (not a doubled leaf), or the second call of a doubled leaf. -/
theorem siteQ_cases (t : HTab) (s : Site) :
    (t.siteQ s = canonicalQuery t.vals s ∧ ∀ m : MidN, m.site ≠ s) ∨
      ∃ m : MidN, s = m.site ∧ t.siteQ s = Scheme.Fold.wireLeaf2 m.1.1.val m.2.1.val m.2.2.val (t (.mid m)) := by
  cases s with
  | htLeaf l tree lf =>
    by_cases hd : DBL l.val = true
    · exact .inr ⟨⟨⟨l, hd⟩, tree, lf⟩, rfl, by simp only [HTab.siteQ, dif_pos hd]⟩
    · refine .inl ⟨by simp only [HTab.siteQ, dif_neg hd], fun ⟨⟨l', hl'⟩, tr', lf'⟩ e => ?_⟩
      simp only [MidN.site, Site.htLeaf.injEq] at e
      obtain ⟨rfl, -, -⟩ := e
      exact hd hl'
  | _ => exact .inl ⟨rfl, fun m e => by simp [MidN.site] at e⟩

theorem queryTag_siteQ (t : HTab) (s : Site) : queryTag (t.siteQ s) = TAG_CIRCUIT := by
  rcases siteQ_cases t s with ⟨hq, -⟩ | ⟨m, -, hq⟩
  · rw [hq]; exact queryTag_siteQuery _ _
  · rw [hq]; exact queryTag_wireLeaf2 _ _ _ _

def keyTag : HKey → Nat
  | .prf _ => TAG_PRF
  | .msg _ => TAG_PRF_MSG
  | .wots _ _ => TAG_H_WOTS
  | _ => TAG_CIRCUIT
/-- `TAG_H_WOTS` is also the tag of the message calls in a search. -/
def keyTags (k : HKey) (n : Nat) : Prop := n = keyTag k ∨ (∃ x i, k = .srch x i) ∧ n = TAG_H_WOTS

/-- No layer sends a counter: the counter keys are never asked. -/
theorem wots_loc {sk : SecretKey} {t : HTab} {w : WotsLeaf} {c : CtrN} {q : Query} (h : keyLoc sk t (.wots w c) = some q) : False := by
  cases h

theorem site_loc {sk : SecretKey} {t : HTab} {s : Site} {q : Query}
    (h : keyLoc sk t (.site s) = some q) : s.virtual = false ∧ t.siteQ s = q := by
  rw [keyLoc_site] at h
  split at h
  · contradiction
  · exact ⟨Bool.eq_false_iff.mpr (by assumption), Option.some.inj h⟩

theorem siteQ_of_loc {sk : SecretKey} {t : HTab} {s : Site} {q : Query}
    (h : keyLoc sk t (.site s) = some q) : t.siteQ s = q := by
  rw [keyLoc_site] at h
  split at h
  · cases h
  · exact Option.some.inj h

theorem queryTag_keyLoc {sk : SecretKey} {t : HTab} {k : HKey} {q : Query} (h : keyLoc sk t k = some q) : keyTags k (queryTag q) := by
  cases k with
  | prf c => cases h; exact .inl (queryTag_prfQuery _ _)
  | msg m => cases h; exact .inl (queryTag_wirePrfMsg _ _)
  | site s => rw [← siteQ_of_loc h]; exact .inl (queryTag_siteQ _ _)
  | mid m => cases h; exact .inl (queryTag_siteQuery _ _)
  | srch x i =>
    rcases callsOf_ok (List.mem_of_getElem? h) with ⟨c, -, -, rfl⟩ | ⟨w, a, b, -, rfl⟩
    · exact .inl (queryTag_node c)
    · exact .inr ⟨⟨x, i, rfl⟩, queryTag_wotsQuery _ _ _ _⟩
  | root => cases h; exact .inl (queryTag_root _ _)
  | rootRep j => cases h; exact .inl (S2795.Wire.queryTag_wireHRep _ _ _ _ _ _)
  | wots w c => exact (wots_loc h).elim

theorem canonical_ne_root (v : CircuitVals) (s : Site) (a b : Node) : canonicalQuery v s ≠ rootQuery a b := root_ne_site a b s _ (List.length_map _)

theorem srch_ne_wots {sk : SecretKey} {t : HTab} {x : STree} {i : TimeN} {w : WotsLeaf} {c : CtrN} {q : Query} (_ : keyLoc sk t (.srch x i) = some q)
    (h' : keyLoc sk t (.wots w c) = some q) : False := wots_loc h'

theorem rootRepFrame_query (j : Fin 2) (x : BitVec 256) :
    rootRepFrame (rootRepQuery j x) = some (j, x) :=
  S2795.Red.decodeBy_eq (f := fun a : Fin 2 × BitVec 256 => rootRepQuery a.1 a.2) (a := (j, x))
    (fun _ _ _ _ e => Prod.ext_iff.2 (rootRepQuery_inj e)) trivial

theorem rootRep_ne_site (s : Site) (xs : List Node) (hx : xs.length = (parents s).length)
    (j : Fin 2) (x : BitVec 256) : siteQuery s xs ≠ rootRepQuery j x := by
  rw [siteQuery_eq s xs (hx.trans (parents_length s))]
  unfold rootRepQuery S2795.Wire.wireHRep
  exact S2795.Wire.wireCircuit_ne_wireRep (siteAddr_ok s).kind (by decide)

theorem rootRep_ne_node {c : NodeCall} (hc : c.Ok) (j : Fin 2) (x : BitVec 256) : c.q ≠ rootRepQuery j x := by
  rw [nodeCall_q c]
  unfold rootRepQuery S2795.Wire.wireHRep
  exact S2795.Wire.wireCircuit_ne_wireRep (nodeCall_addr_ok hc).kind (by decide)

theorem rootRep_ne_root (a b : Node) (j : Fin 2) (x : BitVec 256) : rootQuery a b ≠ rootRepQuery j x := by
  unfold rootQuery wireHN rootRepQuery S2795.Wire.wireHRep
  exact S2795.Wire.wireCircuit_ne_wireRep (by decide) (by decide)

theorem rootRep_ne_leaf (m : MidN) (y : BitVec 256) (j : Fin 2) (x : BitVec 256) :
    Scheme.Fold.wireLeaf2 m.1.1.val m.2.1.val m.2.2.val y ≠ rootRepQuery j x := by
  intro e
  unfold Scheme.Fold.wireLeaf2 rootRepQuery S2795.Wire.wireHRep at e
  have hk := (S2795.Wire.wireRep_inj (by decide) (by decide) (m.1.1.isLt.trans (by decide)) (by decide)
    (tree_lt _ m.2.1) (by decide) (m.2.2.isLt.trans_le ((htN_le _).trans (by decide))) (by decide)
    (by decide) (by decide) (by decide) (by omega) e).1
  exact absurd hk (by decide)

theorem keyLoc_inj (B : SearchFacts) (sk : SecretKey) (t : HTab) (k k' : HKey) (q : Query) (h : keyLoc sk t k = some q) (h' : keyLoc sk t k' = some q) :
    k = k' := by
  have ht := queryTag_keyLoc h
  have ht' := queryTag_keyLoc h'
  unfold keyTags at ht ht'
  have hsr : ∀ {s x i}, keyLoc sk t (.site s) = some q → keyLoc sk t (.srch x i) = some q → False := fun {s x i} h h' => by
    have e : t.siteQ s = q := siteQ_of_loc h
    have hm := List.mem_of_getElem? h'
    rcases siteQ_cases t s with ⟨hq, -⟩ | ⟨m, -, hq⟩
    · rw [← e, hq] at hm; exact callsOf_site s _ (List.length_map _) hm
    · rw [← e, hq] at hm
      rcases callsOf_ok hm with ⟨c, hc, -, e2⟩ | ⟨w, a, b, -, e2⟩
      · exact leaf2_ne_node hc _ _ _ _ e2
      · have e1 := queryTag_wireLeaf2 m.1.1.val m.2.1.val m.2.2.val (t (.mid m))
        rw [e2, msgQ, queryTag_wotsQuery] at e1
        exact absurd e1 (by decide)
  have hso : ∀ {s}, keyLoc sk t (.site s) = some q → keyLoc sk t .root = some q → False := fun {s} h h' => by
    have e : t.siteQ s = _ := (siteQ_of_loc h).trans (Option.some.inj h').symm
    rcases siteQ_cases t s with ⟨hq, -⟩ | ⟨m, -, hq⟩
    · rw [hq] at e; exact canonical_ne_root _ _ _ _ e
    · rw [hq] at e; exact leaf2_ne_root _ _ _ _ _ _ e.symm
  have hmr : ∀ {m x i}, keyLoc sk t (.mid m) = some q → keyLoc sk t (.srch x i) = some q → False := fun {m x i} h h' => by
    cases h; exact callsOf_site m.site _ (List.length_map _) (List.mem_of_getElem? h')
  have hmo : ∀ {m}, keyLoc sk t (.mid m) = some q → keyLoc sk t .root = some q → False := fun {m} h h' =>
    canonical_ne_root _ _ _ _ (Option.some.inj (h.trans h'.symm))
  have hsm : ∀ {s m}, keyLoc sk t (.site s) = some q → keyLoc sk t (.mid m) = some q → False := fun {s m} h h' => by
    have e : t.siteQ s = canonicalQuery t.vals m.site := (siteQ_of_loc h).trans (Option.some.inj h').symm
    rcases siteQ_cases t s with ⟨hq, hn⟩ | ⟨m', -, hq⟩
    · rw [hq] at e
      exact hn m (siteQuery_inj (List.length_map _) (List.length_map _) e).1.symm
    · rw [hq] at e; exact leaf2_ne_site m.site _ (List.length_map _) _ _ _ _ e.symm
  have hro : ∀ {x i}, keyLoc sk t (.srch x i) = some q → keyLoc sk t .root = some q → False := fun {x i} h h' => by
    rcases callsOf_ok (List.mem_of_getElem? h) with ⟨c, hc, -, rfl⟩ | ⟨w, a, b, -, rfl⟩
    · exact root_ne_node _ _ hc (Option.some.inj h').symm
    · have e1 := queryTag_root (rootPair t.sr).1 (rootPair t.sr).2
      rw [Option.some.inj h', msgQ, queryTag_wotsQuery] at e1
      exact absurd e1 (by decide)
  have hsp : ∀ {s j}, keyLoc sk t (.site s) = some q → keyLoc sk t (.rootRep j) = some q → False := fun {s j} hs hp => by
    have e : t.siteQ s = rootRepQuery j _ := (siteQ_of_loc hs).trans (Option.some.inj hp).symm
    rcases siteQ_cases t s with ⟨hq, -⟩ | ⟨m, -, hq⟩
    · rw [hq] at e; exact rootRep_ne_site _ _ (List.length_map _) _ _ e
    · rw [hq] at e; exact rootRep_ne_leaf m _ _ _ e
  have hrp : ∀ {x i j}, keyLoc sk t (.srch x i) = some q → keyLoc sk t (.rootRep j) = some q → False := fun {x i j} hs hp => by
    rcases callsOf_ok (List.mem_of_getElem? hs) with ⟨c, hc, -, rfl⟩ | ⟨w, a, b, -, rfl⟩
    · exact rootRep_ne_node hc _ _ (Option.some.inj hp).symm
    · have e := congrArg queryTag (Option.some.inj hp)
      rw [rootRepQuery, S2795.Wire.queryTag_wireHRep, msgQ, queryTag_wotsQuery] at e
      exact absurd e (by decide)
  cases k <;> cases k' <;> first
    | (exfalso
       rcases ht with ht | ⟨⟨_, _, hx⟩, ht⟩ <;> rcases ht' with ht' | ⟨⟨_, _, hx'⟩, ht'⟩ <;> first
         | (cases hx; done)
         | (cases hx'; done)
         | (have e := ht.symm.trans ht'; dsimp only [keyTag] at e; exact absurd e (by decide)))
    | skip
  case srch.wots => exact (srch_ne_wots h h').elim
  case wots.srch => exact (srch_ne_wots h' h).elim
  case prf.prf c c' => cases h; rw [(prfQuery_inj (Option.some.inj h')).2]
  case msg.msg m m' => cases h; rw [(wirePrfMsg_inj (Option.some.inj h')).2]
  case site.site s s' =>
    have e : t.siteQ s = t.siteQ s' := (siteQ_of_loc h).trans (siteQ_of_loc h').symm
    rcases siteQ_cases t s with ⟨hq, -⟩ | ⟨m, rfl, hq⟩ <;> rcases siteQ_cases t s' with ⟨hq', -⟩ | ⟨m', rfl, hq'⟩ <;> rw [hq, hq'] at e
    · rw [(siteQuery_inj (List.length_map _) (List.length_map _) e).1]
    · exact (leaf2_ne_site s _ (List.length_map _) _ _ _ _ e).elim
    · exact (leaf2_ne_site s' _ (List.length_map _) _ _ _ _ e.symm).elim
    · rw [(leaf2_inj e).1]
  case mid.mid m m' =>
    rw [midN_site_inj (siteQuery_inj (List.length_map _) (List.length_map _) (Option.some.inj (h.trans h'.symm))).1]
  case site.mid => exact (hsm h h').elim
  case mid.site => exact (hsm h' h).elim
  case mid.srch => exact (hmr h h').elim
  case srch.mid => exact (hmr h' h).elim
  case mid.root => exact (hmo h h').elim
  case root.mid => exact (hmo h' h).elim
  case site.srch => exact (hsr h h').elim
  case srch.site => exact (hsr h' h).elim
  case site.root => exact (hso h h').elim
  case root.site => exact (hso h' h).elim
  case srch.root => exact (hro h h').elim
  case root.srch => exact (hro h' h).elim
  case root.root => rfl
  case site.rootRep => exact (hsp h h').elim
  case rootRep.site => exact (hsp h' h).elim
  case srch.rootRep => exact (hrp h h').elim
  case rootRep.srch => exact (hrp h' h).elim
  case mid.rootRep m j => exact (rootRep_ne_site m.site _ (List.length_map _) j _ (Option.some.inj (h.trans h'.symm))).elim
  case rootRep.mid j m => exact (rootRep_ne_site m.site _ (List.length_map _) j _ (Option.some.inj (h'.trans h.symm))).elim
  case root.rootRep => exact (rootRep_ne_root _ _ _ _ (Option.some.inj (h.trans h'.symm))).elim
  case rootRep.root => exact (rootRep_ne_root _ _ _ _ (Option.some.inj (h'.trans h.symm))).elim
  case rootRep.rootRep i j =>
    exact congrArg HKey.rootRep (rootRepQuery_inj (Option.some.inj (h.trans h'.symm))).1
  case srch.srch x i x' i' =>
    obtain rfl := callsOf_tree (List.mem_of_getElem? h) (List.mem_of_getElem? h')
    obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 h
    obtain ⟨hi', e'⟩ := List.getElem?_eq_some_iff.1 h'
    rw [Fin.ext ((callsOf_once _ _ _).getElem_inj_iff.1 (e.trans e'.symm))]
  case wots.wots => exact (wots_loc h).elim


/-! #### The frame of the second call of a doubled leaf -/

theorem leafFrame_wireLeaf2 (m : MidN) (x : BitVec 256) : leafFrame (Scheme.Fold.wireLeaf2 m.1.1.val m.2.1.val m.2.2.val x) = some (m, x) :=
  S2795.Red.decodeBy_eq (f := fun a : MidN × BitVec 256 => Scheme.Fold.wireLeaf2 a.1.1.1.val a.1.2.1.val a.1.2.2.val a.2) (a := (m, x))
    (fun _ _ _ _ e => Prod.ext_iff.2 (leaf2_inj e)) trivial

theorem leafFrame_spec {q : Query} {m : MidN} {x : BitVec 256} (h : leafFrame q = some (m, x)) :
    q = Scheme.Fold.wireLeaf2 m.1.1.val m.2.1.val m.2.2.val x :=
  (S2795.Red.decodeBy_spec h).2.symm

/-- The second call of a doubled leaf is no other kind of call. -/
theorem leafFrame_apart {q : Query} {p : MidN × BitVec 256} (h : leafFrame q = some p) :
    frame q = none ∧ nodeFrame q = none ∧ rootFrame q = none ∧ wotsFrame q = none ∧ prfAny q = none ∧ S2795.Red.prfMsgFrame q = none := by
  obtain ⟨-, rfl⟩ := S2795.Red.decodeBy_spec h
  have tag := queryTag_wireLeaf2 p.1.1.1.val p.1.2.1.val p.1.2.2.val p.2
  refine ⟨S2795.Red.decodeBy_none fun a ha e => leaf2_ne_site _ _ ha.1 _ _ _ _ e, S2795.Red.decodeBy_none fun c hc e => leaf2_ne_node hc _ _ _ _ e,
    S2795.Red.decodeBy_none fun a _ e => leaf2_ne_root _ _ _ _ _ _ e, S2795.Red.decodeBy_none fun a _ e => ?_,
    Option.eq_none_iff_forall_ne_some.2 fun a ha => ?_, Option.eq_none_iff_forall_ne_some.2 fun a ha => ?_⟩
  · rw [← e, queryTag_wotsQuery] at tag; exact absurd tag (by decide)
  · rw [← (S2795.Red.decodeBy_spec ha).2, queryTag_prfQuery] at tag; exact absurd tag (by decide)
  · rw [S2795.Red.queryTag_of_prfMsgFrame ha] at tag; exact absurd tag (by decide)

theorem leafFrame_of_frame {q : Query} (h : (frame q).isSome) : leafFrame q = none :=
  Option.eq_none_iff_forall_ne_some.2 fun p hp => by rw [(leafFrame_apart hp).1] at h; cases h

theorem repCost_zero {q : Query} (hf : frame q = none) (hl : leafFrame q = none) : repCost q = 0 := by
  unfold repCost; rw [hf]; dsimp only; rw [hl]

theorem leafFrame_of_node {q : Query} (h : (nodeFrame q).isSome) : leafFrame q = none :=
  Option.eq_none_iff_forall_ne_some.2 fun p hp => by rw [(leafFrame_apart hp).2.1] at h; cases h

end ShrincsGolfCandidate.S2769.Red.PkACD
