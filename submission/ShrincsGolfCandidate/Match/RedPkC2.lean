import ShrincsGolfCandidate.Match.RedBillDet1
import ShrincsGolfCandidate.Match.RedPkC
import ShrincsGolfCandidate.Match.RedPlantUp2

/-!
# Package C: places of the planted answers (`PkC2.lean`)

P1 of `PlantOver.lean`. `SearchFacts` collects what package B proves about programs on a stream (T1 to T4); everything here takes it as a hypothesis, so
this file has no `sorry`. `PkLink.lean` gives the statements of the outline.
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

theorem vals_dep (h : ∀ j, keyRk j < 3000 → t j = t' j) : t.vals = t'.vals := by
  have h1 : (fun c => t (.prf c)) = fun c => t' (.prf c) := funext fun c => h _ (Nat.zero_lt_succ _)
  have h2 : (fun s => t (.site s)) = fun s => t' (.site s) := funext fun s => h _ (by
    have := labelDepth_le s
    change labelDepth (.inr s) + 1 < 3000; omega)
  unfold HTab.vals; rw [h1, h2]

theorem labelNode_congr (hp : ∀ c, t (.prf c) = t' (.prf c)) : ∀ u : Label, (∀ s, u = .inr s → t (.site s) = t' (.site s)) →
    labelNode t.vals u = labelNode t'.vals u := by
  have e : (fun c => t (.prf c)) = fun c => t' (.prf c) := funext hp
  rintro ((g | c) | s) h
  · change seedNode ((prfPlant fun c => t (.prf c)).1 g) = seedNode ((prfPlant fun c => t' (.prf c)).1 g); rw [e]
  · change startNode (prfPlant fun c => t (.prf c)).2 c = startNode (prfPlant fun c => t' (.prf c)).2 c; rw [e]
  · exact congrArg (siteRed s) (h s rfl)

variable {k : HKey} (h : ∀ j, keyRk j < keyRk k → t j = t' j)
include h

theorem sr_dep (hk : 3000 + TIMES ≤ keyRk k) : t.sr = t'.sr :=
  funext fun x => funext fun i => h (.srch x i) (lt_of_lt_of_le (Nat.add_lt_add_left i.isLt 3000) hk)

theorem carry_dep (w : WotsLeaf) (hk : 3000 ≤ keyRk k) : auth0CarryOf t.vals w = auth0CarryOf t'.vals w := by
  rw [vals_dep fun j hj => h j (lt_of_lt_of_le hj hk)]

theorem keyLoc_dep (B : SearchFacts) (sk : SecretKey) : keyLoc sk t k = keyLoc sk t' k := by
  cases k with
  | prf c => rfl
  | msg m => rfl
  | site s =>
    refine congrArg (fun xs => some (siteQuery s xs)) (List.map_congr_left fun u hu => labelNode_congr (fun c => h _ (Nat.zero_lt_succ _)) u fun s' e => h _ ?_)
    subst e
    exact Nat.add_lt_add_right (labelDepth_parent_lt s hu) 1
  | srch x i =>
    have e := vals_dep fun j hj => h j (lt_of_lt_of_le hj (Nat.le_add_right _ _))
    dsimp only [keyLoc]
    rw [e]
    refine callsOf_dep fun j hj => ?_
    have hj' : j < TIMES := hj.trans i.isLt
    rw [stream_val _ hj', stream_val _ hj']
    exact h (.srch x ⟨j, hj'⟩) (Nat.add_lt_add_left hj 3000)
  | root => dsimp only [keyLoc]; rw [sr_dep h le_rfl]
  | wots w c =>
    have hc := c.isLt
    have e2 : Reads w.l.val (t.raw w) c.val ↔ Reads w.l.val (t'.raw w) c.val :=
      and_congr_right fun _ => readsFrom_congr fun j hj => h (.wots w (ctrN j)) (by
        have : j % 2 ^ 24 ≤ j := Nat.mod_le _ _
        exact Nat.add_lt_add_left (show j % 2 ^ 24 < c.val by omega) _)
    dsimp only [keyLoc]
    rw [sr_dep h (by change _ ≤ 3001 + TIMES + c.val; omega)]; classical exact if_congr (and_congr_right fun _ => e2) rfl rfl
end

/-! ### Two keys never share a place -/

theorem grpCalls_le (l g : Nat) : grpCalls l g ≤ 5 := by unfold grpCalls grpLeaves; omega
theorem nGrps_le (l : Nat) : nGrps l ≤ 240 := by have := htN_le l; unfold nGrps; omega

/-- A PRF query names its key and its call. -/
theorem prfQuery_inj {sk sk' : BitVec 128} {a b : PrfCall} (h : prfQuery sk a = prfQuery sk' b) : sk = sk' ∧ a = b := by
  have e1 := fun (l : Fin 4) (g : Fin (nGrps l.val)) => (lt_of_lt_of_le g.isLt (nGrps_le l.val)).trans (by decide : 240 < 4096)
  have e2 := fun (l g : Nat) (c : Fin (grpCalls l g)) => (lt_of_lt_of_le c.isLt (grpCalls_le l g)).trans (by decide : 5 < 32)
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

def keyTag : HKey → Nat
  | .prf _ => TAG_PRF
  | .msg _ => TAG_PRF_MSG
  | .wots _ _ => TAG_H_WOTS
  | _ => TAG_CIRCUIT
/-- `TAG_H_WOTS` is also the tag of the message calls in a search. -/
def keyTags (k : HKey) (n : Nat) : Prop := n = keyTag k ∨ (∃ x i, k = .srch x i) ∧ n = TAG_H_WOTS

theorem wots_loc {sk : SecretKey} {t : HTab} {w : WotsLeaf} {c : CtrN} {q : Query} (h : keyLoc sk t (.wots w c) = some q) :
    w.l.val = 0 ∧ Reads w.l.val (t.raw w) c.val ∧ ∃ p, msgPair t.sr w = some p ∧ q = wotsQuery w c.val p.1 p.2 := by
  dsimp only [keyLoc] at h; split_ifs at h with hr
  obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.1 h
  exact ⟨hr.1, hr.2, p, hp, e.symm⟩

theorem queryTag_keyLoc {sk : SecretKey} {t : HTab} {k : HKey} {q : Query} (h : keyLoc sk t k = some q) : keyTags k (queryTag q) := by
  cases k with
  | prf c => cases h; exact .inl (queryTag_prfQuery _ _)
  | msg m => cases h; exact .inl (queryTag_wirePrfMsg _ _)
  | site s => cases h; exact .inl (queryTag_siteQuery _ _)
  | srch x i =>
    rcases callsOf_ok (List.mem_of_getElem? h) with ⟨c, -, -, rfl⟩ | ⟨w, a, b, -, rfl⟩
    · exact .inl (queryTag_node c)
    · exact .inr ⟨⟨x, i, rfl⟩, queryTag_wotsQuery _ _ _ _⟩
  | root => cases h; exact .inl (queryTag_root _ _)
  | wots w c => obtain ⟨-, -, p, -, rfl⟩ := wots_loc h; exact .inl (queryTag_wotsQuery _ _ _ _)

theorem canonical_ne_root (v : CircuitVals) (s : Site) (a b : Node) : canonicalQuery v s ≠ rootQuery a b := root_ne_site a b s _ (List.length_map _)

/-- A message call of a search belongs to a leaf of layers 1 to 3, a counter call to layer 0. -/
theorem srch_ne_wots {sk : SecretKey} {t : HTab} {x : STree} {i : TimeN} {w : WotsLeaf} {c : CtrN} {q : Query} (h : keyLoc sk t (.srch x i) = some q)
    (h' : keyLoc sk t (.wots w c) = some q) : False := by
  obtain ⟨h0, -, p, -, e⟩ := wots_loc h'
  rcases callsOf_ok (List.mem_of_getElem? h) with ⟨d, -, -, rfl⟩ | ⟨w', a, b, hu, rfl⟩
  · have e1 := queryTag_node d
    rw [e, queryTag_wotsQuery] at e1
    exact absurd e1 (by decide)
  · obtain ⟨rfl, -⟩ := wotsQuery_inj (by decide) c.isLt e
    exact (up_some hu).1 h0

theorem keyLoc_inj (B : SearchFacts) (sk : SecretKey) (t : HTab) (k k' : HKey) (q : Query) (h : keyLoc sk t k = some q) (h' : keyLoc sk t k' = some q) :
    k = k' := by
  have ht := queryTag_keyLoc h
  have ht' := queryTag_keyLoc h'
  unfold keyTags at ht ht'
  have hsr : ∀ {s x i}, keyLoc sk t (.site s) = some q → keyLoc sk t (.srch x i) = some q → False := fun {s x i} h h' => by
    cases h; exact callsOf_site s _ (List.length_map _) (List.mem_of_getElem? h')
  have hso : ∀ {s}, keyLoc sk t (.site s) = some q → keyLoc sk t .root = some q → False := fun {s} h h' =>
    canonical_ne_root _ _ _ _ (Option.some.inj (h.trans h'.symm))
  have hro : ∀ {x i}, keyLoc sk t (.srch x i) = some q → keyLoc sk t .root = some q → False := fun {x i} h h' => by
    rcases callsOf_ok (List.mem_of_getElem? h) with ⟨c, hc, -, rfl⟩ | ⟨w, a, b, -, rfl⟩
    · exact root_ne_node _ _ hc (Option.some.inj h').symm
    · have e1 := queryTag_root (rootPair t.sr).1 (rootPair t.sr).2
      rw [Option.some.inj h', msgQ, queryTag_wotsQuery] at e1
      exact absurd e1 (by decide)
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
  case site.site s s' => rw [(siteQuery_inj (List.length_map _) (List.length_map _) (Option.some.inj (h.trans h'.symm))).1]
  case site.srch => exact (hsr h h').elim
  case srch.site => exact (hsr h' h).elim
  case site.root => exact (hso h h').elim
  case root.site => exact (hso h' h).elim
  case srch.root => exact (hro h h').elim
  case root.srch => exact (hro h' h).elim
  case root.root => rfl
  case srch.srch x i x' i' =>
    obtain rfl := callsOf_tree (List.mem_of_getElem? h) (List.mem_of_getElem? h')
    obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 h
    obtain ⟨hi', e'⟩ := List.getElem?_eq_some_iff.1 h'
    rw [Fin.ext ((callsOf_once _ _ _).getElem_inj_iff.1 (e.trans e'.symm))]
  case wots.wots w c w' c' =>
    obtain ⟨-, -, p, -, e⟩ := wots_loc h
    obtain ⟨-, -, p', -, e'⟩ := wots_loc h'
    obtain ⟨rfl, ec, -⟩ := wotsQuery_inj c.isLt c'.isLt (e.symm.trans e')
    rw [Fin.ext ec]

end ShrincsGolfCandidate.S2769.Red.PkACD
