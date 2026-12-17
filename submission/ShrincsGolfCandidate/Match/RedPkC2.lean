import ShrincsGolfCandidate.Match.RedPkC

/-! No two used table keys alias. Repeated guard reads refer to the
same first-read index. Unused virtual sites have no location. -/

namespace ShrincsGolfCandidate.S2769.Red.PkACD

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2795.Wire (wireBgsPrf wirePrfHt wirePrfMsg wirePrfMsg_inj bgsWord1_lt wirePrf_inj queryTag queryTag_wirePrf queryTag_wirePrfMsg bgsWord1)
open ShrincsGolfCandidate.S2795.Red (readsFrom_congr ctrN CtrN)

theorem stream_val (f : TimeN → BitVec 256) {i : Nat} (h : i < TIMES) : stream f i = f ⟨i, h⟩ := congrArg f (Fin.ext (Nat.mod_eq_of_lt h))

theorem grpCalls_le (l g : Nat) : grpCalls l g ≤ 13 := by unfold grpCalls grpLeaves; omega
theorem nGrps_le (l : Nat) : nGrps l ≤ 248 := by have := htN_le l; unfold nGrps; omega

/-- A PRF query names its key and its call. -/
theorem prfQuery_inj {sk sk' : BitVec 128} {a b : PrfCall} (h : prfQuery sk a = prfQuery sk' b) : sk = sk' ∧ a = b := by
  have e1 := fun (l : Fin 4) (g : Fin (nGrps l.val)) => (lt_of_lt_of_le g.isLt (nGrps_le l.val)).trans (by decide : 248 < 4096)
  have e2 := fun (l g : Nat) (c : Fin (grpCalls l g)) => (lt_of_lt_of_le c.isLt (grpCalls_le l g)).trans (by decide : 13 < 32)
  cases a with
  | guard p x => cases b with
    | guard p' x' =>
      obtain ⟨_, _, hw, hx, _, hk⟩ := wirePrf_inj (by decide) (by decide) (bgsWord1_lt _ _ _) (bgsWord1_lt _ _ _)
        (x.isLt.trans (by decide)) (x'.isLt.trans (by decide)) (by decide) (by decide) h
      have ep : p.val = p'.val := by
        change bgsWord1 p.val 0 0 = bgsWord1 p'.val 0 0 at hw
        unfold bgsWord1 at hw
        have := p.isLt; have := p'.isLt
        omega
      obtain rfl := Fin.ext ep; obtain rfl := Fin.ext hx; exact ⟨hk, rfl⟩
    | ht l t g c =>
      exact absurd (wirePrf_inj (by decide) (l.isLt.trans (by decide)) (bgsWord1_lt _ _ _) (tree_lt _ t)
        (x.isLt.trans (by decide)) (e1 l g) (by decide) (e2 _ _ c) h).1 (by decide)
  | ht l t g c => cases b with
    | guard p x =>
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

/-- No layer sends a counter: the counter keys are never asked. -/
theorem wots_loc {sk : SecretKey} {t : HTab} {w : WotsLeaf} {c : CtrN} {q : Query} (h : keyLoc sk t (.wots w c) = some q) : False := by
  cases h

theorem site_loc {sk : SecretKey} {t : HTab} {s : Site} {q : Query}
    (h : keyLoc sk t (.site s) = some q) :
    s.virtual = false ∧ s.inSearch = false ∧ t.siteQ s = q := by
  rw [keyLoc] at h
  split at h
  · cases h
  · rename_i hn
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hn
    exact ⟨hn.1, hn.2, Option.some.inj h⟩

theorem siteQ_of_loc {sk : SecretKey} {t : HTab} {s : Site} {q : Query}
    (h : keyLoc sk t (.site s) = some q) : t.siteQ s = q := (site_loc h).2.2

theorem queryTag_keyLoc {sk : SecretKey} {t : HTab} {k : HKey} {q : Query} (h : keyLoc sk t k = some q) : keyTags k (queryTag q) := by
  cases k with
  | prf c => cases h; exact .inl (queryTag_prfQuery _ _)
  | msg m => cases h; exact .inl (queryTag_wirePrfMsg _ _)
  | site s => rw [← siteQ_of_loc h]; exact .inl (queryTag_siteQuery _ _)
  | srch x i =>
    rcases callsOf_ok (List.mem_of_getElem? h) with hc | ⟨w, a, b, -, rfl⟩
    · exact .inl (Unsent4.tag hc)
    · exact .inr ⟨⟨x, i, rfl⟩, Unsent4.msg_tag _ _ _⟩
  | root => cases h; exact .inl (queryTag_root _ _)
  | rootRep j => cases h; exact .inl (S2795.Wire.queryTag_wireHRep _ _ _ _ _ _)
  | wots w c => exact (wots_loc h).elim

theorem srch_ne_wots {sk : SecretKey} {t : HTab} {x : STree} {i : TimeN} {w : WotsLeaf} {c : CtrN} {q : Query} (_ : keyLoc sk t (.srch x i) = some q)
    (h' : keyLoc sk t (.wots w c) = some q) : False := wots_loc h'

theorem keyLoc_inj (sk : SecretKey) (t : HTab) (k k' : HKey) (q : Query) (h : keyLoc sk t k = some q) (h' : keyLoc sk t k' = some q) :
    k = k' := by
  have ht := queryTag_keyLoc h
  have ht' := queryTag_keyLoc h'
  unfold keyTags at ht ht'
  have hsr : ∀ {s x i}, keyLoc sk t (.site s) = some q → keyLoc sk t (.srch x i) = some q → False := fun {s x i} h h' => by
    have hm := List.mem_of_getElem? h'
    rw [← siteQ_of_loc h] at hm
    exact callsOf_site (site_loc h).2.1 hm
  have hso : ∀ {s}, keyLoc sk t (.site s) = some q → keyLoc sk t .root = some q → False := fun h h' =>
    canonical_ne_root _ (site_loc h).2.1 _ _ ((siteQ_of_loc h).trans (Option.some.inj h').symm)
  have hro : ∀ {x i}, keyLoc sk t (.srch x i) = some q → keyLoc sk t .root = some q → False := fun h h' => by
    cases h'
    exact callsOf_root _ _ (List.mem_of_getElem? h)
  have hsp : ∀ {s j}, keyLoc sk t (.site s) = some q → keyLoc sk t (.rootRep j) = some q → False := fun h h' =>
    rootRep_ne_site _ _ _ _ ((siteQ_of_loc h).trans (Option.some.inj h').symm)
  have hrp : ∀ {x i j}, keyLoc sk t (.srch x i) = some q → keyLoc sk t (.rootRep j) = some q → False := fun h h' => by
    cases h'
    exact rep_apart _ _ (callsOf_ok (List.mem_of_getElem? h))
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
    rw [(siteQuery_inj (List.length_map _) (List.length_map _) e).1]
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
  case root.rootRep => exact (rootRep_ne_root _ _ _ _ (Option.some.inj (h.trans h'.symm))).elim
  case rootRep.root => exact (rootRep_ne_root _ _ _ _ (Option.some.inj (h'.trans h.symm))).elim
  case rootRep.rootRep i j =>
    exact congrArg HKey.rootRep (rootRepQuery_inj (Option.some.inj (h.trans h'.symm))).1
  case srch.srch x i x' i' =>
    obtain rfl := callsOf_tree (List.mem_of_getElem? h) (List.mem_of_getElem? h')
    obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 h
    obtain ⟨hi', e'⟩ := List.getElem?_eq_some_iff.1 h'
    rw [Fin.ext ((Memo.callsOf_once _ _ _).getElem_inj_iff.1 (e.trans e'.symm))]
  case wots.wots => exact (wots_loc h).elim


end ShrincsGolfCandidate.S2769.Red.PkACD
