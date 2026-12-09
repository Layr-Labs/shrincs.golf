import ShrincsGolfCandidate.Match.RedBillLaw4
import ShrincsGolfCandidate.Match.UnsentGame

/-!
# Open and closed calls of the detached game (`PkGAns.lean`)

E1 (`open_ans`, `closed_ans`) and the first half of E3 (`openAns_seen`, `words_seen`) of `BillDet.lean`. A message call of layers 1 to 3 is a call of the search below.
-/

namespace ShrincsGolfCandidate.S2769.Red.PkG

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2795.Wire (wireHMsg wireHMsg_inj wirePrfMsg wirePrfMsg_inj wirePrf_inj queryTag queryTag_wireCircuit queryTag_wirePrf queryTag_wirePrfMsg
  queryTag_wireHMsg queryTag_wireHWots wireCircuit_inj bgsWord1_lt)
open ShrincsGolfCandidate.S2795.Red (decodeBy decodeBy_spec decodeBy_eq hMsgFrame prfMsgFrame prfMsgFrame_wirePrfMsg wirePrfMsg_of_prfMsgFrame
  queryTag_of_prfMsgFrame ctrN)

/-! ### Frames -/

theorem rootQuery_inj {a b a' b' : Node} (h : rootQuery a b = rootQuery a' b') : a = a' ∧ b = b' := by
  obtain ⟨-, -, -, -, -, -, -, e⟩ := wireCircuit_inj (hb1 := by decide) (hb2 := by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by simp) (by simp) (by simp) h
  simpa using e
theorem rootFrame_rootQuery (p : Node × Node) : rootFrame (rootQuery p.1 p.2) = some p :=
  decodeBy_eq (f := fun a : Node × Node => rootQuery a.1 a.2) (a := p) (fun _ _ _ _ e => Prod.ext_iff.2 (rootQuery_inj e)) trivial
theorem nodeFrame_q {c : NodeCall} (h : c.Ok) : nodeFrame c.q = some c := decodeBy_eq (fun _ _ ha hb e => nodeCall_inj ha hb e) h
theorem frame_siteQuery (s : Site) (xs : List Node) (h : xs.length = (parents s).length) : frame (siteQuery s xs) = some (s, xs) :=
  decodeBy_eq (f := fun a : Site × List Node => siteQuery a.1 a.2) (a := (s, xs)) (fun _ _ ha hb e => Prod.ext_iff.2 (siteQuery_inj ha hb e)) h
theorem wotsFrame_wotsQuery (w : WotsLeaf) {c : Nat} (hc : c < 2 ^ 24) (lt rt : Node) : wotsFrame (wotsQuery w c lt rt) = some (w, c, lt, rt) :=
  decodeBy_eq (f := fun a : WotsLeaf × Nat × Node × Node => wotsQuery a.1 a.2.1 a.2.2.1 a.2.2.2) (a := (w, c, lt, rt))
    (fun _ _ ha hb e => Prod.ext_iff.2 ((wotsQuery_inj ha hb e).imp_right fun h => Prod.ext_iff.2 (h.imp_right Prod.ext_iff.2))) hc

/-! ### Tags -/

theorem tag_site (s : Site) (xs : List Node) : queryTag (siteQuery s xs) = TAG_CIRCUIT := by cases s <;> exact queryTag_wireCircuit _ (by decide) _ _ _ _ _ _ _
theorem tag_node (c : NodeCall) : queryTag c.q = TAG_CIRCUIT := by
  obtain ⟨t, k, i, n, a, b⟩ := c
  cases t with
  | ht l tree => exact queryTag_wireCircuit _ (by decide) _ _ _ _ _ _ _
  | fts pos =>
    change queryTag (if k = 0 then _ else _) = _
    split_ifs <;> exact queryTag_wireCircuit _ (by decide) _ _ _ _ _ _ _
theorem tag_root (a b : Node) : queryTag (rootQuery a b) = TAG_CIRCUIT := queryTag_wireCircuit _ (by decide) _ _ _ _ _ _ _
theorem tag_wots (w : WotsLeaf) (c : Nat) (a b : Node) : queryTag (wotsQuery w c a b) = TAG_H_WOTS := queryTag_wireHWots _ _ _ _ _ _
theorem tag_prf (sk : BitVec 128) (a : PrfCall) : queryTag (prfQuery sk a) = TAG_PRF := by cases a <;> exact queryTag_wirePrf _ _ _ _ _ _

def keyTag : HKey → Nat
  | .prf _ => TAG_PRF
  | .msg _ => TAG_PRF_MSG
  | .wots _ _ => TAG_H_WOTS
  | _ => TAG_CIRCUIT

theorem mem_of_srch {sk : SecretKey} {t : HTab} {x : STree} {i : TimeN} {q : Query} (h : keyLoc sk t (.srch x i) = some q) : q ∈ callsOf t.vals (t.sr x) x :=
  List.mem_of_getElem? h

theorem wots_of_key {sk : SecretKey} {t : HTab} {w : WotsLeaf} {c : S2795.Red.CtrN} {q : Query} (h : keyLoc sk t (.wots w c) = some q) :
    w.l.val = 0 ∧ Reads w.l.val (t.raw w) c.val ∧ ∃ p, msgPair t.sr w = some p ∧ wotsQuery w c.val p.1 p.2 = q := by
  dsimp only [keyLoc] at h
  split_ifs at h with hr
  exact ⟨hr.1, hr.2, Option.map_eq_some_iff.1 h⟩

/-- A call of a search is a circuit call or a message call. -/
theorem queryTag_keyLoc {sk : SecretKey} {t : HTab} {k : HKey} {q : Query} (h : keyLoc sk t k = some q) :
    queryTag q = keyTag k ∨ (∃ x i, k = .srch x i) ∧ queryTag q = TAG_H_WOTS := by
  cases k with
  | prf c => cases h; exact .inl (tag_prf _ _)
  | msg m => cases h; exact .inl (queryTag_wirePrfMsg _ _)
  | site s => cases h; exact .inl (tag_site _ _)
  | srch x i =>
    rcases callsOf_ok (mem_of_srch h) with ⟨c, -, -, rfl⟩ | ⟨w, a, b, -, rfl⟩
    exacts [.inl (tag_node c), .inr ⟨⟨x, i, rfl⟩, tag_wots _ _ _ _⟩]
  | root => cases h; exact .inl (tag_root _ _)
  | wots w c => obtain ⟨-, -, p, -, rfl⟩ := wots_of_key h; exact .inl (tag_wots _ _ _ _)

theorem prfQuery_key {sk sk' : BitVec 128} {a b : PrfCall} (h : prfQuery sk a = prfQuery sk' b) : sk = sk' := by
  have e0 := fun (l : Fin 4) (t : TreeN l.val) => lt_of_lt_of_le t.isLt (Nat.pow_le_pow_right (n := 2) (by decide)
    (show htTreeBits l.val ≤ 64 by unfold htTreeBits; split <;> decide))
  have e1 := fun (l : Fin 4) (g : Fin (nGrps l.val)) => lt_of_lt_of_le g.isLt (show nGrps l.val ≤ 4096 by unfold nGrps htN; split <;> decide)
  have e2 := fun (l g : Nat) (c : Fin (grpCalls l g)) => lt_of_lt_of_le c.isLt (show grpCalls l g ≤ 32 by unfold grpCalls grpLeaves; omega)
  cases a with
  | guard p o x => cases b with
    | guard p' o' x' => exact (wirePrf_inj (by decide) (by decide) (bgsWord1_lt _ _ _) (bgsWord1_lt _ _ _)
        (x.isLt.trans (by decide)) (x'.isLt.trans (by decide)) (by decide) (by decide) h).2.2.2.2.2
    | ht l t g c => exact (wirePrf_inj (by decide) (l.isLt.trans (by decide)) (bgsWord1_lt _ _ _) (e0 _ t)
        (x.isLt.trans (by decide)) (e1 l g) (by decide) (e2 _ _ c) h).2.2.2.2.2
  | ht l t g c => cases b with
    | guard p o x => exact (wirePrf_inj (l.isLt.trans (by decide)) (by decide) (e0 _ t) (bgsWord1_lt _ _ _)
        (e1 l g) (x.isLt.trans (by decide)) (e2 _ _ c) (by decide) h).2.2.2.2.2
    | ht l' t' g' c' => exact (wirePrf_inj (l.isLt.trans (by decide)) (l'.isLt.trans (by decide)) (e0 _ t) (e0 _ t')
        (e1 l g) (e1 l' g') (e2 _ _ c) (e2 _ _ c') h).2.2.2.2.2

/-! ### What the planted hash returns -/

theorem htMaxCtr_le24 : ∀ l < 4, htMaxCtr l ≤ 2 ^ 24 := by decide

section
variable (sk : SecretKey) (t : HTab) (base : Hash)

theorem planted_key {k : HKey} {q : Query} (h : keyLoc sk t k = some q) : planted sk t base q = keyEnc t k (t k) := (plan sk).plant_some h base
theorem planted_other {q : Query} (h : ∀ k, keyLoc sk t k ≠ some q) : planted sk t base q = base q := (plan sk).plant_none h base
theorem planted_prf (c : PrfCall) : planted sk t base (prfQuery (skSeedOf sk) c) = t (.prf c) := planted_key sk t base (k := .prf c) rfl
theorem planted_msg (m : Message) : planted sk t base (wirePrfMsg (skPrfOf sk) m) = t (.msg m) := planted_key sk t base (k := .msg m) rfl
theorem planted_site (s : Site) : planted sk t base (canonicalQuery t.vals s) = t (.site s) := planted_key sk t base (k := .site s) rfl
/-- A node call of a search. -/
theorem planted_srch {c : NodeCall} {j : Nat} (h : (callsOf t.vals (t.sr c.t) c.t)[j]? = some c.q) : planted sk t base c.q = stream (t.sr c.t) j := by
  obtain ⟨h1, h2⟩ := PlantU.planted_srch sk t base h
  rcases hu : c.t.up with _ | w
  · exact h1 hu
  · refine (h2 w hu).trans ?_
    unfold Unsent4.encU
    rw [if_neg fun ⟨a, b, e⟩ => Unsent4.node_ne_msg c w a b e]; rfl
/-- A message call of a search, for the carry of its leaf. -/
theorem planted_up {w : WotsLeaf} (h0 : w.l.val ≠ 0) {a b : Node} {j : Nat} (h : (callsOf t.vals (t.sr w.sub) w.sub)[j]? = some (msgQ w a b)) :
    planted sk t base (msgQ w a b) = shiftAns w.l (auth0CarryOf t.vals w) (stream (t.sr w.sub) j) := by
  have e : Unsent4.encU t.vals w (msgQ w a b) = shiftAns w.l (auth0CarryOf t.vals w) := if_pos ⟨_, _, rfl⟩
  rw [(PlantU.planted_srch sk t base h).2 w (up_sub h0), e]

/-- A counter that the signer asks for, at the honest pair. -/
theorem planted_wots {w : WotsLeaf} (h0 : w.l.val = 0) {c : Nat} {p : Node × Node} (hp : msgPair t.sr w = some p) (h : Reads w.l.val (t.raw w) c) :
    planted sk t base (wotsQuery w c p.1 p.2) = shiftAns w.l (auth0CarryOf t.vals w) (t.raw w c) := by
  have hc : c % 2 ^ 24 = c := Nat.mod_eq_of_lt (lt_of_lt_of_le h.1 (htMaxCtr_le24 _ w.l.isLt))
  refine planted_key sk t base (k := .wots w (ctrN c)) ?_
  dsimp only [keyLoc]
  rw [show (ctrN c).val = c from hc, if_pos ⟨h0, h⟩, hp]; rfl

theorem planted_hMsg (r : RVal) (m : Message) : planted sk t base (wireHMsg r m) = base (wireHMsg r m) := by
  refine planted_other sk t base fun k hk => ?_
  rcases queryTag_keyLoc hk with ht | ⟨-, ht⟩
  · have ht := ht.symm.trans (queryTag_wireHMsg _ _)
    cases k <;> (dsimp only [keyTag] at ht; exact absurd ht (by decide))
  · exact absurd (ht.symm.trans (queryTag_wireHMsg _ _)) (by decide)
end

/-! ### E1 -/

/-- A message call of a search has counter 0. -/
theorem msg_frame {f : WotsLeaf} {c : Nat} {lt rt : Node} {q : Query} (h4 : wotsFrame q = some (f, c, lt, rt)) {v : CircuitVals} {g : TimeN → BitVec 256} (h0 : f.l.val ≠ 0)
    (hm : q ∈ callsOf v g f.sub) : q = msgQ f lt rt := by
  have e := (decodeBy_spec h4)
  rcases callsOf_ok hm with ⟨d, -, -, rfl⟩ | ⟨w, a, b, hu, rfl⟩
  · have := (tag_node d).symm.trans (congrArg queryTag e.2.symm)
    dsimp only at this; rw [tag_wots] at this; exact absurd this (by decide)
  · have h5 := (wotsFrame_wotsQuery w (c := 0) (by decide) a b).symm.trans h4
    cases h5; rfl

section
variable {w : Plant} {pa : PrfTab} (hpa : pa ∈ support (prfGiven w)) (pm : MsgTab) (raw : CtrTab) (base : Hash) {sd : List GoodDigest} {sw : Words} {q : Query}
include hpa

/-- E1. **Open calls.** -/
theorem open_ans {a : BitVec 256} (h : openAns w raw sd sw q = some a) : planted w.key (w.tab pa pm raw) base q = a := by
  have hv := Plant.tab_vals hpa pm raw
  unfold openAns at h
  rcases h1 : frame q with _ | ⟨s, xs⟩
  swap
  · rw [h1] at h; dsimp only at h
    split_ifs at h with hc
    have := planted_site w.key (w.tab pa pm raw) base s
    rw [hv] at this
    rw [← (decodeBy_spec h1).2]; dsimp only; rw [hc.1]
    exact this.trans (Option.some.inj h)
  rw [h1] at h; dsimp only at h
  rcases h2 : nodeFrame q with _ | c
  swap
  · rw [h2] at h; dsimp only at h
    split_ifs at h with hc
    have eq : c.q = q := (decodeBy_spec h2).2
    have e : (callsOf (w.tab pa pm raw).vals ((w.tab pa pm raw).sr c.t) c.t)[hc.2.choose]? = some c.q := by rw [hv, eq]; exact hc.2.choose_spec
    rw [← eq]
    exact (planted_srch w.key (w.tab pa pm raw) base e).trans (Option.some.inj h)
  rw [h2] at h; dsimp only at h
  rcases h3 : rootFrame q with _ | p
  swap
  · rw [h3] at h; dsimp only at h
    split_ifs at h with hc
    refine (planted_key w.key (w.tab pa pm raw) base (k := .root) ?_).trans (Option.some.inj h)
    rw [← (decodeBy_spec h3).2, hc]; rfl
  rw [h3] at h; dsimp only at h
  rcases h4 : wotsFrame q with _ | ⟨f, c, lt, rt⟩
  · rw [h4] at h; cases h
  rw [h4] at h; dsimp only at h
  by_cases h0 : f.l.val ≠ 0
  · rw [if_pos h0] at h
    split_ifs at h with hc
    have hj := hc.2.choose_spec
    have eq := msg_frame h4 h0 (List.mem_of_getElem? hj)
    have e : (callsOf (w.tab pa pm raw).vals ((w.tab pa pm raw).sr f.sub) f.sub)[hc.2.choose]? = some (msgQ f lt rt) := by rw [hv]; exact hj.trans (congrArg some eq)
    have := planted_up w.key (w.tab pa pm raw) base h0 e
    rw [hv] at this
    refine (congrArg _ eq).trans (this.trans (Option.some.inj h))
  · rw [if_neg h0] at h
    split_ifs at h with hc
    have := planted_wots w.key (w.tab pa pm raw) base (w := f) (not_not.1 h0) (c := c) hc.2.1 hc.2.2
    rw [hv] at this
    rw [← (decodeBy_spec h4).2]
    exact this.trans (Option.some.inj h)

/-- E1. **Closed calls.** -/
theorem closed_ans (_hc : SignedConsistent sd sw) (h : openAns w raw sd sw q = none) (T : Words) :
    planted w.key (w.tab pa pm raw) base q = base q ∨ ∀ y, queryBad T sd sw q y w := by
  have hv := Plant.tab_vals hpa pm raw
  by_cases hk : ∃ k, keyLoc w.key (w.tab pa pm raw) k = some q
  swap
  · push Not at hk; exact .inl (planted_other _ _ _ hk)
  refine .inr fun y => ?_
  obtain ⟨k, hk⟩ := hk
  have nf : queryTag q ≠ TAG_CIRCUIT → frame q = none ∧ nodeFrame q = none ∧ rootFrame q = none := fun hn => by
    refine ⟨?_, ?_, ?_⟩ <;> refine Option.eq_none_iff_forall_ne_some.2 fun a ha => hn ?_ <;> rw [← (decodeBy_spec ha).2]
    exacts [tag_site _ _, tag_node _, tag_root _ _]
  obtain ⟨ap1, ap2, ap3⟩ := frames_apart q
  -- The frames of a call of the message hash.
  have wf : queryTag q = TAG_H_WOTS → prfAny q = none ∧ prfMsgFrame q = none := fun tag => ⟨Option.eq_none_iff_forall_ne_some.2 fun a ha => by
      rw [← (decodeBy_spec ha).2, tag_prf] at tag; exact absurd tag (by decide), Option.eq_none_iff_forall_ne_some.2 fun a ha => by
      rw [queryTag_of_prfMsgFrame ha] at tag; exact absurd tag (by decide)⟩
  unfold openAns at h
  unfold queryBad
  cases k with
  | prf c =>
    have tag : queryTag q = TAG_PRF := by rw [← Option.some.inj hk]; exact tag_prf _ _
    obtain ⟨n1, n2, n3⟩ := nf (by rw [tag]; decide)
    rw [n1]; dsimp only; rw [n2]; dsimp only; rw [n3]; dsimp only
    rcases h4 : prfAny q with _ | ⟨k, c'⟩
    · unfold prfAny decodeBy at h4
      split_ifs at h4 with hn
      exact absurd ⟨(skSeedOf w.key, c), trivial, Option.some.inj hk⟩ hn
    · exact prfQuery_key ((Option.some.inj hk).trans (decodeBy_spec h4).2.symm)
  | msg m =>
    have tag : queryTag q = TAG_PRF_MSG := by rw [← Option.some.inj hk]; exact queryTag_wirePrfMsg _ _
    obtain ⟨n1, n2, n3⟩ := nf (by rw [tag]; decide)
    have n4 : prfAny q = none := Option.eq_none_iff_forall_ne_some.2 fun a ha => by
      rw [← (decodeBy_spec ha).2, tag_prf] at tag; exact absurd tag (by decide)
    rw [n1]; dsimp only; rw [n2]; dsimp only; rw [n3]; dsimp only; rw [n4]; dsimp only
    rw [← show wirePrfMsg (skPrfOf w.key) m = q from Option.some.inj hk, prfMsgFrame_wirePrfMsg]
  | site s =>
    have e : siteQuery s ((parents s).map (labelNode w.vals)) = q := by rw [← hv]; exact Option.some.inj hk
    have f1 : frame q = some (s, (parents s).map (labelNode w.vals)) := by rw [← e]; exact frame_siteQuery _ _ (by simp)
    rw [f1] at h ⊢; dsimp only at h ⊢
    refine .inl ⟨?_, fun i u hi _ => by rw [List.getElem?_map, hi]; rfl⟩
    by_contra hd; push Not at hd
    rw [if_pos ⟨rfl, hd⟩] at h; cases h
  | srch x i =>
    have hm : q ∈ callsOf w.vals (w.sr x) x := by rw [← hv]; exact mem_of_srch hk
    rcases callsOf_ok hm with ⟨c, hc, rfl, rfl⟩ | ⟨f, lt, rt, hu, rfl⟩
    · have f2 := nodeFrame_q hc
      have f1 : frame c.q = none := by
        by_contra hn
        have := (ap1 (Option.isSome_iff_ne_none.2 hn)).1
        rw [f2] at this; cases this
      rw [f1] at h ⊢; dsimp only at h ⊢; rw [f2] at h ⊢; dsimp only at h ⊢
      refine .inl ⟨fun ho => ?_, hm⟩
      rw [dif_pos ⟨ho, List.mem_iff_getElem?.1 hm⟩] at h; cases h
    · obtain ⟨h0, rfl⟩ := up_some hu
      have tag : queryTag (msgQ f lt rt) = TAG_H_WOTS := tag_wots _ _ _ _
      obtain ⟨n1, n2, n3⟩ := nf (by rw [tag]; decide)
      obtain ⟨n4, n5⟩ := wf tag
      have f4 : wotsFrame (msgQ f lt rt) = some (f, 0, lt, rt) := wotsFrame_wotsQuery f (by decide) _ _
      rw [n1] at h ⊢; dsimp only at h ⊢; rw [n2] at h ⊢; dsimp only at h ⊢; rw [n3] at h ⊢; dsimp only at h ⊢
      rw [n4]; dsimp only; rw [n5]; dsimp only
      rw [f4] at h ⊢; dsimp only at h ⊢
      refine .inl ⟨?_, by rw [if_neg h0]; exact hm⟩
      by_contra hn
      rw [if_pos h0, dif_pos ⟨Option.isSome_iff_ne_none.2 hn, List.mem_iff_getElem?.1 hm⟩] at h; cases h
  | root =>
    have e : rootQuery (rootPair w.sr).1 (rootPair w.sr).2 = q := Option.some.inj hk
    have f3 : rootFrame q = some (rootPair w.sr) := by rw [← e]; exact rootFrame_rootQuery _
    have f1 : frame q = none := by
      by_contra hn
      have := (ap1 (Option.isSome_iff_ne_none.2 hn)).2.1
      rw [f3] at this; cases this
    have f2 : nodeFrame q = none := by
      by_contra hn
      have := (ap2 (Option.isSome_iff_ne_none.2 hn)).1
      rw [f3] at this; cases this
    rw [f1] at h; dsimp only at h; rw [f2] at h; dsimp only at h; rw [f3] at h; dsimp only at h
    rw [if_pos rfl] at h; cases h
  | wots f c =>
    obtain ⟨h0, hr, p, hp, e⟩ := wots_of_key hk
    have tag : queryTag q = TAG_H_WOTS := by rw [← e]; exact tag_wots _ _ _ _
    obtain ⟨n1, n2, n3⟩ := nf (by rw [tag]; decide)
    obtain ⟨n4, n5⟩ := wf tag
    have f4 : wotsFrame q = some (f, c.val, p.1, p.2) := by rw [← e]; exact wotsFrame_wotsQuery f c.isLt _ _
    rw [n1] at h ⊢; dsimp only at h ⊢; rw [n2] at h ⊢; dsimp only at h ⊢; rw [n3] at h ⊢; dsimp only at h ⊢
    rw [n4]; dsimp only; rw [n5]; dsimp only
    rw [f4] at h ⊢; dsimp only at h ⊢
    refine .inl ⟨?_, by rw [if_pos h0]; exact hp⟩
    by_contra hn
    rw [if_neg (not_not.2 h0), if_pos ⟨Option.isSome_iff_ne_none.2 hn, hp, hr⟩] at h; cases h
end

/-! ### E3, calls -/

section
variable {sd : List GoodDigest} {sw : Words} {a b : Plant}

theorem _root_.ShrincsGolfCandidate.S2769.Red.Seen.labels (h : Seen sd sw a b) (u : Label) (hu : Disclosed sd sw u) : labelNode b.vals u = labelNode a.vals u := by
  rcases u with (g | c) | s
  · exact congrArg seedNode (h.gs g hu)
  · exact h.fe c hu
  · exact congrArg (siteRed s) (h.av s hu)

theorem _root_.ShrincsGolfCandidate.S2769.Red.Seen.symm (h : Seen sd sw a b) : Seen sd sw b a :=
  ⟨fun g x => (h.gs g x).symm, fun g x => (h.fe g x).symm, fun g x => (h.av g x).symm, fun g x => (h.sr g x).symm, h.rt.symm, fun f x => (h.al f x).symm⟩

theorem pick_congr {A : Prop} {P P' : Nat → Prop} [Decidable (A ∧ ∃ j, P j)] [Decidable (A ∧ ∃ j, P' j)] {f f' : TimeN → BitVec 256} (e : P = P') (ef : f = f') :
    (if h : A ∧ ∃ j, P j then some (stream f h.2.choose) else none) = if h : A ∧ ∃ j, P' j then some (stream f' h.2.choose) else none := by
  subst e ef; congr

theorem pick_up {A : Prop} {P P' : Nat → Prop} [Decidable (A ∧ ∃ j, P j)] [Decidable (A ∧ ∃ j, P' j)] {f f' : TimeN → BitVec 256} {g g' : BitVec 256 ≃ BitVec 256} (e : P = P')
    (ef : f = f') (eg : g = g') : (if h : A ∧ ∃ j, P j then some (g (stream f h.2.choose)) else none) = if h : A ∧ ∃ j, P' j then some (g' (stream f' h.2.choose)) else none := by
  subst e ef eg; congr

theorem pub_top : Pub sd sw topTree := .inl rfl

theorem calls_seen (h : Seen sd sw a b) {c : NodeCall} (hc : c.Ok) (ho : Pub sd sw c.t ∧ LowOpen sd sw c.t c.k c.i) {j : Nat}
    (hj : (callsOf a.vals (a.sr c.t) c.t)[j]? = some c.q) : (callsOf b.vals (b.sr c.t) c.t)[j]? = some c.q := by
  rw [h.sr _ ho.1]
  exact callsOf_same hc (fun u hu => ⟨(h.labels _ (ho.2 u hu).1).symm, (h.labels _ (ho.2 u hu).2).symm⟩) hj

/-- E3. Open answers depend on shown values only. -/
theorem openAns_seen (hc : SignedConsistent sd sw) (h : Seen sd sw a b) (raw : CtrTab) (q : Query) : openAns b raw sd sw q = openAns a raw sd sw q := by
  classical
  unfold openAns
  rcases h1 : frame q with _ | ⟨s, xs⟩
  swap
  · dsimp only
    by_cases hd : InOpen sd sw s
    · rw [h.av s (.step s hd), List.map_congr_left fun u hu => h.labels u (hd u hu)]
    · rw [if_neg fun x => hd x.2, if_neg fun x => hd x.2]
  dsimp only
  rcases h2 : nodeFrame q with _ | c
  swap
  · dsimp only
    obtain ⟨hk, e⟩ := decodeBy_spec h2
    by_cases ho : Pub sd sw c.t ∧ LowOpen sd sw c.t c.k c.i
    · have ej : (fun j : Nat => (callsOf b.vals (b.sr c.t) c.t)[j]? = some q) = fun j : Nat => (callsOf a.vals (a.sr c.t) c.t)[j]? = some q := by
        funext j
        rw [← e]
        exact propext ⟨calls_seen h.symm hk ho, calls_seen h hk ho⟩
      exact pick_congr ej (h.sr _ ho.1)
    · rw [dif_neg fun x => ho x.1, dif_neg fun x => ho x.1]
  dsimp only
  rcases h3 : rootFrame q with _ | p
  swap
  · dsimp only
    have e : rootPair b.sr = rootPair a.sr := by unfold rootPair; rw [h.sr _ pub_top]
    rw [e, h.rt]
  dsimp only
  rcases h4 : wotsFrame q with _ | ⟨f, c, lt, rt⟩
  · rfl
  dsimp only
  by_cases hf : (sw f).isSome
  · have es := h.sr _ ((pub_sub hc f).2 hf)
    have e1 : msgPair b.sr f = msgPair a.sr f := by unfold msgPair; rw [es]
    have e2 : auth0CarryOf b.vals f = auth0CarryOf a.vals f := by unfold auth0CarryOf; rw [h.labels _ (.sent (.sib f hf))]
    by_cases h0 : f.l.val ≠ 0
    swap
    · rw [if_neg h0, if_neg h0, e1, e2]
    rw [if_pos h0, if_pos h0]
    have ms : ∀ v v' : CircuitVals, ∀ j : Nat, (callsOf v (a.sr f.sub) f.sub)[j]? = some q → (callsOf v' (a.sr f.sub) f.sub)[j]? = some q := fun v v' j hj => by
      have e := msg_frame h4 h0 (List.mem_of_getElem? hj); rw [e] at hj ⊢; exact msg_same h0 hj
    have ej : (fun j : Nat => (callsOf b.vals (b.sr f.sub) f.sub)[j]? = some q) = fun j : Nat => (callsOf a.vals (a.sr f.sub) f.sub)[j]? = some q := by
      funext j; rw [es]; exact propext ⟨ms _ _ j, ms _ _ j⟩
    exact pick_up ej es (by rw [e2])
  · by_cases h0 : f.l.val ≠ 0
    · rw [if_pos h0, if_pos h0, dif_neg fun x => hf x.1, dif_neg fun x => hf x.1]
    · rw [if_neg h0, if_neg h0, if_neg fun x => hf x.1, if_neg fun x => hf x.1]

/-- A leaf of layers 1 to 3 has a word exactly when the search below it succeeds. -/
theorem wordsOf_up (sr : SrchTab) (raw : CtrTab) {f : WotsLeaf} (h0 : f.l.val ≠ 0) : (wordsOf sr raw f).isSome = (pairA (sr f.sub) f.sub).isSome := by
  unfold wordsOf
  rw [if_neg h0, Option.isSome_map, wordU_isSome, pairA_some (up_sub h0)]

/-- E3. **What a skipped digest shows**: which leaves are alive. `Seen` fixes it, and the words of the signed leaves. -/
theorem words_seen (raw : CtrTab) (h : Seen sd sw a b) (f : WotsLeaf) :
    (wordsOf b.sr raw f).isSome = (wordsOf a.sr raw f).isSome ∧ ((sw f).isSome → SignedConsistent sd sw → wordsOf b.sr raw f = wordsOf a.sr raw f) := by
  by_cases h0 : f.l.val = 0
  · have e : wordsOf b.sr raw f = wordsOf a.sr raw f := by unfold wordsOf; rw [if_pos h0, if_pos h0]
    exact ⟨by rw [e], fun _ _ => e⟩
  · refine ⟨by rw [wordsOf_up _ _ h0, wordsOf_up _ _ h0, h.al f h0], fun hf hc => ?_⟩
    unfold wordsOf
    rw [if_neg h0, if_neg h0, h.sr _ ((pub_sub hc f).2 hf)]
end

end ShrincsGolfCandidate.S2769.Red.PkG
