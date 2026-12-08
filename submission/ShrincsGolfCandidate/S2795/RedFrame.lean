import ShrincsGolfCandidate.S2795.RedCircuit

/-!
# Framing: a query names its site (`RedFrame.lean`)

Different sites make different queries, and every kind of query names its address and inputs: `frame` (first call of a site), `repFrame`
(second call of a doubled node), `prfFrame`, `prfMsgFrame`, `hMsgFrame`, `wotsFrame`. Each decoder is "the only preimage, if there is
one", so it needs an injectivity lemma and nothing else.

`circuitOverlay` is a hash function with planted circuit values and planted PRF answers; `SiteAgrees` and `PrfAgrees` say that a hash has
them. How PRF answers give the chain starts `v.st` is not part of either.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-! ### Address of a site -/

/-- Header fields of a circuit query: kind, layer, second word, two indices, step. -/
structure Addr where
  kind : Nat
  layer : Nat
  w1 : Nat
  i1 : Nat
  i2 : Nat
  step : Nat

structure Addr.Ok (a : Addr) : Prop where
  kind : a.kind < 8
  layer : a.layer < 16
  w1 : a.w1 < 2 ^ 64
  i1 : a.i1 < 4096
  i2 : a.i2 < 32
  step : a.step < 128

def siteAddr : Site → Addr
  | .bgsGuard pos owner leaf step => ⟨KIND_BGS_GUARD, 14, bgsWord1 pos.val 0 owner.val, leaf.val, 2, step.val⟩
  | .bgsMerge pos r owner leaf => ⟨KIND_BGS_LEAF, r.val, bgsWord1 pos.val 0 owner.val, leaf.val, 0, 0⟩
  | .bgsEdge pos r owner d idx step => ⟨KIND_BGS_GUARD, r.val, bgsWord1 pos.val 0 owner.val, idx.val, d.val, step.val⟩
  | .bgsNode pos r owner d idx _ => ⟨KIND_BGS_NODE, r.val, bgsWord1 pos.val 0 owner.val, idx.val, d.val, 0⟩
  | .bgsMerkle pos h idx => ⟨KIND_BGS_MERKLE, 0, bgsWord1 pos.val 0 0, idx.val, h.val, 0⟩
  | .htF l tree leaf ci step => ⟨KIND_F_HT, l.val, tree.val, leaf.val, ci.val, step.val⟩
  | .htLeaf l tree leaf => ⟨KIND_WOTS_LEAF, l.val, tree.val, leaf.val, 0, 0⟩
  | .htH l tree h idx => ⟨KIND_H_HT, l.val, tree.val, idx.val, h.val, 0⟩

def siteBlocks : Site → Nat
  | .htLeaf .. => WOTS_LEAF_BLOCKS
  | _ => 1

theorem siteBlocks_pos (s : Site) : 1 ≤ siteBlocks s := by cases s <;> exact Nat.le_of_ble_eq_true rfl
theorem arity_le (s : Site) : arity s ≤ 22 := by
  cases s <;> first | exact htL_le _ | exact (by decide : 1 ≤ 22) | exact (by decide : 2 ≤ 22)
theorem arity_fits (s : Site) : 2 + 2 * arity s ≤ 8 * siteBlocks s := by
  cases s <;> first | (have := htL_le ‹Fin 4›.val; change 2 + 2 * htL _ ≤ 48; omega) | exact (by decide : 4 ≤ 8) | exact (by decide : 6 ≤ 8)

/-- The query of a site is the circuit query at its address. -/
theorem siteQuery_eq (s : Site) (xs : List Node) (hx : xs.length = arity s) : siteQuery s xs =
    wireCircuit (siteBlocks s) (siteBlocks_pos s) (siteAddr s).kind (siteAddr s).layer (siteAddr s).w1 (siteAddr s).i1 (siteAddr s).i2
      (siteAddr s).step xs := by
  cases s
  case htLeaf => rfl
  case bgsGuard | bgsEdge | htF => obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hx; rfl
  all_goals obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hx; rfl

theorem blocks_siteQuery (s : Site) (xs : List Node) : (siteQuery s xs).blocks = siteBlocks s := by
  cases s <;> exact mkQuery_blocks _ (by decide) _

private theorem tree_lt (l : Nat) (t : TreeN l) : t.val < 2 ^ 64 :=
  lt_of_lt_of_le t.isLt (Nat.pow_le_pow_right (by decide) ((htTreeBits_le l).trans (by decide)))
private theorem pow_lt_4096 {x k : Nat} (h : x < 2 ^ k) (hk : k ≤ 11) : x < 4096 :=
  lt_of_lt_of_le h ((Nat.pow_le_pow_right (by decide) hk).trans (by decide))
private theorem owner_lt {pos r : Nat} (o : OwnerN pos r) : o.val < 2 ^ 16 := lt_of_lt_of_le o.isLt ((nOwners_posU_le pos r).trans (by decide))

theorem siteAddr_ok (s : Site) : (siteAddr s).Ok := by
  cases s with
  | bgsGuard pos ow lf st => exact ⟨Nat.le_of_ble_eq_true rfl, (by decide : 14 < 16), bgsWord1_lt _ _ _, lf.isLt.trans (by decide), (by decide : 2 < 32), st.isLt.trans (by decide)⟩
  | bgsMerge pos r ow lf =>
    exact ⟨Nat.le_of_ble_eq_true rfl, r.isLt.trans (by decide), bgsWord1_lt _ _ _, pow_lt_4096 lf.isLt ((roundL_le _).trans (by decide)), (by decide : 0 < 32), (by decide : 0 < 128)⟩
  | bgsEdge pos r ow d idx st =>
    have h1 := roundL_le r.val; have h2 := d.isLt; have h3 := cap_le r.isLt d.isLt; have h4 := st.isLt
    exact ⟨Nat.le_of_ble_eq_true rfl, r.isLt.trans (by decide), bgsWord1_lt _ _ _, pow_lt_4096 idx.isLt (by omega), (by omega : d.val < 32), (by omega : st.val < 128)⟩
  | bgsNode pos r ow d idx hr =>
    have h1 := roundL_le r.val; have h2 := d.isLt
    exact ⟨Nat.le_of_ble_eq_true rfl, r.isLt.trans (by decide), bgsWord1_lt _ _ _, pow_lt_4096 idx.isLt (by omega), (by omega : d.val < 32), (by decide : 0 < 128)⟩
  | bgsMerkle pos h idx =>
    have h1 := posULog_le pos.val; have h2 := h.isLt
    exact ⟨Nat.le_of_ble_eq_true rfl, (by decide : 0 < 16), bgsWord1_lt _ _ _, pow_lt_4096 idx.isLt (by omega), (by omega : h.val < 32), (by decide : 0 < 128)⟩
  | htF l tr lf ci st =>
    have h1 := (htN_bounds l.val).2; have h2 := lf.isLt; have h3 := htL_le l.val; have h4 := ci.isLt; have h5 := htW_bounds l.val; have h6 := st.isLt
    exact ⟨Nat.le_of_ble_eq_true rfl, l.isLt.trans (by decide), tree_lt _ tr, (by omega : lf.val < 4096), (by omega : ci.val < 32), (by omega : st.val < 128)⟩
  | htLeaf l tr lf =>
    have h1 := (htN_bounds l.val).2; have h2 := lf.isLt
    exact ⟨Nat.le_of_ble_eq_true rfl, l.isLt.trans (by decide), tree_lt _ tr, (by omega : lf.val < 4096), (by decide : 0 < 32), (by decide : 0 < 128)⟩
  | htH l tr h idx =>
    have h1 := htCalls_le h.isLt; have h2 := idx.isLt; have h3 := htHeight_cases l.val; have h4 := h.isLt
    exact ⟨Nat.le_of_ble_eq_true rfl, l.isLt.trans (by decide), tree_lt _ tr, (by omega : idx.val < 4096), (by omega : h.val < 32), (by decide : 0 < 128)⟩

private theorem w1_inj {p q : PosN} {a b : Nat} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) (h : bgsWord1 p.val 0 a = bgsWord1 q.val 0 b) : p = q ∧ a = b := by
  have e := bgsWord1_inj (p.isLt.trans (by decide)) (q.isLt.trans (by decide)) (by decide) (by decide) ha hb h
  exact ⟨Fin.ext e.1, e.2.2⟩

/-- **Different sites have different addresses.** -/
theorem siteAddr_inj {s t : Site} (h : siteAddr s = siteAddr t) : s = t := by
  cases s <;> cases t <;> simp only [siteAddr, Addr.mk.injEq] at h <;> first | exact absurd h.1 (by decide) | skip
  case bgsGuard.bgsGuard p o x s p' o' x' s' =>
    obtain ⟨_, _, hw, hx, _, hs⟩ := h
    obtain ⟨rfl, ho⟩ := w1_inj (o.isLt.trans (by decide)) (o'.isLt.trans (by decide)) hw
    obtain rfl := Fin.ext ho; obtain rfl := Fin.ext hx; obtain rfl := Fin.ext hs; rfl
  case bgsGuard.bgsEdge p o x s p' r o' d i s' =>
    have hd := d.isLt
    have : roundL r.val = 2 := by rw [← h.2.1]; rfl
    omega
  case bgsEdge.bgsGuard p' r o' d i s' p o x s =>
    have hd := d.isLt
    have : roundL r.val = 2 := by rw [h.2.1]; rfl
    omega
  case bgsMerge.bgsMerge p r o x p' r' o' x' =>
    obtain ⟨_, hr, hw, hx, _⟩ := h
    obtain rfl := Fin.ext hr
    obtain ⟨rfl, ho⟩ := w1_inj (owner_lt o) (owner_lt o') hw
    obtain rfl := Fin.ext ho; obtain rfl := Fin.ext hx; rfl
  case bgsEdge.bgsEdge p r o d i s p' r' o' d' i' s' =>
    obtain ⟨_, hr, hw, hi, hd, hs⟩ := h
    obtain rfl := Fin.ext hr
    obtain ⟨rfl, ho⟩ := w1_inj (owner_lt o) (owner_lt o') hw
    obtain rfl := Fin.ext ho; obtain rfl := Fin.ext hd; obtain rfl := Fin.ext hi; obtain rfl := Fin.ext hs; rfl
  case bgsNode.bgsNode p r o d i _ p' r' o' d' i' _ =>
    obtain ⟨_, hr, hw, hi, hd, _⟩ := h
    obtain rfl := Fin.ext hr
    obtain ⟨rfl, ho⟩ := w1_inj (owner_lt o) (owner_lt o') hw
    obtain rfl := Fin.ext ho; obtain rfl := Fin.ext hd; obtain rfl := Fin.ext hi; rfl
  case bgsMerkle.bgsMerkle p k i p' k' i' =>
    obtain ⟨_, _, hw, hi, hk, _⟩ := h
    obtain ⟨rfl, _⟩ := w1_inj (by decide) (by decide) hw
    obtain rfl := Fin.ext hk; obtain rfl := Fin.ext hi; rfl
  case htF.htF l t x c s l' t' x' c' s' =>
    obtain ⟨_, hl, ht, hx, hc, hs⟩ := h
    obtain rfl := Fin.ext hl
    obtain rfl := Fin.ext ht; obtain rfl := Fin.ext hx; obtain rfl := Fin.ext hc; obtain rfl := Fin.ext hs; rfl
  case htLeaf.htLeaf l t x l' t' x' =>
    obtain ⟨_, hl, ht, hx, _⟩ := h
    obtain rfl := Fin.ext hl
    obtain rfl := Fin.ext ht; obtain rfl := Fin.ext hx; rfl
  case htH.htH l t k i l' t' k' i' =>
    obtain ⟨_, hl, ht, hi, hk, _⟩ := h
    obtain rfl := Fin.ext hl
    obtain rfl := Fin.ext ht; obtain rfl := Fin.ext hk; obtain rfl := Fin.ext hi; rfl

/-! ### Different sites make different queries -/

/-- The header gives its fields back, whatever the node bits are. -/
theorem packHdr0_mod {t k l i j s h t' k' l' i' j' s' h' : Nat} (e : packHdr0 t k l i j s h = packHdr0 t' k' l' i' j' s' h') :
    k % 16 = k' % 16 ∧ l % 16 = l' % 16 ∧ i % 4096 = i' % 4096 ∧ j % 32 = j' % 32 ∧ s % 128 = s' % 128 := by
  have e := congrArg BitVec.toNat e
  simp only [packHdr0, BitVec.toNat_ofNat] at e
  omega

/-- A circuit query determines its address, also against a query with another number of inputs. -/
theorem wireCircuit_addr {b b' : Nat} {hb : 1 ≤ b} {hb' : 1 ≤ b'} {a a' : Addr} {xs ys : List Node} (ha : a.Ok) (ha' : a'.Ok)
    (h : wireCircuit b hb a.kind a.layer a.w1 a.i1 a.i2 a.step xs = wireCircuit b' hb' a'.kind a'.layer a'.w1 a'.i1 a'.i2 a'.step ys) :
    a = a' := by
  have hw : ∀ j, j < 2 → _ = _ := fun j hj => by
    have := congrArg (fun q : Query => unpackWord q.2 j) h
    simpa only [wireCircuit, query_word b hb _ (show j < 8 * b by omega), query_word b' hb' _ (show j < 8 * b' by omega)] using this
  have h0 := packHdr0_mod (by simpa only [ite_true] using hw 0 (by decide))
  have h1 := congrArg BitVec.toNat (hw 1 (by decide))
  simp only [Nat.one_ne_zero, ite_false, ite_true, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha.w1, Nat.mod_eq_of_lt ha'.w1] at h1
  have := ha.kind; have := ha'.kind; have := ha.layer; have := ha'.layer; have := ha.i1; have := ha'.i1
  have := ha.i2; have := ha'.i2; have := ha.step; have := ha'.step
  cases a; cases a'
  simp only [Addr.mk.injEq] at *
  refine ⟨?_, ?_, h1, ?_, ?_, ?_⟩ <;> omega

/-- **Different sites make different queries, and a site's query determines its inputs.** -/
theorem siteQuery_inj {s t : Site} {xs ys : List Node} (hx : xs.length = arity s) (hy : ys.length = arity t)
    (h : siteQuery s xs = siteQuery t ys) : s = t ∧ xs = ys := by
  rw [siteQuery_eq s xs hx, siteQuery_eq t ys hy] at h
  have hs := siteAddr_ok s; have ht := siteAddr_ok t
  obtain rfl := siteAddr_inj (wireCircuit_addr hs ht h)
  have := arity_le s
  exact ⟨rfl, (wireCircuit_inj (hs.kind.trans (by decide)) (hs.kind.trans (by decide)) hs.layer hs.layer hs.w1 hs.w1 hs.i1 hs.i1 hs.i2 hs.i2
    hs.step hs.step (hx.trans hy.symm) (by omega) (by rw [hx]; exact arity_fits s) h).2.2.2.2.2.2.2⟩

theorem siteRepQuery_eq {s : Site} (h : 0 < siteExtra s) (i : Nat) (x : BitVec 256) :
    siteRepQuery s i x = wireRep (siteAddr s).kind (siteAddr s).layer (siteAddr s).w1 (siteAddr s).i1 (siteAddr s).i2 i x ∧
      (siteAddr s).step = 0 := by
  cases s with
  | bgsNode | bgsMerkle | htLeaf | htH => exact ⟨rfl, rfl⟩
  | _ => exact absurd h (lt_irrefl 0)

/-- A second call names its site, its number and the first answer. -/
theorem siteRepQuery_inj {s t : Site} {i j : Nat} {x y : BitVec 256} (hi : i < siteExtra s) (hj : j < siteExtra t)
    (h : siteRepQuery s i x = siteRepQuery t j y) : s = t ∧ i = j ∧ x = y := by
  have hs := siteAddr_ok s; have ht := siteAddr_ok t
  have h1 := siteExtra_le s; have h2 := siteExtra_le t
  obtain ⟨es, hss⟩ := siteRepQuery_eq (Nat.lt_of_le_of_lt (Nat.zero_le _) hi) i x
  obtain ⟨et, hts⟩ := siteRepQuery_eq (Nat.lt_of_le_of_lt (Nat.zero_le _) hj) j y
  rw [es, et] at h
  obtain ⟨ek, el, ew, ei1, ei2, eij, exy⟩ :=
    wireRep_inj hs.kind ht.kind hs.layer ht.layer hs.w1 ht.w1 hs.i1 ht.i1 hs.i2 ht.i2 (by omega) (by omega) h
  have ea : siteAddr s = siteAddr t := by
    cases a : siteAddr s; cases b : siteAddr t
    rw [a] at ek el ew ei1 ei2 hss; rw [b] at ek el ew ei1 ei2 hts
    simp only [Addr.mk.injEq]
    exact ⟨ek, el, ew, ei1, ei2, hss.trans hts.symm⟩
  exact ⟨siteAddr_inj ea, eij, exy⟩

/-- A first call is never a second call. -/
theorem siteQuery_ne_siteRepQuery (s t : Site) (xs : List Node) (i : Nat) (x : BitVec 256) : siteQuery s xs ≠ siteRepQuery t i x := by
  cases s <;> cases t <;> exact wireCircuit_ne_wireRep (hb := by decide) (by decide) (by decide)

/-! ### Decoders -/

section
attribute [local instance 10] Classical.propDecidable

/-- The preimage of `q` under `f` among the arguments with `P`, if there is one. -/
noncomputable def decodeBy {α : Type} (P : α → Prop) (f : α → Query) (q : Query) : Option α :=
  if h : ∃ a, P a ∧ f a = q then some h.choose else none

theorem decodeBy_spec {α : Type} {P : α → Prop} {f : α → Query} {q : Query} {a : α} (h : decodeBy P f q = some a) : P a ∧ f a = q := by
  unfold decodeBy at h; split_ifs at h with hc
  cases h; exact hc.choose_spec

theorem decodeBy_eq {α : Type} {P : α → Prop} {f : α → Query} (hf : ∀ a b, P a → P b → f a = f b → a = b) {a : α} (ha : P a) :
    decodeBy P f (f a) = some a := by
  have hc : ∃ b, P b ∧ f b = f a := ⟨a, ha, rfl⟩
  unfold decodeBy; rw [dif_pos hc]
  exact congrArg some (hf _ _ hc.choose_spec.1 ha hc.choose_spec.2)

theorem decodeBy_none {α : Type} {P : α → Prop} {f : α → Query} {q : Query} (h : ∀ a, P a → f a ≠ q) : decodeBy P f q = none := by
  unfold decodeBy; rw [dif_neg]; rintro ⟨a, ha, e⟩; exact h a ha e

end

/-- Site and inputs of a first call. -/
noncomputable def frame : Query → Option (Site × List Node) := decodeBy (fun a => a.2.length = (parents a.1).length) fun a => siteQuery a.1 a.2

theorem frame_siteQuery (s : Site) (xs : List Node) (h : xs.length = (parents s).length) : frame (siteQuery s xs) = some (s, xs) :=
  decodeBy_eq (f := fun a : Site × List Node => siteQuery a.1 a.2) (a := (s, xs))
    (fun _ _ ha hb e => Prod.ext_iff.2 (siteQuery_inj (ha.trans (parents_length _)) (hb.trans (parents_length _)) e)) h
theorem siteQuery_of_frame {q : Query} {s : Site} {xs : List Node} (h : frame q = some (s, xs)) :
    q = siteQuery s xs ∧ xs.length = (parents s).length := ⟨(decodeBy_spec h).2.symm, (decodeBy_spec h).1⟩
theorem frame_canonicalQuery (v : CircuitVals) (s : Site) : frame (canonicalQuery v s) = some (s, (parents s).map (labelNode v)) :=
  frame_siteQuery s _ (List.length_map _)
theorem queryTag_of_frame {q : Query} {a : Site × List Node} (h : frame q = some a) : queryTag q = TAG_CIRCUIT := by
  rw [(siteQuery_of_frame h).1]; exact queryTag_siteQuery _ _
theorem frame_none_of_tag {q : Query} (h : queryTag q ≠ TAG_CIRCUIT) : frame q = none := by
  cases hf : frame q with
  | none => rfl
  | some r => exact absurd (queryTag_of_frame hf) h

/-- Site, call number and previous answer of a later call. -/
noncomputable def repFrame : Query → Option (Site × Nat × BitVec 256) := decodeBy (fun a => a.2.1 < siteExtra a.1) fun a => siteRepQuery a.1 a.2.1 a.2.2

theorem repFrame_siteRepQuery (s : Site) (i : Nat) (x : BitVec 256) (h : i < siteExtra s) : repFrame (siteRepQuery s i x) = some (s, i, x) :=
  decodeBy_eq (f := fun a : Site × Nat × BitVec 256 => siteRepQuery a.1 a.2.1 a.2.2) (a := (s, i, x))
    (fun _ _ ha hb e => Prod.ext_iff.2 ((siteRepQuery_inj ha hb e).imp_right Prod.ext_iff.2)) h
theorem siteRepQuery_of_repFrame {q : Query} {s : Site} {i : Nat} {x : BitVec 256} (h : repFrame q = some (s, i, x)) :
    q = siteRepQuery s i x ∧ i < siteExtra s := ⟨(decodeBy_spec h).2.symm, (decodeBy_spec h).1⟩
theorem queryTag_of_repFrame {q : Query} {a : Site × Nat × BitVec 256} (h : repFrame q = some a) : queryTag q = TAG_CIRCUIT := by
  rw [(siteRepQuery_of_repFrame h).1]; exact queryTag_siteRepQuery _ _ _
theorem repFrame_none_of_tag {q : Query} (h : queryTag q ≠ TAG_CIRCUIT) : repFrame q = none := by
  cases hf : repFrame q with
  | none => rfl
  | some r => exact absurd (queryTag_of_repFrame hf) h
theorem repFrame_siteQuery (s : Site) (xs : List Node) : repFrame (siteQuery s xs) = none :=
  decodeBy_none fun a _ e => siteQuery_ne_siteRepQuery s a.1 xs a.2.1 a.2.2 e.symm
theorem frame_siteRepQuery (s : Site) (i : Nat) (x : BitVec 256) : frame (siteRepQuery s i x) = none :=
  decodeBy_none fun a _ => siteQuery_ne_siteRepQuery a.1 s a.2 i x
theorem repFrame_none_of_frame {q : Query} {a : Site × List Node} (h : frame q = some a) : repFrame q = none := by
  rw [(siteQuery_of_frame h).1]; exact repFrame_siteQuery _ _
theorem frame_none_of_repFrame {q : Query} {a : Site × Nat × BitVec 256} (h : repFrame q = some a) : frame q = none := by
  rw [(siteRepQuery_of_repFrame h).1]; exact frame_siteRepQuery _ _ _

/-! ### PRF calls -/

/-- PRF calls: two guard chain starts each, or call `c` of the starts of leaf group `g`. -/
inductive PrfCall where
  | guard (pos : PosN) (owner : Fin 512) (pair : Fin 2)
  | ht (l : Fin 4) (tree : TreeN l.val) (g : Fin (nGrps l.val)) (c : Fin (grpCalls l.val g.val))
  deriving DecidableEq

def prfQuery (sk : BitVec 128) : PrfCall → Query
  | .guard pos owner pair => wireBgsPrf pos.val 14 owner.val pair.val sk
  | .ht l tree g c => wirePrfHt l.val tree.val g.val c.val sk

theorem grpCalls_le (l g : Nat) : grpCalls l g ≤ 5 := by unfold grpCalls grpLeaves; omega
theorem nGrps_le (l : Nat) : nGrps l ≤ 240 := by have := (htN_bounds l).2; unfold nGrps; omega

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

/-- PRF call that `q` makes with key `sk`. -/
noncomputable def prfFrame (sk : BitVec 128) : Query → Option PrfCall := decodeBy (fun _ => True) (prfQuery sk)
theorem prfFrame_prfQuery (sk : BitVec 128) (a : PrfCall) : prfFrame sk (prfQuery sk a) = some a :=
  decodeBy_eq (fun _ _ _ _ e => (prfQuery_inj e).2) trivial
theorem prfQuery_of_prfFrame {sk : BitVec 128} {q : Query} {a : PrfCall} (h : prfFrame sk q = some a) : q = prfQuery sk a := (decodeBy_spec h).2.symm
theorem queryTag_of_prfFrame {sk : BitVec 128} {q : Query} {a : PrfCall} (h : prfFrame sk q = some a) : queryTag q = TAG_PRF := by
  rw [prfQuery_of_prfFrame h]; exact queryTag_prfQuery _ _

/-- Key and call of a PRF query, without knowing the key. -/
noncomputable def prfAny : Query → Option (BitVec 128 × PrfCall) := decodeBy (fun _ => True) fun a => prfQuery a.1 a.2
theorem prfAny_prfQuery (sk : BitVec 128) (a : PrfCall) : prfAny (prfQuery sk a) = some (sk, a) :=
  decodeBy_eq (f := fun a : BitVec 128 × PrfCall => prfQuery a.1 a.2) (a := (sk, a)) (fun _ _ _ _ e => Prod.ext_iff.2 (prfQuery_inj e)) trivial
theorem prfAny_of_prfFrame {sk : BitVec 128} {q : Query} {a : PrfCall} (h : prfFrame sk q = some a) : prfAny q = some (sk, a) := by
  rw [prfQuery_of_prfFrame h]; exact prfAny_prfQuery sk a

/-! ### Salt PRF, message digest, counter search -/

/-- Key and message of a salt PRF query. -/
noncomputable def prfMsgFrame : Query → Option (BitVec 128 × Message) := decodeBy (fun _ => True) fun a => wirePrfMsg a.1 a.2
theorem prfMsgFrame_wirePrfMsg (sk : BitVec 128) (m : Message) : prfMsgFrame (wirePrfMsg sk m) = some (sk, m) :=
  decodeBy_eq (f := fun a : BitVec 128 × Message => wirePrfMsg a.1 a.2) (a := (sk, m)) (fun _ _ _ _ e => Prod.ext_iff.2 (wirePrfMsg_inj e)) trivial
theorem wirePrfMsg_of_prfMsgFrame {q : Query} {sk : BitVec 128} {m : Message} (h : prfMsgFrame q = some (sk, m)) : q = wirePrfMsg sk m :=
  (decodeBy_spec h).2.symm
theorem queryTag_of_prfMsgFrame {q : Query} {a : BitVec 128 × Message} (h : prfMsgFrame q = some a) : queryTag q = TAG_PRF_MSG := by
  rw [wirePrfMsg_of_prfMsgFrame h]; exact queryTag_wirePrfMsg _ _

noncomputable def hMsgFrame : Query → Option (RVal × Message) := decodeBy (fun _ => True) fun a => wireHMsg a.1 a.2
theorem hMsgFrame_wireHMsg (r : RVal) (m : Message) : hMsgFrame (wireHMsg r m) = some (r, m) :=
  decodeBy_eq (f := fun a : RVal × Message => wireHMsg a.1 a.2) (a := (r, m)) (fun _ _ _ _ e => Prod.ext_iff.2 (wireHMsg_inj e)) trivial
theorem wireHMsg_of_hMsgFrame {q : Query} {r : RVal} {m : Message} (h : hMsgFrame q = some (r, m)) : q = wireHMsg r m := (decodeBy_spec h).2.symm
theorem queryTag_of_hMsgFrame {q : Query} {a : RVal × Message} (h : hMsgFrame q = some a) : queryTag q = TAG_H_MSG := by
  rw [wireHMsg_of_hMsgFrame h]; exact queryTag_wireHMsg _ _

/-- Counter query of leaf `w` for the pair `lt, rt`. -/
def wotsQuery (w : WotsLeaf) (ctr : Nat) (lt rt : Node) : Query := wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt
theorem wotsQuery_mod (w : WotsLeaf) (ctr : Nat) (lt rt : Node) : wotsQuery w (ctr % 2 ^ 24) lt rt = wotsQuery w ctr lt rt := by
  unfold wotsQuery wireHWots; rw [Nat.mod_mod]
theorem wotsQuery_inj {w w' : WotsLeaf} {c c' : Nat} {lt lt' rt rt' : Node} (hc : c < 2 ^ 24) (hc' : c' < 2 ^ 24)
    (h : wotsQuery w c lt rt = wotsQuery w' c' lt' rt') : w = w' ∧ c = c' ∧ lt = lt' ∧ rt = rt' := by
  have o := siteAddr_ok (.htLeaf w.l w.tree w.leaf); have o' := siteAddr_ok (.htLeaf w'.l w'.tree w'.leaf)
  obtain ⟨h1, h2, h3, h4⟩ := wireHWots_inj o.layer o'.layer o.w1 o'.w1 o.i1 o'.i1 hc hc' h
  have e := siteAddr_inj (s := .htLeaf w.l w.tree w.leaf) (t := .htLeaf w'.l w'.tree w'.leaf) (Addr.mk.injEq .. ▸ ⟨rfl, h1, h2, h3, rfl, rfl⟩)
  obtain ⟨l, t, x⟩ := w; obtain ⟨l', t', x'⟩ := w'
  cases e; exact ⟨rfl, h4⟩

noncomputable def wotsFrame : Query → Option (WotsLeaf × Nat × Node × Node) :=
  decodeBy (fun a => a.2.1 < 2 ^ 24) fun a => wotsQuery a.1 a.2.1 a.2.2.1 a.2.2.2
theorem wotsFrame_wotsQuery (w : WotsLeaf) (ctr : Nat) (lt rt : Node) : wotsFrame (wotsQuery w ctr lt rt) = some (w, ctr % 2 ^ 24, lt, rt) := by
  rw [← wotsQuery_mod]
  exact decodeBy_eq (f := fun a : WotsLeaf × Nat × Node × Node => wotsQuery a.1 a.2.1 a.2.2.1 a.2.2.2) (a := (w, ctr % 2 ^ 24, lt, rt))
    (fun _ _ ha hb e => Prod.ext_iff.2 ((wotsQuery_inj ha hb e).imp_right fun h => Prod.ext_iff.2 (h.imp_right Prod.ext_iff.2)))
    (Nat.mod_lt _ (by decide))
theorem wotsQuery_of_wotsFrame {q : Query} {w : WotsLeaf} {c : Nat} {lt rt : Node} (h : wotsFrame q = some (w, c, lt, rt)) :
    q = wotsQuery w c lt rt ∧ c < 2 ^ 24 := ⟨(decodeBy_spec h).2.symm, (decodeBy_spec h).1⟩
theorem queryTag_of_wotsFrame {q : Query} {a : WotsLeaf × Nat × Node × Node} (h : wotsFrame q = some a) : queryTag q = TAG_H_WOTS := by
  rw [(wotsQuery_of_wotsFrame h).1]; exact queryTag_wireHWots _ _ _ _ _ _

/-! ### Planted circuit -/

/-- Hash `h` gives the circuit values `v` on the honest inputs. -/
structure SiteAgrees (h : Hash) (v : CircuitVals) : Prop where
  site : ∀ s, h (canonicalQuery v s) = callAns v s 0
  rep : ∀ s i, i < siteExtra s → h (siteRepQuery s i (callAns v s i)) = callAns v s (i + 1)

/-- Hash `h` gives the PRF answers `pa` under key `sk`. -/
def PrfAgrees (h : Hash) (sk : BitVec 128) (pa : PrfCall → BitVec 256) : Prop := ∀ c, h (prfQuery sk c) = pa c

theorem SiteAgrees.repVal_eq {h : Hash} {v : CircuitVals} (ha : SiteAgrees h v) (s : Site) :
    ∀ i, i ≤ siteExtra s → repVal h (siteRepQuery s) i (h (canonicalQuery v s)) = callAns v s i
  | 0, _ => ha.site s
  | i + 1, hi => by rw [repVal_succ, ha.repVal_eq s i (by omega), ha.rep s i hi]
/-- The calls of site `s` end in `v.av s`. -/
theorem SiteAgrees.siteVal {h : Hash} {v : CircuitVals} (ha : SiteAgrees h v) (s : Site) :
    repVal h (siteRepQuery s) (siteExtra s) (h (canonicalQuery v s)) = v.av s := by rw [ha.repVal_eq s _ le_rfl, callAns_last]
theorem SiteAgrees.single {h : Hash} {v : CircuitVals} (ha : SiteAgrees h v) {s : Site} (hs : siteExtra s = 0) :
    h (canonicalQuery v s) = v.av s := (ha.site s).trans (callAns_zero_of_single v hs)

/-- `base` with the circuit values `v` and the PRF answers `pa` planted. -/
noncomputable def circuitOverlay (base : Hash) (sk : BitVec 128) (v : CircuitVals) (pa : PrfCall → BitVec 256) : Hash := fun q =>
  match frame q with
  | some (s, xs) => if xs = (parents s).map (labelNode v) then callAns v s 0 else base q
  | none =>
    match repFrame q with
    | some (s, i, x) => if x = callAns v s i then callAns v s (i + 1) else base q
    | none =>
      match prfFrame sk q with
      | some c => pa c
      | none => base q

theorem circuitOverlay_site (base : Hash) (sk : BitVec 128) (v : CircuitVals) (pa : PrfCall → BitVec 256) :
    SiteAgrees (circuitOverlay base sk v pa) v where
  site s := by unfold circuitOverlay; rw [frame_canonicalQuery]; exact if_pos rfl
  rep s i hi := by unfold circuitOverlay; rw [frame_siteRepQuery, repFrame_siteRepQuery s i _ hi]; exact if_pos rfl

theorem circuitOverlay_prf (base : Hash) (sk : BitVec 128) (v : CircuitVals) (pa : PrfCall → BitVec 256) :
    PrfAgrees (circuitOverlay base sk v pa) sk pa := fun c => by
  have ht : queryTag (prfQuery sk c) ≠ TAG_CIRCUIT := by rw [queryTag_prfQuery]; decide
  unfold circuitOverlay; rw [frame_none_of_tag ht, repFrame_none_of_tag ht, prfFrame_prfQuery]

/-! ### Finite types -/

theorem finite_site : Finite Site := by
  refine Finite.of_injective (β := Fin 8 × Fin 16 × Fin (2 ^ 64) × Fin 4096 × Fin 32 × Fin 128) (fun s => have o := siteAddr_ok s
    (⟨_, o.kind⟩, ⟨_, o.layer⟩, ⟨_, o.w1⟩, ⟨_, o.i1⟩, ⟨_, o.i2⟩, ⟨_, o.step⟩)) fun s t h => siteAddr_inj ?_
  simp only [Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  generalize siteAddr s = a at *; generalize siteAddr t = b at *
  cases a; cases b; simp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; rfl

theorem finite_wotsLeaf : Finite WotsLeaf :=
  have := finite_site
  Finite.of_injective (fun w : WotsLeaf => Site.htLeaf w.l w.tree w.leaf) fun a b h => by cases a; cases b; cases h; rfl

theorem finite_chainSeed : Finite ChainSeed :=
  have := finite_site
  Finite.of_injective (fun c : ChainSeed => Site.htF c.l c.tree c.leaf c.ci ⟨0, by have := htW_bounds c.l.val; omega⟩)
    fun a b h => by cases a; cases b; cases h; rfl

theorem finite_guardSeed : Finite GuardSeed :=
  Finite.of_injective (fun g : GuardSeed => (g.pos, g.owner, g.leaf)) fun a b h => by cases a; cases b; cases h; rfl

theorem finite_prfCall : Finite PrfCall := by
  have := finite_wotsLeaf
  refine Finite.of_injective (β := (PosN × Fin 512 × Fin 2) ⊕ (Fin 4 × Fin (2 ^ 64) × Fin 240 × Fin 5)) (fun
    | .guard p o x => .inl (p, o, x)
    | .ht l t g c => .inr (l, ⟨t.val, tree_lt _ t⟩, ⟨g.val, lt_of_lt_of_le g.isLt (nGrps_le _)⟩, ⟨c.val, lt_of_lt_of_le c.isLt (grpCalls_le _ _)⟩)) ?_
  intro a b h
  cases a <;> cases b <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, reduceCtorEq] at h
  · obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  · obtain ⟨rfl, ht, hg, hc⟩ := h
    obtain rfl := Fin.ext ht; obtain rfl := Fin.ext hg; obtain rfl := Fin.ext hc; rfl

end ShrincsGolfCandidate.S2795.Red
