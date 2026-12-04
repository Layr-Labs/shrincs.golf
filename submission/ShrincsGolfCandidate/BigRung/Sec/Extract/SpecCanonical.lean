/-
EXT stream (extraction / classification). Canonical form of signatures at the frozen set
(`big/SPEC.md` 9.3): every bit of a signature is read by the verifier or is a padding bit tested to be
zero, so two accepted byte strings that the verifier reads identically are equal.

* `can_flat_ext`: SPEC-A's accessors of 9.2 determine the content `SigFlat` of a signature (from
  `Spec.slots_cover` and `Spec.tailBits_cover`: every slot and every tail bit is read by an accessor).
* `partsOf_injective`: so SPEC-B's parsed form `Spec.partsOf` is injective.
* `can_voff_tile`, `can_voff_total`: for a codeword `c`, the slots `voff c g + i` (`i < s`) of its revealed
  groups and the slot `voff c g` of its hidden groups are exactly the slots `0 .. (k - j) s + j - 1` of a
  child signature; `can_childView_ext`: two value lists with the same `childView` on what `c` names agree
  at every one of these slots.
* `can_SameEntries`: two parsed signatures agree at every entry of the frozen layout;
  `can_sameEntries_of_sameView`: this is what `Sig.SameView` of their views says, for the selection of the
  digest; `can_flat_of_sameEntries`: it makes the contents equal.
* `canonical_frozen`: **two accepted byte strings with the same view are equal.**
-/
import ShrincsGolfCandidate.BigRung.Sec.Extract.SpecVerify

namespace ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge

open ShrincsGolf

/-! ### The accessors determine the content of a signature -/

/-- A bit field determines the bits it covers. -/
theorem can_bitField_bits {n : ℕ} {a a' : BitVec n} {o w : ℕ}
    (h : Spec.bitField a o w = Spec.bitField a' o w) {r : ℕ} (hr : r < w) :
    a.getLsbD (o + r) = a'.getLsbD (o + r) := by
  have h1 : a.extractLsb' o w = a'.extractLsb' o w := BitVec.eq_of_toNat_eq h
  have h2 := congrArg (fun x => x.getLsbD r) h1
  simpa only [BitVec.getLsbD_extractLsb', hr, decide_true, Bool.true_and] using h2

theorem can_mem_coe {n t : ℕ} (h : t ∈ (do let a ← List.finRange n; pure (a : ℕ) : List ℕ)) :
    ∃ a : Fin n, t = a := by
  simpa using h

/-- Every slot is read by one accessor (`Spec.slots_cover`, unfolded). -/
theorem can_slot_cases (k : ℕ) (hk : k < Spec.SLOTS) :
    k = Spec.randSlot ∨
      (∃ t : Fin Spec.FOREST_TREES, ∃ u : Fin Spec.CHILD_VALUES, k = Spec.forestValueSlot t u) ∨
      (∃ t : Fin Spec.FOREST_TREES, ∃ e : Fin Spec.FOREST_HEIGHT, k = Spec.forestPathSlot t e) ∨
      (∃ i : Fin Spec.LAYERS, ∃ c : Fin (Spec.layer i).chains, k = Spec.layerValueSlot i c) ∨
      (∃ i : Fin Spec.LAYERS, ∃ e : Fin (Spec.layer i).height, k = Spec.layerPathSlot i e) := by
  have hmem : k ∈ Spec.allSlots := by rw [Spec.slots_cover]; exact List.mem_range.2 hk
  unfold Spec.allSlots at hmem
  rcases List.mem_append.1 hmem with h12 | h3
  · rcases List.mem_append.1 h12 with h1 | h2
    · exact Or.inl (List.mem_singleton.1 h1)
    · obtain ⟨t, htm, ht⟩ := List.mem_flatMap.1 h2
      obtain ⟨t, rfl⟩ := can_mem_coe htm
      rcases List.mem_append.1 ht with hv | hp
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
        exact Or.inr (Or.inl ⟨t, ⟨u, List.mem_range.1 hu⟩, rfl⟩)
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
        exact Or.inr (Or.inr (Or.inl ⟨t, ⟨e, List.mem_range.1 he⟩, rfl⟩))
  · obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 h3
    rcases List.mem_append.1 hi with hv | hp
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hv
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, ⟨c, List.mem_range.1 hc⟩, rfl⟩)))
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, ⟨e, List.mem_range.1 he⟩, rfl⟩)))

/-- Every information bit of the tail is read by one accessor (`Spec.tailBits_cover`, unfolded). -/
theorem can_bit_cases (j : ℕ) (hj : j < Spec.TAIL_BITS) :
    j < Spec.DIGEST_COUNTER_BITS ∨
      (∃ i : Fin Spec.LAYERS, ∃ r, r < (Spec.layer i).counterBits ∧ j = Spec.layerCounterOffset i + r) ∨
      (∃ t : Fin Spec.FOREST_TREES, ∃ u : Fin Spec.CHILD_VALUES, j = Spec.forestExtraBit t u) ∨
      (∃ i : Fin Spec.LAYERS, ∃ c : Fin (Spec.layer i).chains, j = Spec.layerExtraBit i c) := by
  have hmem : j ∈ Spec.allTailBits := by rw [Spec.tailBits_cover]; exact List.mem_range.2 hj
  unfold Spec.allTailBits at hmem
  rcases List.mem_append.1 hmem with h123 | h4
  · rcases List.mem_append.1 h123 with h12 | h3
    · rcases List.mem_append.1 h12 with h1 | h2
      · exact Or.inl (List.mem_range.1 h1)
      · obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 h2
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hi
        exact Or.inr (Or.inl ⟨i, r, List.mem_range.1 hr, rfl⟩)
    · obtain ⟨t, htm, ht⟩ := List.mem_flatMap.1 h3
      obtain ⟨t, rfl⟩ := can_mem_coe htm
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      exact Or.inr (Or.inr (Or.inl ⟨t, ⟨u, List.mem_range.1 hu⟩, rfl⟩))
  · obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 h4
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hi
    exact Or.inr (Or.inr (Or.inr ⟨i, ⟨c, List.mem_range.1 hc⟩, rfl⟩))

/-- **The accessors of `big/SPEC.md` 9.2 determine the content of a signature**: two contents on which
the randomizer, the counters, the forest values and paths and the layer values and paths agree are
equal. Every slot and every tail bit is read by one of them (`Spec.slots_cover`,
`Spec.tailBits_cover`). -/
theorem can_flat_ext {s s' : Spec.SigFlat}
    (hR : Spec.randomizer s = Spec.randomizer s')
    (hD : Spec.digestCounter s = Spec.digestCounter s')
    (hC : ∀ i, Spec.layerCounter s i = Spec.layerCounter s' i)
    (hFV : ∀ t u, Spec.forestValue s t u = Spec.forestValue s' t u)
    (hFP : ∀ t e, Spec.forestPath s t e = Spec.forestPath s' t e)
    (hLV : ∀ i c, Spec.layerValue s i c = Spec.layerValue s' i c)
    (hLP : ∀ i e, Spec.layerPath s i e = Spec.layerPath s' i e) : s = s' := by
  have hslot : ∀ k, k < Spec.SLOTS → Spec.getSlot s k = Spec.getSlot s' k := by
    intro k hk
    rcases can_slot_cases k hk with rfl | ⟨t, u, rfl⟩ | ⟨t, e, rfl⟩ | ⟨i, c, rfl⟩ | ⟨i, e, rfl⟩
    · exact hR
    · have h := congrArg Spec.lo (hFV t u)
      simpa only [Spec.forestValue, Spec.lo_mk129] using h
    · exact hFP t e
    · have h := congrArg Spec.lo (hLV i c)
      simpa only [Spec.layerValue, Spec.lo_mk129] using h
    · exact hLP i e
  have hbit : ∀ j, j < Spec.TAIL_BITS → s.tail.getLsbD j = s'.tail.getLsbD j := by
    intro j hj
    rcases can_bit_cases j hj with hj0 | ⟨i, r, hr, rfl⟩ | ⟨t, u, rfl⟩ | ⟨i, c, rfl⟩
    · have h := can_bitField_bits hD hj0
      rwa [Nat.zero_add] at h
    · exact can_bitField_bits (hC i) hr
    · have h := congrArg Spec.xbit (hFV t u)
      simpa only [Spec.forestValue, Spec.xbit_mk129] using h
    · have h := congrArg Spec.xbit (hLV i c)
      simpa only [Spec.layerValue, Spec.xbit_mk129] using h
  cases s with
  | mk sl tl =>
    cases s' with
    | mk sl' tl' =>
      have h1 : sl = sl' := by
        funext k
        have h := hslot k.val k.isLt
        simpa only [Spec.getSlot, k.isLt, dite_true, Fin.eta] using h
      have h2 : tl = tl' := BitVec.eq_of_getLsbD_eq fun j hj => hbit j hj
      rw [h1, h2]

/-- Entry `i` of a list built from a function on `Fin n`. -/
theorem can_getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) (d : α) :
    (List.ofFn f).getD i.val d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos i.isLt]
  rfl

/-- **SPEC-B's parsed form of a signature content is injective**: the lists of `Spec.partsOf` are the
accessors of `big/SPEC.md` 9.2, which determine the content. -/
theorem partsOf_injective : Function.Injective Spec.partsOf := by
  intro s s' h
  simp only [Spec.partsOf, Spec.SigParts.mk.injEq] at h
  obtain ⟨hR, hD, hC, hF, hL⟩ := h
  have hF' := List.ofFn_injective hF
  have hL' := List.ofFn_injective hL
  refine can_flat_ext hR hD (fun i => congrFun (List.ofFn_injective hC) i) (fun t u => ?_) (fun t e => ?_)
    (fun i c => ?_) (fun i e => ?_)
  · exact congrFun (List.ofFn_injective (congrArg Prod.fst (congrFun hF' t))) u
  · exact congrFun (List.ofFn_injective (congrArg Prod.snd (congrFun hF' t))) e
  · exact congrFun (List.ofFn_injective (congrArg Prod.fst (congrFun hL' i))) c
  · exact congrFun (List.ofFn_injective (congrArg Prod.snd (congrFun hL' i))) e

/-! ### The slots that a codeword names tile a child signature -/

/-- One more group: the offset grows by the number of values of the group. -/
theorem can_voff_succ {P : Cover.Params} (c : Cover.Codeword P) (g : Fin P.k) :
    voff c (g.val + 1) = voff c g.val + Spec.rlen P (gwOf (c.1 g)) := by
  have hg : (listForm c)[g.val]? = some (gwOf (c.1 g)) := by
    unfold listForm
    rw [List.getElem?_ofFn, dif_pos g.isLt]
  unfold voff
  rw [List.take_add_one, List.map_append, List.sum_append, hg]
  simp

/-- Every slot below the offset of group `n` lies in the block of one group before it. -/
theorem can_voff_tile {P : Cover.Params} (c : Cover.Codeword P) :
    ∀ n, n ≤ P.k → ∀ u, u < voff c n →
      ∃ g : Fin P.k, voff c g.val ≤ u ∧ u < voff c g.val + Spec.rlen P (gwOf (c.1 g)) := by
  intro n
  induction n with
  | zero =>
    intro _ u hu
    simp [voff] at hu
  | succ n ih =>
    intro hn u hu
    by_cases h : u < voff c n
    · exact ih (by omega) u h
    · have h1 : voff c (n + 1) = voff c n + Spec.rlen P (gwOf (c.1 ⟨n, hn⟩)) := can_voff_succ c ⟨n, hn⟩
      exact ⟨⟨n, hn⟩, Nat.le_of_not_lt h, by rw [← h1]; exact hu⟩

/-- The number of values of a child signature: `s` per revealed group, one per hidden group. -/
theorem can_voff_total {P : Cover.Params} (c : Cover.Codeword P) :
    voff c P.k = (P.k - P.j) * P.s + P.j := by
  have h1 : voff c P.k = ∑ g : Fin P.k, Spec.rlen P (gwOf (c.1 g)) := by
    unfold voff
    rw [List.take_of_length_le (by rw [listForm_length]), listForm, List.map_ofFn, List.sum_ofFn]
    rfl
  have h2 : ∀ g : Fin P.k, Spec.rlen P (gwOf (c.1 g)) = if (c.1 g).isRight = true then 1 else P.s := by
    intro g
    cases c.1 g <;> rfl
  have hj : (Finset.univ.filter fun g : Fin P.k => (c.1 g).isRight = true).card = P.j := c.2.1
  have hk := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin P.k)))
    (fun g : Fin P.k => (c.1 g).isRight = true)
  rw [Finset.card_univ, Fintype.card_fin, hj] at hk
  rw [h1]
  simp only [h2]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one, hj,
    show (Finset.univ.filter fun g : Fin P.k => ¬ (c.1 g).isRight = true).card = P.k - P.j by omega]
  omega

/-- **Two value lists with the same view agree at every slot of the child signature**: the slots
`voff c g + i` of the revealed groups and `voff c g` of the hidden groups are all of them. -/
theorem can_childView_ext {P : Cover.Params} (c : Cover.Codeword P) (vals vals' : List (BitVec 129))
    (hcv : ∀ g a, c.1 g = .inl a → ∀ i, (childView c vals).cv g i = (childView c vals').cv g i)
    (hgv : ∀ g b, c.1 g = .inr b → (childView c vals).gv g = (childView c vals').gv g)
    (u : ℕ) (hu : u < (P.k - P.j) * P.s + P.j) : vals.getD u 0 = vals'.getD u 0 := by
  rw [← can_voff_total c] at hu
  obtain ⟨g, h1, h2⟩ := can_voff_tile c P.k le_rfl u hu
  cases hc : c.1 g with
  | inl a =>
    rw [hc] at h2
    have h3 : u - voff c g.val < P.s := by
      have h4 : Spec.rlen P (gwOf (Sum.inl a : Cover.GroupWord P)) = P.s := rfl
      omega
    have h5 := hcv g a hc ⟨u - voff c g.val, h3⟩
    have h6 : vals.getD (voff c g.val + (u - voff c g.val)) 0 =
        vals'.getD (voff c g.val + (u - voff c g.val)) 0 := h5
    rwa [Nat.add_sub_cancel' h1] at h6
  | inr b =>
    rw [hc] at h2
    have h3 : u = voff c g.val := by
      have h4 : Spec.rlen P (gwOf (Sum.inr b : Cover.GroupWord P)) = 1 := rfl
      omega
    have h5 : vals.getD (voff c g.val) 0 = vals'.getD (voff c g.val) 0 := hgv g b hc
    rwa [← h3] at h5

/-! ### Canonical form -/

theorem can_layer_l (i : Fin Spec.LAYERS) : (Spec.frozen.layer i.val).l = (Spec.layer i).chains := by
  rw [Spec.frozen_layer]
  simp [Spec.ofLayer, Spec.LayerP.l]

theorem can_layer_h (i : Fin Spec.LAYERS) : (Spec.frozen.layer i.val).h = (Spec.layer i).height := by
  rw [Spec.frozen_layer]
  rfl

/-- The child view of tree `t` in the view of a parsed signature, under the selection of its digest. -/
theorem can_fsig_eq (G : Spec.Gen) (hash : Hash) (conv : List Spec.GroupW → Cover.Codeword G.child)
    (m : Message) (p : Spec.SigParts) (f : Spec.Gen.DigestFields)
    (hf : G.parseDigest (hash (Spec.digestInput p.R m p.dctr)) = some f) (t : Fin G.kt) :
    (sigView G hash conv m p).fsig t =
      childView ((selOfFields G conv f).word t) (p.fparts.getD t.val ([], [])).1 := by
  show childView (conv (G.unrankCodeword (rankOf G hash m p t.val))) _ = _
  rw [rankOf_of_parse hf]
  rfl

/-- **Canonical form (C1)**: two byte strings that the frozen parser accepts and whose views agree on
everything the verifier reads for the selection of the digest are equal. Every slot and every tail bit
of a signature is read by an accessor (`can_flat_ext`), the child values that the selected codewords
name are all the values of a child signature (`can_childView_ext`), and the two padding bits are zero in
both (`Spec.pack_of_unpack`). -/
theorem canonical_frozen (hash : Hash) (m : Message) (b b' : Bytes Spec.frozen.S) (p p' : Spec.SigParts)
    (f : Spec.Gen.DigestFields) (hb : Spec.decodeSig Spec.frozen b = some p)
    (hb' : Spec.decodeSig Spec.frozen b' = some p')
    (hf : Spec.frozen.parseDigest (hash (Spec.digestInput p.R m p.dctr)) = some f)
    (hsame : Sig.SameView (selOfFields Spec.frozen frozenConv f) (frozenView hash m p)
      (frozenView hash m p')) : b = b' := by
  rw [Spec.decodeSig_bridge] at hb hb'
  rcases hu : Spec.unpack b with _ | s
  · rw [hu] at hb
    exact absurd hb (by simp)
  rcases hu' : Spec.unpack b' with _ | s'
  · rw [hu'] at hb'
    exact absurd hb' (by simp)
  rw [hu] at hb
  rw [hu'] at hb'
  obtain rfl : Spec.partsOf s = p := Option.some.inj hb
  obtain rfl : Spec.partsOf s' = p' := Option.some.inj hb'
  obtain ⟨hR, hD, hF, hL⟩ := hsame
  have hR' : Spec.randomizer s = Spec.randomizer s' := hR
  have hD' : Spec.digestCounter s = Spec.digestCounter s' := hD
  have hf' : Spec.frozen.parseDigest
      (hash (Spec.digestInput (Spec.partsOf s').R m (Spec.partsOf s').dctr)) = some f := by
    have h1 : (Spec.partsOf s').R = (Spec.partsOf s).R := hR'.symm
    have h2 : (Spec.partsOf s').dctr = (Spec.partsOf s).dctr := hD'.symm
    rw [h1, h2]
    exact hf
  have hss : s = s' := by
    refine can_flat_ext hR' hD' (fun i => ?_) (fun t u => ?_) (fun t e => ?_) (fun i c => ?_)
      (fun i e => ?_)
    · have h : (List.ofFn (Spec.layerCounter s)).getD i.val 0 =
          (List.ofFn (Spec.layerCounter s')).getD i.val 0 := (hL i.val i.isLt).1
      rwa [can_getD_ofFn, can_getD_ofFn] at h
    · have e1 : (frozenView hash m (Spec.partsOf s)).fsig t = _ :=
        can_fsig_eq Spec.frozen hash frozenConv m (Spec.partsOf s) f hf t
      have e2 : (frozenView hash m (Spec.partsOf s')).fsig t = _ :=
        can_fsig_eq Spec.frozen hash frozenConv m (Spec.partsOf s') f hf' t
      have hcv := (hF t).1
      have hgv := (hF t).2.1
      rw [e1, e2] at hcv hgv
      have hlen : (Spec.frozen.child.k - Spec.frozen.child.j) * Spec.frozen.child.s +
          Spec.frozen.child.j = Spec.CHILD_VALUES := by decide
      have h := can_childView_ext ((selOfFields Spec.frozen frozenConv f).word t) _ _ hcv hgv u.val
        (by rw [hlen]; exact u.isLt)
      have h' : ((List.ofFn fun t => (List.ofFn (Spec.forestValue s t),
            List.ofFn (Spec.forestPath s t))).getD t.val ([], [])).1.getD u.val 0 =
          ((List.ofFn fun t => (List.ofFn (Spec.forestValue s' t),
            List.ofFn (Spec.forestPath s' t))).getD t.val ([], [])).1.getD u.val 0 := h
      simpa only [can_getD_ofFn] using h'
    · have h : ((List.ofFn fun t => (List.ofFn (Spec.forestValue s t),
            List.ofFn (Spec.forestPath s t))).getD t.val ([], [])).2.getD e.val 0 =
          ((List.ofFn fun t => (List.ofFn (Spec.forestValue s' t),
            List.ofFn (Spec.forestPath s' t))).getD t.val ([], [])).2.getD e.val 0 :=
        (hF t).2.2 e.val e.isLt
      simpa only [can_getD_ofFn] using h
    · have h : ((List.ofFn fun i => (List.ofFn (Spec.layerValue s i),
            List.ofFn (Spec.layerPath s i))).getD i.val ([], [])).1.getD c.val 0 =
          ((List.ofFn fun i => (List.ofFn (Spec.layerValue s' i),
            List.ofFn (Spec.layerPath s' i))).getD i.val ([], [])).1.getD c.val 0 :=
        (hL i.val i.isLt).2.1 ⟨c.val, lt_of_lt_of_eq c.isLt (can_layer_l i).symm⟩
      simpa only [can_getD_ofFn] using h
    · have h : ((List.ofFn fun i => (List.ofFn (Spec.layerValue s i),
            List.ofFn (Spec.layerPath s i))).getD i.val ([], [])).2.getD e.val 0 =
          ((List.ofFn fun i => (List.ofFn (Spec.layerValue s' i),
            List.ofFn (Spec.layerPath s' i))).getD i.val ([], [])).2.getD e.val 0 :=
        (hL i.val i.isLt).2.2 e.val (lt_of_lt_of_eq e.isLt (can_layer_h i).symm)
      simpa only [can_getD_ofFn] using h
  rw [← Spec.pack_of_unpack hu, ← Spec.pack_of_unpack hu', hss]

end ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge

#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge.canonical_frozen
