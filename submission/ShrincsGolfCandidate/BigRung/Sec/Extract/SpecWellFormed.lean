/-
EXT stream (extraction / classification). Obligation (V3) of the list at the end of `Classification.lean`
for the instance of `SpecInstance.lean`: what the classification assumes about the parameters and the two
parsers (`Scheme.WellFormed`) holds for the scheme of the frozen parameter set, and the layer decoding is
injective in the 128 pinned bits.

* `wf_digitsOfRadices_forall₂`, `wf_decodeDigits_forall₂`: SPEC-B's digit loop and `decodeDigits` return
  one digit per radix, each below its radix when that radix is positive; with `Spec.decodeDigits_sum`:
  `wf_decodeDigits_length`, `wf_decodeDigits_lt`, `wf_decodeDigits_sum`.
* `wf_schemeOf`: **`Scheme.WellFormed` for the instance of a generic parameter set** whose radices are
  positive and whose layers have a positive digit sum (the other three fields hold for every set).
* `wellFormed_frozen`: **`(FS hash sk).WellFormed`**, the frozen set (`wf_frozen_radices_pos`,
  `wf_frozen_vsum_pos`).
* `decodeDigits_pinned_injective`: two answers that the decoding of a frozen layer maps to the same digit
  list have the same 128 pinned bits (`wf_decodeDigits_words_injective`: the same low and high word, from
  SPEC-A's `Spec.decodeWords_injective` through `Spec.decode_bridge`). The form for `(FS hash sk).decode`,
  whose digit vectors are functions on `Fin l_i`, is `layerMatch_pinned` in `SpecFrames.lean`.
* `child_facts`: the three facts about the frozen child that the classification assumes (`0 < s`, `j < k`,
  `0 < d_g`), and `0 < k`, `0 < kt`.
-/
import ShrincsGolfCandidate.BigRung.Sec.Extract.SpecInstance

namespace ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge

open ShrincsGolf

/-! ### Digits of an accepted layer answer -/

/-- The digit loop returns one digit per radix, and a digit is below its radix when the radix is
positive. -/
theorem wf_digitsOfRadices_forall₂ (rs : List ℕ) : ∀ x : ℕ,
    List.Forall₂ (fun d r => 0 < r → d < r) (Spec.digitsOfRadices rs x).1 rs := by
  induction rs with
  | nil => intro x; exact List.Forall₂.nil
  | cons r rs ih => intro x; exact List.Forall₂.cons (fun hr => Nat.mod_lt _ hr) (ih (x / r))

/-- The digits of an accepted answer: one per chain, each below the radix of its chain when that radix is
positive. -/
theorem wf_decodeDigits_forall₂ (L : Spec.LayerP) (a : BitVec 256) (x : List ℕ)
    (h : Spec.decodeDigits L a = some x) :
    List.Forall₂ (fun d r => 0 < r → d < r) x L.radices := by
  have key : ∀ lo hi : ℕ, List.Forall₂ (fun d r => 0 < r → d < r)
      ((Spec.digitsOfRadices (L.radices.take L.split) lo).1 ++
        (Spec.digitsOfRadices (L.radices.drop L.split) hi).1) L.radices := by
    intro lo hi
    have hF : List.Forall₂ (fun d r => 0 < r → d < r)
        ((Spec.digitsOfRadices (L.radices.take L.split) lo).1 ++
          (Spec.digitsOfRadices (L.radices.drop L.split) hi).1)
        (L.radices.take L.split ++ L.radices.drop L.split) :=
      List.rel_append (wf_digitsOfRadices_forall₂ (L.radices.take L.split) lo)
        (wf_digitsOfRadices_forall₂ (L.radices.drop L.split) hi)
    rwa [List.take_append_drop] at hF
  unfold Spec.decodeDigits at h
  simp only at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    exact key _ _
  · simp at h

/-- An accepted answer has `l` digits. -/
theorem wf_decodeDigits_length (L : Spec.LayerP) (a : BitVec 256) (x : List ℕ)
    (h : Spec.decodeDigits L a = some x) : x.length = L.l :=
  (wf_decodeDigits_forall₂ L a x h).length_eq

/-- Digit `c` of an accepted answer is below the radix of chain `c`, when that radix is positive. -/
theorem wf_decodeDigits_lt (L : Spec.LayerP) (a : BitVec 256) (x : List ℕ)
    (h : Spec.decodeDigits L a = some x) (c : ℕ) (hc : c < L.l) (hpos : 0 < L.radix c) :
    x.getD c 0 < L.radix c := by
  have hF := wf_decodeDigits_forall₂ L a x h
  have hc' : c < L.radices.length := hc
  have hcx : c < x.length := by rw [hF.length_eq]; exact hc'
  have hR := hF.get hcx hc'
  unfold Spec.LayerP.radix at hpos ⊢
  rw [List.getD_eq_getElem (hn := hc')] at hpos ⊢
  rw [List.getD_eq_getElem (hn := hcx)]
  exact hR hpos

/-- The digits of an accepted answer, read by chain, sum to `V`. -/
theorem wf_decodeDigits_sum (L : Spec.LayerP) (a : BitVec 256) (x : List ℕ)
    (h : Spec.decodeDigits L a = some x) : ∑ c : Fin L.l, x.getD c.val 0 = L.V := by
  have hlen := wf_decodeDigits_length L a x h
  rw [← Spec.decodeDigits_sum L a x h, ← hlen, ← Fin.sum_univ_getElem x]
  exact Finset.sum_congr rfl fun c _ => List.getD_eq_getElem x 0 c.isLt

/-! ### `Scheme.WellFormed` -/

/-- `o_d = H`: the offset of the top is the sum of the heights. -/
theorem wf_off_d (G : Spec.Gen) : G.off G.d = G.Htot := by
  unfold Spec.Gen.off Spec.Gen.d Spec.Gen.Htot
  rw [List.take_length]

/-- **`Scheme.WellFormed` for the instance of a generic parameter set** whose radices are positive and whose
layers have a positive digit sum, under every hash function, secret key, unranking and choice of the honest
counters. -/
theorem wf_schemeOf (G : Spec.Gen) (hash : Hash) (sk : SecretKey)
    (conv : List Spec.GroupW → Cover.Codeword G.child) (octr : ℕ → ℕ → ℕ)
    (hpos : ∀ i, ∀ r ∈ (G.layer i).radices, 0 < r) (hV : ∀ i, i < G.d → 0 < (G.layer i).V) :
    (schemeOf G hash sk conv octr).WellFormed where
  decode_lt := by
    intro i a x hx c
    have hx' : (Spec.decodeDigits (G.layer i) a).map
        (fun y (c : Fin (G.layer i).l) => y.getD c.val 0) = some x := hx
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx'
    have hc : c.val < (G.layer i).radices.length := c.isLt
    refine wf_decodeDigits_lt (G.layer i) a y hy c.val c.isLt ?_
    unfold Spec.LayerP.radix
    rw [List.getD_eq_getElem (hn := hc)]
    exact hpos i _ (List.getElem_mem hc)
  decode_sum := by
    intro i a x hx
    have hx' : (Spec.decodeDigits (G.layer i) a).map
        (fun y (c : Fin (G.layer i).l) => y.getD c.val 0) = some x := hx
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx'
    exact wf_decodeDigits_sum (G.layer i) a y hy
  vsum_pos := hV
  select_idx_lt := by
    intro D sel hsel
    have hsel' : (G.parseDigest D).map (fun f => (⟨f.idx, fun t => f.cs.getD t.val 0,
        fun t => conv (G.unrankCodeword (f.ranks.getD t.val 0))⟩ : Selection (shapeOf G) G.child)) = some sel := hsel
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hsel'
    rw [off_shapeOf]
    show f.idx < 2 ^ G.off G.d
    rw [wf_off_d]
    exact (Spec.parseDigest_facts G D f hf).1
  select_child_lt := by
    intro D sel hsel t
    have hsel' : (G.parseDigest D).map (fun f => (⟨f.idx, fun t => f.cs.getD t.val 0,
        fun t => conv (G.unrankCodeword (f.ranks.getD t.val 0))⟩ : Selection (shapeOf G) G.child)) = some sel := hsel
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hsel'
    exact (Spec.parseDigest_facts G D f hf).2.2.2 t.val t.isLt

/-- Every radix of the frozen set is positive (a layer out of range is the default record, with no
chain). -/
theorem wf_frozen_radices_pos (i : ℕ) : ∀ r ∈ (Spec.frozen.layer i).radices, 0 < r := by
  intro r hr
  by_cases hi : i < Spec.LAYERS
  · have hl := Spec.frozen_layer ⟨i, hi⟩
    simp only at hl
    rw [hl] at hr
    have hr' : r ∈ List.replicate (Spec.layer ⟨i, hi⟩).chains (Spec.layer ⟨i, hi⟩).radix := hr
    rw [List.eq_of_mem_replicate hr']
    exact (Spec.frozen_layer_ok ⟨i, hi⟩).1
  · have hd : Spec.frozen.layer i = default := by
      unfold Spec.Gen.layer
      exact List.getD_eq_default _ _ (Nat.le_of_not_lt hi)
    rw [hd] at hr
    exact absurd hr List.not_mem_nil

/-- `V_i > 0` for the four layers of the frozen set. -/
theorem wf_frozen_vsum_pos (i : ℕ) (hi : i < Spec.frozen.d) : 0 < (Spec.frozen.layer i).V := by
  have hl := Spec.frozen_layer ⟨i, hi⟩
  simp only at hl
  rw [hl]
  exact (Spec.layer_security_side ⟨i, hi⟩).2.1

/-- **The scheme of the frozen parameter set is well formed** (`Scheme.WellFormed`), under every hash
function and secret key: decoded digits are positions of their chains and have the digit sum of their
layer, `V_i > 0`, the instance index of an admissible digest has `H` bits and its child indices have `a`
bits. -/
theorem wellFormed_frozen (hash : Hash) (sk : SecretKey) : (FS hash sk).WellFormed :=
  wf_schemeOf Spec.frozen hash sk frozenConv _ wf_frozen_radices_pos wf_frozen_vsum_pos

/-! ### Injectivity of the layer decoding in the pinned bits -/

/-- Two answers that the decoding of a frozen layer maps to the same digits have the same low word and the
same high word (SPEC-A's `Spec.decodeWords_injective`, through `Spec.decode_bridge`). -/
theorem wf_decodeDigits_words_injective (i : Fin Spec.LAYERS) (a a' : BitVec 256) (x : List ℕ)
    (h : Spec.decodeDigits (Spec.frozen.layer i) a = some x)
    (h' : Spec.decodeDigits (Spec.frozen.layer i) a' = some x) :
    Spec.lowWord a = Spec.lowWord a' ∧ Spec.highWord a = Spec.highWord a' := by
  rw [Spec.decode_bridge, Spec.decode_eq _ (Spec.layer_radix_pos i) (Spec.layer_split_le i)] at h h'
  split at h
  · rename_i hacc
    split at h'
    · rename_i hacc'
      simp only [Option.some.injEq] at h h'
      refine Spec.decodeWords_injective (Spec.layer i) (Spec.layer_radix_pos i) (Spec.layer_split_le i)
        ((Spec.layerAccept_iff_words _ _).mp hacc) ((Spec.layerAccept_iff_words _ _).mp hacc') ?_
      funext c
      exact List.map_inj_left.mp (h.trans h'.symm) c.val (List.mem_range.mpr c.isLt)
    · simp at h'
  · simp at h

/-- **Injectivity of the layer decoding in the pinned bits**: two answers that the decoding of a frozen
layer maps to the same digits have the same 128 pinned bits (answer bytes 0..15). -/
theorem decodeDigits_pinned_injective (i : Fin Spec.LAYERS) (a a' : BitVec 256) (x : List ℕ)
    (h : Spec.decodeDigits (Spec.frozen.layer i) a = some x)
    (h' : Spec.decodeDigits (Spec.frozen.layer i) a' = some x) :
    a.extractLsb' 0 128 = a'.extractLsb' 0 128 := by
  obtain ⟨hlo, hhi⟩ := wf_decodeDigits_words_injective i a a' x h h'
  have h1 := Spec.T128_words a
  have h2 := Spec.T128_words a'
  unfold Spec.T128 at h1 h2
  apply BitVec.eq_of_toNat_eq
  rw [h1, h2, hlo, hhi]

/-! ### The frozen child and forest -/

/-- The facts about the frozen child that the classification assumes (`0 < s`, `j < k`, `0 < d_g`), and
`0 < k`, `0 < kt`. -/
theorem child_facts : 0 < Spec.frozen.child.s ∧ Spec.frozen.child.j < Spec.frozen.child.k ∧
    0 < Spec.frozen.child.dg ∧ 0 < Spec.frozen.child.k ∧ 0 < Spec.frozen.kt := by
  decide

end ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge

#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge.wellFormed_frozen
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge.decodeDigits_pinned_injective
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge.child_facts
