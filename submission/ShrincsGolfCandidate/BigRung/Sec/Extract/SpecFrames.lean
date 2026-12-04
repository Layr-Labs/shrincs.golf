/-
EXT stream (extraction / classification). Obligation E1: the oracle input of a typed call of the frozen
set whose fields are in range (`FRange`, `Frozen.lean`) is the input that SPEC-A's constructor of its
class builds from the fields as bit vectors (`Spec/Framing`), so SPEC-A's exact parsers (`Spec/Parse`:
`parseOstep_encode`, ...) read the fields back. One theorem per class: `frame_mdig`, `frame_fstep`,
`frame_fgrp`, `frame_fgstep`, `frame_fpk`, `frame_fnode`, `frame_froot`, `frame_odig`, `frame_ostep`,
`frame_opk`, `frame_onode`. Each also restates the range of the call in the numbers of SPEC-A's
parameter file (the conditions under which the game's handler addresses a site). `layerMatch_pinned`:
the layer-digest match (B3) in the form the game tests (the 128 pinned bits of the answer).

With these, an event `QEvent ev q` of `classification_frozen` (`FrozenMain.lean`) is an event of the raw
oracle input `q`: `q` is `ostepQuery i (ofNat q') (ofNat c) (ofNat p) v` (and so on) with the fields in
the honest ranges, and `ev` holds of the typed call with these fields.
-/
import ShrincsGolfCandidate.BigRung.Sec.Extract.Frozen
import ShrincsGolfCandidate.BigRung.Sec.Extract.SpecCanonical

namespace ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge

open ShrincsGolf

/-! ### The ranges of the frozen shape, in numbers -/

theorem frozen_shape_off : (shapeOf Spec.frozen).off (shapeOf Spec.frozen).d = 39 :=
  (off_shapeOf Spec.frozen _).trans Spec.frozen_off_top

theorem frozen_shape_kta : (shapeOf Spec.frozen).kt * 2 ^ (shapeOf Spec.frozen).a = 512 := by decide

theorem frozen_layer_bounds (i : Fin Spec.LAYERS) :
    (Spec.layer i).chains ≤ 255 ∧ (Spec.layer i).radix ≤ 256 ∧ (Spec.layer i).height ≤ 255 := by
  revert i
  decide

/-- A key index in range fits 39 bits. -/
theorem key_lt_of_range {i q : ℕ}
    (h : q < 2 ^ ((shapeOf Spec.frozen).off (shapeOf Spec.frozen).d - (shapeOf Spec.frozen).off i)) :
    q < 2 ^ 39 := by
  rw [frozen_shape_off] at h
  exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))

/-- The radix of a chain of a frozen layer. -/
theorem frozen_radix (i : Fin Spec.LAYERS) (c : ℕ) (hc : c < (Spec.layer i).chains) :
    (Spec.frozen.layer i.val).radix c = (Spec.layer i).radix := by
  rw [Spec.frozen_layer]
  show (List.replicate (Spec.layer i).chains (Spec.layer i).radix).getD c 0 = _
  simp [List.getD_eq_getElem?_getD, hc]

/-! ### The digest classes -/

theorem frame_mdig {ctr : ℕ} {R : BitVec 128} {m : Message} (h : FRange (.mdig ctr R m : FCall)) :
    frame Spec.frozen (.mdig ctr R m) = Spec.mdigQuery (BitVec.ofNat 56 ctr) R m ∧
      ctr < 2 ^ Spec.DIGEST_COUNTER_BITS :=
  ⟨rfl, h.2⟩

theorem frame_odig {i q ctr : ℕ} {M : BitVec 128} (h : FRange (.odig i q ctr M : FCall)) :
    ∃ hi : i < Spec.LAYERS,
      frame Spec.frozen (.odig i q ctr M) =
        Spec.odigQuery ⟨i, hi⟩ (BitVec.ofNat 40 q) (BitVec.ofNat 64 ctr) M ∧
      q < 2 ^ 39 ∧ ctr < 2 ^ (Spec.layer ⟨i, hi⟩).counterBits := by
  obtain ⟨⟨hi, hq⟩, hc⟩ := h
  have hi' : i < Spec.LAYERS := hi
  refine ⟨hi', rfl, key_lt_of_range hq, ?_⟩
  have hl : Spec.frozen.layer i = Spec.ofLayer (Spec.layer ⟨i, hi'⟩) := Spec.frozen_layer ⟨i, hi'⟩
  have hc' : ctr < 2 ^ (Spec.frozen.layer i).ctrBits := hc
  rw [hl] at hc'
  exact hc'

/-! ### The hypertree classes -/

theorem frame_ostep {i q : ℕ} {c : Fin ((shapeOf Spec.frozen).l i)} {p : ℕ} {v : BitVec 129}
    (h : FRange (.ostep i q c p v : FCall)) :
    ∃ hi : i < Spec.LAYERS,
      frame Spec.frozen (.ostep i q c p v) =
        Spec.ostepQuery ⟨i, hi⟩ (BitVec.ofNat 40 q) (BitVec.ofNat 8 c.val) (BitVec.ofNat 8 p) v ∧
      q < 2 ^ 39 ∧ c.val < (Spec.layer ⟨i, hi⟩).chains ∧ p + 1 < (Spec.layer ⟨i, hi⟩).radix := by
  obtain ⟨⟨hi, hq, hp⟩, -⟩ := h
  have hi' : i < Spec.LAYERS := hi
  have hc : c.val < (Spec.layer ⟨i, hi'⟩).chains := lt_of_lt_of_eq c.isLt (can_layer_l ⟨i, hi'⟩)
  have hp' : p + 1 < (Spec.frozen.layer i).radix c.val := hp
  rw [frozen_radix ⟨i, hi'⟩ c.val hc] at hp'
  obtain ⟨b1, b2, -⟩ := frozen_layer_bounds ⟨i, hi'⟩
  have hq' := key_lt_of_range hq
  exact ⟨hi', Spec.ostep_bridge ⟨i, hi'⟩ q c.val p (by omega) (by omega) (by omega) v, hq', hc, hp'⟩

theorem frame_opk {i q : ℕ} {e : Fin ((shapeOf Spec.frozen).l i) → BitVec 129}
    (h : FRange (.opk i q e : FCall)) :
    ∃ hi : i < Spec.LAYERS,
      frame Spec.frozen (.opk i q e) =
        Spec.opkQuery ⟨i, hi⟩ (BitVec.ofNat 40 q)
          (fun c => e (Fin.cast (can_layer_l ⟨i, hi⟩).symm c)) ∧
      q < 2 ^ 39 := by
  obtain ⟨⟨hi, hq⟩, -⟩ := h
  have hi' : i < Spec.LAYERS := hi
  have hq' := key_lt_of_range hq
  refine ⟨hi', ?_, hq'⟩
  have hl : (shapeOf Spec.frozen).l i = (Spec.layer ⟨i, hi'⟩).chains := can_layer_l ⟨i, hi'⟩
  show Spec.packQuery (Spec.wordAH 3 i 0 q) (List.ofFn e) = _
  rw [List.ofFn_congr hl e]
  exact Spec.opk_bridge ⟨i, hi'⟩ q (by omega) _

theorem frame_onode {i e g : ℕ} {l r : BitVec 128} (h : FRange (.onode i e g l r : FCall)) :
    ∃ hi : i < Spec.LAYERS,
      frame Spec.frozen (.onode i e g l r) =
        Spec.onodeQuery ⟨i, hi⟩ (BitVec.ofNat 8 e) (BitVec.ofNat 40 g) l r ∧
      1 ≤ e ∧ e ≤ (Spec.layer ⟨i, hi⟩).height ∧ g < 2 ^ 39 := by
  obtain ⟨⟨hi, he1, he2, hg⟩, -⟩ := h
  have hi' : i < Spec.LAYERS := hi
  have he : e ≤ (Spec.layer ⟨i, hi'⟩).height := le_of_le_of_eq he2 (can_layer_h ⟨i, hi'⟩)
  obtain ⟨-, -, b3⟩ := frozen_layer_bounds ⟨i, hi'⟩
  have hg' : g < 2 ^ 39 := by
    rw [frozen_shape_off] at hg
    exact lt_of_lt_of_le hg (Nat.pow_le_pow_right (by norm_num) (by omega))
  exact ⟨hi', Spec.onode_bridge ⟨i, hi'⟩ e g (by omega) (by omega) l r, he1, he, hg'⟩

/-! ### The forest classes -/

theorem frame_fstep {idx gc : ℕ} {g : Fin Spec.frozen.child.k} {i : Fin Spec.frozen.child.s} {p : ℕ}
    {v : BitVec 129} (h : FRange (.fstep idx gc g i p v : FCall)) :
    frame Spec.frozen (.fstep idx gc g i p v) =
        Spec.fstepQuery (BitVec.ofNat 40 idx) (BitVec.ofNat 12 gc) (BitVec.ofNat 4 g.val)
          (BitVec.ofNat 8 i.val) (BitVec.ofNat 8 p) v ∧
      idx < 2 ^ 39 ∧ gc < 512 ∧ p + 1 < Spec.child.w := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := h
  rw [frozen_shape_off] at h1
  rw [frozen_shape_kta] at h2
  have hg : g.val < 7 := g.isLt
  have hi : i.val < 3 := i.isLt
  have hp : p + 1 < 32 := h3
  exact ⟨Spec.fstep_bridge idx gc g.val i.val p (by omega) (by omega) (by omega) (by omega) (by omega) v,
    h1, h2, h3⟩

theorem frame_fgrp {idx gc : ℕ} {g : Fin Spec.frozen.child.k}
    {e : Fin Spec.frozen.child.s → BitVec 129} (h : FRange (.fgrp idx gc g e : FCall)) :
    frame Spec.frozen (.fgrp idx gc g e) =
        Spec.fgrpQuery (BitVec.ofNat 40 idx) (BitVec.ofNat 12 gc) (BitVec.ofNat 4 g.val) e ∧
      idx < 2 ^ 39 ∧ gc < 512 := by
  obtain ⟨⟨h1, h2⟩, -⟩ := h
  rw [frozen_shape_off] at h1
  rw [frozen_shape_kta] at h2
  have hg : g.val < 7 := g.isLt
  exact ⟨Spec.fgrp_bridge idx gc g.val (by omega) (by omega) (by omega) e, h1, h2⟩

theorem frame_fgstep {idx gc : ℕ} {g : Fin Spec.frozen.child.k} {p : ℕ} {v : BitVec 129}
    (h : FRange (.fgstep idx gc g p v : FCall)) :
    frame Spec.frozen (.fgstep idx gc g p v) =
        Spec.fgstepQuery (BitVec.ofNat 40 idx) (BitVec.ofNat 12 gc) (BitVec.ofNat 4 g.val)
          (BitVec.ofNat 8 p) v ∧
      idx < 2 ^ 39 ∧ gc < 512 ∧ p + 1 < Spec.child.w2 := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := h
  rw [frozen_shape_off] at h1
  rw [frozen_shape_kta] at h2
  have hg : g.val < 7 := g.isLt
  have hp : p + 1 < 16 := h3
  exact ⟨Spec.fgstep_bridge idx gc g.val p (by omega) (by omega) (by omega) (by omega) v, h1, h2, h3⟩

theorem frame_fpk {idx gc : ℕ} {e : Fin Spec.frozen.child.k → BitVec 129}
    (h : FRange (.fpk idx gc e : FCall)) :
    frame Spec.frozen (.fpk idx gc e) = Spec.fpkQuery (BitVec.ofNat 40 idx) (BitVec.ofNat 12 gc) e ∧
      idx < 2 ^ 39 ∧ gc < 512 := by
  obtain ⟨⟨h1, h2⟩, -⟩ := h
  rw [frozen_shape_off] at h1
  rw [frozen_shape_kta] at h2
  exact ⟨Spec.fpk_bridge idx gc (by omega) (by omega) e, h1, h2⟩

theorem frame_fnode {idx e y : ℕ} {l r : BitVec 128} (h : FRange (.fnode idx e y l r : FCall)) :
    frame Spec.frozen (.fnode idx e y l r) =
        Spec.fnodeQuery (BitVec.ofNat 40 idx) (BitVec.ofNat 4 e) (BitVec.ofNat 12 y) l r ∧
      idx < 2 ^ 39 ∧ 1 ≤ e ∧ e ≤ Spec.FOREST_HEIGHT ∧ y < Spec.FOREST_TREES * 2 ^ (Spec.FOREST_HEIGHT - e) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := h
  rw [frozen_shape_off] at h1
  have he : e ≤ 7 := h3
  have hy : y < 4 * 2 ^ (7 - e) := h4
  have hpow : 2 ^ (7 - e) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  exact ⟨Spec.fnode_bridge idx e y (by omega) (by omega) (by omega) l r, h1, h2, h3, h4⟩

theorem frame_froot {idx : ℕ} {r : Fin (shapeOf Spec.frozen).kt → BitVec 128}
    (h : FRange (.froot idx r : FCall)) :
    frame Spec.frozen (.froot idx r) = Spec.frootQuery (BitVec.ofNat 40 idx) r ∧ idx < 2 ^ 39 := by
  obtain ⟨h1, -⟩ := h
  have h1' : idx < 2 ^ (shapeOf Spec.frozen).off (shapeOf Spec.frozen).d := h1
  rw [frozen_shape_off] at h1'
  exact ⟨Spec.froot_bridge idx (by omega) r, h1'⟩

/-! ### The layer-digest match in the pinned bits -/

/-- **(B3) as the test the game makes**: a layer-digest match at a layer of the frozen set is an ODIG
input that is not the honest accepted input of the addressed key and whose answer has the 128 pinned
bits (answer bytes 0..15) of the answer to the honest accepted input. -/
theorem layerMatch_pinned (hash : Hash) (sk : SecretKey) {i q ctr : ℕ} {M : BitVec 128}
    (hi : i < Spec.LAYERS) (h : (FS hash sk).LayerMatch (.odig i q ctr M)) :
    (ctr, M) ≠ ((FS hash sk).octr i q, (FS hash sk).msgH i q) ∧
      (hash (Spec.layerInput i q M ctr)).extractLsb' 0 128 =
        (hash (Spec.layerInput i q ((FS hash sk).msgH i q) ((FS hash sk).octr i q))).extractLsb' 0 128 := by
  obtain ⟨hne, x, hx, hh⟩ := h
  refine ⟨hne, ?_⟩
  have hx' : (Spec.decodeDigits (Spec.frozen.layer i) (hash (Spec.layerInput i q M ctr))).map
      (fun xl (c : Fin (Spec.frozen.layer i).l) => xl.getD c.val 0) = some x := hx
  have hh' : (Spec.decodeDigits (Spec.frozen.layer i) (hash (Spec.layerInput i q
      ((FS hash sk).msgH i q) ((FS hash sk).octr i q)))).map
      (fun xl (c : Fin (Spec.frozen.layer i).l) => xl.getD c.val 0) = some x := hh
  cases h1 : Spec.decodeDigits (Spec.frozen.layer i) (hash (Spec.layerInput i q M ctr)) with
  | none =>
    rw [h1] at hx'
    exact absurd hx' (by simp)
  | some xl =>
    cases h2 : Spec.decodeDigits (Spec.frozen.layer i) (hash (Spec.layerInput i q
        ((FS hash sk).msgH i q) ((FS hash sk).octr i q))) with
    | none =>
      rw [h2] at hh'
      exact absurd hh' (by simp)
    | some xl' =>
      rw [h1] at hx'
      rw [h2] at hh'
      have e1 : (fun (c : Fin (Spec.frozen.layer i).l) => xl.getD c.val 0) = x := Option.some.inj hx'
      have e2 : (fun (c : Fin (Spec.frozen.layer i).l) => xl'.getD c.val 0) = x := Option.some.inj hh'
      have l1 := wf_decodeDigits_length _ _ _ h1
      have l2 := wf_decodeDigits_length _ _ _ h2
      have hxl : xl = xl' := by
        apply List.ext_getElem (l1.trans l2.symm)
        intro n hn1 hn2
        have hn : n < (Spec.frozen.layer i).l := by rw [← l1]; exact hn1
        have e := congrFun (e1.trans e2.symm) ⟨n, hn⟩
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn1,
          List.getElem?_eq_getElem hn2, Option.getD_some] at e
        exact e
      subst hxl
      exact decodeDigits_pinned_injective ⟨i, hi⟩ _ _ xl h1 h2

end ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge

#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge.layerMatch_pinned
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge.frame_ostep
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge.frame_opk
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge.frame_fnode
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge.frame_odig
