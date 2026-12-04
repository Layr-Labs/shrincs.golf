/-
Big rung, `big/SPEC.md` section 3: the class of an oracle input, one parser per class, and the facts the
security proof needs for "one call, one class, one target":

* `classOf_*`: every honest input of class `c` has class `c` (tag in byte 0, block count);
* `parse*_spec`: a parser returns `some x` exactly on the input built from `x`, so an input has at most one
  parse (`parse*_sound`) and the honest input of `x` parses back to `x` (`parse*_encode`);
* `*Query_injective`: two honest inputs of the same class with different fields (address, chain,
  position, payload) differ;
* `honest_class_unique`: the classes are pairwise disjoint (an input is the honest input of at most one class).

`CallClass`, `queryTag` and `classOf` are verbatim the skeleton's (`Skeleton/SecurityPlan.lean`).
-/
import ShrincsGolfCandidate.BigRung.Spec.Framing

namespace ShrincsGolfCandidate.BigRung.Spec

open ShrincsGolf

/-! ### Call classes -/

/-- The 14 call classes of `big/SPEC.md` section 3. -/
inductive CallClass where
  | oseed | ostep | opk | onode | odig | fseed | fstep | fgrp | fgstep | fpk | fnode | froot | rand | mdig
  deriving DecidableEq, Repr

/-- Byte 0 of an oracle input: the class tag. -/
def queryTag (q : Query) : ℕ := (q.2.extractLsb' 0 8).toNat

/-- The class of an oracle input, from byte 0 and the block count. Tag 0, tags above 14 and a tag with
another block count have no class. -/
def classOf (q : Query) : Option CallClass :=
  match queryTag q, q.blocks with
  | 1, 1 => some .oseed
  | 2, 1 => some .ostep
  | 3, 6 => some .opk
  | 3, 7 => some .opk
  | 4, 1 => some .onode
  | 5, 1 => some .odig
  | 6, 1 => some .fseed
  | 7, 1 => some .fstep
  | 8, 1 => some .fgrp
  | 9, 1 => some .fgstep
  | 10, 2 => some .fpk
  | 11, 1 => some .fnode
  | 12, 2 => some .froot
  | 13, 2 => some .rand
  | 14, 1 => some .mdig
  | _, _ => none

/-! ### Field extraction from the flat one-block layouts -/

theorem layerByte_toNat (i : Fin LAYERS) : (layerByte i).toNat = i.val := by
  simp only [layerByte, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_trans i.isLt (by decide))

/-- Recover the layer from its byte. -/
def layerOfByte (b : BitVec 8) : Option (Fin LAYERS) :=
  if h : b.toNat < LAYERS then some ⟨b.toNat, h⟩ else none

theorem layerOfByte_layerByte (i : Fin LAYERS) : layerOfByte (layerByte i) = some i := by
  simp [layerOfByte, layerByte_toNat]

/-! ### Packed payloads -/

/-- Inverse of `packNat` on its fields. -/
def unpackNat (m P : ℕ) : Fin m → BitVec 129 := fun c =>
  mk129 (BitVec.ofNat 128 (P / 2 ^ (128 * c.val) % 2 ^ 128)) (P.testBit (128 * m + c.val))

theorem unpackNat_packNat (m : ℕ) (v : Fin m → BitVec 129) : unpackNat m (packNat m v) = v := by
  funext c
  apply eq_of_lo_xbit
  · rw [unpackNat, lo_mk129]
    apply BitVec.eq_of_toNat_eq
    rw [packNat, field_add_high _ _ _ _ _ (by have := c.isLt; nlinarith), loNat_field, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lo (v c)).isLt]
  · rw [unpackNat, xbit_mk129, Nat.testBit_eq_decide_div_mod_eq, packNat]
    have h := field_add_low _ (xNat m v) _ c.val 1 (loNat_lt m v)
    rw [pow_one, xNat_field] at h
    rw [h]; cases xbit (v c) <;> simp

/-- Inverse of `catNat` on its fields. -/
def uncatNat (m P : ℕ) : Fin m → BitVec 128 := fun c => BitVec.ofNat 128 (P / 2 ^ (128 * c.val) % 2 ^ 128)

theorem uncatNat_catNat (m : ℕ) (r : Fin m → BitVec 128) : uncatNat m (catNat m r) = r := by
  funext c
  apply BitVec.eq_of_toNat_eq
  rw [uncatNat, BitVec.toNat_ofNat, catNat_field, Nat.mod_eq_of_lt (r c).isLt]

/-- The word and the payload of a packed input. -/
theorem packedQuery_fields (b : ℕ) (w : BitVec 64) (x : ℕ) (hx : x < 2 ^ (512 * b - 64)) (hb : 1 ≤ b) :
    (packedQuery b w x).2.extractLsb' 0 64 = w ∧ (packedQuery b w x).2.toNat / 2 ^ 64 = x := by
  have ht := packedQuery_toNat b w x hx hb
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, ht, pow_zero, Nat.div_one,
      add_two_pow_mul_mod _ w.isLt]
  · rw [ht, add_two_pow_mul_div _ w.isLt]

theorem AH_fields (tag : BitVec 8) (i : Fin LAYERS) (e : BitVec 8) (g : BitVec 40) :
    (AH tag i e g).extractLsb' 0 8 = tag ∧ (AH tag i e g).extractLsb' 8 8 = layerByte i ∧
      (AH tag i e g).extractLsb' 16 8 = e ∧ (AH tag i e g).extractLsb' 24 40 = g := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [AH, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp (config := {arith := true}) [hj]

theorem AF_fields (tag : BitVec 8) (gc : BitVec 12) (u : BitVec 4) (idx : BitVec 40) :
    (AF tag gc u idx).extractLsb' 0 8 = tag ∧ (AF tag gc u idx).extractLsb' 8 12 = gc ∧
      (AF tag gc u idx).extractLsb' 20 4 = u ∧ (AF tag gc u idx).extractLsb' 24 40 = idx := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [AF, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp (config := {arith := true}) [hj]

/-- The tag of a packed input is the tag of its word. -/
theorem packedQuery_tag (b : ℕ) (w : BitVec 64) (x : ℕ) (hx : x < 2 ^ (512 * b - 64)) (hb : 1 ≤ b) :
    queryTag (packedQuery b w x) = (w.extractLsb' 0 8).toNat := by
  unfold queryTag
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [packedQuery_toNat b w x hx hb, field_add_high _ _ _ _ _ (by norm_num : 0 + 8 ≤ 64)]

/-! ### Extraction lemmas of the one-block classes -/

section Extract

variable (i : Fin LAYERS) (q g : BitVec 40) (c p e : BitVec 8) (sk : SecretKey) (v : BitVec 129)
  (l r : BitVec 128) (ctr : BitVec 64) (idx : BitVec 40) (gc : BitVec 12) (u : BitVec 4)

theorem oseed_fields :
    (oseedQuery i q c sk).2.extractLsb' 0 8 = 1#8 ∧ (oseedQuery i q c sk).2.extractLsb' 8 8 = layerByte i ∧
    (oseedQuery i q c sk).2.extractLsb' 24 40 = q ∧ (oseedQuery i q c sk).2.extractLsb' 64 8 = c ∧
    (oseedQuery i q c sk).2.extractLsb' 128 256 = sk := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [oseedQuery, oneBlock, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp (config := {arith := true}) [hj]

theorem ostep_fields :
    (ostepQuery i q c p v).2.extractLsb' 0 8 = 2#8 ∧ (ostepQuery i q c p v).2.extractLsb' 8 8 = layerByte i ∧
    (ostepQuery i q c p v).2.extractLsb' 24 40 = q ∧ (ostepQuery i q c p v).2.extractLsb' 64 8 = c ∧
    (ostepQuery i q c p v).2.extractLsb' 72 8 = p ∧ (ostepQuery i q c p v).2.extractLsb' 128 136 = V17 v := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [ostepQuery, oneBlock, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp (config := {arith := true}) [hj]

theorem onode_fields :
    (onodeQuery i e g l r).2.extractLsb' 0 8 = 4#8 ∧ (onodeQuery i e g l r).2.extractLsb' 8 8 = layerByte i ∧
    (onodeQuery i e g l r).2.extractLsb' 16 8 = e ∧ (onodeQuery i e g l r).2.extractLsb' 24 40 = g ∧
    (onodeQuery i e g l r).2.extractLsb' 64 128 = l ∧ (onodeQuery i e g l r).2.extractLsb' 192 128 = r := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [onodeQuery, oneBlock, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp (config := {arith := true}) [hj]

theorem odig_fields :
    (odigQuery i q ctr l).2.extractLsb' 0 8 = 5#8 ∧ (odigQuery i q ctr l).2.extractLsb' 8 8 = layerByte i ∧
    (odigQuery i q ctr l).2.extractLsb' 24 40 = q ∧ (odigQuery i q ctr l).2.extractLsb' 64 64 = ctr ∧
    (odigQuery i q ctr l).2.extractLsb' 128 128 = l := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [odigQuery, layerByte, oneBlock, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp (config := {arith := true}) [hj]

theorem fseed_fields :
    (fseedQuery idx gc u c sk).2.extractLsb' 0 8 = 6#8 ∧ (fseedQuery idx gc u c sk).2.extractLsb' 8 12 = gc ∧
    (fseedQuery idx gc u c sk).2.extractLsb' 20 4 = u ∧ (fseedQuery idx gc u c sk).2.extractLsb' 24 40 = idx ∧
    (fseedQuery idx gc u c sk).2.extractLsb' 64 8 = c ∧ (fseedQuery idx gc u c sk).2.extractLsb' 128 256 = sk := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [fseedQuery, oneBlock, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp (config := {arith := true}) [hj]

theorem fstep_fields :
    (fstepQuery idx gc u c p v).2.extractLsb' 0 8 = 7#8 ∧ (fstepQuery idx gc u c p v).2.extractLsb' 8 12 = gc ∧
    (fstepQuery idx gc u c p v).2.extractLsb' 20 4 = u ∧
    (fstepQuery idx gc u c p v).2.extractLsb' 24 40 = idx ∧ (fstepQuery idx gc u c p v).2.extractLsb' 64 8 = c ∧
    (fstepQuery idx gc u c p v).2.extractLsb' 72 8 = p ∧
    (fstepQuery idx gc u c p v).2.extractLsb' 128 136 = V17 v := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [fstepQuery, oneBlock, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp (config := {arith := true}) [hj]

theorem fgstep_fields :
    (fgstepQuery idx gc u p v).2.extractLsb' 0 8 = 9#8 ∧ (fgstepQuery idx gc u p v).2.extractLsb' 8 12 = gc ∧
    (fgstepQuery idx gc u p v).2.extractLsb' 20 4 = u ∧
    (fgstepQuery idx gc u p v).2.extractLsb' 24 40 = idx ∧
    (fgstepQuery idx gc u p v).2.extractLsb' 72 8 = p ∧
    (fgstepQuery idx gc u p v).2.extractLsb' 128 136 = V17 v := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [fgstepQuery, oneBlock, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp (config := {arith := true}) [hj]

theorem fnode_fields :
    (fnodeQuery idx u gc l r).2.extractLsb' 0 8 = 11#8 ∧ (fnodeQuery idx u gc l r).2.extractLsb' 8 12 = gc ∧
    (fnodeQuery idx u gc l r).2.extractLsb' 20 4 = u ∧ (fnodeQuery idx u gc l r).2.extractLsb' 24 40 = idx ∧
    (fnodeQuery idx u gc l r).2.extractLsb' 64 128 = l ∧
    (fnodeQuery idx u gc l r).2.extractLsb' 192 128 = r := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [fnodeQuery, oneBlock, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp (config := {arith := true}) [hj]

theorem rand_fields (msg : Message) :
    (randQuery sk msg).2.extractLsb' 0 8 = 13#8 ∧ (randQuery sk msg).2.extractLsb' 64 256 = sk ∧
    (randQuery sk msg).2.extractLsb' 320 256 = msg := by
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [randQuery, twoBlocks, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp (config := {arith := true}) [hj]
    interval_cases j <;> simp
  all_goals
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [randQuery, twoBlocks, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp (config := {arith := true}) [hj]

theorem mdig_fields (c56 : BitVec 56) (msg : Message) :
    (mdigQuery c56 l msg).2.extractLsb' 0 8 = 14#8 ∧ (mdigQuery c56 l msg).2.extractLsb' 8 56 = c56 ∧
    (mdigQuery c56 l msg).2.extractLsb' 64 128 = l ∧ (mdigQuery c56 l msg).2.extractLsb' 192 256 = msg := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [mdigQuery, oneBlock, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp (config := {arith := true}) [hj]

end Extract

/-! ### Classes of the honest inputs -/

private theorem tag_of {q : Query} {t : BitVec 8} (h : q.2.extractLsb' 0 8 = t) : queryTag q = t.toNat := by
  unfold queryTag; rw [h]

theorem classOf_oseed (i q c sk) : classOf (oseedQuery i q c sk) = some .oseed := by
  have := tag_of (oseed_fields (i := i) (q := q) (c := c) (sk := sk)).1; simp only [classOf, this]; rfl
theorem classOf_ostep (i q c p v) : classOf (ostepQuery i q c p v) = some .ostep := by
  have := tag_of (ostep_fields (i := i) (q := q) (c := c) (p := p) (v := v)).1; simp only [classOf, this]; rfl
theorem classOf_onode (i e g l r) : classOf (onodeQuery i e g l r) = some .onode := by
  have := tag_of (onode_fields (i := i) (e := e) (g := g) (l := l) (r := r)).1; simp only [classOf, this]; rfl
theorem classOf_odig (i q ctr m) : classOf (odigQuery i q ctr m) = some .odig := by
  have := tag_of (odig_fields (i := i) (q := q) (ctr := ctr) (l := m)).1; simp only [classOf, this]; rfl
theorem classOf_fseed (idx gc u c sk) : classOf (fseedQuery idx gc u c sk) = some .fseed := by
  have := tag_of (fseed_fields (idx := idx) (gc := gc) (u := u) (c := c) (sk := sk)).1; simp only [classOf, this]; rfl
theorem classOf_fstep (idx gc u c p v) : classOf (fstepQuery idx gc u c p v) = some .fstep := by
  have := tag_of (fstep_fields (idx := idx) (gc := gc) (u := u) (c := c) (p := p) (v := v)).1; simp only [classOf, this]; rfl
theorem classOf_fgstep (idx gc u p v) : classOf (fgstepQuery idx gc u p v) = some .fgstep := by
  have := tag_of (fgstep_fields (idx := idx) (gc := gc) (u := u) (p := p) (v := v)).1; simp only [classOf, this]; rfl
theorem classOf_fnode (idx e y l r) : classOf (fnodeQuery idx e y l r) = some .fnode := by
  have := tag_of (fnode_fields (idx := idx) (u := e) (gc := y) (l := l) (r := r)).1; simp only [classOf, this]; rfl
theorem classOf_rand (sk msg) : classOf (randQuery sk msg) = some .rand := by
  have := tag_of (rand_fields (sk := sk) (msg := msg)).1; simp only [classOf, this]; rfl
theorem classOf_mdig (c56 r msg) : classOf (mdigQuery c56 r msg) = some .mdig := by
  have := tag_of (mdig_fields (l := r) (c56 := c56) (msg := msg)).1; simp only [classOf, this]; rfl

theorem classOf_opk (i q ends) : classOf (opkQuery i q ends) = some .opk := by
  have ht := packedQuery_tag _ (AH 3#8 i 0#8 q) _ (opk_payload_fits i ends) (by unfold opkBlocks; omega)
  rw [(AH_fields _ _ _ _).1] at ht
  have hb := opkQuery_blocks i q ends
  unfold opkQuery at hb ⊢
  fin_cases i <;> simp only [classOf, ht, hb] <;> rfl

theorem classOf_fgrp (idx gc g ends) : classOf (fgrpQuery idx gc g ends) = some .fgrp := by
  have ht := packedQuery_tag _ (AF 8#8 gc g idx) _ (fgrp_payload_fits ends) (by decide)
  rw [(AF_fields _ _ _ _).1] at ht
  have hb := fgrpQuery_blocks idx gc g ends
  unfold fgrpQuery at hb ⊢
  simp only [classOf, ht, hb]; rfl

theorem classOf_fpk (idx gc gends) : classOf (fpkQuery idx gc gends) = some .fpk := by
  have ht := packedQuery_tag _ (AF 10#8 gc 0#4 idx) _ (fpk_payload_fits gends) (by decide)
  rw [(AF_fields _ _ _ _).1] at ht
  have hb := fpkQuery_blocks idx gc gends
  unfold fpkQuery at hb ⊢
  simp only [classOf, ht, hb]; rfl

theorem classOf_froot (idx roots) : classOf (frootQuery idx roots) = some .froot := by
  have ht := packedQuery_tag _ (AF 12#8 0#12 0#4 idx) _ (froot_payload_fits roots) (by decide)
  rw [(AF_fields _ _ _ _).1] at ht
  have hb := frootQuery_blocks idx roots
  unfold frootQuery at hb ⊢
  simp only [classOf, ht, hb]; rfl

/-! ### Honest inputs of a class; disjointness -/

/-- `q` is the honest input of class `c` for some choice of its fields. -/
def HonestOf : CallClass → Query → Prop
  | .oseed, x => ∃ i q c sk, x = oseedQuery i q c sk
  | .ostep, x => ∃ i q c p v, x = ostepQuery i q c p v
  | .opk, x => ∃ i q ends, x = opkQuery i q ends
  | .onode, x => ∃ i e g l r, x = onodeQuery i e g l r
  | .odig, x => ∃ i q ctr m, x = odigQuery i q ctr m
  | .fseed, x => ∃ idx gc u c sk, x = fseedQuery idx gc u c sk
  | .fstep, x => ∃ idx gc u c p v, x = fstepQuery idx gc u c p v
  | .fgrp, x => ∃ idx gc u ends, x = fgrpQuery idx gc u ends
  | .fgstep, x => ∃ idx gc u p v, x = fgstepQuery idx gc u p v
  | .fpk, x => ∃ idx gc gends, x = fpkQuery idx gc gends
  | .fnode, x => ∃ idx e y l r, x = fnodeQuery idx e y l r
  | .froot, x => ∃ idx roots, x = frootQuery idx roots
  | .rand, x => ∃ sk msg, x = randQuery sk msg
  | .mdig, x => ∃ c56 r msg, x = mdigQuery c56 r msg

/-- An honest input of class `c` has class `c`. -/
theorem classOf_of_honest {c : CallClass} {x : Query} (h : HonestOf c x) : classOf x = some c := by
  cases c <;> simp only [HonestOf] at h
  · obtain ⟨_, _, _, _, rfl⟩ := h; exact classOf_oseed ..
  · obtain ⟨_, _, _, _, _, rfl⟩ := h; exact classOf_ostep ..
  · obtain ⟨_, _, _, rfl⟩ := h; exact classOf_opk ..
  · obtain ⟨_, _, _, _, _, rfl⟩ := h; exact classOf_onode ..
  · obtain ⟨_, _, _, _, rfl⟩ := h; exact classOf_odig ..
  · obtain ⟨_, _, _, _, _, rfl⟩ := h; exact classOf_fseed ..
  · obtain ⟨_, _, _, _, _, _, rfl⟩ := h; exact classOf_fstep ..
  · obtain ⟨_, _, _, _, rfl⟩ := h; exact classOf_fgrp ..
  · obtain ⟨_, _, _, _, _, rfl⟩ := h; exact classOf_fgstep ..
  · obtain ⟨_, _, _, rfl⟩ := h; exact classOf_fpk ..
  · obtain ⟨_, _, _, _, _, rfl⟩ := h; exact classOf_fnode ..
  · obtain ⟨_, _, rfl⟩ := h; exact classOf_froot ..
  · obtain ⟨_, _, rfl⟩ := h; exact classOf_rand ..
  · obtain ⟨_, _, _, rfl⟩ := h; exact classOf_mdig ..

/-- The classes are pairwise disjoint: an input is an honest input of at most one class. -/
theorem honest_class_unique {c c' : CallClass} {x : Query} (h : HonestOf c x) (h' : HonestOf c' x) :
    c = c' := by
  have := (classOf_of_honest h).symm.trans (classOf_of_honest h')
  exact Option.some.inj this

/-! ### Parsers: `some x` exactly on the input built from `x` -/

/-- OSEED fields `(i, q, c, sk)`. -/
def parseOseed (x : Query) : Option (Fin LAYERS × BitVec 40 × BitVec 8 × SecretKey) :=
  match layerOfByte (x.2.extractLsb' 8 8) with
  | none => none
  | some i =>
    let f := (i, x.2.extractLsb' 24 40, x.2.extractLsb' 64 8, x.2.extractLsb' 128 256)
    if oseedQuery f.1 f.2.1 f.2.2.1 f.2.2.2 = x then some f else none

/-- OSTEP fields `(i, q, c, p, v)`. -/
def parseOstep (x : Query) : Option (Fin LAYERS × BitVec 40 × BitVec 8 × BitVec 8 × BitVec 129) :=
  match layerOfByte (x.2.extractLsb' 8 8) with
  | none => none
  | some i =>
    let f := (i, x.2.extractLsb' 24 40, x.2.extractLsb' 64 8, x.2.extractLsb' 72 8, x.2.extractLsb' 128 129)
    if ostepQuery f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2 = x then some f else none

/-- OPK fields `(i, q, ends)`. -/
def parseOpk (x : Query) : Option ((i : Fin LAYERS) × BitVec 40 × (Fin (layer i).chains → BitVec 129)) :=
  match layerOfByte (x.2.extractLsb' 8 8) with
  | none => none
  | some i =>
    let f : (i : Fin LAYERS) × BitVec 40 × (Fin (layer i).chains → BitVec 129) :=
      ⟨i, x.2.extractLsb' 24 40, unpackNat _ (x.2.toNat / 2 ^ 64)⟩
    if opkQuery f.1 f.2.1 f.2.2 = x then some f else none

/-- ONODE fields `(i, e, g, left, right)`. -/
def parseOnode (x : Query) : Option (Fin LAYERS × BitVec 8 × BitVec 40 × BitVec 128 × BitVec 128) :=
  match layerOfByte (x.2.extractLsb' 8 8) with
  | none => none
  | some i =>
    let f := (i, x.2.extractLsb' 16 8, x.2.extractLsb' 24 40, x.2.extractLsb' 64 128, x.2.extractLsb' 192 128)
    if onodeQuery f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2 = x then some f else none

/-- ODIG fields `(i, q, ctr, M)`. -/
def parseOdig (x : Query) : Option (Fin LAYERS × BitVec 40 × BitVec 64 × BitVec 128) :=
  match layerOfByte (x.2.extractLsb' 8 8) with
  | none => none
  | some i =>
    let f := (i, x.2.extractLsb' 24 40, x.2.extractLsb' 64 64, x.2.extractLsb' 128 128)
    if odigQuery f.1 f.2.1 f.2.2.1 f.2.2.2 = x then some f else none

/-- FSEED fields `(idx, gc, g, c, sk)`. -/
def parseFseed (x : Query) : Option (BitVec 40 × BitVec 12 × BitVec 4 × BitVec 8 × SecretKey) :=
  let f := (x.2.extractLsb' 24 40, x.2.extractLsb' 8 12, x.2.extractLsb' 20 4, x.2.extractLsb' 64 8,
    x.2.extractLsb' 128 256)
  if fseedQuery f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2 = x then some f else none

/-- FSTEP fields `(idx, gc, g, c, p, v)`. -/
def parseFstep (x : Query) :
    Option (BitVec 40 × BitVec 12 × BitVec 4 × BitVec 8 × BitVec 8 × BitVec 129) :=
  let f := (x.2.extractLsb' 24 40, x.2.extractLsb' 8 12, x.2.extractLsb' 20 4, x.2.extractLsb' 64 8,
    x.2.extractLsb' 72 8, x.2.extractLsb' 128 129)
  if fstepQuery f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2.1 f.2.2.2.2.2 = x then some f else none

/-- FGRP fields `(idx, gc, g, ends)`. -/
def parseFgrp (x : Query) : Option (BitVec 40 × BitVec 12 × BitVec 4 × (Fin child.s → BitVec 129)) :=
  let f := (x.2.extractLsb' 24 40, x.2.extractLsb' 8 12, x.2.extractLsb' 20 4,
    unpackNat child.s (x.2.toNat / 2 ^ 64))
  if fgrpQuery f.1 f.2.1 f.2.2.1 f.2.2.2 = x then some f else none

/-- FGSTEP fields `(idx, gc, g, p, v)`. -/
def parseFgstep (x : Query) : Option (BitVec 40 × BitVec 12 × BitVec 4 × BitVec 8 × BitVec 129) :=
  let f := (x.2.extractLsb' 24 40, x.2.extractLsb' 8 12, x.2.extractLsb' 20 4, x.2.extractLsb' 72 8,
    x.2.extractLsb' 128 129)
  if fgstepQuery f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2 = x then some f else none

/-- FPK fields `(idx, gc, gends)`. -/
def parseFpk (x : Query) : Option (BitVec 40 × BitVec 12 × (Fin child.k → BitVec 129)) :=
  let f := (x.2.extractLsb' 24 40, x.2.extractLsb' 8 12, unpackNat child.k (x.2.toNat / 2 ^ 64))
  if fpkQuery f.1 f.2.1 f.2.2 = x then some f else none

/-- FNODE fields `(idx, e, y, left, right)`. -/
def parseFnode (x : Query) : Option (BitVec 40 × BitVec 4 × BitVec 12 × BitVec 128 × BitVec 128) :=
  let f := (x.2.extractLsb' 24 40, x.2.extractLsb' 20 4, x.2.extractLsb' 8 12, x.2.extractLsb' 64 128,
    x.2.extractLsb' 192 128)
  if fnodeQuery f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2 = x then some f else none

/-- FROOT fields `(idx, roots)`. -/
def parseFroot (x : Query) : Option (BitVec 40 × (Fin FOREST_TREES → BitVec 128)) :=
  let f := (x.2.extractLsb' 24 40, uncatNat FOREST_TREES (x.2.toNat / 2 ^ 64))
  if frootQuery f.1 f.2 = x then some f else none

/-- RAND fields `(sk, msg)`. -/
def parseRand (x : Query) : Option (SecretKey × Message) :=
  let f := (x.2.extractLsb' 64 256, x.2.extractLsb' 320 256)
  if randQuery f.1 f.2 = x then some f else none

/-- MDIG fields `(ctr, R, msg)`. -/
def parseMdig (x : Query) : Option (BitVec 56 × BitVec 128 × Message) :=
  let f := (x.2.extractLsb' 8 56, x.2.extractLsb' 64 128, x.2.extractLsb' 192 256)
  if mdigQuery f.1 f.2.1 f.2.2 = x then some f else none

/-! ### Round trips: the honest input parses back to its fields -/

private theorem ext129 (v : BitVec 129) : (V17 v).extractLsb' 0 129 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [V17, hj, show j < 136 by omega]

private theorem ext129' {n : ℕ} (b : BitVec n) (v : BitVec 129) (h : b.extractLsb' 128 136 = V17 v) :
    b.extractLsb' 128 129 = v := by
  rw [← ext129 v, ← h]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb']; simp [hj, show j < 136 by omega]

theorem parseOseed_encode (i q c sk) : parseOseed (oseedQuery i q c sk) = some (i, q, c, sk) := by
  obtain ⟨-, h1, h2, h3, h4⟩ := oseed_fields (i := i) (q := q) (c := c) (sk := sk)
  simp only [parseOseed, h1, layerOfByte_layerByte, h2, h3, h4, if_true]

theorem parseOstep_encode (i q c p v) : parseOstep (ostepQuery i q c p v) = some (i, q, c, p, v) := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := ostep_fields (i := i) (q := q) (c := c) (p := p) (v := v)
  simp only [parseOstep, h1, layerOfByte_layerByte, h2, h3, h4, ext129' _ _ h5, if_true]

theorem parseOnode_encode (i e g l r) : parseOnode (onodeQuery i e g l r) = some (i, e, g, l, r) := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := onode_fields (i := i) (e := e) (g := g) (l := l) (r := r)
  simp only [parseOnode, h1, layerOfByte_layerByte, h2, h3, h4, h5, if_true]

theorem parseOdig_encode (i q ctr m) : parseOdig (odigQuery i q ctr m) = some (i, q, ctr, m) := by
  obtain ⟨-, h1, h2, h3, h4⟩ := odig_fields (i := i) (q := q) (ctr := ctr) (l := m)
  simp only [parseOdig, h1, layerOfByte_layerByte, h2, h3, h4, if_true]

theorem parseFseed_encode (idx gc u c sk) :
    parseFseed (fseedQuery idx gc u c sk) = some (idx, gc, u, c, sk) := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := fseed_fields (idx := idx) (gc := gc) (u := u) (c := c) (sk := sk)
  simp only [parseFseed, h1, h2, h3, h4, h5, if_true]

theorem parseFstep_encode (idx gc u c p v) :
    parseFstep (fstepQuery idx gc u c p v) = some (idx, gc, u, c, p, v) := by
  obtain ⟨-, h1, h2, h3, h4, h5, h6⟩ := fstep_fields (idx := idx) (gc := gc) (u := u) (c := c) (p := p) (v := v)
  simp only [parseFstep, h1, h2, h3, h4, h5, ext129' _ _ h6, if_true]

theorem parseFgstep_encode (idx gc u p v) :
    parseFgstep (fgstepQuery idx gc u p v) = some (idx, gc, u, p, v) := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := fgstep_fields (idx := idx) (gc := gc) (u := u) (p := p) (v := v)
  simp only [parseFgstep, h1, h2, h3, h4, ext129' _ _ h5, if_true]

theorem parseFnode_encode (idx e y l r) :
    parseFnode (fnodeQuery idx e y l r) = some (idx, e, y, l, r) := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := fnode_fields (idx := idx) (u := e) (gc := y) (l := l) (r := r)
  simp only [parseFnode, h1, h2, h3, h4, h5, if_true]

theorem parseRand_encode (sk msg) : parseRand (randQuery sk msg) = some (sk, msg) := by
  obtain ⟨-, h1, h2⟩ := rand_fields (sk := sk) (msg := msg)
  simp only [parseRand, h1, h2, if_true]

theorem parseMdig_encode (c56 r msg) : parseMdig (mdigQuery c56 r msg) = some (c56, r, msg) := by
  obtain ⟨-, h1, h2, h3⟩ := mdig_fields (l := r) (c56 := c56) (msg := msg)
  simp only [parseMdig, h1, h2, h3, if_true]

/-- Bits `[o, o + n)` of a packed input lie in its word when `o + n ≤ 64`. -/
private theorem packed_word_bits (b : ℕ) (w : BitVec 64) (x : ℕ) (hx : x < 2 ^ (512 * b - 64)) (hb : 1 ≤ b)
    (o n : ℕ) (h : o + n ≤ 64) :
    (packedQuery b w x).2.extractLsb' o n = w.extractLsb' o n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [packedQuery_toNat b w x hx hb, field_add_high _ _ _ _ _ h]

theorem parseOpk_encode (i q ends) : parseOpk (opkQuery i q ends) = some ⟨i, q, ends⟩ := by
  have hb : 1 ≤ opkBlocks (layer i) := by unfold opkBlocks; omega
  have hf := opk_payload_fits i ends
  obtain ⟨-, a1, -, a3⟩ := AH_fields 3#8 i 0#8 q
  have h1 : (opkQuery i q ends).2.extractLsb' 8 8 = layerByte i := by
    unfold opkQuery; rw [packed_word_bits _ _ _ hf hb 8 8 (by norm_num), a1]
  have h2 : (opkQuery i q ends).2.extractLsb' 24 40 = q := by
    unfold opkQuery; rw [packed_word_bits _ _ _ hf hb 24 40 (by norm_num), a3]
  have h3 : (opkQuery i q ends).2.toNat / 2 ^ 64 = packNat _ ends := by
    unfold opkQuery; exact (packedQuery_fields _ _ _ hf hb).2
  simp only [parseOpk, h1, layerOfByte_layerByte, h2, h3, unpackNat_packNat, if_true]

theorem parseFgrp_encode (idx gc u ends) : parseFgrp (fgrpQuery idx gc u ends) = some (idx, gc, u, ends) := by
  have hb : 1 ≤ fgrpBlocks := by decide
  have hf := fgrp_payload_fits ends
  obtain ⟨-, a1, a2, a3⟩ := AF_fields 8#8 gc u idx
  have h1 := packed_word_bits _ (AF 8#8 gc u idx) _ hf hb 24 40 (by norm_num)
  have h2 := packed_word_bits _ (AF 8#8 gc u idx) _ hf hb 8 12 (by norm_num)
  have h3 := packed_word_bits _ (AF 8#8 gc u idx) _ hf hb 20 4 (by norm_num)
  have h4 := (packedQuery_fields _ (AF 8#8 gc u idx) _ hf hb).2
  rw [a3] at h1; rw [a1] at h2; rw [a2] at h3
  simp only [parseFgrp, fgrpQuery, h1, h2, h3, h4, unpackNat_packNat, if_true]

theorem parseFpk_encode (idx gc gends) : parseFpk (fpkQuery idx gc gends) = some (idx, gc, gends) := by
  have hb : 1 ≤ fpkBlocks := by decide
  have hf := fpk_payload_fits gends
  obtain ⟨-, a1, -, a3⟩ := AF_fields 10#8 gc 0#4 idx
  have h1 := packed_word_bits _ (AF 10#8 gc 0#4 idx) _ hf hb 24 40 (by norm_num)
  have h2 := packed_word_bits _ (AF 10#8 gc 0#4 idx) _ hf hb 8 12 (by norm_num)
  have h4 := (packedQuery_fields _ (AF 10#8 gc 0#4 idx) _ hf hb).2
  rw [a3] at h1; rw [a1] at h2
  simp only [parseFpk, fpkQuery, h1, h2, h4, unpackNat_packNat, if_true]

theorem parseFroot_encode (idx roots) : parseFroot (frootQuery idx roots) = some (idx, roots) := by
  have hb : 1 ≤ frootBlocks := by decide
  have hf := froot_payload_fits roots
  obtain ⟨-, -, -, a3⟩ := AF_fields 12#8 0#12 0#4 idx
  have h1 := packed_word_bits _ (AF 12#8 0#12 0#4 idx) _ hf hb 24 40 (by norm_num)
  have h4 := (packedQuery_fields _ (AF 12#8 0#12 0#4 idx) _ hf hb).2
  rw [a3] at h1
  simp only [parseFroot, frootQuery, h1, h4, uncatNat_catNat, if_true]

/-! ### At most one parse: a parse is the input's own fields -/

theorem parseOseed_sound {x f} (h : parseOseed x = some f) : x = oseedQuery f.1 f.2.1 f.2.2.1 f.2.2.2 := by
  unfold parseOseed at h; split at h
  · simp at h
  · dsimp only at h; split_ifs at h with hx; cases h; exact hx.symm

theorem parseOstep_sound {x f} (h : parseOstep x = some f) :
    x = ostepQuery f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2 := by
  unfold parseOstep at h; split at h
  · simp at h
  · dsimp only at h; split_ifs at h with hx; cases h; exact hx.symm

theorem parseOpk_sound {x f} (h : parseOpk x = some f) : x = opkQuery f.1 f.2.1 f.2.2 := by
  unfold parseOpk at h; split at h
  · simp at h
  · dsimp only at h; split_ifs at h with hx; cases h; exact hx.symm

theorem parseOnode_sound {x f} (h : parseOnode x = some f) :
    x = onodeQuery f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2 := by
  unfold parseOnode at h; split at h
  · simp at h
  · dsimp only at h; split_ifs at h with hx; cases h; exact hx.symm

theorem parseOdig_sound {x f} (h : parseOdig x = some f) : x = odigQuery f.1 f.2.1 f.2.2.1 f.2.2.2 := by
  unfold parseOdig at h; split at h
  · simp at h
  · dsimp only at h; split_ifs at h with hx; cases h; exact hx.symm

theorem parseFseed_sound {x f} (h : parseFseed x = some f) :
    x = fseedQuery f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2 := by
  unfold parseFseed at h; dsimp only at h; split_ifs at h with hx; cases h; exact hx.symm

theorem parseFstep_sound {x f} (h : parseFstep x = some f) :
    x = fstepQuery f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2.1 f.2.2.2.2.2 := by
  unfold parseFstep at h; dsimp only at h; split_ifs at h with hx; cases h; exact hx.symm

theorem parseFgrp_sound {x f} (h : parseFgrp x = some f) : x = fgrpQuery f.1 f.2.1 f.2.2.1 f.2.2.2 := by
  unfold parseFgrp at h; dsimp only at h; split_ifs at h with hx; cases h; exact hx.symm

theorem parseFgstep_sound {x f} (h : parseFgstep x = some f) :
    x = fgstepQuery f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2 := by
  unfold parseFgstep at h; dsimp only at h; split_ifs at h with hx; cases h; exact hx.symm

theorem parseFpk_sound {x f} (h : parseFpk x = some f) : x = fpkQuery f.1 f.2.1 f.2.2 := by
  unfold parseFpk at h; dsimp only at h; split_ifs at h with hx; cases h; exact hx.symm

theorem parseFnode_sound {x f} (h : parseFnode x = some f) :
    x = fnodeQuery f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2 := by
  unfold parseFnode at h; dsimp only at h; split_ifs at h with hx; cases h; exact hx.symm

theorem parseFroot_sound {x f} (h : parseFroot x = some f) : x = frootQuery f.1 f.2 := by
  unfold parseFroot at h; dsimp only at h; split_ifs at h with hx; cases h; exact hx.symm

theorem parseRand_sound {x f} (h : parseRand x = some f) : x = randQuery f.1 f.2 := by
  unfold parseRand at h; dsimp only at h; split_ifs at h with hx; cases h; exact hx.symm

theorem parseMdig_sound {x f} (h : parseMdig x = some f) : x = mdigQuery f.1 f.2.1 f.2.2 := by
  unfold parseMdig at h; dsimp only at h; split_ifs at h with hx; cases h; exact hx.symm

/-! ### Injectivity of every field: equal honest inputs of one class have equal fields -/

theorem oseedQuery_injective {i i' q q' c c' sk sk'}
    (h : oseedQuery i q c sk = oseedQuery i' q' c' sk') : i = i' ∧ q = q' ∧ c = c' ∧ sk = sk' := by
  have h2 := parseOseed_encode i' q' c' sk'
  rw [← h, parseOseed_encode] at h2; simpa using h2

theorem ostepQuery_injective {i i' q q' c c' p p' v v'}
    (h : ostepQuery i q c p v = ostepQuery i' q' c' p' v') :
    i = i' ∧ q = q' ∧ c = c' ∧ p = p' ∧ v = v' := by
  have h2 := parseOstep_encode i' q' c' p' v'
  rw [← h, parseOstep_encode] at h2; simpa using h2

theorem opkQuery_injective {i i' q q' ends ends'}
    (h : opkQuery i q ends = opkQuery i' q' ends') :
    (⟨i, q, ends⟩ : (i : Fin LAYERS) × BitVec 40 × (Fin (layer i).chains → BitVec 129)) = ⟨i', q', ends'⟩ := by
  have h2 := parseOpk_encode i' q' ends'
  rw [← h, parseOpk_encode] at h2; simpa using h2

/-- OPK within one layer: the key index and the chain ends are determined. -/
theorem opkQuery_injective_layer {i q q' ends ends'} (h : opkQuery i q ends = opkQuery i q' ends') :
    q = q' ∧ ends = ends' := by
  have := opkQuery_injective h
  simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at this
  exact this

theorem onodeQuery_injective {i i' e e' g g' l l' r r'}
    (h : onodeQuery i e g l r = onodeQuery i' e' g' l' r') :
    i = i' ∧ e = e' ∧ g = g' ∧ l = l' ∧ r = r' := by
  have h2 := parseOnode_encode i' e' g' l' r'
  rw [← h, parseOnode_encode] at h2; simpa using h2

theorem odigQuery_injective {i i' q q' ctr ctr' m m'}
    (h : odigQuery i q ctr m = odigQuery i' q' ctr' m') : i = i' ∧ q = q' ∧ ctr = ctr' ∧ m = m' := by
  have h2 := parseOdig_encode i' q' ctr' m'
  rw [← h, parseOdig_encode] at h2; simpa using h2

theorem fseedQuery_injective {idx idx' gc gc' u u' c c' sk sk'}
    (h : fseedQuery idx gc u c sk = fseedQuery idx' gc' u' c' sk') :
    idx = idx' ∧ gc = gc' ∧ u = u' ∧ c = c' ∧ sk = sk' := by
  have h2 := parseFseed_encode idx' gc' u' c' sk'
  rw [← h, parseFseed_encode] at h2; simpa using h2

theorem fstepQuery_injective {idx idx' gc gc' u u' c c' p p' v v'}
    (h : fstepQuery idx gc u c p v = fstepQuery idx' gc' u' c' p' v') :
    idx = idx' ∧ gc = gc' ∧ u = u' ∧ c = c' ∧ p = p' ∧ v = v' := by
  have h2 := parseFstep_encode idx' gc' u' c' p' v'
  rw [← h, parseFstep_encode] at h2; simpa using h2

theorem fgrpQuery_injective {idx idx' gc gc' u u' ends ends'}
    (h : fgrpQuery idx gc u ends = fgrpQuery idx' gc' u' ends') :
    idx = idx' ∧ gc = gc' ∧ u = u' ∧ ends = ends' := by
  have h2 := parseFgrp_encode idx' gc' u' ends'
  rw [← h, parseFgrp_encode] at h2; simpa using h2

theorem fgstepQuery_injective {idx idx' gc gc' u u' p p' v v'}
    (h : fgstepQuery idx gc u p v = fgstepQuery idx' gc' u' p' v') :
    idx = idx' ∧ gc = gc' ∧ u = u' ∧ p = p' ∧ v = v' := by
  have h2 := parseFgstep_encode idx' gc' u' p' v'
  rw [← h, parseFgstep_encode] at h2; simpa using h2

theorem fpkQuery_injective {idx idx' gc gc' gends gends'}
    (h : fpkQuery idx gc gends = fpkQuery idx' gc' gends') : idx = idx' ∧ gc = gc' ∧ gends = gends' := by
  have h2 := parseFpk_encode idx' gc' gends'
  rw [← h, parseFpk_encode] at h2; simpa using h2

theorem fnodeQuery_injective {idx idx' e e' y y' l l' r r'}
    (h : fnodeQuery idx e y l r = fnodeQuery idx' e' y' l' r') :
    idx = idx' ∧ e = e' ∧ y = y' ∧ l = l' ∧ r = r' := by
  have h2 := parseFnode_encode idx' e' y' l' r'
  rw [← h, parseFnode_encode] at h2; simpa using h2

theorem frootQuery_injective {idx idx' roots roots'}
    (h : frootQuery idx roots = frootQuery idx' roots') : idx = idx' ∧ roots = roots' := by
  have h2 := parseFroot_encode idx' roots'
  rw [← h, parseFroot_encode] at h2; simpa using h2

theorem randQuery_injective {sk sk' msg msg'} (h : randQuery sk msg = randQuery sk' msg') :
    sk = sk' ∧ msg = msg' := by
  have h2 := parseRand_encode sk' msg'
  rw [← h, parseRand_encode] at h2; simpa using h2

theorem mdigQuery_injective {c c' r r' msg msg'} (h : mdigQuery c r msg = mdigQuery c' r' msg') :
    c = c' ∧ r = r' ∧ msg = msg' := by
  have h2 := parseMdig_encode c' r' msg'
  rw [← h, parseMdig_encode] at h2; simpa using h2

/-! ### Behaviour check against the reference: vector 0 of `big/ref/vectors.json` (frozen set)

The RAND and MDIG inputs of vector 0 (`sk`, `msg`, `R`, `ctr_D = 45847`), as integers of the byte strings that
`big/ref` hashes. -/

section Vectors

set_option exponentiation.threshold 2048

example : (randQuery 98524332384809388087586858263140093282671614172711436019609522614222493452032
    39031861653098557291795795796870015724706268780210257390604114529551096679425).2.toNat =
  83371550478877020883466612224472118370476530454937946240341424487020157121230138219236361035114912959387407356763482505204806676840952763746972981489396139446737978903232525 := by
  decide
example : (mdigQuery 45847 82897221074794027706929046039629587230
    39031861653098557291795795796870015724706268780210257390604114529551096679425).2.toNat =
  245006966518037792180281299647793971418301279856096880776710327649618099417783147799330803105143797622191798286493476081441033411565326 := by
  decide

end Vectors

end ShrincsGolfCandidate.BigRung.Spec
