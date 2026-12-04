/-
INT (integration, l1/b-int): SPEC-B's programs at the frozen set are stated in SPEC-A's terms.

SPEC-B's programs (`Spec/{OneTime,Trees,Child,Forest,Keygen,Sign,Verify}`) are generic in a parameter record
`Gen` because the toy test vectors (`Spec/Vectors`) need other parameter sets. They share with SPEC-A, as the
same constants, `T128`, `T129`, `oneBlock`, `twoBlocks`, `randQuery`, `mdigQuery` (`Spec/Bits`, `Spec/Framing`),
`cnt`, `unrankTuple` (`Spec/Tuples`) and `unrankSubset` (`Spec/ChildCodec`). What remains generic in SPEC-B
(the word integers `wordAH`/`wordAF`/`wordCW`, the little-endian input constructors `seedQuery`, `stepQuery`,
`packQuery`, `nodeQuery`, `rootsQuery`, `odigQueryN`, the list codecs `decodeDigits`, `Gen.parseDigest`,
`Gen.unrankCodeword`, `encodeSig`/`decodeSig`) is TEST-ONLY generality: this file proves that at the frozen
parameter set each of them IS SPEC-A's definition (equalities, no second truth).

Contents:
1. Framing: for every one of the 12 classes the frozen programs build with SPEC-B's constructors (the 14 minus
   RAND and MDIG, which are SPEC-A's constants already), the input SPEC-B builds equals SPEC-A's constructor
   (`*_bridge`), under the range facts of SPEC 2 that the programs satisfy.
2. Layer decode: `decodeDigits (frozen.layer i) = decode (layer i)` (SPEC-A's `DECODE_i`).
3. Digest parse: `frozen.parseDigest` reads SPEC-A's `Admissible`, `digestIndex`, `digestChild`, `digestRank`.
4. Codeword unranking: `frozen.unrankCodeword ρ` is SPEC-A's `unrankCodeword ⟨ρ, _⟩` viewed as a list.
5. Signature: `encodeSig frozen` is SPEC-A's `pack`, `decodeSig frozen` accepts exactly what `unpack` accepts.
-/
import ShrincsGolfCandidate.BigRung.Spec.Correct
import ShrincsGolfCandidate.BigRung.Spec.Digest
import ShrincsGolfCandidate.BigRung.Spec.Signature
import ShrincsGolfCandidate.BigRung.Spec.Parse

namespace ShrincsGolfCandidate.BigRung.Spec

open ShrincsGolf

set_option exponentiation.threshold 1024

/-! ### 1. Framing -/

section Framing

theorem toNat_append' {n m : ℕ} (x : BitVec n) (y : BitVec m) :
    (x ++ y).toNat = y.toNat + 2 ^ m * x.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]; ring

theorem ofNat_toNat_lt {w x : ℕ} (h : x < 2 ^ w) : (BitVec.ofNat w x).toNat = x := toNat_ofNat_of_lt h

theorem lo_toNat (v : BitVec 129) : (lo v).toNat = v.toNat % 2 ^ 128 := by
  rw [toNat_eq_lo_xbit v, add_two_pow_mul_mod _ (lo v).isLt]

theorem xbit_toNat (v : BitVec 129) : (xbit v).toNat = v.toNat / 2 ^ 128 := by
  rw [toNat_eq_lo_xbit v, add_two_pow_mul_div _ (lo v).isLt]

theorem lowsNat_ofFn : ∀ (m : ℕ) (v : Fin m → BitVec 129), lowsNat (List.ofFn v) = loNat m v
  | 0, _ => rfl
  | m + 1, v => by
    rw [List.ofFn_succ, lowsNat, loNat, lo_toNat, lowsNat_ofFn m]

theorem bitsNat_ofFn : ∀ (m : ℕ) (v : Fin m → BitVec 129), bitsNat (List.ofFn v) = xNat m v
  | 0, _ => rfl
  | m + 1, v => by
    rw [List.ofFn_succ, bitsNat, xNat, xbit_toNat, bitsNat_ofFn m]

theorem packListNat_ofFn (m : ℕ) (v : Fin m → BitVec 129) : packListNat (List.ofFn v) = packNat m v := by
  rw [packListNat, packNat, lowsNat_ofFn, bitsNat_ofFn, List.length_ofFn]

theorem nodesNat_ofFn : ∀ (m : ℕ) (r : Fin m → BitVec 128), nodesNat (List.ofFn r) = catNat m r
  | 0, _ => rfl
  | m + 1, r => by rw [List.ofFn_succ, nodesNat, catNat, nodesNat_ofFn m]

theorem leQuery_eq_oneBlock {x : ℕ} {b : BitVec 512} (h : x = b.toNat) : leQuery 0 x = oneBlock b := by
  subst h; unfold leQuery oneBlock; simp

theorem leQuery_eq_packedQuery {k b x payload : ℕ} (w : BitVec 64) (hk : k = b - 1)
    (h : x = w.toNat + 2 ^ 64 * payload) : leQuery k x = packedQuery b w payload := by
  subst hk h; rfl

/-- The word `AH(tag, i, e, g)` of SPEC-B is SPEC-A's `AH`. -/
theorem wordAH_toNat (tag : ℕ) (i : Fin LAYERS) (e g : ℕ) (ht : tag < 2 ^ 8) (he : e < 2 ^ 8)
    (hg : g < 2 ^ 40) :
    wordAH tag i e g = (AH (BitVec.ofNat 8 tag) i (BitVec.ofNat 8 e) (BitVec.ofNat 40 g)).toNat := by
  have hi := i.isLt
  simp only [AH, layerByte, toNat_append', ofNat_toNat_lt ht, ofNat_toNat_lt he, ofNat_toNat_lt hg,
    BitVec.toNat_ofNat, wordAH]
  simp only [LAYERS] at hi
  rw [Nat.mod_eq_of_lt (by omega : i.val < 2 ^ 8)]
  ring

/-- The word `AF(tag, gc, u, idx)` of SPEC-B is SPEC-A's `AF`. -/
theorem wordAF_toNat (tag gc u idx : ℕ) (ht : tag < 2 ^ 8) (hgc : gc < 2 ^ 12) (hu : u < 2 ^ 4)
    (hidx : idx < 2 ^ 40) :
    wordAF tag gc u idx =
      (AF (BitVec.ofNat 8 tag) (BitVec.ofNat 12 gc) (BitVec.ofNat 4 u) (BitVec.ofNat 40 idx)).toNat := by
  simp only [AF, toNat_append', ofNat_toNat_lt ht, ofNat_toNat_lt hgc, ofNat_toNat_lt hu,
    ofNat_toNat_lt hidx, wordAF]
  ring

/-- ODIG: SPEC-B's natural-number layer version at a layer of the frozen set is SPEC-A's input. -/
theorem odig_bridge (i : Fin LAYERS) : odigQueryN i.val = odigQuery i := rfl

theorem V17_toNat (v : BitVec 129) : (V17 v).toNat = v.toNat := by
  unfold V17; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_of_lt_of_le v.isLt (by norm_num))]

theorem layer_lt (i : Fin LAYERS) : i.val < 2 ^ 8 := by have := i.isLt; simp only [LAYERS] at this; omega

/-- OSEED. -/
theorem oseed_bridge (i : Fin LAYERS) (q c : ℕ) (hq : q < 2 ^ 40) (hc : c < 2 ^ 8) (sk : SecretKey) :
    seedQuery (wordAH 1 i 0 q) c sk = oseedQuery i (BitVec.ofNat 40 q) (BitVec.ofNat 8 c) sk := by
  unfold seedQuery wordAH; apply leQuery_eq_oneBlock
  simp only [layerByte, toNat_append', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq,
    Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (layer_lt i)]
  norm_num; ring

/-- OSTEP. -/
theorem ostep_bridge (i : Fin LAYERS) (q c p : ℕ) (hq : q < 2 ^ 40) (hc : c < 2 ^ 8) (hp : p < 2 ^ 8)
    (v : BitVec 129) :
    stepQuery (wordAH 2 i 0 q) c p v =
      ostepQuery i (BitVec.ofNat 40 q) (BitVec.ofNat 8 c) (BitVec.ofNat 8 p) v := by
  unfold stepQuery wordAH wordCW; apply leQuery_eq_oneBlock
  simp only [layerByte, toNat_append', BitVec.toNat_ofNat, V17_toNat, Nat.mod_eq_of_lt hq,
    Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt (layer_lt i)]
  norm_num; ring

/-- OPK. -/
theorem opk_bridge (i : Fin LAYERS) (q : ℕ) (hq : q < 2 ^ 40) (ends : Fin (layer i).chains → BitVec 129) :
    packQuery (wordAH 3 i 0 q) (List.ofFn ends) = opkQuery i (BitVec.ofNat 40 q) ends := by
  unfold packQuery opkQuery
  apply leQuery_eq_packedQuery
  · simp only [List.length_ofFn, blocksFor, opkBlocks]
  · rw [packListNat_ofFn, wordAH_toNat 3 i 0 q (by norm_num) (by norm_num) hq]

/-- ONODE. -/
theorem onode_bridge (i : Fin LAYERS) (e g : ℕ) (he : e < 2 ^ 8) (hg : g < 2 ^ 40) (l r : BitVec 128) :
    nodeQuery (wordAH 4 i e g) l r = onodeQuery i (BitVec.ofNat 8 e) (BitVec.ofNat 40 g) l r := by
  unfold nodeQuery wordAH; apply leQuery_eq_oneBlock
  simp only [layerByte, toNat_append', BitVec.toNat_ofNat, Nat.mod_eq_of_lt he,
    Nat.mod_eq_of_lt hg, Nat.mod_eq_of_lt (layer_lt i)]
  norm_num; ring

/-- FSEED. -/
theorem fseed_bridge (idx gc g c : ℕ) (hidx : idx < 2 ^ 40) (hgc : gc < 2 ^ 12) (hg : g < 2 ^ 4)
    (hc : c < 2 ^ 8) (sk : SecretKey) :
    seedQuery (wordAF 6 gc g idx) c sk =
      fseedQuery (BitVec.ofNat 40 idx) (BitVec.ofNat 12 gc) (BitVec.ofNat 4 g) (BitVec.ofNat 8 c) sk := by
  unfold seedQuery wordAF; apply leQuery_eq_oneBlock
  simp only [toNat_append', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx, Nat.mod_eq_of_lt hgc,
    Nat.mod_eq_of_lt hg, Nat.mod_eq_of_lt hc]
  norm_num; ring

/-- FSTEP. -/
theorem fstep_bridge (idx gc g c p : ℕ) (hidx : idx < 2 ^ 40) (hgc : gc < 2 ^ 12) (hg : g < 2 ^ 4)
    (hc : c < 2 ^ 8) (hp : p < 2 ^ 8) (v : BitVec 129) :
    stepQuery (wordAF 7 gc g idx) c p v =
      fstepQuery (BitVec.ofNat 40 idx) (BitVec.ofNat 12 gc) (BitVec.ofNat 4 g) (BitVec.ofNat 8 c)
        (BitVec.ofNat 8 p) v := by
  unfold stepQuery wordAF wordCW; apply leQuery_eq_oneBlock
  simp only [toNat_append', BitVec.toNat_ofNat, V17_toNat, Nat.mod_eq_of_lt hidx,
    Nat.mod_eq_of_lt hgc, Nat.mod_eq_of_lt hg, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hp]
  norm_num; ring

/-- FGRP. -/
theorem fgrp_bridge (idx gc g : ℕ) (hidx : idx < 2 ^ 40) (hgc : gc < 2 ^ 12) (hg : g < 2 ^ 4)
    (ends : Fin child.s → BitVec 129) :
    packQuery (wordAF 8 gc g idx) (List.ofFn ends) =
      fgrpQuery (BitVec.ofNat 40 idx) (BitVec.ofNat 12 gc) (BitVec.ofNat 4 g) ends := by
  unfold packQuery fgrpQuery
  apply leQuery_eq_packedQuery
  · simp only [List.length_ofFn, blocksFor, fgrpBlocks, fpkBlocks, frootBlocks]
  · rw [packListNat_ofFn, wordAF_toNat 8 gc g idx (by norm_num) hgc hg hidx]

/-- FGSTEP (chain field 0). -/
theorem fgstep_bridge (idx gc g p : ℕ) (hidx : idx < 2 ^ 40) (hgc : gc < 2 ^ 12) (hg : g < 2 ^ 4)
    (hp : p < 2 ^ 8) (v : BitVec 129) :
    stepQuery (wordAF 9 gc g idx) 0 p v =
      fgstepQuery (BitVec.ofNat 40 idx) (BitVec.ofNat 12 gc) (BitVec.ofNat 4 g) (BitVec.ofNat 8 p) v := by
  unfold stepQuery wordAF wordCW; apply leQuery_eq_oneBlock
  simp only [toNat_append', BitVec.toNat_ofNat, V17_toNat, Nat.mod_eq_of_lt hidx,
    Nat.mod_eq_of_lt hgc, Nat.mod_eq_of_lt hg, Nat.mod_eq_of_lt hp]
  norm_num; ring

/-- FPK. -/
theorem fpk_bridge (idx gc : ℕ) (hidx : idx < 2 ^ 40) (hgc : gc < 2 ^ 12) (gends : Fin child.k → BitVec 129) :
    packQuery (wordAF 10 gc 0 idx) (List.ofFn gends) =
      fpkQuery (BitVec.ofNat 40 idx) (BitVec.ofNat 12 gc) gends := by
  unfold packQuery fpkQuery
  apply leQuery_eq_packedQuery
  · simp only [List.length_ofFn, blocksFor, fgrpBlocks, fpkBlocks, frootBlocks]
  · rw [packListNat_ofFn, wordAF_toNat 10 gc 0 idx (by norm_num) hgc (by norm_num) hidx]

/-- FNODE. -/
theorem fnode_bridge (idx e y : ℕ) (hidx : idx < 2 ^ 40) (he : e < 2 ^ 4) (hy : y < 2 ^ 12)
    (l r : BitVec 128) :
    nodeQuery (wordAF 11 y e idx) l r = fnodeQuery (BitVec.ofNat 40 idx) (BitVec.ofNat 4 e) (BitVec.ofNat 12 y) l r := by
  unfold nodeQuery wordAF; apply leQuery_eq_oneBlock
  simp only [toNat_append', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx, Nat.mod_eq_of_lt he,
    Nat.mod_eq_of_lt hy]
  norm_num; ring

/-- FROOT. -/
theorem froot_bridge (idx : ℕ) (hidx : idx < 2 ^ 40) (roots : Fin FOREST_TREES → BitVec 128) :
    rootsQuery (wordAF 12 0 0 idx) (List.ofFn roots) = frootQuery (BitVec.ofNat 40 idx) roots := by
  unfold rootsQuery frootQuery
  apply leQuery_eq_packedQuery
  · simp only [List.length_ofFn, blocksFor, fgrpBlocks, fpkBlocks, frootBlocks]
  · rw [nodesNat_ofFn, wordAF_toNat 12 0 0 idx (by norm_num) (by norm_num) (by norm_num) hidx]

end Framing

end ShrincsGolfCandidate.BigRung.Spec

namespace ShrincsGolfCandidate.BigRung.Spec

open ShrincsGolf

/-! ### 2. Layer decode -/

/-- At every layer of the frozen set SPEC-B's `decodeDigits` is SPEC-A's `DECODE_i`. -/
theorem decode_bridge (i : Fin LAYERS) (a : BitVec 256) :
    decodeDigits (frozen.layer i) a = decode (layer i) a := by
  rw [frozen_layer]
  obtain ⟨hr, hs⟩ := frozen_layer_ok i
  have hlo : (a.extractLsb' 0 64).toNat % 2 ^ 64 = lowWord a := Nat.mod_eq_of_lt (BitVec.isLt _)
  have hhi : (a.extractLsb' 64 64).toNat % 2 ^ 64 = highWord a := Nat.mod_eq_of_lt (BitVec.isLt _)
  unfold decodeDigits decode
  simp only [ofLayer, hlo, hhi, List.take_replicate, List.drop_replicate, Nat.min_eq_left hs,
    digitsOf_replicate, digitsOf_eq _ hr]
  split_ifs <;> first | rfl | tauto

/-! ### 3. Digest parse -/

/-- At the frozen set SPEC-B's digest parser returns SPEC-A's fields exactly on SPEC-A's admissible
digests. -/
theorem parseDigest_bridge (d : BitVec 256) :
    frozen.parseDigest d = if Admissible d then
      some ⟨(digestIndex d).toNat, List.ofFn (digestChild d), List.ofFn (digestRank d)⟩ else none := by
  split
  · rename_i h
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp ((frozen_parseDigest_isSome d).2 h)
    rw [hf]
    have hidx := frozen_parseDigest_idx d f hf
    unfold Gen.parseDigest at hf
    split at hf
    · simp only [Option.some.injEq] at hf
      subst hf
      simp only [Option.some.injEq, Gen.DigestFields.mk.injEq]
      refine ⟨hidx, ?_, ?_⟩
      · simp only [show frozen.kt = 4 from rfl, List.range_succ, List.range_zero, List.nil_append,
          Gen.field, frozen_childOff]
        rfl
      · simp only [show frozen.kt = 4 from rfl, List.range_succ, List.range_zero, List.nil_append,
          Gen.field,
          frozen_rankOff, BitVec.extractLsb'_toNat, frozen_rb]
        rfl
    · simp at hf
  · rename_i h
    rcases hp : frozen.parseDigest d with _ | f
    · rfl
    · exact absurd ((frozen_parseDigest_isSome d).1 (by rw [hp]; rfl)) h

/-! ### 4. Codeword unranking -/

/-- SPEC-A's group word as SPEC-B's list entry. -/
def groupWOf : Cover.GroupWord child → GroupW
  | .inl a => .revealed (List.ofFn fun i => (a.1 i : ℕ))
  | .inr b => .hidden b

/-- SPEC-B's assembly loop, for every subset rank, places revealed / hidden groups as SPEC-A's `slot`. -/
theorem go_slot : ∀ (r : Fin NSETS) (a : Fin REVEALED → List ℕ) (b : Fin child.j → ℕ),
    Gen.unrankCodeword.go frozen 7 (unrankSubset 7 2 r) [a ⟨0, by decide⟩, a ⟨1, by decide⟩]
      [b ⟨0, by decide⟩, b ⟨1, by decide⟩, b ⟨2, by decide⟩, b ⟨3, by decide⟩, b ⟨4, by decide⟩] =
      List.ofFn fun g : Fin child.k => match slot r g with
        | .inl t => GroupW.revealed (a t)
        | .inr t => GroupW.hidden (b t) := by
  intro r a b
  fin_cases r <;> rfl

theorem tupleList_of_lt {w r e x : ℕ} (h : x < cnt r w e) : tupleList w r e x = List.ofFn (unrankTuple r w e x) := by
  unfold tupleList; rw [if_pos h]

/-- **`UNRANK_CODEWORD` at the frozen set is SPEC-A's**: for every rank `ρ < |C|`, SPEC-B's list-valued
`frozen.unrankCodeword ρ` is SPEC-A's `unrankCodeword ⟨ρ, _⟩` read group by group. -/
theorem unrankCodeword_bridge (ρ : ℕ) (h : ρ < CODEWORDS) :
    frozen.unrankCodeword ρ = List.ofFn fun g => groupWOf ((unrankCodeword ⟨ρ, h⟩).1 g) := by
  set d := rankDigits ⟨ρ, h⟩ with hd
  have hd1 : (d.1 : ℕ) = ρ % frozen.nsets := rfl
  have hd2 : (d.2.1 : ℕ) = ρ / frozen.nsets % frozen.nh := rfl
  have hd3 : (d.2.2.1 : ℕ) = ρ / frozen.nsets / frozen.nh % frozen.ng := rfl
  have hd4 : (d.2.2.2 : ℕ) = ρ / frozen.nsets / frozen.nh / frozen.ng := rfl
  have h4 : (d.2.2.2 : ℕ) < frozen.ng := d.2.2.2.isLt
  let X := unrankTupleT child.s child.w child.dg d.2.2.1
  let Y := unrankTupleT child.s child.w child.dg d.2.2.2
  let Bt := unrankTupleT child.j child.w2 child.dh d.2.1
  let A : Fin REVEALED → List ℕ := fun t => List.ofFn fun i => ((pairFn X Y t).1 i : ℕ)
  let B : Fin child.j → ℕ := fun t => (Bt.1 t : ℕ)
  have hR : (List.ofFn fun g => groupWOf ((unrankCodeword ⟨ρ, h⟩).1 g)) =
      List.ofFn fun g : Fin child.k => match slot d.1 g with
        | .inl t => GroupW.revealed (A t)
        | .inr t => GroupW.hidden (B t) := by
    congr 1; funext g
    show groupWOf (assemble d.1 Bt.1 (pairFn X Y) g) = _
    unfold assemble; cases slot d.1 g <;> rfl
  rw [hR, ← go_slot]
  unfold Gen.unrankCodeword
  have hA0 : A ⟨0, by decide⟩ = tupleList child.w child.s child.dg
      (ρ / frozen.nsets / frozen.nh / frozen.ng ^ 0 % frozen.ng) := by
    rw [pow_zero, Nat.div_one, ← hd3, tupleList_of_lt d.2.2.1.isLt]; rfl
  have hA1 : A ⟨1, by decide⟩ = tupleList child.w child.s child.dg
      (ρ / frozen.nsets / frozen.nh / frozen.ng ^ 1 % frozen.ng) := by
    rw [pow_one, ← hd4, Nat.mod_eq_of_lt h4,
      tupleList_of_lt (w := child.w) (r := child.s) (e := child.dg) d.2.2.2.isLt]; rfl
  have hB : tupleList child.w2 child.j child.dh (ρ / frozen.nsets % frozen.nh) =
      [B ⟨0, by decide⟩, B ⟨1, by decide⟩, B ⟨2, by decide⟩, B ⟨3, by decide⟩, B ⟨4, by decide⟩] := by
    rw [← hd2, tupleList_of_lt d.2.1.isLt]
    simp only [List.ofFn_succ, List.ofFn_zero, B, Bt, unrankTupleT_val]
    rfl
  have hlen : (unrankSubset frozen.child.k frozen.m (ρ % frozen.nsets)).length = 2 := unrankSubset_length _ _ _
  simp only [hlen]
  rw [show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_cons, List.map_nil]
  rw [show frozen.child = child from rfl, ← hA0, ← hA1, hB, ← hd1]
  rfl

/-! ### 5. Signature layout -/

section Signature

theorem readSlots_length : ∀ (n N : ℕ), (readSlots n N).length = n
  | 0, _ => rfl
  | n + 1, N => by simp [readSlots, readSlots_length n]

theorem readSlots_getElem : ∀ (n N k : ℕ) (h : k < (readSlots n N).length),
    (readSlots n N)[k] = N / 2 ^ (128 * k) % 2 ^ 128
  | 0, _, _, h => by simp [readSlots] at h
  | n + 1, N, 0, _ => by simp [readSlots]
  | n + 1, N, k + 1, h => by
    simp only [readSlots, List.getElem_cons_succ]
    rw [readSlots_getElem n (N / 2 ^ 128) k, Nat.div_div_eq_div_mul, ← pow_add,
      show 128 + 128 * k = 128 * (k + 1) by ring]

theorem readFields_length : ∀ (ws : List ℕ) (T : ℕ), (readFields ws T).length = ws.length
  | [], _ => rfl
  | w :: ws, T => by simp [readFields, readFields_length ws]

theorem readFields_getElem : ∀ (ws : List ℕ) (T k : ℕ) (h : k < (readFields ws T).length),
    (readFields ws T)[k] = T / 2 ^ (ws.take k).sum % 2 ^ (ws[k]'(by rwa [readFields_length] at h))
  | [], _, _, h => by simp [readFields] at h
  | w :: ws, T, 0, _ => by simp [readFields]
  | w :: ws, T, k + 1, h => by
    simp only [readFields, List.getElem_cons_succ, List.take_succ_cons, List.sum_cons]
    rw [readFields_getElem ws (T / 2 ^ w) k, Nat.div_div_eq_div_mul, ← pow_add]

/-- Slots before block `j`. -/
def offS (bl : List (ℕ × ℕ)) (j : ℕ) : ℕ := ((bl.take j).map fun x => x.1 + x.2).sum
/-- Extra bits before block `j`. -/
def offB (bl : List (ℕ × ℕ)) (j : ℕ) : ℕ := ((bl.take j).map Prod.fst).sum

theorem parseBlocks_length : ∀ (bl : List (ℕ × ℕ)) (S B : List ℕ), (parseBlocks bl S B).length = bl.length
  | [], _, _ => rfl
  | _ :: bl, S, B => by simp [parseBlocks, parseBlocks_length bl]

theorem parseBlocks_getElem : ∀ (bl : List (ℕ × ℕ)) (S B : List ℕ) (j : ℕ) (hj : j < bl.length),
    (parseBlocks bl S B)[j]'(by rwa [parseBlocks_length]) =
      (List.zipWith mkVal ((S.drop (offS bl j)).take bl[j].1) ((B.drop (offB bl j)).take bl[j].1),
        (((S.drop (offS bl j)).drop bl[j].1).take bl[j].2).map (BitVec.ofNat 128))
  | [], _, _, _, hj => by simp at hj
  | (nv, np) :: bl, S, B, 0, _ => by simp [parseBlocks, offS, offB]
  | (nv, np) :: bl, S, B, j + 1, hj => by
    simp only [parseBlocks, List.getElem_cons_succ]
    rw [parseBlocks_getElem bl _ _ j (by simpa using hj)]
    simp only [offS, offB, List.take_succ_cons, List.map_cons, List.sum_cons, List.drop_drop]

theorem mod_pow_div_mod (T o w K : ℕ) (h : o + w ≤ K) : T % 2 ^ K / 2 ^ o % 2 ^ w = T / 2 ^ o % 2 ^ w := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show o + w + r = o + (w + r) by ring, pow_add, Nat.mod_mul_right_div_self, pow_add,
    Nat.mod_mul_right_mod]

/-- SPEC-B's `mkVal` of a slot and an extra bit is SPEC-A's `mk129`. -/
theorem mkVal_eq (a : ℕ) (ha : a < 2 ^ 128) (x : Bool) : mkVal a x.toNat = mk129 (BitVec.ofNat 128 a) x := by
  apply BitVec.eq_of_toNat_eq
  rw [mkVal, mk129, toNat_append', BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    BitVec.toNat_ofBool]
  have : x.toNat < 2 := Bool.toNat_lt x
  rw [Nat.mod_eq_of_lt (by omega)]

/-- SPEC-A's signature content, read with SPEC-A's accessors, as SPEC-B's `SigParts`. -/
def partsOf (s : SigFlat) : SigParts where
  R := randomizer s
  dctr := digestCounter s
  ctrs := List.ofFn (layerCounter s)
  fparts := List.ofFn fun t => (List.ofFn (forestValue s t), List.ofFn (forestPath s t))
  lparts := List.ofFn fun i => (List.ofFn (layerValue s i), List.ofFn (layerPath s i))

theorem frozen_fieldWidths :
    frozen.fieldWidths = 25 :: [23, 23, 23, 23] ++ List.replicate 137 1 := by decide

theorem frozen_sig_numbers : frozen.nslots = 205 ∧ frozen.tailBits = 254 ∧ frozen.d = 4 ∧ frozen.kt = 4 ∧
    frozen.nsig = 11 ∧ frozen.a = 7 := by
  refine ⟨frozen_layout.1.trans slots_eq, frozen_layout.2.1.trans tail_bits_eq, rfl, rfl, by decide, rfl⟩

theorem getSlot_unpack (N k : ℕ) (hk : k < SLOTS) (T : BitVec TAIL_BITS) :
    getSlot ⟨uncatNat SLOTS N, T⟩ k = BitVec.ofNat 128 (N / 2 ^ (128 * k) % 2 ^ 128) := by
  simp [getSlot, hk, uncatNat]

theorem getLsbD_tail (T j : ℕ) (hj : j < TAIL_BITS) :
    (BitVec.ofNat TAIL_BITS T).getLsbD j = T.testBit j := by
  rw [BitVec.getLsbD_ofNat]; simp [hj]

theorem toNat_testBit' (T j : ℕ) : (T.testBit j).toNat = T / 2 ^ j % 2 := Nat.toNat_testBit T j


/-- The widths of SPEC-B's tail fields at the frozen set. -/
abbrev Wf : List ℕ := 25 :: ([23, 23, 23, 23] ++ List.replicate 137 1)

theorem Wf_take_sum (m : ℕ) (hm : m ≤ 137) : (Wf.take (5 + m)).sum = 117 + m := by
  rw [show 5 + m = (m + 4) + 1 by ring, List.take_succ_cons, List.sum_cons, List.take_append,
    List.take_replicate]
  simp only [List.length_cons, List.length_nil]
  rw [show m + 4 - 4 = m by omega, Nat.min_eq_left hm, List.take_of_length_le (by simp)]
  simp only [List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil, smul_eq_mul]
  omega

theorem Wf_get (m : ℕ) (hm : m < 137) : Wf[5 + m]'(by simp; omega) = 1 := by
  have h1 : Wf = [25, 23, 23, 23, 23] ++ List.replicate 137 1 := rfl
  simp only [h1, List.getElem_append, List.getElem_replicate]
  split
  · rename_i h; simp at h
  · simp

theorem readSlots_getElem' (n N k : ℕ) (h : k < n) :
    (readSlots n N)[k]'(by rwa [readSlots_length]) = N / 2 ^ (128 * k) % 2 ^ 128 :=
  readSlots_getElem n N k _

theorem tailBit (T m : ℕ) (hm : m < 137) :
    (readFields Wf T)[5 + m]'(by rw [readFields_length]; simp; omega) = T / 2 ^ (117 + m) % 2 := by
  rw [readFields_getElem, Wf_take_sum m hm.le, Wf_get m hm, pow_one]

theorem tailBit' (T m k : ℕ) (hm : m < 137) (hk : k = 5 + m) (h : k < (readFields Wf T).length) :
    (readFields Wf T)[k] = T / 2 ^ (117 + m) % 2 := by
  subst hk; exact tailBit T m hm

theorem value_bridge (N T k j : ℕ) (hk : k < SLOTS) (hj : j < TAIL_BITS) :
    mkVal (N / 2 ^ (128 * k) % 2 ^ 128) (T / 2 ^ j % 2) =
      mk129 (getSlot ⟨uncatNat SLOTS N, BitVec.ofNat TAIL_BITS T⟩ k)
        ((BitVec.ofNat TAIL_BITS T).getLsbD j) := by
  rw [getSlot_unpack N k hk, getLsbD_tail T j hj, ← mkVal_eq _ (Nat.mod_lt _ (by norm_num)), toNat_testBit']

theorem Wf_length : Wf.length = 142 := by simp [Wf]

theorem readFields_Wf_length (T : ℕ) : (readFields Wf T).length = 142 := by
  rw [readFields_length, Wf_length]

theorem readSlots_205_length (N : ℕ) : (readSlots 205 N).length = 205 := readSlots_length _ _

theorem ctr_field (T i : ℕ) (hi : i < 4) :
    (readFields Wf T)[1 + i]'(by rw [readFields_Wf_length]; omega) = T / 2 ^ (25 + 23 * i) % 2 ^ 23 := by
  have h1 : (Wf.take (1 + i)).sum = 25 + 23 * i := by interval_cases i <;> simp [Wf]
  have h2 : Wf[1 + i]'(by rw [Wf_length]; omega) = 23 := by interval_cases i <;> simp [Wf]
  rw [readFields_getElem]
  simp only [h1, h2]

theorem layerCounter_unpack (N T : ℕ) (i : Fin LAYERS) :
    layerCounter ⟨uncatNat SLOTS N, BitVec.ofNat TAIL_BITS T⟩ i = T / 2 ^ (25 + 23 * i.val) % 2 ^ 23 := by
  have hoff : layerCounterOffset i = 25 + 23 * i.val ∧ (layer i).counterBits = 23 := by
    revert i; decide
  rw [layerCounter, bitField_eq, BitVec.toNat_ofNat, hoff.1, hoff.2, mod_pow_div_mod]
  have := i.isLt; rw [tail_bits_eq]; simp only [LAYERS] at this; omega

theorem offS_replicate (n x y t : ℕ) (ht : t ≤ n) : offS (List.replicate n (x, y)) t = t * (x + y) := by
  simp [offS, List.take_replicate, Nat.min_eq_left ht]

theorem offB_replicate (n x y t : ℕ) (ht : t ≤ n) : offB (List.replicate n (x, y)) t = t * x := by
  simp [offB, List.take_replicate, Nat.min_eq_left ht]

theorem forest_value_entry (N t u : ℕ) (ht : t < 4) (hu : u < 11) :
    mkVal (N / 2 ^ (128 * (1 + (t * (11 + 7) + u))) % 2 ^ 128)
        (N / 2 ^ (128 * 205) / 2 ^ (117 + (t * 11 + u)) % 2) =
      forestValue ⟨uncatNat SLOTS N, BitVec.ofNat TAIL_BITS (N / 2 ^ (128 * 205))⟩ ⟨t, ht⟩ ⟨u, hu⟩ := by
  rw [forestValue, value_bridge N _ _ _ (by rw [slots_eq]; omega) (by rw [tail_bits_eq]; omega)]
  · congr 2
    · simp only [forestValueSlot, CHILD_VALUES, REVEALED, child, FOREST_HEIGHT]; ring
    · simp only [forestExtraBit, FOREST_EXTRA_BIT, CHILD_VALUES, REVEALED, child, DIGEST_COUNTER_BITS]
      rw [show (∑ i : Fin LAYERS, (layer i).counterBits) = 92 by decide]; ring

theorem forest_path_entry (N t e : ℕ) (ht : t < 4) (he : e < 7) (X : BitVec TAIL_BITS) :
    BitVec.ofNat 128 (N / 2 ^ (128 * (1 + (t * (11 + 7) + 11 + e))) % 2 ^ 128) =
      forestPath ⟨uncatNat SLOTS N, X⟩ ⟨t, ht⟩ ⟨e, he⟩ := by
  have hslot : forestPathSlot t e = 1 + (t * (11 + 7) + 11 + e) := by
    simp only [forestPathSlot, CHILD_VALUES, REVEALED, child, FOREST_HEIGHT]; ring_nf
  have hk : forestPathSlot t e < SLOTS := by rw [slots_eq, hslot]; omega
  simp only [forestPath]
  rw [getSlot_unpack N _ hk, hslot]

theorem layer_fit : ∀ i : Fin LAYERS, layerBase i + (layer i).chains + (layer i).height ≤ 205 := by decide

theorem layerBase_val : ∀ i : Fin LAYERS, layerBase i = 73 + 33 * i.val := by decide

theorem layerExtraBit_val : ∀ i : Fin LAYERS,
    LAYER_EXTRA_BIT + (∑ j : Fin LAYERS, if j.val < i.val then (layer j).chains else 0) = 161 + 23 * i.val := by
  decide

theorem layer_chains_le : ∀ i : Fin LAYERS, (layer i).chains ≤ 24 ∧ (layer i).height ≤ 10 := by decide

theorem layer_value_entry (N i c : ℕ) (hi : i < 4) (hc : c < (layer ⟨i, hi⟩).chains) :
    mkVal (N / 2 ^ (128 * (1 + (72 + (i * 33 + c)))) % 2 ^ 128)
        (N / 2 ^ (128 * 205) / 2 ^ (117 + (44 + (i * 23 + c))) % 2) =
      layerValue ⟨uncatNat SLOTS N, BitVec.ofNat TAIL_BITS (N / 2 ^ (128 * 205))⟩ ⟨i, hi⟩ ⟨c, hc⟩ := by
  have hb := layerBase_val ⟨i, hi⟩
  have hx := layerExtraBit_val ⟨i, hi⟩
  have hl := (layer_chains_le ⟨i, hi⟩).1
  have hf := layer_fit ⟨i, hi⟩
  simp only at hb hx hf
  have hs : layerValueSlot ⟨i, hi⟩ c = 1 + (72 + (i * 33 + c)) := by
    simp only [layerValueSlot, hb]; ring
  have he : layerExtraBit ⟨i, hi⟩ c = 117 + (44 + (i * 23 + c)) := by
    simp only [layerExtraBit, hx]; ring
  simp only [layerValue]
  rw [value_bridge N _ _ _ (by rw [slots_eq]; omega) (by rw [tail_bits_eq]; omega), hs, he]

theorem layer_path_entry (N i e : ℕ) (hi : i < 4) (he : e < (layer ⟨i, hi⟩).height) (X : BitVec TAIL_BITS) :
    BitVec.ofNat 128 (N / 2 ^ (128 * (1 + (72 + (i * 33 + (layer ⟨i, hi⟩).chains + e)))) % 2 ^ 128) =
      layerPath ⟨uncatNat SLOTS N, X⟩ ⟨i, hi⟩ ⟨e, he⟩ := by
  have hb := layerBase_val ⟨i, hi⟩
  have hf := layer_fit ⟨i, hi⟩
  simp only at hb hf
  have hs : layerPathSlot ⟨i, hi⟩ e = 1 + (72 + (i * 33 + (layer ⟨i, hi⟩).chains + e)) := by
    simp only [layerPathSlot, hb]; ring
  simp only [layerPath]
  rw [getSlot_unpack N _ (by rw [slots_eq, hs]; omega), hs]

theorem frozen_blocks : frozen.layers.map (fun L => (L.l, L.h)) = [(23, 10), (23, 10), (23, 10), (24, 9)] := by
  decide

theorem lfacts (i : ℕ) (hi : i < 4) :
    ([(23, 10), (23, 10), (23, 10), (24, 9)] : List (ℕ × ℕ))[i]'(by simpa using hi) =
        ((layer ⟨i, hi⟩).chains, (layer ⟨i, hi⟩).height) ∧
      offS [(23, 10), (23, 10), (23, 10), (24, 9)] i = i * 33 ∧
      offB [(23, 10), (23, 10), (23, 10), (24, 9)] i = i * 23 ∧
      i * 23 + (layer ⟨i, hi⟩).chains ≤ 93 := by
  interval_cases i <;> decide +revert

theorem decodeSig_parts (N : ℕ) :
    ({ R := BitVec.ofNat 128 ((readSlots 205 N).headD 0)
       dctr := (readFields Wf (N / 2 ^ (128 * 205))).headD 0
       ctrs := ((readFields Wf (N / 2 ^ (128 * 205))).drop 1).take 4
       fparts := parseBlocks (List.replicate 4 (11, 7)) ((readSlots 205 N).drop 1)
         ((readFields Wf (N / 2 ^ (128 * 205))).drop (1 + 4))
       lparts := parseBlocks (frozen.layers.map fun L => (L.l, L.h))
         (((readSlots 205 N).drop 1).drop (4 * (11 + 7)))
         (((readFields Wf (N / 2 ^ (128 * 205))).drop (1 + 4)).drop (4 * 11)) } : SigParts) =
      partsOf ⟨uncatNat SLOTS N, BitVec.ofNat TAIL_BITS (N / 2 ^ (128 * SLOTS))⟩ := by
  have hTS : N / 2 ^ (128 * SLOTS) = N / 2 ^ (128 * 205) := by rw [slots_eq]
  rw [hTS]
  simp only [partsOf, SigParts.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [randomizer, randSlot, getSlot_unpack N 0 (by rw [slots_eq]; omega)]
    rw [show (205 : ℕ) = 204 + 1 from rfl, readSlots, List.headD_cons, mul_zero, pow_zero, Nat.div_one]
  · simp only [digestCounter, bitField_eq, BitVec.toNat_ofNat]
    rw [mod_pow_div_mod _ _ _ _ (by rw [tail_bits_eq]; decide)]
    simp [readFields, DIGEST_COUNTER_BITS]
  · apply List.ext_getElem
    · simp [readFields_Wf_length, LAYERS]
    · intro i h1 h2
      have hi : i < 4 := by simpa [LAYERS] using h2
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
      rw [ctr_field _ i hi, layerCounter_unpack]
  · apply List.ext_getElem
    · simp [parseBlocks_length, FOREST_TREES]
    · intro t h1 h2
      have ht : t < 4 := by rw [List.length_ofFn] at h2; exact h2
      rw [parseBlocks_getElem _ _ _ t (by simpa using ht)]
      simp only [List.getElem_ofFn, List.getElem_replicate, offS_replicate 4 11 7 t ht.le,
        offB_replicate 4 11 7 t ht.le]
      refine Prod.ext ?_ ?_
      · apply List.ext_getElem
        · simp only [List.length_zipWith, List.length_take, List.length_drop, readSlots_205_length,
            readFields_Wf_length, List.length_ofFn, child_values_eq.1]
          omega
        · intro u hu1 hu2
          have hu : u < 11 := by simp only [List.length_ofFn, child_values_eq.1] at hu2; exact hu2
          simp only [List.getElem_zipWith, List.getElem_take, List.getElem_drop, List.getElem_ofFn,
            readSlots_getElem]
          rw [tailBit' _ (t * 11 + u) _ (by omega) (by ring)]
          convert forest_value_entry N t u ht hu using 4
      · apply List.ext_getElem
        · dsimp only
          rw [List.length_ofFn]
          simp only [List.length_map, List.length_take, List.length_drop, readSlots_205_length, FOREST_HEIGHT]
          omega
        · intro e he1 he2
          have he : e < 7 := by simp only [List.length_ofFn] at he2; exact he2
          simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_ofFn,
            readSlots_getElem]
          convert forest_path_entry N t e ht he _ using 4
          ring
  · rw [frozen_blocks]
    apply List.ext_getElem
    · simp only [parseBlocks_length, List.length_ofFn]; rfl
    · intro i h1 h2
      have hi : i < 4 := by simp only [List.length_ofFn] at h2; exact h2
      obtain ⟨hbl, hoS, hoB, hfit⟩ := lfacts i hi
      have hf := layer_fit ⟨i, hi⟩
      have hb := layerBase_val ⟨i, hi⟩
      simp only at hb hf
      rw [parseBlocks_getElem _ _ _ i (by simpa using hi)]
      simp only [List.getElem_ofFn, hoS, hoB, hbl]
      refine Prod.ext ?_ ?_
      · apply List.ext_getElem
        · dsimp only
          rw [List.length_ofFn]
          simp only [List.length_zipWith, List.length_take, List.length_drop, readSlots_205_length,
            readFields_Wf_length]
          omega
        · intro c hc1 hc2
          have hc : c < (layer ⟨i, hi⟩).chains := by dsimp only at hc2; rw [List.length_ofFn] at hc2; exact hc2
          simp only [List.getElem_zipWith, List.getElem_take, List.getElem_drop, List.getElem_ofFn,
            readSlots_getElem]
          rw [tailBit' _ (44 + (i * 23 + c)) _ (by omega) (by ring)]
          convert layer_value_entry N i c hi hc using 4
      · apply List.ext_getElem
        · dsimp only
          rw [List.length_ofFn]
          simp only [List.length_map, List.length_take, List.length_drop, readSlots_205_length]
          omega
        · intro e he1 he2
          have he : e < (layer ⟨i, hi⟩).height := by dsimp only at he2; rw [List.length_ofFn] at he2; exact he2
          simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_ofFn,
            readSlots_getElem]
          convert layer_path_entry N i e hi he _ using 4
          ring

/-- **`decodeSig` at the frozen set is SPEC-A's `unpack` followed by SPEC-A's accessors.** In particular it
rejects exactly the byte strings `unpack` rejects (a set padding bit), and every slot / tail field SPEC-B's
verifier reads is the one SPEC-A's accessor reads. -/
theorem decodeSig_bridge (b : Bytes frozen.S) : decodeSig frozen b = (unpack b).map partsOf := by
  obtain ⟨hn, ht, hd, hk, hs, ha⟩ := frozen_sig_numbers
  set N := b.toNat with hN
  set T := N / 2 ^ (128 * 205) with hT
  have hc : N / 2 ^ (128 * SLOTS + TAIL_BITS) = T / 2 ^ 254 := by
    rw [hT, Nat.div_div_eq_div_mul, ← pow_add]; rfl
  unfold decodeSig unpack
  simp only [hn, ht, hd, hk, hs, ha, frozen_fieldWidths, ← hN, ← hT]
  by_cases h0 : T / 2 ^ 254 = 0
  · rw [if_neg (by simpa using h0)]
    split
    · rw [Option.map_some, Option.some.injEq]; exact decodeSig_parts N
    · rename_i h; exact absurd (hc.trans h0) h
  · rw [if_pos (by simpa using h0)]
    split
    · rename_i h; exact absurd (hc.symm.trans h) h0
    · rfl

/-- **`encodeSig` at the frozen set is SPEC-A's `pack`**: every signature the frozen signer writes is `pack s`
for the SPEC-A content `s` that `unpack` reads back and whose accessors give the signer's parts. -/
theorem encodeSig_bridge (p : SigParts) (hp : SigWellFormed frozen p) :
    ∃ s : SigFlat, encodeSig frozen p = pack s ∧ unpack (encodeSig frozen p) = some s ∧ partsOf s = p := by
  have h := roundTrip frozen (by decide) p hp
  rw [decodeSig_bridge] at h
  rcases hu : unpack (encodeSig frozen p) with _ | s
  · rw [hu] at h; simp at h
  · rw [hu] at h
    simp only [Option.map_some, Option.some.injEq] at h
    exact ⟨s, (pack_of_unpack hu).symm, rfl, h⟩

end Signature

end ShrincsGolfCandidate.BigRung.Spec

#print axioms ShrincsGolfCandidate.BigRung.Spec.oseed_bridge
#print axioms ShrincsGolfCandidate.BigRung.Spec.ostep_bridge
#print axioms ShrincsGolfCandidate.BigRung.Spec.opk_bridge
#print axioms ShrincsGolfCandidate.BigRung.Spec.onode_bridge
#print axioms ShrincsGolfCandidate.BigRung.Spec.odig_bridge
#print axioms ShrincsGolfCandidate.BigRung.Spec.fseed_bridge
#print axioms ShrincsGolfCandidate.BigRung.Spec.fstep_bridge
#print axioms ShrincsGolfCandidate.BigRung.Spec.fgrp_bridge
#print axioms ShrincsGolfCandidate.BigRung.Spec.fgstep_bridge
#print axioms ShrincsGolfCandidate.BigRung.Spec.fpk_bridge
#print axioms ShrincsGolfCandidate.BigRung.Spec.fnode_bridge
#print axioms ShrincsGolfCandidate.BigRung.Spec.froot_bridge
#print axioms ShrincsGolfCandidate.BigRung.Spec.decode_bridge
#print axioms ShrincsGolfCandidate.BigRung.Spec.parseDigest_bridge
#print axioms ShrincsGolfCandidate.BigRung.Spec.unrankCodeword_bridge
#print axioms ShrincsGolfCandidate.BigRung.Spec.decodeSig_bridge
#print axioms ShrincsGolfCandidate.BigRung.Spec.encodeSig_bridge
