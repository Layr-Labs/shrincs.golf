import ShrincsGolfCandidate.Bgs4.Codebook

/-!
# Gate carry (`S = 2,880 B`): the low `16` bits of `auth[3][8]` ride in the `H_msg` gate

`gate40` is the 42-bit gate `gate_lo27 + 2^27 * gate_hi15` (answer bits `a[0..27)` and `a[113..128)`; the name is
kept from the 40-bit form). `T_GATE = 54,398,976 < 2^26`, so the fixed test `gate40 a < T_GATE` already forces the top
`16` gate bits `gateC16 a = gate40 a / 2^26` (answer bits `a[26]` and `a[113..128)`) to be zero.

* The signer instead requires `gateC16 a = t` for the key-dependent target `t` of the position (the low `16` bits of
  `auth[3][8]`, the top tree's level-`8` sibling node): it decodes `decodeHMsg (gateXor t a)`.
* `gateXor t` flips exactly those `16` bits by `t`. It is an involution and fixes every other digest field
  (`pos`, `uIdx`, `leaves`, both rank words), so it maps the key-dependent accept set bijectively onto the
  fixed one (`decodeHMsg_gateXor`).
* The verifier reads `t := gateC16 a` from the digest (`decodeHMsgLo a = decodeHMsg (gateXor (gateC16 a) a)`:
  only `gate40 a mod 2^26 < T_GATE` is tested) and splices `t` into the low `16` bits of `auth[3][8]`.
-/

namespace ShrincsGolfCandidate.Bgs4.Codebook

open ShrincsGolf ShrincsGolfCandidate.Bgs4

/-- The `16` gate-carry bits of an `H_msg` answer: `gate40 a / 2^26` (bits `26..41` of the 42-bit gate). -/
def gateC16 (a : BitVec 256) : Nat := gate40 a / 2 ^ 26

/-- Bit `i` of the gate mask for target `t`: `t`'s bit `0` at `26`, bits `1..15` at `113..127`. -/
def gateMaskBit (t i : Nat) : Bool :=
  if 26 ≤ i ∧ i < 27 then t.testBit (i - 26)
  else if 113 ≤ i ∧ i < 128 then t.testBit (i - 112)
  else false

@[irreducible] def gateMask (t : Nat) : BitVec 256 := bitVecOfFn 256 (gateMaskBit t)

/-- Relabel the `16` gate-carry bits by `t` (an involution fixing every other digest field). -/
def gateXor (t : Nat) (a : BitVec 256) : BitVec 256 := a ^^^ gateMask t

/-- Verifier-side `H_msg` decode: the gate-carry bits are read, not tested. -/
def decodeHMsgLo (a : BitVec 256) : Option GoodDigest := decodeHMsg (gateXor (gateC16 a) a)

theorem gateXor_gateXor (t : Nat) (a : BitVec 256) : gateXor t (gateXor t a) = a := by
  unfold gateXor; rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem getLsbD_gateXor (t : Nat) (a : BitVec 256) (i : Nat) (hi : i < 256) :
    (gateXor t a).getLsbD i = (a.getLsbD i ^^ gateMaskBit t i) := by
  unfold gateXor gateMask; rw [BitVec.getLsbD_xor, getLsbD_bitVecOfFn 256 _ i hi]

/-- `gateXor` leaves every bit field outside the gate-carry bits unchanged. -/
theorem extractLsb'_gateXor (t s n : Nat) (a : BitVec 256) (hsn : s + n ≤ 256)
    (hdis : ∀ i, s ≤ i → i < s + n → gateMaskBit t i = false) :
    (gateXor t a).extractLsb' s n = a.extractLsb' s n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [hi, decide_true, Bool.true_and]
  rw [getLsbD_gateXor t a (s + i) (by omega), hdis (s + i) (by omega) (by omega), Bool.xor_false]

private theorem gateMaskBit_off (t i : Nat) (h : i < 26 ∨ (27 ≤ i ∧ i < 113) ∨ 128 ≤ i) :
    gateMaskBit t i = false := by
  unfold gateMaskBit; split_ifs <;> first | rfl | omega

theorem hMsgW2_gateXor (t : Nat) (a : BitVec 256) : hMsgW2 (gateXor t a) = hMsgW2 a :=
  extractLsb'_gateXor t 128 64 a (by omega) (fun i h1 _ => gateMaskBit_off t i (by omega))

theorem hMsgW3_gateXor (t : Nat) (a : BitVec 256) : hMsgW3 (gateXor t a) = hMsgW3 a :=
  extractLsb'_gateXor t 192 64 a (by omega) (fun i h1 _ => gateMaskBit_off t i (by omega))

theorem extractPos_gateXor (t : Nat) (a : BitVec 256) : extractPos (gateXor t a) = extractPos a :=
  extractLsb'_gateXor t 27 37 a (by omega) (fun i h1 h2 => gateMaskBit_off t i (by omega))

theorem extractUIdx_gateXor (t : Nat) (a : BitVec 256) : extractUIdx (gateXor t a) = extractUIdx a := by
  apply Fin.ext
  show (BitVec.extractLsb' 109 4 (gateXor t a)).toNat = (BitVec.extractLsb' 109 4 a).toNat
  rw [extractLsb'_gateXor t 109 4 a (by omega) (fun i h1 h2 => gateMaskBit_off t i (by omega))]

theorem extractLeaf_gateXor (t : Nat) (a : BitVec 256) : extractLeaf (gateXor t a) = extractLeaf a := by
  funext s
  have hs := s.isLt; unfold BGS_R at hs
  apply Fin.ext
  show (BitVec.extractLsb' (64 + 5 * s.val) 5 (gateXor t a)).toNat = (BitVec.extractLsb' (64 + 5 * s.val) 5 a).toNat
  rw [extractLsb'_gateXor t (64 + 5 * s.val) 5 a (by omega) (fun i h1 h2 => gateMaskBit_off t i (by omega))]

theorem extractRank_gateXor (t : Nat) (a : BitVec 256) : extractRank (gateXor t a) = extractRank a := by
  funext s; unfold extractRank
  split_ifs
  · apply Fin.ext; simp only [hMsgW2_gateXor]
  · apply Fin.ext; simp only [hMsgW3_gateXor]

/-- Bit `j` of `gateC16 x`: answer bit `26 + j` (`j < 1`) or `112 + j` (`1 ≤ j < 16`). -/
theorem testBit_gateC16 (x : BitVec 256) (j : Nat) :
    (gateC16 x).testBit j = (decide (j < 16) && x.getLsbD (if j < 1 then 26 + j else 112 + j)) := by
  unfold gateC16 gate40 extractGateHi
  rw [Nat.testBit_div_two_pow, Nat.add_comm (x.extractLsb' 0 27).toNat,
    Nat.testBit_two_pow_mul_add _ (BitVec.isLt _)]
  by_cases hj3 : j < 1
  · rw [if_pos (by omega), BitVec.testBit_toNat, BitVec.getLsbD_extractLsb', if_pos hj3]
    simp only [show j + 26 < 27 by omega, show j < 16 by omega, decide_true, Bool.true_and]
    rw [Nat.zero_add, Nat.add_comm]
  · rw [if_neg (by omega), BitVec.testBit_toNat, BitVec.getLsbD_extractLsb', if_neg hj3]
    by_cases hj : j < 16
    · simp only [show j + 26 - 27 < 15 by omega, hj, decide_true, Bool.true_and]
      congr 1; omega
    · simp only [show ¬ (j + 26 - 27 < 15) by omega, hj, decide_false, Bool.false_and]

theorem gateC16_lt (x : BitVec 256) : gateC16 x < 2 ^ 16 := by
  unfold gateC16 gate40 extractGateHi
  have h1 := (x.extractLsb' 0 27).isLt
  have h2 := (x.extractLsb' 113 15).isLt
  apply Nat.div_lt_of_lt_mul
  calc (x.extractLsb' 0 27).toNat + 2 ^ 27 * (x.extractLsb' 113 15).toNat
      < 2 ^ 27 + 2 ^ 27 * (x.extractLsb' 113 15).toNat := by omega
    _ = 2 ^ 27 * ((x.extractLsb' 113 15).toNat + 1) := by ring
    _ ≤ 2 ^ 27 * 2 ^ 15 := Nat.mul_le_mul_left _ h2
    _ = 2 ^ 26 * 2 ^ 16 := by norm_num

/-- `gateXor t` xors `t mod 2^16` into the gate-carry bits. -/
theorem gateC16_gateXor (t : Nat) (a : BitVec 256) : gateC16 (gateXor t a) = gateC16 a ^^^ (t % 2 ^ 16) := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_gateC16, Nat.testBit_xor, testBit_gateC16, Nat.testBit_mod_two_pow]
  by_cases hj : j < 16
  · simp only [hj, decide_true, Bool.true_and]
    rw [getLsbD_gateXor t a _ (by split_ifs <;> omega)]
    congr 1
    unfold gateMaskBit
    by_cases hj3 : j < 1
    · have e : 26 + j - 26 = j := by omega
      simp only [hj3, ↓reduceIte, show 26 ≤ 26 + j ∧ 26 + j < 27 by omega, e, and_self]
    · have e : 112 + j - 112 = j := by omega
      simp only [hj3, ↓reduceIte, show ¬ (26 ≤ 112 + j ∧ 112 + j < 27) by omega,
        show 113 ≤ 112 + j ∧ 112 + j < 128 by omega, e, and_self]
  · simp only [hj, decide_false, Bool.false_and, Bool.xor_false]

/-- The low `26` gate bits are untouched by `gateXor`. -/
theorem gate40_mod_gateXor (t : Nat) (a : BitVec 256) :
    gate40 (gateXor t a) % 2 ^ 26 = gate40 a % 2 ^ 26 := by
  have key : ∀ x : BitVec 256, gate40 x % 2 ^ 26 = (x.extractLsb' 0 26).toNat := by
    intro x
    unfold gate40
    rw [show (2 : Nat) ^ 27 = 2 ^ 26 * 2 by norm_num, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    exact Nat.mod_mod_of_dvd _ (by norm_num : 2 ^ 26 ∣ 2 ^ 27)
  rw [key, key, extractLsb'_gateXor t 0 26 a (by omega) (fun i _ h2 => gateMaskBit_off t i (by omega))]

theorem gate40_lt_iff (x : BitVec 256) :
    gate40 x < T_GATE ↔ gateC16 x = 0 ∧ gate40 x % 2 ^ 26 < T_GATE := by
  have hd := Nat.div_add_mod (gate40 x) (2 ^ 26)
  unfold gateC16; unfold T_GATE at *
  constructor
  · intro h; refine ⟨?_, by omega⟩
    exact Nat.div_eq_of_lt (by omega)
  · rintro ⟨h0, h1⟩; rw [h0] at hd; omega

/-- `decodeHMsg` reads only the gate test, both rank words, `pos`, `uIdx` and the leaves. -/
theorem decodeHMsg_congr {x y : BitVec 256} (hg : gate40 x < T_GATE ↔ gate40 y < T_GATE)
    (h2 : hMsgW2 x = hMsgW2 y) (h3 : hMsgW3 x = hMsgW3 y) (hp : extractPos x = extractPos y)
    (hu : extractUIdx x = extractUIdx y) (hl : extractLeaf x = extractLeaf y)
    (hr : extractRank x = extractRank y) : decodeHMsg x = decodeHMsg y := by
  unfold decodeHMsg
  by_cases hc : gate40 y < T_GATE ∧ (hMsgW2 y).toNat < BGS_LIM5 ∧ (hMsgW3 y).toNat < BGS_LIM4 ∧
      (extractPos y).toNat < POS_LIMIT
  · have hc' : gate40 x < T_GATE ∧ (hMsgW2 x).toNat < BGS_LIM5 ∧ (hMsgW3 x).toNat < BGS_LIM4 ∧
        (extractPos x).toNat < POS_LIMIT := by rw [hg, h2, h3, hp]; exact hc
    rw [dif_pos hc', dif_pos hc]
    exact congrArg some (GoodDigest.ext' hp hu hl hr)
  · have hc' : ¬ (gate40 x < T_GATE ∧ (hMsgW2 x).toNat < BGS_LIM5 ∧ (hMsgW3 x).toNat < BGS_LIM4 ∧
        (extractPos x).toNat < POS_LIMIT) := by rw [hg, h2, h3, hp]; exact hc
    rw [dif_neg hc', dif_neg hc]

private theorem nat_eq_of_xor_eq_zero {a b : Nat} (h : a ^^^ b = 0) : a = b := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun n => n.testBit i) h
  simp only [Nat.testBit_xor, Nat.zero_testBit] at this
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

/-- Signer acceptance in terms of the verifier decode: target `t` accepts iff the carried bits equal `t`. -/
theorem decodeHMsg_gateXor (t : Nat) (a : BitVec 256) :
    decodeHMsg (gateXor t a) = if gateC16 a = t % 2 ^ 16 then decodeHMsgLo a else none := by
  unfold decodeHMsgLo
  have hlt := gateC16_lt a
  by_cases ht : gateC16 a = t % 2 ^ 16
  · rw [if_pos ht]
    apply decodeHMsg_congr _ (by simp only [hMsgW2_gateXor]) (by simp only [hMsgW3_gateXor])
      (by simp only [extractPos_gateXor]) (by simp only [extractUIdx_gateXor])
      (by simp only [extractLeaf_gateXor]) (by simp only [extractRank_gateXor])
    rw [gate40_lt_iff, gate40_lt_iff, gateC16_gateXor, gateC16_gateXor, gate40_mod_gateXor, gate40_mod_gateXor,
      ← ht, Nat.mod_eq_of_lt hlt, Nat.xor_self]
  · rw [if_neg ht]
    unfold decodeHMsg
    rw [dif_neg]
    rw [gate40_lt_iff, gateC16_gateXor]
    rintro ⟨⟨h0, _⟩, _⟩
    apply ht
    have h0' : gateC16 a ^^^ (t % 2 ^ 16) = 0 := h0
    exact nat_eq_of_xor_eq_zero h0'

theorem gateC16_self (x : BitVec 256) : gateC16 (gateXor (gateC16 x) x) = 0 := by
  rw [gateC16_gateXor, Nat.mod_eq_of_lt (gateC16_lt x), Nat.xor_self]

theorem gate40_lo_lt_iff (x : BitVec 256) :
    gate40 (gateXor (gateC16 x) x) < T_GATE ↔ gate40 x % 2 ^ 26 < T_GATE := by
  rw [gate40_lt_iff, gateC16_self, gate40_mod_gateXor]; simp

/-- The verifier decode is invariant under any gate relabeling. -/
theorem decodeHMsgLo_gateXor (t : Nat) (a : BitVec 256) : decodeHMsgLo (gateXor t a) = decodeHMsgLo a := by
  unfold decodeHMsgLo
  apply decodeHMsg_congr _ (by simp only [hMsgW2_gateXor]) (by simp only [hMsgW3_gateXor])
    (by simp only [extractPos_gateXor]) (by simp only [extractUIdx_gateXor])
    (by simp only [extractLeaf_gateXor]) (by simp only [extractRank_gateXor])
  rw [gate40_lo_lt_iff, gate40_lo_lt_iff, gate40_mod_gateXor]

/-- Honest acceptance at target `t < 2^16` hands the verifier the same digest and the carried bits `t`. -/
theorem decodeHMsgLo_of_target {t : Nat} {a : BitVec 256} {gd : GoodDigest} (ht : t < 2 ^ 16)
    (h : decodeHMsg (gateXor t a) = some gd) : decodeHMsgLo a = some gd ∧ gateC16 a = t := by
  rw [decodeHMsg_gateXor] at h
  by_cases hc : gateC16 a = t % 2 ^ 16
  · rw [if_pos hc] at h; exact ⟨h, by rw [hc, Nat.mod_eq_of_lt ht]⟩
  · rw [if_neg hc] at h; exact absurd h (by simp)

/-- A verifier-accepted answer is accepted by the signer exactly at target `gateC16 a`. -/
theorem decodeHMsg_gateXor_gateC16 (a : BitVec 256) : decodeHMsg (gateXor (gateC16 a) a) = decodeHMsgLo a := rfl

/-- The position-dependent relabeling `a ↦ gateXor (f pos(a)) a` is an involution, hence a bijection. -/
theorem gateRelabel_invol (f : Nat → Nat) (a : BitVec 256) :
    gateXor (f (extractPos (gateXor (f (extractPos a).toNat) a)).toNat)
      (gateXor (f (extractPos a).toNat) a) = a := by
  rw [extractPos_gateXor, gateXor_gateXor]

theorem gateRelabel_bijective (f : Nat → Nat) :
    Function.Bijective (fun a : BitVec 256 => gateXor (f (extractPos a).toNat) a) :=
  Function.Involutive.bijective (gateRelabel_invol f)

/-- The decoded position is the answer's position field. -/
theorem decodeHMsg_pos {a : BitVec 256} {gd : GoodDigest} (h : decodeHMsg a = some gd) : gd.pos = extractPos a := by
  unfold decodeHMsg at h
  split at h
  · cases h; rfl
  · cases h

end ShrincsGolfCandidate.Bgs4.Codebook
