/-
Big rung, `big/SPEC.md` section 1: truncations of an oracle answer, 129-bit values (low part, extra bit,
17-byte form), the packed list `PACK`, and bit fields of a 256-bit answer.

Convention of the contract: `Bytes n = BitVec (8 n)` is one little-endian bit vector, so byte `j` of an
oracle input or answer is bits `8j .. 8j+7`, the field at byte offset `o` is a factor placed `8 o` bits up, and
`x ++ y` puts `x` above `y`. Bit `i` of a byte string (SPEC 1) is `getLsbD i`.

Widths (STREAMS rule): a slot value (chain value, chain start, group-chain value) is `BitVec 129`; a node, a
public key, the randomizer are `BitVec 128`.
-/
import ShrincsGolf
import ShrincsGolfCandidate.BigRung.Spec.Params

namespace ShrincsGolfCandidate.BigRung.Spec

open ShrincsGolf

/-! ### Nat helpers -/

theorem add_two_pow_mul_mod {a K : ℕ} (b : ℕ) (ha : a < 2 ^ K) : (a + 2 ^ K * b) % 2 ^ K = a := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem add_two_pow_mul_div {a K : ℕ} (b : ℕ) (ha : a < 2 ^ K) : (a + 2 ^ K * b) / 2 ^ K = b := by
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos K), Nat.div_eq_of_lt ha, Nat.zero_add]

/-- A field `[s, s + w)` of `a + 2^K b` lies in `a` when `s + w ≤ K`. -/
theorem field_add_high (a b K s w : ℕ) (h : s + w ≤ K) :
    (a + 2 ^ K * b) / 2 ^ s % 2 ^ w = a / 2 ^ s % 2 ^ w := by
  have hK : 2 ^ K = 2 ^ s * (2 ^ w * 2 ^ (K - s - w)) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [hK, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos s), mul_assoc,
    Nat.add_mul_mod_self_left]

/-- Bits from `K` up of `a + 2^K b` are `b` when `a < 2^K`. -/
theorem field_add_low (a b K s w : ℕ) (ha : a < 2 ^ K) :
    (a + 2 ^ K * b) / 2 ^ (K + s) % 2 ^ w = b / 2 ^ s % 2 ^ w := by
  rw [pow_add, ← Nat.div_div_eq_div_mul, add_two_pow_mul_div b ha]

theorem add_two_pow_mul_lt {a b K M : ℕ} (ha : a < 2 ^ K) (hb : b < 2 ^ M) :
    a + 2 ^ K * b < 2 ^ (K + M) := by
  rw [pow_add]
  have : 2 ^ K * b + 2 ^ K ≤ 2 ^ K * 2 ^ M := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hb
  omega

theorem toNat_ofNat_of_lt {w x : ℕ} (h : x < 2 ^ w) : (BitVec.ofNat w x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-! ### Truncations of an answer (SPEC 1) -/

/-- `T128`: answer bytes 0..15. Nodes, public keys, the randomizer. -/
def T128 (a : BitVec 256) : BitVec 128 := a.extractLsb' 0 128

/-- `T129`: answer bytes 0..15 and bit 0 of byte 16. Chain values, chain starts, group-chain values. -/
def T129 (a : BitVec 256) : BitVec 129 := a.extractLsb' 0 129

/-! ### 129-bit values -/

/-- `lo(v)`: the low 128 bits (16 bytes). -/
def lo (v : BitVec 129) : BitVec 128 := v.extractLsb' 0 128

/-- `x(v)`: the extra bit, bit 128. -/
def xbit (v : BitVec 129) : Bool := v.getLsbD 128

/-- The 129-bit value with low part `l` and extra bit `x`. -/
def mk129 (l : BitVec 128) (x : Bool) : BitVec 129 := BitVec.ofBool x ++ l

/-- `V17(v) = lo(v) || byte(x(v))`: the 17-byte form, last byte `0x00` or `0x01`. -/
def V17 (v : BitVec 129) : BitVec 136 := v.setWidth 136

theorem lo_mk129 (l : BitVec 128) (x : Bool) : lo (mk129 l x) = l := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lo, mk129, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi]

theorem xbit_mk129 (l : BitVec 128) (x : Bool) : xbit (mk129 l x) = x := by
  simp only [xbit, mk129, BitVec.getLsbD_append]; simp

theorem mk129_lo_xbit (v : BitVec 129) : mk129 (lo v) (xbit v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [mk129, lo, xbit, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofBool]
  by_cases h : i < 128
  · simp [h]
  · have : i = 128 := by omega
    subst this; simp

theorem eq_of_lo_xbit {v v' : BitVec 129} (h1 : lo v = lo v') (h2 : xbit v = xbit v') : v = v' := by
  rw [← mk129_lo_xbit v, ← mk129_lo_xbit v', h1, h2]

theorem toNat_eq_lo_xbit (v : BitVec 129) : v.toNat = (lo v).toNat + 2 ^ 128 * (xbit v).toNat := by
  conv_lhs => rw [← mk129_lo_xbit v]
  simp only [mk129, BitVec.toNat_append, BitVec.toNat_ofBool]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (lo v).isLt, Nat.shiftLeft_eq]; ring

/-- `V17` places the low part in bytes 0..15 and the extra bit in bit 0 of byte 16. -/
theorem V17_fields (v : BitVec 129) :
    (V17 v).extractLsb' 0 128 = lo v ∧ (V17 v).getLsbD 128 = xbit v ∧
      (V17 v).extractLsb' 129 7 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [V17, lo, hi]; omega
  · simp [V17, xbit]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [V17, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
    simp [show 129 + i ≥ 129 by omega, BitVec.getLsbD_of_ge]

theorem V17_injective : Function.Injective V17 := by
  intro v v' h
  obtain ⟨a1, a2, -⟩ := V17_fields v
  obtain ⟨b1, b2, -⟩ := V17_fields v'
  rw [h] at a1 a2
  exact eq_of_lo_xbit (a1.symm.trans b1) (a2.symm.trans b2)

/-- `lo (T129 a) = T128 a`, and the extra bit of `T129 a` is bit 0 of answer byte 16. -/
theorem T129_fields (a : BitVec 256) : lo (T129 a) = T128 a ∧ xbit (T129 a) = a.getLsbD 128 := by
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [lo, T129, T128, hi]
  · simp [xbit, T129]

/-! ### Packed lists (SPEC 1, `PACK`) -/

/-- The low parts of `v 0, ..., v (m-1)` as one integer, `v 0` lowest. -/
def loNat : (m : ℕ) → (Fin m → BitVec 129) → ℕ
  | 0, _ => 0
  | m + 1, v => (lo (v 0)).toNat + 2 ^ 128 * loNat m (fun c => v c.succ)

/-- The extra bits of `v 0, ..., v (m-1)`: bit `c` is `x(v c)`. -/
def xNat : (m : ℕ) → (Fin m → BitVec 129) → ℕ
  | 0, _ => 0
  | m + 1, v => (xbit (v 0)).toNat + 2 * xNat m (fun c => v c.succ)

/-- Bytes of `PACK` of `m` values: `16 m + ceil(m / 8)`. -/
def packBytes (m : ℕ) : ℕ := 16 * m + (m + 7) / 8

/-- `PACK` as an integer. -/
def packNat (m : ℕ) (v : Fin m → BitVec 129) : ℕ := loNat m v + 2 ^ (128 * m) * xNat m v

/-- `PACK(v_0..v_{m-1}) = lo(v_0) || ... || lo(v_{m-1}) || B`, bit `i` of `B` is `x(v_i)`, unused bits zero. -/
def PACK (m : ℕ) (v : Fin m → BitVec 129) : BitVec (8 * packBytes m) :=
  BitVec.ofNat _ (packNat m v)

theorem loNat_lt (m : ℕ) (v : Fin m → BitVec 129) : loNat m v < 2 ^ (128 * m) := by
  induction m with
  | zero => simp [loNat]
  | succ m ih =>
    simp only [loNat]
    have := add_two_pow_mul_lt (lo (v 0)).isLt (ih fun c => v c.succ)
    rwa [show 128 + 128 * m = 128 * (m + 1) by ring] at this

theorem xNat_lt (m : ℕ) (v : Fin m → BitVec 129) : xNat m v < 2 ^ m := by
  induction m with
  | zero => simp [xNat]
  | succ m ih =>
    simp only [xNat]
    have h1 : (xbit (v 0)).toNat < 2 ^ 1 := by cases xbit (v 0) <;> simp
    have := add_two_pow_mul_lt h1 (ih fun c => v c.succ)
    rwa [pow_one, show 1 + m = m + 1 by ring] at this

theorem packNat_lt (m : ℕ) (v : Fin m → BitVec 129) : packNat m v < 2 ^ (128 * m + m) :=
  add_two_pow_mul_lt (loNat_lt m v) (xNat_lt m v)

theorem packNat_lt' (m : ℕ) (v : Fin m → BitVec 129) : packNat m v < 2 ^ (8 * packBytes m) :=
  lt_of_lt_of_le (packNat_lt m v) (Nat.pow_le_pow_right (by norm_num) (by unfold packBytes; omega))

theorem toNat_PACK (m : ℕ) (v : Fin m → BitVec 129) : (PACK m v).toNat = packNat m v :=
  toNat_ofNat_of_lt (packNat_lt' m v)

theorem loNat_field (m : ℕ) (v : Fin m → BitVec 129) (c : Fin m) :
    loNat m v / 2 ^ (128 * c.val) % 2 ^ 128 = (lo (v c)).toNat := by
  induction m with
  | zero => exact c.elim0
  | succ m ih =>
    simp only [loNat]
    cases c using Fin.cases with
    | zero => simp only [Fin.val_zero, mul_zero, pow_zero, Nat.div_one]
              exact add_two_pow_mul_mod _ (lo (v 0)).isLt
    | succ c =>
      rw [Fin.val_succ, show 128 * (c.val + 1) = 128 + 128 * c.val by ring,
        field_add_low _ _ _ _ _ (lo (v 0)).isLt]
      exact ih (fun c => v c.succ) c

theorem xNat_field (m : ℕ) (v : Fin m → BitVec 129) (c : Fin m) :
    xNat m v / 2 ^ c.val % 2 = (xbit (v c)).toNat := by
  induction m with
  | zero => exact c.elim0
  | succ m ih =>
    simp only [xNat]
    have h1 : (xbit (v 0)).toNat < 2 ^ 1 := by cases xbit (v 0) <;> simp
    cases c using Fin.cases with
    | zero => simp only [Fin.val_zero, pow_zero, Nat.div_one]
              have := add_two_pow_mul_mod (xNat m fun c => v c.succ) h1
              simpa using this
    | succ c =>
      have := field_add_low _ (xNat m fun c => v c.succ) 1 c.val 1 h1
      simp only [pow_one] at this
      rw [Fin.val_succ, show c.val + 1 = 1 + c.val by ring, this]
      exact ih (fun c => v c.succ) c

/-- Bytes `16 c .. 16 c + 15` of `PACK` are `lo(v_c)`. -/
theorem PACK_lo (m : ℕ) (v : Fin m → BitVec 129) (c : Fin m) :
    (PACK m v).extractLsb' (128 * c.val) 128 = lo (v c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, toNat_PACK, packNat,
    field_add_high _ _ _ _ _ (by have := c.isLt; nlinarith), loNat_field]

/-- Bit `c` of the bitmap `B` (bit `128 m + c` of `PACK`) is `x(v_c)`. -/
theorem PACK_xbit (m : ℕ) (v : Fin m → BitVec 129) (c : Fin m) :
    (PACK m v).getLsbD (128 * m + c.val) = xbit (v c) := by
  have h := field_add_low _ (xNat m v) _ c.val 1 (loNat_lt m v)
  rw [pow_one, xNat_field] at h
  rw [BitVec.getLsbD, toNat_PACK, Nat.testBit_eq_decide_div_mod_eq, packNat, h]
  cases xbit (v c) <;> simp

/-- Unused bits of `PACK` (from bit `128 m + m` up) are zero. -/
theorem PACK_unused (m : ℕ) (v : Fin m → BitVec 129) (i : ℕ) (hi : 128 * m + m ≤ i) :
    (PACK m v).getLsbD i = false := by
  rw [BitVec.getLsbD, toNat_PACK]
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (packNat_lt m v) (Nat.pow_le_pow_right (by norm_num) hi))

theorem PACK_injective (m : ℕ) : Function.Injective (PACK m) := by
  intro v v' h
  funext c
  apply eq_of_lo_xbit
  · rw [← PACK_lo m v c, ← PACK_lo m v' c, h]
  · rw [← PACK_xbit m v c, ← PACK_xbit m v' c, h]

/-! ### Lists of 16-byte values (FROOT) -/

/-- `r_0 || ... || r_{m-1}` as an integer, `r_0` lowest. -/
def catNat : (m : ℕ) → (Fin m → BitVec 128) → ℕ
  | 0, _ => 0
  | m + 1, r => (r 0).toNat + 2 ^ 128 * catNat m (fun c => r c.succ)

theorem catNat_lt (m : ℕ) (r : Fin m → BitVec 128) : catNat m r < 2 ^ (128 * m) := by
  induction m with
  | zero => simp [catNat]
  | succ m ih =>
    simp only [catNat]
    have := add_two_pow_mul_lt (r 0).isLt (ih fun c => r c.succ)
    rwa [show 128 + 128 * m = 128 * (m + 1) by ring] at this

theorem catNat_field (m : ℕ) (r : Fin m → BitVec 128) (c : Fin m) :
    catNat m r / 2 ^ (128 * c.val) % 2 ^ 128 = (r c).toNat := by
  induction m with
  | zero => exact c.elim0
  | succ m ih =>
    simp only [catNat]
    cases c using Fin.cases with
    | zero => simp only [Fin.val_zero, mul_zero, pow_zero, Nat.div_one]
              exact add_two_pow_mul_mod _ (r 0).isLt
    | succ c =>
      rw [Fin.val_succ, show 128 * (c.val + 1) = 128 + 128 * c.val by ring,
        field_add_low _ _ _ _ _ (r 0).isLt]
      exact ih (fun c => r c.succ) c

/-! ### Bit fields of a 256-bit answer (SPEC 1, 5.3, 6) -/

/-- Bits `[o, o + w)` of the little-endian integer of `a`. -/
def bitField {n : ℕ} (a : BitVec n) (o w : ℕ) : ℕ := (a.extractLsb' o w).toNat

theorem bitField_eq {n : ℕ} (a : BitVec n) (o w : ℕ) : bitField a o w = a.toNat / 2 ^ o % 2 ^ w := by
  simp [bitField, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem bitField_lt {n : ℕ} (a : BitVec n) (o w : ℕ) : bitField a o w < 2 ^ w := (a.extractLsb' o w).isLt

/-- Byte `j` of a byte string. -/
def byteAt {n : ℕ} (b : BitVec n) (j : ℕ) : ℕ := bitField b (8 * j) 8

/-- The low pinned word of a layer-digest answer: integer of bytes 0..7. -/
def lowWord (a : BitVec 256) : ℕ := bitField a 0 64
/-- The high pinned word: integer of bytes 8..15. -/
def highWord (a : BitVec 256) : ℕ := bitField a 64 64

/-- The answer's first 16 bytes are the two words: `T128 a = lo + 2^64 hi`. -/
theorem T128_words (a : BitVec 256) : (T128 a).toNat = lowWord a + 2 ^ 64 * highWord a := by
  simp only [T128, lowWord, highWord, bitField_eq, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    pow_zero, Nat.div_one]
  rw [show (2 : ℕ) ^ 128 = 2 ^ 64 * 2 ^ 64 by norm_num, Nat.mod_mul]

end ShrincsGolfCandidate.BigRung.Spec
