/-
M.Lib.Bits (MLIB). Doubleword facts used by the bit-field leaves (GETBITS, PUTBITS, REC, LOADV):
the shift amount `p xor 63 = 63 - p mod 64`, the mask `(1 << w) - 1`, the doubleword index
`(p >> 6) << 3 = 8 (p div 64)`, and the two-doubleword field extraction `getbits_word`.
-/
import ShrincsGolfCandidate.BigRung.M.Lib.Block

namespace ShrincsGolfCandidate.BigRung.M.Lib

open RiscvZkvm.Rv64

/-- The `w`-bit field at bit `r` of the 128-bit value `hi ++ lo`. -/
def field (lo hi : Word) (r w : ℕ) : ℕ := ((hi ++ lo).toNat >>> r) % 2 ^ w

theorem xor63 (p : Word) : (p ^^^ 63#64).toNat % 64 = 63 - p.toNat % 64 := by
  rw [BitVec.toNat_xor, show (63#64 : Word).toNat = 63 from rfl]
  have e := @Nat.xor_mod_two_pow p.toNat 63 6
  simp only [show (2:ℕ)^6 = 64 from rfl, show (63:ℕ) % 64 = 63 from rfl] at e
  rw [e]
  have h : p.toNat % 64 < 64 := Nat.mod_lt _ (by norm_num)
  generalize p.toNat % 64 = r at h ⊢
  revert r; decide

theorem mask_eq (n : ℕ) (hn : n < 64) :
    (1#64 <<< n) + 0xffffffffffffffff = BitVec.ofNat 64 (2 ^ n - 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hn
  have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    show BitVec.toNat (0xffffffffffffffff : Word) = 2 ^ 64 - 1 from rfl,
    show (1 : ℕ) % 2 ^ 64 = 1 from rfl, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt h1,
    show 2 ^ n + (2 ^ 64 - 1) = (2 ^ n - 1) + 2 ^ 64 by omega, Nat.add_mod_right, BitVec.toNat_ofNat]

/-- The doubleword index of bit `p`, as the code computes it. -/
theorem dwIndex_toNat (p : Word) : (p >>> 6 <<< 3).toNat = 8 * (p.toNat / 64) := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := p.isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem dwIndex_add (p : Word) (c : ℕ) (h : 8 * (p.toNat / 64) + c < 2 ^ 64) :
    (p >>> 6 <<< 3) + BitVec.ofNat 64 c = BitVec.ofNat 64 (c + 8 * (p.toNat / 64)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, dwIndex_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have : c < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]
  omega

/-- **Field extraction from two doublewords** (GETBITS): for `r < 64`, `w < 64`. -/
theorem getbits_word (lo hi : Word) (r w : ℕ) (hr : r < 64) (hw : w < 64) :
    ((lo >>> r) ||| ((hi <<< 1) <<< (63 - r))) &&& BitVec.ofNat 64 (2 ^ w - 1) =
      BitVec.ofNat 64 (field lo hi r w) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi64
  simp only [field, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, BitVec.testBit_toNat, BitVec.getLsbD_append, hi64, decide_true, Bool.true_and]
  by_cases hiw : i < w
  · simp only [hiw, decide_true, Bool.and_true, Bool.true_and]
    by_cases h : r + i < 64
    · rw [if_pos h]
      by_cases a : i < 63 - r
      · simp [a]
      · have e : i - (63 - r) = 0 := by omega
        simp [a, e]
    · rw [if_neg h]
      have a : ¬ i < 63 - r := by omega
      have b : i - (63 - r) < 64 := by omega
      have c : ¬ i - (63 - r) < 1 := by omega
      have e : i - (63 - r) - 1 = r + i - 64 := by omega
      have f : lo.getLsbD (r + i) = false := BitVec.getLsbD_of_ge lo _ (by omega)
      simp [a, b, c, e, f]
  · simp [hiw]

theorem field_lt (lo hi : Word) (r w : ℕ) : field lo hi r w < 2 ^ w := Nat.mod_lt _ (by positivity)

end ShrincsGolfCandidate.BigRung.M.Lib

#print axioms ShrincsGolfCandidate.BigRung.M.Lib.getbits_word
