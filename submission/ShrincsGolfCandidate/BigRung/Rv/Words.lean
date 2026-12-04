/-
Rv.Words (INFRA). Values of the images as doublewords (CONTRACTS.md 2: 16-byte values are read and
written as two doublewords, little-endian; a 129-bit slot value in the chain buffer is the 16 bytes plus
the doubleword `W(bit)`), and the bit fields of the signature tail (CONTRACTS.md 3: tail bit `b` is bit
`b mod 64` of the doubleword at `TAIL + 8 (b div 64)`).

Width discipline (STREAMS.md): `read128` returns `BitVec 128` (node, public key, randomizer),
`read129` returns `BitVec 129` (slot value); `t129_words` is the normal form HC leaves.
-/
import ShrincsGolfCandidate.BigRung.Rv.Memory

namespace ShrincsGolfCandidate.BigRung.Rv

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64

/-- Low doubleword of a 16-byte value. -/
def lo64 (v : BitVec 128) : Word := v.extractLsb' 0 64
/-- High doubleword of a 16-byte value. -/
def hi64 (v : BitVec 128) : Word := v.extractLsb' 64 64


theorem hi64_append_lo64 (v : BitVec 128) : hi64 v ++ lo64 v = v := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [hi64, lo64, BitVec.getElem_append, BitVec.getElem_extractLsb']
  split
  · rw [Nat.zero_add]; exact BitVec.getLsbD_eq_getElem (by omega)
  · rw [← BitVec.getLsbD_eq_getElem]; congr 1; omega

@[simp] theorem lo64_append (h l : Word) : lo64 (h ++ l) = l := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [lo64, BitVec.getElem_extractLsb']
  rw [BitVec.getLsbD_append]; simp [hi, BitVec.getLsbD_eq_getElem]
@[simp] theorem hi64_append (h l : Word) : hi64 (h ++ l) = h := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [hi64, BitVec.getElem_extractLsb']
  rw [BitVec.getLsbD_append]; simp [hi, BitVec.getLsbD_eq_getElem]

/-- The 16-byte value stored at the 8-aligned address `a`. -/
def read128 (s : MachineState) (a : Word) : BitVec 128 := s.getMem (a + 8) ++ s.getMem a

/-- The 129-bit slot value in normal form at `a`: 16 bytes, then the doubleword `W(bit)`. -/
def read129 (s : MachineState) (a : Word) : BitVec 129 :=
  (s.getMem (a + 16)).extractLsb' 0 1 ++ read128 s a

/-- The doubleword `W(bit)` is in normal form: only bit 0 may be set. -/
def NormalBit (w : Word) : Prop := w &&& 1#64 = w

/-- `T129` of a 256-bit answer. -/
def t129 (x : BitVec 256) : BitVec 129 := x.extractLsb' 0 129

/-- `T128` of a 256-bit answer. -/
def t128 (x : BitVec 256) : BitVec 128 := x.extractLsb' 0 128

/-- The three doublewords HC leaves (`answer[0..15]`, `W(answer[16] & 1)`) read back as `T129`. -/
theorem t129_words (x : BitVec 256) :
    (x.extractLsb' 128 64 &&& 1#64).extractLsb' 0 1 ++ (x.extractLsb' 64 64 ++ x.extractLsb' 0 64) =
      t129 x := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [t129, BitVec.getElem_append, BitVec.getElem_extractLsb', BitVec.getLsbD_and,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  by_cases h1 : i < 128
  · by_cases h2 : i < 64
    · simp [h1, h2]
    · simp [h1, h2]; congr 1; omega
  · have : i = 128 := by omega
    subst this
    simp

theorem t128_words (x : BitVec 256) : x.extractLsb' 64 64 ++ x.extractLsb' 0 64 = t128 x := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [t128, BitVec.getElem_append, BitVec.getElem_extractLsb']
  by_cases h2 : i < 64
  · simp [h2]
  · simp [h2]; congr 1; omega

/-! ### Tail bit fields -/

/-- The `k`-th doubleword of the signature tail. -/
def tailDw (s : MachineState) (k : ℕ) : Word := s.getMem (BitVec.ofNat 64 (TAIL.base + 8 * k))

/-- Tail bit `b`. -/
def tailBit (s : MachineState) (b : ℕ) : Bool := (tailDw s (b / 64)).getLsbD (b % 64)

/-- The `w`-bit tail field at bit position `p` (inside two consecutive doublewords), as GETBITS
computes it: `(dw[k] >> r | dw[k+1] << (64 - r)) mod 2^w`, `k = p div 64`, `r = p mod 64`. -/
def tailField (s : MachineState) (p w : ℕ) : ℕ :=
  ((tailDw s (p / 64 + 1) ++ tailDw s (p / 64)).toNat >>> (p % 64)) % 2 ^ w

/-- Bit `i` of a tail field is tail bit `p + i`, for a field that does not leave the two doublewords. -/
theorem tailField_testBit (f : MachineState) (p w i : ℕ) (hw : p % 64 + w ≤ 128) :
    (tailField f p w).testBit i = (decide (i < w) && tailBit f (p + i)) := by
  unfold tailField tailBit
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, BitVec.testBit_toNat, BitVec.getLsbD_append]
  by_cases hi : i < w
  · simp only [hi, decide_true, Bool.true_and]
    by_cases h64 : p % 64 + i < 64
    · rw [if_pos h64]
      have e1 : (p + i) / 64 = p / 64 := by omega
      have e2 : (p + i) % 64 = p % 64 + i := by omega
      rw [e1, e2]
    · rw [if_neg h64]
      have e1 : (p + i) / 64 = p / 64 + 1 := by omega
      have e2 : (p + i) % 64 = p % 64 + i - 64 := by omega
      rw [e1, e2]
  · simp [hi]

end ShrincsGolfCandidate.BigRung.Rv

#print axioms ShrincsGolfCandidate.BigRung.Rv.t129_words
