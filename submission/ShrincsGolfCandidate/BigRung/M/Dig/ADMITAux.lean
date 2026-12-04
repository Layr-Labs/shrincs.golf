/-
M.Dig.ADMITAux (MLIB). The message digest in the node buffer as a 256-bit value, and the GETBITS fields
of it: a field read by GETBITS from NB+8 is `extractLsb'` of the digest (`getbits_digest`).
-/
import ShrincsGolfCandidate.BigRung.M.Lib.GETBITS
import ShrincsGolfCandidate.BigRung.Spec.Digest

namespace ShrincsGolfCandidate.BigRung.M.Dig.ADMIT

set_option maxRecDepth 4096

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.M.Lib (field)

/-- The 256-bit digest held in NB[8..39] (four little-endian doublewords). -/
def digest (s : MachineState) : BitVec 256 :=
  s.getMem 0xe0 ++ (s.getMem 0xd8 ++ (s.getMem 0xd0 ++ s.getMem 0xc8))

/-- Bit `j` of the digest is bit `j mod 64` of doubleword `j div 64`. -/
theorem digest_bit (s : MachineState) (j : ℕ) (hj : j < 256) :
    (digest s).getLsbD j = (s.getMem (0xc8 + BitVec.ofNat 64 (8 * (j / 64)))).getLsbD (j % 64) := by
  unfold digest
  simp only [BitVec.getLsbD_append]
  have : j / 64 < 4 := by omega
  interval_cases h : j / 64
  · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega),
      show (0xc8 : Word) + BitVec.ofNat 64 (8 * 0) = 0xc8 from rfl, show j % 64 = j by omega]
  · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega),
      show (0xc8 : Word) + BitVec.ofNat 64 (8 * 1) = 0xd0 from rfl, show j % 64 = j - 64 by omega]
  · rw [if_pos (by omega), if_neg (by omega),
      show (0xc8 : Word) + BitVec.ofNat 64 (8 * 2) = 0xd8 from rfl, show j % 64 = j - 128 by omega]
  · rw [if_neg (by omega),
      show (0xc8 : Word) + BitVec.ofNat 64 (8 * 3) = 0xe0 from rfl, show j % 64 = j - 192 by omega]

/-- **A GETBITS field of NB+8 is a field of the digest** (fields inside two doublewords and the digest). -/
theorem getbits_digest (s : MachineState) (p w : ℕ) (hp : p + w ≤ 256) (hr : p % 64 + w ≤ 128) :
    field (s.getMem (0xc8 + BitVec.ofNat 64 (8 * (p / 64))))
        (s.getMem (0xc8 + BitVec.ofNat 64 (8 * (p / 64)) + 8)) (p % 64) w =
      ((digest s).extractLsb' p w).toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [field, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, BitVec.testBit_toNat,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases hi : i < w
  · simp only [hi, decide_true, Bool.true_and]
    rw [digest_bit s _ (by omega)]
    by_cases h : p % 64 + i < 64
    · rw [if_pos h, show (p + i) / 64 = p / 64 by omega, show (p + i) % 64 = p % 64 + i by omega]
    · rw [if_neg h]
      have e : (p + i) / 64 = p / 64 + 1 := by omega
      rw [e, show 8 * (p / 64 + 1) = 8 * (p / 64) + 8 by ring, ← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc,
        show (p + i) % 64 = p % 64 + i - 64 by omega]
      rfl
  · simp [hi]

/-- The digest left by HN: the answer itself. -/
theorem digest_of_words (s : MachineState) (a : BitVec 256)
    (h0 : s.getMem 0xc8 = a.extractLsb' 0 64) (h1 : s.getMem 0xd0 = a.extractLsb' 64 64)
    (h2 : s.getMem 0xd8 = a.extractLsb' 128 64) (h3 : s.getMem 0xe0 = a.extractLsb' 192 64) :
    digest s = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold digest
  rw [h0, h1, h2, h3]
  have key : ∀ c, c ≤ j → j - c < 64 → (decide (j - c < 64) && a.getLsbD (c + (j - c))) = a.getLsbD j := by
    intro c h1 h2; rw [show c + (j - c) = j by omega]; simp [h2]
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split_ifs <;> first | exact key 0 (by omega) (by omega) | exact key 64 (by omega) (by omega) | exact key 128 (by omega) (by omega) | exact key 192 (by omega) (by omega)

end ShrincsGolfCandidate.BigRung.M.Dig.ADMIT
