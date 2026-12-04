import ShrincsGolfCandidate.BigRung.M.Sig.Verify
import ShrincsGolfCandidate.BigRung.M.Lib.Frames

namespace ShrincsGolfCandidate.BigRung.M.Sig

open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv (wordsToNat readWords_length readWords_succ_last wordsToNat_append_single
  readBuffer_eq_words)
open ShrincsGolfCandidate.BigRung.Rv

abbrev signInitial (sk : SecretKey) (msg : Message) : MachineState :=
  initialState Image.submission .sign (sk, msg)

abbrev signOutput (s : MachineState) : SignatureBytes :=
  readOutput Image.submission.sizes Image.submission.layout .sign s

private theorem sign_mem (sk : SecretKey) (msg : Message) (a : Word) :
    (signInitial sk msg).getMem a = (writeInput (writeInput (dataState .sign) 32 sk) 0 msg).getMem a := rfl

theorem sign_msg (sk : SecretKey) (msg : Message) (j : ℕ) (hj : j < 4) :
    (signInitial sk msg).getMem (MSG.dw j) = msg.extractLsb' (64 * j) 64 := by
  rw [sign_mem]; exact writeInput_word _ 0 msg j (by omega) (by decide)

theorem sign_sk (sk : SecretKey) (msg : Message) (j : ℕ) (hj : j < 4) :
    (signInitial sk msg).getMem (SK.dw j) = sk.extractLsb' (64 * j) 64 := by
  have ha : 32 ≤ (SK.dw j).toNat := by change 32 ≤ (32 + 8 * j) % 2 ^ 64; omega
  rw [sign_mem, writeInput_frame _ 0 _ _ (by decide) (Or.inr ha)]
  exact writeInput_word _ 32 sk j (by omega) (by decide)

theorem sign_zero (sk : SecretKey) (msg : Message) (a : Word) (ha : 64 ≤ a.toNat) (hd : a.toNat < DATA.base) :
    (signInitial sk msg).getMem a = 0 := by
  rw [sign_mem, writeInput_frame _ 0 msg a (by decide) (Or.inr (by change 32 ≤ a.toNat; omega)),
    writeInput_frame _ 32 sk a (by decide) (Or.inr ha), data_zero _ (by decide) _ hd]

theorem sign_sig_zero (sk : SecretKey) (msg : Message) (a : Word) (ha : SIG.contains a) :
    (signInitial sk msg).getMem a = 0 := by
  change 2048 ≤ a.toNat ∧ a.toNat < 5360 at ha
  exact sign_zero sk msg a (by omega) (by change a.toNat < 16776288; omega)

theorem sign_tail_zero (sk : SecretKey) (msg : Message) (j : ℕ) (hj : j < 4) :
    tailDw (signInitial sk msg) j = 0 := by
  apply sign_sig_zero
  change 2048 ≤ (5328 + 8 * j) % 2 ^ 64 ∧ (5328 + 8 * j) % 2 ^ 64 < 5360; omega

theorem sign_bit_zero (sk : SecretKey) (msg : Message) (pos : ℕ) (hp : pos < 256) :
    tailBit (signInitial sk msg) pos = false := by
  rw [tailBit, sign_tail_zero sk msg _ (by omega)]; simp

theorem sign_field_zero (sk : SecretKey) (msg : Message) (pos width : ℕ) (hw : pos % 64 + width ≤ 128)
    (hp : pos + width ≤ 256) : tailField (signInitial sk msg) pos width = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [tailField_testBit _ _ _ _ hw]
  by_cases hi : i < width
  · simp [sign_bit_zero sk msg _ (by omega : pos + i < 256)]
  · simp [hi]

private theorem word_field (s : MachineState) (base : Word) (n k : ℕ) (hk : k < n) :
    wordsToNat (s.readWords base n) / 2 ^ (64 * k) % 2 ^ 64 =
      (s.getMem (base + BitVec.ofNat 64 (8 * k))).toNat := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [readWords_succ_last, wordsToNat_append_single, readWords_length]
    by_cases hn : k = n
    · subst k
      have lower := Lib.wordsToNat_lt (s.readWords base n)
      rw [readWords_length] at lower
      rw [Spec.add_two_pow_mul_div _ lower, Nat.mod_eq_of_lt (s.getMem _).isLt]
    · rw [Spec.field_add_high _ _ _ _ _ (by omega)]; exact ih (by omega)

theorem signOutput_words (s : MachineState) : SigWords s (signOutput s) := by
  let base := BitVec.ofNat 64 SIG.base
  let count := SIG.size / 8
  have read : signOutput s = BitVec.ofNat (8 * Spec.SIGNATURE_BYTES) (wordsToNat (s.readWords base count)) :=
    readBuffer_eq_words s base count (by decide) (by decide)
  have bound : wordsToNat (s.readWords base count) < 2 ^ (8 * Spec.SIGNATURE_BYTES) := by
    have bound := Lib.wordsToNat_lt (s.readWords base count)
    rw [readWords_length, show 64 * count = 8 * Spec.SIGNATURE_BYTES from rfl] at bound; exact bound
  intro j hj
  apply BitVec.eq_of_toNat_eq
  rw [read, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt bound, word_field _ _ count j hj]
  unfold Region.dw; rw [BitVec.ofNat_add]

end ShrincsGolfCandidate.BigRung.M.Sig

#print axioms ShrincsGolfCandidate.BigRung.M.Sig.sign_msg
#print axioms ShrincsGolfCandidate.BigRung.M.Sig.sign_sk
#print axioms ShrincsGolfCandidate.BigRung.M.Sig.sign_sig_zero
#print axioms ShrincsGolfCandidate.BigRung.M.Sig.sign_field_zero
#print axioms ShrincsGolfCandidate.BigRung.M.Sig.signOutput_words
