import ShrincsGolfCandidate.BigRung.M.Sig.LoadedWords
import ShrincsGolfCandidate.BigRung.M.Lib.Bits
import ShrincsGolfCandidate.BigRung.Spec.Bridge

namespace ShrincsGolfCandidate.BigRung.M.Sig

open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Rv
open Spec (SigFlat SLOTS TAIL_BITS)

def slotAddr (k : ℕ) : Word := BitVec.ofNat 64 (SIG.base + 16 * k)

theorem SigWords.slot {s : MachineState} {sig : SignatureBytes} (h : SigWords s sig)
    (k : ℕ) (hk : k < SLOTS) : read128 s (slotAddr k) = sig.extractLsb' (128 * k) 128 := by
  rw [Spec.slots_eq] at hk
  have low : slotAddr k = SIG.dw (2 * k) := by
    unfold slotAddr Region.dw; congr 1; omega
  have high : slotAddr k + 8 = SIG.dw (2 * k + 1) := by
    unfold slotAddr Region.dw; rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 1; omega
  rw [read128, high, low, h _ (by change 2 * k + 1 < 414; omega), h _ (by change 2 * k < 414; omega)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  split <;> rename_i h64
  · simp only [h64, decide_true, Bool.true_and]; congr 1; omega
  · simp only [show i - 64 < 64 by omega, decide_true, Bool.true_and]; congr 1; omega

theorem SigWords.tailWord {s : MachineState} {sig : SignatureBytes} (h : SigWords s sig)
    (j : ℕ) (hj : j < 4) : tailDw s j = sig.extractLsb' (128 * SLOTS + 64 * j) 64 := by
  have addr : TAIL.base + 8 * j = SIG.base + 8 * (410 + j) := by change 5328 + 8 * j = 2048 + 8 * (410 + j); omega
  change s.getMem (BitVec.ofNat 64 (TAIL.base + 8 * j)) = _
  rw [addr, ← Region.dw, h _ (by change 410 + j < 414; omega), Spec.slots_eq]
  congr 1; omega

theorem SigWords.rawBit {s : MachineState} {sig : SignatureBytes} (h : SigWords s sig)
    (pos : ℕ) (hp : pos < 256) : tailBit s pos = sig.getLsbD (128 * SLOTS + pos) := by
  rw [tailBit, h.tailWord _ (by omega), BitVec.getLsbD_extractLsb']
  simp only [Nat.mod_lt pos (by decide : 0 < 64), decide_true, Bool.true_and]; congr 1; omega

theorem SigWords.paddingNat {s : MachineState} {sig : SignatureBytes} (h : SigWords s sig) :
    (tailDw s 3 >>> 62).toNat = sig.toNat / 2 ^ (128 * SLOTS + TAIL_BITS) := by
  have top : sig.toNat / 2 ^ (128 * SLOTS + 64 * 3) < 2 ^ 64 := by
    apply Nat.div_lt_of_lt_mul
    rw [← pow_add]; apply lt_of_lt_of_le sig.isLt; apply Nat.pow_le_pow_right (by decide); decide
  rw [h.tailWord 3 (by decide), BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt top,
    Nat.div_div_eq_div_mul, ← pow_add,
    show 128 * SLOTS + 64 * 3 + 62 = 128 * SLOTS + TAIL_BITS from rfl]

theorem SigWords.padding_ok {s : MachineState} {sig : SignatureBytes} (h : SigWords s sig) :
    tailDw s 3 >>> 62 = 0 ↔ (Spec.unpack sig).isSome := by
  rw [Spec.unpack_isSome_iff, ← h.paddingNat]; exact BitVec.toNat_inj.symm

theorem SigWords.padding_reject {s : MachineState} {sig : SignatureBytes} (h : SigWords s sig) :
    tailDw s 3 >>> 62 ≠ 0 ↔ Spec.decodeSig Spec.frozen sig = none := by
  refine (not_congr h.padding_ok).trans ?_
  rw [Spec.decodeSig_bridge sig]; cases Spec.unpack sig <;> simp

theorem SigWords.verify_bad_padding {s : MachineState} {sig : SignatureBytes} (h : SigWords s sig)
    (msg : Message) (pk : PublicKey) (bad : tailDw s 3 >>> 62 ≠ 0) :
    Spec.verify Spec.frozen msg pk sig = pure false := by
  unfold Spec.verify; rw [h.padding_reject.mp bad]

private theorem flat_of_unpack {sig : SignatureBytes} {flat : SigFlat} (hu : Spec.unpack sig = some flat) :
    flat = ⟨Spec.uncatNat SLOTS sig.toNat, BitVec.ofNat TAIL_BITS (sig.toNat / 2 ^ (128 * SLOTS))⟩ := by
  unfold Spec.unpack at hu; split at hu <;> simp_all

theorem SigWords.parsedSlot {s : MachineState} {sig : SignatureBytes} (h : SigWords s sig)
    {flat : SigFlat} (hu : Spec.unpack sig = some flat) (k : ℕ) (hk : k < SLOTS) :
    read128 s (slotAddr k) = Spec.getSlot flat k := by
  rw [h.slot k hk, flat_of_unpack hu, Spec.getSlot_unpack _ _ hk]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_mod]

theorem SigWords.parsedBit {s : MachineState} {sig : SignatureBytes} (h : SigWords s sig)
    {flat : SigFlat} (hu : Spec.unpack sig = some flat) (pos : ℕ) (hp : pos < TAIL_BITS) :
    tailBit s pos = flat.tail.getLsbD pos := by
  rw [h.rawBit pos (by rw [Spec.tail_bits_eq] at hp; omega), flat_of_unpack hu, Spec.getLsbD_tail _ _ hp,
    ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, BitVec.testBit_toNat]

theorem SigWords.parsedField {s : MachineState} {sig : SignatureBytes} (h : SigWords s sig)
    {flat : SigFlat} (hu : Spec.unpack sig = some flat) (pos width : ℕ)
    (hw : pos % 64 + width ≤ 128) (hp : pos + width ≤ TAIL_BITS) :
    Lib.field (tailDw s (pos / 64)) (tailDw s (pos / 64 + 1)) (pos % 64) width =
      Spec.bitField flat.tail pos width := by
  change tailField s pos width = _
  apply Nat.eq_of_testBit_eq; intro i
  rw [tailField_testBit _ _ _ _ hw, Spec.bitField, BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
  by_cases hi : i < width
  · simp [hi, h.parsedBit hu (pos + i) (by omega)]
  · simp [hi]

end ShrincsGolfCandidate.BigRung.M.Sig

#print axioms ShrincsGolfCandidate.BigRung.M.Sig.SigWords.parsedSlot
#print axioms ShrincsGolfCandidate.BigRung.M.Sig.SigWords.parsedBit
#print axioms ShrincsGolfCandidate.BigRung.M.Sig.SigWords.parsedField
#print axioms ShrincsGolfCandidate.BigRung.M.Sig.SigWords.padding_reject
#print axioms ShrincsGolfCandidate.BigRung.M.Sig.SigWords.verify_bad_padding
