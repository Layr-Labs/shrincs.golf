import ShrincsGolfCandidate.F139_2846.Machine.VerifyTailRadix
import ShrincsGolfCandidate.F139_2846.Machine.WireSlots

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeCodec

open ShrincsGolf
open ShrincsGolfCandidate.F139_2846.DigitsCarry
open ShrincsGolfCandidate.F139_2846.Simplex
open ShrincsGolfCandidate.F139_2846.Spec hiding SIG_BYTES TAIL_LIMIT
open ShrincsGolfCandidate.F139_2846.Wire
open ShrincsGolfCandidate.F139_2846.WireLayout
open ShrincsGolfCandidate.F139_2846.Machine.VerifyTailRadix
open ShrincsGolfCandidate.F139_2846.Machine.Base (nat_lor_eq_add_of_shift)

open private readParts decodeParts fullQuot fromChain fromMerkle chunks120 qOf remainders
  from ShrincsGolfCandidate.F139_2846.Wire

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

abbrev tail (raw : Bytes SIG_BYTES) : Nat := (unpackRegions raw).tail.toNat

def digit (raw : Bytes SIG_BYTES) (i : Fin 173) : Fin 139 :=
  ⟨tail raw / 139 ^ i.val % 139, Nat.mod_lt _ (by decide)⟩

def quotient (raw : Bytes SIG_BYTES) (i : Fin 5) : Nat :=
  fullQuot ((unpackRegions raw).carriedLo.extractLsb' (96 * i.val) 96)
    (popDigit (tail raw) ⟨45 + i.val, by omega⟩)

private theorem carried_extract (raw : Bytes SIG_BYTES) (i : Fin 5) :
    (unpackRegions raw).carriedLo.extractLsb' (96 * i.val) 96 =
      raw.extractLsb' (20896 + 96 * i.val) 96 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hi := i.isLt
  change ((raw.extractLsb' 20896 480).extractLsb' (96 * i.val) 96).getLsbD j = _
  simp only [BitVec.getLsbD_extractLsb', hj, show 96 * i.val + j < 480 by omega,
    decide_true, Bool.true_and, Nat.add_assoc]

/-- Reconcile the two stored words with the wire's 96-bit carried field. -/
theorem quotient_words (raw : Bytes SIG_BYTES) (i : Fin 5) (upper : Nat)
    (hu : upper = popDigit (tail raw) ⟨45 + i.val, by omega⟩) (hb : upper < 2 ^ 32) :
    let b := 20896 + 96 * i.val
    let lo := raw.extractLsb' b 64
    let hi := (raw.extractLsb' (b + 64) 64 &&& 0xffffffff#64) ||| (BitVec.ofNat 64 upper <<< 32)
    lo.toNat + 2 ^ 64 * hi.toNat = quotient raw i := by
  let b := 20896 + 96 * i.val
  let lo := raw.extractLsb' b 64
  let middle := raw.extractLsb' (b + 64) 32
  let hi := (raw.extractLsb' (b + 64) 64 &&& 0xffffffff#64) ||| (BitVec.ofNat 64 upper <<< 32)
  have hhi : hi = BitVec.ofNat 32 upper ++ middle := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hmask : (0xffffffff#64 : BitVec 64).getLsbD j = decide (j < 32) := by
      interval_cases j <;> decide
    by_cases h : j < 32
    · simp only [hi, middle, BitVec.getLsbD_or, BitVec.getLsbD_and, hmask, BitVec.getLsbD_append,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', hj, h, ↓reduceIte,
        decide_true, Bool.true_and, Bool.and_true, Bool.false_and, Bool.or_false]
      simp [show ¬32 ≤ j by omega]
    · have hlt : j - 32 < 32 := by omega
      simp only [hi, BitVec.getLsbD_or, BitVec.getLsbD_and, hmask, BitVec.getLsbD_append,
        BitVec.getLsbD_shiftLeft, h, ↓reduceIte, decide_false, show 32 ≤ j by omega,
        decide_true, Bool.true_and, Bool.and_false, Bool.false_or]
      simp only [hj, BitVec.getLsbD_ofNat, hlt, show j - 32 < 64 by omega,
        decide_true, Bool.not_false, Bool.true_and]
  have hlow : raw.extractLsb' b 96 = middle ++ lo := by
    symm
    exact BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (rfl : b + 64 = b + 64)
  change lo.toNat + 2 ^ 64 * hi.toNat = _
  rw [quotient, carried_extract, show 20896 + 96 * i.val = b from rfl, hlow, hhi, ← hu]
  simp only [fullQuot, BitVec.toNat_append, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hb, Nat.or_comm (upper <<< 32), Nat.or_comm (middle.toNat <<< 64),
    nat_lor_eq_add_of_shift middle.isLt, nat_lor_eq_add_of_shift lo.isLt]
  omega

def cap (i : Fin 5) : Nat :=
  if h : i.val < 4 then qAuthCap ⟨i.val, h⟩ else qTopCap

abbrev rank (raw : Bytes SIG_BYTES) : Nat := tail raw / (popRadices.take 54).prod

def remainder (raw : Bytes SIG_BYTES) (i : Fin 4) : Nat :=
  popDigit (tail raw) ⟨50 + i.val, by omega⟩

def saltBit (raw : Bytes SIG_BYTES) : Fin 2 :=
  ⟨popDigit (tail raw) 44, by exact Nat.mod_lt _ (by decide)⟩

def parts (raw : Bytes SIG_BYTES) (hRank : rank raw < simplexCard)
    (hQuot : ∀ i, quotient raw i < cap i) : Parts where
  chains i := fromChain (chunks120 (unpackRegions raw).chainLo i)
    ((unpackRegions raw).chainBit120.extractLsb' i.val 1)
    (digit raw ⟨i.val, by have hi : i.val < 136 := i.isLt; omega⟩)
  merkles i := fromMerkle (chunks120 (unpackRegions raw).merkleLo i)
    (digit raw ⟨136 + i.val, by have hi : i.val < 36 := i.isLt; omega⟩)
  salt := fromChain (unpackRegions raw).saltLo (BitVec.ofFin (saltBit raw)) (digit raw 172)
  authQuot i := ⟨quotient raw ⟨i.val, by omega⟩, by simpa [cap, i.isLt] using hQuot ⟨i.val, by omega⟩⟩
  topQuot := ⟨quotient raw 4, hQuot 4⟩
  ctr i := qOf (unrankSimplex4 ⟨rank raw, hRank⟩) i * step i + remainder raw i

private theorem digit_mod (n : Nat) (i : Fin 173) :
    (n % 139 ^ 173) / 139 ^ i.val % 139 = n / 139 ^ i.val % 139 := by
  have h : i.val + (173 - i.val) = 173 := by omega
  have hp : (139 : Nat) ^ 173 = 139 ^ i.val * 139 ^ (173 - i.val) := by
    rw [← pow_add, h]
  rw [hp, Nat.mod_mul_right_div_self]
  apply Nat.mod_mod_of_dvd
  simpa only [pow_one] using (Nat.pow_dvd_pow 139 (by omega : 1 ≤ 173 - i.val))

private theorem allCaps (q : Fin 5 → Nat) :
    (∀ i, q i < cap i) ↔ q 0 < qAuthCap 0 ∧ q 1 < qAuthCap 1 ∧
      q 2 < qAuthCap 2 ∧ q 3 < qAuthCap 3 ∧ q 4 < qTopCap := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, h 4⟩
  · intro h i
    fin_cases i
    exacts [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]

private theorem decodedParts (raw : Bytes SIG_BYTES) (hr : tail raw < TAIL_LIMIT) :
    readParts (unpackRegions raw) (tailEquiv.symm ⟨tail raw, hr⟩) =
      if hq : ∀ i, quotient raw i < cap i then
        some (parts raw ((rank_valid _).mpr hr) hq)
      else none := by
  obtain ⟨hd, hbit, h0, h1, h2, h3, h4, hr0, hr1, hr2, hr3, hRank⟩ := wire_fields (tail raw) hr
  generalize tailEquiv.symm ⟨tail raw, hr⟩ = t at hd hbit h0 h1 h2 h3 h4 hr0 hr1 hr2 hr3 hRank ⊢
  obtain ⟨d, b, q0, q1, q2, q3, qt, r0, r1, r2, r3, rankField, ⟨⟩⟩ := t
  unfold readParts
  dsimp only
  have hg :
      fullQuot ((unpackRegions raw).carriedLo.extractLsb' (96 * (0 : Fin 5).val) 96) q0.val < qAuthCap 0 ∧
      fullQuot ((unpackRegions raw).carriedLo.extractLsb' (96 * (1 : Fin 5).val) 96) q1.val < qAuthCap 1 ∧
      fullQuot ((unpackRegions raw).carriedLo.extractLsb' (96 * (2 : Fin 5).val) 96) q2.val < qAuthCap 2 ∧
      fullQuot ((unpackRegions raw).carriedLo.extractLsb' (96 * (3 : Fin 5).val) 96) q3.val < qAuthCap 3 ∧
      fullQuot ((unpackRegions raw).carriedLo.extractLsb' (96 * (4 : Fin 5).val) 96) qt.val < qTopCap ↔
      ∀ i, quotient raw i < cap i := by
    rw [h0, h1, h2, h3, h4]
    exact (allCaps (quotient raw)).symm
  by_cases hq : ∀ i, quotient raw i < cap i
  · rw [dif_pos hq, dif_pos (hg.mpr hq)]
    congr 1
    congr 1
    · funext i
      congr 1
      apply Fin.ext
      change d.val / 139 ^ i.val % 139 = tail raw / 139 ^ i.val % 139
      rw [hd]
      exact digit_mod (tail raw) ⟨i.val, (i.isLt : i.val < 136).trans (by decide)⟩
    · funext i
      congr 1
      apply Fin.ext
      change d.val / 139 ^ (136 + i.val) % 139 = tail raw / 139 ^ (136 + i.val) % 139
      rw [hd]
      exact digit_mod (tail raw) ⟨136 + i.val, by have hi : i.val < 36 := i.isLt; omega⟩
    · congr 1
      · congr 1
        apply Fin.ext
        exact hbit
      · apply Fin.ext
        change d.val / 139 ^ (172 : Fin 173).val % 139 =
          tail raw / 139 ^ (172 : Fin 173).val % 139
        rw [hd]
        exact digit_mod _ _
    · funext i
      fin_cases i <;> apply Fin.ext
      · exact congrArg (fullQuot _) h0
      · exact congrArg (fullQuot _) h1
      · exact congrArg (fullQuot _) h2
      · exact congrArg (fullQuot _) h3
    · apply Fin.ext
      exact congrArg (fullQuot _) h4
    · funext i
      have he : rankField = ⟨rank raw, (rank_valid _).mpr hr⟩ := Fin.ext hRank
      rw [he]
      fin_cases i
      · exact congrArg (_ + ·) hr0
      · exact congrArg (_ + ·) hr1
      · exact congrArg (_ + ·) hr2
      · exact congrArg (_ + ·) hr3
  · rw [dif_neg hq, dif_neg (mt hg.mp hq)]

theorem valid (raw : Bytes SIG_BYTES) :
    (WireCodec.decodeSig raw).validTail = true ↔
      rank raw < simplexCard ∧ ∀ i, quotient raw i < cap i := by
  change (Wire.decodeSig raw).validTail = true ↔ _
  unfold Wire.decodeSig decodeParts parseTail rank
  by_cases hr : tail raw < TAIL_LIMIT
  · rw [dif_pos (show (unpackRegions raw).tail.toNat < TAIL_LIMIT from hr), Option.bind_some, decodedParts raw hr]
    by_cases hq : ∀ i, quotient raw i < cap i
    · rw [dif_pos hq]
      exact ⟨fun _ => ⟨(rank_valid _).mpr hr, hq⟩, fun _ => rfl⟩
    · rw [dif_neg hq]
      exact ⟨fun h => False.elim (Bool.noConfusion h), fun h => (hq h.2).elim⟩
  · rw [dif_neg (show ¬(unpackRegions raw).tail.toNat < TAIL_LIMIT from hr), Option.bind_none]
    exact ⟨fun h => False.elim (Bool.noConfusion h), fun h => (hr ((rank_valid _).mp h.1)).elim⟩

theorem parts_eq (raw : Bytes SIG_BYTES) (hr : rank raw < simplexCard)
    (hq : ∀ i, quotient raw i < cap i) :
    sigParts (WireCodec.decodeSig raw) = parts raw hr hq := by
  change sigParts (Wire.decodeSig raw) = _
  have h : tail raw < TAIL_LIMIT := (rank_valid _).mp hr
  unfold Wire.decodeSig decodeParts parseTail
  rw [dif_pos (show (unpackRegions raw).tail.toNat < TAIL_LIMIT from h),
    Option.bind_some, decodedParts raw h, dif_pos hq]
  exact sigParts_sigFromParts _ _

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeCodec
