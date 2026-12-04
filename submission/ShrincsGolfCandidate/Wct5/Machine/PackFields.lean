import ShrincsGolfCandidate.Wct5.Machine.PackWords
import ShrincsGolfCandidate.Wct5.R117CounterCodec

namespace ShrincsGolfCandidate.Wct5.Machine.PackFields
open ShrincsGolfCandidate.Wct5.Machine.PackWords
open ShrincsGolfCandidate.Wct5.R117CounterCodec

private theorem mask8 (i : Nat) (h : i < 64) : (255#64)[i] = decide (i < 8) :=
  (by decide : ∀ t : Fin 64, (255#64)[t.val]'t.isLt = decide (t.val < 8)) ⟨i,h⟩

private theorem mask16 (i : Nat) (h : i < 64) : (65535#64)[i] = decide (i < 16) :=
  (by decide : ∀ t : Fin 64, (65535#64)[t.val]'t.isLt = decide (t.val < 16)) ⟨i,h⟩

/-- Prove fixed slices equal by reducing their bit indices in the kernel. -/
local macro "slice_bits" : tactic => `(tactic|
  (apply BitVec.eq_of_getLsbD_eq
   intro i hi
   interval_cases i <;> first | rfl | norm_num [mask8,mask16]))

/-- Byte j of HT counter l in the three little-endian input words. -/
def oldHtByte (a b c : BitVec 64) (l : Fin 5) (j : Nat) : BitVec 8 :=
  let k := 6 + 3 * l.val + j
  if k < 8 then a.extractLsb' (8 * k) 8
  else if k < 16 then b.extractLsb' (8 * (k - 8)) 8
  else c.extractLsb' (8 * (k - 16)) 8

private theorem highDigit24 (x : BitVec 24) :
    BitVec.ofNat 64 (x.toNat / 65536) = (x.extractLsb' 16 8).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth_of_le (by decide), BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]
  have h := x.isLt
  omega

private theorem highDigit28 (x : BitVec 28) :
    BitVec.ofNat 64 (x.toNat / 65536) = (x.extractLsb' 16 12).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth_of_le (by decide), BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]
  have h := x.isLt
  omega

private theorem highPart_eq (a b c : BitVec 64) (f : BitVec 28) (ht : Fin 5 → BitVec 24)
    (hf : a.extractLsb' 20 28 = f)
    (hh : ∀ l j, j < 3 → oldHtByte a b c l j = (ht l).extractLsb' (8*j) 8) :
    BitVec.ofNat 64 (high f ht) = highPart a b c := by
  have digitEq (l : Fin 5) : BitVec.ofNat 64 ((ht l).toNat / 65536) =
      (oldHtByte a b c l 2).setWidth 64 := by
    rw [highDigit24, hh l 2 (by decide)]
  have hf' : BitVec.ofNat 64 (f.toNat / 65536) = (a <<< 16) >>> 52 := by
    rw [highDigit28, ← hf]
    slice_bits
  have h0 : (oldHtByte a b c 0 2).setWidth 64 = b &&& 255#64 := by
    change (b.extractLsb' 0 8).setWidth 64 = _; slice_bits
  have h1 : (oldHtByte a b c 1 2).setWidth 64 = (b >>> 24) &&& 255#64 := by
    change (b.extractLsb' 24 8).setWidth 64 = _; slice_bits
  have h2 : (oldHtByte a b c 2 2).setWidth 64 = (b >>> 48) &&& 255#64 := by
    change (b.extractLsb' 48 8).setWidth 64 = _; slice_bits
  have h3 : (oldHtByte a b c 3 2).setWidth 64 = (c >>> 8) &&& 255#64 := by
    change (c.extractLsb' 8 8).setWidth 64 = _; slice_bits
  have h4 : (oldHtByte a b c 4 2).setWidth 64 = (c >>> 32) &&& 255#64 := by
    change (c.extractLsb' 32 8).setWidth 64 = _; slice_bits
  change BitVec.ofNat 64 ((ht 0).toNat / 65536 + 120 * ((ht 1).toNat / 65536
    + 120 * ((ht 2).toNat / 65536 + 120 * ((ht 3).toNat / 65536
    + 120 * ((ht 4).toNat / 65536 + 120 * (f.toNat / 65536)))))) = _
  simp only [BitVec.ofNat_add, BitVec.ofNat_mul, digitEq, hf', h0, h1, h2, h3, h4, highPart]
  ac_rfl

private theorem slice_bit {w n : Nat} (x : BitVec w) (s i : Nat) (hi : i < n) :
    (x.extractLsb' s n).getLsbD i = x.getLsbD (s+i) := by
  simp [hi]

theorem word0_prefix (a b c : BitVec 64) (i : Nat) (hi : i < 20) :
    (word0 a b c).getLsbD i = a.getLsbD i := by
  have heq : (word0 a b c).extractLsb' 0 20 = a.extractLsb' 0 20 := by
    unfold word0
    generalize highPart a b c = z
    slice_bits
  simpa only [slice_bit _ _ _ hi, Nat.zero_add] using congrArg (·.getLsbD i) heq

private def lowHtWord (a b c : BitVec 64) (l : Fin 5) : BitVec 16 :=
  if l.val < 3 then (word1 a b).extractLsb' (16 + 16*l.val) 16
  else (word2 b c).extractLsb' (16*(l.val-3)) 16

private theorem lowHtWord_eq (a b c : BitVec 64) (ht : Fin 5 → BitVec 24)
    (hh : ∀ l j, j < 3 → oldHtByte a b c l j = (ht l).extractLsb' (8*j) 8)
    (l : Fin 5) : lowHtWord a b c l = (ht l).extractLsb' 0 16 := by
  have sliceEq (j : Nat) (hj : j < 2) :
      (lowHtWord a b c l).extractLsb' (8*j) 8 = oldHtByte a b c l j := by
    fin_cases l <;> interval_cases j <;> norm_num [oldHtByte,lowHtWord,word1,word2] <;> slice_bits
  have lo := (sliceEq 0 (by decide)).trans (hh l 0 (by decide))
  have hi := (sliceEq 1 (by decide)).trans (hh l 1 (by decide))
  apply BitVec.eq_of_getLsbD_eq
  intro i ilt
  rw [slice_bit _ _ _ ilt, Nat.zero_add]
  by_cases h : i < 8
  · simpa only [slice_bit _ _ _ h, Nat.mul_zero, Nat.zero_add] using congrArg (·.getLsbD i) lo
  · have h' : i-8 < 8 := by omega
    simpa only [slice_bit _ _ _ h', Nat.mul_one, show 8+(i-8)=i by omega] using
      congrArg (·.getLsbD (i-8)) hi

/-- All the counter bits in the exact three words written by the signer epilogue. -/
theorem counterBit_words (a b c : BitVec 64) (f : BitVec 28) (ht : Fin 5 → BitVec 24)
    (hf : a.extractLsb' 20 28 = f)
    (hh : ∀ l j, j < 3 → oldHtByte a b c l j = (ht l).extractLsb' (8*j) 8)
    (j : Nat) (hj : j < 140) :
    counterBit f ht j =
      if j < 44 then (word0 a b c).getLsbD (20+j)
      else if j < 108 then (word1 a b).getLsbD (j-44)
      else (word2 b c).getLsbD (j-108) := by
  by_cases h44 : j < 44
  · simp only [counterBit, if_pos h44]
    have hw : (word0 a b c).extractLsb' 20 44 = (highPart a b c).setWidth 44 := by
      unfold word0
      generalize highPart a b c = z
      slice_bits
    rw [← slice_bit (word0 a b c) 20 j h44, hw, ← highPart_eq a b c f ht hf hh,
      BitVec.setWidth_ofNat_of_le (by decide)]
  · simp only [counterBit, if_neg h44]
    by_cases h60 : j < 60
    · simp only [if_pos h60, if_pos (show j < 108 by omega)]
      have hw : (word1 a b).extractLsb' 0 16 = f.extractLsb' 0 16 := by
        rw [← hf]; unfold word1; slice_bits
      have hj' : j - 44 < 16 := by omega
      simpa only [slice_bit _ _ _ hj', Nat.zero_add] using
        congrArg (·.getLsbD (j-44)) hw.symm
    · have hindex : (j-60)/16 < 5 := by omega
      let l : Fin 5 := ⟨(j-60)/16,hindex⟩
      let bit := (j-60)%16
      have hbit : bit < 16 := Nat.mod_lt _ (by decide)
      have heq := congrArg (·.getLsbD bit) (lowHtWord_eq a b c ht hh l).symm
      simp only [slice_bit _ _ _ hbit, Nat.zero_add] at heq
      simp only [if_neg h60, dif_pos hindex]
      change (ht l).getLsbD bit = _
      by_cases h108 : j < 108
      · have hl : l.val < 3 := by dsimp [l]; omega
        have hoff : 16 + 16 * l.val + bit = j-44 := by dsimp [bit,l]; omega
        simpa only [if_pos h108, lowHtWord, if_pos hl, slice_bit _ _ _ hbit, hoff] using heq
      · have hl : ¬ l.val < 3 := by dsimp [l]; omega
        have hoff : 16 * (l.val-3) + bit = j-108 := by dsimp [bit,l]; omega
        simpa only [if_neg h108, lowHtWord, if_neg hl, slice_bit _ _ _ hbit, hoff] using heq

end ShrincsGolfCandidate.Wct5.Machine.PackFields
