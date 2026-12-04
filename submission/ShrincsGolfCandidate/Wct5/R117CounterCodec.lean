import Std

namespace ShrincsGolfCandidate.Wct5.R117CounterCodec

private def packHi : (k : Nat) → (Fin k → Nat) → Nat → Nat
  | 0, _, tail => tail
  | k+1, digits, tail => digits 0 + 120 * packHi k (fun i => digits i.succ) tail

private def digit : (k : Nat) → Nat → Fin k → Nat
  | 0, _ => Fin.elim0
  | k+1, n => Fin.cases (n % 120) (digit k (n / 120))

private def tail : Nat → Nat → Nat
  | 0, n => n
  | k+1, n => tail k (n / 120)

private theorem digit_lt (k n : Nat) (i : Fin k) : digit k n i < 120 := by
  induction k generalizing n with
  | zero => exact Fin.elim0 i
  | succ k ih => exact Fin.cases (Nat.mod_lt n (by decide)) (ih (n/120)) i

private theorem packHi_split (k n : Nat) : packHi k (digit k n) (tail k n) = n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [packHi, digit, tail, Fin.cases_zero, Fin.cases_succ, ih, Nat.mod_add_div]

private theorem digit_packHi (k : Nat) (d : Fin k → Nat) (t : Nat) (hd : ∀ i, d i < 120) :
    digit k (packHi k d t) = d := by
  induction k with
  | zero => funext i; exact Fin.elim0 i
  | succ k ih =>
    funext i; refine Fin.cases ?_ (fun j => ?_) i
    · exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt (hd 0))
    · simp only [packHi, digit, Fin.cases_succ, Nat.add_mul_div_left _ _ (by decide : 0 < 120),
        Nat.div_eq_of_lt (hd 0), Nat.zero_add, ih _ (fun j => hd j.succ)]

private theorem tail_packHi (k : Nat) (d : Fin k → Nat) (t : Nat) (hd : ∀ i, d i < 120) :
    tail k (packHi k d t) = t := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [packHi, tail, Nat.add_mul_div_left _ _ (by decide : 0 < 120),
      Nat.div_eq_of_lt (hd 0), Nat.zero_add, ih _ (fun j => hd j.succ)]

private theorem packHi_lt (k : Nat) (d : Fin k → Nat) {t tmax : Nat}
    (hd : ∀ i, d i < 120) (ht : t < tmax) : packHi k d t < tmax * 120^k := by
  induction k with
  | zero => simpa [packHi] using ht
  | succ k ih =>
    have h := ih (fun i => d i.succ) (fun i => hd i.succ)
    have e : tmax * 120^(k+1) = (tmax * 120^k) * 120 := by rw [Nat.pow_succ, Nat.mul_assoc]
    rw [packHi, e]; have := hd 0; omega

/-- Upper digits, least-significant radix-120 digit first (HT0 to HT4). -/
def high (f : BitVec 28) (ht : Fin 5 → BitVec 24) : Nat :=
  packHi 5 (fun i => (ht i).toNat / 65536) (f.toNat / 65536)

def Fits (f : BitVec 28) (ht : Fin 5 → BitVec 24) : Prop :=
  f.toNat < 702 * 65536 ∧ ∀ i, (ht i).toNat < 120 * 65536

theorem high_lt {f : BitVec 28} {ht : Fin 5 → BitVec 24} (fits : Fits f ht) : high f ht < 2^45 := by
  have h := packHi_lt 5 (fun i => (ht i).toNat / 65536) (t := f.toNat / 65536) (tmax := 702)
    (fun i => Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using fits.2 i))
    (Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using fits.1))
  exact Nat.lt_of_lt_of_le h (by decide)

/-- Relative offset within the public 141-bit counter field (45-bit mixed-radix high part). -/
def counterBit (f : BitVec 28) (ht : Fin 5 → BitVec 24) (i : Nat) : Bool :=
  if i < 45 then (BitVec.ofNat 45 (high f ht)).getLsbD i
  else if i < 61 then f.getLsbD (i-45)
  else if h : (i-61)/16 < 5 then (ht ⟨(i-61)/16,h⟩).getLsbD ((i-61)%16) else false

private def fromParts (width high low : Nat) : BitVec width := BitVec.ofNat width (low + 65536 * high)

def ftsFrom (hi : BitVec 45) (lo : BitVec 16) : BitVec 28 := fromParts 28 (tail 5 hi.toNat) lo.toNat

def htFrom (hi : BitVec 45) (lo : Fin 5 → BitVec 16) (i : Fin 5) : BitVec 24 :=
  fromParts 24 (digit 5 hi.toNat i) (lo i).toNat

private theorem tail_lt_4096 (hi : BitVec 45) : tail 5 hi.toNat < 4096 := by
  have := hi.isLt; simp only [tail]; omega

private theorem ftsFrom_toNat (hi : BitVec 45) (lo : BitVec 16) :
    (ftsFrom hi lo).toNat = lo.toNat + 65536 * tail 5 hi.toNat := by
  rw [ftsFrom, fromParts, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := lo.isLt; have := tail_lt_4096 hi; omega

private theorem htFrom_toNat (hi : BitVec 45) (lo : Fin 5 → BitVec 16) (i : Fin 5) :
    (htFrom hi lo i).toNat = (lo i).toNat + 65536 * digit 5 hi.toNat i := by
  rw [htFrom, fromParts, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := (lo i).isLt; have := digit_lt 5 hi.toNat i; omega

theorem high_from (hi : BitVec 45) (loF : BitVec 16) (loH : Fin 5 → BitVec 16) :
    high (ftsFrom hi loF) (htFrom hi loH) = hi.toNat := by
  have hf : (ftsFrom hi loF).toNat / 65536 = tail 5 hi.toNat := by
    rw [ftsFrom_toNat]; have := loF.isLt; omega
  have hh : (fun i => (htFrom hi loH i).toNat / 65536) = digit 5 hi.toNat := by
    funext i; rw [htFrom_toNat]; have := (loH i).isLt; omega
  rw [high, hf, hh, packHi_split]

theorem low_ftsFrom (hi : BitVec 45) (lo : BitVec 16) : (ftsFrom hi lo).extractLsb' 0 16 = lo := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, ftsFrom_toNat]
  have := lo.isLt; omega

theorem low_htFrom (hi : BitVec 45) (lo : Fin 5 → BitVec 16) (i : Fin 5) :
    (htFrom hi lo i).extractLsb' 0 16 = lo i := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, htFrom_toNat]
  have := (lo i).isLt; omega

theorem ftsFrom_high {f : BitVec 28} {ht : Fin 5 → BitVec 24} (fits : Fits f ht) :
    ftsFrom (BitVec.ofNat 45 (high f ht)) (f.extractLsb' 0 16) = f := by
  apply BitVec.eq_of_toNat_eq
  rw [ftsFrom_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (high_lt fits)]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, high]
  rw [tail_packHi _ _ _ (fun i => Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using fits.2 i))]
  exact Nat.mod_add_div _ _

theorem htFrom_high {f : BitVec 28} {ht : Fin 5 → BitVec 24} (fits : Fits f ht) (i : Fin 5) :
    htFrom (BitVec.ofNat 45 (high f ht)) (fun j => (ht j).extractLsb' 0 16) i = ht i := by
  apply BitVec.eq_of_toNat_eq
  rw [htFrom_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (high_lt fits)]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, high]
  rw [digit_packHi _ _ _ (fun j => Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using fits.2 j))]
  exact Nat.mod_add_div _ _

end ShrincsGolfCandidate.Wct5.R117CounterCodec
