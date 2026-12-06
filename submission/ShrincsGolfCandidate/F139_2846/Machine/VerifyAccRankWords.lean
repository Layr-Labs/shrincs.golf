import ShrincsGolfCandidate.F139_2846.Machine.VerifyTopWords
import ShrincsGolfCandidate.F139_2846.Machine.WotsRank

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankWords

open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Machine.Base

/-- Interpret the two argument or result registers of an RV64 double word. -/
def pair (s : MachineState) (low high : Reg) : BitVec 128 :=
  s.getReg high ++ s.getReg low

def less (l h l' h' : Word) : Bool :=
  if h = h' then l.ult l' else h.ult h'

theorem pair_toNat (l h : Word) : (h ++ l).toNat = l.toNat + h.toNat * 2 ^ 64 := by
  rw [BitVec.toNat_append, Nat.or_comm, nat_lor_eq_add_of_shift l.isLt]

theorem less_eq (l h l' h' : Word) : less l h l' h' = (h ++ l).ult (h' ++ l') := by
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.ult_iff_toNat_lt, pair_toNat, pair_toNat]
  have hl := l.isLt
  have hl' := l'.isLt
  unfold less
  split
  · rename_i he
    rw [he, BitVec.ult_iff_toNat_lt]
    omega
  · rename_i he
    rw [BitVec.ult_iff_toNat_lt]
    have hn : h.toNat ≠ h'.toNat := fun e => he (BitVec.eq_of_toNat_eq e)
    omega

/-- The subtracted low word also determines the borrow charged to the high word. -/
theorem sub_pair (l h l' h' : Word) :
    (h - h' - (if l.ult l' then 1#64 else 0#64)) ++ (l - l') = (h ++ l) - (h' ++ l') := by
  apply BitVec.eq_of_toNat_eq
  rw [pair_toNat, BitVec.toNat_sub (x := h ++ l), pair_toNat, pair_toNat]
  simp only [BitVec.toNat_sub]
  have ha := l.isLt
  have hb := l'.isLt
  have hc := h.isLt
  have hd := h'.isLt
  by_cases e : l.toNat < l'.toNat
  · rw [if_pos (BitVec.ult_iff_toNat_lt.mpr e)]
    simp only [BitVec.toNat_ofNat]
    omega
  · rw [if_neg (mt BitVec.ult_iff_toNat_lt.mp e)]
    simp only [BitVec.toNat_ofNat]
    omega

theorem shift_right (l h : Word) :
    (h >>> 1) ++ ((l >>> 1) ||| (h <<< 63)) = (h ++ l) >>> 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hb : i < 64
  · rw [BitVec.getLsbD_append, if_pos hb]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_append, hb, decide_true, Bool.true_and]
    by_cases h63 : i < 63
    · simp only [h63, show 1 + i < 64 by omega, if_true, decide_true, Bool.not_true, Bool.false_and, Bool.or_false]
    · have he : i = 63 := by omega
      subst i
      simp
  · rw [BitVec.getLsbD_append, if_neg hb]
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, show ¬ 1 + i < 64 by omega,
      if_false, show 1 + i - 64 = 1 + (i - 64) by omega]

theorem shift_left (l h : Word) :
    ((h <<< 16) ||| (l >>> 48)) ++ (l <<< 16) = (h ++ l) <<< 16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hb : i < 64
  · rw [BitVec.getLsbD_append, if_pos hb]
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append, hb, hi, show i - 16 < 64 by omega,
      if_true, decide_true, Bool.true_and]
  · have h16 : ¬ i < 16 := by omega
    rw [BitVec.getLsbD_append, if_neg hb]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_append, h16, hi, decide_true, decide_false, Bool.true_and, Bool.not_false]
    by_cases hh : i < 80
    · simp only [show i - 64 < 16 by omega, show i - 16 < 64 by omega,
        show 48 + (i - 64) = i - 16 by omega, if_true, decide_true,
        Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_or]
    · have hz : l.getLsbD (48 + (i - 64)) = false :=
        BitVec.getLsbD_of_ge l _ (by omega)
      simp only [show i - 64 < 64 by omega, show ¬ i - 64 < 16 by omega,
        show ¬ i - 16 < 64 by omega, show i - 64 - 16 = i - 16 - 64 by omega, hz,
        if_false, decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.or_false]

/-- Mask both halves of the subtractor to zero when it is larger than the dividend. -/
def reduceOnce (n m : BitVec 128) : BitVec 128 :=
  if n.ult m then n else n - m

theorem masked_sub (l h l' h' : Word) :
    let mask : Word := (if less l h l' h' then 1 else 0) - 1
    let x := mask &&& l'
    let y := mask &&& h'
    (h - y - (if l.ult x then 1#64 else 0#64)) ++ (l - x) =
      reduceOnce (h ++ l) (h' ++ l') := by
  rw [reduceOnce, ← less_eq]
  cases hc : less l h l' h'
  · simp only [Bool.false_eq_true, if_false]
    rw [show (0 : Word) - 1 = BitVec.allOnes 64 by rfl]
    simp only [BitVec.allOnes_and]
    exact sub_pair l h l' h'
  · simp only [if_true, BitVec.sub_self, BitVec.zero_and, BitVec.sub_zero]
    rw [show l.ult 0#64 = false from Bool.eq_false_iff.mpr (by simp [BitVec.ult_iff_toNat_lt])]
    simp only [Bool.false_eq_true, if_false, BitVec.sub_zero]

theorem reduceOnce_ofNat (n m : Nat) (hn : n < 2 ^ 128) (hm : m < 2 ^ 128) :
    reduceOnce (BitVec.ofNat 128 n) (BitVec.ofNat 128 m) =
      BitVec.ofNat 128 (if m ≤ n then n - m else n) := by
  have hc : (BitVec.ofNat 128 n).ult (BitVec.ofNat 128 m) = true ↔ n < m := by
    rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm]
  unfold reduceOnce
  by_cases h : m ≤ n
  · have he : ¬ (BitVec.ofNat 128 n).ult (BitVec.ofNat 128 m) = true :=
      mt hc.mp (Nat.not_lt.mpr h)
    rw [if_pos h, if_neg he]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm,
      show 2 ^ 128 - m + n = (n - m) + 2 ^ 128 by omega, Nat.add_mod_right]
  · rw [if_neg h, if_pos (hc.mpr (by omega))]

theorem shift_right_ofNat (m : Nat) (hm : m < 2 ^ 128) :
    BitVec.ofNat 128 m >>> 1 = BitVec.ofNat 128 (m / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt (by omega : m / 2 < 2 ^ 128)]

theorem shift_left_ofNat (m : Nat) :
    BitVec.ofNat 128 m <<< 16 = BitVec.ofNat 128 (m * 2 ^ 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

theorem answer_pair (a : BitVec 256) :
    a.extractLsb' 64 64 ++ a.extractLsb' 0 64 = BitVec.ofNat 128 (lo128 a) := by
  change _ = BitVec.ofNat 128 (a.extractLsb' 0 128).toNat
  rw [BitVec.ofNat_toNat]
  change _ = a.extractLsb' 0 128
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < 64
  · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hi, h,
      if_true, decide_true, Bool.true_and, Nat.zero_add]
  · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hi, h,
      show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega,
      if_false, decide_true, Bool.true_and, Nat.zero_add]

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankWords
