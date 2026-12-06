import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.Codebook

/-! # The BGS digest fields used by both images -/

namespace ShrincsGolfCandidate.Bgs4.Machine.BgsSelectors

open ShrincsGolf.Riscv
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Machine.Base

/-- The forest index occupies the low lane, followed by the nine leaf indices. -/
def selectorWord (ans : BitVec 256) : Word :=
  (hMsgW1 ans <<< 5) ||| ((hMsgW1 ans >>> 45) &&& 15#64)

theorem uIdx_word (ans : BitVec 256) :
    (hMsgW1 ans >>> 45) &&& 15#64 = BitVec.ofNat 64 (extractUIdx ans).val := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (15#64 : Word).toNat = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  unfold hMsgW1 extractUIdx
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.reducePow]
  omega

private theorem selectorWord_nat (ans : BitVec 256) :
    (selectorWord ans).toNat = (extractUIdx ans).val + 32 * ((hMsgW1 ans).toNat % 2 ^ 59) := by
  let w := (hMsgW1 ans).toNat % 2 ^ 59
  have hw : w < 2 ^ 59 := Nat.mod_lt _ (by decide)
  have hu : (extractUIdx ans).val < 16 := (extractUIdx ans).isLt
  have hs : hMsgW1 ans <<< 5 = BitVec.ofNat 64 w <<< 5 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.reducePow]
    dsimp only [w]
    omega
  unfold selectorWord
  rw [hs, uIdx_word, BitVec.or_comm, bv_or_shift_eq_add (by omega) (by decide) (by omega),
    bv_ofNat_toNat_of_lt (by omega)]
  omega

theorem selector_top (ans : BitVec 256) :
    selectorWord ans &&& 15#64 = BitVec.ofNat 64 (extractUIdx ans).val := by
  apply BitVec.eq_of_toNat_eq
  have hu : (extractUIdx ans).val < 16 := (extractUIdx ans).isLt
  rw [BitVec.toNat_and, selectorWord_nat, show (15#64 : Word).toNat = 2 ^ 4 - 1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod, bv_ofNat_toNat_of_lt (by omega)]
  omega

theorem selector_leaf (ans : BitVec 256) (j : Fin BGS_R) :
    (selectorWord ans >>> (5 * j.val + 5)) &&& 31#64 = BitVec.ofNat 64 (extractLeaf ans j).val := by
  apply BitVec.eq_of_toNat_eq
  have hu : (extractUIdx ans).val < 16 := (extractUIdx ans).isLt
  have hj : j.val < 9 := j.isLt
  have hlf : (extractLeaf ans j).val < 32 := (extractLeaf ans j).isLt
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, selectorWord_nat,
    show (31#64 : Word).toNat = 2 ^ 5 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
    bv_ofNat_toNat_of_lt (by omega)]
  unfold hMsgW1 extractLeaf
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  generalize j.val = k at hj ⊢
  interval_cases k <;> simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] <;> omega

private theorem owner_mod (gd : GoodDigest) (j : Nat) (hj : j < 9) :
    bgsOwnerAt gd.uIdx.val gd.leaves j % 4 =
      if h : j = 0 then gd.uIdx.val % 4 else (gd.leaves ⟨j - 1, by unfold BGS_R; omega⟩).val % 4 := by
  cases j with
  | zero => rfl
  | succ j =>
    have hj' : j < BGS_R := by unfold BGS_R; omega
    simp [bgsOwnerAt, BGS_F, BGS_T, hj', Nat.add_mod, Nat.mul_mod]

theorem selector_owner (ans : BitVec 256) (gd : GoodDigest)
    (hu : gd.uIdx = extractUIdx ans) (hl : gd.leaves = extractLeaf ans)
    (r : Nat) (hr : 0 < r) (hr9 : r < 9) :
    let lane := selectorWord ans >>> (5 * (r - 1))
    ((lane &&& 3#64) <<< 5) ||| ((lane >>> 5) &&& 31#64) =
      BitVec.ofNat 64 (bgsOwnerAt gd.uIdx.val gd.leaves r) := by
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
  have hj : j < BGS_R := by unfold BGS_R; omega
  have sp (a b : Nat) : (selectorWord ans >>> a) >>> b = selectorWord ans >>> (a + b) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_add]
  have low :
      (selectorWord ans >>> (5 * j)) &&& 3#64 =
        BitVec.ofNat 64 (bgsOwnerAt gd.uIdx.val gd.leaves j % 4) := by
    rw [owner_mod gd j (by omega)]
    by_cases hz : j = 0
    · subst j
      simp only [Nat.mul_zero, BitVec.ushiftRight_zero, dite_true]
      have h := congrArg BitVec.toNat (selector_top ans)
      have hd : (extractUIdx ans).val < 16 := (extractUIdx ans).isLt
      rw [hu]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat,
        show (3#64 : Word).toNat = 2 ^ 2 - 1 by rfl,
        show (15#64 : Word).toNat = 2 ^ 4 - 1 by rfl,
        Nat.and_two_pow_sub_one_eq_mod] at h ⊢
      omega
    · have h := congrArg BitVec.toNat (selector_leaf ans ⟨j - 1, by unfold BGS_R; omega⟩)
      rw [show 5 * (j - 1) + 5 = 5 * j by omega] at h
      rw [dif_neg hz, hl]
      apply BitVec.eq_of_toNat_eq
      have hd : (extractLeaf ans ⟨j - 1, by unfold BGS_R; omega⟩).val < 32 := (extractLeaf ans _).isLt
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat,
        show (3#64 : Word).toNat = 2 ^ 2 - 1 by rfl,
        show (31#64 : Word).toNat = 2 ^ 5 - 1 by rfl,
        Nat.and_two_pow_sub_one_eq_mod] at h ⊢
      omega
  simp only [Nat.add_sub_cancel]
  rw [low, sp, selector_leaf ans ⟨j, hj⟩, ← hl, BitVec.or_comm,
    bv_or_shift_eq_add (k := 5) (gd.leaves ⟨j, hj⟩).isLt (by decide) (by omega)]
  rw [bgsOwnerAt, dif_pos hj]
  rw [Nat.add_comm]
  rfl

end ShrincsGolfCandidate.Bgs4.Machine.BgsSelectors
