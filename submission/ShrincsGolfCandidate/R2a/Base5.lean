import Mathlib.Tactic.Ring
import ShrincsGolfCandidate.R2a.Params

/-!
181 base-5 digits, packed least-significant digit first.

Six limbs hold 27 digits in 63 bits. The last limb holds 19 digits in 45 bits.
`5^27 < 2^63` and `5^19 < 2^45`, so a canonical limb is one integer below `5^k`.
-/

namespace ShrincsGolfCandidate.R2a.Base5

open ShrincsGolfCandidate.R2a.Params

def packLimb : (k : Nat) → (Fin k → Fin 5) → Nat
  | 0, _ => 0
  | k + 1, d => (d 0).val + 5 * packLimb k (Fin.tail d)

def unpackDigit (v i : Nat) : Fin 5 :=
  ⟨(v / 5 ^ i) % 5, Nat.mod_lt _ (by decide)⟩

def unpackLimb (k : Nat) (v : Nat) : Fin k → Fin 5 :=
  fun i => unpackDigit v i.val

theorem packLimb_lt : ∀ (k : Nat) (d : Fin k → Fin 5), packLimb k d < 5 ^ k
  | 0, _ => by simp [packLimb]
  | k + 1, d => by
    rw [packLimb, pow_succ]
    have h0 : (d 0).val ≤ 4 := Nat.lt_succ_iff.mp (d 0).isLt
    have hr := packLimb_lt k (Fin.tail d)
    calc
      (d 0).val + 5 * packLimb k (Fin.tail d) ≤ 4 + 5 * packLimb k (Fin.tail d) :=
        Nat.add_le_add_right h0 _
      _ < 5 + 5 * packLimb k (Fin.tail d) := by omega
      _ = 5 * (packLimb k (Fin.tail d) + 1) := by ring
      _ ≤ 5 * 5 ^ k := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hr)
      _ = 5 ^ k * 5 := Nat.mul_comm _ _

theorem unpack_packLimb (k : Nat) (d : Fin k → Fin 5) (i : Fin k) :
    (packLimb k d / 5 ^ i.val) % 5 = (d i).val := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      have h0 : (d 0).val < 5 := (d 0).isLt
      simp only [packLimb, Fin.val_zero, pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ i =>
      have h0 : (d 0).val < 5 := (d 0).isLt
      simp only [packLimb, Fin.val_succ]
      have h5 : ((d 0).val + 5 * packLimb k (Fin.tail d)) / 5 =
          packLimb k (Fin.tail d) := by
        rw [Nat.mul_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 5),
          Nat.div_eq_of_lt h0, Nat.zero_add]
      have hdiv : ((d 0).val + 5 * packLimb k (Fin.tail d)) / 5 ^ (i.val + 1) =
          packLimb k (Fin.tail d) / 5 ^ i.val := by
        rw [pow_succ, Nat.mul_comm (5 ^ i.val) 5, ← Nat.div_div_eq_div_mul, h5]
      rw [hdiv]
      simpa [Fin.tail] using ih (Fin.tail d) i

theorem pack_unpackLimb (k v : Nat) (hv : v < 5 ^ k) :
    packLimb k (unpackLimb k v) = v := by
  induction k generalizing v with
  | zero =>
    simp [packLimb] at hv ⊢
    omega
  | succ k ih =>
    rw [pow_succ, Nat.mul_comm] at hv
    have hdiv : v / 5 < 5 ^ k := Nat.div_lt_of_lt_mul hv
    rw [packLimb]
    have h0 : (unpackLimb (k + 1) v 0).val = v % 5 := by
      simp [unpackLimb, unpackDigit, pow_zero, Nat.div_one]
    have htail : Fin.tail (unpackLimb (k + 1) v) = unpackLimb k (v / 5) := by
      funext i
      simp [Fin.tail, unpackLimb, unpackDigit, Fin.val_succ, pow_succ, Nat.div_div_eq_div_mul,
        Nat.mul_comm]
    rw [h0, htail, ih (v / 5) hdiv, Nat.mod_add_div]

def groupLen (i : Fin 7) : Nat := if i.val = 6 then 19 else 27

def groupWidth (i : Fin 7) : Nat := if i.val = 6 then 45 else 63

def groupStart (i : Fin 7) : Nat := if i.val = 6 then 162 else i.val * 27

theorem groupStart_lt (i : Fin 7) (j : Fin (groupLen i)) :
    groupStart i + j.val < 181 := by
  fin_cases i <;> fin_cases j <;> decide

def groupIndex (i : Fin 7) (j : Fin (groupLen i)) : Fin 181 :=
  ⟨groupStart i + j.val, groupStart_lt i j⟩

def packGroup (d : Fin 181 → Fin 5) (i : Fin 7) : Nat :=
  packLimb (groupLen i) (fun j => d (groupIndex i j))

theorem five_pow_width : 5 ^ 27 < 2 ^ 63 ∧ 5 ^ 19 < 2 ^ 45 := by decide

theorem packGroup_lt (d : Fin 181 → Fin 5) (i : Fin 7) :
    packGroup d i < 5 ^ groupLen i :=
  packLimb_lt _ _

theorem packGroup_width (d : Fin 181 → Fin 5) (i : Fin 7) :
    packGroup d i < 2 ^ groupWidth i := by
  have h := packGroup_lt d i
  fin_cases i <;> simp [groupLen, groupWidth] at h ⊢ <;>
    exact lt_trans h (by decide)

def which (n : Fin 181) : Fin 7 :=
  if h : n.val < 162 then ⟨n.val / 27, by omega⟩ else ⟨6, by decide⟩

def whichPos (n : Fin 181) : Nat :=
  if n.val < 162 then n.val % 27 else n.val - 162

theorem whichPos_lt (n : Fin 181) : whichPos n < groupLen (which n) := by
  fin_cases n <;> decide

theorem locate (n : Fin 181) :
    groupIndex (which n) ⟨whichPos n, whichPos_lt n⟩ = n := by
  fin_cases n <;> decide

def unpackGroups (limbs : Fin 7 → Nat) (n : Fin 181) : Fin 5 :=
  unpackDigit (limbs (which n)) (whichPos n)

theorem unpack_pack (d : Fin 181 → Fin 5) :
    unpackGroups (fun i => packGroup d i) = d := by
  funext n
  apply Fin.ext
  have hdigit := unpack_packLimb (groupLen (which n))
    (fun j => d (groupIndex (which n) j)) ⟨whichPos n, whichPos_lt n⟩
  simp only [unpackGroups, unpackDigit, packGroup]
  rw [hdigit]
  simp [locate]

theorem which_groupIndex (i : Fin 7) (j : Fin (groupLen i)) :
    which (groupIndex i j) = i := by
  fin_cases i <;> fin_cases j <;> decide

theorem whichPos_groupIndex (i : Fin 7) (j : Fin (groupLen i)) :
    whichPos (groupIndex i j) = j.val := by
  fin_cases i <;> fin_cases j <;> decide

theorem pack_unpack (limbs : Fin 7 → Nat) (h : ∀ i, limbs i < 5 ^ groupLen i) (i : Fin 7) :
    packGroup (unpackGroups limbs) i = limbs i := by
  have hfun : (fun j : Fin (groupLen i) => unpackGroups limbs (groupIndex i j)) =
      unpackLimb (groupLen i) (limbs i) := by
    funext j
    simp [unpackGroups, unpackLimb, which_groupIndex, whichPos_groupIndex]
  simpa [packGroup, hfun] using pack_unpackLimb (groupLen i) (limbs i) (h i)

end ShrincsGolfCandidate.R2a.Base5
