import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrank

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdf

open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrank (cumulative)
open private ways ways_eq_card fastChoose from ShrincsGolfCandidate.F139_2846.Digits
open BigOperators

private def sumDigits {w k : Nat} (f : Fin k → Fin w) : Nat := ∑ i, (f i).val

/-- Count suffixes whose digit sum is strictly below the bound. -/
noncomputable def count (w k e : Nat) : Nat := Fintype.card {f : Fin k → Fin w // sumDigits f < e}

theorem count_le_pow (w k e : Nat) : count w k e ≤ w ^ k := by
  unfold count
  have hc := Fintype.card_le_of_injective Subtype.val
    (Subtype.val_injective : Function.Injective (Subtype.val : {f : Fin k → Fin w // sumDigits f < e} → _))
  simpa only [Fintype.card_fun, Fintype.card_fin] using hc

theorem count_eq_cumulative (w bound k e : Nat) (he : e ≤ bound + 1) :
    count w k e = cumulative w bound k e := by
  let eqv : {f : Fin k → Fin w // sumDigits f < e} ≃
      Σ s : Fin e, {f : Fin k → Fin w // sumDigits f = s.val} :=
    { toFun := fun ⟨f, hf⟩ => ⟨⟨sumDigits f, hf⟩, f, rfl⟩
      invFun := fun ⟨s, f, hf⟩ => ⟨f, hf ▸ s.isLt⟩
      left_inv := by intro f; rfl
      right_inv := by
        rintro ⟨⟨i, hi⟩, f, hf⟩
        change sumDigits f = i at hf
        subst i
        rfl }
  rw [count, Fintype.card_congr eqv, Fintype.card_sigma, cumulative,
    ← Fin.sum_univ_eq_sum_range (fun s => ways w bound k s)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs := s.isLt
  exact (ways_eq_card w bound k s.val (by omega)).symm

private theorem sum_bound {w k : Nat} (f : Fin k → Fin w) : sumDigits f ≤ k * (w - 1) := by
  unfold sumDigits
  calc
    _ ≤ ∑ _ : Fin k, (w - 1) := Finset.sum_le_sum fun i _ => by have := (f i).isLt; omega
    _ = _ := by simp

theorem count_full (w k e : Nat) (he : k * (w - 1) < e) : count w k e = w ^ k := by
  unfold count
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv fun f => (sum_bound f).trans_lt he)]
  simp

private theorem reverse_sum {w k : Nat} (f : Fin k → Fin w) :
    sumDigits f + sumDigits (fun i => (f i).rev) = k * (w - 1) := by
  unfold sumDigits
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : Fin k, (w - 1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.val_rev]
      have := (f i).isLt
      omega
    _ = _ := by simp

/-- Reflect the bound by complementing each digit. This is the symmetric
    complement used when the verifier indexes the upper half of a row. -/
theorem count_reflect (w k e : Nat) (he : e ≤ k * (w - 1) + 1) :
    count w k e = w ^ k - count w k (k * (w - 1) + 1 - e) := by
  classical
  let p := fun f : Fin k → Fin w => sumDigits f < k * (w - 1) + 1 - e
  have eqv : {f : Fin k → Fin w // sumDigits f < e} ≃ {f : Fin k → Fin w // ¬ p f} :=
    { toFun := fun ⟨f, hf⟩ => ⟨fun i => (f i).rev, by
        have h := reverse_sum f
        dsimp only [p]
        omega⟩
      invFun := fun ⟨f, hf⟩ => ⟨fun i => (f i).rev, by
        have h := reverse_sum f
        dsimp only [p] at hf
        omega⟩
      left_inv := by intro f; apply Subtype.ext; funext i; simp
      right_inv := by intro f; apply Subtype.ext; funext i; simp }
  rw [count, Fintype.card_congr eqv, Fintype.card_subtype_compl]
  simp only [Fintype.card_fun, Fintype.card_fin]
  rfl

private theorem shifted_choose (offset k e : Nat) :
    (∑ i ∈ Finset.range e, if offset ≤ i then (i - offset + k).choose k else 0) =
      (e - offset + k).choose (k + 1) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : offset ≤ e
    · rw [if_pos h, show e.succ - offset + k = (e - offset + k) + 1 by omega,
        Nat.choose_succ_succ]
      exact Nat.add_comm ..
    · rw [if_neg h, show e - offset = 0 by omega, show e + 1 - offset = 0 by omega]
      simp

private theorem ways_fast (w bound k i : Nat) (hk : k ≠ 0) (hi : i ≤ bound) :
    (ways w bound k i : Int) = inclExclCount w k i := by
  rw [ways_eq_card w bound k i hi]
  have h := card_tuples_sum_eq_inclExcl w k i (by omega)
  rw [← h]
  congr 1
  let S := Finset.univ.filter (fun f : Fin k → Fin w => (∑ j, (f j).val) = i)
  have he : {f : Fin k → Fin w // (∑ j, (f j).val) = i} ≃ S :=
    Equiv.subtypeEquivRight fun f => by simp [S]
  exact (Fintype.card_congr he).trans (Fintype.card_coe S)

def closedCount (w k e : Nat) : Int :=
  ∑ j ∈ Finset.range (k + 1), (-1 : Int) ^ j * (fastChoose k j : Int) *
    (fastChoose (e - j * w + (k - 1)) k : Int)

/-- Kernel-computable formula for checking table entries. Its summation uses
    the suffix length, independent of the number of possible digit tuples. -/
theorem closedCount_eq (w bound k e : Nat) (hk : 0 < k) (he : e ≤ bound + 1) :
    closedCount w k e = (cumulative w bound k e : Int) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  unfold closedCount cumulative
  simp only [Nat.cast_sum, fastChoose, ← Nat.choose_eq_descFactorial_div_factorial]
  have hy : (∑ i ∈ Finset.range e, (ways w bound (k + 1) i : Int)) =
      ∑ i ∈ Finset.range e, inclExclCount w (k + 1) i := by
    refine Finset.sum_congr rfl fun i hi => ways_fast _ _ _ _ (by omega) ?_
    have h := Finset.mem_range.mp hi
    omega
  rw [hy]
  simp only [inclExclCount, Nat.add_sub_cancel]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Nat.succ_sub_one]
  rw [← shifted_choose (j * w) k e, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : j * w ≤ i <;> simp [h]

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdf
