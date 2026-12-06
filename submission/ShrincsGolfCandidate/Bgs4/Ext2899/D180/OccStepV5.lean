import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccCore_D180

/-! The numerical occupancy transitions dominate the corresponding rational expectations. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ

open scoped BigOperators
set_option maxRecDepth 8192

/-- Continuation at a count, capped at both the total load and the saturation threshold. -/
def continuation (q r n : ℕ) : ℚ :=
  ((clampedVec q r).get (min n (min q 11)) : ℚ) / SCALE_160

theorem continuation_nonneg (q r n : ℕ) : 0 ≤ continuation q r n := by
  unfold continuation
  positivity

theorem continuation_zero (q r : ℕ) : continuation q r 0 = 0 := by
  have h : (clampedVec q r).get 0 = 0 := by cases r <;> rfl
  simp [continuation, h]

private theorem continuation_eq (q r n : ℕ) (hn : n ≤ q) :
    continuation q r n = ((clampedVec q r).get (min n 11) : ℚ) / SCALE_160 := by
  simp [continuation, ← Nat.min_assoc, Nat.min_eq_left hn]

/-- At a nonsaturated layer, the local table is weighted by the number of
    matching leaves and the cold-prior binomial transition. -/
theorem step_normal (q r j : ℕ) (hj : 1 ≤ j) (hjcut : j ≤ 10) (hjq : j ≤ q) :
    (∑ v ∈ Finset.range j,
      (binomPmf (1 / 32) j (v + 1) * ((BgsLocal.fUb160 j (v + 1) : ℚ) / SCALE_160)) *
        average (1 / 128) (q - j) (fun u => continuation q r (v + 1 + u))) ≤
      continuation q (r + 1) j := by
  rw [continuation_eq _ _ _ hjq, Nat.min_eq_left (by omega : j ≤ 11), clampedVec,
    clampedStep_get_eq q j hj hjcut]
  let S : ℚ := SCALE_160
  let V := clampedVec q r
  let weight (v : ℕ) := wfEntry j (v + 1) * expShifted (binomRowUb128 (q - j)) V (v + 1)
  have hS : 0 ≤ S := by unfold S; positivity
  calc
    _ ≤ ∑ v ∈ Finset.range j,
        ((wfEntry j (v + 1) : ℚ) / S) *
          ((expShifted (binomRowUb128 (q - j)) V (v + 1) : ℚ) / S) := by
      apply Finset.sum_le_sum
      intro v hv
      have hvj := Finset.mem_range.mp hv
      have hW := wfEntry_ge j (v + 1) (by omega)
      have hA := average_clamped_le 128 (q - j) (v + 1) (by decide) (by omega) V
        (fun u => continuation q r (v + 1 + u))
        (fun u hu => le_of_eq (continuation_eq q r _ (by omega)))
      have hnA := average_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 128) (by norm_num) (q - j)
        (fun u => continuation_nonneg q r (v + 1 + u))
      exact mul_le_mul hW hA hnA (by positivity)
    _ = (((∑ v ∈ Finset.range j, weight v : ℕ) : ℚ) / S) / S := by
      have he : ∀ v, ((wfEntry j (v + 1) : ℚ) / S) *
          ((expShifted (binomRowUb128 (q - j)) V (v + 1) : ℚ) / S) =
          ((weight v : ℚ) / S) / S := by
        intro v
        simp only [weight, Nat.cast_mul]
        ring
      simp only [he, Nat.cast_sum, Finset.sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right (divCeil_scale_spec _) hS

/-- On every saturated branch all entries use the upper probability `1/32`. -/
theorem step_saturated (q r j : ℕ) (hj : 11 ≤ j) (hjq : j ≤ q) :
    average (1 / 32) q (continuation q r) ≤ continuation q (r + 1) j := by
  have h := average_clamped_le 32 q 0 (by decide) (by decide) (clampedVec q r)
    (continuation q r) (fun u hu => by rw [continuation_eq _ _ _ hu, Nat.zero_add])
  rw [continuation_eq _ _ _ hjq, Nat.min_eq_right hj, clampedVec_saturated]
  exact h

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ
