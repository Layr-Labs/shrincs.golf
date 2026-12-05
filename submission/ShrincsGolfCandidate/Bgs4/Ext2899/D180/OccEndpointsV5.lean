import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccStepV5

/-! Initial and terminal values of the single-target occupancy evaluator. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ

open scoped BigOperators

private theorem vec12Init_eq (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ 11) :
    vec12Init.get m = SCALE_160 := by
  interval_cases m <;> rfl

theorem continuation_base (q n : ℕ) (hq : 1 ≤ q) (hn : 1 ≤ n) : continuation q 0 n = 1 := by
  have hc : 1 ≤ min n (min q 11) := by omega
  have hm : min n (min q 11) ≤ 11 := by omega
  rw [continuation, clampedVec, vec12Init_eq _ hc hm]
  exact div_self (by unfold SCALE_160 BgsLocal.SCALE_160; positivity)

theorem average_initial_le (q : ℕ) :
    average (1 / 16) q (continuation q BGS_R) ≤ (clampedC160 q : ℚ) / SCALE_160 := by
  rw [clampedC160, binomRowUb16]
  exact average_clamped_le 16 q 0 (by decide) (by decide) (clampedVec q BGS_R)
    (continuation q BGS_R) (fun k hk => by
      rw [continuation, ← Nat.min_assoc, Nat.min_eq_left hk, Nat.zero_add])

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ
