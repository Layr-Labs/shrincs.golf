-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWBase

namespace ShrincsGolfCandidate.CodeW
open scoped BigOperators

/-- Joint fractional heavy/light path + light-pair bound at load `q`. -/
def SplitLe (U q : Nat) [NeZero U] (a b c : ℚ) : Prop :=
  ∃ wt : (Fin q → Choice) → Pth U → ℚ,
    (∀ H p, 0 ≤ wt H p ∧ wt H p ≤ 1) ∧
    umean (Fin q → Choice) (fun H => umean (Pth U) fun p => (1 - wt H p) * pathCov U (Set.range H) p) ≤ a ∧
    umean (Fin q → Choice) (fun H => umean (Pth U) fun p => (wt H p * pathCov U (Set.range H) p) ^ 2) ≤ b ∧
    umean (Fin q → Choice) (fun H => umean (Pth U) fun p => ∑ p' : Pth U,
      if p' = p then 0 else (wt H p * pathCov U (Set.range H) p) * (wt H p' * pathCov U (Set.range H) p')) ≤ c

theorem pathCov_nn (U : Nat) [NeZero U] (S : Set Choice) (p : Pth U) : 0 ≤ pathCov U S p :=
  umean_nonneg fun _ => by split_ifs <;> norm_num

/-- Helper: any fractional `(heavy, light^2)` proof + unweighted `PairLe` gives `SplitLe` (since `0 ≤ wt ≤ 1`). -/
theorem SplitLe.of_wt_pair {U q : Nat} [NeZero U] {a b c : ℚ}
    (wt : (Fin q → Choice) → Pth U → ℚ)
    (hw : ∀ H p, 0 ≤ wt H p ∧ wt H p ≤ 1)
    (h1 : umean (Fin q → Choice) (fun H => umean (Pth U) fun p => (1 - wt H p) * pathCov U (Set.range H) p) ≤ a)
    (h2 : umean (Fin q → Choice) (fun H => umean (Pth U) fun p => (wt H p * pathCov U (Set.range H) p) ^ 2) ≤ b)
    (h3 : PairLe U q c) : SplitLe U q a b c := by
  refine ⟨wt, hw, h1, h2, le_trans (umean_mono fun H => umean_mono fun p => Finset.sum_le_sum fun p' _ => ?_) h3⟩
  by_cases heq : p' = p
  · simp [heq]
  · simp only [if_neg heq]
    have hp := pathCov_nn U (Set.range H) p
    have hp' := pathCov_nn U (Set.range H) p'
    have hwp := hw H p
    have hwp' := hw H p'
    have hle1 : wt H p * pathCov U (Set.range H) p ≤ pathCov U (Set.range H) p := by nlinarith
    have hle2 : wt H p' * pathCov U (Set.range H) p' ≤ pathCov U (Set.range H) p' := by nlinarith
    exact mul_le_mul hle1 hle2 (mul_nonneg hwp'.1 hp') hp

/-- Helper: boolean `PathLe` + unweighted `PairLe` gives `SplitLe`. -/
theorem SplitLe.of_path_pair {U q : Nat} [NeZero U] {a b c : ℚ}
    (hp : PathLe U q a b) (h3 : PairLe U q c) : SplitLe U q a b c := by
  classical
  obtain ⟨heavy, h1, h2⟩ := hp
  refine SplitLe.of_wt_pair (fun H p => if heavy H p then 0 else 1)
    (fun H p => by split_ifs <;> norm_num) ?_ ?_ h3
  · refine le_trans (le_of_eq (umean_congr fun H => umean_congr fun p => ?_)) h1
    split_ifs <;> ring
  · refine le_trans (le_of_eq (umean_congr fun H => umean_congr fun p => ?_)) h2
    split_ifs <;> ring

end ShrincsGolfCandidate.CodeW
