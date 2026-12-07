import Mathlib.Tactic

/-!
# FABLE-T1 · Negative association of two multinomial cell counts (variance-decomposition bridge)

For `(N₁, N₂, rest) ~ Mult(n; p₁, p₂, 1 - p₁ - p₂)` and non-decreasing `g, h : ℕ → ℝ`:

    E[g(N₁) · h(N₂)] ≤ E[g(N₁)] · E[h(N₂)]                                   (`avg2_le_mul`)

This is the step "two targets at DIFFERENT positions are at most independent" of the ρ argument
(`Var(C) ≤ P_same / inst`): the coverage probability of a target is non-decreasing in the number of
signatures that land on its position, and one signature lands on at most one of the two positions.

The expectations are written as first-trial recursions (the same style as `BgsOccupancy.average`);
the proof is the one-line identity
`E[g]·E[h] − (first-trial bound) = p₁ p₂ (G₁ − G₀)(H₁ − H₀) ≥ 0`.  No sign condition on `g, h`.
Standalone (Mathlib only).
-/

namespace ShrincsGolfCandidate.Fable.T1.NegAssoc

/-- `E[g(N)]`, `N ~ Bin(n, p)`, by recursion on the first trial. -/
def avg (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, g => g 0
  | n + 1, g => p * avg p n (fun k => g (k + 1)) + (1 - p) * avg p n g

/-- `E[g(N₁) · h(N₂)]`, `(N₁, N₂, rest) ~ Mult(n; p₁, p₂, 1 - p₁ - p₂)`, by recursion on the first trial. -/
def avg2 (p₁ p₂ : ℝ) : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ
  | 0, g, h => g 0 * h 0
  | n + 1, g, h =>
      p₁ * avg2 p₁ p₂ n (fun k => g (k + 1)) h + p₂ * avg2 p₁ p₂ n g (fun k => h (k + 1))
        + (1 - p₁ - p₂) * avg2 p₁ p₂ n g h

theorem avg_mono_fn {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (n : ℕ) (g g' : ℕ → ℝ), (∀ k, g k ≤ g' k) → avg p n g ≤ avg p n g'
  | 0, _, _, hgg => hgg 0
  | n + 1, g, g', hgg => by
      have h1 := avg_mono_fn hp0 hp1 n (fun k => g (k + 1)) (fun k => g' (k + 1)) fun k => hgg (k + 1)
      have h2 := avg_mono_fn hp0 hp1 n g g' hgg
      simp only [avg]
      nlinarith [mul_le_mul_of_nonneg_left h1 hp0, mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hp1)]

/-- One more guaranteed arrival can only increase the expectation of a non-decreasing function. -/
theorem avg_le_avg_shift {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) {g : ℕ → ℝ} (hg : Monotone g) :
    avg p n g ≤ avg p n fun k => g (k + 1) :=
  avg_mono_fn hp0 hp1 n g _ fun k => hg (Nat.le_succ k)

theorem monotone_shift {g : ℕ → ℝ} (hg : Monotone g) : Monotone fun k => g (k + 1) :=
  fun _ _ hab => hg (Nat.succ_le_succ hab)

/-- **Negative association of two multinomial cells** for non-decreasing functions. -/
theorem avg2_le_mul {p₁ p₂ : ℝ} (h1 : 0 ≤ p₁) (h2 : 0 ≤ p₂) (h12 : p₁ + p₂ ≤ 1) :
    ∀ (n : ℕ) (g h : ℕ → ℝ), Monotone g → Monotone h →
      avg2 p₁ p₂ n g h ≤ avg p₁ n g * avg p₂ n h
  | 0, _, _, _, _ => le_refl _
  | n + 1, g, h, hg, hh => by
      have ih1 := avg2_le_mul h1 h2 h12 n (fun k => g (k + 1)) h (monotone_shift hg) hh
      have ih2 := avg2_le_mul h1 h2 h12 n g (fun k => h (k + 1)) hg (monotone_shift hh)
      have ih3 := avg2_le_mul h1 h2 h12 n g h hg hh
      have hG := avg_le_avg_shift h1 (by linarith) n hg
      have hH := avg_le_avg_shift h2 (by linarith) n hh
      simp only [avg2, avg]
      have e1 := mul_le_mul_of_nonneg_left ih1 h1
      have e2 := mul_le_mul_of_nonneg_left ih2 h2
      have e3 := mul_le_mul_of_nonneg_left ih3 (by linarith : (0 : ℝ) ≤ 1 - p₁ - p₂)
      nlinarith [mul_nonneg (mul_nonneg h1 h2) (mul_nonneg (sub_nonneg.mpr hG) (sub_nonneg.mpr hH))]

end ShrincsGolfCandidate.Fable.T1.NegAssoc
