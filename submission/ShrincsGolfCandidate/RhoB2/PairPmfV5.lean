import ShrincsGolfCandidate.RhoB2.PairAverageV5
import ShrincsGolfCandidate.RhoB2.V5.LocalBounds

/-! Closed-form probabilities for the two-owner continuation. -/

namespace ShrincsGolfCandidate.RhoB2.DeBruijn

open scoped BigOperators
open ShrincsGolfCandidate.RhoB2 (opB)
open ShrincsGolfCandidate.RhoB2.V5 (dlt2 opB_iter_dlt2)

theorem pairAverage_const_eq_iter (p : ℚ) (n : ℕ) (f : ℕ → ℕ → ℚ) (a b : ℕ) :
    pairAverage n (fun _ => p) (fun x y => f (a + x) (b + y)) =
      (opB (1 - 2 * p) p p)^[n] f a b := by
  induction n generalizing a b with
  | zero => simp [pairAverage]
  | succ n ih =>
    rw [pairAverage, Function.iterate_succ_apply']
    have h₁ (x y : ℕ) : f (a + (x + 1)) (b + y) = f (a + 1 + x) (b + y) := by
      rw [show a + (x + 1) = a + 1 + x by omega]
    have h₂ (x y : ℕ) : f (a + x) (b + (y + 1)) = f (a + x) (b + 1 + y) := by
      rw [show b + (y + 1) = b + 1 + y by omega]
    simp only [h₁, h₂, ih, opB]

def pairPmf (p : ℚ) (n i j : ℕ) : ℚ :=
  (n.choose i : ℚ) * ((n - i).choose j : ℚ) * (1 - 2 * p) ^ (n - i - j) * p ^ i * p ^ j

theorem pairAverage_const_point (p : ℚ) (n i j : ℕ) :
    pairAverage n (fun _ => p) (dlt2 i j) = pairPmf p n i j := by
  have h := pairAverage_const_eq_iter p n (dlt2 i j) 0 0
  simp only [zero_add] at h
  rw [h]
  simpa only [pairPmf, zero_add] using opB_iter_dlt2 (1 - 2 * p) p p n 0 0 i j

private theorem pairAverage_on_support {n : ℕ} (p : Fin n → ℚ) (f g : ℕ → ℕ → ℚ)
    (h : ∀ a b, a + b ≤ n → f a b = g a b) :
    pairAverage n p f = pairAverage n p g := by
  induction n generalizing f g with
  | zero => exact h 0 0 (by decide)
  | succ n ih =>
    simp only [pairAverage]
    rw [ih _ _ _ (fun a b hab => h a b (by omega)),
      ih _ _ _ (fun a b hab => h (a + 1) b (by omega)),
      ih _ _ _ (fun a b hab => h a (b + 1) (by omega))]

private theorem pairAverage_sum {α : Type*} [Fintype α] {n : ℕ} (p : Fin n → ℚ) (f : α → ℕ → ℕ → ℚ) :
    pairAverage n p (fun a b => ∑ i, f i a b) = ∑ i, pairAverage n p (f i) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [pairAverage, ih, Finset.mul_sum, Finset.sum_add_distrib]

private theorem pairAverage_smul {n : ℕ} (p : Fin n → ℚ) (c : ℚ) (f : ℕ → ℕ → ℚ) :
    pairAverage n p (fun a b => f a b * c) = pairAverage n p f * c := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [pairAverage, ih, add_mul, mul_assoc]

/-- Sum a continuation against the trinomial distribution of two mutually
    exclusive entries, for independent priors with constant marginals. -/
theorem pairAverage_const_eq_sum (p : ℚ) (n : ℕ) (f : ℕ → ℕ → ℚ) :
    pairAverage n (fun _ => p) f =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), pairPmf p n i j * f i j := by
  let g (a b : ℕ) := ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), dlt2 i j a b * f i j
  have h : pairAverage n (fun _ => p) f = pairAverage n (fun _ => p) g := by
    apply pairAverage_on_support
    intro a b hab
    let ia : Fin (n + 1) := ⟨a, by omega⟩
    let ib : Fin (n + 1) := ⟨b, by omega⟩
    have ha (i : Fin (n + 1)) : a = i.val ↔ ia = i := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    have hb (j : Fin (n + 1)) : b = j.val ↔ ib = j := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp only [g, dlt2, ha, hb, ite_and, ite_mul, one_mul, zero_mul]
    have he (i : Fin (n + 1)) :
        (∑ j : Fin (n + 1), if ia = i then if ib = j then f i.val j.val else 0 else 0) =
          if ia = i then f i.val ib.val else 0 := by
      by_cases h : ia = i <;> simp [h, Finset.sum_ite_eq']
    simp only [he, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rfl
  rw [h]
  simp only [g, pairAverage_sum, pairAverage_smul, pairAverage_const_point]

end ShrincsGolfCandidate.RhoB2.DeBruijn
