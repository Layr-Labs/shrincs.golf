-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Mean of a rational function on a finite type (`Umean.lean`), from `OccFirewall.lean` of the 2,803 entry -/

namespace ShrincsGolfCandidate.S2795

open scoped BigOperators

noncomputable def umean (A : Type*) [Fintype A] (f : A → ℚ) : ℚ :=
  (∑ a : A, f a) / (Fintype.card A : ℚ)

theorem umean_const (A : Type*) [Fintype A] [Nonempty A] (c : ℚ) :
    umean A (fun _ => c) = c := by
  unfold umean
  have hc : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [Finset.sum_const, nsmul_eq_mul, hc]

theorem umean_mono {A : Type*} [Fintype A] {f g : A → ℚ} (h : ∀ a, f a ≤ g a) :
    umean A f ≤ umean A g := by
  unfold umean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

theorem umean_nonneg {A : Type*} [Fintype A] {f : A → ℚ} (h : ∀ a, 0 ≤ f a) :
    0 ≤ umean A f := by
  unfold umean
  exact div_nonneg (Finset.sum_nonneg fun a _ => h a) (Nat.cast_nonneg _)

theorem umean_congr {A : Type*} [Fintype A] {f g : A → ℚ} (h : ∀ a, f a = g a) :
    umean A f = umean A g := by
  unfold umean; congr 1; exact Finset.sum_congr rfl fun a _ => h a

theorem umean_add {A : Type*} [Fintype A] (f g : A → ℚ) :
    umean A (fun a => f a + g a) = umean A f + umean A g := by
  unfold umean; rw [Finset.sum_add_distrib, add_div]

theorem umean_mul_left {A : Type*} [Fintype A] (c : ℚ) (f : A → ℚ) :
    umean A (fun a => c * f a) = c * umean A f := by
  unfold umean; rw [← Finset.mul_sum, mul_div_assoc]

theorem umean_mul_right {A : Type*} [Fintype A] (f : A → ℚ) (c : ℚ) :
    umean A (fun a => f a * c) = umean A f * c := by
  unfold umean; rw [← Finset.sum_mul, div_mul_eq_mul_div]

theorem umean_sum {A J : Type*} [Fintype A] (s : Finset J) (f : J → A → ℚ) :
    umean A (fun a => ∑ j ∈ s, f j a) = ∑ j ∈ s, umean A (f j) := by
  unfold umean; rw [Finset.sum_comm, Finset.sum_div]

theorem umean_prod {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℚ) :
    umean (A × B) f = umean A (fun a => umean B (fun b => f (a, b))) := by
  unfold umean
  simp only [Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div, mul_comm (Fintype.card B : ℚ)]
  rw [Fintype.sum_prod_type]

theorem umean_prod_mul {A B : Type*} [Fintype A] [Fintype B] (f : A → ℚ) (g : B → ℚ) :
    umean (A × B) (fun p => f p.1 * g p.2) = umean A f * umean B g := by
  rw [umean_prod]
  simp_rw [umean_mul_left, umean_mul_right]

theorem umean_prod_fst {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (f : A → ℚ) :
    umean (A × B) (fun p => f p.1) = umean A f := by
  rw [umean_prod]
  exact umean_congr fun a => umean_const B (f a)

theorem umean_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℚ) :
    umean A (fun a => f (e a)) = umean B f := by
  unfold umean
  rw [Fintype.card_congr e, Fintype.sum_equiv e (fun a => f (e a)) f (fun _ => rfl)]

theorem umean_le_one_of_ind {A : Type*} [Fintype A] [Nonempty A] (P : A → Prop) [DecidablePred P] :
    umean A (fun a => if P a then (1 : ℚ) else 0) ≤ 1 := by
  calc umean A (fun a => if P a then (1 : ℚ) else 0)
      ≤ umean A (fun _ => (1 : ℚ)) := umean_mono fun a => by split_ifs <;> norm_num
    _ = 1 := umean_const A 1

end ShrincsGolfCandidate.S2795
