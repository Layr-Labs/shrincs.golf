import ShrincsGolfCandidate.S2795.MeanRound
import Mathlib.RingTheory.MvPolynomial.Basic
set_option debug.skipKernelTC true

/-!
# Sums over independent signatures (`MeanAlg.lean`)

A sum over all outcomes of a product over the signatures is a product of powers, one per class (`sum_pi`). Read in a polynomial ring and
paired with a function of the class numbers (`Lam`), each signature becomes one step of a linear recursion (`Op`).
-/

namespace ShrincsGolfCandidate.S2795.Mean

open Finset MvPolynomial

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Number of signatures in class `c`. -/
def num (κ : I → Fin 4) (c : Fin 4) : ℕ := (univ.filter fun i => κ i = c).card

omit [DecidableEq I] in
theorem num_sum (κ : I → Fin 4) : num κ 0 + num κ 1 + num κ 2 + num κ 3 = Fintype.card I := by
  have := card_eq_sum_card_fiberwise (f := κ) (s := univ) (t := univ) fun _ _ => by simp
  rw [card_univ, Fin.sum_univ_four] at this; exact this.symm

omit [DecidableEq I] in
theorem prod_cls {S : Type} [CommRing S] (κ : I → Fin 4) (f : Fin 4 → S) :
    ∏ i, f (κ i) = f 0 ^ num κ 0 * f 1 ^ num κ 1 * f 2 ^ num κ 2 * f 3 ^ num κ 3 := by
  rw [← prod_fiberwise (s := univ) (g := κ) (f := fun i => f (κ i)), Fin.prod_univ_four]
  simp only [num]
  congr 1; congr 1; congr 1
  all_goals rw [prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2], prod_const]

theorem sum_pi {S : Type} [CommRing S] {A : Type} [Fintype A] (κ : I → Fin 4) (f : Fin 4 → A → S) :
    ∑ ρ : I → A, ∏ i, f (κ i) (ρ i) = (∑ a, f 0 a) ^ num κ 0 * (∑ a, f 1 a) ^ num κ 1 * (∑ a, f 2 a) ^ num κ 2 * (∑ a, f 3 a) ^ num κ 3 := by
  rw [← prod_cls κ fun c => ∑ a, f c a, prod_univ_sum, Fintype.piFinset_univ]

/-! ### Functions of the class numbers -/

abbrev Fn3 : Type := ℕ → ℕ → ℕ → ℚ
abbrev Pl : Type := MvPolynomial (Fin 3) ℚ

/-- `X0 ^ x * X1 ^ j * X2 ^ k ↦ v x j k`, linear. -/
noncomputable def Lam (v : Fn3) : Pl →ₗ[ℚ] ℚ := (basisMonomials (Fin 3) ℚ).constr ℚ fun m => v (m 0) (m 1) (m 2)

theorem Lam_mono (v : Fn3) (m : Fin 3 →₀ ℕ) (c : ℚ) : Lam v (monomial m c) = c * v (m 0) (m 1) (m 2) := by
  have h : (monomial m c : Pl) = c • basisMonomials (Fin 3) ℚ m := by rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, Lam, Module.Basis.constr_basis, smul_eq_mul]

/-- Monomials of the four classes. -/
noncomputable def mon : Fin 4 → Pl := ![X 0, X 1, X 2, 1]

theorem xxx (a b c : ℕ) : (X 0 ^ a * X 1 ^ b * X 2 ^ c : Pl) = monomial (Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c) 1 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, monomial_mul, one_mul, one_mul]

theorem Lam_xxx (v : Fn3) (a b c : ℕ) : Lam v (X 0 ^ a * X 1 ^ b * X 2 ^ c) = v a b c := by
  rw [xxx, Lam_mono]; simp

omit [DecidableEq I] in
theorem Lam_cls (v : Fn3) (τ : I → Fin 4) : Lam v (∏ i, mon (τ i)) = v (num τ 0) (num τ 1) (num τ 2) := by
  rw [prod_cls τ mon]
  simp only [mon, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow, mul_one]
  exact Lam_xxx v _ _ _

/-- One more signature: stays outside with weight `p`, joins the group with weight `q`, the low bits with weight `r`. -/
def Op (p q r : ℚ) (v : Fn3) : Fn3 := fun x j k => p * v x j k + q * v x (j + 1) k + r * v x j (k + 1)
noncomputable def lin (p q r : ℚ) : Pl := C p + C q * X 1 + C r * X 2

theorem Lam_lin (p q r : ℚ) (v : Fn3) (f : Pl) : Lam v (lin p q r * f) = Lam (Op p q r v) f := by
  induction f using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [Lam_mono, lin, add_mul, add_mul, C_mul_monomial, mul_assoc, mul_assoc, X, X, monomial_mul, monomial_mul, C_mul_monomial,
      C_mul_monomial, map_add, map_add, Lam_mono, Lam_mono, Lam_mono]
    simp [Op]
    rw [add_comm 1 (m 1), add_comm 1 (m 2)]; ring
  | add f g hf hg => rw [mul_add, map_add, map_add, hf, hg]

theorem Lam_pow (p q r : ℚ) (f : Pl) : ∀ (n : ℕ) (v : Fn3), Lam v (lin p q r ^ n * f) = Lam ((Op p q r)^[n] v) f
  | 0, v => by simp
  | n + 1, v => by rw [pow_succ, mul_assoc, mul_comm (lin p q r), ← mul_assoc, mul_comm, Lam_lin, Lam_pow p q r f n, Function.iterate_succ_apply]

end ShrincsGolfCandidate.S2795.Mean
