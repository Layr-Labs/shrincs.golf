import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Set.Basic
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators
import ShrincsGolfCandidate.S2795.MeanTab
import ShrincsGolfCandidate.Match.CodeWBase
import ShrincsGolfCandidate.Match.CodeWSheet
/-! # Weighted middle code: the mean program is correct (`CodeWMeanThy.lean`), from `CodeWMean.lean` -/
section

/-!
# Sums over independent signatures (`CodeWMeanAlg.lean`, copy of `S2795/MeanAlg.lean`)

A sum over all outcomes of a product over the signatures is a product of powers, one per class (`sum_pi`). Read in a polynomial ring and
paired with a function of the class numbers (`Lam`), each signature becomes one step of a linear recursion (`Op`).
-/

namespace ShrincsGolfCandidate.CodeW.Mean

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

end ShrincsGolfCandidate.CodeW.Mean

end

section

/-!
# The law of one round (`CodeWMeanLaw.lean`, copy of `S2795/MeanLaw.lean`)

The target leaf can be taken to be 0 (`stp_zero`). Inclusion and exclusion over the uncovered levels `J`, the levels `P` among them that the
group opens, and the unopened leaves `Y` writes the indicator of coverage as a signed sum of products over the signatures (`ind_cov`).
`law` is the resulting generating function; `kP` is its factor for owner and group.
-/

namespace ShrincsGolfCandidate.CodeW.Mean

open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

/-! ### The target leaf is 0 -/

theorem xor_zero_iff {a b : ℕ} : a ^^^ b = 0 ↔ a = b :=
  ⟨fun h => by have := congrArg (· ^^^ b) h; simpa [Nat.xor_assoc] using this, fun h => by rw [h, Nat.xor_self]⟩

theorem agr_xor (L j l x : ℕ) : agr L j l x ↔ agr L j 0 (x ^^^ l) := by
  unfold agr
  rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_xor_distrib, Nat.zero_shiftRight, eq_comm (a := 0), xor_zero_iff, eq_comm]

theorem ml_pow (r : ℕ) : ∃ m, ml r = 2 ^ m := by
  unfold ml; split_ifs
  exacts [⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

theorem nt_xor (r : ℕ) (κ : Fin 4) (l x : ℕ) : nt r κ l x = nt r κ 0 (x ^^^ l) := by
  obtain ⟨m, hm⟩ := ml_pow (r + 1)
  have h : x % 2 ^ m = l % 2 ^ m ↔ (x ^^^ l) % 2 ^ m = 0 % 2 ^ m := by
    rw [Nat.xor_mod_two_pow, Nat.zero_mod, xor_zero_iff]
  unfold nt
  rw [hm]
  simp only [h, xor_zero_iff]

/-- Move all leaves by `l`. -/
def mv (r : ℕ) (l : Fin (2 ^ roundL r)) : (I → Fin (2 ^ roundL r) × Fin (roundN r)) ≃ (I → Fin (2 ^ roundL r) × Fin (roundN r)) where
  toFun ρ i := (⟨(ρ i).1 ^^^ l, Nat.xor_lt_two_pow (ρ i).1.isLt l.isLt⟩, (ρ i).2)
  invFun ρ i := (⟨(ρ i).1 ^^^ l, Nat.xor_lt_two_pow (ρ i).1.isLt l.isLt⟩, (ρ i).2)
  left_inv ρ := by funext i; ext <;> simp [Nat.xor_assoc]
  right_inv ρ := by funext i; ext <;> simp [Nat.xor_assoc]

omit [Fintype I] [DecidableEq I] in
theorem Cov_mv (r : Fin 15) (κ : I → Fin 4) (l : Fin (2 ^ roundL r)) (w : Fin (roundN r)) (ρ : I → Fin (2 ^ roundL r) × Fin (roundN r)) :
    Cov r κ ((l, w), ρ) ↔ Cov r κ ((0, w), mv r l ρ) := by
  have m1 : ∀ (j : ℕ) (x v : ℕ), mt r j l w x v ↔ mt r j 0 w (x ^^^ l) v := fun j x v => by
    unfold mt; rw [agr_xor _ j l x, agr_xor _ (j + 1) l x]
  have m2 : r.val = 14 → ∀ (j : ℕ) (x v : ℕ), mtL r j l w x v ↔ mtL r j 0 w (x ^^^ l) v := fun _ j x v => by
    unfold mtL; rw [m1, agr_xor 2 1 l x]
  unfold Cov CovM CovL
  refine and_congr (forall_congr' fun hr => and_congr (forall₂_congr fun j hj => or_congr ?_ ?_) (or_congr Iff.rfl ?_))
    (forall_congr' fun hr => forall₂_congr fun j hj => exists_congr fun i => and_congr Iff.rfl (m2 hr j _ _))
  · exact exists_congr fun i => and_congr Iff.rfl (m1 j _ _)
  · constructor
    · intro h y hy h1 h2
      obtain ⟨i, hi, e⟩ := h (y ^^^ l) (Nat.xor_lt_two_pow hy l.isLt) ((agr_xor _ _ _ _).mpr (by rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]))
        fun h' => h2 (by have := (agr_xor _ _ _ _).mp h'; rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this)
      exact ⟨i, hi, by change (ρ i).1.val ^^^ l.val = y; change (ρ i).1.val = _ at e; rw [e, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]⟩
    · intro h y hy h1 h2
      obtain ⟨i, hi, e⟩ := h (y ^^^ l) (Nat.xor_lt_two_pow hy l.isLt) ((agr_xor _ _ _ _).mp h1) fun h' => h2 ((agr_xor _ _ _ _).mpr h')
      exact ⟨i, hi, by have := congrArg (· ^^^ l.val) e; simpa [mv, Nat.xor_assoc] using this⟩
  · refine exists_congr fun i => and_congr Iff.rfl ?_
    change (ρ i).1.val = l.val ↔ (ρ i).1.val ^^^ l.val = 0
    rw [xor_zero_iff]

section
attribute [local instance 10] Classical.propDecidable

theorem stp_zero (r : Fin 15) (F : (I → Fin 4) → ℚ) (κ : I → Fin 4) : Stp (Cov r) (Nx r) F κ =
    umean (Fin (roundN r)) fun w => umean (I → Fin (2 ^ roundL r) × Fin (roundN r)) fun ρ =>
      if Cov r κ ((0, w), ρ) then F (fun i => nt r (κ i) 0 (ρ i).1) else 0 := by
  unfold Stp
  rw [umean_prod, umean_prod, ← umean_const (Fin (2 ^ roundL r)) (umean (Fin (roundN r)) _)]
  refine umean_congr fun l => umean_congr fun w => ?_
  rw [← umean_equiv (mv r l) fun ρ => if Cov r κ ((0, w), ρ) then F (fun i => nt r (κ i) 0 (ρ i).1) else 0]
  refine umean_congr fun ρ => ?_
  have e : Nx r κ ((l, w), ρ) = fun i => nt r (κ i) 0 (mv r l ρ i).1 := funext fun i => nt_xor r (κ i) l _
  rw [e]
  simp only [Cov_mv r κ l w ρ]

/-! ### Inclusion and exclusion -/

variable {S : Type} [CommRing S]

noncomputable def ind (S : Type) [CommRing S] (p : Prop) : S := if p then 1 else 0
theorem ind_t {p : Prop} (h : p) : ind S p = 1 := if_pos h
theorem ind_f {p : Prop} (h : ¬ p) : ind S p = 0 := if_neg h
theorem ind_iff {p q : Prop} (h : p ↔ q) : ind S p = ind S q := by rw [propext h]
theorem ind_all {α : Type} (J : Finset α) (p : α → Prop) : ind S (∀ d ∈ J, p d) = ∏ d ∈ J, ind S (p d) := by
  by_cases h : ∀ d ∈ J, p d
  · rw [ind_t h, prod_eq_one fun d hd => ind_t (h d hd)]
  · rw [ind_f h]
    push Not at h
    obtain ⟨d, hd, h⟩ := h
    exact (prod_eq_zero hd (ind_f h)).symm
theorem ind_not (p : Prop) : ind S (¬ p) = 1 - ind S p := by by_cases hp : p <;> simp [ind, hp]

/-- Leaves below the sibling node at level `j` of leaf 0. -/
def Dv (L j : ℕ) : Finset ℕ := (range (2 ^ L)).filter fun y => agr L j 0 y ∧ ¬ agr L (j + 1) 0 y
/-- No level of `J` is helped by a signature of the same owner at leaf `x` with word `v`. -/
def nm (r : ℕ) (J : Finset ℕ) (w x v : ℕ) : Prop := ∀ j ∈ J, ¬ mt r j 0 w x v

/-- Factor of one signature. -/
noncomputable def ph (S : Type) [CommRing S] (r : ℕ) (w : ℕ) (J Y : Finset ℕ) (c : Fin 4) (x v : ℕ) : S :=
  ![ind S (nm r J w x v), ind S (x ∉ Y), 1, 1] c

def sgn (S : Type) [CommRing S] (J P Y : Finset ℕ) : S := (-1) ^ (J \ P).card * (-1) ^ Y.card

/-- `∑` over uncovered levels `J`, opened levels `P ⊆ J`, unopened leaves `Y`. -/
noncomputable def trip (L : ℕ) (f : Finset ℕ → Finset ℕ → Finset ℕ → S) : S :=
  ∑ J ∈ (range L).powerset, ∑ P ∈ J.powerset, ∑ Y ∈ (P.biUnion (Dv L)).powerset, f J P Y

omit [DecidableEq I] in
theorem ind_cov {r : ℕ} (κ : I → Fin 4) (w : Fin (roundN r)) (ρ : I → Fin (2 ^ roundL r) × Fin (roundN r)) :
    ind S (∀ j < roundL r, (∃ i, κ i = 0 ∧ mt r j 0 w (ρ i).1 (ρ i).2) ∨
      ∀ y < 2 ^ roundL r, agr (roundL r) j 0 y → ¬ agr (roundL r) (j + 1) 0 y → ∃ i, κ i ≤ 1 ∧ (ρ i).1.val = y) =
    trip (roundL r) fun J P Y => sgn S J P Y * ∏ i, ph S r w J Y (κ i) (ρ i).1 (ρ i).2 := by
  have h1 : (∀ j < roundL r, (∃ i, κ i = 0 ∧ mt r j 0 w (ρ i).1 (ρ i).2) ∨
      ∀ y < 2 ^ roundL r, agr (roundL r) j 0 y → ¬ agr (roundL r) (j + 1) 0 y → ∃ i, κ i ≤ 1 ∧ (ρ i).1.val = y) ↔
      ∀ j ∈ range (roundL r), (∃ i, κ i = 0 ∧ mt r j 0 w (ρ i).1 (ρ i).2) ∨ ∀ y ∈ Dv (roundL r) j, ∃ i, κ i = 1 ∧ (ρ i).1.val = y := by
    simp only [mem_range, Dv, mem_filter]
    refine forall₂_congr fun j _ => ?_
    by_cases ho : ∃ i, κ i = 0 ∧ mt r j 0 w (ρ i).1 (ρ i).2
    · simp only [ho, true_or]
    · simp only [ho, false_or]
      constructor
      · rintro h y ⟨hy, a, b⟩
        obtain ⟨i, hi, e⟩ := h y hy a b
        refine ⟨i, ?_, e⟩
        by_contra h'
        have h0 : κ i = 0 := by revert hi h'; generalize κ i = c; revert c; decide
        exact ho ⟨i, h0, by rw [e]; exact ⟨a, .inl b⟩⟩
      · intro h y hy a b
        obtain ⟨i, hi, e⟩ := h y ⟨hy, a, b⟩
        exact ⟨i, hi.le, e⟩
  rw [ind_iff h1, ind_all]
  have h2 : ∀ j, ind S ((∃ i, κ i = 0 ∧ mt r j 0 w (ρ i).1 (ρ i).2) ∨ ∀ y ∈ Dv (roundL r) j, ∃ i, κ i = 1 ∧ (ρ i).1.val = y) =
      1 + ind S (¬ ∃ i, κ i = 0 ∧ mt r j 0 w (ρ i).1 (ρ i).2) * (ind S (∀ y ∈ Dv (roundL r) j, ∃ i, κ i = 1 ∧ (ρ i).1.val = y) + -1) := fun j => by
    by_cases a : ∃ i, κ i = 0 ∧ mt r j 0 w (ρ i).1 (ρ i).2
    · rw [ind_t (Or.inl a), ind_f (not_not.mpr a)]; ring
    · rw [ind_iff (or_iff_right a), ind_t a]; ring
  simp_rw [h2]
  rw [prod_one_add, trip]
  refine sum_congr rfl fun J _ => ?_
  rw [prod_mul_distrib, prod_add, mul_sum]
  refine sum_congr rfl fun P _ => ?_
  have h3 : ∏ j ∈ P, ind S (∀ y ∈ Dv (roundL r) j, ∃ i, κ i = 1 ∧ (ρ i).1.val = y) =
      ∑ Y ∈ (P.biUnion (Dv (roundL r))).powerset, (-1) ^ Y.card * ∏ i, ind S (κ i = 1 → (ρ i).1.val ∉ Y) := by
    rw [← ind_all, ind_iff (q := ∀ y ∈ P.biUnion (Dv (roundL r)), ¬ ∀ i, ¬ (κ i = 1 ∧ (ρ i).1.val = y)) (by
      simp only [mem_biUnion, not_forall, not_not]
      exact ⟨fun h y ⟨j, hj, hy⟩ => h j hj y hy, fun h j hj y hy => h y ⟨j, hj, hy⟩⟩), ind_all]
    simp_rw [ind_not, sub_eq_add_neg, neg_eq_neg_one_mul (ind S _)]
    rw [prod_one_add]
    refine sum_congr rfl fun Y _ => ?_
    rw [prod_mul_distrib, prod_const, ← ind_all]
    congr 1
    have e := ind_all (S := S) univ fun i => κ i = 1 → (ρ i).1.val ∉ Y
    rw [← e]
    exact ind_iff ⟨fun h i _ hi hy => h _ hy i ⟨hi, rfl⟩, fun h y hy i hi => h i (mem_univ i) hi.1 (hi.2 ▸ hy)⟩
  have h4 : ∏ j ∈ J, ind S (¬ ∃ i, κ i = 0 ∧ mt r j 0 w (ρ i).1 (ρ i).2) = ∏ i, ind S (κ i = 0 → nm r J w (ρ i).1 (ρ i).2) := by
    have e := ind_all (S := S) univ fun i => κ i = 0 → nm r J w (ρ i).1 (ρ i).2
    rw [← e, ← ind_all]
    exact ind_iff ⟨fun h i _ hi j hj hm => h j hj ⟨i, hi, hm⟩, fun h j hj ⟨i, hi, hm⟩ => h i (mem_univ i) hi j hj hm⟩
  rw [h3, h4, prod_const, sum_mul, mul_sum]
  refine sum_congr rfl fun Y _ => ?_
  have h5 : ∏ i, ph S r w J Y (κ i) (ρ i).1 (ρ i).2 =
      (∏ i, ind S (κ i = 0 → nm r J w (ρ i).1 (ρ i).2)) * ∏ i, ind S (κ i = 1 → (ρ i).1.val ∉ Y) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    unfold ph
    generalize κ i = c
    fin_cases c <;> simp [ind]
  rw [h5, sgn]; ring
end
end ShrincsGolfCandidate.CodeW.Mean

end

section

/-!
# One round of the recursion (`CodeWMeanStep.lean`, copy of `S2795/MeanStep.lean`)

`v` bounds the value after the round as a function of the next owner, group and low-bit numbers. `exact_le` is the exact step (law `cnt` of the
hits `x` and near misses `e` of owner and group), `cap_le` the step that counts the round as covered and near misses as hits, `last_le` the last
round.
-/

namespace ShrincsGolfCandidate.CodeW.Mean

open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

section
attribute [local instance 10] Classical.propDecidable

variable {S : Type} [CommRing S]

/-- Every level is helped or opened (target leaf 0, word `w`). -/
def CovC (r : ℕ) (κ : I → Fin 4) (w : ℕ) (ρ : I → Fin (2 ^ roundL r) × Fin (roundN r)) : Prop :=
  ∀ j < roundL r, (∃ i, κ i = 0 ∧ mt r j 0 w (ρ i).1 (ρ i).2) ∨
    ∀ y < 2 ^ roundL r, agr (roundL r) j 0 y → ¬ agr (roundL r) (j + 1) 0 y → ∃ i, κ i ≤ 1 ∧ (ρ i).1.val = y

/-- Outcomes of one signature. -/
abbrev Ot (r : ℕ) : Type := Fin (2 ^ roundL r) × Fin (roundN r)

noncomputable def al (r : ℕ) (m : Fin 4 → S) (w : ℕ) (J : Finset ℕ) : S := ∑ a : Ot r, ind S (nm r J w a.1 a.2) * m (nt r 0 0 a.1)
noncomputable def be (r : ℕ) (m : Fin 4 → S) (Y : Finset ℕ) : S := ∑ a : Ot r, ind S (a.1.val ∉ Y) * m (nt r 1 0 a.1)
noncomputable def ou (r : ℕ) (m : Fin 4 → S) (c : Fin 4) : S := ∑ a : Ot r, m (nt r c 0 a.1)

/-- Generating function of the hits and near misses of `a` owner and `b` group signatures. -/
noncomputable def kP (r : ℕ) (m : Fin 4 → S) (w a b : ℕ) : S :=
  trip (roundL r) fun J P Y => sgn S J P Y * (al r m w J ^ a * be r m Y ^ b)

theorem law (r : ℕ) (m : Fin 4 → S) (κ : I → Fin 4) (w : Fin (roundN r)) :
    ∑ ρ : I → Ot r, ind S (CovC r κ w ρ) * ∏ i, m (nt r (κ i) 0 (ρ i).1) =
      kP r m w (num κ 0) (num κ 1) * ou r m 2 ^ num κ 2 * ou r m 3 ^ num κ 3 := by
  have h : ∀ ρ : I → Ot r, ind S (CovC r κ w ρ) * ∏ i, m (nt r (κ i) 0 (ρ i).1) =
      trip (roundL r) fun J P Y => sgn S J P Y * ∏ i, ph S r w J Y (κ i) (ρ i).1 (ρ i).2 * m (nt r (κ i) 0 (ρ i).1) := fun ρ => by
    rw [CovC, ind_cov]
    simp only [trip, sum_mul, mul_assoc, prod_mul_distrib]
  simp_rw [h, trip]
  rw [sum_comm, kP, trip, sum_mul, sum_mul]
  refine sum_congr rfl fun J _ => ?_
  rw [sum_comm, sum_mul, sum_mul]
  refine sum_congr rfl fun P _ => ?_
  rw [sum_comm, sum_mul, sum_mul]
  refine sum_congr rfl fun Y _ => ?_
  rw [← mul_sum, sum_pi κ fun c (a : Ot r) => ph S r w J Y c a.1 a.2 * m (nt r c 0 a.1)]
  simp only [ph, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, al, be, ou]
  ring

/-! ### Counting -/

/-- Owner signatures left, group signatures right. -/
def k01 (a b : ℕ) : Fin a ⊕ Fin b → Fin 4 := Sum.elim (fun _ => 0) fun _ => 1

/-- Number of outcomes that cover word `w`, with `x` hits and `e` near misses. -/
noncomputable def cnt (r w a b x e : ℕ) : ℕ := (univ.filter fun ρ : Fin a ⊕ Fin b → Ot r => CovC r (k01 a b) w ρ ∧
  num (fun i => nt r (k01 a b i) 0 (ρ i).1) 0 = x ∧ num (fun i => nt r (k01 a b i) 0 (ρ i).1) 2 = e).card

theorem num_k01 (a b : ℕ) : num (k01 a b) 0 = a ∧ num (k01 a b) 1 = b ∧ num (k01 a b) 2 = 0 ∧ num (k01 a b) 3 = 0 := by
  have h : ∀ c, num (k01 a b) c = (if (0 : Fin 4) = c then a else 0) + if (1 : Fin 4) = c then b else 0 := fun c => by
    unfold num
    rw [card_filter, Fintype.sum_sum_type]
    change (∑ _x : Fin a, if (0 : Fin 4) = c then 1 else 0) + (∑ _x : Fin b, if (1 : Fin 4) = c then 1 else 0) = _
    split_ifs <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [h] <;> simp

theorem nt01 (r : ℕ) {c : Fin 4} (hc : c ≤ 1) (x : ℕ) : nt r c 0 x = nt r 0 0 x ∧ nt r c 0 x ≠ 1 := by
  have : c = 0 ∨ c = 1 := by revert hc; revert c; decide
  unfold nt; rcases this with rfl | rfl <;> split_ifs <;> simp

theorem kP_cnt (r : ℕ) (m : Fin 4 → S) (h3 : m 3 = 1) (w : Fin (roundN r)) (a b : ℕ) :
    kP r m w a b = ∑ x ∈ range (a + b + 1), ∑ e ∈ range (a + b + 1), (cnt r w a b x e : S) * (m 0 ^ x * m 2 ^ e) := by
  obtain ⟨n0, n1, n2, n3⟩ := num_k01 a b
  have h := law r m (k01 a b) w
  rw [n0, n1, n2, n3, pow_zero, pow_zero, mul_one, mul_one] at h
  rw [← h]
  set τ : (Fin a ⊕ Fin b → Ot r) → Fin a ⊕ Fin b → Fin 4 := fun ρ i => nt r (k01 a b i) 0 (ρ i).1 with hτ
  have hle : ∀ ρ c, num (τ ρ) c < a + b + 1 := fun ρ c => Nat.lt_succ_of_le ((card_le_univ _).trans_eq (by simp))
  have n1' : ∀ ρ, num (τ ρ) 1 = 0 := fun ρ => card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i _ =>
    (nt01 r (by rcases i with i | i <;> simp [k01]) _).2)
  have e1 : ∀ ρ, ind S (CovC r (k01 a b) w ρ) * ∏ i, m (nt r (k01 a b i) 0 (ρ i).1) = ∑ x ∈ range (a + b + 1), ∑ e ∈ range (a + b + 1),
      (if CovC r (k01 a b) w ρ ∧ num (τ ρ) 0 = x ∧ num (τ ρ) 2 = e then 1 else 0) * (m 0 ^ x * m 2 ^ e) := fun ρ => by
    rw [sum_eq_single (num (τ ρ) 0) (fun x _ hx => sum_eq_zero fun e _ => by rw [if_neg fun h => hx h.2.1.symm, zero_mul])
        (fun hx => absurd (mem_range.mpr (hle ρ 0)) hx),
      sum_eq_single (num (τ ρ) 2) (fun e _ he => by rw [if_neg fun h => he h.2.2.symm, zero_mul])
        (fun hx => absurd (mem_range.mpr (hle ρ 2)) hx), prod_cls (τ ρ) m, n1', h3]
    by_cases hc : CovC r (k01 a b) w ρ <;> simp [ind, hc]
  simp_rw [e1]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_mul, cnt, card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, hτ]

/-! ### Outer signatures -/

/-- Leaves that lead from class 2 or 3 to the group or the low bits. -/
def cB (r : ℕ) (c : Fin 4) (d : Fin 4) : ℕ := ((range (2 ^ roundL r)).filter fun x => nt r c 0 x = d).card

/-- Operator of one class-`c` signature (`c = 2, 3`). -/
noncomputable def Oq (r : ℕ) (c : Fin 4) : Fn3 → Fn3 := Op (cB r c 3 / 2 ^ roundL r) (cB r c 1 / 2 ^ roundL r) (cB r c 2 / 2 ^ roundL r)
/-- Value after `h` low-bit and `o` other signatures. -/
noncomputable def Tq (r h o : ℕ) (v : Fn3) : Fn3 := (Oq r 3)^[o] ((Oq r 2)^[h] v)

/-- Outcomes of one signature. -/
def tot (r : ℕ) : ℕ := 2 ^ roundL r * roundN r
theorem tot_pos (r : ℕ) : 0 < tot r := Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero (NeZero.ne _))
theorem card_Ot (r : ℕ) : Fintype.card (Ot r) = tot r := by simp [tot]

theorem sum_nt (r : ℕ) (f : ℕ → Fin 4) (m : Fin 4 → S) : ∑ a : Ot r, m (f a.1) =
    (roundN r : S) * ∑ d : Fin 4, (((range (2 ^ roundL r)).filter fun x => f x = d).card : S) * m d := by
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun x => m (f x)) (2 ^ roundL r), ← sum_fiberwise (g := f)]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], sum_const, nsmul_eq_mul]

theorem nt23 (r : ℕ) {c : Fin 4} (hc : 2 ≤ c) (x : ℕ) : nt r c 0 x ≠ 0 := by
  unfold nt; revert hc; split_ifs <;> revert c <;> decide

theorem ou_lin (r : ℕ) {c : Fin 4} (hc : 2 ≤ c) : ou r mon c = MvPolynomial.C (tot r : ℚ) *
    lin (cB r c 3 / 2 ^ roundL r) (cB r c 1 / 2 ^ roundL r) (cB r c 2 / 2 ^ roundL r) := by
  have h0 : cB r c 0 = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x _ => nt23 r hc x)
  have hN : (2 : ℚ) ^ roundL r ≠ 0 := by positivity
  rw [ou, sum_nt r (fun x => nt r c 0 x) mon, Fin.sum_univ_four]
  change _ * ((cB r c 0 : Pl) * _ + (cB r c 1 : Pl) * _ + (cB r c 2 : Pl) * _ + (cB r c 3 : Pl) * _) = _
  rw [h0]
  have hc : ∀ n : ℕ, (n : Pl) = MvPolynomial.C (n : ℚ) := fun n => (map_natCast MvPolynomial.C n).symm
  have e : ∀ n : ℕ, MvPolynomial.C (tot r : ℚ) * MvPolynomial.C ((n : ℚ) / 2 ^ roundL r) = (MvPolynomial.C (roundN r : ℚ) * MvPolynomial.C (n : ℚ) : Pl) :=
    fun n => by rw [← map_mul, ← map_mul]; congr 1; unfold tot; push_cast; field_simp
  simp only [mon, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, lin, mul_add, ← mul_assoc, e, hc]
  simp; ring

theorem Lam_out (r a b : ℕ) (v : Fn3) (f : Pl) : Lam v (f * ou r mon 2 ^ a * ou r mon 3 ^ b) = (tot r : ℚ) ^ (a + b) * Lam (Tq r a b v) f := by
  rw [ou_lin r le_rfl, ou_lin r (by decide), mul_pow, mul_pow, ← map_pow, ← map_pow]
  have e : ∀ (c d : ℚ) (p q : Pl), f * (MvPolynomial.C c * p) * (MvPolynomial.C d * q) = MvPolynomial.C (c * d) * (p * (q * f)) := fun c d p q => by
    rw [map_mul]; ring
  rw [e, ← MvPolynomial.smul_eq_C_mul, map_smul, Lam_pow, Lam_pow, smul_eq_mul, pow_add]; rfl

theorem Op_if (p q r : ℚ) (P : ℕ → Prop) [DecidablePred P] (v : Fn3) (n : ℕ) : (Op p q r)^[n] (fun x j k => if P x then 0 else v x j k) =
    fun x j k => if P x then 0 else (Op p q r)^[n] v x j k := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext x j k
    by_cases h : P x <;> simp [Op, h]

/-- Chance of `x` hits and `e` near misses on covered words. -/
noncomputable def pr (r a b x e : ℕ) : ℚ := if a = 0 ∧ x = 0 then 0 else (∑ w : Fin (roundN r), (cnt r w a b x e : ℚ)) / (roundN r * tot r ^ (a + b))

theorem mean_tot (r : ℕ) (f : (I → Ot r) → ℚ) : umean (I → Ot r) f = (∑ ρ, f ρ) / (tot r : ℚ) ^ Fintype.card I := by
  unfold umean; rw [Fintype.card_fun, card_Ot]; push_cast; rfl

/-- **Exact step.** -/
theorem exact_le {r : Fin 15} (hr : r.val < 14) {F : (I → Fin 4) → ℚ} {v : Fn3} (hF : ∀ τ, F τ ≤ v (num τ 0) (num τ 1) (num τ 2)) (κ : I → Fin 4) :
    Stp (Cov r) (Nx r) F κ ≤ ∑ x ∈ range (num κ 0 + num κ 1 + 1), ∑ e ∈ range (num κ 0 + num κ 1 + 1),
      pr r (num κ 0) (num κ 1) x e * Tq r (num κ 2) (num κ 3) v x 0 e := by
  set a := num κ 0 with ha
  set b := num κ 1
  set v' : Fn3 := fun x j k => if a = 0 ∧ x = 0 then 0 else v x j k with hv'
  have T0 : (tot r : ℚ) ≠ 0 := by exact_mod_cast (tot_pos r).ne'
  have key : ∀ w : Fin (roundN r), umean (I → Ot r) (fun ρ => if Cov r κ ((0, w), ρ) then F (fun i => nt r (κ i) 0 (ρ i).1) else 0) ≤
      ∑ x ∈ range (a + b + 1), ∑ e ∈ range (a + b + 1), (cnt r w a b x e : ℚ) / tot r ^ (a + b) * Tq r (num κ 2) (num κ 3) v' x 0 e := fun w => by
    have h1 : ∀ ρ : I → Ot r, (if Cov r κ ((0, w), ρ) then F (fun i => nt r (κ i) 0 (ρ i).1) else 0) ≤
        Lam v' (ind Pl (CovC r κ w ρ) * ∏ i, mon (nt r (κ i) 0 (ρ i).1)) := fun ρ => by
      set τ : I → Fin 4 := fun i => nt r (κ i) 0 (ρ i).1 with hτ
      have hit : ∀ i, τ i = 0 ↔ κ i ≤ 1 ∧ (ρ i).1.val = 0 := fun i => by
        change nt r (κ i) 0 (ρ i).1 = 0 ↔ _
        unfold nt; generalize κ i = c
        by_cases h : (ρ i).1.val = 0
        · simp only [h, if_true, and_true]; revert c; decide
        · simp only [h, if_false, and_false, iff_false]; split_ifs <;> decide
      by_cases hc : CovC r κ w ρ
      · rw [ind_t hc, one_mul, Lam_cls v' τ]
        by_cases h0 : a = 0 ∧ num τ 0 = 0
        · have e0 : v' (num τ 0) (num τ 1) (num τ 2) = 0 := if_pos h0
          rw [e0, if_neg]
          rintro ⟨h, -⟩
          rcases (h hr).2 with ⟨i, hi⟩ | ⟨i, hi⟩
          · exact (card_pos.mpr ⟨i, by simpa using hi⟩ : 0 < num κ 0).ne' h0.1
          · exact (card_pos.mpr ⟨i, by simpa [hit] using hi⟩ : 0 < num τ 0).ne' h0.2
        · have e0 : v' (num τ 0) (num τ 1) (num τ 2) = v (num τ 0) (num τ 1) (num τ 2) := if_neg h0
          rw [e0, if_pos]
          · exact hF τ
          · refine ⟨fun _ => ⟨hc, ?_⟩, fun h => absurd h hr.ne⟩
            by_contra h'
            push Not at h'
            refine h0 ⟨card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i _ => h'.1 i), card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i _ hi => ?_)⟩
            exact h'.2 i ((hit i).mp hi).1 ((hit i).mp hi).2
      · rw [ind_f hc, zero_mul, map_zero, if_neg fun h => hc (h.1 hr).1]
    rw [mean_tot]
    rw [div_le_iff₀ (by positivity)]
    refine (sum_le_sum fun ρ _ => h1 ρ).trans_eq ?_
    rw [← map_sum, law, kP_cnt r mon rfl w, Lam_out, map_sum, ← num_sum κ, sum_mul, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [map_sum, sum_mul, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    have e1 : ((cnt r w a b x e : Pl) * (mon 0 ^ x * mon 2 ^ e)) = (cnt r w a b x e : ℚ) • (MvPolynomial.X 0 ^ x * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ e) := by
      rw [MvPolynomial.smul_eq_C_mul, map_natCast, pow_zero, mul_one]; rfl
    rw [e1, map_smul, Lam_xxx, smul_eq_mul, add_assoc (num κ 0 + num κ 1), pow_add _ (num κ 0 + num κ 1)]
    change _ = _ / (tot r : ℚ) ^ (a + b) * _ * ((tot r : ℚ) ^ (a + b) * _)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ T0)]; ring
  rw [stp_zero]
  refine (umean_mono key).trans_eq ?_
  rw [umean_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [umean_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [umean_mul_right]
  have hT : Tq r (num κ 2) (num κ 3) v' x 0 e = if a = 0 ∧ x = 0 then 0 else Tq r (num κ 2) (num κ 3) v x 0 e := by
    unfold Tq Oq; rw [hv']; erw [Op_if _ _ _ (fun x => a = 0 ∧ x = 0) v, Op_if _ _ _ (fun x => a = 0 ∧ x = 0)]
  rw [hT, pr]
  split_ifs
  · simp
  · congr 1
    unfold umean
    rw [Fintype.card_fin, ← sum_div, div_div, mul_comm]

end
end ShrincsGolfCandidate.CodeW.Mean

end

section

/-!
# Capped step and last round (`CodeWMeanCap.lean`, copy of `S2795/MeanCap.lean`)

`cap_le`: the round counts as covered, and a near miss of owner or group counts as a hit. `last_le`: the last round by inclusion and exclusion.
-/

namespace ShrincsGolfCandidate.CodeW.Mean

open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Leaves that count as hits. -/
def hb (r : ℕ) : ℕ := if r = 0 then 4 else if r = 1 then 2 else 1

/-- Next class, near misses of owner and group promoted. -/
def np (r : ℕ) (c : Fin 4) (x : ℕ) : Fin 4 := if c ≤ 1 then (if x % ml (r + 1) = 0 then 0 else 3) else nt r c 0 x

theorem np_le (r : ℕ) (c : Fin 4) (x : ℕ) : np r c x ≤ nt r c 0 x := by
  unfold np
  by_cases hc : c ≤ 1
  · rw [if_pos hc]
    by_cases h : x % ml (r + 1) = 0
    · rw [if_pos h]; exact Fin.zero_le _
    · have h1 : x ≠ 0 := fun h' => h (by rw [h', Nat.zero_mod])
      rw [if_neg h, nt, if_neg h1, Nat.zero_mod, if_neg h]
  · rw [if_neg hc]

theorem cards : ∀ r < 14, cB r 2 1 = 1 ∧ cB r 2 2 = hb r - 1 ∧ cB r 2 3 = 2 ^ roundL r - hb r ∧ cB r 3 1 = 0 ∧ cB r 3 2 = hb r ∧
    cB r 3 3 = 2 ^ roundL r - hb r ∧ ((range (2 ^ roundL r)).filter fun x => np r 0 x = 0).card = hb r ∧
    ((range (2 ^ roundL r)).filter fun x => np r 0 x = 3).card = 2 ^ roundL r - hb r ∧
    ((range (2 ^ roundL r)).filter fun x => np r 0 x = 1).card = 0 ∧ ((range (2 ^ roundL r)).filter fun x => np r 0 x = 2).card = 0 := by
  decide +kernel

section
attribute [local instance 10] Classical.propDecidable

/-- Value of the capped step with `s` signatures in owner and group. -/
noncomputable def capV (r s h o : ℕ) (v : Fn3) : ℚ :=
  ∑ x ∈ range (s + 1), (s.choose x * hb r ^ x * (2 ^ roundL r - hb r : ℕ) ^ (s - x) : ℕ) / (2 ^ roundL r) ^ s * Tq r h o v x 0 0

/-- **Capped step.** -/
theorem cap_le {r : Fin 15} (hr : r.val < 14) {F : (I → Fin 4) → ℚ} (g : Good F) {v : Fn3} (hF : ∀ τ, F τ ≤ v (num τ 0) (num τ 1) (num τ 2))
    (κ : I → Fin 4) : Stp (Cov r) (Nx r) F κ ≤ capV r (num κ 0 + num κ 1) (num κ 2) (num κ 3) v := by
  have T0 : (tot r : ℚ) ≠ 0 := by exact_mod_cast (tot_pos r).ne'
  obtain ⟨-, -, -, -, -, -, c0, c3, c1, c2⟩ := cards r hr
  rw [stp_zero]
  refine (umean_mono fun w => (?_ : _ ≤ capV r (num κ 0 + num κ 1) (num κ 2) (num κ 3) v)).trans_eq (umean_const _ _)
  have h1 : ∀ ρ : I → Ot r, (if Cov r κ ((0, w), ρ) then F (fun i => nt r (κ i) 0 (ρ i).1) else 0) ≤ Lam v (∏ i, mon (np r (κ i) (ρ i).1)) := fun ρ => by
    rw [Lam_cls v fun i => np r (κ i) (ρ i).1]
    refine le_trans ?_ (hF _)
    split_ifs
    · exact g.anti _ _ fun i => np_le r (κ i) _
    · exact g.nn _
  rw [mean_tot, div_le_iff₀ (by positivity)]
  refine (sum_le_sum fun ρ _ => h1 ρ).trans_eq ?_
  have e0 : ∑ a : Ot r, mon (np r 0 a.1) = MvPolynomial.C (roundN r : ℚ) * (MvPolynomial.C (hb r : ℚ) * MvPolynomial.X 0 + MvPolynomial.C ((2 ^ roundL r - hb r : ℕ) : ℚ)) := by
    rw [sum_nt r (np r 0) mon, Fin.sum_univ_four, c0, c1, c2, c3]
    simp [mon]
  have e1 : ∑ a : Ot r, mon (np r 1 a.1) = ∑ a : Ot r, mon (np r 0 a.1) := rfl
  rw [← map_sum, sum_pi κ fun c (a : Ot r) => mon (np r c a.1), e1, e0, ← pow_add]
  change Lam v (_ * ou r mon 2 ^ _ * ou r mon 3 ^ _) = _
  rw [Lam_out, mul_pow, ← map_pow, ← MvPolynomial.smul_eq_C_mul, map_smul, add_pow, map_sum, capV, smul_eq_mul, ← num_sum κ, mul_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  set s := num κ 0 + num κ 1
  have e2 : ((MvPolynomial.C (hb r : ℚ) * MvPolynomial.X 0) ^ x * MvPolynomial.C ((2 ^ roundL r - hb r : ℕ) : ℚ) ^ (s - x) * (s.choose x : Pl)) =
      ((s.choose x * hb r ^ x * (2 ^ roundL r - hb r : ℕ) ^ (s - x) : ℕ) : ℚ) • (MvPolynomial.X 0 ^ x * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 0) := by
    rw [MvPolynomial.smul_eq_C_mul, pow_zero, pow_zero, mul_one, mul_one]
    push_cast; simp only [map_mul, map_pow, map_natCast]; ring
  rw [e2, map_smul, Lam_xxx, smul_eq_mul, add_assoc s, pow_add _ s, tot]
  have : (2 : ℚ) ^ roundL r ≠ 0 := by positivity
  push_cast
  rw [mul_pow _ _ s]
  field_simp

/-! ### Last round -/

/-- Outcomes that help no level of `J`. -/
noncomputable def gL (w : ℕ) (J : Finset ℕ) : ℕ := (univ.filter fun a : Ot 14 => ∀ j ∈ J, ¬ mtL 14 j 0 w a.1 a.2).card
noncomputable def lastV (a : ℕ) : ℚ := (∑ w : Fin (roundN 14), ∑ J ∈ (range 3).powerset, (-1) ^ J.card * (gL w J : ℚ) ^ a) / (roundN 14 * tot 14 ^ a)

theorem last_le {F : (I → Fin 4) → ℚ} (g : Good F) (κ : I → Fin 4) : Stp (Cov 14) (Nx 14) F κ ≤ lastV (num κ 0) := by
  have T0 : (tot 14 : ℚ) ≠ 0 := by exact_mod_cast (tot_pos 14).ne'
  rw [stp_zero]
  have key : ∀ w : Fin (roundN 14), umean (I → Ot 14) (fun ρ => if Cov 14 κ ((0, w), ρ) then F (fun i => nt 14 (κ i) 0 (ρ i).1) else 0) ≤
      (∑ J ∈ (range 3).powerset, (-1) ^ J.card * (gL w J : ℚ) ^ num κ 0) / tot 14 ^ num κ 0 := fun w => by
    have h1 : ∀ ρ : I → Ot 14, (if Cov 14 κ ((0, w), ρ) then F (fun i => nt 14 (κ i) 0 (ρ i).1) else 0) ≤
        ∑ J ∈ (range 3).powerset, (-1) ^ J.card * ∏ i, (![fun a : Ot 14 => ind ℚ (∀ j ∈ J, ¬ mtL 14 j 0 w a.1 a.2), 1, 1, 1] (κ i)) (ρ i) := fun ρ => by
      have e : ind ℚ (∀ j ∈ range 3, ¬ ∀ i, ¬ (κ i = 0 ∧ mtL 14 j 0 w (ρ i).1 (ρ i).2)) =
          ∑ J ∈ (range 3).powerset, (-1) ^ J.card * ∏ i, (![fun a : Ot 14 => ind ℚ (∀ j ∈ J, ¬ mtL 14 j 0 w a.1 a.2), 1, 1, 1] (κ i)) (ρ i) := by
        rw [ind_all]
        simp_rw [ind_not, sub_eq_add_neg, neg_eq_neg_one_mul (ind ℚ _)]
        rw [prod_one_add]
        refine sum_congr rfl fun J _ => ?_
        rw [prod_mul_distrib, prod_const, ← ind_all]
        congr 1
        have e := ind_all (S := ℚ) univ fun i => κ i = 0 → ∀ j ∈ J, ¬ mtL 14 j 0 w (ρ i).1 (ρ i).2
        rw [ind_iff (q := ∀ i ∈ univ, κ i = 0 → ∀ j ∈ J, ¬ mtL 14 j 0 w (ρ i).1 (ρ i).2)
          ⟨fun h i _ hi j hj hm => h j hj i ⟨hi, hm⟩, fun h j hj i hi => h i (mem_univ i) hi.1 j hj hi.2⟩, e]
        refine prod_congr rfl fun i _ => ?_
        generalize κ i = c
        fin_cases c <;> simp [ind]
      rw [← e]
      by_cases hc : Cov 14 κ ((0, w), ρ)
      · rw [if_pos hc, ind_t]
        · exact g.one _
        · intro j hj h
          obtain ⟨i, hi⟩ := hc.2 rfl j (mem_range.mp hj)
          exact h i hi
      · rw [if_neg hc]; unfold ind; split_ifs <;> norm_num
    rw [mean_tot, div_le_iff₀ (by positivity)]
    refine (sum_le_sum fun ρ _ => h1 ρ).trans_eq ?_
    rw [sum_comm, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ T0), sum_mul, sum_mul]
    refine sum_congr rfl fun J _ => ?_
    rw [← mul_sum, sum_pi κ ![fun a : Ot 14 => ind ℚ (∀ j ∈ J, ¬ mtL 14 j 0 w a.1 a.2), 1, 1, 1], ← num_sum κ]
    have e1 : ∑ a : Ot 14, (1 : Ot 14 → ℚ) a = tot 14 := by simp [← card_Ot]
    have e2 : ∑ a : Ot 14, ind ℚ (∀ j ∈ J, ¬ mtL 14 j 0 w a.1 a.2) = gL w J := by unfold ind gL; rw [card_filter]; push_cast; exact sum_congr rfl fun a _ => by congr
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, e1, e2, pow_add]
    ring
  refine (umean_mono key).trans_eq ?_
  unfold umean lastV
  rw [← sum_div, div_div, Fintype.card_fin, mul_comm (tot 14 ^ _ : ℚ)]
end
end ShrincsGolfCandidate.CodeW.Mean

end

section

/-! # Digits of packed integers (`CodeWMeanDig.lean`, copy of `S2795/MeanDig.lean`) -/

namespace ShrincsGolfCandidate.CodeW.Mean

open Finset Polynomial

/-- Digit `i` of `N` in base `B`. -/
def dg (B N i : ℕ) : ℕ := N / B ^ i % B

theorem dg_sum {B : ℕ} (hB : 0 < B) (f : ℕ → ℕ) (hf : ∀ i, f i < B) : ∀ (n k : ℕ), dg B (∑ i ∈ range n, f i * B ^ i) k = if k < n then f k else 0
  | 0, k => by simp [dg]
  | n + 1, 0 => by
    rw [sum_range_succ', dg, pow_zero, Nat.div_one, if_pos n.succ_pos, mul_one, Nat.add_mod]
    have : (∑ i ∈ range n, f (i + 1) * B ^ (i + 1)) % B = 0 := Nat.mod_eq_zero_of_dvd (dvd_sum fun i _ => Dvd.dvd.mul_left (dvd_pow_self B i.succ_ne_zero) _)
    rw [this, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (hf 0)]
  | n + 1, k + 1 => by
    have h := dg_sum hB (fun i => f (i + 1)) (fun i => hf _) n k
    have e : (∑ i ∈ range (n + 1), f i * B ^ i) / B = ∑ i ∈ range n, f (i + 1) * B ^ i := by
      rw [sum_range_succ', pow_zero, mul_one]
      have : ∑ i ∈ range n, f (i + 1) * B ^ (i + 1) = B * ∑ i ∈ range n, f (i + 1) * B ^ i := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      rw [this, Nat.mul_add_div hB, Nat.div_eq_of_lt (hf 0), add_zero]
    unfold dg at h ⊢
    rw [pow_succ', ← Nat.div_div_eq_div_mul, e, h]
    simp only [Nat.add_lt_add_iff_right]

theorem dg_eval {B : ℕ} (hB : 0 < B) (p : ℕ[X]) (h : ∀ i, p.coeff i < B) (i : ℕ) : dg B (p.eval B) i = p.coeff i := by
  rw [eval_eq_sum_range, dg_sum hB _ h]
  split_ifs with h'
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem exp_dg {B : ℕ} (hB : 0 < B) : ∀ (n N : ℕ), N < B ^ n → ∑ i ∈ range n, dg B N i * B ^ i = N
  | 0, N, h => by simp at h ⊢; omega
  | n + 1, N, h => by
    have h' := exp_dg hB n (N / B) (Nat.div_lt_of_lt_mul (by rwa [← pow_succ']))
    rw [sum_range_succ']
    have : ∑ i ∈ range n, dg B N (i + 1) * B ^ (i + 1) = B * (N / B) := by
      conv_rhs => rw [← h', mul_sum]
      exact sum_congr rfl fun i _ => by rw [dg, dg, pow_succ', Nat.div_div_eq_div_mul]; ring
    rw [this, dg, pow_zero, Nat.div_one, mul_one, Nat.div_add_mod]

/-- `N` as a polynomial in the base. -/
noncomputable def toP (B N : ℕ) : ℕ[X] := ∑ i ∈ range (N + 1), monomial i (dg B N i)

theorem dg_big {B : ℕ} (hB : 1 < B) {N i : ℕ} (h : N < i) : dg B N i = 0 := by
  rw [dg, Nat.div_eq_of_lt ((h.trans (Nat.lt_pow_self hB))), Nat.zero_mod]
theorem toP_coeff {B : ℕ} (hB : 1 < B) (N i : ℕ) : (toP B N).coeff i = dg B N i := by
  rw [toP, finsetSum_coeff]
  simp only [coeff_monomial, sum_ite_eq', mem_range]
  split_ifs with h
  · rfl
  · exact (dg_big hB (by omega)).symm
theorem toP_eval {B : ℕ} (hB : 1 < B) (N : ℕ) : (toP B N).eval B = N := by
  rw [toP, eval_finsetSum]
  simp only [eval_monomial]
  exact exp_dg (by omega) _ _ ((Nat.lt_succ_self N).trans (Nat.lt_pow_self hB))

/-- Digits of `c * P + d * Q`. -/
theorem dg_lin {B : ℕ} (hB : 1 < B) (c d P Q : ℕ) (h : ∀ i, c * dg B P i + d * dg B Q i < B) (i : ℕ) :
    dg B (c * P + d * Q) i = c * dg B P i + d * dg B Q i := by
  have e : ∀ i, (C c * toP B P + C d * toP B Q).coeff i = c * dg B P i + d * dg B Q i := fun i => by
    rw [coeff_add, coeff_C_mul, coeff_C_mul, toP_coeff hB, toP_coeff hB]
  have := dg_eval (B := B) (by omega) (C c * toP B P + C d * toP B Q) (fun i => by rw [e]; exact h i) i
  rw [e, eval_add, eval_mul, eval_mul, eval_C, eval_C, toP_eval hB, toP_eval hB] at this
  exact this

theorem dg_shift (B N n i : ℕ) : dg B (N / B ^ n) i = dg B N (i + n) := by
  unfold dg; rw [Nat.div_div_eq_div_mul, ← pow_add, add_comm]

theorem dg_zero (B i : ℕ) : dg B 0 i = 0 := by simp [dg]

/-- Digits of a low part and a shifted high part. -/
theorem dg_join {B : ℕ} (hB : 1 < B) (P Q n i : ℕ) : dg B (P % B ^ n + Q * B ^ n) i = if i < n then dg B P i else dg B Q (i - n) := by
  have hp : 0 < B ^ n := by positivity
  split_ifs with h
  · have d : B ^ i * B ∣ B ^ n := by rw [← pow_succ]; exact pow_dvd_pow B h
    unfold dg
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, Nat.add_mod, Nat.mod_mod_of_dvd _ d, Nat.mod_eq_zero_of_dvd (d.mul_left Q), add_zero,
      Nat.mod_mod]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
    rw [Nat.add_sub_cancel_left, dg, dg, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (Nat.mod_lt _ hp), zero_add]

/-- Digits of a product. -/
theorem dg_mul {B : ℕ} (hB : 1 < B) (p : ℕ[X]) (Q : ℕ) (h : ∀ i, (p * toP B Q).coeff i < B) (s : ℕ) :
    dg B (p.eval B * Q) s = ∑ x ∈ range (s + 1), p.coeff (s - x) * dg B Q x := by
  have := dg_eval (by omega) _ h s
  rw [eval_mul, toP_eval hB] at this
  rw [this, coeff_mul, ← Nat.sum_antidiagonal_swap, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Prod.swap, toP_coeff hB]

/-- Coefficients of a product are at most (sum of coefficients) times (largest digit). -/
theorem coeff_mul_le {B Q D : ℕ} (hB : 1 < B) (p : ℕ[X]) (h : ∀ i, dg B Q i ≤ D) (s : ℕ) : (p * toP B Q).coeff s ≤ p.eval 1 * D := by
  rw [coeff_mul, eval_eq_sum_range, sum_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [one_pow, mul_one, toP_coeff hB]
  refine (sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h _)).trans ?_
  rcases le_total (s + 1) (p.natDegree + 1) with h' | h'
  · exact sum_le_sum_of_subset (range_subset_range.mpr h')
  · refine (sum_subset (range_subset_range.mpr h') fun i _ hi => ?_).ge
    rw [coeff_eq_zero_of_natDegree_lt (by simpa using hi), zero_mul]

end ShrincsGolfCandidate.CodeW.Mean

end

section
/-!
# Kernel program of the mean tables (`CodeWMeanProg.lean`, copy of `S2795/MeanProg.lean`)

State of a round at `q` signatures: `G k` packs the values for owner load `x < 8`, `l` other group members and `k` signatures with the same low
bits in slot `x + 8 * l`; `R k` packs those for owner load `x ≥ 8` in slot `x - 8 + l`. Slots have `W` bits. All recursive calls have small
arguments, so the kernel's cache works as a memo table and no large literal becomes part of a term.
-/

namespace ShrincsGolfCandidate.CodeW.Mean
/-- Continue with the literal value of `n`. -/
noncomputable def fn {β : Type} (n : Nat) (k : Nat → β) : β := Nat.rec (motive := fun _ => β) (k 0) (fun m _ => k m) (Nat.succ n)
noncomputable def nth {α : Type} (d : α) (l : List α) : Nat → α :=
  List.rec (motive := fun _ => Nat → α) (fun _ => d) (fun a _ ih n => Nat.rec (motive := fun _ => α) a (fun m _ => ih m) n) l
noncomputable def mask (w : Nat) : Nat := Nat.sub (Nat.pow 2 w) 1
noncomputable def sl (W P i : Nat) : Nat := Nat.land (Nat.shiftRight P (Nat.mul W i)) (mask W)
/-- `h` signatures with the same low bits: stay away (`c`), join the group (shift by `w`), move to load `k + 1` (`e`). -/
noncomputable def Ec (c e w : Nat) (V : Nat → Nat) (h : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) V
    (fun _ ih k => fn (Nat.succ k) fun j => Nat.add (Nat.add (Nat.mul c (ih k)) (Nat.shiftRight (ih k) w)) (Nat.mul e (ih j))) h
/-- `o` other signatures: each one moves to load `k + 1` with weight `d`. -/
noncomputable def Oc (c d : Nat) (V : Nat → Nat) (o : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) V (fun _ ih k => fn (Nat.succ k) fun j => Nat.add (Nat.mul c (ih k)) (Nat.mul d (ih j))) o
/-- Owner loads 0 to 7 from `G`, from 8 on from `R`. -/
noncomputable def tv (W G R : Nat) : Nat := Nat.add (Nat.land G (mask (Nat.mul W 8))) (Nat.shiftLeft R (Nat.mul W 8))
/-- Row of hits after `h` low-bit and `o` other signatures. -/
noncomputable def Uu (W c t : Nat) (G R : Nat → Nat) (h o k : Nat) : Nat :=
  Oc c t (fun k => tv W (Ec c (Nat.pred t) (Nat.mul W 8) G h k) (Ec c (Nat.pred t) W R h k)) o k
/-- Slot `s` of `P`, divided by `2 ^ t`, plus 1. -/
noncomputable def cut (W s t P : Nat) : Nat := Nat.succ (Nat.shiftRight (sl W P s) t)
noncomputable def horner (W : Nat) (l : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun r => r) (fun a _ ih r => ih (Nat.add (Nat.shiftLeft r W) a)) l
/-- Sum over the rows `e = 0, 1, ..` of a law table. -/
noncomputable def dot (W : Nat) (U : Nat → Nat) (l : List (List Nat)) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun a _ ih e => fn (Nat.succ e) fun f => Nat.add (Nat.mul (horner W a 0) (U e)) (ih f)) l
noncomputable def capc (W L q c t : Nat) (G R : Nat → Nat) (h s : Nat) : Nat :=
  fn (Nat.sub (Nat.sub q h) s) fun o => cut W s (Nat.mul L q) (Nat.mul (Nat.pow (Nat.add t (Nat.mul c (Nat.pow 2 W))) s) (Uu W c t G R h o 0))
noncomputable def celc (W L M q c t : Nat) (T : Nat → Nat → List (List Nat)) (G R : Nat → Nat) (h s a : Nat) : Nat :=
  fn (Nat.sub (Nat.sub q h) s) fun o => cut W s (Nat.add M (Nat.mul L (Nat.add h o))) (dot W (Uu W c t G R h o) (T s a) 0)
/-- `p 0 && .. && p (n - 1)`. -/
noncomputable def all (n : Nat) (p : Nat → Bool) : Bool := Nat.rec true (fun i ih => cond (p i) ih false) n
/-- Row `h` of the new state `G' R'` is large enough. -/
noncomputable def okR (W L M q CS c t : Nat) (T : Nat → Nat → List (List Nat)) (G R G' R' : Nat → Nat) (h : Nat) : Bool :=
  all (Nat.succ (Nat.sub q h)) fun s =>
    cond (cond (Nat.ble 8 s) (Nat.ble (capc W L q c t G R h s) (sl W (R' h) (Nat.sub s 8))) true)
      (all (cond (Nat.ble 8 s) 8 (Nat.succ s)) fun a => Nat.ble (cond (Nat.ble CS s) (capc W L q c t G R h s) (celc W L M q c t T G R h s a))
        (sl W (G' h) (Nat.add a (Nat.mul 8 (Nat.sub s a))))) false
/-- All slots are below `2 ^ w`. -/
noncomputable def okM (W w n : Nat) (G : Nat → Nat) (q : Nat) : Bool :=
  all (Nat.succ q) fun k => Nat.beq (Nat.land (G k) (Nat.mul (mask w) (Nat.div (Nat.sub (Nat.pow (Nat.pow 2 W) n) 1) (Nat.sub (Nat.pow 2 W) 1)))) (G k)
/-- `f 0 + .. + f (n - 1)`. -/
noncomputable def sumN (n : Nat) (f : Nat → Nat) : Nat := Nat.rec 0 (fun i ih => Nat.add ih (f i)) n
/-- Binomial coefficients. -/
noncomputable def ch (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun k => Nat.rec 1 (fun _ _ => 0) k) (fun _ ih k => Nat.rec 1 (fun j _ => Nat.add (ih j) (ih (Nat.succ j))) k) n
/-- The first state is at least the last-round values `l`, and at least 1 from owner load 8 on. -/
noncomputable def okS (W E q : Nat) (l : List Nat) (G R : Nat → Nat) : Bool :=
  all (Nat.succ q) fun h => all (Nat.succ (Nat.sub q h)) fun s =>
    cond (cond (Nat.ble 8 s) (Nat.ble (Nat.pow 2 E) (sl W (R h) (Nat.sub s 8))) true)
      (all (cond (Nat.ble 8 s) 8 (Nat.succ s)) fun a => Nat.ble (nth 0 l a) (sl W (G h) (Nat.add a (Nat.mul 8 (Nat.sub s a))))) false
/-- Round 0: cell for `h` low-bit signatures and `s` in owner and group, law row `a`. -/
noncomputable def cel0 (W M q CS : Nat) (T : Nat → Nat → List (List Nat)) (G R : Nat → Nat) (a h s : Nat) : Nat :=
  cond (Nat.ble CS s) (capc W 4 q 12 4 G R h s) (celc W 4 M q 12 4 T G R h s a)
/-- Mean over the first owners: weights `w0`, `w2`, `w3` of owner or group, low bits, others. -/
noncomputable def fin0 (q w0 w2 w3 : Nat) (f : Nat → Nat → Nat) : Nat :=
  sumN (Nat.succ q) fun h => Nat.mul (Nat.mul (ch q h) (Nat.pow w2 h)) (sumN (Nat.succ (Nat.sub q h)) fun s =>
    Nat.mul (Nat.mul (ch (Nat.sub q h) s) (Nat.mul (Nat.pow w0 s) (Nat.pow w3 (Nat.sub (Nat.sub q h) s)))) (f h s))
noncomputable def ok0 (E q t w0 w2 w3 : Nat) (f : Nat → Nat → Nat) : Bool :=
  Nat.ble (Nat.mul (fin0 q w0 w2 w3 f) (Nat.pow 2 200)) (Nat.mul t (Nat.mul (Nat.pow 64 q) (Nat.pow 2 E)))
/-- Cell `a` of row `s` of a law table. -/
noncomputable def lt (T : List (List (List (List Nat)))) (s a : Nat) : List (List Nat) := nth [] (nth [] T s) a
end ShrincsGolfCandidate.CodeW.Mean

end

section

/-! # The kernel program bounds the chain (`CodeWMeanSound.lean`, copy of `S2795/MeanSound.lean`) -/

namespace ShrincsGolfCandidate.CodeW.Mean

open Finset Polynomial

theorem fn_eq {β : Type} (n : ℕ) (k : ℕ → β) : fn n k = k n := rfl
theorem mask_eq (w : ℕ) : mask w = 2 ^ w - 1 := rfl
theorem sl_eq (W P i : ℕ) : sl W P i = dg (2 ^ W) P i := by
  change (P >>> (W * i)) &&& (2 ^ W - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]; rfl
theorem all_eq {n : ℕ} {p : ℕ → Bool} : all n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [all]
  | succ n ih =>
    have e : all (n + 1) p = cond (p n) (all n p) false := rfl
    rw [e]
    cases h : p n
    · simp only [cond_false, Bool.false_eq_true, false_iff]; exact fun h' => by simpa [h] using h' n n.lt_succ_self
    · rw [cond_true, ih]
      exact ⟨fun h' i hi => (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (h' i) fun e => e ▸ h, fun h' i hi => h' i (by omega)⟩

/-! ### Chains -/

/-- One more signature, on integers. -/
def Opn (c b e : ℕ) (v : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ := fun x j k => c * v x j k + b * v x (j + 1) k + e * v x j (k + 1)

theorem Op_cast (c b e : ℕ) (d D : ℚ) (hd : d ≠ 0) (f : ℕ → ℕ → ℕ → ℕ) :
    Op (c / d) (b / d) (e / d) (fun x j k => (f x j k : ℚ) / D) = fun x j k => (Opn c b e f x j k : ℚ) / (d * D) := by
  funext x j k; unfold Op Opn; push_cast
  by_cases hD : D = 0
  · simp [hD]
  · field_simp

theorem Op_iter (c b e : ℕ) (d : ℚ) (hd : d ≠ 0) (n : ℕ) (D : ℚ) (f : ℕ → ℕ → ℕ → ℕ) :
    (Op (c / d) (b / d) (e / d))^[n] (fun x j k => (f x j k : ℚ) / D) = fun x j k => ((Opn c b e)^[n] f x j k : ℚ) / (d ^ n * D) := by
  induction n generalizing D f with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, Op_cast _ _ _ _ _ hd, ih, Function.iterate_succ_apply]; funext x j k; rw [pow_succ, mul_assoc]

section chain
variable {W c t D : ℕ} {G R : ℕ → ℕ}

/-- Value at owner load `x`, `l` other group members, `k` low-bit signatures. -/
def stv (W : ℕ) (G R : ℕ → ℕ) (x l k : ℕ) : ℕ := if x < 8 then dg (2 ^ W) (G k) (x + 8 * l) else dg (2 ^ W) (R k) (x - 8 + l)

theorem Ec_dg (hW : 1 < 2 ^ W) (ht : 1 ≤ t) (n : ℕ) (V : ℕ → ℕ) (hV : ∀ k i, dg (2 ^ W) (V k) i ≤ D) : ∀ h, D * (c + t) ^ h < 2 ^ W →
    (∀ k i, dg (2 ^ W) (Ec c (Nat.pred t) (Nat.mul W n) V h k) i ≤ D * (c + t) ^ h) ∧ ∀ h' < h, ∀ k i,
      dg (2 ^ W) (Ec c (Nat.pred t) (Nat.mul W n) V (h' + 1) k) i = c * dg (2 ^ W) (Ec c (Nat.pred t) (Nat.mul W n) V h' k) i +
        1 * dg (2 ^ W) (Ec c (Nat.pred t) (Nat.mul W n) V h' k) (i + n) + (t - 1) * dg (2 ^ W) (Ec c (Nat.pred t) (Nat.mul W n) V h' (k + 1)) i
  | 0, _ => ⟨fun k i => by rw [pow_zero, mul_one]; exact hV k i, fun h' hh => absurd hh (Nat.not_lt_zero _)⟩
  | h + 1, hb => by
    have hle : D * (c + t) ^ h ≤ D * (c + t) ^ (h + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h.le_succ)
    obtain ⟨i1, i2⟩ := Ec_dg hW ht n V hV h (hle.trans_lt hb)
    set f := Ec c (Nat.pred t) (Nat.mul W n) V h with hf
    have e : ∀ k, Ec c (Nat.pred t) (Nat.mul W n) V (h + 1) k = 1 * (c * f k + 1 * (f k / (2 ^ W) ^ n)) + (t - 1) * f (k + 1) := fun k => by
      change c * f k + (f k >>> (W * n)) + (t - 1) * f (k + 1) = _
      rw [Nat.shiftRight_eq_div_pow, pow_mul, one_mul, one_mul]
    have b1 : ∀ k i, c * dg (2 ^ W) (f k) i + 1 * dg (2 ^ W) (f k) (i + n) + (t - 1) * dg (2 ^ W) (f (k + 1)) i ≤ D * (c + t) ^ (h + 1) := fun k i => by
      have a1 := Nat.mul_le_mul_left c (i1 k i)
      have a2 := i1 k (i + n)
      have a3 := Nat.mul_le_mul_left (t - 1) (i1 (k + 1) i)
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
      rw [Nat.add_sub_cancel_left] at a3 ⊢
      calc _ ≤ c * (D * (c + (1 + u)) ^ h) + 1 * (D * (c + (1 + u)) ^ h) + u * (D * (c + (1 + u)) ^ h) := by omega
        _ = _ := by ring
    have s1 : ∀ k i, dg (2 ^ W) (c * f k + 1 * (f k / (2 ^ W) ^ n)) i = c * dg (2 ^ W) (f k) i + 1 * dg (2 ^ W) (f k) (i + n) := fun k i => by
      rw [dg_lin hW, dg_shift]
      intro j; rw [dg_shift]; exact ((Nat.le_add_right _ _).trans (b1 k j)).trans_lt hb
    have s2 : ∀ k i, dg (2 ^ W) (Ec c (Nat.pred t) (Nat.mul W n) V (h + 1) k) i =
        c * dg (2 ^ W) (f k) i + 1 * dg (2 ^ W) (f k) (i + n) + (t - 1) * dg (2 ^ W) (f (k + 1)) i := fun k i => by
      rw [e, dg_lin hW, s1, one_mul (_ + _)]
      intro j; rw [s1, one_mul (_ + _)]; exact (b1 k j).trans_lt hb
    refine ⟨fun k i => (s2 k i).trans_le (b1 k i), fun h' hh => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hh with h1 | rfl
    · exact i2 h' h1
    · exact s2

theorem Oc_dg (hW : 1 < 2 ^ W) (hc : 1 ≤ c + t) (V : ℕ → ℕ) (hV : ∀ k i, dg (2 ^ W) (V k) i ≤ D) : ∀ o, D * (c + t) ^ o < 2 ^ W →
    (∀ k i, dg (2 ^ W) (Oc c t V o k) i ≤ D * (c + t) ^ o) ∧ ∀ o' < o, ∀ k i,
      dg (2 ^ W) (Oc c t V (o' + 1) k) i = c * dg (2 ^ W) (Oc c t V o' k) i + t * dg (2 ^ W) (Oc c t V o' (k + 1)) i
  | 0, _ => ⟨fun k i => by rw [pow_zero, mul_one]; exact hV k i, fun h' hh => absurd hh (Nat.not_lt_zero _)⟩
  | o + 1, hb => by
    have hle : D * (c + t) ^ o ≤ D * (c + t) ^ (o + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hc o.le_succ)
    obtain ⟨i1, i2⟩ := Oc_dg hW hc V hV o (hle.trans_lt hb)
    have b1 : ∀ k i, c * dg (2 ^ W) (Oc c t V o k) i + t * dg (2 ^ W) (Oc c t V o (k + 1)) i ≤ D * (c + t) ^ (o + 1) := fun k i => by
      have a1 := Nat.mul_le_mul_left c (i1 k i)
      have a3 := Nat.mul_le_mul_left t (i1 (k + 1) i)
      calc _ ≤ c * (D * (c + t) ^ o) + t * (D * (c + t) ^ o) := by omega
        _ = _ := by ring
    have s2 : ∀ k i, dg (2 ^ W) (Oc c t V (o + 1) k) i = c * dg (2 ^ W) (Oc c t V o k) i + t * dg (2 ^ W) (Oc c t V o (k + 1)) i := fun k i =>
      dg_lin hW c t _ _ (fun j => (b1 k j).trans_lt hb) i
    refine ⟨fun k i => (s2 k i).trans_le (b1 k i), fun h' hh => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hh with h1 | rfl
    · exact i2 h' h1
    · exact s2

theorem tv_dg (hW : 1 < 2 ^ W) (P Q i : ℕ) : dg (2 ^ W) (tv W P Q) i = if i < 8 then dg (2 ^ W) P i else dg (2 ^ W) Q (i - 8) := by
  rw [← dg_join hW]
  change dg _ ((P &&& (2 ^ (W * 8) - 1)) + Q <<< (W * 8)) i = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, pow_mul]

/-- **Slots of `Uu`.** -/
theorem Uu_dg (hW : 1 < 2 ^ W) (ht : 1 ≤ t) (hG : ∀ k i, dg (2 ^ W) (G k) i ≤ D) (hR : ∀ k i, dg (2 ^ W) (R k) i ≤ D) {h o : ℕ}
    (hb : D * (c + t) ^ (h + o) < 2 ^ W) (k x : ℕ) : dg (2 ^ W) (Uu W c t G R h o k) x = (Opn c 0 t)^[o] ((Opn c 1 (t - 1))^[h] (stv W G R)) x 0 k ∧
      dg (2 ^ W) (Uu W c t G R h o k) x ≤ D * (c + t) ^ (h + o) := by
  have hbh : D * (c + t) ^ h < 2 ^ W := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))).trans_lt hb
  obtain ⟨g1, g2⟩ := Ec_dg (c := c) hW ht 8 G hG h hbh
  obtain ⟨r1, r2⟩ := Ec_dg (c := c) hW ht 1 R hR h hbh
  rw [show Nat.mul W 1 = W from Nat.mul_one W] at r1 r2
  have key : ∀ h' ≤ h, ∀ x l k, (Opn c 1 (t - 1))^[h'] (stv W G R) x l k = if x < 8 then dg (2 ^ W) (Ec c (Nat.pred t) (Nat.mul W 8) G h' k) (x + 8 * l)
      else dg (2 ^ W) (Ec c (Nat.pred t) W R h' k) (x - 8 + l) := by
    intro h'
    induction h' with
    | zero => intro _ x l k; rfl
    | succ n ih =>
      intro hn x l k
      have ih := ih (by omega)
      rw [Function.iterate_succ_apply', Opn, ih, ih, ih]
      split_ifs
      · rw [g2 n (by omega), mul_add, ← add_assoc]
      · rw [r2 n (by omega), ← add_assoc]
  set V : ℕ → ℕ := fun k => tv W (Ec c (Nat.pred t) (Nat.mul W 8) G h k) (Ec c (Nat.pred t) W R h k) with hV
  have vd : ∀ k i, dg (2 ^ W) (V k) i = (Opn c 1 (t - 1))^[h] (stv W G R) i 0 k := fun k i => by
    rw [key h le_rfl, hV, tv_dg hW]; simp only [mul_zero, add_zero]
  have vb : ∀ k i, dg (2 ^ W) (V k) i ≤ D * (c + t) ^ h := fun k i => by
    rw [hV, tv_dg hW]; split_ifs; exacts [g1 _ _, r1 _ _]
  obtain ⟨o1, o2⟩ := Oc_dg (c := c) (t := t) hW (by omega) V vb o (by rwa [mul_assoc, ← pow_add])
  refine ⟨?_, (o1 k x).trans_eq (by rw [mul_assoc, ← pow_add])⟩
  have : ∀ o' ≤ o, ∀ x k, dg (2 ^ W) (Oc c t V o' k) x = (Opn c 0 t)^[o'] ((Opn c 1 (t - 1))^[h] (stv W G R)) x 0 k := by
    intro o'
    induction o' with
    | zero => intro _ x k; exact vd k x
    | succ n ih =>
      intro hn x k
      have ih := ih (by omega)
      rw [Function.iterate_succ_apply', Opn, ← ih, ← ih, o2 n (by omega), zero_mul, add_zero]
  exact this o le_rfl x k
end chain

/-! ### Rows of the law table -/

noncomputable def rowP : List ℕ → ℕ[X]
  | [] => 0
  | a :: l => C a * X ^ l.length + rowP l

theorem horner_eq (W : ℕ) : ∀ (l : List ℕ) (r : ℕ), horner W l r = r * (2 ^ W) ^ l.length + (rowP l).eval (2 ^ W)
  | [], r => by simp [horner, rowP]
  | a :: l, r => by
    change horner W l ((r <<< W) + a) = _
    rw [horner_eq W l, Nat.shiftLeft_eq, rowP, eval_add, eval_mul, eval_C, eval_pow, eval_X, List.length_cons]; ring

theorem rowP_big : ∀ (l : List ℕ) (j : ℕ), l.length ≤ j → (rowP l).coeff j = 0
  | [], _, _ => by simp [rowP]
  | a :: l, j, h => by
    rw [List.length_cons] at h
    rw [rowP, coeff_add, rowP_big l j (by omega), coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
theorem rowP_coeff : ∀ (l : List ℕ) (x : ℕ), x < l.length → (rowP l).coeff (l.length - 1 - x) = l.getD x 0
  | a :: l, 0, _ => by
    rw [rowP, coeff_add, rowP_big l _ (by simp), coeff_C_mul, coeff_X_pow, if_pos (by simp)]; simp
  | a :: l, x + 1, h => by
    rw [List.length_cons] at h
    have e : (a :: l).length - 1 - (x + 1) = l.length - 1 - x := by rw [List.length_cons]; omega
    rw [e, rowP, coeff_add, rowP_coeff l x (by omega), coeff_C_mul, coeff_X_pow, if_neg (by omega)]; simp
theorem rowP_one : ∀ l : List ℕ, (rowP l).eval 1 = l.sum
  | [] => by simp [rowP]
  | a :: l => by simp [rowP, rowP_one l]

theorem dot_eq (W : ℕ) (U : ℕ → ℕ) : ∀ (l : List (List ℕ)) (e : ℕ), dot W U l e = ∑ i ∈ range l.length, (rowP (l.getD i [])).eval (2 ^ W) * U (e + i)
  | [], e => by simp [dot]
  | a :: l, e => by
    change horner W a 0 * U e + dot W U l (e + 1) = _
    rw [dot_eq W U l, horner_eq, List.length_cons, sum_range_succ', add_comm]
    simp [add_assoc, add_comm 1]

/-- Slot `s` of a sum of products. -/
theorem dot_dg {W s D : ℕ} (hW : 1 < 2 ^ W) (U : ℕ → ℕ) (hU : ∀ k i, dg (2 ^ W) (U k) i ≤ D) (l : List (List ℕ)) (hl : ∀ r ∈ l, r.length = s + 1)
    (hs : (l.map List.sum).sum * D < 2 ^ W) : dg (2 ^ W) (dot W U l 0) s = ∑ e ∈ range l.length, ∑ x ∈ range (s + 1), (l.getD e []).getD x 0 * dg (2 ^ W) (U e) x := by
  have len : ∀ e < l.length, (l.getD e []).length = s + 1 := fun e he => hl _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he]; exact List.getElem_mem he)
  have e1 : dot W U l 0 = (∑ e ∈ range l.length, rowP (l.getD e []) * toP (2 ^ W) (U e)).eval (2 ^ W) := by
    rw [dot_eq, eval_finsetSum]; exact sum_congr rfl fun e _ => by rw [eval_mul, toP_eval hW, zero_add]
  have e2 : (l.map List.sum).sum = ∑ e ∈ range l.length, (l.getD e []).sum := by
    rw [← Fin.sum_univ_eq_sum_range (fun e => (l.getD e []).sum), ← List.sum_ofFn]
    congr 1
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp
  rw [e1, dg_eval (by omega)]
  · rw [finsetSum_coeff]
    refine sum_congr rfl fun e he => ?_
    have le := len e (mem_range.mp he)
    rw [coeff_mul, ← Nat.sum_antidiagonal_swap, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_congr rfl fun x hx => ?_
    simp only [Prod.swap, toP_coeff hW]
    rw [← rowP_coeff _ x (by rw [le]; exact mem_range.mp hx), le, Nat.add_sub_cancel]
  · intro i
    refine lt_of_le_of_lt ?_ hs
    rw [finsetSum_coeff, e2, sum_mul]
    exact sum_le_sum fun e _ => (coeff_mul_le hW _ (hU e) i).trans_eq (by rw [rowP_one])

/-- Slot `s` of the capped product. -/
theorem cap_dg {W s c t D U : ℕ} (hW : 1 < 2 ^ W) (hU : ∀ i, dg (2 ^ W) U i ≤ D) (hb : (c + t) ^ s * D < 2 ^ W) :
    dg (2 ^ W) ((t + c * 2 ^ W) ^ s * U) s = ∑ x ∈ range (s + 1), s.choose x * t ^ x * c ^ (s - x) * dg (2 ^ W) U x := by
  set p : ℕ[X] := (C c * X + C t) ^ s with hp
  have e : (t + c * 2 ^ W) ^ s = p.eval (2 ^ W) := by simp [hp, add_comm]
  have e1 : p.eval 1 = (c + t) ^ s := by simp [hp]
  rw [e, dg_mul hW p U fun i => ((coeff_mul_le hW p hU i).trans_eq (by rw [e1])).trans_lt hb]
  refine sum_congr rfl fun x hx => ?_
  have hx : x ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hx)
  congr 1
  have e2 : p = ∑ m ∈ range (s + 1), C (c ^ m * t ^ (s - m) * s.choose m) * X ^ m := by
    rw [hp, add_pow]; refine sum_congr rfl fun m _ => ?_
    simp only [C_mul, C_pow, mul_pow]
    rw [← C_eq_natCast, Nat.cast_id]; ring
  rw [e2, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq, if_pos (mem_range.mpr (by omega)), Nat.choose_symm hx, Nat.sub_sub_self hx]; ring

/-! ### One round -/

theorem okM_le {W w n q : ℕ} {G : ℕ → ℕ} (hw : w ≤ W) (hW : 1 < 2 ^ W) (h : okM W w n G q = true) {k : ℕ} (hk : k ≤ q) (i : ℕ) :
    dg (2 ^ W) (G k) i ≤ 2 ^ w - 1 := by
  have h := Nat.eq_of_beq_eq_true (all_eq.mp h k (Nat.lt_succ_of_le hk))
  change G k &&& (2 ^ w - 1) * (((2 ^ W) ^ n - 1) / (2 ^ W - 1)) = G k at h
  rw [← Nat.geomSum_eq hW] at h
  have hl : 2 ^ w - 1 < 2 ^ W := by have := Nat.pow_le_pow_right (n := 2) (by norm_num) hw; have := Nat.one_le_two_pow (n := w); omega
  have e := dg_sum (B := 2 ^ W) (by omega) (fun _ => 2 ^ w - 1) (fun _ => hl) n i
  rw [← mul_sum] at e
  rw [← h]
  unfold dg at e ⊢
  rw [← pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow, pow_mul, e]
  refine Nat.and_le_right.trans ?_
  split_ifs <;> omega

/-- Row of the law table for `s` signatures in owner and group: at least the chances `p`, not much more than 1 in total. -/
structure RowOk (M s : ℕ) (p : ℕ → ℕ → ℚ) (l : List (List ℕ)) : Prop where
  len : ∀ r ∈ l, r.length = s + 1
  sum : (l.map List.sum).sum ≤ 2 ^ (M + 1)
  le : ∀ x ≤ s, ∀ e ≤ s, p x e ≤ ((l.getD e []).getD x 0 : ℕ) / 2 ^ M

theorem hb_le : ∀ r < 14, 1 ≤ hb r ∧ hb r ≤ 2 ^ roundL r ∧ roundL r ≤ 4 := by decide

/-- `Tq` is read off the slots of `Uu`. -/
theorem Tq_eq {W E D r h o : ℕ} {G R : ℕ → ℕ} (hr : r < 14) (hW : 1 < 2 ^ W) (hG : ∀ k i, dg (2 ^ W) (G k) i ≤ D) (hR : ∀ k i, dg (2 ^ W) (R k) i ≤ D)
    (hb' : D * (2 ^ roundL r) ^ (h + o) < 2 ^ W) (x k : ℕ) :
    Tq r h o (fun x l k => (stv W G R x l k : ℚ) / 2 ^ E) x 0 k =
      (dg (2 ^ W) (Uu W (2 ^ roundL r - hb r) (hb r) G R h o k) x : ℚ) / ((2 ^ roundL r) ^ (h + o) * 2 ^ E) := by
  obtain ⟨c21, c22, c23, c31, c32, c33, -⟩ := cards r hr
  obtain ⟨h1, h2, -⟩ := hb_le r hr
  have d0 : (2 : ℚ) ^ roundL r ≠ 0 := by positivity
  rw [(Uu_dg (D := D) hW h1 hG hR (by rwa [Nat.sub_add_cancel h2]) k x).1, Tq, Oq, Oq, c21, c22, c23, c31, c32, c33, Op_iter _ _ _ _ d0, Op_iter _ _ _ _ d0]
  simp only
  rw [pow_add, mul_assoc, mul_left_comm, ← mul_assoc]

theorem lt_cut (N t : ℕ) : (N : ℚ) / 2 ^ t ≤ (Nat.succ (N >>> t) : ℕ) := by
  rw [Nat.shiftRight_eq_div_pow, div_le_iff₀ (by positivity)]
  have := (Nat.lt_mul_div_succ N (b := 2 ^ t) (by positivity)).le
  rw [mul_comm] at this; exact_mod_cast this

section
variable {W E M q CS r : ℕ} {T : ℕ → ℕ → List (List ℕ)} {G R : ℕ → ℕ}

theorem slack {L : ℕ} (hL : L ≤ 4) (hw : E + 1 + 4 * q + (M + 1) ≤ W) {n : ℕ} (hn : n ≤ q) : 2 ^ (M + 1) * ((2 ^ (E + 1) - 1) * (2 ^ L) ^ n) < 2 ^ W := by
  have h1 : (2 ^ L) ^ n ≤ 2 ^ (4 * q) := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hL hn)
  have h2 : 2 ^ (E + 1) - 1 < 2 ^ (E + 1) := Nat.sub_lt (by positivity) one_pos
  calc 2 ^ (M + 1) * ((2 ^ (E + 1) - 1) * (2 ^ L) ^ n) ≤ 2 ^ (M + 1) * ((2 ^ (E + 1) - 1) * 2 ^ (4 * q)) := by gcongr
    _ < 2 ^ (M + 1) * (2 ^ (E + 1) * 2 ^ (4 * q)) := by gcongr
    _ = 2 ^ (E + 1 + 4 * q + (M + 1)) := by ring
    _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hw

/-- Values as rationals. -/
def Vq (W E : ℕ) (G R : ℕ → ℕ) : Fn3 := fun x l k => (stv W G R x l k : ℚ) / 2 ^ E

theorem capc_le (hr : r < 14) (hw : E + 1 + 4 * q + (M + 1) ≤ W) (hG : ∀ k i, dg (2 ^ W) (G k) i ≤ 2 ^ (E + 1) - 1)
    (hR : ∀ k i, dg (2 ^ W) (R k) i ≤ 2 ^ (E + 1) - 1) {s h o : ℕ} (hq : s + h + o = q) :
    capV r s h o (Vq W E G R) ≤ (capc W (roundL r) q (2 ^ roundL r - hb r) (hb r) G R h s : ℕ) / 2 ^ E := by
  obtain ⟨h1, h2, h3⟩ := hb_le r hr
  have hW : 1 < 2 ^ W := Nat.one_lt_two_pow (by omega)
  have e0 : q - h - s = o := by omega
  have b0 := slack (L := roundL r) h3 hw le_rfl
  have b1 : (2 ^ (E + 1) - 1) * (2 ^ roundL r) ^ (h + o) < 2 ^ W :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans_lt (slack (L := roundL r) h3 hw (by omega))
  have hc : 2 ^ roundL r - hb r + hb r = 2 ^ roundL r := Nat.sub_add_cancel h2
  have ub := fun x => (Uu_dg (D := 2 ^ (E + 1) - 1) (c := 2 ^ roundL r - hb r) hW h1 hG hR (h := h) (o := o) (by rwa [hc]) 0 x).2
  rw [hc] at ub
  have e1 : capc W (roundL r) q (2 ^ roundL r - hb r) (hb r) G R h s = Nat.succ ((∑ x ∈ range (s + 1), s.choose x * hb r ^ x * (2 ^ roundL r - hb r) ^ (s - x) *
      dg (2 ^ W) (Uu W (2 ^ roundL r - hb r) (hb r) G R h o 0) x) >>> (roundL r * q)) := by
    rw [← cap_dg hW ub, ← e0, ← sl_eq]
    · rfl
    · rw [hc, ← mul_assoc, mul_comm ((2 ^ roundL r) ^ s), mul_assoc, ← pow_add, show s + (h + o) = q by omega]
      exact (Nat.le_mul_of_pos_left _ (by positivity)).trans_lt b0
  rw [e1]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (lt_cut _ _) (by positivity))
  rw [capV]
  push_cast
  rw [sum_div, sum_div]
  refine sum_congr rfl fun x _ => ?_
  unfold Vq
  rw [Tq_eq hr hW hG hR b1, pow_mul, ← hq, add_assoc, pow_add _ s]
  have : (2 : ℚ) ^ roundL r ≠ 0 := by positivity
  push_cast
  field_simp

theorem celc_le (hr : r < 14) (hw : E + 1 + 4 * q + (M + 1) ≤ W) (hG : ∀ k i, dg (2 ^ W) (G k) i ≤ 2 ^ (E + 1) - 1)
    (hR : ∀ k i, dg (2 ^ W) (R k) i ≤ 2 ^ (E + 1) - 1) {s h o a : ℕ} (hq : s + h + o = q) {p : ℕ → ℕ → ℚ} (hp : RowOk M s p (T s a)) :
    ∑ x ∈ range (s + 1), ∑ e ∈ range (s + 1), p x e * Tq r h o (Vq W E G R) x 0 e ≤
      (celc W (roundL r) M q (2 ^ roundL r - hb r) (hb r) T G R h s a : ℕ) / 2 ^ E := by
  obtain ⟨h1, h2, h3⟩ := hb_le r hr
  have hW : 1 < 2 ^ W := Nat.one_lt_two_pow (by omega)
  have e0 : q - h - s = o := by omega
  have b0 := slack (L := roundL r) h3 hw (n := h + o) (by omega)
  have b1 : (2 ^ (E + 1) - 1) * (2 ^ roundL r) ^ (h + o) < 2 ^ W := (Nat.le_mul_of_pos_left _ (by positivity)).trans_lt b0
  have hc : 2 ^ roundL r - hb r + hb r = 2 ^ roundL r := Nat.sub_add_cancel h2
  have ub := fun k x => (Uu_dg (D := 2 ^ (E + 1) - 1) (c := 2 ^ roundL r - hb r) hW h1 hG hR (h := h) (o := o) (by rwa [hc]) k x).2
  rw [hc] at ub
  set U := Uu W (2 ^ roundL r - hb r) (hb r) G R h o with hU
  have e1 : celc W (roundL r) M q (2 ^ roundL r - hb r) (hb r) T G R h s a =
      Nat.succ ((∑ e ∈ range (T s a).length, ∑ x ∈ range (s + 1), ((T s a).getD e []).getD x 0 * dg (2 ^ W) (U e) x) >>> (M + roundL r * (h + o))) := by
    rw [← dot_dg hW U ub _ hp.len ((Nat.mul_le_mul_right _ hp.sum).trans_lt b0), hU, ← e0, ← sl_eq]
    rfl
  rw [e1]
  refine le_trans ?_ (div_le_div_of_nonneg_right (lt_cut _ _) (by positivity))
  have e2 : ∀ f : ℕ → ℕ → ℕ, (∑ e ∈ range (s + 1), ∑ x ∈ range (s + 1), ((T s a).getD e []).getD x 0 * f e x) ≤
      ∑ e ∈ range (T s a).length, ∑ x ∈ range (s + 1), ((T s a).getD e []).getD x 0 * f e x := fun f => by
    rcases le_total (s + 1) (T s a).length with hl | hl
    · exact sum_le_sum_of_subset (range_subset_range.mpr hl)
    · refine (sum_subset (range_subset_range.mpr hl) fun e _ he => ?_).ge
      have : (T s a).getD e [] = [] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using he)]; rfl
      simp only [this, List.getD_nil, zero_mul, sum_const_zero]
  have e3 := e2 fun e x => dg (2 ^ W) (U e) x
  rw [sum_comm]
  calc ∑ e ∈ range (s + 1), ∑ x ∈ range (s + 1), p x e * Tq r h o (Vq W E G R) x 0 e
      ≤ ∑ e ∈ range (s + 1), ∑ x ∈ range (s + 1), (((T s a).getD e []).getD x 0 * dg (2 ^ W) (U e) x : ℕ) / (2 ^ (M + roundL r * (h + o)) * 2 ^ E : ℚ) := by
        refine sum_le_sum fun e he => sum_le_sum fun x hx => ?_
        unfold Vq
        rw [Tq_eq hr hW hG hR b1]
        refine (mul_le_mul_of_nonneg_right (hp.le x (Nat.lt_succ_iff.mp (mem_range.mp hx)) e (Nat.lt_succ_iff.mp (mem_range.mp he))) (by positivity)).trans_eq ?_
        rw [div_mul_div_comm, pow_add _ M, pow_mul]; push_cast; rw [mul_assoc]
    _ = ((∑ e ∈ range (s + 1), ∑ x ∈ range (s + 1), ((T s a).getD e []).getD x 0 * dg (2 ^ W) (U e) x : ℕ) : ℚ) / (2 ^ (M + roundL r * (h + o)) * 2 ^ E) := by
        push_cast; simp only [sum_div]
    _ ≤ _ := by rw [← div_div]; gcongr

variable {I : Type} [Fintype I] [DecidableEq I] {G' R' : ℕ → ℕ}

/-- **One round of the program.** -/
theorem round_le {r : Fin 15} (hr : r.val < 14) (hI : Fintype.card I = q) (hw : E + 1 + 4 * q + (M + 1) ≤ W)
    (hG : ∀ k i, dg (2 ^ W) (G k) i ≤ 2 ^ (E + 1) - 1) (hR : ∀ k i, dg (2 ^ W) (R k) i ≤ 2 ^ (E + 1) - 1)
    (hT : ∀ s < CS, ∀ a < 8, a ≤ s → RowOk M s (pr r a (s - a)) (T s a))
    (ok : ∀ h ≤ q, okR W (roundL r) M q CS (2 ^ roundL r - hb r) (hb r) T G R G' R' h = true)
    {F : (I → Fin 4) → ℚ} (g : Good F) (hF : ∀ τ, F τ ≤ Vq W E G R (num τ 0) (num τ 1) (num τ 2)) (κ : I → Fin 4) :
    Stp (Cov r) (Nx r) F κ ≤ Vq W E G' R' (num κ 0) (num κ 1) (num κ 2) := by
  have hq := num_sum κ
  rw [hI] at hq
  have ex := exact_le hr hF κ
  have cp := (cap_le hr g hF κ).trans (capc_le (M := M) hr hw hG hR hq)
  set a := num κ 0
  set b := num κ 1
  set h := num κ 2
  set s := a + b with hs
  have o1 := all_eq.mp (ok h (by omega)) s (Nat.lt_succ_of_le (by change s ≤ q - h; omega))
  by_cases c1 : cond (Nat.ble 8 s) (Nat.ble (capc W (roundL r) q (2 ^ roundL r - hb r) (hb r) G R h s) (sl W (R' h) (Nat.sub s 8))) true = true
  swap
  · rw [Bool.not_eq_true] at c1; rw [c1] at o1; exact absurd o1 (by simp)
  rw [c1, cond_true, all_eq] at o1
  unfold Vq stv
  by_cases ha : a < 8
  · rw [if_pos ha]
    have o2 := Nat.le_of_ble_eq_true (o1 a (by cases h8 : Nat.ble 8 s; exacts [Nat.lt_succ_of_le (by omega), ha]))
    rw [sl_eq, show Nat.add a (Nat.mul 8 (Nat.sub s a)) = a + 8 * b from by change a + 8 * (s - a) = _; rw [hs, Nat.add_sub_cancel_left]] at o2
    refine le_trans ?_ (div_le_div_of_nonneg_right (Nat.cast_le.mpr o2) (by positivity))
    cases hC : Nat.ble CS s
    · rw [cond_false]
      have hs' : s < CS := by by_contra h'; rw [Nat.ble_eq_true_of_le (not_lt.mp h')] at hC; exact absurd hC (by simp)
      have hp := hT s hs' a ha (Nat.le_add_right _ _)
      rw [hs, Nat.add_sub_cancel_left, ← hs] at hp
      exact ex.trans (celc_le hr hw hG hR hq hp)
    · rw [cond_true]; exact cp
  · rw [if_neg ha]
    rw [Nat.ble_eq_true_of_le (show 8 ≤ s by omega), cond_true, sl_eq, show Nat.sub s 8 = a - 8 + b from by change s - 8 = _; omega] at c1
    exact cp.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_ble_eq_true c1)) (by positivity))
end

end ShrincsGolfCandidate.CodeW.Mean

end

section

/-!
# From the kernel checks to the mean (`CodeWMeanFinal.lean`, copy of `S2795/MeanFinal.lean`)

`mean_le`: if the checks of all rounds pass for the packed states `G r`, `R r`, the mean direct coverage after `q` signatures is at most `t / 2 ^ 200`.
-/

namespace ShrincsGolfCandidate.CodeW.Mean

open Finset

theorem sumN_eq (n : ℕ) (f : ℕ → ℕ) : sumN n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl
theorem ch_eq : ∀ n k : ℕ, ch n k = n.choose k
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | n + 1, k + 1 => by rw [Nat.choose_succ_succ, ← ch_eq n, ← ch_eq n]; rfl

/-! ### First owners -/

/-- First owners of each class, for target `t`. -/
def n0 (U t : ℕ) (c : Fin 4) : ℕ := ((range 64).filter fun u => clsN 0 (u % U) (t % U) = c).card

/-- Weights of owner, group, low bits, others. -/
def wts (U : ℕ) : Fin 4 → ℕ := if U = 16 then ![4, 0, 28, 32] else if U = 32 then ![2, 0, 30, 32] else ![1, 1, 30, 32]

theorem n0_eq : ∀ U ∈ [16, 32, 64], ∀ t < 64, ∀ c, n0 U t c = wts U c := by decide +kernel

/-- Sum over the split of `s` into owner and group. -/
def spl (w : Fin 4 → ℕ) (f : Fn3) (s h : ℕ) : ℚ := ∑ a ∈ range (s + 1), (s.choose a * w 0 ^ a * w 1 ^ (s - a) : ℕ) * f a (s - a) h

theorem Lam_C (f : Fn3) (c : ℚ) (p : Pl) : Lam f (MvPolynomial.C c * p) = c * Lam f p := by rw [← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

theorem start_sum {U : ℕ} (hU : U ∈ [16, 32, 64]) (q : ℕ) (f : Fn3) (t : Fin 64) :
    ∑ u : Fin q → Fin 64, f (num (fun i => clsN 0 ((u i).val % U) (t.val % U)) 0) (num (fun i => clsN 0 ((u i).val % U) (t.val % U)) 1)
      (num (fun i => clsN 0 ((u i).val % U) (t.val % U)) 2) =
    ∑ h ∈ range (q + 1), ∑ s ∈ range (q - h + 1), (q.choose h * (q - h).choose s * wts U 2 ^ h * wts U 3 ^ (q - h - s) : ℕ) * spl (wts U) f s h := by
  have e1 : ∑ u : Fin 64, mon (clsN 0 (u.val % U) (t.val % U)) = MvPolynomial.C (wts U 2 : ℚ) * MvPolynomial.X 2 +
      ((MvPolynomial.C (wts U 0 : ℚ) * MvPolynomial.X 0 + MvPolynomial.C (wts U 1 : ℚ) * MvPolynomial.X 1) + MvPolynomial.C (wts U 3 : ℚ)) := by
    rw [Fin.sum_univ_eq_sum_range (fun u => mon (clsN 0 (u % U) (t.val % U))) 64, ← sum_fiberwise (g := fun u => clsN 0 (u % U) (t.val % U)), Fin.sum_univ_four]
    have : ∀ c : Fin 4, ∑ u ∈ (range 64).filter (fun u => clsN 0 (u % U) (t.val % U) = c), mon (clsN 0 (u % U) (t.val % U)) = MvPolynomial.C (wts U c : ℚ) * mon c := fun c => by
      rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], sum_const, ← n0_eq U hU t t.isLt c, nsmul_eq_mul, map_natCast]; rfl
    rw [this, this, this, this]; simp only [mon, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one]; ring
  have e2 := sum_pi (S := Pl) (fun _ : Fin q => (0 : Fin 4)) fun _ (u : Fin 64) => mon (clsN 0 (u.val % U) (t.val % U))
  have k0 : num (fun _ : Fin q => (0 : Fin 4)) 0 = q := by simp [num]
  have k1 : ∀ c : Fin 4, c ≠ 0 → num (fun _ : Fin q => (0 : Fin 4)) c = 0 := fun c hc => by simp [num, hc.symm]
  rw [k0, k1 1 (by decide), k1 2 (by decide), k1 3 (by decide), pow_zero, mul_one, mul_one, mul_one, e1] at e2
  have e3 := congrArg (Lam f) e2
  rw [map_sum] at e3
  refine (sum_congr rfl fun u _ => (Lam_cls f fun i => clsN 0 ((u i).val % U) (t.val % U)).symm).trans (e3.trans ?_)
  rw [add_pow, map_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [add_pow, mul_sum, sum_mul, map_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [add_pow, sum_mul, sum_mul, mul_sum, sum_mul, map_sum, spl, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← Lam_xxx f a (s - a) h, ← Lam_C, ← Lam_C]
  congr 1
  push_cast; simp only [map_mul, map_pow, map_natCast]; ring

/-! ### The whole chain -/

/-- Round 0, as a function of the class numbers. -/
noncomputable def f0 (q CS : ℕ) (v : Fn3) : Fn3 := fun a b h =>
  if a + b < CS then ∑ x ∈ range (a + b + 1), ∑ e ∈ range (a + b + 1), pr 0 a b x e * Tq 0 h (q - (a + b) - h) v x 0 e
  else capV 0 (a + b) h (q - (a + b) - h) v

/-- Law of round 0 for `s` signatures in owner and group. -/
noncomputable def pU (w : Fin 4 → ℕ) (s x e : ℕ) : ℚ := (∑ a ∈ range (s + 1), (s.choose a * w 0 ^ a * w 1 ^ (s - a) : ℕ) * pr 0 a (s - a) x e) / (w 0 + w 1 : ℕ) ^ s

theorem spl_f0 {W E M q CS s h c : ℕ} {w : Fin 4 → ℕ} (hw0 : 0 < w 0 + w 1) {T : ℕ → ℕ → List (List ℕ)} {G R : ℕ → ℕ} (hw : E + 1 + 4 * q + (M + 1) ≤ W)
    (hG : ∀ k i, dg (2 ^ W) (G k) i ≤ 2 ^ (E + 1) - 1) (hR : ∀ k i, dg (2 ^ W) (R k) i ≤ 2 ^ (E + 1) - 1) (hT : s < CS → RowOk M s (pU w s) (T s c))
    (hq : s + h ≤ q) : spl w (f0 q CS (Vq W E G R)) s h ≤ (w 0 + w 1 : ℕ) ^ s * (cel0 W M q CS T G R c h s : ℕ) / 2 ^ E := by
  have hp : (0 : ℚ) < (w 0 + w 1 : ℕ) ^ s := by positivity
  have hq' : s + h + (q - s - h) = q := by omega
  have e0 : ∀ a ∈ range (s + 1), a + (s - a) = s := fun a ha => by have := mem_range.mp ha; omega
  unfold spl f0 cel0
  rw [sum_congr rfl fun a ha => by rw [e0 a ha]]
  by_cases hs : s < CS
  · have hc : Nat.ble CS s = false := by by_contra h'; rw [Bool.not_eq_false] at h'; exact absurd (Nat.le_of_ble_eq_true h') (by omega)
    have := celc_le (T := T) (a := c) (r := 0) (by norm_num) hw hG hR hq' (hT hs)
    rw [hc, cond_false, mul_div_assoc]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this hp.le)
    simp only [if_pos hs, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [pU, ← mul_assoc, mul_div_cancel₀ _ hp.ne', sum_mul]
    exact sum_congr rfl fun a _ => (mul_assoc _ _ _).symm
  · have := capc_le (M := M) (r := 0) (by norm_num) hw hG hR hq'
    rw [Nat.ble_eq_true_of_le (not_lt.mp hs), cond_true, mul_div_assoc]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this hp.le)
    simp only [if_neg hs]
    rw [← sum_mul]
    congr 1
    push_cast
    rw [add_pow]
    exact sum_congr rfl fun a _ => by ring

section
attribute [local instance 10] Classical.propDecidable

theorem one_le_V {W E q : ℕ} {l : List ℕ} {G R : ℕ → ℕ} (hl : ∀ a < 8, lastV a ≤ (nth 0 l a : ℕ) / 2 ^ E) (ok : okS W E q l G R = true)
    {F : (Fin q → Fin 4) → ℚ} (g : Good F) (κ : Fin q → Fin 4) : Stp (Cov 14) (Nx 14) F κ ≤ Vq W E G R (num κ 0) (num κ 1) (num κ 2) := by
  have hq := num_sum κ
  rw [Fintype.card_fin] at hq
  have b0 := last_le g κ
  have b1 := (g.stp (C := Cov 14) (nx := Nx 14) (fun τ τ' d h => Cov_mono 14 τ τ' d h) fun τ τ' d h => Nx_mono 14 τ τ' d h).one κ
  set a := num κ 0
  set b := num κ 1
  set h := num κ 2
  set s := a + b with hs
  have o1 := all_eq.mp (all_eq.mp ok h (Nat.lt_succ_of_le (by omega))) s (Nat.lt_succ_of_le (by change s ≤ q - h; omega))
  by_cases c1 : cond (Nat.ble 8 s) (Nat.ble (Nat.pow 2 E) (sl W (R h) (Nat.sub s 8))) true = true
  swap
  · rw [Bool.not_eq_true] at c1; rw [c1] at o1; exact absurd o1 (by simp)
  rw [c1, cond_true, all_eq] at o1
  unfold Vq stv
  by_cases ha : a < 8
  · rw [if_pos ha]
    have o2 := Nat.le_of_ble_eq_true (o1 a (by cases h8 : Nat.ble 8 s; exacts [Nat.lt_succ_of_le (by omega), ha]))
    rw [sl_eq, show Nat.add a (Nat.mul 8 (Nat.sub s a)) = a + 8 * b from by change a + 8 * (s - a) = _; rw [hs, Nat.add_sub_cancel_left]] at o2
    exact (b0.trans (hl a ha)).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr o2) (by positivity))
  · rw [if_neg ha]
    rw [Nat.ble_eq_true_of_le (show 8 ≤ s by omega), cond_true, sl_eq, show Nat.sub s 8 = a - 8 + b from by change s - 8 = _; omega] at c1
    rw [le_div_iff₀ (by positivity)]
    have := Nat.le_of_ble_eq_true c1
    calc _ ≤ 1 * (2 : ℚ) ^ E := mul_le_mul_of_nonneg_right b1 (by positivity)
      _ = ((2 ^ E : ℕ) : ℚ) := by push_cast; ring
      _ ≤ _ := Nat.cast_le.mpr this

/-- **All rounds.** `G r`, `R r` are the states before round `r`. -/
theorem mean_le {U W E M q CS t : ℕ} (c : ℕ) (hU : U ∈ [16, 32, 64]) (cs : ℕ → ℕ) (T : ℕ → ℕ → ℕ → List (List ℕ)) (T0 : ℕ → ℕ → List (List ℕ)) (G R : ℕ → ℕ → ℕ)
    {l : List ℕ} (hw : E + 1 + 4 * q + (M + 1) ≤ W) (hl : ∀ a < 8, lastV a ≤ (nth 0 l a : ℕ) / 2 ^ E)
    (hT : ∀ r, 1 ≤ r → r < 14 → ∀ s < cs r, ∀ a < 8, a ≤ s → RowOk M s (pr r a (s - a)) (T r s a))
    (hT0 : ∀ s < CS, RowOk M s (pU (wts U) s) (T0 s c))
    (hG : ∀ r, 1 ≤ r → r ≤ 14 → ∀ k i, dg (2 ^ W) (G r k) i ≤ 2 ^ (E + 1) - 1) (hR : ∀ r, 1 ≤ r → r ≤ 14 → ∀ k i, dg (2 ^ W) (R r k) i ≤ 2 ^ (E + 1) - 1)
    (okl : okS W E q l (G 14) (R 14) = true)
    (ok : ∀ r, 1 ≤ r → r < 14 → ∀ h ≤ q, okR W (roundL r) M q (cs r) (2 ^ roundL r - hb r) (hb r) (T r) (G (r + 1)) (R (r + 1)) (G r) (R r) h = true)
    (okf : ok0 E q t (wts U 0 + wts U 1) (wts U 2) (wts U 3) (cel0 W M q CS T0 (G 1) (R 1) c) = true) : avgSig q (covDir U) ≤ t / 2 ^ 200 := by
  have hU' : U = 16 ∨ U = 32 ∨ U = 64 := by simpa using hU
  have hw0 : 0 < wts U 0 + wts U 1 := by rcases hU' with rfl | rfl | rfl <;> decide
  set v := Vq W E (G 1) (R 1)
  have hV : ∀ κ : Fin q → Fin 4, Val (Fin q) κ ≤ f0 q CS v (num κ 0) (num κ 1) (num κ 2) := by
    refine (Fg_le 15 (fun r => Rd (Fin q) r) (fun r => Cov r) (fun r => Nx r) (fun r τ τ' d h => Cov_mono r τ τ' d h) (fun r τ τ' d h => Nx_mono r τ τ' d h)
      (fun i κ => if i.val = 0 then f0 q CS v (num κ 0) (num κ 1) (num κ 2) else if i.val = 15 then 1 else Vq W E (G i) (R i) (num κ 0) (num κ 1) (num κ 2))
      (fun _ => le_of_eq (by simp)) ?_).2
    intro i F g hF κ
    have hq := num_sum κ
    rw [Fintype.card_fin] at hq
    rcases Nat.lt_or_ge i.val 14 with h14 | h14
    · have hF' : ∀ τ, F τ ≤ Vq W E (G (i + 1)) (R (i + 1)) (num τ 0) (num τ 1) (num τ 2) := fun τ => by
        have := hF τ
        rwa [if_neg (by rw [Fin.val_succ]; omega), if_neg (by rw [Fin.val_succ]; omega), Fin.val_succ] at this
      rcases Nat.eq_zero_or_pos i.val with h0 | h0
      · obtain rfl : i = 0 := Fin.ext h0
        rw [if_pos (by rfl)]
        unfold f0
        rw [show q - (num κ 0 + num κ 1) - num κ 2 = num κ 3 by omega]
        split_ifs
        · exact exact_le (r := 0) h14 hF' κ
        · exact cap_le (r := 0) h14 g hF' κ
      · rw [if_neg (by rw [Fin.val_castSucc]; omega), if_neg (by rw [Fin.val_castSucc]; omega), Fin.val_castSucc]
        exact round_le (r := i) h14 (Fintype.card_fin q) hw (hG _ (by omega) (by omega)) (hR _ (by omega) (by omega)) (hT i h0 h14) (ok i h0 h14) g hF' κ
    · obtain rfl : i = 14 := Fin.ext (by have := i.isLt; change i.val = 14; omega)
      exact one_le_V hl okl g κ
  refine (mean_le_chain hU' q).trans ?_
  have key : ∀ t : Fin 64, ∑ u : Fin q → Fin 64, Val (Fin q) (fun i => clsN 0 ((u i).val % U) (t.val % U)) ≤
      (fin0 q (wts U 0 + wts U 1) (wts U 2) (wts U 3) (cel0 W M q CS T0 (G 1) (R 1) c) : ℕ) / 2 ^ E := fun t => by
    refine (sum_le_sum fun u _ => hV _).trans ?_
    rw [start_sum hU q (f0 q CS v) t]
    unfold fin0
    rw [sumN_eq, Nat.cast_sum, sum_div]
    refine sum_le_sum fun h hh => ?_
    have hh := mem_range.mp hh
    rw [sumN_eq]
    change _ ≤ ((ch q h * wts U 2 ^ h * ∑ s ∈ range (q - h + 1), ch (q - h) s * ((wts U 0 + wts U 1) ^ s * wts U 3 ^ (q - h - s)) *
      cel0 W M q CS T0 (G 1) (R 1) c h s : ℕ) : ℚ) / 2 ^ E
    rw [mul_sum, Nat.cast_sum, sum_div]
    refine sum_le_sum fun s hs => ?_
    have hs := mem_range.mp hs
    refine (mul_le_mul_of_nonneg_left (spl_f0 (c := c) hw0 hw (hG 1 le_rfl (by norm_num)) (hR 1 le_rfl (by norm_num)) (hT0 s) (by omega)) (Nat.cast_nonneg _)).trans_eq ?_
    rw [ch_eq, ch_eq]; push_cast; ring
  have fin := Nat.le_of_ble_eq_true okf
  change fin0 q _ _ _ _ * 2 ^ 200 ≤ t * (64 ^ q * 2 ^ E) at fin
  set N := fin0 q (wts U 0 + wts U 1) (wts U 2) (wts U 3) (cel0 W M q CS T0 (G 1) (R 1) c)
  have fin' : (N : ℚ) * 2 ^ 200 ≤ t * (64 ^ q * 2 ^ E) := by exact_mod_cast fin
  have tl : (N : ℚ) / 2 ^ E ≤ t / 2 ^ 200 * 64 ^ q := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]; exact fin'
  unfold umean
  have cd : (Fintype.card ((Fin q → Fin 64) × Fin 64) : ℚ) = 64 ^ q * 64 := by simp
  rw [cd, div_le_iff₀ (by positivity), Fintype.sum_prod_type_right]
  refine (sum_le_sum fun t _ => (key t).trans tl).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
end

end ShrincsGolfCandidate.CodeW.Mean

end

section

/-!
# Kernel program of the law tables (`CodeWMeanLawProg.lean`, copy of `S2795/MeanLawProg.lean`)

`L`: levels, `mr`: modulus of a near miss, `wl`: words. Sets of levels are bit masks. Polynomials in the hits (`X`) and near misses (`E`) are packed at
`X = 2 ^ 7680`, `E = 2 ^ 320`. Signed sums are kept as two sums, sign 0 and sign 1.
-/

namespace ShrincsGolfCandidate.CodeW.Mean

noncomputable def EE : Nat := Nat.pow 2 320
noncomputable def XX : Nat := Nat.pow EE 24

/-- Words with digits below `a, b, c, d`. -/
noncomputable def nw (wl : List (List Nat)) (a b c d : Nat) : Nat :=
  List.rec 0 (fun v _ ih => cond (Nat.ble (Nat.succ (nth 0 v 0)) a) (cond (Nat.ble (Nat.succ (nth 0 v 1)) b) (cond (Nat.ble (Nat.succ (nth 0 v 2)) c)
    (cond (Nat.ble (Nat.succ (nth 0 v 3)) d) (Nat.succ ih) ih) ih) ih) ih) wl
noncomputable def bt (m j : Nat) : Bool := Nat.beq (Nat.mod (Nat.div m (Nat.pow 2 j)) 2) 1
/-- Leaf `x` is below the level-`j` node of leaf 0. -/
noncomputable def ag (L j x : Nat) : Bool := Nat.beq (Nat.div x (Nat.pow 2 (Nat.sub L j))) 0
/-- A word at leaf `x` helps no level of `m` iff each digit `j` is below this. -/
noncomputable def tz (L m x : Nat) (w : List Nat) (j : Nat) : Nat := cond (cond (bt m j) (ag L j x) false) (cond (ag L (Nat.succ j) x) (nth 0 w j) 0) 99
/-- Number of words that help no level of `m` of word `i` from leaf `x`. -/
noncomputable def nh (L : Nat) (wl : List (List Nat)) (m i x : Nat) : Nat :=
  fn (tz L m x (nth [] wl i) 0) fun a => fn (tz L m x (nth [] wl i) 1) fun b => fn (tz L m x (nth [] wl i) 2) fun c => fn (tz L m x (nth [] wl i) 3) fun d => nw wl a b c d
/-- Near misses (`z = true`) or far misses. -/
noncomputable def ns (L mr : Nat) (wl : List (List Nat)) (z : Bool) (m i : Nat) : Nat :=
  sumN (Nat.pred (Nat.pow 2 L)) fun x => cond (Nat.beq (Nat.mod (Nat.succ x) mr) 0) (cond z (nh L wl m i (Nat.succ x)) 0) (cond z 0 (nh L wl m i (Nat.succ x)))
noncomputable def lf (a b c : Nat) : Nat := Nat.add (Nat.add (Nat.mul a XX) (Nat.mul b EE)) c
noncomputable def lp (a b c k : Nat) : Nat := Nat.pow (lf a b c) k
/-- `tr m i k`: for uncovered levels `m` of word `i`, the numbers of helpless words at leaf 0, near leaves, far leaves. -/
noncomputable def okH (L mr N : Nat) (wl : List (List Nat)) (tr : Nat → Nat → Nat → Nat) : Bool :=
  all (Nat.pow 2 L) fun m => all N fun i => cond (Nat.beq (tr m i 0) (nh L wl m i 0))
    (cond (Nat.beq (tr m i 1) (ns L mr wl true m i)) (Nat.beq (tr m i 2) (ns L mr wl false m i)) false) false
noncomputable def l3 (T : List (List (List Nat))) (m i k : Nat) : Nat := nth 0 (nth [] (nth [] T m) i) k
noncomputable def SA (N : Nat) (tr : Nat → Nat → Nat → Nat) (m k : Nat) : Nat :=
  sumN N fun i => fn (tr m i 0) fun a => fn (tr m i 1) fun b => fn (tr m i 2) fun c => lp a b c k
noncomputable def pc (m : Nat) : Nat := sumN 4 fun j => cond (bt m j) 1 0
/-- Owner part: uncovered levels `m ⊇ p`. -/
noncomputable def TA (L N : Nat) (tr : Nat → Nat → Nat → Nat) (g p k : Nat) : Nat :=
  sumN (Nat.pow 2 L) fun m => cond (Nat.beq (Nat.land m p) p) (cond (Nat.beq (Nat.mod (Nat.add (pc m) (pc p)) 2) g) (SA N tr m k) 0) 0
/-- Leaf `y` is below a sibling node of a level in `p`. -/
noncomputable def inD (L p y : Nat) : Bool :=
  Nat.rec false (fun j ih => cond (cond (bt p j) (cond (ag L j y) (cond (ag L (Nat.succ j) y) false true) false) false) true ih) L
/-- Group part: sets of unopened leaves among `1 .. n`, with `i` near and `j` far leaves removed so far; `g`: sign. -/
noncomputable def FF (L mr N p b n : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat)
    (fun g i j => cond (Nat.beq g 0) (Nat.pow (Nat.mul N (lf 1 (Nat.sub (Nat.pred (Nat.div (Nat.pow 2 L) mr)) i) (Nat.sub (Nat.sub (Nat.pow 2 L) (Nat.div (Nat.pow 2 L) mr)) j))) b) 0)
    (fun y ih g i j => cond (inD L p (Nat.succ y))
      (cond (Nat.beq (Nat.mod (Nat.succ y) mr) 0) (fn (Nat.sub 1 g) fun g' => fn (Nat.succ i) fun i' => Nat.add (ih g i j) (ih g' i' j))
        (fn (Nat.sub 1 g) fun g' => fn (Nat.succ j) fun j' => Nat.add (ih g i j) (ih g' i j')))
      (ih g i j)) n
noncomputable def Fp (L mr N p b g : Nat) : Nat := FF L mr N p b (Nat.pred (Nat.pow 2 L)) g 0 0
/-- `∑ x e, count * X ^ x * E ^ e` for `a` owner and `b` group signatures. -/
noncomputable def ZZ (L mr N : Nat) (tr : Nat → Nat → Nat → Nat) (a b : Nat) : Nat :=
  Nat.sub (sumN (Nat.pow 2 L) fun p => Nat.add (Nat.mul (TA L N tr 0 p a) (Fp L mr N p b 0)) (Nat.mul (TA L N tr 1 p a) (Fp L mr N p b 1)))
    (sumN (Nat.pow 2 L) fun p => Nat.add (Nat.mul (TA L N tr 0 p a) (Fp L mr N p b 1)) (Nat.mul (TA L N tr 1 p a) (Fp L mr N p b 0)))

/-- Packed counts of one law row; with `z = true` (no hits) an owner signature is needed. -/
abbrev Fam := Bool → Nat → Nat
/-- `a` owner signatures out of `s`. -/
noncomputable def fa (L mr N : Nat) (tr : Nat → Nat → Nat → Nat) (a : Nat) : Fam := fun z s => cond (cond z (Nat.beq a 0) false) 0 (fn (Nat.sub s a) (ZZ L mr N tr a))
/-- Each one is in the owner or the group, with equal chances. -/
noncomputable def fb (L mr N : Nat) (tr : Nat → Nat → Nat → Nat) : Fam :=
  fun z s => sumN (Nat.succ s) fun a => cond (cond z (Nat.beq a 0) false) 0 (Nat.mul (ch s a) (fn (Nat.sub s a) (ZZ L mr N tr a)))
noncomputable def len {α : Type} (l : List α) : Nat := List.rec 0 (fun _ _ ih => Nat.succ ih) l
noncomputable def sumL (l : List Nat) : Nat := List.rec 0 (fun a _ ih => Nat.add a ih) l
/-- Check one law row against its packed counts, total `D`. -/
noncomputable def okT (M s D : Nat) (f : Fam) (l : List (List Nat)) : Bool :=
  cond (List.rec true (fun r _ ih => cond (Nat.beq (len r) (Nat.succ s)) ih false) l)
    (cond (Nat.ble (List.rec 0 (fun r _ ih => Nat.add (sumL r) ih) l) (Nat.pow 2 (Nat.succ M)))
      (all (Nat.succ s) fun x => all (Nat.succ s) fun e =>
        Nat.ble (Nat.mul (sl 320 (cond (Nat.beq x 0) (f true s) (f false s)) (Nat.add (Nat.mul 24 x) e)) (Nat.pow 2 M)) (Nat.mul (nth 0 (nth [] l e) x) D)) false) false
/-- Last round: the leaf sentinel lowers the bound on digit 1. -/
noncomputable def nL (wl : List (List Nat)) (m i x : Nat) : Nat :=
  fn (tz 2 m x (nth [] wl i) 0) fun a =>
    fn (Nat.min (tz 2 m x (nth [] wl i) 1) (cond (cond (bt m 2) (cond (Nat.beq (nth 0 (nth [] wl i) 2) 0) (ag 2 1 x) false) false) 14 99)) fun b =>
    fn (tz 2 m x (nth [] wl i) 2) fun c => nw wl a b c 99
noncomputable def gl (wl : List (List Nat)) (m i : Nat) : Nat := sumN 4 fun x => nL wl m i x
noncomputable def lS (wl : List (List Nat)) (g a : Nat) : Nat :=
  sumN 143 fun i => sumN 8 fun m => cond (Nat.beq (Nat.mod (pc m) 2) g) (fn (gl wl m i) fun n => Nat.pow n a) 0
noncomputable def okL (E : Nat) (wl : List (List Nat)) (l : List Nat) : Bool :=
  all 8 fun a => Nat.ble (Nat.mul (lS wl 0 a) (Nat.pow 2 E)) (Nat.add (Nat.mul (nth 0 l a) (Nat.mul 143 (Nat.pow 572 a))) (Nat.mul (lS wl 1 a) (Nat.pow 2 E)))
end ShrincsGolfCandidate.CodeW.Mean

end

section

/-! # The law program is correct (`CodeWMeanLawSound.lean`, copy of `S2795/MeanLawSound.lean`) -/

namespace ShrincsGolfCandidate.CodeW.Mean

open Finset

theorem nth_eq {α : Type} (d : α) : ∀ (l : List α) (n : ℕ), nth d l n = l.getD n d
  | [], n => by rw [List.getD_nil]; rfl
  | a :: l, 0 => rfl
  | a :: l, n + 1 => by rw [List.getD_cons_succ, ← nth_eq d l n]; rfl

theorem bt_iff {m j : ℕ} : bt m j = true ↔ m / 2 ^ j % 2 = 1 := iff_of_eq Nat.beq_eq
theorem ag_iff {L j x : ℕ} : ag L j x = true ↔ agr L j 0 x := by
  refine (iff_of_eq Nat.beq_eq).trans ?_
  unfold agr; rw [Nat.zero_div]; exact eq_comm

/-- Levels of a mask. -/
def bs (K m : ℕ) : Finset ℕ := (range K).filter fun j => m / 2 ^ j % 2 = 1

theorem bt_big {K m j : ℕ} (hm : m < 2 ^ K) (hj : K ≤ j) : ¬ m / 2 ^ j % 2 = 1 := by
  rw [Nat.div_eq_of_lt (hm.trans_le (Nat.pow_le_pow_right (by norm_num) hj))]; simp

theorem tz_iff {K L m x : ℕ} {w v : List ℕ} (hK : K ≤ 4) (hm : m < 2 ^ K) (hv : ∀ j, v.getD j 0 < 99) :
    (∀ j < 4, nth 0 v j < tz L m x w j) ↔ ∀ j ∈ bs K m, ¬ (agr L j 0 x ∧ (¬ agr L (j + 1) 0 x ∨ w.getD j 0 ≤ v.getD j 0)) := by
  have key : ∀ j, nth 0 v j < tz L m x w j ↔ (m / 2 ^ j % 2 = 1 → ¬ (agr L j 0 x ∧ (¬ agr L (j + 1) 0 x ∨ w.getD j 0 ≤ v.getD j 0))) := fun j => by
    rw [← bt_iff, ← ag_iff, ← ag_iff, nth_eq, tz, nth_eq]
    have := hv j
    generalize v.getD j 0 = y at *
    generalize w.getD j 0 = z at *
    cases bt m j <;> cases ag L j x <;> cases h3 : ag L (j + 1) x <;> simp [this, h3]
  simp only [key, bs, mem_filter, mem_range]
  exact ⟨fun h j hj => h j (by omega) hj.2, fun h j _ hb => h j ⟨by by_contra h'; exact bt_big hm (not_lt.mp h') hb, hb⟩⟩

theorem nw_eq (a b c d : ℕ) : ∀ wl : List (List ℕ), nw wl a b c d = wl.countP fun v => decide (nth 0 v 0 < a ∧ nth 0 v 1 < b ∧ nth 0 v 2 < c ∧ nth 0 v 3 < d)
  | [] => rfl
  | v :: wl => by
    have hb : ∀ x y : ℕ, Nat.ble (Nat.succ x) y = decide (x < y) := fun x y => by
      rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff, Nat.succ_le_iff]
    have e : nw (v :: wl) a b c d = cond (Nat.ble (Nat.succ (nth 0 v 0)) a) (cond (Nat.ble (Nat.succ (nth 0 v 1)) b) (cond (Nat.ble (Nat.succ (nth 0 v 2)) c)
      (cond (Nat.ble (Nat.succ (nth 0 v 3)) d) (Nat.succ (nw wl a b c d)) (nw wl a b c d)) (nw wl a b c d)) (nw wl a b c d)) (nw wl a b c d) := rfl
    rw [e, List.countP_cons, ← nw_eq a b c d wl, hb, hb, hb, hb]
    by_cases h0 : nth 0 v 0 < a <;> by_cases h1 : nth 0 v 1 < b <;> by_cases h2 : nth 0 v 2 < c <;> by_cases h3 : nth 0 v 3 < d <;> simp [h0, h1, h2, h3]

theorem card_list (P : List ℕ → Prop) [DecidablePred P] : ∀ l : List (List ℕ), ((range l.length).filter fun v => P (l.getD v [])).card = l.countP fun v => decide (P v)
  | [] => rfl
  | a :: l => by
    rw [card_filter, List.length_cons, sum_range_succ', List.countP_cons, ← card_list P l, card_filter]
    simp

/-- Parameters of a round as literals. -/
structure Par (r L mr N : ℕ) (wl : List (List ℕ)) : Prop where
  hL : roundL r = L
  hm : ml (r + 1) = mr
  hN : roundN r = N
  hw : words r = wl
  len : wl.length = N
  d99 : ∀ v ∈ wl, ∀ d ∈ v, d < 99

theorem Par.lt {r L mr N : ℕ} {wl : List (List ℕ)} (h : Par r L mr N wl) (v j : ℕ) : (wl.getD v []).getD j 0 < 99 := by
  rcases Nat.lt_or_ge v wl.length with hv | hv
  · have e : wl.getD v [] = wl[v] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv]; rfl
    rw [e]
    rcases Nat.lt_or_ge j wl[v].length with hj | hj
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact h.d99 _ (List.getElem_mem hv) _ (List.getElem_mem hj)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj]; norm_num
  · have e : wl.getD v [] = [] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hv]; rfl
    rw [e]; simp

section
attribute [local instance 10] Classical.propDecidable

theorem nh_eq {r L mr N : ℕ} {wl : List (List ℕ)} (h : Par r L mr N wl) (hL : L ≤ 4) {m : ℕ} (hm : m < 2 ^ L) (w x : ℕ) :
    ∑ v : Fin (roundN r), ind ℤ (nm r (bs L m) w x v) = (nh L wl m w x : ℕ) := by
  have e1 : nh L wl m w x = ((range wl.length).filter fun v => ∀ j < 4, nth 0 (wl.getD v []) j < tz L m x (nth [] wl w) j).card := by
    rw [card_list fun v => ∀ j < 4, nth 0 v j < tz L m x (nth [] wl w) j]
    change nw wl _ _ _ _ = _
    rw [nw_eq]
    congr 1; funext v
    rw [decide_eq_decide]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩ j hj; interval_cases j <;> assumption
    · exact fun h => ⟨h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num)⟩
  rw [e1, card_filter, h.len, ← h.hN, ← Fin.sum_univ_eq_sum_range (fun v => if ∀ j < 4, nth 0 (wl.getD v []) j < tz L m x (nth [] wl w) j then 1 else 0)]
  push_cast
  refine sum_congr rfl fun v _ => ?_
  unfold ind
  refine if_congr ?_ rfl rfl
  rw [tz_iff hL hm (h.lt v), nm, nth_eq]
  unfold mt dgt digitsOf
  rw [h.hL, h.hw]

/-! ### The owner part -/

/-- Values of hit, near miss, far miss. -/
noncomputable def mz : Fin 4 → ℤ := ![(XX : ℤ), 0, (EE : ℤ), 1]
noncomputable def mw (mr x : ℕ) : ℤ := if x = 0 then (XX : ℤ) else if x % mr = 0 then (EE : ℤ) else 1

theorem mz_nt {r mr : ℕ} (h : ml (r + 1) = mr) {c : Fin 4} (hc : c ≤ 1) (x : ℕ) : mz (nt r c 0 x) = mw mr x := by
  rw [(nt01 r hc x).1]
  unfold nt mw mz
  rw [h, Nat.zero_mod]
  split_ifs <;> simp

theorem al_eq {r L mr N : ℕ} {wl : List (List ℕ)} (h : Par r L mr N wl) (hL : L ≤ 4) {m : ℕ} (hm : m < 2 ^ L) (w : ℕ) :
    al r mz w (bs L m) = (lf (nh L wl m w 0) (ns L mr wl true m w) (ns L mr wl false m w) : ℕ) := by
  obtain rfl : roundL r = L := h.hL
  have e1 : al r mz w (bs (roundL r) m) = ∑ x ∈ range (2 ^ roundL r), (nh (roundL r) wl m w x : ℤ) * mw mr x := by
    rw [al, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun x => (nh (roundL r) wl m w x : ℤ) * mw mr x) (2 ^ roundL r)]
    refine sum_congr rfl fun x _ => ?_
    rw [← nh_eq h hL hm w x, sum_mul]
    exact sum_congr rfl fun v _ => by rw [mz_nt h.hm (by decide)]
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ roundL r = n + 1 := ⟨2 ^ roundL r - 1, by have := Nat.one_le_two_pow (n := roundL r); omega⟩
  have e2 : ∀ z, ns (roundL r) mr wl z m w = ∑ x ∈ range n, cond (Nat.beq ((x + 1) % mr) 0) (cond z (nh (roundL r) wl m w (x + 1)) 0) (cond z 0 (nh (roundL r) wl m w (x + 1))) := fun z => by
    unfold ns; rw [sumN_eq, show Nat.pred (Nat.pow 2 (roundL r)) = n from by change 2 ^ roundL r - 1 = n; omega]; rfl
  change _ = ((nh (roundL r) wl m w 0 * XX + ns (roundL r) mr wl true m w * EE + ns (roundL r) mr wl false m w : ℕ) : ℤ)
  rw [e1, hn, sum_range_succ', e2, e2]
  push_cast
  rw [sum_mul, add_assoc, ← sum_add_distrib, add_comm]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  unfold mw
  rw [if_neg x.succ_ne_zero]
  by_cases hx : (x + 1) % mr = 0
  · rw [if_pos hx, hx]; simp
  · have : Nat.beq ((x + 1) % mr) 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact hx
    rw [if_neg hx, this]; simp

/-- Certified numbers of helpless words. -/
def TrOk (L mr N : ℕ) (wl : List (List ℕ)) (tr : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ m < 2 ^ L, ∀ i < N, tr m i 0 = nh L wl m i 0 ∧ tr m i 1 = ns L mr wl true m i ∧ tr m i 2 = ns L mr wl false m i

theorem okH_ok {L mr N : ℕ} {wl : List (List ℕ)} {tr : ℕ → ℕ → ℕ → ℕ} (h : okH L mr N wl tr = true) : TrOk L mr N wl tr := fun m hm i hi => by
  have := all_eq.mp (all_eq.mp h m hm) i hi
  cases h0 : Nat.beq (tr m i 0) (nh L wl m i 0)
  · rw [h0] at this; exact absurd this (by simp)
  · rw [h0, cond_true] at this
    cases h1 : Nat.beq (tr m i 1) (ns L mr wl true m i)
    · rw [h1] at this; exact absurd this (by simp)
    · rw [h1, cond_true] at this
      exact ⟨Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true this⟩

theorem SA_eq {r L mr N : ℕ} {wl : List (List ℕ)} {tr : ℕ → ℕ → ℕ → ℕ} (h : Par r L mr N wl) (hL : L ≤ 4) (ht : TrOk L mr N wl tr) {m : ℕ} (hm : m < 2 ^ L) (k : ℕ) :
    ∑ w : Fin (roundN r), al r mz w (bs L m) ^ k = (SA N tr m k : ℕ) := by
  unfold SA
  rw [sumN_eq, ← h.hN, ← Fin.sum_univ_eq_sum_range (fun i => fn (tr m i 0) fun a => fn (tr m i 1) fun b => fn (tr m i 2) fun c => lp a b c k), Nat.cast_sum]
  refine sum_congr rfl fun w _ => ?_
  obtain ⟨h0, h1, h2⟩ := ht m hm w (h.hN ▸ w.isLt)
  rw [al_eq h hL hm, fn_eq, fn_eq, fn_eq, h0, h1, h2, ← Nat.cast_pow]; rfl

/-! ### The group part -/

theorem inD_iff {p y : ℕ} : ∀ {L K : ℕ}, (Nat.rec false (fun j ih => cond (cond (bt p j) (cond (ag L j y) (cond (ag L (Nat.succ j) y) false true) false) false) true ih) K : Bool) = true ↔
    ∃ j < K, p / 2 ^ j % 2 = 1 ∧ agr L j 0 y ∧ ¬ agr L (j + 1) 0 y
  | L, 0 => by simp
  | L, K + 1 => by
    have ih := inD_iff (p := p) (y := y) (L := L) (K := K)
    simp only [← bt_iff, ← ag_iff] at ih ⊢
    simp only [Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or, exists_eq_left, ← ih]
    cases bt p K <;> cases ag L K y <;> cases h3 : ag L (K + 1) y <;> simp [h3]

/-- Leaves `1 .. n` below a sibling node of a level in `p`. -/
noncomputable def Dn (L p n : ℕ) : Finset ℕ := ((range n).filter fun y => inD L p (y + 1) = true).image Nat.succ

theorem mem_Dn {L p n y : ℕ} : y ∈ Dn L p n ↔ 0 < y ∧ y ≤ n ∧ inD L p y = true := by
  unfold Dn; rw [mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩; rw [mem_filter, mem_range] at hz; exact ⟨z.succ_pos, hz.1, hz.2⟩
  · rintro ⟨h0, h1, h2⟩; obtain ⟨z, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'; exact ⟨z, by rw [mem_filter, mem_range]; exact ⟨h1, h2⟩, rfl⟩

theorem Dn_succ (L p n : ℕ) : Dn L p (n + 1) = if inD L p (n + 1) = true then insert (n + 1) (Dn L p n) else Dn L p n := by
  ext y
  split_ifs with h
  · rw [mem_insert, mem_Dn, mem_Dn]
    constructor
    · rintro ⟨a, b, c⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le b) with d | d; exacts [.inr ⟨a, by omega, c⟩, .inl d]
    · rintro (rfl | ⟨a, b, c⟩); exacts [⟨by omega, le_rfl, h⟩, ⟨a, by omega, c⟩]
  · rw [mem_Dn, mem_Dn]
    constructor
    · rintro ⟨a, b, c⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le b) with d | d; exacts [⟨a, by omega, c⟩, absurd (d ▸ c) h]
    · rintro ⟨a, b, c⟩; exact ⟨a, by omega, c⟩

theorem bi_Dn {L p : ℕ} : (bs L p).biUnion (Dv L) = Dn L p (2 ^ L - 1) := by
  ext y
  rw [mem_Dn, mem_biUnion]
  unfold inD
  rw [inD_iff]
  simp only [bs, Dv, mem_filter, mem_range]
  constructor
  · rintro ⟨j, ⟨h1, h2⟩, h3, h4, h5⟩
    refine ⟨Nat.pos_of_ne_zero fun h => h5 (by rw [h]; rfl), by omega, j, h1, h2, h4, h5⟩
  · rintro ⟨h0, h3, j, h1, h2, h4, h5⟩
    exact ⟨j, ⟨h1, h2⟩, by omega, h4, h5⟩

/-- Near and far leaves among `1 .. n`. -/
def nr (mr n : ℕ) : ℕ := ((range n).filter fun y => (y + 1) % mr = 0).card
def fr (mr n : ℕ) : ℕ := ((range n).filter fun y => ¬ (y + 1) % mr = 0).card

theorem FF_eq {L mr N p b : ℕ} : ∀ (n i j : ℕ), i + nr mr n ≤ Nat.pred (2 ^ L / mr) → j + fr mr n ≤ 2 ^ L - 2 ^ L / mr →
    ∑ Y ∈ (Dn L p n).powerset, (-1 : ℤ) ^ Y.card * ((N : ℤ) * (XX + (Nat.pred (2 ^ L / mr) - i) * EE + ((2 ^ L - 2 ^ L / mr : ℕ) - j) - ∑ y ∈ Y, mw mr y)) ^ b =
      FF L mr N p b n 0 i j - FF L mr N p b n 1 i j
  | 0, i, j, hi, hj => by
    have e0 : Dn L p 0 = ∅ := rfl
    have e1 : FF L mr N p b 0 0 i j = (N * (1 * XX + (Nat.pred (2 ^ L / mr) - i) * EE + (2 ^ L - 2 ^ L / mr - j))) ^ b := rfl
    have e2 : FF L mr N p b 0 1 i j = 0 := rfl
    rw [e0, e1, e2, powerset_empty, sum_singleton, card_empty, sum_empty, pow_zero]
    push_cast [Nat.cast_sub (show i ≤ Nat.pred (2 ^ L / mr) by omega), Nat.cast_sub (show j ≤ 2 ^ L - 2 ^ L / mr by omega)]
    ring
  | n + 1, i, j, hi, hj => by
    rw [Dn_succ]
    have n1 : nr mr (n + 1) = nr mr n + if (n + 1) % mr = 0 then 1 else 0 := by unfold nr; rw [card_filter, card_filter, sum_range_succ]
    have n2 : fr mr (n + 1) = fr mr n + if ¬ (n + 1) % mr = 0 then 1 else 0 := by unfold fr; rw [card_filter, card_filter, sum_range_succ]
    have st : ∀ g, FF L mr N p b (n + 1) g i j = cond (inD L p (n + 1)) (cond (Nat.beq ((n + 1) % mr) 0) (FF L mr N p b n g i j + FF L mr N p b n (1 - g) (i + 1) j)
        (FF L mr N p b n g i j + FF L mr N p b n (1 - g) i (j + 1))) (FF L mr N p b n g i j) := fun _ => rfl
    have ih := FF_eq (L := L) (mr := mr) (N := N) (p := p) (b := b) n i j (by omega) (by omega)
    split_ifs with h
    · rw [st, st, h, cond_true, cond_true]
      have hn : n + 1 ∉ Dn L p n := fun h' => by have := (mem_Dn.mp h').2.1; omega
      rw [sum_powerset_insert hn, ih]
      by_cases hm : (n + 1) % mr = 0
      · rw [if_pos hm] at n1
        have ih' := FF_eq (L := L) (mr := mr) (N := N) (p := p) (b := b) n (i + 1) j (by omega) (by rw [n2] at hj; omega)
        rw [hm, Nat.beq_refl, cond_true, cond_true]
        have : ∑ Y ∈ (Dn L p n).powerset, (-1 : ℤ) ^ (insert (n + 1) Y).card * ((N : ℤ) * (XX + (Nat.pred (2 ^ L / mr) - i) * EE + ((2 ^ L - 2 ^ L / mr : ℕ) - j) - ∑ y ∈ insert (n + 1) Y, mw mr y)) ^ b =
            -(FF L mr N p b n 0 (i + 1) j - FF L mr N p b n 1 (i + 1) j) := by
          rw [← ih', ← sum_neg_distrib]
          refine sum_congr rfl fun Y hY => ?_
          have hY' : n + 1 ∉ Y := fun h' => hn (mem_powerset.mp hY h')
          rw [card_insert_of_notMem hY', sum_insert hY', show mw mr (n + 1) = EE by unfold mw; rw [if_neg n.succ_ne_zero, if_pos hm], pow_succ]
          push_cast; ring
        rw [this]; push_cast; ring
      · rw [if_pos hm] at n2
        have ih' := FF_eq (L := L) (mr := mr) (N := N) (p := p) (b := b) n i (j + 1) (by rw [n1] at hi; omega) (by omega)
        have hb : Nat.beq ((n + 1) % mr) 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact hm
        rw [hb, cond_false, cond_false]
        have : ∑ Y ∈ (Dn L p n).powerset, (-1 : ℤ) ^ (insert (n + 1) Y).card * ((N : ℤ) * (XX + (Nat.pred (2 ^ L / mr) - i) * EE + ((2 ^ L - 2 ^ L / mr : ℕ) - j) - ∑ y ∈ insert (n + 1) Y, mw mr y)) ^ b =
            -(FF L mr N p b n 0 i (j + 1) - FF L mr N p b n 1 i (j + 1)) := by
          rw [← ih', ← sum_neg_distrib]
          refine sum_congr rfl fun Y hY => ?_
          have hY' : n + 1 ∉ Y := fun h' => hn (mem_powerset.mp hY h')
          rw [card_insert_of_notMem hY', sum_insert hY', show mw mr (n + 1) = 1 by unfold mw; rw [if_neg n.succ_ne_zero, if_neg hm], pow_succ]
          push_cast; ring
        rw [this]; push_cast; ring
    · rw [st, st, Bool.eq_false_iff.mpr h, cond_false, cond_false, ih]

/-- Counts of near and far leaves are right. -/
def CtOk (L mr : ℕ) : Prop := nr mr (2 ^ L - 1) = Nat.pred (2 ^ L / mr) ∧ fr mr (2 ^ L - 1) = 2 ^ L - 2 ^ L / mr

theorem Fp_eq {r L mr N : ℕ} {wl : List (List ℕ)} (h : Par r L mr N wl) (hc : CtOk L mr) (p b : ℕ) :
    ∑ Y ∈ ((bs L p).biUnion (Dv L)).powerset, (-1 : ℤ) ^ Y.card * be r mz Y ^ b = Fp L mr N p b 0 - Fp L mr N p b 1 := by
  obtain rfl : roundL r = L := h.hL
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ roundL r = n + 1 := ⟨2 ^ roundL r - 1, by have := Nat.one_le_two_pow (n := roundL r); omega⟩
  have e1 := FF_eq (L := roundL r) (mr := mr) (N := N) (p := p) (b := b) (2 ^ roundL r - 1) 0 0 (by rw [hc.1]; omega) (by rw [hc.2]; omega)
  change _ = (FF (roundL r) mr N p b (2 ^ roundL r - 1) 0 0 0 : ℤ) - FF (roundL r) mr N p b (2 ^ roundL r - 1) 1 0 0
  rw [← e1, bi_Dn]
  refine sum_congr rfl fun Y hY => ?_
  congr 2
  have hY : Y ⊆ range (2 ^ roundL r) := fun y hy => by have := mem_Dn.mp (mem_powerset.mp hY hy); rw [mem_range]; omega
  have t1 : ∑ x ∈ range (2 ^ roundL r), mw mr x = XX + (Nat.pred (2 ^ roundL r / mr) : ℤ) * EE + (2 ^ roundL r - 2 ^ roundL r / mr : ℕ) := by
    rw [← hc.1, ← hc.2, hn, sum_range_succ', Nat.add_sub_cancel, nr, fr, card_filter, card_filter]
    push_cast
    rw [sum_mul, add_assoc, ← sum_add_distrib, add_comm]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    unfold mw; rw [if_neg x.succ_ne_zero]; split_ifs <;> simp
  have t2 : be r mz Y = N * ∑ x ∈ range (2 ^ roundL r) \ Y, mw mr x := by
    rw [be, Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_sum, h.hN, Fin.sum_univ_eq_sum_range (fun x => ind ℤ (x ∉ Y) * mz (nt r 1 0 x)) (2 ^ roundL r), sdiff_eq_filter, sum_filter]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [mz_nt h.hm le_rfl]; unfold ind; split_ifs <;> simp
  rw [t2]
  congr 1
  rw [← sum_sdiff hY] at t1
  push_cast at t1 ⊢
  linarith

/-! ### Both parts -/

theorem masks : ∀ L ∈ [3, 4], (range L).powerset = (range (2 ^ L)).image (bs L) ∧ (∀ m < 2 ^ L, ∀ p < 2 ^ L, bs L m = bs L p → m = p) ∧
    ∀ m < 2 ^ L, ∀ p < 2 ^ L, (bs L p ⊆ bs L m ↔ m &&& p = p) ∧ (bs L p ⊆ bs L m → (bs L m \ bs L p).card % 2 = (pc m + pc p) % 2) := by decide +kernel

theorem sum_masks {L : ℕ} (hL : L ∈ [3, 4]) (f : Finset ℕ → ℤ) : ∑ J ∈ (range L).powerset, f J = ∑ m ∈ range (2 ^ L), f (bs L m) := by
  rw [(masks L hL).1, sum_image fun m hm p hp e => (masks L hL).2.1 m (by simpa using hm) p (by simpa using hp) e]

theorem sgn_mod (n : ℕ) : (-1 : ℤ) ^ n = if n % 2 = 0 then 1 else -1 := by
  split_ifs with h
  · exact (Nat.even_iff.mpr h).neg_one_pow
  · exact (Nat.odd_iff.mpr (by omega)).neg_one_pow

variable {r L mr N : ℕ} {wl : List (List ℕ)} {tr : ℕ → ℕ → ℕ → ℕ}

theorem TA_eq (h : Par r L mr N wl) (hL : L ∈ [3, 4]) (ht : TrOk L mr N wl tr) {p : ℕ} (hp : p < 2 ^ L) (k : ℕ) :
    ∑ m ∈ range (2 ^ L), (if bs L p ⊆ bs L m then (-1 : ℤ) ^ (bs L m \ bs L p).card * ∑ w : Fin (roundN r), al r mz w (bs L m) ^ k else 0) =
      TA L N tr 0 p k - TA L N tr 1 p k := by
  have hL4 : L ≤ 4 := by rcases List.mem_pair.mp hL with rfl | rfl <;> norm_num
  have e : ∀ g, TA L N tr g p k = ∑ m ∈ range (2 ^ L), cond (Nat.beq (m &&& p) p) (cond (Nat.beq ((pc m + pc p) % 2) g) (SA N tr m k) 0) 0 := fun g => by
    unfold TA; rw [sumN_eq]; rfl
  rw [e, e]
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun m hm => ?_
  have hm := mem_range.mp hm
  obtain ⟨m1, m2⟩ := (masks L hL).2.2 m hm p hp
  by_cases hs : bs L p ⊆ bs L m
  · rw [if_pos hs, SA_eq h hL4 ht hm, sgn_mod, m2 hs, m1.mp hs, Nat.beq_refl, cond_true, cond_true]
    rcases Nat.mod_two_eq_zero_or_one (pc m + pc p) with h0 | h0 <;> rw [h0] <;> simp
  · have hb : Nat.beq (m &&& p) p = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact fun h => hs (m1.mpr h)
    rw [if_neg hs, hb]; simp

/-- Outcomes over all words. -/
noncomputable def Cn (r a b x e : ℕ) : ℕ := ∑ w : Fin (roundN r), cnt r w a b x e

theorem ZZ_eq (h : Par r L mr N wl) (hL : L ∈ [3, 4]) (ht : TrOk L mr N wl tr) (hc : CtOk L mr) (a b : ℕ) :
    ZZ L mr N tr a b = ∑ x ∈ range (a + b + 1), ∑ e ∈ range (a + b + 1), Cn r a b x e * EE ^ (24 * x + e) := by
  have k1 : ∑ w : Fin (roundN r), kP r mz w a b = ((∑ x ∈ range (a + b + 1), ∑ e ∈ range (a + b + 1), Cn r a b x e * EE ^ (24 * x + e) : ℕ) : ℤ) := by
    rw [sum_congr rfl fun w _ => kP_cnt r mz rfl w a b, sum_comm]
    push_cast
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [← sum_mul, Cn, Nat.cast_sum, pow_add, pow_mul]
    congr 1
  have k2 : ∑ w : Fin (roundN r), kP r mz w a b = ∑ p ∈ range (2 ^ L), ((TA L N tr 0 p a : ℤ) - TA L N tr 1 p a) * (Fp L mr N p b 0 - Fp L mr N p b 1) := by
    have s1 : ∀ w : Fin (roundN r), kP r mz w a b = ∑ m ∈ range (2 ^ L), ∑ p ∈ range (2 ^ L), (if bs L p ⊆ bs L m then
        (-1 : ℤ) ^ (bs L m \ bs L p).card * al r mz w (bs L m) ^ a else 0) * ((Fp L mr N p b 0 : ℤ) - Fp L mr N p b 1) := fun w => by
      rw [kP, trip, h.hL, sum_masks hL]
      refine sum_congr rfl fun m _ => ?_
      have e1 : (bs L m).powerset = (range L).powerset.filter fun P => P ⊆ bs L m := by
        ext P; rw [mem_filter, mem_powerset, mem_powerset]; exact ⟨fun h => ⟨h.trans (filter_subset _ _), h⟩, fun h => h.2⟩
      rw [e1, sum_filter, sum_masks hL]
      refine sum_congr rfl fun p _ => ?_
      split_ifs
      · rw [← Fp_eq h hc p b, mul_sum]
        exact sum_congr rfl fun Y _ => by rw [sgn]; ring
      · rw [zero_mul]
    rw [sum_congr rfl fun w _ => s1 w, sum_comm, sum_congr rfl fun m _ => sum_comm, sum_comm]
    refine sum_congr rfl fun p hp => ?_
    rw [← TA_eq h hL ht (mem_range.mp hp) a, sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [← sum_mul]
    congr 1
    split_ifs
    · rw [mul_sum]
    · exact sum_const_zero
  have k3 : ZZ L mr N tr a b = (∑ p ∈ range (2 ^ L), (TA L N tr 0 p a * Fp L mr N p b 0 + TA L N tr 1 p a * Fp L mr N p b 1)) -
      ∑ p ∈ range (2 ^ L), (TA L N tr 0 p a * Fp L mr N p b 1 + TA L N tr 1 p a * Fp L mr N p b 0) := by
    unfold ZZ; rw [sumN_eq, sumN_eq]; rfl
  have k4 := k1.symm.trans k2
  rw [k3]
  refine Nat.sub_eq_of_eq_add ?_
  zify
  zify at k4
  rw [k4, ← sum_add_distrib]
  exact sum_congr rfl fun p _ => by ring

/-! ### Rows -/

theorem EE_eq : EE = 2 ^ 320 := rfl

theorem dg2 {s : ℕ} (hs : s < 24) (c : ℕ → ℕ → ℕ) (hc : ∀ x e, c x e < EE) {x e : ℕ} (hx : x ≤ s) (he : e ≤ s) :
    dg EE (∑ x ∈ range (s + 1), ∑ e ∈ range (s + 1), c x e * EE ^ (24 * x + e)) (24 * x + e) = c x e := by
  open Polynomial in
  have E1 : 1 < EE := by rw [EE_eq]; exact Nat.one_lt_two_pow (by norm_num)
  set p : Polynomial ℕ := ∑ x ∈ range (s + 1), ∑ e ∈ range (s + 1), Polynomial.monomial (24 * x + e) (c x e) with hp
  have ev : p.eval EE = ∑ x ∈ range (s + 1), ∑ e ∈ range (s + 1), c x e * EE ^ (24 * x + e) := by
    simp only [hp, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  have co : ∀ i, p.coeff i = if i / 24 ≤ s ∧ i % 24 ≤ s then c (i / 24) (i % 24) else 0 := fun i => by
    simp only [hp, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    split_ifs with h
    · rw [sum_eq_single (i / 24), sum_eq_single (i % 24), if_pos (Nat.div_add_mod i 24)]
      · exact fun e' he' hne => if_neg (by omega)
      · exact fun h' => absurd (mem_range.mpr (by omega)) h'
      · exact fun x' _ hne => sum_eq_zero fun e' he' => if_neg (by have := mem_range.mp he'; omega)
      · exact fun h' => absurd (mem_range.mpr (by omega)) h'
    · exact sum_eq_zero fun x' hx' => sum_eq_zero fun e' he' => if_neg (by have := mem_range.mp he'; have := mem_range.mp hx'; omega)
  rw [← ev, dg_eval (by omega) p fun i => by rw [co]; split_ifs; exacts [hc _ _, by omega], co, if_pos (by omega)]
  congr 1 <;> omega

theorem okT_ok {M s D : ℕ} {f : Fam} {l : List (List ℕ)} (hD : 0 < D) (hs : s < 24) (c : Bool → ℕ → ℕ → ℕ) (hc : ∀ z x e, c z x e < EE)
    (hf : ∀ z, f z s = ∑ x ∈ range (s + 1), ∑ e ∈ range (s + 1), c z x e * EE ^ (24 * x + e)) {p : ℕ → ℕ → ℚ} (hp : ∀ x e, p x e = c (Nat.beq x 0) x e / D)
    (ok : okT M s D f l = true) : RowOk M s p l := by
  unfold okT at ok
  cases h1 : (List.rec true (fun r _ ih => cond (Nat.beq (len r) (Nat.succ s)) ih false) l : Bool)
  · rw [h1] at ok; exact absurd ok (by simp)
  rw [h1, cond_true] at ok
  cases h2 : Nat.ble (List.rec 0 (fun r _ ih => Nat.add (sumL r) ih) l) (Nat.pow 2 (Nat.succ M))
  · rw [h2] at ok; exact absurd ok (by simp)
  rw [h2, cond_true] at ok
  have ln : ∀ l : List ℕ, len l = l.length := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.length_cons, ← ih]; rfl
  have sn : ∀ l : List ℕ, sumL l = l.sum := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.sum_cons, ← ih]; rfl
  refine ⟨?_, ?_, fun x hx e he => ?_⟩
  · clear h2 ok
    induction l with
    | nil => simp
    | cons a l ih =>
      change cond (Nat.beq (len a) (Nat.succ s)) _ false = true at h1
      cases h3 : Nat.beq (len a) (Nat.succ s)
      · rw [h3] at h1; exact absurd h1 (by simp)
      rw [h3, cond_true] at h1
      rintro r (_ | ⟨_, hr⟩)
      · rw [← ln]; exact Nat.eq_of_beq_eq_true h3
      · exact ih h1 r hr
  · refine le_trans (le_of_eq ?_) (Nat.le_of_ble_eq_true h2)
    clear h1 h2 ok
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.sum_cons, ih, ← sn]; rfl
  · have o := Nat.le_of_ble_eq_true (all_eq.mp (all_eq.mp ok x (Nat.lt_succ_of_le hx)) e (Nat.lt_succ_of_le he))
    have e1 : (cond (Nat.beq x 0) (f true s) (f false s)) = f (Nat.beq x 0) s := by cases Nat.beq x 0 <;> rfl
    rw [sl_eq, e1, hf, ← EE_eq] at o
    change dg EE _ (24 * x + e) * 2 ^ M ≤ nth 0 (nth [] l e) x * D at o
    rw [dg2 hs _ (hc _) hx he, nth_eq, nth_eq] at o
    rw [hp, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast o

theorem Cn_le (r a b x e : ℕ) : Cn r a b x e ≤ roundN r * tot r ^ (a + b) := by
  unfold Cn
  refine (sum_le_card_nsmul univ _ (tot r ^ (a + b)) fun w _ => ?_).trans_eq (by simp)
  refine (card_le_univ _).trans_eq ?_
  rw [Fintype.card_fun, card_Ot, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

theorem pr_Cn (r a b x e : ℕ) : pr r a b x e = if a = 0 ∧ x = 0 then 0 else (Cn r a b x e : ℚ) / (roundN r * tot r ^ (a + b)) := by
  unfold pr Cn; push_cast; rfl

/-- Row with `a` owner signatures. -/
theorem rowA (h : Par r L mr N wl) (hL : L ∈ [3, 4]) (ht : TrOk L mr N wl tr) (hc : CtOk L mr) {M s a D : ℕ} {l : List (List ℕ)} (hs : s < 24) (ha : a ≤ s)
    (hD : D = N * (2 ^ L * N) ^ s) (hE : D < EE) (ok : okT M s D (fa L mr N tr a) l = true) : RowOk M s (pr r a (s - a)) l := by
  have hD' : D = roundN r * tot r ^ s := by rw [hD, tot, h.hL, h.hN]
  have hs' : a + (s - a) = s := by omega
  have b : ∀ x e, Cn r a (s - a) x e < EE := fun x e => ((Cn_le r a (s - a) x e).trans_eq (by rw [hs', hD'])).trans_lt hE
  refine okT_ok (c := fun z x e => cond (cond z (Nat.beq a 0) false) 0 (Cn r a (s - a) x e)) ?_ hs (fun z x e => ?_) (fun z => ?_) (fun x e => ?_) ok
  · rw [hD']; exact Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne _)) (pow_pos (tot_pos r) _)
  · cases cond z (Nat.beq a 0) false
    · exact b x e
    · exact (Nat.zero_le _).trans_lt (b x e)
  · have e1 := ZZ_eq h hL ht hc a (s - a)
    rw [hs'] at e1
    change cond (cond z (Nat.beq a 0) false) 0 (ZZ L mr N tr a (s - a)) = _
    cases cond z (Nat.beq a 0) false
    · rw [cond_false, e1]; rfl
    · simp
  · rw [pr_Cn, hs', hD']
    by_cases h1 : x = 0 <;> by_cases h2 : a = 0
    · simp [h1, h2]
    · have : Nat.beq a 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h2
      simp [h1, h2, this]
    · have : Nat.beq x 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h1
      simp [h1, this]
    · have : Nat.beq x 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h1
      simp [h1, this]

/-- Round 0 without a group: all `s` signatures are in the owner. -/
theorem pU_own {w : Fin 4 → ℕ} (h0 : 0 < w 0) (h1 : w 1 = 0) (s : ℕ) : pU w s = pr 0 s (s - s) := by
  funext x e
  have hp : (0 : ℚ) < (w 0 : ℚ) ^ s := by positivity
  rw [pU, h1, sum_eq_single s (fun a ha hne => by rw [zero_pow (by have := mem_range.mp ha; omega)]; simp) (fun h => absurd (mem_range.mpr s.lt_succ_self) h)]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, one_mul, add_zero]
  push_cast; field_simp

/-- Round 0 with 64 owners: owner or group, with equal chances. -/
theorem rowB (h : Par 0 L mr N wl) (hL : L ∈ [3, 4]) (ht : TrOk L mr N wl tr) (hc : CtOk L mr) {w : Fin 4 → ℕ} (h0 : w 0 = 1) (h1 : w 1 = 1) {M s D : ℕ}
    {l : List (List ℕ)} (hs : s < 24) (hD : D = N * (2 * (2 ^ L * N)) ^ s) (hE : D < EE) (ok : okT M s D (fb L mr N tr) l = true) : RowOk M s (pU w s) l := by
  have hD' : D = 2 ^ s * (roundN 0 * tot 0 ^ s) := by rw [hD, tot, h.hL, h.hN, mul_pow 2]; ring
  have T0 : 0 < roundN 0 * tot 0 ^ s := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne _)) (pow_pos (tot_pos 0) _)
  have hs' : ∀ a ∈ range (s + 1), a + (s - a) = s := fun a ha => by have := mem_range.mp ha; omega
  set c : Bool → ℕ → ℕ → ℕ := fun z x e => ∑ a ∈ range (s + 1), cond (cond z (Nat.beq a 0) false) 0 (s.choose a * Cn 0 a (s - a) x e) with hcd
  refine okT_ok (c := c) ?_ hs (fun z x e => ?_) (fun z => ?_) (fun x e => ?_) ok
  · rw [hD']; exact Nat.mul_pos (by positivity) T0
  · refine lt_of_le_of_lt ?_ hE
    rw [hD', ← Nat.sum_range_choose, sum_mul]
    refine sum_le_sum fun a ha => ?_
    cases cond z (Nat.beq a 0) false
    · exact Nat.mul_le_mul_left _ ((Cn_le 0 a (s - a) x e).trans_eq (by rw [hs' a ha]))
    · exact Nat.zero_le _
  · unfold fb
    rw [sumN_eq]
    simp only [hcd, sum_mul]
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    refine sum_congr rfl fun a ha => ?_
    have e1 := ZZ_eq h hL ht hc a (s - a)
    rw [hs' a ha] at e1
    cases cond z (Nat.beq a 0) false
    · change ch s a * ZZ L mr N tr a (s - a) = _
      rw [ch_eq, e1, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun e _ => (mul_assoc _ _ _).symm
    · simp
  · have e1 : ∑ a ∈ range (s + 1), (s.choose a * w 0 ^ a * w 1 ^ (s - a) : ℕ) * pr 0 a (s - a) x e = (c (Nat.beq x 0) x e : ℚ) / (roundN 0 * tot 0 ^ s : ℕ) := by
      rw [hcd, Nat.cast_sum, sum_div]
      refine sum_congr rfl fun a ha => ?_
      rw [h0, h1, one_pow, one_pow, mul_one, mul_one, pr_Cn, hs' a ha, Nat.cast_mul (roundN 0), Nat.cast_pow]
      generalize (roundN 0 : ℚ) * (tot 0 : ℚ) ^ s = Q
      generalize Cn 0 a (s - a) x e = P
      by_cases h3 : x = 0 <;> by_cases h2 : a = 0
      · simp [h3, h2]
      · have : Nat.beq a 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h2
        simp [h3, h2, this, mul_div_assoc]
      · have : Nat.beq x 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h3
        simp [h3, this, mul_div_assoc]
      · have : Nat.beq x 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h3
        simp [h3, this, mul_div_assoc]
    rw [pU, e1, hD', h0, h1, div_div, Nat.cast_mul (2 ^ s), mul_comm ((2 ^ s : ℕ) : ℚ)]
    push_cast; norm_num

/-! ### Last round -/

theorem masks3 : (range 3).powerset = (range 8).image (bs 3) ∧ (∀ m < 8, ∀ p < 8, bs 3 m = bs 3 p → m = p) ∧ ∀ m < 8, (bs 3 m).card % 2 = pc m % 2 := by decide +kernel

theorem gl_eq {mr : ℕ} {wl : List (List ℕ)} (h : Par 14 2 mr 143 wl) {m : ℕ} (hm : m < 8) (w : ℕ) : gL w (bs 3 m) = gl wl m w := by
  have e0 : gL w (bs 3 m) = ∑ x ∈ range (2 ^ roundL 14), ∑ v ∈ range (roundN 14), if ∀ j ∈ bs 3 m, ¬ mtL 14 j 0 w x v then 1 else 0 := by
    rw [gL, card_filter, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun x => ∑ v ∈ range (roundN 14), if ∀ j ∈ bs 3 m, ¬ mtL 14 j 0 w x v then 1 else 0)]
    refine sum_congr rfl fun x _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun v => if ∀ j ∈ bs 3 m, ¬ mtL 14 j 0 w x v then 1 else 0)]
  rw [e0, h.hL, gl, sumN_eq, show 2 ^ 2 = 4 from rfl]
  refine sum_congr rfl fun x _ => ?_
  set u := nth [] wl w with hu
  set B : ℕ := Nat.min (tz 2 m x u 1) (cond (cond (bt m 2) (cond (Nat.beq (nth 0 u 2) 0) (ag 2 1 x) false) false) 14 99) with hB
  change _ = nw wl (tz 2 m x u 0) B (tz 2 m x u 2) 99
  rw [nw_eq, ← card_list (fun v => nth 0 v 0 < tz 2 m x u 0 ∧ nth 0 v 1 < B ∧ nth 0 v 2 < tz 2 m x u 2 ∧ nth 0 v 3 < 99), card_filter, h.len, h.hN]
  refine sum_congr rfl fun v _ => if_congr ?_ rfl rfl
  set y := wl.getD v [] with hy
  have y9 : ∀ j, y.getD j 0 < 99 := h.lt v
  have t3 : tz 2 m x u 3 = 99 := by
    have : bt m 3 = false := by rw [← Bool.not_eq_true, bt_iff]; exact bt_big (K := 3) hm le_rfl
    unfold tz; rw [this]; rfl
  have k := tz_iff (K := 3) (L := 2) (m := m) (x := x) (w := u) (v := y) (by norm_num) hm y9
  have k' : (∀ j < 4, nth 0 y j < tz 2 m x u j) ↔ nth 0 y 0 < tz 2 m x u 0 ∧ nth 0 y 1 < tz 2 m x u 1 ∧ nth 0 y 2 < tz 2 m x u 2 ∧ nth 0 y 3 < 99 := by
    constructor
    · exact fun h => ⟨h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), t3 ▸ h 3 (by norm_num)⟩
    · rintro ⟨h0, h1, h2, h3⟩ j hj; interval_cases j; exacts [h0, h1, h2, t3.symm ▸ h3]
  have y1 : dgt 14 v 1 = nth 0 y 1 := by rw [nth_eq, dgt, digitsOf, h.hw]
  have y14 : nth 0 y 1 ≤ 14 := by
    rw [← y1]
    rcases Nat.lt_or_ge v (words 14).length with hv | hv
    · have e : digitsOf 14 v = (words 14)[v] := by rw [digitsOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv]; rfl
      have sp := words_spec 14 (by norm_num) _ (List.getElem_mem hv)
      rw [dgt, e]
      exact sp.2.2 1 (by rw [sp.1]; decide)
    · rw [dgt, digitsOf, List.getD_eq_getElem?_getD (l := words 14), List.getElem?_eq_none hv]; simp
  have hs : (∀ j ∈ bs 3 m, ¬ mtL 14 j 0 w x v) ↔ (∀ j ∈ bs 3 m, ¬ (agr 2 j 0 x ∧ (¬ agr 2 (j + 1) 0 x ∨ u.getD j 0 ≤ y.getD j 0))) ∧
      ¬ (m / 2 ^ 2 % 2 = 1 ∧ nth 0 u 2 = 0 ∧ agr 2 1 0 x ∧ nth 0 y 1 = 14) := by
    have m2 : 2 ∈ bs 3 m ↔ m / 2 ^ 2 % 2 = 1 := by rw [bs, mem_filter, mem_range]; exact and_iff_right (by norm_num)
    have mm : ∀ j, mt 14 j 0 w x v ↔ agr 2 j 0 x ∧ (¬ agr 2 (j + 1) 0 x ∨ u.getD j 0 ≤ y.getD j 0) := fun j => by
      unfold mt dgt digitsOf; rw [h.hL, h.hw, hu, hy, nth_eq]
    have u2 : dgt 14 w 2 = nth 0 u 2 := by rw [nth_eq, dgt, digitsOf, h.hw, hu, nth_eq]
    unfold mtL
    rw [u2, y1, show cap 14 1 = 14 from rfl, ← m2]
    simp only [mm, not_or]
    constructor
    · exact fun h => ⟨fun j hj => (h j hj).1, fun ⟨a, b⟩ => (h 2 a).2 ⟨rfl, b⟩⟩
    · rintro ⟨a, b⟩ j hj; exact ⟨a j hj, fun ⟨e, c⟩ => b ⟨e ▸ hj, c⟩⟩
  have hBi : nth 0 y 1 < B ↔ nth 0 y 1 < tz 2 m x u 1 ∧ ¬ (m / 2 ^ 2 % 2 = 1 ∧ nth 0 u 2 = 0 ∧ agr 2 1 0 x ∧ nth 0 y 1 = 14) := by
    rw [hB, ← bt_iff, ← ag_iff, ← Nat.beq_eq (x := nth 0 u 2)]
    change _ < min _ _ ↔ _
    rw [lt_min_iff]
    cases bt m 2 <;> cases Nat.beq (nth 0 u 2) 0 <;> cases ag 2 1 x <;> simp <;> omega
  rw [hs, ← k, k', hBi]
  tauto

theorem last_ok {E mr : ℕ} {wl : List (List ℕ)} {l : List ℕ} (h : Par 14 2 mr 143 wl) (ok : okL E wl l = true) (a : ℕ) (ha : a < 8) : lastV a ≤ (nth 0 l a : ℕ) / 2 ^ E := by
  have o := Nat.le_of_ble_eq_true (all_eq.mp ok a ha)
  change lS wl 0 a * 2 ^ E ≤ nth 0 l a * (143 * 572 ^ a) + lS wl 1 a * 2 ^ E at o
  have e0 : ∀ g, lS wl g a = ∑ i ∈ range 143, ∑ m ∈ range 8, cond (Nat.beq (pc m % 2) g) (gl wl m i ^ a) 0 := fun g => by
    unfold lS; rw [sumN_eq]; refine sum_congr rfl fun i _ => ?_; rw [sumN_eq]; rfl
  have e1 : ∑ w : Fin (roundN 14), ∑ J ∈ (range 3).powerset, (-1) ^ J.card * (gL w J : ℚ) ^ a = (lS wl 0 a : ℚ) - lS wl 1 a := by
    rw [Fin.sum_univ_eq_sum_range (fun w => ∑ J ∈ (range 3).powerset, (-1) ^ J.card * (gL w J : ℚ) ^ a), h.hN, e0, e0]
    push_cast
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [masks3.1, sum_image fun m hm p hp e => masks3.2.1 m (by simpa using hm) p (by simpa using hp) e, ← sum_sub_distrib]
    refine sum_congr rfl fun m hm => ?_
    have hm := mem_range.mp hm
    have e2 : ((-1 : ℚ)) ^ (bs 3 m).card = ((if (bs 3 m).card % 2 = 0 then 1 else -1 : ℤ) : ℚ) := by rw [← sgn_mod]; push_cast; rfl
    rw [e2, masks3.2.2 m hm, gl_eq h hm]
    rcases Nat.mod_two_eq_zero_or_one (pc m) with h0 | h0 <;> rw [h0] <;> simp
  have e3 : tot 14 = 572 := by rw [tot, h.hL, h.hN]; norm_num
  have o' : (lS wl 0 a : ℚ) * 2 ^ E ≤ nth 0 l a * (143 * 572 ^ a) + lS wl 1 a * 2 ^ E := by exact_mod_cast o
  rw [lastV, e1, e3, h.hN, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  linarith

end
end ShrincsGolfCandidate.CodeW.Mean

end

section
set_option maxRecDepth 100000
namespace ShrincsGolfCandidate.CodeW.Mean
def tM_0 : List (List (List Nat)) := [[[0]]]
def tM_1 : List (List (List Nat)) := [[[0,0]],[[28190784864716,3149143338055]]]
def tM_2 : List (List (List Nat)) := [[[0,0,0]],[[44389123273595,9409553719720,393642917257]],[[137128302940032,77729971234989,4164521915247]]]
def tM_3 : List (List (List Nat)) := [[[0,0,0,0]],[[55216434039720,19639568849713,1911907416419,49205364658]],[[161470263875350,93560872056279,13820955735838,520565239406]],[[216334068517991,161880311265993,23565677786765,911628593159]]]
def tM_4 : List (List (List Nat)) := [[[0,0,0,0,0]],[[68183607487654,31580163673000,5284098165193,330952577235,6150670583]],[[174479837885399,115229275931266,25315955615919,2240708133413,65070654926]],[[230620279840438,179489546409170,42067416751994,3791754841708,113953574145]],[[261517407420223,231948803449368,52721942303307,4858386017645,148308108861]]]
def tM_5 : List (List (List Nat)) := [[[0,0,0,0,0,0]],[[82900210779502,46987785293405,10613541145276,1147629528511,52864590927,768833823]],[[182164103211621,138188185937327,39647862331721,5375646195012,344224599981,8133831866]],[[234486407198891,200703776277510,61755116098682,8777382270769,579724995009,14244196769]],[[264474006254860,247099211416412,77030858037757,10994977788020,741930915950,18538513608]],[[282548535634117,286218202679795,86836412248864,12472925787612,854918476279,21583898517]]]
def tM_6 : List (List (List Nat)) := [[[0,0,0,0,0,0,0]],[[97540558239774,66437515862073,18713677138432,2777508619230,221027504608,8045013713,96104228]],[[186182940109458,161218208047454,56659247042902,10282672983831,1011917981868,51045085411,1016728984]],[[232406173571519,221466350092670,83219478062973,15904079888528,1635780674230,85685079351,1780524597]],[[259379694441027,263572914549783,101451998024253,19635449007380,2047757028841,109570447462,2317314201]],[[276211863839018,296859294778652,114193293826209,22061781265864,2325827465744,126240668770,2697987315]],[[287015487658519,325772058386411,122729303536727,23729005004554,2518301913374,138262086344,2976540273]]]
def tM_7 : List (List (List Nat)) := [[[0,0,0,0,0,0,0,0]],[[110370013957667,89201287161541,30398399995109,5685917843169,626974281224,39410684308,1185244195,12013029]],[[186944574178703,183427587456211,76120781833330,17227934682806,2285156665388,176931053622,7382761978,127091123]],[[226347357413443,240162987988894,106078100936370,25282635018683,3511943956638,284140882238,12363066791,222565575]],[[249524466143000,278310311945762,126231876778255,30605853713295,4317530814880,355491845563,15799941304,289664276]],[[264259905957625,307172228154009,140541567206916,34151525586488,4847553950905,404025998212,18202066001,337248415]],[[273984101563537,331124956751908,150882606749710,36547996695787,5211937826968,437992835494,19937180081,372067535]],[[280494972456936,352360574976741,158096474836307,38265849719027,5470575739882,462427699900,21230794068,398372410]]]
def tM_8 : List (List (List Nat)) := [[[0,2705829396481,0,0,0,0,0,0,0]],[[120200375301955,113687584167838,46045630593923,10465796699733,1464184837879,128303996860,6659806260,170607710,1501629]],[[184645506551600,203814159395416,97637595697539,26420854145580,4400451749533,460194517483,29414798683,1048111035,15886391]],[[217373290649176,255896033520897,129736103068279,36914812888281,6437080173468,703605643249,47018936483,1751937333,27820697]],[[236684334411726,290007921085471,150918230036022,43766371494081,7760676164214,863117515576,58795397352,2237947085,36208035]],[[249094443227895,315059827559183,165933430837669,48388573103100,8631945618159,969030088498,66847770052,2578006051,42156052]],[[257419987059195,335169060862731,177039096531214,51578301155400,9223510049439,1042190984021,72524128301,2823949922,46508442]],[[263118998260332,352419387204175,185314199930737,53830311754069,9644271493521,1094307346286,76643678336,3007582488,49796552]]]
def tM_9 : List (List (List Nat)) := [[[0,10654203248641,1522029035521,0,0,0,0,0,0,0]],[[126478906401404,137988255993119,65400703061359,17688566018224,3016348350223,336915029513,24481249085,1081745866,24132487,187704]],[[179587935703557,221402052397024,120558616941408,37973068522823,7605313748692,1001681419749,86517550158,4713308676,146672103,1985799]],[[206238546816470,268080687508842,153496035346474,50687935506303,10616369189631,1460182063172,131731767178,7507881456,244811415,3477588]],[[221975608296351,298085742124665,174888204698877,58885549977613,12548680448337,1756088394693,161385827438,9384119193,312612689,4526005]],[[232154625841226,319671226971603,189963586208756,64441849142175,13824371580023,1950726587893,181214231532,10671826873,360094232,5269507]],[[239055155621799,336584431531352,201184593263297,68339403232813,14693080690384,2083498809816,194983122546,11584192374,394469042,5813556]],[[243845162095269,350727292684349,209761899260277,71133840832578,15306784674144,2177789554102,204842472887,12250388709,420164465,6224569]]]
def tM_10 : List (List (List Nat)) := [[[0,24415882444801,6658877030401,634178764801,0,0,0,0,0,0,0]],[[129190439573309,160345727390858,87624076884910,27734105264550,5633040517071,768655693241,71436204647,4432258719,170450274,3367377,23463]],[[172217259566803,235432403550389,144017779060303,51836985006710,12137175427786,1928022193910,210016449587,15457907305,734240530,20291291,248225]],[[193585304275856,276390273573841,176603095168742,66368703429590,16213783909353,2685945185944,305160193827,23457084692,1166405559,33828833,434699]],[[206198162975906,302351951988997,197497673402458,75635890585607,18799531102190,3167893499497,366418274826,28712545332,1457330458,43185249,565751]],[[214389379773161,320754600151359,212130949979737,81924382246647,20509665198243,3483536123032,406823174441,32245883144,1657559134,49742214,658689]],[[219981220664195,334921087344625,223026732698335,86381091471571,21681966726090,3697902649158,434517189823,34711206682,1799958383,54493043,726695]],[[223899384759758,346536838296234,231442706033236,89626108072190,22512365565862,3849327523385,454215969350,36485515992,1904402445,58047640,778072]]]
def tM_11 : List (List (List Nat)) := [[[0,42727794278401,16785919180801,3051985305601,217998950401,0,0,0,0,0,0,0]],[[128686748243722,179433053044413,111501678175086,40679066572371,9669670900341,1572792960379,178881876601,14232293083,770317341,26219450,464774,2933]],[[163064788465229,245467159720901,167055915209880,67774750388137,18189910216093,3386504904942,445648256510,41392791683,2655303417,111854633,2781072,31029]],[[179987449555601,280752884678273,198313021653136,83603580941155,23334575660434,4520528978463,619419836355,59972961257,4018200069,177304002,4632030,54338]],[[189967425575526,302878674129241,218151150162915,93607900336503,26566463074844,5232533078670,729424845458,71933724433,4915372263,221453095,5911739,70719]],[[196465522982351,318391839492149,231967708851509,100395580911199,28706218087485,5697716374360,801343772398,79852171281,5521170081,251904842,6809081,82337]],[[200923038758074,330177340354960,242237606949965,105237012456638,30182550275861,6013657896678,850249392817,85304382589,5945606907,273624065,7459682,90837]],[[204067013176358,339695219318458,250201905419476,108803306463895,31235184843515,6236479523613,884829611345,89193917007,6252462526,289608631,7946841,97259]]]
def tM_12 : List (List (List Nat)) := [[[0,63404994723841,32045845708801,8392959590401,1144494489601,65399685121,0,0,0,0,0,0,0]],[[125517924847685,194447285441340,135697413927756,56277501834989,15416534756344,2934919324015,398137160550,38819618837,2699833306,129569956,3955222,63579,367]],[[152676608298479,251398053947775,188754134506660,85372407696504,25880354545629,5533661221781,854772167809,96005634113,7773624424,442039082,16733644,378217,3879]],[[165946707321565,281325070651658,217965407577202,101938198537552,32009999290090,7100497644035,1139432870423,133140966742,11234802328,667374054,26477572,629432,6793]],[[173764229665822,299930712468209,236351419950369,112332714310342,35831513766453,8074401688787,1317099514126,156607481896,13464858674,815989734,33060904,803166,8840]],[[178862941630844,312867692121562,249096718759763,119381474566383,38363927441364,8709929860468,1432565812026,171965819306,14946793573,916690069,37609643,925049,10293]],[[182372626184522,322597504996783,258548259091565,124430273695103,40121064395052,9142459648062,1510769722511,182438904132,15971453141,987492314,40861351,1013467,11355]],[[184859918894197,330362345308996,265885885645748,128180602627878,41383049670306,9447980329073,1565863669405,189858694297,16704893855,1038881079,43260913,1079716,12158]]]
def tM_13 : List (List (List Nat)) := [[[0,84187107164161,51516558213121,17358166425601,3409639833601,371960709121,17712414721,0,0,0,0,0,0,0]],[[120300718161993,205073600605710,158962719035672,74017301943739,23043775439899,5054892113531,802669787610,93394843075,7969073663,492248540,21217881,587083,8633,46]],[[141558882125655,253394193188199,208335679882293,104088297351591,35226399539129,8519312623701,1513265190149,199705203503,19564716781,1404310837,71727298,2465994,51100,485]],[[151881881639339,278440695153928,235039062095346,120853645386539,42189121569986,10547404515458,1940620286731,265786517210,27075277876,2025131584,108078169,3896100,84983,850]],[[157956645509381,293904864053403,251732275254180,131311875610650,46504575221134,11798443443907,2204404451719,306899761898,31820188351,2425673609,132094641,4863574,108421,1105]],[[161923184977766,304587826302423,263258928094253,138399986530790,49367105439707,12614655512920,2375197068274,333580168087,34932775691,2692777380,148414546,5532997,124871,1287]],[[164660465476524,312559479140012,271786426513134,143491822138330,51363029596892,13171838994712,2490708117669,351656605438,37062327889,2878157978,159923511,6012423,136810,1420]],[[166607261563177,318861304439095,278404892216111,147297297494308,52806403525332,13566732987868,2571978384126,364399190708,38574851567,3011300073,168304902,6366974,145760,1520]]]
def tM_14 : List (List (List Nat)) := [[[0,103239761264641,73663718768641,30051325624321,7594197811201,1193373941761,108488540161,4428103681,0,0,0,0,0,0,0]],[[113631345910620,211384214100791,180269630076162,93215402578101,32575520625213,8119633499795,1485473112543,202337976336,20612024127,1563515199,86860290,3397767,85965,1165,6]],[[130145842579565,251823818230113,225222317564731,123316177983449,46141526463687,12469854810785,2507759495610,380900089987,43874106221,3811510938,245719574,11393140,358825,6866,61]],[[138124259692784,272549951774473,249179848175327,139810021000267,53740271852912,14956383840675,3104977155358,487994136319,58296335386,5264503059,353667494,17138128,566199,11411,107]],[[142814533168681,285274368460365,264072057138197,150049820990325,58428626283230,16481600053336,3470562524068,553811941327,67256868950,6183024794,423421025,20939730,706636,14556,139]],[[145879424446438,294019124306126,274321557675437,156986678087580,61541941569131,17477293433110,3706801714253,596271317762,73075196460,6787223965,470083218,23529190,803924,16764,161]],[[147998496840035,300503713336730,281887310702943,161980582884879,63722062468660,18159386969892,3866629217150,624925676641,77024451472,7201998532,502577252,25359989,873705,18367,178]],[[149509685027301,305590851204079,287754036610646,165729924984346,65308444984548,18644876090269,3979142216507,645062812103,79812791855,7497415121,525989582,26697117,925402,19570,190]]]
def tM_15 : List (List (List Nat)) := [[[0,119337394176001,96787276185601,46039824230401,14086558886401,2847824179201,372929356801,29059430401,1037836801,0,0,0,0,0,0,0]],[[106036658971038,213719651819931,198869791039801,113118226468442,43892624567697,12278529317524,2552094994640,400478236085,47762289495,4327015147,295429729,14911622,533907,12443,157,1]],[[118787022836112,247175002161211,239049617054799,142446292261299,58444382413405,17474392565128,3929746814186,676248020051,89705936445,9166752456,715379571,41860651,1777299,51649,918,8]],[[124920802469016,264161715682686,260202870111437,158287630579771,66461452039012,20387162279050,4715948383159,836940907881,114796045000,12160707278,986357884,60148676,2669590,81409,1525,14]],[[128523368093520,274541494579660,273289759098849,168083708980724,71390572897277,22166522671231,5194338101285,934793191313,130177874703,14020378127,1157847355,71984637,3260871,101581,1945,18]],[[130878747608797,281644815512427,282271999308800,174717537911936,74667695690472,23329510542528,5503292962599,997680779569,140089693008,15229918237,1270973668,79924571,3664431,115569,2240,21]],[[132509615358350,286885450488564,288888883293342,179501187146906,76971286241304,24129187352684,5712642326520,1040040505177,146779671474,16052971728,1348885763,85470129,3950385,125615,2455,23]],[[133675072757473,290970870546223,294013739323876,183105201793975,78656763345311,24701026591665,5860298482229,1069768372030,151482973800,16635306487,1404535107,89477589,4159753,133068,2615,24]]]
def tM : List (List (List (List Nat))) := [tM_0, tM_1, tM_2, tM_3, tM_4, tM_5, tM_6, tM_7, tM_8, tM_9, tM_10, tM_11, tM_12, tM_13, tM_14, tM_15]
def wM : List (List Nat) := [[0,3,6],[0,3,6],[0,3,6],[0,3,6],[0,3,6],[0,3,6],[0,3,6],[0,4,5],[0,4,5],[0,4,5],[0,4,5],[0,4,5],[0,4,5],[0,5,4],[0,5,4],[0,5,4],[0,5,4],[0,5,4],[0,6,3],[0,6,3],[0,6,3],[0,6,3],[0,6,3],[0,7,2],[0,7,2],[0,7,2],[0,7,2],[0,7,2],[0,7,2],[0,8,1],[0,8,1],[0,8,1],[0,8,1],[0,8,1],[0,8,1],[0,8,1],[0,8,1],[1,2,6],[1,2,6],[1,2,6],[1,2,6],[1,2,6],[1,2,6],[1,2,6],[1,3,5],[1,3,5],[1,3,5],[1,3,5],[1,3,5],[1,4,4],[1,4,4],[1,4,4],[1,4,4],[1,4,4],[1,5,3],[1,5,3],[1,5,3],[1,5,3],[1,5,3],[1,6,2],[1,6,2],[1,6,2],[1,6,2],[1,6,2],[1,7,1],[1,7,1],[1,7,1],[1,7,1],[1,7,1],[1,7,1],[1,8,0],[1,8,0],[1,8,0],[1,8,0],[1,8,0],[1,8,0],[1,8,0],[1,8,0],[2,1,6],[2,1,6],[2,1,6],[2,1,6],[2,1,6],[2,1,6],[2,1,6],[2,2,5],[2,2,5],[2,2,5],[2,2,5],[2,2,5],[2,3,4],[2,3,4],[2,3,4],[2,3,4],[2,4,3],[2,4,3],[2,4,3],[2,4,3],[2,5,2],[2,5,2],[2,5,2],[2,5,2],[2,6,1],[2,6,1],[2,6,1],[2,6,1],[2,6,1],[2,7,0],[2,7,0],[2,7,0],[2,7,0],[2,7,0],[2,7,0],[2,7,0],[3,0,6],[3,0,6],[3,0,6],[3,0,6],[3,0,6],[3,0,6],[3,0,6],[3,1,5],[3,1,5],[3,1,5],[3,1,5],[3,1,5],[3,2,4],[3,2,4],[3,2,4],[3,2,4],[3,3,3],[3,3,3],[3,3,3],[3,3,3],[3,4,2],[3,4,2],[3,4,2],[3,4,2],[3,5,1],[3,5,1],[3,5,1],[3,5,1],[3,6,0],[3,6,0],[3,6,0],[3,6,0],[3,6,0],[3,6,0],[4,0,5],[4,0,5],[4,0,5],[4,0,5],[4,0,5],[4,0,5],[4,1,4],[4,1,4],[4,1,4],[4,1,4],[4,1,4],[4,2,3],[4,2,3],[4,2,3],[4,2,3],[4,3,2],[4,3,2],[4,3,2],[4,3,2],[4,4,1],[4,4,1],[4,4,1],[4,4,1],[4,5,0],[4,5,0],[4,5,0],[4,5,0],[4,5,0],[5,0,4],[5,0,4],[5,0,4],[5,0,4],[5,0,4],[5,1,3],[5,1,3],[5,1,3],[5,1,3],[5,1,3],[5,2,2],[5,2,2],[5,2,2],[5,2,2],[5,3,1],[5,3,1],[5,3,1],[5,3,1],[5,4,0],[5,4,0],[5,4,0],[5,4,0],[5,4,0],[6,0,3],[6,0,3],[6,0,3],[6,0,3],[6,0,3],[6,1,2],[6,1,2],[6,1,2],[6,1,2],[6,1,2],[6,2,1],[6,2,1],[6,2,1],[6,2,1],[6,2,1],[6,3,0],[6,3,0],[6,3,0],[6,3,0],[6,3,0],[6,3,0],[7,0,2],[7,0,2],[7,0,2],[7,0,2],[7,0,2],[7,0,2],[7,1,1],[7,1,1],[7,1,1],[7,1,1],[7,1,1],[7,1,1],[7,2,0],[7,2,0],[7,2,0],[7,2,0],[7,2,0],[7,2,0],[7,2,0],[8,0,1],[8,0,1],[8,0,1],[8,0,1],[8,0,1],[8,0,1],[8,0,1],[8,0,1],[8,1,0],[8,1,0],[8,1,0],[8,1,0],[8,1,0],[8,1,0],[8,1,0],[8,1,0]]
def hM : List (List (List Nat)) := [[[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[114,0,342],[114,0,342],[114,0,342],[114,0,342],[114,0,342],[114,0,342],[114,0,342],[114,0,342],[114,0,342],[114,0,342],[114,0,342],[114,0,342],[114,0,342],[114,0,342],[114,0,342],[114,0,342],[114,0,342],[114,0,342],[114,0,342],[114,0,342],[114,0,342],[114,0,342],[114,0,342],[114,0,342],[114,0,342],[114,0,342],[114,0,342],[114,0,342],[114,0,342],[114,0,342],[114,0,342],[114,0,342],[114,0,342],[114,0,342],[148,0,444],[148,0,444],[148,0,444],[148,0,444],[148,0,444],[148,0,444],[148,0,444],[148,0,444],[148,0,444],[148,0,444],[148,0,444],[148,0,444],[148,0,444],[148,0,444],[148,0,444],[148,0,444],[148,0,444],[148,0,444],[148,0,444],[148,0,444],[148,0,444],[148,0,444],[148,0,444],[148,0,444],[148,0,444],[148,0,444],[148,0,444],[148,0,444],[176,0,528],[176,0,528],[176,0,528],[176,0,528],[176,0,528],[176,0,528],[176,0,528],[176,0,528],[176,0,528],[176,0,528],[176,0,528],[176,0,528],[176,0,528],[176,0,528],[176,0,528],[176,0,528],[176,0,528],[176,0,528],[176,0,528],[176,0,528],[176,0,528],[176,0,528],[176,0,528],[199,0,597],[199,0,597],[199,0,597],[199,0,597],[199,0,597],[199,0,597],[199,0,597],[199,0,597],[199,0,597],[199,0,597],[199,0,597],[199,0,597],[199,0,597],[199,0,597],[199,0,597],[199,0,597],[199,0,597],[199,0,597],[199,0,597],[199,0,597],[199,0,597],[220,0,660],[220,0,660],[220,0,660],[220,0,660],[220,0,660],[220,0,660],[220,0,660],[220,0,660],[220,0,660],[220,0,660],[220,0,660],[220,0,660],[220,0,660],[220,0,660],[220,0,660],[220,0,660],[220,0,660],[220,0,660],[220,0,660],[239,0,717],[239,0,717],[239,0,717],[239,0,717],[239,0,717],[239,0,717],[239,0,717],[239,0,717],[239,0,717],[239,0,717],[239,0,717],[239,0,717],[239,0,717],[239,0,717],[239,0,717],[239,0,717]],[[114,0,1134],[114,0,1134],[114,0,1134],[114,0,1134],[114,0,1134],[114,0,1134],[114,0,1134],[148,0,1168],[148,0,1168],[148,0,1168],[148,0,1168],[148,0,1168],[148,0,1168],[176,0,1196],[176,0,1196],[176,0,1196],[176,0,1196],[176,0,1196],[199,0,1219],[199,0,1219],[199,0,1219],[199,0,1219],[199,0,1219],[220,0,1240],[220,0,1240],[220,0,1240],[220,0,1240],[220,0,1240],[220,0,1240],[239,0,1259],[239,0,1259],[239,0,1259],[239,0,1259],[239,0,1259],[239,0,1259],[239,0,1259],[239,0,1259],[78,0,1098],[78,0,1098],[78,0,1098],[78,0,1098],[78,0,1098],[78,0,1098],[78,0,1098],[114,0,1134],[114,0,1134],[114,0,1134],[114,0,1134],[114,0,1134],[148,0,1168],[148,0,1168],[148,0,1168],[148,0,1168],[148,0,1168],[176,0,1196],[176,0,1196],[176,0,1196],[176,0,1196],[176,0,1196],[199,0,1219],[199,0,1219],[199,0,1219],[199,0,1219],[199,0,1219],[220,0,1240],[220,0,1240],[220,0,1240],[220,0,1240],[220,0,1240],[220,0,1240],[239,0,1259],[239,0,1259],[239,0,1259],[239,0,1259],[239,0,1259],[239,0,1259],[239,0,1259],[239,0,1259],[37,0,1057],[37,0,1057],[37,0,1057],[37,0,1057],[37,0,1057],[37,0,1057],[37,0,1057],[78,0,1098],[78,0,1098],[78,0,1098],[78,0,1098],[78,0,1098],[114,0,1134],[114,0,1134],[114,0,1134],[114,0,1134],[148,0,1168],[148,0,1168],[148,0,1168],[148,0,1168],[176,0,1196],[176,0,1196],[176,0,1196],[176,0,1196],[199,0,1219],[199,0,1219],[199,0,1219],[199,0,1219],[199,0,1219],[220,0,1240],[220,0,1240],[220,0,1240],[220,0,1240],[220,0,1240],[220,0,1240],[220,0,1240],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[37,0,1057],[37,0,1057],[37,0,1057],[37,0,1057],[37,0,1057],[78,0,1098],[78,0,1098],[78,0,1098],[78,0,1098],[114,0,1134],[114,0,1134],[114,0,1134],[114,0,1134],[148,0,1168],[148,0,1168],[148,0,1168],[148,0,1168],[176,0,1196],[176,0,1196],[176,0,1196],[176,0,1196],[199,0,1219],[199,0,1219],[199,0,1219],[199,0,1219],[199,0,1219],[199,0,1219],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[37,0,1057],[37,0,1057],[37,0,1057],[37,0,1057],[37,0,1057],[78,0,1098],[78,0,1098],[78,0,1098],[78,0,1098],[114,0,1134],[114,0,1134],[114,0,1134],[114,0,1134],[148,0,1168],[148,0,1168],[148,0,1168],[148,0,1168],[176,0,1196],[176,0,1196],[176,0,1196],[176,0,1196],[176,0,1196],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[37,0,1057],[37,0,1057],[37,0,1057],[37,0,1057],[37,0,1057],[78,0,1098],[78,0,1098],[78,0,1098],[78,0,1098],[114,0,1134],[114,0,1134],[114,0,1134],[114,0,1134],[148,0,1168],[148,0,1168],[148,0,1168],[148,0,1168],[148,0,1168],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[37,0,1057],[37,0,1057],[37,0,1057],[37,0,1057],[37,0,1057],[78,0,1098],[78,0,1098],[78,0,1098],[78,0,1098],[78,0,1098],[114,0,1134],[114,0,1134],[114,0,1134],[114,0,1134],[114,0,1134],[114,0,1134],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[37,0,1057],[37,0,1057],[37,0,1057],[37,0,1057],[37,0,1057],[37,0,1057],[78,0,1098],[78,0,1098],[78,0,1098],[78,0,1098],[78,0,1098],[78,0,1098],[78,0,1098],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[37,0,1057],[37,0,1057],[37,0,1057],[37,0,1057],[37,0,1057],[37,0,1057],[37,0,1057],[37,0,1057]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[7,0,7],[7,0,7],[7,0,7],[7,0,7],[7,0,7],[13,0,13],[13,0,13],[13,0,13],[13,0,13],[13,0,13],[18,0,18],[18,0,18],[18,0,18],[18,0,18],[18,0,18],[23,0,23],[23,0,23],[23,0,23],[23,0,23],[23,0,23],[23,0,23],[29,0,29],[29,0,29],[29,0,29],[29,0,29],[29,0,29],[29,0,29],[29,0,29],[29,0,29],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[7,0,7],[7,0,7],[7,0,7],[7,0,7],[19,0,19],[19,0,19],[19,0,19],[19,0,19],[30,0,30],[30,0,30],[30,0,30],[30,0,30],[40,0,40],[40,0,40],[40,0,40],[40,0,40],[40,0,40],[50,0,50],[50,0,50],[50,0,50],[50,0,50],[50,0,50],[50,0,50],[50,0,50],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[7,0,7],[7,0,7],[7,0,7],[7,0,7],[19,0,19],[19,0,19],[19,0,19],[19,0,19],[35,0,35],[35,0,35],[35,0,35],[35,0,35],[50,0,50],[50,0,50],[50,0,50],[50,0,50],[64,0,64],[64,0,64],[64,0,64],[64,0,64],[64,0,64],[64,0,64],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[7,0,7],[7,0,7],[7,0,7],[7,0,7],[7,0,7],[19,0,19],[19,0,19],[19,0,19],[19,0,19],[35,0,35],[35,0,35],[35,0,35],[35,0,35],[55,0,55],[55,0,55],[55,0,55],[55,0,55],[74,0,74],[74,0,74],[74,0,74],[74,0,74],[74,0,74],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[13,0,13],[13,0,13],[13,0,13],[13,0,13],[13,0,13],[30,0,30],[30,0,30],[30,0,30],[30,0,30],[50,0,50],[50,0,50],[50,0,50],[50,0,50],[74,0,74],[74,0,74],[74,0,74],[74,0,74],[74,0,74],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[18,0,18],[18,0,18],[18,0,18],[18,0,18],[18,0,18],[40,0,40],[40,0,40],[40,0,40],[40,0,40],[40,0,40],[64,0,64],[64,0,64],[64,0,64],[64,0,64],[64,0,64],[64,0,64],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[23,0,23],[23,0,23],[23,0,23],[23,0,23],[23,0,23],[23,0,23],[50,0,50],[50,0,50],[50,0,50],[50,0,50],[50,0,50],[50,0,50],[50,0,50],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[29,0,29],[29,0,29],[29,0,29],[29,0,29],[29,0,29],[29,0,29],[29,0,29],[29,0,29]],[[227,0,1530],[227,0,1530],[227,0,1530],[227,0,1530],[227,0,1530],[227,0,1530],[227,0,1530],[200,0,1530],[200,0,1530],[200,0,1530],[200,0,1530],[200,0,1530],[200,0,1530],[172,0,1530],[172,0,1530],[172,0,1530],[172,0,1530],[172,0,1530],[140,0,1530],[140,0,1530],[140,0,1530],[140,0,1530],[140,0,1530],[102,0,1530],[102,0,1530],[102,0,1530],[102,0,1530],[102,0,1530],[102,0,1530],[52,0,1530],[52,0,1530],[52,0,1530],[52,0,1530],[52,0,1530],[52,0,1530],[52,0,1530],[52,0,1530],[227,0,1530],[227,0,1530],[227,0,1530],[227,0,1530],[227,0,1530],[227,0,1530],[227,0,1530],[200,0,1530],[200,0,1530],[200,0,1530],[200,0,1530],[200,0,1530],[172,0,1530],[172,0,1530],[172,0,1530],[172,0,1530],[172,0,1530],[140,0,1530],[140,0,1530],[140,0,1530],[140,0,1530],[140,0,1530],[102,0,1530],[102,0,1530],[102,0,1530],[102,0,1530],[102,0,1530],[52,0,1530],[52,0,1530],[52,0,1530],[52,0,1530],[52,0,1530],[52,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[227,0,1530],[227,0,1530],[227,0,1530],[227,0,1530],[227,0,1530],[227,0,1530],[227,0,1530],[200,0,1530],[200,0,1530],[200,0,1530],[200,0,1530],[200,0,1530],[172,0,1530],[172,0,1530],[172,0,1530],[172,0,1530],[140,0,1530],[140,0,1530],[140,0,1530],[140,0,1530],[102,0,1530],[102,0,1530],[102,0,1530],[102,0,1530],[52,0,1530],[52,0,1530],[52,0,1530],[52,0,1530],[52,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[227,0,1530],[227,0,1530],[227,0,1530],[227,0,1530],[227,0,1530],[227,0,1530],[227,0,1530],[200,0,1530],[200,0,1530],[200,0,1530],[200,0,1530],[200,0,1530],[172,0,1530],[172,0,1530],[172,0,1530],[172,0,1530],[140,0,1530],[140,0,1530],[140,0,1530],[140,0,1530],[102,0,1530],[102,0,1530],[102,0,1530],[102,0,1530],[52,0,1530],[52,0,1530],[52,0,1530],[52,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[200,0,1530],[200,0,1530],[200,0,1530],[200,0,1530],[200,0,1530],[200,0,1530],[172,0,1530],[172,0,1530],[172,0,1530],[172,0,1530],[172,0,1530],[140,0,1530],[140,0,1530],[140,0,1530],[140,0,1530],[102,0,1530],[102,0,1530],[102,0,1530],[102,0,1530],[52,0,1530],[52,0,1530],[52,0,1530],[52,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[172,0,1530],[172,0,1530],[172,0,1530],[172,0,1530],[172,0,1530],[140,0,1530],[140,0,1530],[140,0,1530],[140,0,1530],[140,0,1530],[102,0,1530],[102,0,1530],[102,0,1530],[102,0,1530],[52,0,1530],[52,0,1530],[52,0,1530],[52,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[140,0,1530],[140,0,1530],[140,0,1530],[140,0,1530],[140,0,1530],[102,0,1530],[102,0,1530],[102,0,1530],[102,0,1530],[102,0,1530],[52,0,1530],[52,0,1530],[52,0,1530],[52,0,1530],[52,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[102,0,1530],[102,0,1530],[102,0,1530],[102,0,1530],[102,0,1530],[102,0,1530],[52,0,1530],[52,0,1530],[52,0,1530],[52,0,1530],[52,0,1530],[52,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[52,0,1530],[52,0,1530],[52,0,1530],[52,0,1530],[52,0,1530],[52,0,1530],[52,0,1530],[52,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[30,0,74],[30,0,74],[30,0,74],[30,0,74],[30,0,74],[30,0,74],[30,0,74],[24,0,74],[24,0,74],[24,0,74],[24,0,74],[24,0,74],[19,0,74],[19,0,74],[19,0,74],[19,0,74],[19,0,74],[14,0,74],[14,0,74],[14,0,74],[14,0,74],[14,0,74],[8,0,74],[8,0,74],[8,0,74],[8,0,74],[8,0,74],[0,0,74],[0,0,74],[0,0,74],[0,0,74],[0,0,74],[0,0,74],[0,0,74],[0,0,74],[0,0,74],[0,0,74],[0,0,74],[0,0,74],[0,0,74],[0,0,74],[64,0,156],[64,0,156],[64,0,156],[64,0,156],[64,0,156],[64,0,156],[64,0,156],[53,0,156],[53,0,156],[53,0,156],[53,0,156],[53,0,156],[43,0,156],[43,0,156],[43,0,156],[43,0,156],[33,0,156],[33,0,156],[33,0,156],[33,0,156],[22,0,156],[22,0,156],[22,0,156],[22,0,156],[8,0,156],[8,0,156],[8,0,156],[8,0,156],[8,0,156],[0,0,156],[0,0,156],[0,0,156],[0,0,156],[0,0,156],[0,0,156],[0,0,156],[93,0,228],[93,0,228],[93,0,228],[93,0,228],[93,0,228],[93,0,228],[93,0,228],[77,0,228],[77,0,228],[77,0,228],[77,0,228],[77,0,228],[63,0,228],[63,0,228],[63,0,228],[63,0,228],[49,0,228],[49,0,228],[49,0,228],[49,0,228],[34,0,228],[34,0,228],[34,0,228],[34,0,228],[15,0,228],[15,0,228],[15,0,228],[15,0,228],[0,0,228],[0,0,228],[0,0,228],[0,0,228],[0,0,228],[0,0,228],[99,0,296],[99,0,296],[99,0,296],[99,0,296],[99,0,296],[99,0,296],[81,0,296],[81,0,296],[81,0,296],[81,0,296],[81,0,296],[63,0,296],[63,0,296],[63,0,296],[63,0,296],[44,0,296],[44,0,296],[44,0,296],[44,0,296],[21,0,296],[21,0,296],[21,0,296],[21,0,296],[0,0,296],[0,0,296],[0,0,296],[0,0,296],[0,0,296],[98,0,352],[98,0,352],[98,0,352],[98,0,352],[98,0,352],[76,0,352],[76,0,352],[76,0,352],[76,0,352],[76,0,352],[53,0,352],[53,0,352],[53,0,352],[53,0,352],[26,0,352],[26,0,352],[26,0,352],[26,0,352],[0,0,352],[0,0,352],[0,0,352],[0,0,352],[0,0,352],[89,0,398],[89,0,398],[89,0,398],[89,0,398],[89,0,398],[62,0,398],[62,0,398],[62,0,398],[62,0,398],[62,0,398],[31,0,398],[31,0,398],[31,0,398],[31,0,398],[31,0,398],[0,0,398],[0,0,398],[0,0,398],[0,0,398],[0,0,398],[0,0,398],[73,0,440],[73,0,440],[73,0,440],[73,0,440],[73,0,440],[73,0,440],[37,0,440],[37,0,440],[37,0,440],[37,0,440],[37,0,440],[37,0,440],[0,0,440],[0,0,440],[0,0,440],[0,0,440],[0,0,440],[0,0,440],[0,0,440],[44,0,478],[44,0,478],[44,0,478],[44,0,478],[44,0,478],[44,0,478],[44,0,478],[44,0,478],[0,0,478],[0,0,478],[0,0,478],[0,0,478],[0,0,478],[0,0,478],[0,0,478],[0,0,478]],[[93,0,1020],[93,0,1020],[93,0,1020],[93,0,1020],[93,0,1020],[93,0,1020],[93,0,1020],[99,0,1020],[99,0,1020],[99,0,1020],[99,0,1020],[99,0,1020],[99,0,1020],[98,0,1020],[98,0,1020],[98,0,1020],[98,0,1020],[98,0,1020],[89,0,1020],[89,0,1020],[89,0,1020],[89,0,1020],[89,0,1020],[73,0,1020],[73,0,1020],[73,0,1020],[73,0,1020],[73,0,1020],[73,0,1020],[44,0,1020],[44,0,1020],[44,0,1020],[44,0,1020],[44,0,1020],[44,0,1020],[44,0,1020],[44,0,1020],[64,0,1020],[64,0,1020],[64,0,1020],[64,0,1020],[64,0,1020],[64,0,1020],[64,0,1020],[77,0,1020],[77,0,1020],[77,0,1020],[77,0,1020],[77,0,1020],[81,0,1020],[81,0,1020],[81,0,1020],[81,0,1020],[81,0,1020],[76,0,1020],[76,0,1020],[76,0,1020],[76,0,1020],[76,0,1020],[62,0,1020],[62,0,1020],[62,0,1020],[62,0,1020],[62,0,1020],[37,0,1020],[37,0,1020],[37,0,1020],[37,0,1020],[37,0,1020],[37,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[30,0,1020],[30,0,1020],[30,0,1020],[30,0,1020],[30,0,1020],[30,0,1020],[30,0,1020],[53,0,1020],[53,0,1020],[53,0,1020],[53,0,1020],[53,0,1020],[63,0,1020],[63,0,1020],[63,0,1020],[63,0,1020],[63,0,1020],[63,0,1020],[63,0,1020],[63,0,1020],[53,0,1020],[53,0,1020],[53,0,1020],[53,0,1020],[31,0,1020],[31,0,1020],[31,0,1020],[31,0,1020],[31,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[24,0,1020],[24,0,1020],[24,0,1020],[24,0,1020],[24,0,1020],[43,0,1020],[43,0,1020],[43,0,1020],[43,0,1020],[49,0,1020],[49,0,1020],[49,0,1020],[49,0,1020],[44,0,1020],[44,0,1020],[44,0,1020],[44,0,1020],[26,0,1020],[26,0,1020],[26,0,1020],[26,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[19,0,1020],[19,0,1020],[19,0,1020],[19,0,1020],[19,0,1020],[33,0,1020],[33,0,1020],[33,0,1020],[33,0,1020],[34,0,1020],[34,0,1020],[34,0,1020],[34,0,1020],[21,0,1020],[21,0,1020],[21,0,1020],[21,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[14,0,1020],[14,0,1020],[14,0,1020],[14,0,1020],[14,0,1020],[22,0,1020],[22,0,1020],[22,0,1020],[22,0,1020],[15,0,1020],[15,0,1020],[15,0,1020],[15,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[8,0,1020],[8,0,1020],[8,0,1020],[8,0,1020],[8,0,1020],[8,0,1020],[8,0,1020],[8,0,1020],[8,0,1020],[8,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0]]]
abbrev t1 := ShrincsGolfCandidate.S2795.Mean.t1
abbrev t0 := ShrincsGolfCandidate.S2795.Mean.t0
abbrev w1 := ShrincsGolfCandidate.S2795.Mean.w1
abbrev w0 := ShrincsGolfCandidate.S2795.Mean.w0
abbrev wL := ShrincsGolfCandidate.S2795.Mean.wL
abbrev h1 := ShrincsGolfCandidate.S2795.Mean.h1
abbrev h0 := ShrincsGolfCandidate.S2795.Mean.h0
abbrev l14 := ShrincsGolfCandidate.S2795.Mean.l14
end ShrincsGolfCandidate.CodeW.Mean

end

