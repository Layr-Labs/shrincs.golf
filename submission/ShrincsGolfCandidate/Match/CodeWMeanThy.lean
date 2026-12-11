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
  sumN 255 fun i => sumN 8 fun m => cond (Nat.beq (Nat.mod (pc m) 2) g) (fn (gl wl m i) fun n => Nat.pow n a) 0
noncomputable def okL (E : Nat) (wl : List (List Nat)) (l : List Nat) : Bool :=
  all 8 fun a => Nat.ble (Nat.mul (lS wl 0 a) (Nat.pow 2 E)) (Nat.add (Nat.mul (nth 0 l a) (Nat.mul 255 (Nat.pow 1020 a))) (Nat.mul (lS wl 1 a) (Nat.pow 2 E)))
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
      simp only [h1, h2, this, Nat.beq_refl, cond_true, cond_false, false_and, if_false]; push_cast; rfl
    · have : Nat.beq x 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h1
      simp only [h1, this, cond_false, and_false, if_false]; push_cast; rfl
    · have : Nat.beq x 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h1
      simp only [h1, this, cond_false, and_false, if_false]; push_cast; rfl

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

theorem gl_eq {mr : ℕ} {wl : List (List ℕ)} (h : Par 14 2 mr 255 wl) {m : ℕ} (hm : m < 8) (w : ℕ) : gL w (bs 3 m) = gl wl m w := by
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

theorem last_ok {E mr : ℕ} {wl : List (List ℕ)} {l : List ℕ} (h : Par 14 2 mr 255 wl) (ok : okL E wl l = true) (a : ℕ) (ha : a < 8) : lastV a ≤ (nth 0 l a : ℕ) / 2 ^ E := by
  have o := Nat.le_of_ble_eq_true (all_eq.mp ok a ha)
  change lS wl 0 a * 2 ^ E ≤ nth 0 l a * (255 * 1020 ^ a) + lS wl 1 a * 2 ^ E at o
  have e0 : ∀ g, lS wl g a = ∑ i ∈ range 255, ∑ m ∈ range 8, cond (Nat.beq (pc m % 2) g) (gl wl m i ^ a) 0 := fun g => by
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
  have e3 : tot 14 = 1020 := by rw [tot, h.hL, h.hN]; norm_num
  have o' : (lS wl 0 a : ℚ) * 2 ^ E ≤ nth 0 l a * (255 * 1020 ^ a) + lS wl 1 a * 2 ^ E := by exact_mod_cast o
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
def tM_1 : List (List (List Nat)) := [[[0,0]],[[27900760667260,3123171021865]]]
def tM_2 : List (List (List Nat)) := [[[0,0,0]],[[44168358585979,9317568433214,390396377734]],[[137100684012946,77266670947656,4175424346668]]]
def tM_3 : List (List (List Nat)) := [[[0,0,0,0]],[[55061208868740,19548598106807,1893442722878,48799547217]],[[161453785565346,93206443835299,13771171749778,521928043334]],[[216273734706615,161345807270949,23531215938225,911955899513]]]
def tM_4 : List (List (List Nat)) := [[[0,0,0,0,0]],[[68084486577819,31514767883374,5260332481335,327773673951,6099943403]],[[174474451222512,114987171612045,25235857067056,2235501203888,65241005417]],[[230568079803239,179073545080536,41974788147719,3787763251424,113994487440]],[[261465822613945,231547845210100,52670338256940,4854032960589,148178536066]]]
def tM_5 : List (List (List Nat)) := [[[0,0,0,0,0,0]],[[82847337205637,46949529601927,10595395610243,1142550469608,52358375943,762492926]],[[182168204819102,138038255535952,39566326748985,5362169118829,343700742382,8155125678]],[[234443413162119,200398556569500,61635177835964,8762951939340,579265563822,14249310930]],[[264428774176604,246784951856269,76941466439920,10985347776921,741298995740,18522317009]],[[282514306126343,285963630104715,86795094448449,12464690371719,854063971357,21549135728]]]
def tM_6 : List (List (List Nat)) := [[[0,0,0,0,0,0,0]],[[97523708889872,66424459822003,18705254973420,2773354010342,220059196718,7968130331,95311616]],[[186194038208853,161134468039267,56593070779969,10264473735593,1009926455159,50995479285,1019390710]],[[232371962636152,221249603512629,83097651077227,15878906865613,1633667312654,85632590152,1781163867]],[[259341560005215,263338429984295,101346644628563,19617167722720,2046097950167,109480483926,2315289627]],[[276181843813092,296659246317964,114130023790317,22050566341667,2324182931575,126108731035,2693641966]],[[286995090659374,325625345619514,122706929747370,23719221659062,2516416873238,138092838166,2970276784]]]
def tM_7 : List (List (List Nat)) := [[[0,0,0,0,0,0,0,0]],[[110378524383349,89211153086167,30401000208931,5684695486560,626125112854,39239232384,1173932959,11913952]],[[186959922457366,183388043956230,76075336016787,17209895935428,2281813585182,176659526574,7378545722,127423839]],[[226320789773936,240011352443781,105968687583918,25250346819416,3507366376864,283843878190,12357123104,222645484]],[[249493128212557,278139427568204,126127608762716,30579503783912,4314044478131,355220308678,15787324173,289411204]],[[264234542119297,307022324117201,140469982780544,34135367001721,4844951408232,403724919420,18182433207,336705246]],[[273966227984955,331009578404690,150847443110233,36538121313427,5209364614971,437635298030,19911398603,371284598]],[[280483583538118,352282748232043,158091499280023,38255974654266,5467539242027,462003110374,21200058733,397392691]]]
def tM_8 : List (List (List Nat)) := [[[0,2705829396480,0,0,0,0,0,0,0]],[[120224435119242,113716745742873,46059791970907,10468741495512,1464110644011,128143111035,6630981184,168981204,1489244]],[[184662661975684,203802648670372,97611838835707,26406556566634,4396595820869,459651267662,29380006440,1047832067,15927980]],[[217353002670987,255790385217168,129644478311015,36879835430269,6430037913775,702841369408,46978439548,1751271555,27830686]],[[236659046100569,289884404395107,150824388972570,43734888837913,7754909685379,862487735976,58752531717,2236198482,36176401]],[[249073524875954,314949929174508,165863796794985,48367988781594,8628029367295,968484916503,66795868247,2575159380,42088156]],[[257404897361070,335082678834113,176999234811501,51566788706505,9220417330826,1041610920689,72460679293,2820149055,46410575]],[[263109024610004,352358205996197,185301087850832,53822704258967,9640883731174,1093625231101,76568348174,3003007900,49674087]]]
def tM_9 : List (List (List Nat)) := [[[0,10654203248640,1522029035520,0,0,0,0,0,0,0]],[[126510658602801,138031711840040,65426141325158,17696568155539,3017631149188,336938830068,24452387887,1077082045,23902599,186156]],[[179605061639699,221407364033617,120548921314634,37964265138789,7601955813130,1000980369598,86437063538,4709099715,146668240,1990998]],[[206223227452196,268006903219977,153422427327357,50653742476369,10607470636186,1458817238317,131611395922,7502489511,244737841,3478836]],[[221955480377448,297996373158095,174808284567496,58852200691978,12540752460366,1754925881762,161276783292,9377532484,312372681,4522051]],[[232137673208617,319591243427409,189901365554660,64418694810826,13818993695529,1949840049269,181108104669,10663264784,359689326,5261020]],[[239042720233528,336521201270612,201145946017619,68326293498268,14689414314175,2082690800013,194864354817,11573476845,393921661,5801322]],[[243836751230405,350681716051388,209745382573646,71126921436435,15303423229830,2176877730274,204702879432,12237626277,419501058,6209261]]]
def tM_10 : List (List (List Nat)) := [[[0,24415882444800,6658877030400,634178764800,0,0,0,0,0,0,0]],[[129224324058235,160397992999794,87659431065472,27747716167080,5636214090218,769067308013,71447912125,4427291347,169717650,3335319,23270]],[[172233174333695,235447001218969,144019977478287,51834004040121,12135125935709,1927386926191,209904668870,15446919027,733762729,20294684,248875]],[[193573819767818,276338419198880,176545404730675,66337409305832,16203856000316,2683981030741,304916302494,23438933152,1165701788,33820843,434855]],[[206182314257518,302286880512445,197431788905901,75603230763418,18789963407153,3166103712586,366197084283,28694291295,1456339423,43152569,565257]],[[214375826829315,320696311790211,212078079696524,81900636784280,20502999839571,3482227412027,406634869631,32226335241,1656193203,49685467,657628]],[[219971150932870,334875162188219,222992376077579,86367236160972,21677726188101,3696858138729,434329239635,34688489048,1798215917,54415587,725166]],[[223892463774221,346503726062522,231426173659563,89619397523139,22509123341418,3848252058915,454000995482,36458765659,1902318359,57953266,776158]]]
def tM_11 : List (List (List Nat)) := [[[0,42727794278400,16785919180800,3051985305600,217998950400,0,0,0,0,0,0,0]],[[128719275506093,179489097474436,111544684419648,40698343425384,9675196667883,1573817096673,178993251554,14235677431,769489788,26107033,460352,2909]],[[163078864238112,245486116141770,167066204283348,67777050374549,18189649800982,3386184495332,445551401341,41377157130,2653926941,111804800,2781980,31110]],[[179978877328044,280716132008773,198268440585589,83576161309593,23324383798628,4518072024015,619027171652,59931935364,4015555788,177213740,4631182,54357]],[[189955053753950,302830865449402,218097840626353,93577538887559,26555922541338,5230124917887,729049914216,71893446759,4912399137,221306487,5907320,70658]],[[196454806396233,318349095597188,231924109923540,100372757102951,28698652175738,5695960456445,801044256370,79814307147,5517721753,251692595,6801221,82204]],[[200914995078861,330143951038715,242208587157055,105223357577244,30177870115933,6012377515770,849981271599,85264132709,5941479045,273349006,7448871,90646]],[[204061418411977,339671382932206,250187120857879,108796902649883,31232091903472,6235302335818,884539079186,89147498914,6247586554,289278208,7933613,97020]]]
def tM_12 : List (List (List Nat)) := [[[0,63404994723840,32045845708800,8392959590400,1144494489600,65399685120,0,0,0,0,0,0,0]],[[125547202874743,194503095811319,135745355539804,56301952306612,15424723842970,2936788809228,398424737057,38846528929,2700637350,129435672,3938299,62974,364]],[[152688619250255,251418261639650,188769392040848,85379018943902,25882049130274,5533867466836,854756956969,95995071613,7771782625,441884823,16729133,378391,3889]],[[165940324123931,281298770193981,217931201458535,101914862860046,32000121934182,7097706193604,1138889877660,133068101263,11228223581,666999811,26466181,629345,6795]],[[173754639546992,299895236528790,236308707712803,112305454848513,35820625180787,8071465888023,1316545405383,156533173116,13457775843,815516334,33039516,802571,8833]],[[178854543964802,312836073491258,249061379919850,119360496838566,38355908469883,8707764959251,1432133389249,171900875475,14939523368,916102503,37577356,923970,10276]],[[182366271028475,322573080787622,258524479813661,124417524130347,40116163853406,9140969006103,1510414721991,182375683386,15963356660,986771905,40818954,1011975,11331]],[[184855457679486,330345179677343,265873473608931,128174744818654,41380154320774,9446755550810,1565505418914,189788344853,16695497244,1038026895,43209769,1077884,12128]]]
def tM_13 : List (List (List Nat)) := [[[0,84187107164160,51516558213120,17358166425600,3409639833600,371960709120,17712414720,0,0,0,0,0,0,0]],[[120325956602444,205126353590878,159012890851321,74045978282967,23054721595332,5057817640040,803224633697,93467797742,7975062968,492419607,21196561,584575,8551,46]],[[141568860033154,253413794421833,208353511601614,104098114569214,35229972383450,8520188538241,1513403709318,199716705092,19564532716,1404157495,71713017,2465705,51130,487]],[[151877133576532,278421685700166,235012878762335,120834163670044,42179930083717,10544442915228,1939945217030,265676411147,27062535034,2024117793,108026527,3894686,84974,850]],[[157949254200609,293878283385362,251698197773946,131287960941429,46493831008575,11795114828872,2203666048029,306780424972,31806083988,2424463202,132020684,4860490,108341,1105]],[[161916653403390,304564214922357,263230541993168,138381286052347,49359034078956,12612165923861,2374623329283,333479533169,34919343736,2691434630,148317236,5528171,124724,1285]],[[164655489260472,312541455282989,271767274033667,143480374029854,51358137670683,13170189165288,2490266561459,351565771162,37048404869,2876607777,159801808,6006014,136605,1417]],[[166603742804760,318848865297205,278394845023053,147292162003002,52803768195601,13565511527779,2571565953751,364302759135,38559108610,3009490990,168160026,6359213,145509,1516]]]
def tM_14 : List (List (List Nat)) := [[[0,103239761264640,73663718768640,30051325624320,7594197811200,1193373941760,108488540160,4428103680,0,0,0,0,0,0,0]],[[113652442686834,211432185187514,180319671081585,93247082415583,32589082010888,8123768599598,1486392409447,202487086538,20629144680,1564766985,86894111,3394444,85599,1154,6]],[[130153963437733,251841795587106,225240988499049,123328134563846,46146740001721,12471467124635,2508116337202,380955556647,43879798027,3811831174,245721211,11392391,358831,6870,61]],[[138120728712598,272536076731921,249159788921650,139793954607882,53731961519494,14953394430382,3104200276051,487845791136,58275500499,5262382316,353516585,17131165,566026,11410,107]],[[142808863313741,285254277815841,264044889104209,150029155619920,58418366495291,16478023565860,3469652667100,553639722082,67232452726,6180439725,423219071,20928362,706196,14546,139]],[[145874375643308,294001330789004,274298841990837,156970345993515,61534122320796,17474584478981,3706092596812,596128315232,73052900202,6784557809,469843244,23513452,803213,16744,161]],[[147994629076027,300490282536137,281872017184409,161970577885449,63717367092218,18157643551244,3866109670521,624804279764,77002772835,7199097838,502292094,25339974,872752,18340,178]],[[149506934047827,305581750690284,287746064117355,165725575099459,65306121891587,18643705535290,3978693381420,644940582080,79789076496,7494099132,525655115,26673196,924244,19536,190]]]
def tM_15 : List (List (List Nat)) := [[[0,119337394176000,96787276185600,46039824230400,14086558886400,2847824179200,372929356800,29059430400,1037836800,0,0,0,0,0,0,0]],[[106053896970664,213762000317417,198917854534050,113151604924506,43908454750432,12283944870513,2553469531875,400739802013,47799349431,4330791684,295678608,14917961,533397,12390,155,1]],[[118793527910240,247190886708771,239067941237885,142459452768667,58450910264397,17476738620841,3930370588460,676371077022,89723705831,9168566237,715501473,41865335,1777394,51656,919,8]],[[124918175835414,264151494112363,260187456794137,158274475616664,66454088985046,20384253323535,4715104224806,836757252723,114765884829,12156988014,986019901,60126909,2668672,81388,1525,14]],[[128519035601852,274526195747264,273268072870883,168066022428566,71381002713148,22162830766265,5193281931567,934564372707,130139991889,14015584513,1157387139,71951622,3259147,101519,1944,18]],[[130874864956036,281631296833718,282253830648473,174703463723344,74660329548584,23326687152317,5502465905089,997491876164,140055863006,15225187334,1270463041,79882870,3661936,115465,2238,21]],[[132506627458209,286875346546415,288876707849754,179492598045026,76966914448841,24127416987856,5712060342701,1039887990257,146748520682,16048094489,1348308510,85419387,3947167,125475,2451,23]],[[133672937518885,290964139134266,294007469347777,183101607177874,78654778510917,24699947219623,5859833526380,1069623115234,151450143046,16629867030,1403869706,89417791,4155891,132898,2611,24]]]
def tM : List (List (List (List Nat))) := [tM_0, tM_1, tM_2, tM_3, tM_4, tM_5, tM_6, tM_7, tM_8, tM_9, tM_10, tM_11, tM_12, tM_13, tM_14, tM_15]
def t1_0 : List (List (List Nat)) := [[[0]]]
def t1_1 : List (List (List Nat)) := [[[0,0]],[[4383910536928,479405669677]]]
def t1_2 : List (List (List Nat)) := [[[0,0,0]],[[6304644482677,937505923728,29962854355],[273994408558,29962854355,0]],[[37954813752924,19053541543797,652509088211],[2179510200290,838554104494,0]]]
def t1_3 : List (List (List Nat)) := [[[0,0,0,0]],[[7642447038780,1637786189911,100063589932,1872678398],[788080560335,117188240466,3745356795,0],[17124650535,1872678398,0,0]],[[41380283789393,20297760260698,1793416017906,40781818014],[4911612311425,2144610331425,93191449544,0],[136219387519,52409631531,0,0]],[[76910062917600,48667998159860,4027074190030,86226769727],[9402218370554,5201408584699,247712109512,0],[204329081278,78614447297,0,0]]]
def t1_4 : List (List (List Nat)) := [[[0,0,0,0,0]],[[8745073632456,2457487749299,233202358077,8845816227,117042400],[1432958819772,307084910609,18761923113,351127200,0],[73882552532,10986397544,351127200,0,0],[1070290659,117042400,0,0,0]],[[43110045586617,22064215319099,2948316743729,149749105583,2548863626],[7930834343906,3652971227288,334883788636,8373329223,0],[465690547706,193648394773,9100067568,0,0],[8513711720,3275601971,0,0,0]],[[79087025139393,49514731284503,6679333311084,329112119056,5389173108],[14837174738954,8467196148320,802070754340,20871179953,0],[825710815523,414503410132,20395409801,0,0],[12770567580,4913402957,0,0,0]],[[107257414552928,77069527511133,9777055257852,476355470303,7647553054],[20758530382320,13475441274997,1216125268105,31707658344,0],[1175277296320,650176073088,30964013689,0,0],[17027423440,6551203942,0,0,0]]]
def t1_5 : List (List (List Nat)) := [[[0,0,0,0,0,0]],[[9742748563810,3367154854209,435252084854,26071855071,714853631,7315150],[2186268408114,614371937325,58300589520,2211454057,29260600,0],[179119852472,38385613827,2345240390,43890900,0,0],[6156879378,915533129,29260600,0,0,0],[66893167,7315150,0,0,0,0]],[[43963598000539,24000699656137,4172692169197,324211323346,11713106878,159303977],[11000793439102,5432750960938,732253717536,38190665031,682637054,0],[1002106238826,447067727062,41774116410,1092087300,0,0],[39025332872,15828665240,773479347,0,0,0],[532106983,204725124,0,0,0,0]],[[79096665203415,50973863744479,9180995774960,714516813465,25408256328,336823320],[20180812087454,11947569622203,1681834688246,89618339781,1641272067,0],[1812807428182,972891825232,94906846963,2579161860,0,0],[66486436431,31494923983,1581800798,0,0,0],[798160474,307087685,0,0,0,0]],[[106971826005589,76814244570609,13585772344977,1035682752280,36571002964,477972066],[27942797828740,18465289727687,2548795871460,134123651860,2459700713,0],[2551195124721,1520395862604,144805156440,3916979503,0,0],[93294178301,48087285701,2344701102,0,0,0],[1064213965,409450247,0,0,0,0]],[[128124219992487,101130166165787,16941469474219,1277581315103,44989369350,584859567],[34365073069495,24912059612463,3250992564407,168267106884,3086744774,0],[3243520372238,2105537699219,190019573142,4954321617,0,0],[122424718367,67726674280,3225418093,0,0,0],[1330267457,511812808,0,0,0,0]]]
def t1_6 : List (List (List Nat)) := [[[0,0,0,0,0,0,0]],[[10663338820353,4360029445433,710631453173,58678979276,2555482837,54802735,457197],[3044608926191,1052235891941,136016276517,8147454710,223391760,2285985,0],[341604438768,95995615207,9109467113,345539697,4571969,0,0],[18658317966,3998501441,244295874,4571969,0,0,0],[481006202,71526026,2285985,0,0,0,0],[4180823,457197,0,0,0,0,0]],[[44324618426798,25977702724334,5474824104477,566453429146,31194544163,879180917,9956499],[14041260555399,7486884574556,1302453059680,102243412643,3759916802,52621315,0],[1739806666339,841057693694,113962255703,6037921596,110920273,0,0],[105058063160,45972450131,4346073137,116597916,0,0,0],[3059062907,1222144113,61137780,0,0,0,0],[33256687,12795321,0,0,0,0,0]],[[77879117266777,52581749477508,11613106131326,1222836820085,67580300774,1890437826,21051458],[25199284966266,15681714629603,2871208994463,231485047164,8674047200,123630962,0],[3130631805384,1781391414605,253893472565,13894722414,263777121,0,0],[184805122142,95074097856,9378939563,260060167,0,0,0],[5085371681,2317711552,118055531,0,0,0,0],[49885030,19192981,0,0,0,0,0]],[[104574814334616,77147946134282,17055417053441,1776198382997,97324028617,2710611815,29873255],[34534816630267,23580960983787,4311589284476,344422775689,12864815413,183604549,0],[4360742196124,2726886900576,386272614877,20964608539,398542514,0,0],[259360591208,146127846554,14215051996,391355038,0,0,0],[7070845349,3471160428,172134460,0,0,0,0],[66513373,25590641,0,0,0,0,0]],[[125161518023953,99460379576053,21455945486673,2193909625254,119703737006,3329197822,36553723],[42230777484297,31116595318304,5529429778777,432859015232,16067245164,229475272,0],[5466443538591,3689573141130,505957334939,26821605894,502566650,0,0],[333322833247,202239937755,19042611570,511233732,0,0,0],[9201493905,4815048481,233576932,0,0,0,0],[83141717,31988301,0,0,0,0,0]],[[140807837559576,120168818054656,24775583167834,2506181562399,136243624922,3795700692,41644740],[48476314236392,38393978620996,6498576777212,500684361822,18440622214,264272151,0],[6443451200531,4671011177337,609561105827,31550082541,578764646,0,0],[405440046530,263192212403,23752446643,619290203,0,0,0],[11477317347,6349375714,302382947,0,0,0,0],[99770060,38385961,0,0,0,0,0]]]
def t1_7 : List (List (List Nat)) := [[[0,0,0,0,0,0,0,0]],[[11492149857044,5425745049944,1064146868377,111893120047,6751799973,230557650,4057945,28575],[3998752057633,1635011042038,266486794940,22004617229,958306064,20551026,171449,0],[570864173661,197294229739,25503051847,1527647759,41885955,428623,0,0],[42700554846,11999451901,1138683390,43192463,571497,0,0,0],[1749217310,374859511,22902739,428623,0,0,0,0],[36075466,5364452,171449,0,0,0,0,0],[261302,28575,0,0,0,0,0,0]],[[44355518698894,27943243342899,6852795269494,878604337065,64731556822,2769429478,64143291,622282],[17017083867584,9805695163445,2061508212047,214162135274,11891066114,339196282,3911114,0],[2670565876667,1402124099231,244020793291,19286561633,717430764,10221350,0,0],[219220224249,104481408049,14207582991,760626049,14219887,0,0,0],[9891193210,4272598152,407107024,11108481,0,0,0,0],[229940157,90937291,4620819,0,0,0,0,0],[2078543,799708,0,0,0,0,0,0]],[[75938375671996,54131518719709,13994493460193,1842581484698,137710291889,5928759097,137053727,1315717],[29804573531556,19639615484871,4364514892046,467989013724,26578541057,771986986,9042652,0],[4731964499793,2865107756564,526930161770,43111391020,1650972050,24213006,0,0],[386903591034,213680920401,30578154073,1694649319,32739831,0,0,0],[17029480467,8492503831,842179611,23632232,0,0,0,0],[375958818,166686898,8578032,0,0,0,0,0],[3117815,1199562,0,0,0,0,0,0]],[[100961647961225,77594538815335,20282692140121,2662524029652,198044181098,8498324494,195970997,1867079],[40380758727045,28813158430225,6462533681196,690929245257,39135841481,1137296928,13342363,0],[6517784562251,4286777653088,792936257004,64631506269,2472336342,36384192,0,0],[539164609846,323839721451,46346298866,2554405808,49368597,0,0,0],[23801293566,12871734869,1265292406,35218094,0,0,0,0],[519425285,246054094,12357819,0,0,0,0,0],[4157086,1599416,0,0,0,0,0,0]],[[120406489874572,98319655276214,25461225515600,3296266378819,243404914223,10430674904,240410004,2284608],[49063394235823,37298793082815,8260843131064,869312886802,48823348729,1415782539,16626813,0],[8085133572999,5678781642650,1033339816800,82704704838,3128515928,45752621,0,0],[683115494723,438860839620,61573055605,3326648561,63362524,0,0,0],[30678884728,17736236067,1705632549,46550667,0,0,0,0],[671965182,337323739,16597827,0,0,0,0,0],[5196358,1999269,0,0,0,0,0,0]],[[135420345726011,117006686884115,29585481230288,3770477296067,277102672477,11865935891,273960968,2602797],[56132933655761,45252870922849,9752407256868,1007471218565,56134453714,1623290195,19119806,0],[9446584715044,7048866151239,1244396286696,97482181934,3637928185,52689800,0,0],[817544009002,558509375503,75943856573,4009994123,74878428,0,0,0],[37584016344,23072372484,2156376814,57604572,0,0,0,0],[833578510,440495833,21298057,0,0,0,0,0],[6235629,2399123,0,0,0,0,0,0]],[[146926524137397,134314340594533,32721802131918,4130653047868,302212351104,12942753069,299690405,2849504],[61810717958313,52824584608394,10934903485318,1115252305087,61655663796,1778747004,21036008,0],[10604193739211,8398682823343,1421563670015,109524704149,4033886110,57809533,0,0],[939669966744,681189130029,88894327933,4601053704,84403178,0,0,0],[44345005090,28786648232,2597923852,67734866,0,0,0,0],[1004265268,555570375,26458508,0,0,0,0,0],[7274901,2798977,0,0,0,0,0,0]]]
def t1_8 : List (List (List Nat)) := [[[0,0,0,0,0,0,0,0,0]],[[12211404616818,6543525544207,1499036446744,191156614795,14760955612,700213994,19647694,293170,1786],[5029136768217,2373763459351,465564254915,48953240021,2953912489,100868972,1775351,12502,0],[874727012608,357658665446,58293986394,4813510019,209629452,4495537,37505,0,0],[83251025326,28772075171,3719195062,222781965,6108369,62508,0,0,0],[4670373187,1312440052,124543496,4724176,62508,0,0,0,0],[153056515,32800208,2003990,37505,0,0,0,0,0],[2630503,391158,12502,0,0,0,0,0,0],[16332,1786,0,0,0,0,0,0,0]],[[44113737261234,29862522822132,8302890262184,1262333212919,116009961436,6644858449,232860118,4583611,38893],[19895786813022,12375845692704,3023939781262,388095748192,28707072139,1235788149,28861671,283338,0],[3784260839399,2155004667288,452275104646,47120170114,2631344471,75684099,883279,0,0],[393398098944,204302810461,35566662001,2824698755,105921816,1527578,0,0,0],[24113492571,11376809970,1551009158,83653306,1583023,0,0,0,0],[868104393,371519898,35600782,983082,0,0,0,0,0],[16793056,6593161,338783,0,0,0,0,0,0],[129909,49982,0,0,0,0,0,0,0]],[[73542367802209,55526555294177,16323917227175,2563712245147,240583804075,13977616348,494128263,9747194,82233],[33961469792280,23772612900587,6154475912202,818354568178,62126849993,2732422000,64978047,647398,0],[6568555017491,4241623662128,943145102953,101961888380,5866823369,173443104,2078479,0,0],[687498929973,407227105740,74923614673,6174350853,239130673,3559553,0,0,0],[41852766890,22580882440,3234408405,180500831,3523254,0,0,0,0],[1469922501,715717303,71169846,2013142,0,0,0,0,0],[27130120,11782302,611100,0,0,0,0,0,0],[194864,74973,0,0,0,0,0,0,0]],[[96650242707469,77924294995463,23299419637759,3669640036600,344090572283,19972763816,705772117,13908048,116693],[45439101841010,34099617053486,8967706270148,1195318466212,90745059758,3994991118,95228651,950591,0],[8936066747652,6206906884471,1398551878011,151387637801,8713361683,258216459,3107910,0,0],[948331995369,605644470151,112474171338,9262428120,358776033,5359550,0,0,0],[58237527481,33905040467,4873182750,270954961,5286669,0,0,0,0],[2046210988,1072204983,106012507,2973495,0,0,0,0,0],[37307671,17197542,872328,0,0,0,0,0,0],[259818,99964,0,0,0,0,0,0,0]],[[114644169046670,97270235778924,29063715065165,4537616100449,422666982982,24470907245,864882878,17046572,142788],[54808988321562,43407726820635,11380766178328,1501048448653,113071011539,4961434370,118252034,1181964,0],[10978428167265,8069834650191,1807571692102,193206920424,11015285050,324735379,3898715,0,0],[1187359545323,804555021626,148060304692,12016177478,460203888,6819697,0,0,0],[74194978734,45922106968,6518983890,356684055,6869575,0,0,0,0],[2638039026,1469592282,143041996,3946781,0,0,0,0,0],[48052313,23356685,1162319,0,0,0,0,0,0],[324773,124955,0,0,0,0,0,0,0]],[[128662196138234,114315247838721,33749977677111,5199900456258,481120508226,27808421559,983468047,19418166,162675],[62444319265742,51916269116547,13413580899958,1742072552061,130075588405,5686415042,135468804,1357663,0],[12732499432034,9849620476545,2168305650090,227720540026,12833426605,375515471,4488101,0,0],[1404808939621,1004162657348,181206809000,14427959447,544688594,7973015,0,0,0],[89590327912,58596621699,8145719481,437185619,8280188,0,0,0,0],[3240516764,1907027018,181831862,4931415,0,0,0,0,0],[59364043,30259731,1481074,0,0,0,0,0,0],[389727,149946,0,0,0,0,0,0,0]],[[139564002342577,129724933258727,37489932027239,5701823810278,525038656512,30299763694,1072889006,21238987,178094],[68618638026822,59820189058538,15088723323763,1930263290656,143096220108,6232063518,148443403,1492845,0],[14217141955458,11557668993057,2478041879150,255823397081,14270184928,414372073,4927847,0,0],[1598547640511,1202932205876,211090368269,16497916202,614570488,8888295,0,0,0],[104101219215,71730543103,9695333187,510484572,9508628,0,0,0,0],[3842913994,2378665696,221157020,5887086,0,0,0,0,0],[71242863,37906680,1828593,0,0,0,0,0,0],[454682,174937,0,0,0,0,0,0,0]]]
def t1_9 : List (List (List Nat)) := [[[0,0,0,0,0,0,0,0,0,0]],[[12816998620512,7688024716962,2014808881489,301865193969,28390643078,1728360122,67470458,1605993,20795,112],[6112761168927,3272481851418,749518223372,95578307398,7380477806,350106997,9823847,146585,893,0],[1257614493495,593440864838,116391063729,12238310006,738478123,25217243,443838,3126,0,0],[145787835435,59609777575,9715664399,802251670,34938242,749257,6251,0,0,0],[10406378166,3596509397,464899383,27847746,763547,7814,0,0,0,0],[467037319,131244006,12454350,472418,6251,0,0,0,0,0],[12754710,2733351,167000,3126,0,0,0,0,0,0],[187894,27940,893,0,0,0,0,0,0,0],[1021,112,0,0,0,0,0,0,0,0]],[[43617546200777,31697322371367,9818754616970,1719045710830,188625764582,13508905695,633575697,18822876,322392,2431],[22637353124829,15176429538468,4202827163096,638581697399,58783580560,3378146103,118923953,2354556,20140,0],[5065950662789,3122213310086,760830292352,97718877809,7249333540,313477554,7365227,72914,0,0],[638431857821,360418550834,75544207016,7887387064,442329132,12799631,150679,0,0,0],[49544191299,25521574370,4443985530,354219393,13361774,194413,0,0,0,0],[2421570298,1133867695,154880024,8399818,160382,0,0,0,0,0],[72506095,30814214,2965415,82617,0,0,0,0,0,0],[1200929,468922,24298,0,0,0,0,0,0,0],[8120,3124,0,0,0,0,0,0,0,0]],[[70835029286739,56713852234663,18593511298524,3376351257501,380045274420,27745335510,1320904826,39670501,683034,5140],[37649945396106,28026130611446,8230472194591,1299450831516,123101519505,7246229968,260567800,5254349,45602,0],[8591893282037,5920817047655,1530514386693,204414746866,15644175551,695762406,16787020,170368,0,0],[1097115528474,696596977102,154650738934,16785359780,972704311,29038205,352377,0,0,0],[85488147506,49736637738,9139753336,756081665,29475617,442676,0,0,0,0],[4144461676,2194408647,314206699,17608462,346025,0,0,0,0,0],[121164683,57886915,5764834,164016,0,0,0,0,0,0],[1922676,821667,42880,0,0,0,0,0,0,0],[12179,4686,0,0,0,0,0,0,0,0]],[[91943708272053,78026335030949,26112629104844,4775940472797,538961005147,39404487588,1878796759,56503281,972995,7294],[49713610299494,39364661827304,11791791537634,1874122317220,178038953511,10505755631,378960323,7668498,66706,0],[11534745876178,8482157819325,2232765135934,299850657560,23008278323,1026429522,24872431,253657,0,0],[1495188643435,1015678745756,228983204868,24945833743,1448529609,43388220,529217,0,0,0],[117905003611,73521888601,13663934858,1131700168,44159967,665389,0,0,0,0],[5754875370,3267484174,470382120,26296540,516261,0,0,0,0,0],[168063609,85873535,8520172,240364,0,0,0,0,0,0],[2634454,1188544,60769,0,0,0,0,0,0,0],[16239,6248,0,0,0,0,0,0,0,0]],[[108350834785239,96092713561989,32308593998216,5882773579745,660674963541,48180847904,2296907694,69155614,1191720,8925],[59491147857865,49360671289445,14830821039198,2343058230380,221277914273,13014503832,469169029,9503722,82797,0],[14036265263128,10844593276756,2857355514548,380769534347,29005764971,1288141211,31152759,317543,0,0],[1851479417366,1324957087478,298259025042,32182717533,1852509003,55150757,669901,0,0,0],[148492334041,97793902464,18095753640,1481806093,57238159,855580,0,0,0,0],[7352179643,4417696722,631120232,34828111,676023,0,0,0,0,0],[216491782,117077022,11481568,319319,0,0,0,0,0,0],[3381676,1601915,80455,0,0,0,0,0,0,0],[20299,7810,0,0,0,0,0,0,0,0]],[[121189050169784,111716308381564,37381736236942,6740357678723,751966332018,54690429782,2607292160,78608927,1357111,10168],[67448570745336,58307811195064,17401419806874,2717628357344,254541253743,14907358491,536694782,10879574,95022,0],[16164997336490,13045526745494,3407114009479,448015541941,33785486531,1490714414,35910263,365361,0,0],[2169635026619,1626067632361,362082571485,38493237717,2189665129,64599178,778820,0,0,0],[177191605163,122525854515,22383604923,1804145071,68772194,1015826,0,0,0,0],[8924260702,5641531337,794388273,43145765,825726,0,0,0,0,0],[266143588,151444112,14622371,400781,0,0,0,0,0,0],[4164340,2061780,101939,0,0,0,0,0,0,0],[24358,9372,0,0,0,0,0,0,0,0]],[[131264063483521,125565227132549,41514954798002,7399841177457,820686932308,59561698929,2839614232,85763329,1484208,11131],[73907372561022,66448895312240,19554736146036,3013748493005,280142887196,16343232549,587517573,11920737,104434,0],[17960192779377,15110140514127,3883513695368,503126930063,37583519280,1647894417,39527441,401294,0,0],[2449473656235,1918298994610,419587446345,43893030028,2468800489,72181989,863509,0,0,0],[203605591537,147421922081,26416068743,2093617946,78780643,1149808,0,0,0,0],[10441684173,6920467977,955133785,51015856,962233,0,0,0,0,0],[316348389,188609589,17866012,482230,0,0,0,0,0,0],[4982447,2568139,125221,0,0,0,0,0,0,0],[28418,10934,0,0,0,0,0,0,0,0]]]
def t1_10 : List (List (List Nat)) := [[[0,0,0,0,0,0,0,0,0,0,0]],[[13318386004252,8837465642052,2607285129051,448825570674,49765919084,3699754797,185683564,6154534,127166,1455,7],[7231096493599,4328865919063,1133548683393,169799171608,15969736731,972202569,37952133,903371,11698,63,0],[1721164921641,920571315272,210802000324,26881398956,2075759383,98467593,2762957,41228,252,0,0],[235864649051,111270162158,21823324450,2294683126,138464648,4728234,83220,587,0,0,0],[20501414358,8382624972,1366265307,112816642,4913191,105365,880,0,0,0,0],[1170717544,404607308,52301181,3132872,85899,880,0,0,0,0,0],[43784749,12304126,1167596,44290,587,0,0,0,0,0,0],[1024933,219645,13420,252,0,0,0,0,0,0,0],[13212,1965,63,0,0,0,0,0,0,0,0],[64,7,0,0,0,0,0,0,0,0,0]],[[42878488826686,33404990899745,11388952397599,2249586982026,286086962868,24536476859,1440116951,57226072,1476590,22395,152],[25198103917178,18174854148687,5608339126183,980460902411,107611989378,7719150690,362969220,10819463,186069,1411,0],[6494170070107,4322042623243,1193284959122,181223153537,16703200748,962291659,33992901,675946,5816,0,0],[963296755932,589535062483,143362292926,18423635117,1369832509,59437742,1402828,13975,0,0,0],[90624042904,50820698461,10641453493,1112885332,62615066,1820250,21569,0,0,0,0],[5606046553,2869752885,499786741,39948736,1513835,22175,0,0,0,0,0],[227767500,106022044,14503896,789998,15188,0,0,0,0,0,0],[5836637,2467032,238210,6683,0,0,0,0,0,0,0],[84519,32861,1714,0,0,0,0,0,0,0,0],[508,196,0,0,0,0,0,0,0,0,0]],[[67900014269977,57656480798349,20791722173571,4270585339973,559040002754,49049538534,2933705234,118449521,3095105,47305,322],[40853834064721,32340498709471,10578108824436,1925704242671,218011496505,16049930605,772506319,23524235,412203,3172,0],[10751978102619,7904479635137,2315227063222,366296867124,34874264209,2067782445,75062671,1531943,13499,0,0],[1621944140385,1102809904783,284322545303,38045518418,2924707326,130912844,3185205,32672,0,0,0],[154247081478,96552782588,21384697543,2325397990,135315064,4063426,49691,0,0,0,0],[9565146438,5482475046,1005619628,83362869,3263236,49294,0,0,0,0,0],[385257083,200853628,28732600,1614542,31878,0,0,0,0,0,0],[9650312,4539850,452495,12931,0,0,0,0,0,0,0],[134358,56684,2973,0,0,0,0,0,0,0,0],[762,293,0,0,0,0,0,0,0,0,0]],[[87024027886182,77846449030605,28719849282786,5961312273611,784566090223,69083322900,4145197915,167887422,4398385,67296,456],[53224946390695,44531260789999,14896346470815,2739009613192,311742805183,23044392756,1113820431,34070598,599543,4625,0],[14238448387454,11096330572365,3320346861513,530035240511,50713374719,3019957212,110164999,2260656,20023,0,0],[2181547152545,1576485653322,414419950325,55864372708,4312654397,193866317,4741810,48930,0,0,0],[210334478267,140225065995,31573967796,3451456660,201467341,6073510,74663,0,0,0,0],[13180873898,8057540052,1496345105,124344799,4874648,73854,0,0,0,0,0],[533765087,296862394,42746315,2398271,47290,0,0,0,0,0,0],[13343755,6678900,664108,18821,0,0,0,0,0,0,0],[183574,81391,4189,0,0,0,0,0,0,0,0],[1015,391,0,0,0,0,0,0,0,0,0]],[[101819490515323,94681233649069,35215135597102,7301797774564,958281260263,84225330928,5053097797,204913743,5377883,82377,558],[63165558730515,55071227054345,18552219650849,3403411007698,385899432496,28454106727,1374437953,42082787,741832,5733,0],[17161197329293,13971422386779,4204130658272,668605037724,63656208199,3777429343,137581856,2823131,25022,0,0],[2672530541623,2022636807881,533716280003,71561474982,5490314192,245657843,5991351,61716,0,0,0],[261909232658,183324523391,41342796353,4487589571,259997293,7791477,95343,0,0,0,0],[16661953936,10719314403,1988414279,163792129,6365261,95726,0,0,0,0,0],[682793764,400401419,57401014,3186661,62209,0,0,0,0,0,0],[17167652,9060293,892935,24986,0,0,0,0,0,0,0],[235006,109003,5517,0,0,0,0,0,0,0,0],[1269,489,0,0,0,0,0,0,0,0,0]],[[113410618664935,109016848893668,40538521567522,8350512831826,1089728551539,95491483541,5725731198,232429943,6111115,93787,636],[71231657062981,64338686915268,21640352859895,3938247027547,443447209376,32559647513,1570053551,48077309,848707,6575,0],[19627267263631,16593272742180,4977757151082,784157085881,74036145624,4368225434,158551472,3247670,28774,0,0],[3104462693852,2445987033132,642403701915,85201624961,6473684954,287522525,6973101,71512,0,0,0],[309275277743,225952517805,50630507243,5429822058,311193373,9241429,112166,0,0,0,0],[19997816749,13462270245,2476805879,201408603,7736262,115097,0,0,0,0,0],[831355424,511169851,72544526,3974498,76657,0,0,0,0,0,0],[21102903,11680702,1137312,31420,0,0,0,0,0,0,0],[288652,139521,6957,0,0,0,0,0,0,0,0],[1523,586,0,0,0,0,0,0,0,0,0]],[[122555523836780,121521115042558,44913594922843,9167789034246,1189288382905,103933785704,6228642062,253082575,6667558,102562,696],[77788189369752,72625653600411,24243124827924,4365754651559,488030455609,35688602918,1717786764,52594547,929832,7223,0],[21699331164800,19005076171205,5649462041029,879463630680,82321435505,4829685627,174651054,3569703,31608,0,0],[3480647060074,2847774859313,739980878120,96868976973,7287643235,321294701,7745874,79051,0,0,0],[352135560591,267786715806,59276776901,6268830989,355344713,10456276,125833,0,0,0,0],[23139475135,16249334349,2949168009,236373367,8971842,132003,0,0,0,0,0],[977029974,627626285,87772076,4740291,90279,0,0,0,0,0,0],[25107592,14517300,1392453,37966,0,0,0,0,0,0,0],[344514,172945,8510,0,0,0,0,0,0,0,0],[1777,684,0,0,0,0,0,0,0,0,0]]]
def t1_11 : List (List (List Nat)) := [[[0,0,0,0,0,0,0,0,0,0,0,0]],[[13731146898349,9977703313604,3270427987521,635898605512,81230386886,7135255659,438079401,18690480,538073,9821,101,1],[8373291197754,5538260045807,1631032400189,280564967932,31103699427,2312346749,116052228,3846584,79479,909,5,0],[2266152726250,1353989876508,354292024361,53062241128,4990542729,303813303,11860042,282304,3656,20,0,0],[358982450942,191824397882,43917083401,5600291450,432449872,20514082,575617,8589,53,0,0,0],[36863528215,17385962838,3409894446,358544239,21635102,738787,13004,92,0,0,0,0],[2562676795,1047828122,170783164,14102081,614149,13171,110,0,0,0,0,0],[121949745,42146595,5448040,326341,8948,92,0,0,0,0,0,0],[3909353,1098583,104250,3955,53,0,0,0,0,0,0,0],[80073,17160,1049,20,0,0,0,0,0,0,0,0],[918,137,5,0,0,0,0,0,0,0,0,0],[4,1,0,0,0,0,0,0,0,0,0,0]],[[41913307353575,34943984901299,12996110087391,2853526017604,411767078740,41059520713,2890169130,143761372,4958482,113131,1540,10],[27537617835190,21326707446431,7245458489482,1428524420133,181571039048,15580320061,915672670,36457517,942967,14342,98,0],[8041470847151,5766140418438,1773938237264,309768454521,34006245881,2442332400,115073604,3438981,59327,452,0,0],[1374269133684,909378590541,250474336401,38025165511,3508219942,202508774,7172778,143110,1237,0,0,0],[152195929307,92629861868,22488684909,2891361178,215359139,9369735,221923,2222,0,0,0,0],[11412461653,6366271283,1331986625,139482820,7868137,229562,2734,0,0,0,0,0],[586656936,298813907,52047650,4169582,158578,2336,0,0,0,0,0,0],[20389619,9446393,1293841,70716,1367,0,0,0,0,0,0,0],[456629,192168,18605,525,0,0,0,0,0,0,0,0],[5874,2276,120,0,0,0,0,0,0,0,0,0],[32,13,0,0,0,0,0,0,0,0,0,0]],[[64794452720253,58325290915120,22903340676635,5236192257355,779668558945,79750632204,5736500649,290840831,10202398,236081,3245,21],[43560707071828,36650392783204,13178206063763,2708988426792,355825698010,31389953430,1891186673,77062717,2036826,31578,219,0],[12997074739472,10185244711156,3320916195897,604901644452,68685087653,5080759654,246108698,7555159,133727,1042,0,0],[2263515428447,1646036485585,480584191168,76071752217,7262135105,432435044,15787393,324540,2886,0,0,0],[254439776357,171013080000,43956755307,5885248278,453572029,20382143,498505,5148,0,0,0,0],[19255467479,11907841316,2630388088,286250799,16698707,503341,6187,0,0,0,0,0],[991203355,561007716,102690118,8522179,334499,5074,0,0,0,0,0,0],[34146613,17573086,2510947,141350,2801,0,0,0,0,0,0,0],[748403,347596,34662,994,0,0,0,0,0,0,0,0],[9285,3876,205,0,0,0,0,0,0,0,0,0],[48,19,0,0,0,0,0,0,0,0,0,0]],[[82006413961104,77358129826238,31114421176021,7206598882753,1081396371788,111217400201,8037392190,409332277,14420295,334857,4612,29],[56000810337306,49523819706532,18239549179576,3796949507394,502516175375,44582977996,2700302547,110631496,2939960,45799,318,0],[16976595320709,14022852344718,4680530928642,862609159802,98643543433,7338440748,357502700,11041901,196657,1541,0,0],[3003195293649,2307865908757,688903640639,110184912849,10585298893,633776568,23274551,481553,4310,0,0,0],[342571817308,243849073895,63948436452,8635500478,669030911,30215509,743287,7725,0,0,0,0],[26255817884,17225771249,3870555161,423846087,24820592,751314,9283,0,0,0,0,0],[1364290019,820090065,152071152,12661537,497892,7572,0,0,0,0,0,0],[47206967,25802928,3713777,208870,4132,0,0,0,0,0,0,0],[1032022,507732,50557,1439,0,0,0,0,0,0,0,0],[12656,5532,287,0,0,0,0,0,0,0,0,0],[64,25,0,0,0,0,0,0,0,0,0,0]],[[95234117589255,92989381686152,37791812716017,8767759423346,1314448794128,135071006918,9763272086,497907322,17577968,409089,5642,35],[65900023514848,60458666140355,22484712155625,4683861568109,618806814990,54818449546,3319370688,136135044,3624714,56592,394,0],[20267474015226,17407431640325,5861517963939,1079715353432,123130930456,9139023140,444778492,13741750,245027,1923,0,0],[3640565606589,2915806702213,876929227418,139996456081,13397537676,799556145,29305959,605873,5422,0,0,0],[421815942190,313669539471,82740151643,11135499116,858410395,38603422,946712,9817,0,0,0,0],[32822906622,22548082048,5085482500,554116872,32249280,970940,11942,0,0,0,0,0],[1728633491,1090375536,202425143,16741299,653459,9871,0,0,0,0,0,0],[60414250,34709911,4985038,277945,5450,0,0,0,0,0,0,0],[1325975,685596,67799,1907,0,0,0,0,0,0,0,0],[16166,7368,376,0,0,0,0,0,0,0,0,0],[80,31,0,0,0,0,0,0,0,0,0,0]],[[105585410992822,106125240476798,43253065271248,9995777883024,1492043645555,152896689160,11042276889,563519951,19927487,464741,6423,40],[73897692539704,69926120700986,26056042343685,5400501755194,709628790725,62628261115,3785458518,155223970,4137140,64711,451,0],[23020806096199,20437344002284,6887845701913,1260852773789,142848288034,10550593389,511917066,15791934,281475,2210,0,0],[4193990599573,3480067716911,1046303611603,165793047309,15745049526,933929875,34077618,702209,6268,0,0,0],[493308263156,380971628698,100325885396,13386421845,1023013212,45671142,1113220,11480,0,0,0,0],[38978953134,27878156857,6267526613,676362155,38991045,1164050,14204,0,0,0,0,0],[2082993381,1371191790,253299330,20730472,801009,11985,0,0,0,0,0,0],[73692319,44270159,6313650,348147,6755,0,0,0,0,0,0,0],[1629066,880979,86283,2399,0,0,0,0,0,0,0,0],[19815,9387,472,0,0,0,0,0,0,0,0,0],[96,37,0,0,0,0,0,0,0,0,0,0]],[[113774142085403,117431151599131,47754659681642,10961945239000,1627539408179,166292632290,11998456946,612605346,21695404,507064,7023,44],[80396873945695,78267972055539,29069192044742,5977703100945,780458358673,68605638385,4138510121,169614169,4523903,70889,495,0],[25324944655910,23178080537282,7777287941547,1410883112014,158653682195,11657713426,563756157,17356545,309110,2427,0,0],[4671932417735,4005330167232,1197515166668,187848503106,17688485910,1042550254,37857119,777113,6917,0,0,0],[557137271299,445573162131,116536114724,15378735290,1164263442,51585286,1249206,12806,0,0,0,0],[44668997428,33160946256,7394299934,788608347,45002910,1331800,16115,0,0,0,0,0],[2422318936,1658679470,303482429,24534935,937930,13893,0,0,0,0,0,0],[86853642,54363341,7668750,417703,8016,0,0,0,0,0,0,0],[1938678,1092454,105711,2905,0,0,0,0,0,0,0,0],[23602,11587,575,0,0,0,0,0,0,0,0,0],[112,43,0,0,0,0,0,0,0,0,0,0]]]
def t1_12 : List (List (List Nat)) := [[[0,0,0,0,0,0,0,0,0,0,0,0,0]],[[14069386651431,11101312498805,3998299035002,866054741269,125230326571,12695619524,922369644,48200397,1787678,45477,744,7,1],[9534571239976,6897250440461,2253997894196,437546587654,55854899402,4905488265,301179589,12849705,369926,6752,70,1,0],[2893966234828,1908201002746,561086513965,96457513327,10691896679,794869195,39892954,1322264,27321,313,2,0,0],[520801370433,310568764300,81205227850,12160096926,1143666042,69623882,2717927,64695,838,5,0,0,0],[61769963156,32976471186,7548248710,962550093,74327322,3525858,98935,1477,9,0,0,0,0],[5070065690,2390569891,468860487,49299833,2974827,101584,1788,13,0,0,0,0,0],[293640050,120063639,19568905,1615864,70372,1510,13,0,0,0,0,0,0],[11977208,4139398,535076,32052,879,9,0,0,0,0,0,0,0],[335960,94410,8959,340,5,0,0,0,0,0,0,0,0],[6117,1311,81,2,0,0,0,0,0,0,0,0,0],[64,10,1,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0]],[[40745444863732,36279066324301,14617924640654,3528455546875,568766299269,64547973690,5291488800,315891948,13638632,415719,8504,106,1],[29623538426150,24578928983198,9112168117202,1996816679932,287855880709,28698116947,2021038426,100634192,3475981,79441,1084,7,0],[9676372306951,7457847588464,2526497183271,497393866747,63193175464,5424647466,319149861,12726678,329798,5028,35,0,0],[1874429579583,1337676450608,410529730719,71621308383,7863879115,565344515,26679608,798956,13818,106,0,0,0],[239212916304,157559676667,43313709839,6573592146,606967148,35091854,1245608,24919,217,0,0,0,0],[21116273459,12794544447,3102130922,398987334,29760698,1297630,30822,310,0,0,0,0,0],[1315595675,730751458,152792681,16017296,905425,26495,317,0,0,0,0,0,0],[57834555,29338258,5110741,410176,15646,232,0,0,0,0,0,0,0],[1755976,810403,111109,6090,119,0,0,0,0,0,0,0,0],[34922,14644,1421,41,0,0,0,0,0,0,0,0,0],[405,157,9,0,0,0,0,0,0,0,0,0,0],[2,1,0,0,0,0,0,0,0,0,0,0,0]],[[61564808944437,58698381055180,24909727721390,6262182933828,1043206159726,121693957372,10216503665,623037014,27429670,851104,17680,221,2],[45764712709500,40886190215579,16005560538700,3658323606151,545719494434,56014780450,4049021921,206583775,7303469,170625,2374,15,0],[15274848578115,12745623647809,4567567329303,938548089307,123472622472,10925996682,661140851,27090926,721002,11274,79,0,0],[3018536063046,2344409807747,761781775943,138696594402,15771392338,1169901953,56891310,1755237,31263,246,0,0,0],[391955426480,282326938811,82154297905,12999745499,1242752266,74193663,2718381,56140,503,0,0,0,0],[35067822319,23334422228,5979297744,800435916,61777252,2782945,68296,709,0,0,0,0,0],[2202373040,1347817370,296929449,32317770,1888177,57057,704,0,0,0,0,0,0],[96884561,54246485,9908798,822770,32353,493,0,0,0,0,0,0,0],[2915894,1484185,211806,11938,238,0,0,0,0,0,0,0,0],[56818,26106,2604,75,0,0,0,0,0,0,0,0,0],[636,264,14,0,0,0,0,0,0,0,0,0,0],[3,2,0,0,0,0,0,0,0,0,0,0,0]],[[76969685502113,76550371301418,33287320611228,8493306452552,1428670745883,167848064112,14175847467,869362824,38484059,1200215,25037,314,2],[58073955677909,54269208756723,21775935573017,5050334289144,760559509682,78629055891,5719994532,293673589,10448173,245581,3434,22,0],[19683482424330,17225217396898,6326333213914,1318168145724,174984383649,15593648576,949812009,39182806,1050066,16530,117,0,0],[3950340288350,3225758568087,1073446760281,197966293102,22697409166,1695009847,82974707,2577985,46250,366,0,0,0],[520713717059,395228568614,117618317203,18823019622,1812472022,108880629,4015231,83505,753,0,0,0,0],[47238529421,33185095041,8677790941,1172561443,91035706,4123591,101812,1063,0,0,0,0,0],[3001895716,1942344230,435362276,47712102,2799700,84975,1054,0,0,0,0,0,0],[133180612,78908469,14605575,1217422,47973,732,0,0,0,0,0,0,0],[4022984,2166573,311577,17554,349,0,0,0,0,0,0,0,0],[78164,37897,3777,108,0,0,0,0,0,0,0,0,0],[865,374,20,0,0,0,0,0,0,0,0,0,0],[4,2,0,0,0,0,0,0,0,0,0,0,0]],[[88713840758549,91002732864921,40042615416064,10255954954767,1726541726894,202885944105,17147540205,1053285116,46735062,1461504,30566,384,3],[67766776946139,65450593230977,26566791893633,6180335965703,930808239151,96194766254,6999892382,359841263,12829318,302331,4238,27,0],[23280098665333,21100408716075,7834978588380,1635975616680,217004676756,19317560034,1176271882,48559244,1303356,20558,145,0,0],[4739750663919,4017317764380,1350442476962,249297750730,28533105109,2126827251,104004614,3231159,58006,459,0,0,0],[634150708566,500696162667,150341043873,24052523623,2309599022,138365095,5092866,105803,953,0,0,0,0],[58392506378,42764036566,11265213578,1519518041,117517482,5303649,130568,1360,0,0,0,0,0],[3763292716,2543835040,573239082,62613228,3655754,110438,1364,0,0,0,0,0,0],[168992743,104806813,19453876,1613329,63178,958,0,0,0,0,0,0,0],[5148321,2906511,417780,23369,460,0,0,0,0,0,0,0,0],[100292,50958,5052,143,0,0,0,0,0,0,0,0,0],[1103,496,26,0,0,0,0,0,0,0,0,0,0],[5,2,0,0,0,0,0,0,0,0,0,0,0]],[[97878219377813,103005857285593,45546907586223,11645972779264,1954662846094,229177700964,19353058355,1189324424,52849393,1656156,34716,437,3],[75555509208279,74999473882945,30575114638078,7094318630583,1064313961727,109655296747,7966355335,409418812,14609012,344822,4844,31,0],[26263552747166,24513314933373,9135531188293,1900716684954,250906640904,22246759514,1351140947,55707370,1494856,23591,167,0,0],[5416949691195,4737918092712,1597170381109,293491279877,33397842059,2477202498,120698080,3740377,67035,530,0,0,0],[734895949964,600098290036,180515976416,28717864801,2739235519,163145039,5976346,123666,1110,0,0,0,0],[68650993670,52117339438,13737617398,1840730819,141297242,6333944,155002,1606,0,0,0,0,0],[4487994724,3152064009,709713706,76931756,4455125,133569,1637,0,0,0,0,0,0],[204197956,131873682,24415051,2007601,77932,1172,0,0,0,0,0,0,0],[6286246,3702191,529626,29349,573,0,0,0,0,0,0,0,0],[123127,65274,6421,180,0,0,0,0,0,0,0,0,0],[1350,629,32,0,0,0,0,0,0,0,0,0,0],[6,3,0,0,0,0,0,0,0,0,0,0,0]],[[105133506048397,113220555802615,50083682460234,12746434639377,2129847273068,249010812030,21003394286,1290941290,57429172,1802952,37878,478,3],[81874877035701,83306941383360,33951466159345,7833878217798,1169012755818,119999919390,8700370716,446838720,15950065,376945,5306,34,0],[28749139190918,27555837959506,10258256477210,2120439380731,278174794896,24551542478,1486639727,61184868,1640516,25891,183,0,0],[5997246790912,5397515439062,1815973132728,331223879022,37425737879,2760704098,133960797,4138601,74000,584,0,0,0],[823817520979,693683321535,208058122523,32825187099,3106483096,183835598,6698950,137987,1233,0,0,0,0],[77988441414,61186927749,16063547452,2132826399,162325525,7223843,175633,1808,0,0,0,0,0],[5168758564,3759954741,842142130,90394413,5187325,154262,1876,0,0,0,0,0,0],[238326325,159747678,29379531,2390965,91935,1370,0,0,0,0,0,0,0],[7422770,4544593,644839,35356,683,0,0,0,0,0,0,0,0],[146506,80758,7865,218,0,0,0,0,0,0,0,0,0],[1605,773,39,0,0,0,0,0,0,0,0,0,0],[7,3,0,0,0,0,0,0,0,0,0,0,0]]]
def t1_13 : List (List (List Nat)) := [[[0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[14341231036934,12203799942034,4785923064373,1141690638988,184244325387,21174837048,1777757607,110052634,5003920,164096,3739,56,1,1],[10712191838178,8404814621053,3014198693425,651054724412,93996546925,9523154242,691777233,36150298,1340759,34108,558,6,1,0],[3606753747111,2598204454373,846908252324,164184751971,20948082076,1839558100,112942346,4818640,138722,2532,26,1,0,0],[727403405107,478156278687,140376410092,24117704732,2672974170,198717299,9973239,330566,6831,79,1,0,0,0],[97926763957,58284034107,15228475022,2280018174,214437383,13054478,509612,12131,158,1,0,0,0,0],[9275972634,4947468598,1132237307,144382514,11149099,528879,14841,222,2,0,0,0,0,0],[633924532,298821237,58607561,6162480,371854,12698,224,2,0,0,0,0,0,0],[31461434,12863962,2096669,173129,7540,162,2,0,0,0,0,0,0,0],[1122864,388069,50164,3005,83,1,0,0,0,0,0,0,0,0],[27997,7868,747,29,1,0,0,0,0,0,0,0,0,0],[459,99,7,1,0,0,0,0,0,0,0,0,0,0],[5,1,1,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0]],[[39402663352465,37383930795393,16229116702076,4269609309410,759708386514,96575777627,9026277759,628173442,32562308,1242293,33933,630,8,1],[31433256825407,27874081487214,11198732556878,2697766116093,434323199775,49259874198,4037902401,241149785,10419625,317923,6511,81,1,0],[11365553377223,9391702799699,3472598959786,759753555038,109435371187,10908573998,768529144,38299775,1324438,30310,414,3,0,0],[2463560921160,1891061215065,639114848483,125669562197,15960404448,1370518626,80701503,3222171,83627,1277,9,0,0,0],[356437960429,253365139943,77600086875,13527855357,1485536881,106883869,5050641,151501,2626,21,0,0,0,0],[36259984925,23791646748,6529985635,990790925,91544053,5299486,188440,3779,33,0,0,0,0,0],[2659284109,1605353311,388801444,50021873,3735589,163172,3885,40,0,0,0,0,0,0],[141663624,78409342,16385753,1719254,97356,2856,35,0,0,0,0,0,0,0],[5438901,2749717,479048,38506,1473,22,0,0,0,0,0,0,0,0],[146592,67437,9254,509,10,0,0,0,0,0,0,0,0,0],[2622,1097,107,4,0,0,0,0,0,0,0,0,0,0],[28,11,1,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0]],[[58253061008244,58762400900811,26789910415779,7336387368944,1350061269492,176655264199,16936328462,1206089753,63865578,2485806,69176,1304,15,1],[47468732478109,44977077275356,19028211049254,4779373883761,796802826575,93147254626,7845702213,480555831,21272814,664479,13915,176,2,0],[17534243337720,15557837932529,6070205298563,1386024925371,206882911248,21275189137,1542395951,79001433,2806615,65961,925,6,0,0],[3879064231733,3212770787246,1147385755160,235518162337,31001028147,2747980874,166726270,6855849,183267,2882,21,0,0,0],[571852743496,440625842373,142684303835,25953124153,2952828767,219393602,10695160,331037,5921,47,0,0,0,0],[59118625636,42227597301,12247446545,1936443607,185238640,11076388,406765,8426,76,0,0,0,0,0],[4389448384,2895272549,739663970,98963704,7643739,344878,8483,89,0,0,0,0,0,0],[235498686,142817329,31381540,3414811,199697,6045,75,0,0,0,0,0,0,0],[9043375,5016370,914438,75945,2991,46,0,0,0,0,0,0,0,0],[241651,121840,17366,980,20,0,0,0,0,0,0,0,0,0],[4239,1930,193,6,0,0,0,0,0,0,0,0,0,0],[44,18,1,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0]],[[71972327986598,75423057378900,35228223236768,9803322582732,1824455186791,240780379582,23250431578,1666695292,88821545,3478665,97363,1845,22,1],[59482556284884,58698376865717,25456210047348,6496997469195,1095263615547,129137486242,10957949499,675933371,30132781,947815,19980,254,2,0],[22299122235891,20657671134565,8263791172249,1916504749789,289137817978,29983278265,2190018686,113002269,4044821,95779,1352,9,0,0],[5008217900743,4341169198221,1589162493581,331051471011,44013418557,3932588813,240373205,9959121,268310,4252,31,0,0,0],[749493287607,605751271971,200901332015,37040463757,4252496929,318305535,15629288,487429,8786,70,0,0,0,0],[78610580989,59014716498,17505021226,2800811845,270026166,16254783,601043,12542,114,0,0,0,0,0],[5914086291,4106764033,1070659326,144661849,11244964,510318,12631,133,0,0,0,0,0,0],[320812066,205077649,45847562,5025539,295267,8978,112,0,0,0,0,0,0,0],[12415193,7264170,1341938,111921,4417,68,0,0,0,0,0,0,0,0],[332776,176934,25420,1434,29,0,0,0,0,0,0,0,0,0],[5820,2787,278,8,0,0,0,0,0,0,0,0,0,0],[59,26,2,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0]],[[82338725333308,88725322194120,41969802861144,11743543124524,2190569652589,289462842789,27988941218,2010211563,107402035,4219047,118456,2251,26,1],[68840081823589,69983933368493,30736069233122,7883382383433,1331253135534,157080767510,13341711061,824298870,36832354,1161854,24566,313,2,0],[26134457369387,24990539083395,10121591291495,2357293399798,355989611289,36920922338,2697916188,139369433,4998010,118633,1679,11,0,0],[5949436181133,5333858042977,1975909182018,412989707647,54915408352,4903920713,299690277,12423672,335122,5319,38,0,0,0],[903049421033,756429633379,253678646370,46876353100,5377515977,401980068,19720629,614920,11088,89,0,0,0,0],[96093599476,74919179854,22445880483,3594912581,345966090,20781534,767159,15991,145,0,0,0,0,0],[7332455010,5298508810,1393125496,188151003,14583912,659856,16290,171,0,0,0,0,0,0],[402995915,268594904,60440839,6611918,386934,11719,146,0,0,0,0,0,0,0],[15767374,9635737,1787236,148498,5830,89,0,0,0,0,0,0,0,0],[425727,236723,34034,1909,38,0,0,0,0,0,0,0,0,0],[7458,3733,371,11,0,0,0,0,0,0,0,0,0,0],[75,34,2,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0]],[[90395197890355,99654542562965,47436805309000,13274361126433,2471840516369,326113598432,31511957500,2264184256,121134460,4768057,134187,2556,30,1],[76313156555788,79501743468602,35125775079620,9003761579036,1516715814535,178558492140,15146090486,935593108,41837560,1321727,28003,358,3,0],[29288329002025,28750634705292,11709673486823,2723380974786,409943820154,42388360931,3091055092,159520761,5720321,135865,1925,13,0,0],[6747621419390,6222058929884,2316615997626,483128342242,63982277098,5691899701,346844088,14351041,386681,6134,44,0,0,0],[1037477415043,895634081203,301677296714,55572926740,6344321927,472084126,23073316,717348,12904,103,0,0,0,0],[111900250508,90103255612,27089354781,4321136092,413525857,24707762,907882,18847,170,0,0,0,0,0],[8656549395,6474378732,1706335996,229305534,17661656,794302,19500,203,0,0,0,0,0,0],[482128293,333307383,75075758,8164191,474452,14273,176,0,0,0,0,0,0,0],[19088811,12124881,2247167,185426,7225,109,0,0,0,0,0,0,0,0],[520095,301073,43154,2401,47,0,0,0,0,0,0,0,0,0],[9148,4767,471,14,0,0,0,0,0,0,0,0,0,0],[92,42,3,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0]],[[96769059802432,108863989081310,51935044506790,14490897156671,2688970575083,353868020781,34152430310,2453797622,131392980,5179885,146074,2788,33,1],[82360733978013,87690317593005,38812032485389,9912517804451,1662771725623,195124789696,16519862533,1019704399,45608115,1442235,30605,392,3,0],[31903089644378,32059920258781,13073878535581,3027318898800,453440620063,46701050479,3396432886,175003795,6271104,148950,2111,14,0,0],[7426494765390,7023104225533,2616601519303,542875711513,71487010959,6329759326,384362413,15863027,426647,6759,48,0,0,0],[1154911149769,1024478680937,345065629811,63188709146,7167858525,530484790,25814705,799689,14340,114,0,0,0,0],[126097590622,104544936670,31404216572,4975895321,472853491,28080695,1026411,21205,191,0,0,0,0,0],[9880259769,7624629877,2005768317,267543077,20451107,913562,22289,231,0,0,0,0,0,0],[557399216,398432283,89472678,9650953,556356,16614,203,0,0,0,0,0,0,0],[22338623,14700015,2712364,221868,8572,129,0,0,0,0,0,0,0,0],[614864,369326,52614,2900,57,0,0,0,0,0,0,0,0,0],[10881,5885,576,17,0,0,0,0,0,0,0,0,0,0],[109,52,3,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t1_14 : List (List (List Nat)) := [[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[14547804689045,13279482368271,5628821207545,1464897942543,260773199218,33491800353,3191110692,228493894,12317495,495540,14562,301,5,1,1],[11901289220788,10060858530957,3923847204926,932188961080,150030151228,17217380158,1444634963,89417765,4065685,133328,3038,45,1,1,0],[4406327136518,3439878684651,1229285782004,264940305668,38207380951,3869186816,281034501,14686059,544684,13856,227,3,1,0,0],[985303388126,706858748260,229820308880,44495082009,5674114571,498213652,30588552,1305049,37571,686,8,1,0,0,0],[148548410463,97350156046,28535242063,4899584449,542947879,40364452,2025815,67147,1388,16,1,0,0,0,0],[15958031531,9479669048,2475032597,370502954,34846075,2121353,82812,1972,26,1,0,0,0,0,0],[1257540212,670104841,153323802,19551799,1509774,71619,2010,30,1,0,0,0,0,0,0],[73599831,34684608,6802664,715288,43162,1474,26,1,0,0,0,0,0,0,0],[3195302,1306497,212943,17584,766,17,1,0,0,0,0,0,0,0,0],[101370,35034,4529,272,8,1,0,0,0,0,0,0,0,0,0],[2275,640,61,3,1,0,0,0,0,0,0,0,0,0,0],[34,8,1,1,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[37914177212729,38241514110363,17803413144797,5069843771510,986531935593,138768115893,14552182184,1155875666,69889381,3201857,109449,2709,46,1,1],[32953352497962,31154052790053,13487965286690,3541365559623,629247381629,79920186619,7466253268,519573897,26940159,1028340,28108,522,6,1,0],[13075580528402,11553846204035,4630463850405,1113637826519,179106299086,20303598732,1664214845,99421446,4298509,131265,2691,34,1,0,0],[3138307585620,2584088671156,953291659071,208279709987,29980174796,2988042574,210581583,10501637,363502,8329,114,1,0,0,0],[508175968071,388728130458,131110916763,25753797062,3269819910,280854164,16549593,661465,17190,263,2,0,0,0,0],[58613163205,41523880761,12696118813,2211869751,242920431,17489873,827359,24853,432,4,0,0,0,0,0],[4953742528,3239875535,888042021,134714117,12453766,721731,25701,517,5,0,0,0,0,0,0],[310609601,186928401,45230399,5820691,435118,19035,455,5,0,0,0,0,0,0,0],[14448465,7973293,1665477,174880,9918,292,4,0,0,0,0,0,0,0,0],[492304,248182,43241,3481,134,2,0,0,0,0,0,0,0,0,0],[11929,5473,752,42,1,0,0,0,0,0,0,0,0,0,0],[194,81,8,1,0,0,0,0,0,0,0,0,0,0,0],[2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[54898323257973,58513308834631,28522218907781,8445272385817,1699692783887,246282456107,26522942937,2158535299,133504566,6249053,218040,5502,95,2,1],[48684929080854,48854714789330,22207570157970,6073877653482,1117804703188,146435445970,14069067976,1004932976,53420473,2089175,58473,1110,13,1,0],[19727391756561,18584615733862,7837624398458,1965889491125,327732609627,38351299253,3236468673,198774095,8829754,276986,5831,75,1,0,0],[4833011242097,4261546740308,1657214077606,377856342208,56395167124,5804877961,421574784,21646252,771429,18201,257,2,0,0,0],[798011383996,656533592000,233680039831,47900165677,6304694239,559358556,33993008,1400973,37559,593,5,0,0,0,0],[93693282849,71683377189,23135789065,4202972359,478211879,35562952,1736336,53857,966,8,0,0,0,0,0],[8039329994,5699887223,1647965792,260290368,24903375,1490493,54819,1138,11,0,0,0,0,0,0],[509867126,333719398,85012282,11365617,878146,39661,978,11,0,0,0,0,0,0,0],[23869423,14360542,3147694,342372,20033,608,8,0,0,0,0,0,0,0,0],[813197,447413,81402,6761,267,5,0,0,0,0,0,0,0,0,0],[19540,9771,1391,79,2,0,0,0,0,0,0,0,0,0,0],[312,141,15,1,0,0,0,0,0,0,0,0,0,0,0],[3,2,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[67060483131837,73985155866060,36926645036064,11118714493169,2265742647284,331525297308,35998691332,2951704883,183873516,8667245,304472,7732,135,2,1],[60270525861714,62748621789493,29227484401568,8130147865006,1514881598720,200401393173,19416127637,1397725376,74871060,2950485,83199,1591,19,1,0],[24770385524683,24266480123145,10491238304872,2675840223137,451505609344,53342440735,4539418677,281035385,12584371,397977,8445,108,1,0,0],[6157927642453,5659268479660,2256351565974,522858854195,78938854490,8200075554,600441573,31080509,1116835,26572,378,3,0,0,0],[1031953826788,886809866475,323509562632,67334584197,8957545505,801572054,49101890,2040036,55150,878,7,0,0,0,0],[122944070703,98450621159,32538946738,5994328757,688573773,51611110,2539077,79381,1436,12,0,0,0,0,0],[10696932057,7952178230,2350963072,375898349,36261154,2185560,80954,1693,16,0,0,0,0,0,0],[686980406,472166682,122723566,16574112,1289177,58576,1453,16,0,0,0,0,0,0,0],[32495599,20551927,4582707,502249,29532,900,12,0,0,0,0,0,0,0,0],[1114989,645239,118962,9925,393,6,0,0,0,0,0,0,0,0,0],[26862,14123,2027,115,3,0,0,0,0,0,0,0,0,0,0],[428,203,21,1,0,0,0,0,0,0,0,0,0,0,0],[4,2,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[76164501353486,86172962877850,43575393224780,13209315247108,2701398259013,396163301711,43103389932,3542354884,221282391,10464367,368886,9400,164,2,1],[69195559213514,74005857400790,34929770559711,9778572604648,1827709770909,242226787620,23507050173,1695636287,91062998,3599614,101846,1954,23,1,0],[28776369070698,29012235520832,12709926834544,3260831554330,551603051757,65252554644,5559595146,344755643,15471940,490627,10442,134,1,0,0],[7245293656824,6865378116461,2773123082249,645958675591,97700973844,10155888740,744147597,38563330,1388117,33098,471,4,0,0,0],[1230586374896,1092438068453,403574569900,84364469236,11234212005,1005283302,61584913,2560140,69286,1104,8,0,0,0,0],[148656918806,123211197282,41208840686,7616520690,874986415,65533556,3222138,100725,1822,15,0,0,0,0,0],[13115631167,10111210455,3021705333,484138187,46660061,2807996,103875,2171,20,0,0,0,0,0,0],[853724833,609628911,159936883,21613845,1677894,76057,1882,20,0,0,0,0,0,0,0],[40879753,26909124,6044842,661882,38798,1178,15,0,0,0,0,0,0,0,0],[1416729,854646,158350,13175,519,8,0,0,0,0,0,0,0,0,0],[34348,18847,2710,153,4,0,0,0,0,0,0,0,0,0,0],[547,271,27,1,0,0,0,0,0,0,0,0,0,0,0],[6,3,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[83205144344239,96085354505557,48937794994829,14857184182354,3036653027559,444940207796,48393848448,3979043739,248881996,11792394,416688,10645,186,2,1],[76275859948074,83389705703711,39638556050156,11107788087437,2073730523234,274434003312,26609024695,1919315988,103157515,4083735,115772,2226,26,1,0],[32041738787152,33075085187298,14590211625443,3744740835324,632313327125,74645021465,6350293415,393524754,17663032,560553,11945,154,1,0,0],[8157243785730,7927675430072,3223493439189,750672800902,113255770801,11740633130,858404546,44423000,1597989,38098,543,4,0,0,0],[1402150774896,1279012734339,475440824158,99289270406,13179371759,1175340730,71797564,2978243,80473,1281,10,0,0,0,0],[171541139865,146375705564,49231908556,9083084544,1039391326,77531923,3798532,118387,2136,18,0,0,0,0,0],[15333833489,12194590295,3661866142,585142015,56135271,3362425,123854,2578,24,0,0,0,0,0,0],[1011221913,746404580,196552786,26466749,2043820,92155,2269,24,0,0,0,0,0,0,0],[49024931,33423755,7525988,820301,47801,1442,18,0,0,0,0,0,0,0,0],[1717475,1075106,199315,16490,645,10,0,0,0,0,0,0,0,0,0],[41970,23931,3434,192,4,0,0,0,0,0,0,0,0,0,0],[671,344,35,1,0,0,0,0,0,0,0,0,0,0,0],[7,3,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[88765648314821,104364439479178,53337961436797,16169397337345,3296468996174,482005666313,52366588529,4305118716,269466953,12785090,452601,11587,203,3,1],[81986507974762,91382574691484,43577372144024,12186820464567,2268040697853,299350599694,28975892600,2088569930,112269934,4448121,126276,2432,29,1,0],[34734839730035,36609914176978,16196619044121,4146137429710,697462837579,82067075311,6965564302,431062076,19336678,613708,13086,169,1,0,0],[8927216842728,8873125450231,3617136880879,839603975891,126119071376,13023409706,949369331,49027085,1761109,41951,597,4,0,0,0],[1550594840048,1449101632150,539795376272,112288421087,14830582578,1316673362,80138796,3314609,89350,1420,11,0,0,0,0],[191850658603,168031900687,56601174412,10394781044,1182867619,87788197,4282473,132968,2390,19,0,0,0,0,0],[17354583900,14193832878,4265499642,677995539,64645256,3850459,141120,2923,27,0,0,0,0,0,0],[1158561858,881202053,232012478,31054381,2382225,106756,2613,28,0,0,0,0,0,0,0],[56849258,40017130,8998788,974275,56374,1690,21,0,0,0,0,0,0,0,0],[2013834,1303988,241089,19799,768,12,0,0,0,0,0,0,0,0,0],[49655,29330,4190,232,5,0,0,0,0,0,0,0,0,0,0],[797,424,42,2,0,0,0,0,0,0,0,0,0,0,0],[8,4,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t1_15 : List (List (List Nat)) := [[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[14684684075642,14318707164936,6521687602077,1837455867520,357351834981,50687085294,5402235101,439349442,27413851,1308395,47192,1257,24,1,1,1],[13092042502520,11863140565318,4995401772110,1293027887098,229257096839,29367592023,2794213544,199959516,10777808,433597,12742,263,4,1,1,0],[5292424815601,4449312409269,1727805603026,409223209623,65736480760,7536328478,632086918,39120272,1778737,58331,1329,20,1,1,0,0],[1301074348810,1010712916937,359932225568,77405308617,11150027208,1128631065,81968397,4283434,158866,4042,67,1,1,0,0,0],[217388857965,155320620757,50371482165,9739506954,1241360367,108984237,6691246,285480,8219,150,2,1,0,0,0,0],[26135025746,17075593148,4997392020,857545522,95015879,7063779,354518,11751,243,3,1,0,0,0,0,0],[2333765572,1383693289,361001376,54031681,5081720,309364,12077,288,4,1,0,0,0,0,0,0],[157369892,83779997,19165476,2443975,188722,8953,252,4,1,0,0,0,0,0,0,0],[8052093,3793629,744042,78235,4721,162,3,1,0,0,0,0,0,0,0,0],[310655,127021,20703,1710,75,2,1,0,0,0,0,0,0,0,0,0],[8870,3066,397,24,1,1,0,0,0,0,0,0,0,0,0,0],[181,51,5,1,1,0,0,0,0,0,0,0,0,0,0,0],[3,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[36308592877979,38842997996074,19315084362910,5919875621158,1250320916451,192733859442,22398399876,1998320618,137999578,7377159,302839,9379,213,4,1,1],[34178029744477,34362558260020,15956042362448,4534528019517,881013853424,123790416485,12972314061,1029998117,62272552,2853319,97565,2416,41,1,1,0],[14774005663679,13922848550433,6013820331563,1576362568338,279778898110,35509166614,3316125961,230757195,11967551,457015,12499,233,3,1,0,0],[3892436773315,3428431240509,1370995292112,329247340027,52905848851,5994843566,491350245,29361508,1270116,38813,797,10,1,0,0,0],[698045269480,572962939085,210945861943,46033283789,6622202183,659941273,46521898,2321380,80417,1845,26,1,0,0,0,0],[90115432652,68723987551,23138549503,4541006464,576397898,49519614,2919744,116801,3039,47,1,0,0,0,0,0],[8635188389,6099748999,1862288860,324263496,35615983,2565762,121486,3654,64,1,0,0,0,0,0,0],[623907751,406925074,111409517,16897606,1562847,90655,3233,66,1,0,0,0,0,0,0,0],[34155355,20500864,4956606,638005,47734,2091,50,1,0,0,0,0,0,0,0,0],[1409775,776002,162030,17025,967,29,1,0,0,0,0,0,0,0,0,0],[43174,21712,3784,305,12,1,0,0,0,0,0,0,0,0,0,0],[951,435,60,4,1,0,0,0,0,0,0,0,0,0,0,0],[15,6,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[51536733510417,57956090794931,30085968579157,9574037980598,2090526567694,332030822916,39652953813,3628046504,256545165,14027063,588475,18611,430,7,1,1],[49433981914106,52456479782038,25499354498487,7539174705134,1516714784150,219878068326,23710075212,1933540411,119916195,5632299,197339,5005,87,1,1,0],[21811136329137,21780738060760,9871402757441,2695649709792,495853497124,64984128915,6250694686,447296325,23836113,935067,26270,501,6,1,0,0],[5864858507123,5495906891476,2310509008533,578590773238,96405755603,11285254052,953369393,58651173,2611192,82142,1735,23,1,0,0,0],[1072872786806,940649318229,364617172639,83000119249,12381562516,1274890597,92680529,4766191,170208,4027,57,1,0,0,0,0],[141130976551,115411611465,40945856050,8380250361,1102559668,97856757,5952668,245689,6600,105,1,0,0,0,0,0],[13755460094,10457559812,3364564100,610382876,69429035,5165451,252441,7841,141,2,0,0,0,0,0,0],[1008210204,710108091,204699299,32294238,3089377,184998,6811,142,2,0,0,0,0,0,0,0],[55785871,36263741,9213026,1230646,95090,4298,106,2,0,0,0,0,0,0,0,0],[2316047,1383611,302572,32893,1926,59,1,0,0,0,0,0,0,0,0,0],[70901,38730,7034,585,24,1,0,0,0,0,0,0,0,0,0,0],[1548,769,110,7,1,0,0,0,0,0,0,0,0,0,0,0],[23,11,2,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[62271711764126,72253568067715,38373180261675,12421690475518,2748508049312,441248796500,53181936141,4906336811,349665390,19265325,814326,25941,603,10,1,1],[60487106640503,66365916444277,33034095749424,9938316733292,2026209928568,296924754064,32317007175,2657973709,166204468,7870243,277992,7106,125,2,1,0],[27052013942425,27991801119671,12998798300814,3612020486323,673209576881,89168754055,8656542427,624825413,33580211,1328612,37646,724,9,1,0,0],[7377442795471,7178789039899,3093504751470,788061978812,132989193315,15728152273,1340776951,83199784,3736326,118577,2527,33,1,0,0,0],[1369238149774,1249191339462,496349705236,114871988458,17343520299,1803238094,132239969,6858980,247094,5898,85,1,0,0,0,0],[182753731864,155822336935,56646622434,11775600783,1566543851,140295570,8605599,358176,9705,155,2,0,0,0,0,0],[18067400078,14347864188,4725877978,869606939,99898244,7493330,369088,11558,210,2,0,0,0,0,0,0],[1342135397,989036833,291444652,46554687,4491544,270914,10046,211,2,0,0,0,0,0,0,0],[75157295,51185056,13264414,1790123,139277,6333,158,2,0,0,0,0,0,0,0,0],[3150905,1973976,439047,48100,2830,87,2,0,0,0,0,0,0,0,0,0],[97097,55645,10240,855,34,1,0,0,0,0,0,0,0,0,0,0],[2125,1106,159,9,1,0,0,0,0,0,0,0,0,0,0,0],[31,15,2,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[70230834054572,83369656333519,44862243616653,14633565994640,3252928467298,523879514803,63308520033,5856393233,418643615,23145009,981970,31402,733,12,1,1],[68909724569987,77474800014843,39085502713717,11846879327527,2425701635470,356466163552,38888535994,3206348254,201066712,9552385,338630,8688,153,2,1,0],[31162229560950,33096232346778,15580097695202,4360285479836,815787598420,108308573471,10535194497,762046556,41059734,1629429,46323,894,11,1,0,0],[8600522598196,8604814262100,3759045943711,964005431318,163210213310,19337423244,1650909122,102620903,4618484,146954,3141,41,1,0,0,0],[1616642991439,1519191195536,611845624983,142455992872,21563250018,2244669401,164770274,8556887,308780,7385,106,1,0,0,0,0],[218655397090,192381679905,70861046573,14807019595,1973271143,176813160,10849709,451896,12258,196,2,0,0,0,0,0],[21911404440,17988533010,5999163935,1108498651,127448762,9557898,470668,14740,268,3,0,0,0,0,0,0],[1649701100,1259031586,375256344,60118472,5799332,349456,12947,271,3,0,0,0,0,0,0,0],[93570549,66111755,17303959,2338856,181754,8250,205,3,0,0,0,0,0,0,0,0],[3968051,2583180,579193,63450,3724,114,2,0,0,0,0,0,0,0,0,0],[123401,73591,13618,1134,45,1,0,0,0,0,0,0,0,0,0,0],[2715,1473,212,12,1,0,0,0,0,0,0,0,0,0,0,0],[40,20,2,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[76352344373650,92323234295808,50064806049090,16373390883909,3641274651734,586323282285,70857814565,6558861110,469469176,26004340,1105883,35457,830,14,1,1],[75545213616019,86633782904390,44047113155492,13380975715646,2739729146730,402353474040,43876537272,3618303245,227100021,10805400,383810,9870,174,2,1,0],[34483337386803,37411122894302,17748710461298,4976328213447,930529672501,123397634451,11991820496,867131635,46738323,1856543,52854,1022,13,1,0,0],[9615359838856,9842669502764,4332984573025,1112680271603,188169957289,22256152328,1897291903,117831054,5301607,168734,3609,47,1,0,0,0],[1827631125633,1760158092396,714223749465,166419311451,25146963665,2611689840,191319204,9920660,357645,8549,123,1,0,0,0,0],[250141516536,225957482612,83825198558,17517677899,2328987827,208084534,12735030,529273,14331,229,2,0,0,0,0,0],[25379104143,21430929253,7194632759,1328515350,152283848,11380872,558636,17444,316,3,0,0,0,0,0,0],[1935044217,1521878640,456258917,72985670,7014687,420993,15538,324,3,0,0,0,0,0,0,0],[111126000,81064978,21319966,2874674,222428,10050,248,3,0,0,0,0,0,0,0,0],[4767474,3210302,722280,78854,4605,140,2,0,0,0,0,0,0,0,0,0],[149736,92525,17150,1422,56,1,0,0,0,0,0,0,0,0,0,0],[3318,1867,268,15,1,0,0,0,0,0,0,0,0,0,0,0],[49,25,3,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[81174785436584,99741120991762,54319491907104,17759843247326,3943065814152,633911442843,76537488258,7083651324,507341449,28136499,1198594,38509,903,15,1,1],[80876464250621,94363993689217,48179214766971,14625918200554,2988202098484,437934811292,47689439043,3930352213,246718791,11747734,417809,10763,190,3,1,0],[37207506692887,41126069892959,19590823685715,5486413663461,1023185178138,135334747916,13126628023,948106070,51080485,2029322,57810,1119,14,1,0,0],[10466047890760,10931210755936,4830962975943,1238497829199,208781156164,24617554417,2093451354,129789497,5833295,185548,3968,52,1,0,0,0],[2008534180671,1976845121190,805070314723,187175365126,28178338918,2915958447,212968831,11017433,396464,9463,135,1,0,0,0,0],[277777765042,256864968673,95603080777,19923576040,2637616207,234690091,14312475,593052,16016,255,2,0,0,0,0,0],[28497151264,24677723088,8307521895,1528801494,174407239,12974338,634247,19732,356,3,0,0,0,0,0,0],[2198018776,1776059637,533569709,85005843,8126932,485278,17827,371,4,0,0,0,0,0,0,0],[127712020,95895005,25250133,3388383,260672,11713,288,3,0,0,0,0,0,0,0,0],[5541454,3847947,865782,94003,5456,164,3,0,0,0,0,0,0,0,0,0],[175832,112236,20775,1712,67,2,0,0,0,0,0,0,0,0,0,0],[3927,2285,328,19,1,0,0,0,0,0,0,0,0,0,0,0],[58,31,3,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t1_16 : List (List (List Nat)) := [[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,1277025750,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[14744508597651,15306991437411,7456914950137,2260500521261,476524738166,73923233444,8709196989,792890534,56227740,3107936,133056,4349,106,2,1,1,1],[14268614672265,13803869832051,6240306123022,1746618105290,337875079553,47737098458,5074985560,412173101,25703867,1226620,44243,1178,23,1,1,1,0],[6260999766223,5641107247655,2363947769103,609582587974,107790171757,13784488061,1310369577,93738941,5052098,203249,5973,124,2,1,1,0,0],[1680636124096,1405312253514,543415016843,128316796492,20573365737,2356266605,197545638,12225085,555856,18229,416,7,1,1,0,0,0],[308664831907,238623722856,84685022981,18172584707,2614742572,264550619,19211343,1003930,37235,948,16,1,1,0,0,0,0],[41107987458,29252979438,9463082206,1827321510,232782782,20434545,1254609,53528,1541,29,1,1,0,0,0,0,0],[4105324948,2674204530,781424481,134009964,14846232,1103716,55394,1837,38,1,1,0,0,0,0,0,0],[313435475,185482345,48356317,7236386,680588,41433,1618,39,1,1,0,0,0,0,0,0,0],[18462570,9819948,2245955,286404,22116,1050,30,1,1,0,0,0,0,0,0,0,0],[838980,395170,77505,8150,492,17,1,1,0,0,0,0,0,0,0,0,0],[29124,11909,1941,161,7,1,1,0,0,0,0,0,0,0,0,0,0],[756,262,34,3,1,1,0,0,0,0,0,0,0,0,0,0,0],[15,4,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[34612827091381,39186422323641,20739963092742,6808639470772,1551191065098,259990768383,33156217262,3281528644,254722912,15559356,745472,27725,785,17,1,1,1],[35107461622974,37446562984744,18573466564047,5680629992467,1197781739035,184398823006,21409895538,1908944546,131780064,7043674,289157,8956,203,4,1,1,0],[16429986877287,16470617861818,7631086238589,2165086285292,420148890471,58984897952,6177780025,490368360,29644992,1358495,46464,1151,20,1,1,0,0],[4717108079456,4432217870264,1910341908697,499987841071,88649192568,11244126107,1049736036,73044270,3788944,144745,3961,74,1,1,0,0,0],[928777781520,815665174143,325523028510,78072565638,12535387490,1419865278,116369671,6955457,301012,9204,189,3,1,0,0,0,0],[132805160406,108698133437,39946969477,8708111705,1252072933,124763870,8797147,439183,15225,350,5,1,0,0,0,0,0],[14243853070,10833268608,3641765623,714151346,90628134,7787563,459402,18392,479,8,1,0,0,0,0,0,0],[1166764211,822081231,250665010,43625371,4792062,345388,16367,493,9,1,0,0,0,0,0,0,0],[73593283,47883892,13096861,1986114,183769,10669,381,8,1,0,0,0,0,0,0,0,0],[3574349,2140524,517174,66583,4986,219,6,1,0,0,0,0,0,0,0,0,0],[132578,72817,15200,1598,91,3,1,0,0,0,0,0,0,0,0,0,0],[3687,1851,323,27,1,1,0,0,0,0,0,0,0,0,0,0,0],[75,34,5,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[2,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[48200944992616,57103694670442,31462859493564,10706936707658,2519906850695,435094468314,57033742284,5791882994,460672843,28803667,1411542,53666,1553,34,1,1,1],[49743612568137,55727830582357,28855035973713,9167937626950,2000405117941,317721892914,37969967483,3478580761,246441019,13507802,568415,18043,419,7,1,1,0],[23748036378796,25094998671008,12165325855743,3590894931739,721853964302,104643499656,11290791835,921838075,57269183,2695842,94714,2410,43,1,1,0,0],[6956471540053,6915249974900,3124949384894,851870569231,156569467608,20517485939,1974588275,141452023,7549656,296767,8359,160,2,1,0,0,0],[1397276548703,1302990183189,546120139449,136517664752,22728317859,2660355305,224858707,13847177,617377,19458,412,6,1,0,0,0,0],[203699464723,177669648472,68656408194,15601970868,2325685539,239459386,17416847,896537,32060,760,11,1,0,0,0,0,0],[22248892761,18095087425,6400158919,1307804476,171953689,15262177,928900,38375,1033,17,1,0,0,0,0,0,0],[1852538799,1400368193,449214980,81378064,9251984,688429,33664,1047,19,1,0,0,0,0,0,0,0],[118457707,82939735,23842192,3756925,359289,21520,793,17,1,0,0,0,0,0,0,0,0],[5811523,3754755,951519,126983,9811,444,11,1,0,0,0,0,0,0,0,0,0],[216718,128658,28075,3051,179,6,1,0,0,0,0,0,0,0,0,0,0],[6024,3270,593,50,2,1,0,0,0,0,0,0,0,0,0,0,0],[121,60,9,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[2,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[57636726822823,70251892724724,39560641665151,13694741895009,3267763930884,570725968224,75559538901,7742426522,621038028,39149751,1934082,74116,2161,47,1,1,1],[60185803582937,69506767060711,36818918429397,11905422576873,2634282498299,423277789698,51096638295,4724369947,337641081,18666372,792239,25361,593,10,1,1,0],[29107269008823,31769950337740,15768243674309,4737715496432,965748240291,141616889892,15434034632,1271823058,79721932,3786347,134223,3446,61,1,1,0,0],[8642699315290,8891792542698,4116292538664,1142154460158,212809378836,28201618692,2740930594,198166221,10672827,423385,12035,233,3,1,0,0,0],[1760501705787,1702455132047,731212817696,185990632496,31374853542,3712088430,316753975,19684033,885622,28172,603,8,1,0,0,0,0],[260346531846,235934851569,93427824415,21589244457,3258287182,338887029,24873619,1291776,46613,1115,16,1,0,0,0,0,0],[28844612775,24419021848,8846912088,1836388093,244213797,21878247,1343033,55962,1519,25,1,0,0,0,0,0,0],[2435220568,1919354349,630092693,115789374,13298028,997813,49183,1542,28,1,0,0,0,0,0,0,0],[157746600,115330449,33878281,5405574,521448,31464,1168,25,1,0,0,0,0,0,0,0,0],[7828263,5287706,1366388,184246,14335,653,17,1,0,0,0,0,0,0,0,0,0],[294637,183024,40609,4447,262,8,1,0,0,0,0,0,0,0,0,0,0],[8240,4681,860,72,3,1,0,0,0,0,0,0,0,0,0,0,0],[166,86,13,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[3,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[64565980005907,80345271570240,45834929066596,15998078706168,3838254626147,673009677844,89392619750,9188631119,739486719,46785653,2320375,89284,2613,57,1,1,1],[68059262870224,80361298622364,43142319033985,14065089754555,3128494109175,504539212157,61090453316,5664959925,406140610,22531929,959957,30854,725,12,1,1,0],[33258996253988,37171895520491,18704083604724,5665228096814,1160492392726,170738412792,18657848346,1541542137,96909636,4617735,164285,4234,75,1,1,0,0],[9987071227745,10538162264825,4946881576757,1383309333678,258894165924,34407039785,3351667432,242876273,13114615,521785,14880,289,4,1,0,0,0],[2058908311515,2045439751396,890912629669,228275366907,38658283673,4584459714,391902021,24399595,1100190,35086,752,10,1,0,0,0,0],[308343987752,287560756397,115462435640,26860231050,4066843438,423706795,31139222,1619449,58538,1403,21,1,0,0,0,0,0],[34611071604,30205463701,11092169572,2316028783,308743025,27687730,1700884,70937,1928,31,1,0,0,0,0,0,0],[2960849448,2409853113,801343110,147977598,17020357,1277509,62977,1975,36,1,0,0,0,0,0,0,0],[194294688,146938582,43676764,6994485,675074,40715,1510,32,1,0,0,0,0,0,0,0,0],[9760291,6830555,1783546,241038,18744,852,22,1,0,0,0,0,0,0,0,0,0],[371329,239341,53560,5869,345,11,1,0,0,0,0,0,0,0,0,0,0],[10472,6181,1143,96,4,1,0,0,0,0,0,0,0,0,0,0,0],[211,114,17,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[3,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[69864350673014,88399684712932,50833622432085,17804477861273,4277219283688,750351530931,99711901426,10257915545,826668813,52400782,2604953,100501,2950,64,1,1,1],[74218651255997,89217803357916,48289109070416,15794235914399,3516430517536,567163650707,68678860988,6371636508,457268061,25407910,1084670,34944,823,14,1,1,0],[36584846563073,41684177911335,21149112229322,6424812596271,1316792204163,193670732324,21156523978,1748068783,109957203,5245273,186900,4825,86,1,1,0,0],[11091095739010,11948027542678,5655792431389,1585683323299,296791585906,39412151432,3836124497,277864954,15005234,597347,17051,331,4,1,0,0,0],[2310337668782,2346893695323,1030779871592,264690773607,44805767541,5306601211,453046855,28180360,1270077,40502,869,12,1,0,0,0,0],[349861169805,334171543293,135283852509,31523778771,4768227285,495880028,36377950,1889145,68213,1634,24,1,0,0,0,0,0],[39733367816,35575227648,13167899959,2752311401,366322200,32774467,2008729,83607,2268,37,1,0,0,0,0,0,0],[3440358184,2877817508,964082135,178085551,20438158,1529645,75195,2352,43,1,0,0,0,0,0,0,0],[228523668,177936079,53245115,8522353,820192,49300,1823,39,1,0,0,0,0,0,0,0,0],[11616281,8384659,2201747,297123,23025,1042,26,1,0,0,0,0,0,0,0,0,0],[446775,297520,66865,7309,428,13,1,0,0,0,0,0,0,0,0,0,0],[12715,7766,1439,120,5,1,0,0,0,0,0,0,0,0,0,0,0],[258,144,21,2,1,0,0,0,0,0,0,0,0,0,0,0,0],[4,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[74025530511922,95022362865459,54906103125001,19243626991586,4618956183762,809427701127,107488743866,11057239966,891595244,56580503,2817220,108902,3204,70,2,1,1],[79146599056697,96629498900158,52555326792168,17195813393007,3823665753121,615802398102,74487891364,6907386717,495804209,27569496,1178367,38023,897,15,1,1,0],[39297717736163,45531626260939,23213817092818,7052214987862,1442962695536,211822595203,23104538223,1907310730,119939508,5722862,204057,5274,94,2,1,0,0],[12010015415909,13174225878612,6266423021337,1756269574876,328026924505,43457877298,4221661920,305372813,16477464,655739,18719,364,5,1,0,0,0],[2524052174258,2614602493007,1153806941463,296055380248,49986640840,5903700659,502813455,31217719,1405044,44761,959,13,1,0,0,0,0],[385926591649,376478089940,153105332076,35632421765,5373359269,557006991,40745512,2110926,76070,1819,26,1,0,0,0,0,0],[44283971826,40561018929,15077149544,3145814944,417226323,37191943,2271920,94285,2551,41,1,0,0,0,0,0,0],[3876255222,3322611947,1117308060,205903343,23536304,1754310,85913,2678,49,1,0,0,0,0,0,0,0],[260373812,208110626,62470005,9968815,955109,57151,2104,44,1,0,0,0,0,0,0,0,0],[13384004,9934152,2614544,351521,27106,1221,31,1,0,0,0,0,0,0,0,0,0],[520285,356899,80301,8738,509,16,1,0,0,0,0,0,0,0,0,0,0],[14947,9420,1745,145,6,1,0,0,0,0,0,0,0,0,0,0,0],[305,176,26,2,1,0,0,0,0,0,0,0,0,0,0,0,0],[5,3,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t1_17 : List (List (List Nat)) := [[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,9497879016,678419930,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,678419930,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[14719684863924,16225850519835,8423545776954,2733978638903,620743416719,104479151477,13473832972,1356933843,107783430,6774358,336027,13041,390,9,1,1,1,1],[15409714226276,15867028340896,7666974908995,2306588368684,483043289199,74539349614,8748081877,794469267,56265147,3108331,133056,4349,106,2,1,1,1,0],[7303021962142,7026039759193,3160283115342,880760115454,169806481251,23933730752,2540564330,206169690,12852923,613310,22122,589,12,1,1,1,0,0],[2128368203130,1907122451773,795433652510,204352784624,36038693124,4600972454,436983852,31248953,1684033,67750,1991,42,1,1,1,0,0,0],[426847373330,355053594783,136722695685,32187834994,5151020309,589357641,49391029,3056272,138964,4558,104,2,1,1,0,0,0,0],[62478072663,48072321161,17002186119,3640660042,523239504,52915667,3842269,200786,7447,190,4,1,1,0,0,0,0,0],[6909260675,4897223748,1580251918,304747578,38801750,3405758,209102,8922,257,5,1,1,0,0,0,0,0,0],[589578875,382906805,111715209,19146920,2120891,157674,7914,263,6,1,1,0,0,0,0,0,0,0],[39289133,23206079,6045530,904549,85074,5180,203,5,1,1,0,0,0,0,0,0,0,0],[2053706,1091326,249551,31823,2458,117,4,1,1,0,0,0,0,0,0,0,0,0],[83920,39517,7751,815,50,2,1,1,0,0,0,0,0,0,0,0,0,0],[2648,1083,177,15,1,1,1,0,0,0,0,0,0,0,0,0,0,0],[63,22,3,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[2,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[32851737692030,39275423439318,22056078170522,7723674871708,1888228281502,341890185306,47464207317,5159777663,444624075,30543155,1672637,72613,2469,65,2,1,1,1],[35746493317131,40357048076719,21305982574678,6979196561445,1587136791679,265622418322,33835730445,3345968493,259574007,15849842,759238,28235,800,17,1,1,1,0],[18014673173059,19163256007874,9484732441503,2896087581025,609885114463,93804300390,10883924526,969981138,66942018,3577656,146874,4550,103,2,1,1,0,0],[5601135329309,5599474322677,2588870115228,733368749219,142155523256,19941858104,2087578202,165660500,10014295,458957,15701,389,7,1,1,0,0,0],[1202038661618,1126310592985,484480388159,126623720041,22429758263,2843336050,265376046,18465084,957973,36608,1003,19,1,1,0,0,0,0],[188734079325,165298637279,65847054604,15773694571,2530840226,286567917,23485589,1404016,60785,1860,39,1,1,0,0,0,0,0],[22421678469,18303927231,6715760993,1462586554,210197528,20943441,1477026,73770,2559,59,1,1,0,0,0,0,0,0],[2055638728,1559612694,523558533,102599337,13017622,1118775,66028,2646,69,2,1,0,0,0,0,0,0,0],[146982057,103326095,31470114,5474743,601421,43366,2057,62,2,1,0,0,0,0,0,0,0,0],[8223899,5339648,1459199,221256,20480,1190,43,1,1,0,0,0,0,0,0,0,0,0],[358882,214492,51793,6670,500,22,1,1,0,0,0,0,0,0,0,0,0,0],[12086,6626,1383,146,9,1,1,0,0,0,0,0,0,0,0,0,0,0],[308,155,27,3,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[6,3,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[44919735266299,55975578696054,32637970629546,11827725202692,2984101121941,556339813029,79380522851,8855886048,782241049,55032097,3084371,136973,4762,127,3,1,1,1],[49646901278073,58623757714958,32223524835823,10948143180823,2574263162316,444332291833,58257718613,5920596147,471497150,29531494,1450410,55292,1605,35,1,1,1,0],[25506915430411,28472295294020,14705236769539,4664447522278,1016801525593,161443057924,19297379267,1769116469,125475896,6888332,290445,9242,215,4,1,1,0,0],[8087927980459,8513015206189,4115677049286,1212701932990,243535659467,35290442688,3808297844,311118491,19348251,912092,32104,819,15,1,1,0,0,0],[1770386153482,1752435342906,789663233194,214875266637,39452733723,5168020444,497429983,35654349,1904797,74974,2116,41,1,1,0,0,0,0],[283468421202,263147842844,109971341708,27440952896,4564071647,534037339,45144500,2781620,124132,3917,84,2,1,0,0,0,0,0],[34320220177,29792310579,11478850965,2604028898,387819824,39919887,2904073,149571,5354,127,2,1,0,0,0,0,0,0],[3202805760,2591913653,914108147,186488671,24501288,2174275,132364,5472,148,3,1,0,0,0,0,0,0,0],[232660631,174965723,55970621,10124929,1150419,85595,4187,131,3,1,0,0,0,0,0,0,0,0],[13189771,9185813,2633743,414510,39625,2374,88,2,1,0,0,0,0,0,0,0,0,0],[581104,373388,94401,12587,973,44,2,1,0,0,0,0,0,0,0,0,0,0],[19667,11610,2529,275,17,1,1,0,0,0,0,0,0,0,0,0,0,0],[501,271,49,5,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[10,5,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[53180253451301,68008995318252,40484941032787,14920926230652,3817639095954,720301347554,103861797817,11698410225,1042639475,73989463,4182284,187297,6566,177,4,1,1,1],[59422959858218,72139352767183,40524966027842,14011019242412,3342095434311,583937361320,77386495761,7941911584,638347046,40343656,1999210,76894,2251,49,1,1,1,0],[30908157088167,35535816318484,18773278532618,6061682266685,1340596361870,215458663445,26030863626,2409991369,172544341,9560375,406864,13067,307,5,1,1,0,0],[9928672380453,10783814190700,5336624398261,1600911034658,326134066224,47829231224,5216120533,430315142,27015341,1285593,45683,1177,21,1,1,0,0,0],[2202942062838,2254350825078,1040363897083,288189757420,53659624585,7111157908,691518747,50044941,2698969,107252,3056,60,1,1,0,0,0,0],[357680452429,343900894149,147228842710,37385262841,6302107855,745613504,63653522,3959001,178335,5682,122,2,1,0,0,0,0,0],[43921103994,39558745478,15613187294,3601851921,543232591,56499033,4148659,215618,7789,187,3,1,0,0,0,0,0,0],[4156560208,3495973191,1262415921,261630847,34772499,3115153,191304,7977,217,4,1,0,0,0,0,0,0,0],[306047806,239569259,78395922,14385982,1651389,123918,6111,192,4,1,0,0,0,0,0,0,0,0],[17568955,12753338,3735048,595240,57401,3464,129,3,1,0,0,0,0,0,0,0,0,0],[782598,524711,135222,18217,1418,65,2,1,0,0,0,0,0,0,0,0,0,0],[26720,16472,3647,399,24,1,1,0,0,0,0,0,0,0,0,0,0,0],[684,386,71,6,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[13,7,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[59189497423327,77133717785753,46500411411666,17286217870497,4449817081825,843444982493,122084490801,13799887933,1234371215,87929876,4990544,224453,7903,214,5,1,1,1],[66720042723080,82648402211363,47041999346925,16406312579885,3936933380295,690915101245,91897953622,9463220664,763266971,48417873,2408922,93044,2736,60,1,1,1,0],[35043892927386,41169587457338,22046392928454,7180556989467,1597225685367,257768585087,31247618134,2902087155,208453865,11590839,495163,15967,377,7,1,1,0,0],[11376798257036,12644908349714,6345262430431,1919819389682,393237411761,57888531624,6332269459,523879986,32987654,1574939,56164,1452,26,1,1,0,0,0],[2553000895652,2677663542439,1253325843714,350068525494,65509047025,8710430136,849253257,61612529,3331647,132783,3795,74,1,1,0,0,0,0],[419517219072,414066069416,179809677965,46018658263,7792183028,924486214,79092999,4929438,222553,7109,153,2,1,0,0,0,0,0],[52162487678,48308056606,19337812680,4493597791,680298705,70909012,5215193,271485,9825,236,4,1,0,0,0,0,0,0],[5000147580,4331361318,1585790644,330778829,44094321,3956196,243210,10153,277,5,1,0,0,0,0,0,0,0],[372916954,301141560,99847927,18422684,2119175,159144,7851,247,5,1,0,0,0,0,0,0,0,0],[21676565,16258270,4819695,771360,74466,4494,167,4,1,0,0,0,0,0,0,0,0,0],[976874,677765,176552,23852,1856,85,3,1,0,0,0,0,0,0,0,0,0,0],[33693,21523,4807,527,31,1,1,0,0,0,0,0,0,0,0,0,0,0],[870,509,94,8,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[17,9,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[63756782222808,84349960424383,51261486427516,19134413312904,4935556852976,936545823592,135680593595,15353295666,1375344356,98160641,5584241,251824,8892,241,5,1,1,1],[72388886483582,91138555006011,52307175910835,18315545990491,4402846556516,773294884412,102914271529,10605859746,856437953,54417262,2712990,105040,3097,68,2,1,1,0],[38329269138107,45822859062062,24748724792668,8091639768097,1802507073080,291026510605,35286931763,3278623282,235694847,13122269,561529,18144,429,7,1,1,0,0],[12554325482935,14218497570997,7197482705300,2185540688819,448157380894,65976772053,7215779484,596994904,37607498,1797022,64161,1661,30,1,1,0,0,0],[2844596142713,3044444324244,1437686882496,402897048293,75447001638,10028109939,977149935,70864000,3831829,152771,4369,85,2,1,0,0,0,0],[472314874124,476418711123,208734994859,53578742537,9074361767,1075718818,91937156,5725195,258349,8250,178,3,1,0,0,0,0,0],[59377983298,56287378932,22731136177,5295122624,801409423,83423704,6126572,318516,11515,277,4,1,0,0,0,0,0,0],[5757629004,5113533661,1888215539,394596949,52556168,4706924,288803,12035,327,6,1,0,0,0,0,0,0,0],[434492135,360331909,120441304,22247918,2555418,191463,9423,296,6,1,0,0,0,0,0,0,0,0],[25553702,19716477,5887945,942626,90807,5465,203,5,1,0,0,0,0,0,0,0,0,0],[1164660,832625,218267,29469,2287,104,3,1,0,0,0,0,0,0,0,0,0,0],[40583,26755,6006,657,39,2,1,0,0,0,0,0,0,0,0,0,0,0],[1056,639,119,10,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[20,11,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[67331423559859,90241245220581,55124505088822,20605378757646,5314074036238,1007778965679,145941520236,16515239403,1480291766,105765649,6026013,272253,9634,262,6,1,1,1],[76904430255030,98187392851934,56650240501069,19860285342192,4771906509283,837344061645,111356325720,11472663275,926666688,58923837,2941144,114049,3369,74,2,1,1,0],[40994127463952,49754862886976,27017160010363,8841971186580,1968062000163,317352340256,38436980862,3569019627,256538663,14287766,611866,19792,469,8,1,1,0,0],[13527668128643,15573159130080,7926313039623,2408577262794,493319238113,72506398940,7918332494,654448795,41204431,1968684,70308,1821,33,1,1,0,0,0],[3090401610724,3366428777617,1598479327287,448140684849,83790389740,11114610470,1081025169,78285080,4228906,168497,4817,94,2,1,0,0,0,0],[517734093707,532285885415,234485679609,60191392511,10174547475,1203238990,102606477,6377784,287372,9166,197,3,1,0,0,0,0,0],[65716477432,63590349059,25817122128,6011726078,907714082,94225189,6901684,357994,12916,310,5,1,0,0,0,0,0,0],[6437513399,5845316068,2169355909,452953745,60158897,5370624,328532,13652,370,6,1,0,0,0,0,0,0,0],[490985743,416971231,140018777,25826894,2956775,220742,10827,338,7,1,0,0,0,0,0,0,0,0],[29190505,23102054,6926619,1106591,106203,6366,235,5,1,0,0,0,0,0,0,0,0,0],[1344716,987717,259737,34970,2702,122,4,1,0,0,0,0,0,0,0,0,0,0],[47332,32112,7222,788,46,2,1,0,0,0,0,0,0,0,0,0,0,0],[1243,774,144,12,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[24,14,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t1_18 : List (List (List Nat)) := [[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,38288324782,5342556947,254407474,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,5342556947,381611211,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,254407474,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[14604541441927,17054698646972,9406945984822,3256065191634,792178474041,143726861914,20126115005,2220188926,195194092,13748224,775752,34895,1239,35,1,1,1,1,1],[16490308077306,18027034068178,9278516067562,2986338611113,672847966221,112504311066,14432943921,1448032782,114742111,7202411,357072,13856,414,10,1,1,1,1,0],[8404041994323,8608618096236,4139011118337,1239587798262,258595935946,39783679546,4658961059,422528016,29901902,1651418,70686,2311,57,1,1,1,1,0,0],[2646240041637,2532342880003,1133479664083,314574792302,60447545549,8499614764,900871041,73047878,4552428,217214,7835,209,4,1,1,1,0,0,0],[576336253612,513685764952,213266252507,54588958522,9601634265,1223765069,116125365,8301205,447322,17996,529,11,1,1,1,0,0,0,0],[92126339573,76240564315,29238222897,6863000059,1096223577,125300334,10496576,649458,29530,969,23,1,1,1,0,0,0,0,0],[11195771272,8574356894,3022346354,645788057,92708525,9371465,680402,35556,1319,34,1,1,1,0,0,0,0,0,0],[1057519927,746626480,240325884,46285775,5890253,516946,31739,1355,39,1,1,1,0,0,0,0,0,0,0],[78715679,50971365,14848219,2543301,281681,20942,1051,35,1,1,1,0,0,0,0,0,0,0,0],[4651251,2742061,713826,106787,10044,612,24,1,1,1,0,0,0,0,0,0,0,0,0],[218452,115977,26515,3382,262,13,1,1,1,0,0,0,0,0,0,0,0,0,0],[8109,3817,749,79,5,1,1,1,0,0,0,0,0,0,0,0,0,0,0],[235,96,16,2,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[6,2,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[31048130892545,39118271372210,23244074872055,8651508138852,2259468836989,439545462348,65988830054,7815773119,740246468,56479042,3479588,172696,6855,215,6,1,1,1,1],[36103802194124,43049533815795,24115425620812,8425683679707,2055742698164,371592498991,51516921260,5594352230,481687110,33070315,1810326,78570,2671,70,2,1,1,1,0],[19501544439459,21961903135726,11570780803578,3784013905607,859408461163,143686009654,18289107708,1807543844,140167259,8556333,409798,15239,432,9,1,1,1,0,0],[6531271012867,6929649574015,3422722895946,1043437078644,219472885479,33726600062,3910781487,348384971,24037419,1284531,52735,1634,37,1,1,1,0,0,0],[1518267698650,1513806183672,698489290938,197573214466,38257024431,5362925872,561156099,44520305,2691133,123346,4221,105,2,1,1,0,0,0,0],[259868231981,242857162811,104266601830,27215273863,4816664376,610273284,56944158,3962084,205583,7859,216,4,1,1,0,0,0,0,0],[33902577150,29617250247,11777781509,2818258496,451888612,51151965,4191978,250648,10855,333,7,1,1,0,0,0,0,0,0],[3442827401,2803783859,1027170279,223507844,32108463,3198933,225643,11274,392,9,1,1,0,0,0,0,0,0,0],[275500819,208556363,69923874,13694217,1737194,149322,8817,354,10,1,1,0,0,0,0,0,0,0,0],[17471961,12257461,3729505,648571,71253,5140,244,8,1,1,0,0,0,0,0,0,0,0,0],[878212,569142,155415,23563,2182,127,5,1,1,0,0,0,0,0,0,0,0,0,0],[34789,20756,5010,646,49,3,1,1,0,0,0,0,0,0,0,0,0,0,0],[1073,588,123,13,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[26,13,3,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[41717848388582,54596180288934,33600361291662,12920166045697,3478361557104,696247410816,107390101046,13051814593,1267249794,99045672,6247317,317314,12885,413,11,1,1,1,1],[49180689823354,61109485243055,35552878007608,12863270539881,3241863932407,604041565992,86176213557,9617105248,850114514,59876747,3361180,149561,5213,140,3,1,1,1,0],[27063063608103,31855677514347,17469272308941,5925594325112,1391839295976,240109250812,31478515406,3200100105,255024080,15990127,786465,30036,874,19,1,1,1,0,0],[9238315771788,10276781446880,5294399780782,1676431495993,365034624046,57923830663,6922657800,634808291,45052459,2475684,104524,3332,78,2,1,1,0,0,0],[2189694899172,2296203995666,1107179341511,325644226852,65320869924,9459768783,1020668545,83402724,5189774,244871,8630,221,4,1,1,0,0,0,0],[382188271627,376811561200,169329860457,45992186290,8434953218,1104269932,106272678,7619088,407268,16044,454,9,1,1,0,0,0,0,0],[50832983663,46991357353,19583430682,4877864401,810434169,94778303,8011248,493744,22046,697,15,1,1,0,0,0,0,0,0],[5259166453,4545325831,1746444438,395512393,58846795,6054701,440449,22691,813,20,1,1,0,0,0,0,0,0,0],[428214363,344963330,121331349,24713976,3244260,287805,17522,725,20,1,1,0,0,0,0,0,0,0,0],[27578147,20642070,6586190,1189752,135091,10050,492,16,1,1,0,0,0,0,0,0,0,0,0],[1403851,972974,278296,43748,4180,251,10,1,1,0,0,0,0,0,0,0,0,0,0],[56119,35881,9052,1206,94,5,1,1,0,0,0,0,0,0,0,0,0,0,0],[1739,1022,222,25,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[41,22,4,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[48921570930159,65557487733455,41145641050349,16084228094559,4391492107198,889858817957,138761980478,17034432212,1669587811,131679494,8379748,429379,17588,569,15,1,1,1,1],[58256247480436,74243925802332,44097069620369,16230744250661,4150385272807,783116978803,112983755782,12739074920,1137062366,80842938,4580315,205695,7235,196,4,1,1,1,0],[32435272877451,39225197203043,21980228735692,7588151867450,1808762203962,316006011057,41897018207,4303509756,346343475,21925202,1088717,41978,1233,27,1,1,1,0,0],[11210374589961,12834345769098,6761850718131,2179768995899,481681532693,77400188889,9354044275,866642788,62115411,3446671,146946,4730,112,2,1,1,0,0,0],[2691928663658,2910317156525,1436052925808,430048458720,87530283167,12833314395,1399863456,115554549,7261399,345989,12315,318,6,1,1,0,0,0,0],[476241669975,484933571281,223110055407,61692822252,11476318351,1520416873,147874484,10707126,577919,22991,656,13,1,1,0,0,0,0,0],[64225951959,61423310979,26213538592,6644376218,1119038461,132354975,11300628,703170,31698,1011,22,1,1,0,0,0,0,0,0],[6738155996,6034645816,2374209758,546760808,82392612,8566916,629131,32711,1183,29,1,1,0,0,0,0,0,0,0],[556234115,465050389,167404428,34637387,4600085,412017,25306,1056,29,1,1,0,0,0,0,0,0,0,0],[36298029,28236522,9211971,1687961,193644,14529,717,23,1,1,0,0,0,0,0,0,0,0,0],[1870305,1348860,393913,62699,6044,365,14,1,1,0,0,0,0,0,0,0,0,0,0],[75560,50322,12935,1741,136,7,1,1,0,0,0,0,0,0,0,0,0,0,0],[2361,1445,320,35,3,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[56,32,6,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[54113944645956,73771341934324,46868458312885,18483095954947,5079561731487,1034567988001,162024918042,19968859783,1964813657,155585731,9942888,511733,21057,684,18,1,1,1,1],[64966015112476,84331542993865,50730396691417,18840607439197,4849347164630,919616273985,133235080800,15080140455,1351128380,96440968,5486817,247487,8744,237,5,1,1,1,0],[36503819826834,45022906083811,25565059343341,8906086035283,2136593394878,375090223476,49928974395,5147183508,415740471,26418024,1317099,51000,1504,33,1,1,1,0,0],[12742514198598,14898779252232,7957611988594,2588597727018,575594885875,92913851248,11270549650,1047732642,75349027,4195927,179574,5804,138,3,1,1,0,0,0],[3092691957973,3419628435241,1711231929555,517065806078,105866541956,15587113517,1705958535,141252860,8903791,425647,15203,394,7,1,1,0,0,0,0],[553393824893,577168861339,269370724613,75136416569,14054303635,1868969308,182309143,13235963,716390,28585,818,16,1,1,0,0,0,0,0],[75526782444,74097603808,32081310400,8199552862,1387828920,164676467,14094938,879041,39720,1270,28,1,1,0,0,0,0,0,0],[8022276089,7381869770,2946108799,683725082,103474793,10787065,793711,41344,1498,36,1,1,0,0,0,0,0,0,0],[670610803,576965708,210612970,43880825,5848037,524802,32277,1349,37,1,1,0,0,0,0,0,0,0,0],[44311869,35526710,11745972,2165089,249021,18706,924,29,1,1,0,0,0,0,0,0,0,0,0],[2310903,1720246,508616,81339,7853,475,18,1,1,0,0,0,0,0,0,0,0,0,0],[94405,64986,16889,2281,178,9,1,1,0,0,0,0,0,0,0,0,0,0,0],[2978,1887,421,47,3,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[71,42,8,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[2,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[58036396797944,80211047440900,51367438649016,20349622946605,5607113866185,1143881922865,179375861370,22136912527,2181645533,173097361,11087987,572193,23614,769,20,1,1,1,1],[70143299447197,92405033427356,56049886210011,20910723590744,5395297266609,1024583677382,148597524871,16837313494,1510632286,108013896,6158252,278451,9865,269,6,1,1,1,0],[39709847058018,49760958501086,28499446763836,9972828558040,2397822200012,421424219698,56138634389,5791972208,468324959,29802487,1488523,57760,1708,38,1,1,1,0,0],[13976677895623,16623537114204,8958019996934,2926771276594,652065338243,105343426636,12783713533,1188965027,85569842,4770313,204448,6619,157,3,1,1,0,0,0],[3422934042238,3855063426021,1946796491751,590715876325,121145069711,17844868531,1953204858,161744614,10199361,487923,17445,453,9,1,1,0,0,0,0],[618468408827,657930071023,309926582233,86790568217,16254921736,2161771716,210806067,15300986,828145,33052,947,19,1,1,0,0,0,0,0],[85287350621,85470574062,37353018642,9581397540,1623081342,192523575,16466778,1026293,46353,1482,32,1,1,0,0,0,0,0,0],[9158298446,8621330310,3472875182,808519292,122403333,12750070,937097,48761,1765,43,1,1,0,0,0,0,0,0,0],[774260898,682556491,251421295,52518192,6997652,627165,38514,1607,44,1,1,0,0,0,0,0,0,0,0],[51749763,42580025,14199401,2622209,301349,22597,1114,35,1,1,0,0,0,0,0,0,0,0,0],[2729506,2088549,622391,99637,9605,579,22,1,1,0,0,0,0,0,0,0,0,0,0],[112714,79878,20902,2823,220,10,1,1,0,0,0,0,0,0,0,0,0,0,0],[3590,2345,526,58,4,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[86,52,10,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[2,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[61095007314454,85432767659209,55002070126384,21832788809744,6018325989484,1227614613373,192485170788,23759488779,2343021558,186099746,11938353,617185,25523,833,21,1,1,1,1],[74248849713152,99057972694548,60415909130514,22581777011890,5827578073362,1106237896998,160378387167,18170837459,1630849679,116701802,6661462,301661,10706,292,6,1,1,1,0],[42295932109768,53730855091866,30948051665493,10848457022381,2608197909755,458085604440,60980919222,6289212892,508552192,32377360,1618481,62875,1862,41,1,1,1,0,0],[14990013006908,18094224065597,9807583108915,3209361578624,714784407416,115362057956,13985655531,1299852137,93522631,5214142,223565,7243,172,3,1,1,0,0,0],[3699117438079,4233239139761,2150566157863,653432630982,133921581771,19701113551,2153551260,178151933,11226546,536891,19195,498,9,1,1,0,0,0,0],[673935248473,729429650140,345691419261,96912635308,18133049156,2407590358,234391057,16989425,918562,36633,1049,21,1,1,0,0,0,0,0],[93771692027,95742258827,42096039006,10806466829,1828160359,216417682,18473714,1149372,51836,1655,36,1,1,0,0,0,0,0,0],[10165919825,9764149659,3956718962,921520696,139268625,14472731,1061227,55103,1990,48,1,1,0,0,0,0,0,0,0],[868115788,782007853,289706976,60510213,8045051,719078,44039,1833,50,1,1,0,0,0,0,0,0,0,0],[58627667,49368984,16551111,3054510,350109,26172,1286,41,1,1,0,0,0,0,0,0,0,0,0],[3124836,2450880,733811,117321,11275,677,25,1,1,0,0,0,0,0,0,0,0,0,0],[130367,94849,24915,3358,260,12,1,1,0,0,0,0,0,0,0,0,0,0,0],[4192,2816,633,70,5,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[102,63,12,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[2,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t1_19 : List (List (List Nat)) := [[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,111025011541,22733692840,2114762125,75527219,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,22733692840,3172143187,151054438,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,2114762125,151054438,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,75527219,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[14396674773913,17773146748640,10389224320889,3822715830369,992472540168,193082371228,29164827708,3495650401,336830975,26271301,1661852,85063,3500,115,3,1,1,1,1,1],[17483932112469,20248930085780,11070701308653,3797877498384,916112889926,164926889328,22942860596,2517783967,220532584,15496097,873271,39261,1394,39,1,1,1,1,1,0],[9544546475722,10385041888916,5319998638705,1704539480476,382474310580,63728992401,8153152843,816373494,64607999,4052737,200867,7794,233,6,1,1,1,1,0,0],[3233127489727,3295454019889,1576853181101,470175197123,97715671689,14988123604,1751438858,158622838,11217354,619326,26508,867,22,1,1,1,1,0,0,0],[761060570161,724583440863,322788485104,89216356045,17087426903,2397009344,253675936,20552997,1280469,61092,2204,59,2,1,1,1,0,0,0,0],[132148058236,117178228947,48430224240,12351759441,2166860401,275714287,26139802,1867929,100648,4050,119,3,1,1,1,0,0,0,0,0],[17540177309,14443544951,5516788680,1291140972,205847876,23505407,1968292,121774,5537,182,5,1,1,1,0,0,0,0,0,0],[1820525975,1387913612,487589290,103962198,14907866,1506286,109351,5715,212,6,1,1,1,0,0,0,0,0,0,0],[149950236,105458113,33861390,6513078,828416,72696,4464,191,6,1,1,1,0,0,0,0,0,0,0,0],[9890990,6385990,1857408,317957,35211,2618,132,5,1,1,1,0,0,0,0,0,0,0,0,0],[524723,308758,80319,12014,1130,69,3,1,1,1,0,0,0,0,0,0,0,0,0,0],[22367,11864,2712,346,27,2,1,1,1,0,0,0,0,0,0,0,0,0,0,0],[761,358,71,8,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[21,9,2,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[29222890659237,38727171182435,24287543168685,9578030972014,2661914382496,553766494434,89401298820,11459232241,1183210836,99272136,6795467,379524,17224,630,19,1,1,1,1,1],[36191415094132,45484616303811,26960583539730,10011345114857,2608993700372,506575084104,75928897903,8981196227,849744271,64782719,3988873,197890,7852,246,6,1,1,1,1,0],[20866800785780,24823674284017,13878445804073,4841109389793,1179599005873,212996890899,29504806859,3201893196,275548702,18910317,1034875,44905,1527,40,1,1,1,1,0,0],[7492553757692,8417256594643,4425782434016,1445035989024,327774652654,54747980680,6963521634,687847728,53319371,3253998,155826,5795,165,4,1,1,1,0,0,0],[1876555822660,1986003266706,978971667945,297983992983,62604343092,9612388597,1113955843,99196690,6842732,365635,15011,466,11,1,1,1,0,0,0,0],[347978168798,346073213761,159373703491,45016095099,8707944621,1219873078,127590039,10120433,611722,28040,960,24,1,1,1,0,0,0,0,0],[49494072743,46138238232,19772921278,5154633682,911548690,115438258,10769008,749267,38883,1487,41,1,1,1,0,0,0,0,0,0],[5519687115,4810388121,1909830373,456525268,73157160,8278807,678436,40572,1758,54,2,1,1,0,0,0,0,0,0,0],[489227107,397522284,145429818,31619763,4540699,452352,31913,1595,56,2,1,1,0,0,0,0,0,0,0,0],[34719584,26228976,8783833,1719309,218071,18747,1108,45,2,1,1,0,0,0,0,0,0,0,0,0],[1977749,1384920,421000,73189,8042,581,28,1,1,1,0,0,0,0,0,0,0,0,0,0],[90222,58372,15929,2415,224,14,1,1,1,0,0,0,0,0,0,0,0,0,0,0],[3272,1949,471,61,5,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[94,51,11,2,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[3,2,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[38616034925570,52993476924847,34343349086281,13968523079651,3997036643820,854866986766,141712626388,18632932428,1972015193,169488296,11879685,679145,31543,1180,36,1,1,1,1,1],[48384192950062,63160628637148,38791917303715,14892693290689,4004701691886,800981917108,123496330603,15009080308,1457801709,114020242,7199547,366201,14897,479,12,1,1,1,1,0],[28398201304559,35188265986761,20428428399909,7379440910558,1857754457145,345912270555,49335168621,5505970951,486887179,34316762,1928283,85914,2999,81,2,1,1,1,0,0],[10386482692009,12188617393522,6668617628462,2258149821293,529779248955,91325588307,11968611059,1216716897,96993390,6085252,299570,11455,334,8,1,1,1,0,0,0],[2651104178292,2939394102254,1510594459120,477465529927,103838029430,16464418616,1966977706,180366512,12804210,704003,29748,950,23,1,1,1,0,0,0,0],[501180730572,523706670589,251872065999,73945951151,14814544318,2143822813,231225765,18893855,1175994,55517,1958,51,1,1,1,0,0,0,0,0],[72679663861,71390094400,31996639663,8674955739,1589087917,207889529,20000444,1433906,76669,3022,86,2,1,1,0,0,0,0,0,0],[8261831393,7607645181,3162064686,786225061,130481786,15249860,1288677,79426,3548,113,3,1,1,0,0,0,0,0,0,0],[745853039,642004472,246031343,55625277,8267935,850226,61838,3186,115,3,1,1,0,0,0,0,0,0,0,0],[53841922,43193075,15153386,3081868,404211,35844,2182,91,3,1,1,0,0,0,0,0,0,0,0,0],[3113468,2320419,738576,133238,15118,1125,55,2,1,1,0,0,0,0,0,0,0,0,0,0],[143785,99216,28315,4446,425,26,1,1,1,0,0,0,0,0,0,0,0,0,0,0],[5260,3348,843,113,9,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[151,88,20,3,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[4,2,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[44874972074769,62932249467881,41546184850295,17169937278265,4982060816791,1078804677186,180848549128,24025918638,2567721990,222769735,15758322,909101,42605,1609,49,2,1,1,1,1],[56743253757396,75812577602032,47483464152267,18536947500798,5057480376968,1024593329887,159810166489,19630906305,1926032637,152114772,9697078,497935,20448,663,17,1,1,1,1,0],[33677343779534,42776912101077,25349075686375,9316387690304,2380323787142,448996393383,64787871901,7308768702,652935069,46478264,2637350,118662,4183,114,3,1,1,1,0,0],[12463735974792,15017595372886,8394161514201,2893163564200,688978720537,120320944878,15952968896,1639287095,132024811,8366454,416001,16067,473,11,1,1,1,0,0,0],[3221213581832,3673092708587,1929976267577,621068383459,137101148232,22019773662,2661018860,246615766,17686653,982278,41928,1352,32,1,1,1,0,0,0,0],[616946884705,664112357618,326763238747,97676665930,19859373615,2910175650,317411290,26207528,1647725,78572,2800,73,2,1,1,0,0,0,0,0],[90682194331,91908916253,42160608847,11636446350,2162326027,286320637,27843917,2016473,108888,4335,124,3,1,1,0,0,0,0,0,0],[10451042326,9945662063,4231649094,1070641841,180129329,21294282,1817915,113137,5102,163,4,1,1,0,0,0,0,0,0,0],[956589402,852248935,334280937,76846766,11569093,1202383,88291,4592,167,4,1,1,0,0,0,0,0,0,0,0],[69994508,58200170,20887632,4314742,572542,51263,3149,132,4,1,1,0,0,0,0,0,0,0,0,0],[4099949,3171186,1031597,188748,21638,1623,81,3,1,1,0,0,0,0,0,0,0,0,0,0],[191586,137354,40004,6360,613,37,2,1,1,0,0,0,0,0,0,0,0,0,0,0],[7081,4687,1202,162,13,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[204,124,28,3,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[5,3,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[49346064465467,70295495662388,46951802124242,19575770914097,5719112531823,1245263286443,209740488065,27984190728,3003197943,261646399,18589056,1077284,50725,1924,58,2,1,1,1,1],[62868144199923,85417890599227,54158704497316,21335733618867,5861518520962,1194051162967,187112832350,23082307507,2273956861,180340904,11546212,595570,24572,800,21,1,1,1,1,0],[37634515272143,48670652055736,29212922643855,10836318041726,2787843047951,528712722012,76635763332,8680681050,778570291,55645380,3170859,143298,5075,138,3,1,1,1,0,0],[14058861497109,17268744470971,9781730642093,3403149186132,815964244030,143241952009,19073829237,1967576831,159062198,10118798,505174,19594,579,13,1,1,1,0,0,0],[3670204907406,4272080156268,2275814347253,739271085084,164279386197,26515713699,3217240365,299240782,21536486,1200445,51437,1665,40,1,1,1,0,0,0,0],[710534533525,781842838485,390168571056,117720025378,24086707075,3545900213,388170415,32155149,2028206,97041,3470,90,2,1,1,0,0,0,0,0],[105631084420,109595358781,51003081894,14205331687,2655383751,353070138,34446858,2501925,135494,5411,155,4,1,1,0,0,0,0,0,0],[12319073904,12018644074,5188400345,1324156852,223986025,26574712,2275003,141936,6417,206,5,1,1,0,0,0,0,0,0,0],[1141404516,1044068553,415468028,96287910,14564465,1518230,111734,5823,211,6,1,1,0,0,0,0,0,0,0,0],[84552565,72290119,26312539,5475310,729394,65457,4027,169,5,1,1,0,0,0,0,0,0,0,0,0],[5013273,3992899,1316508,242406,27873,2094,104,4,1,1,0,0,0,0,0,0,0,0,0,0],[237008,175215,51673,8257,797,49,2,1,1,0,0,0,0,0,0,0,0,0,0,0],[8853,6051,1569,212,17,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[258,162,36,4,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[6,4,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[52703168616589,76020107353483,51172429950746,21439010005951,6282665057376,1370825200911,231272409083,30906409781,3322657780,290071794,20657469,1200357,56685,2157,66,2,1,1,1,1],[67563338150381,93037359318836,59472637445420,23544249208760,6487496315068,1324114067839,207799692287,25670273109,2532887795,201249586,12913018,667729,27625,902,23,1,1,1,1,0],[40728872256368,53439149637200,32349190971885,12058945421063,3111191873277,591049831221,85777575076,9727525871,873624850,62540047,3570631,161724,5741,157,4,1,1,1,0,0],[15332354515094,19128467114305,10931533665549,3821903856326,918808031085,161534436088,21530625101,2223004413,179901948,11459793,573055,22269,660,15,1,1,1,0,0,0],[4036441558937,4777808889263,2568678871359,838459456240,186775443490,30182845153,3664686595,341063582,24565067,1370644,58805,1906,46,1,1,1,0,0,0,0],[788572445071,883510622594,445086846020,134924653885,27666616909,4076490414,446414521,36990292,2334177,111753,4000,104,2,1,1,0,0,0,0,0],[118379200285,125227152380,58842014242,16462575172,3082925135,410129133,40014045,2906088,157393,6287,181,4,1,1,0,0,0,0,0,0],[13948771428,13894745192,6056934082,1552303900,262947338,31200747,2670044,166512,7526,241,6,1,1,0,0,0,0,0,0,0],[1306382197,1221893891,490959195,114211194,17291462,1801905,132511,6900,250,7,1,1,0,0,0,0,0,0,0,0],[97849812,85671671,31479359,6571352,875725,78526,4826,202,6,1,1,0,0,0,0,0,0,0,0,0],[5866679,4792269,1594362,294295,33831,2539,126,4,1,1,0,0,0,0,0,0,0,0,0,0],[280400,212922,63316,10134,978,59,3,1,1,0,0,0,0,0,0,0,0,0,0,0],[10582,7440,1944,263,21,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[311,201,45,5,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[7,5,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[55310873776935,80631914019447,54566980641785,22916469264332,6721798990734,1467063507173,247553543990,33094319450,3560354947,311156489,22190811,1291716,61122,2331,71,2,1,1,1,1],[71270008795268,99272003222746,63812246143169,25322267251508,6982695243670,1425298733946,223669669720,27634680721,2728001277,216935125,13936180,721727,29912,979,25,1,1,1,1,0],[43211357082110,57402881630854,34950843987161,13058946684613,3371120902606,640334636212,92903709485,10534545129,946307458,67782192,3873468,175652,6245,171,4,1,1,1,0,0],[16371243712900,20700115193904,11901266426789,4170224649622,1002914972345,176251681637,23479535327,2423329105,196101617,12495165,625196,24316,721,16,1,1,1,0,0,0],[4340421654963,5212660329312,2820010565263,922441976030,205511332303,33188719502,4026373430,374481434,26962262,1504317,64553,2094,50,1,1,1,0,0,0,0],[854512363724,972522057109,493080581701,149764768991,30705699493,4520023048,494442412,40931278,2581108,123523,4420,115,3,1,1,0,0,0,0,0],[129351418934,139172375802,65823104388,18447533273,3453168095,458811958,44701343,3242454,175431,7002,201,4,1,1,0,0,0,0,0,0],[15378322941,15601328265,6845670863,1756968056,297387042,35231981,3009890,187411,8459,271,6,1,1,0,0,0,0,0,0,0],[1453946209,1386934385,560903959,130621416,19753183,2054509,150782,7836,284,7,1,1,0,0,0,0,0,0,0,0],[109982469,98349620,36365464,7595901,1010667,90422,5544,231,7,1,1,0,0,0,0,0,0,0,0,0],[6661178,5565616,1862591,343820,39444,2952,146,5,1,1,0,0,0,0,0,0,0,0,0,0],[321618,250174,74788,11963,1151,70,3,1,1,0,0,0,0,0,0,0,0,0,0,0],[12258,8841,2320,313,25,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[363,242,55,6,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[9,5,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t1 : List (List (List (List Nat))) := [t1_0, t1_1, t1_2, t1_3, t1_4, t1_5, t1_6, t1_7, t1_8, t1_9, t1_10, t1_11, t1_12, t1_13, t1_14, t1_15, t1_16, t1_17, t1_18, t1_19]
def t0_0 : List (List (List Nat)) := [[[0]],[[0]]]
def t0_1 : List (List (List Nat)) := [[[10433295849548,559486977930]],[[5216647924774,279743488965]]]
def t0_2 : List (List (List Nat)) := [[[36339042860764,13679053975813,612214334014],[8468382972741,2107122978516,0]],[[14591162292462,4264168133214,170537551564],[3095217229081,579232648810,0]]]
def t0_3 : List (List (List Nat)) := [[[58172550386261,32264546609853,3105942556333,81466083882],[27799064639424,12699456217811,676406445474,0],[3174503644177,1047885767648,0,0]],[[24064792394623,10293063385327,964574833076,25351594942],[10756131988772,3726927409439,181900186871,0],[1129794467247,286518854409,0,0]]]
def t0_4 : List (List (List Nat)) := [[[68235042154701,45909186856211,6691180532066,380301122468,7289742686],[49806704232652,29226006509859,3014305549514,89088194712,0],[11786406206570,5726887947064,322874784080,0,0],[892115444098,319811291711,0,0,0]],[[31150224017015,16510200691153,2394598285042,136016171326,2659463195],[21547941562916,9832045999318,989496734442,28730316909,0],[4780952725082,1809968639026,95772268006,0,0],[333399336154,97809310549,0,0,0]]]
def t0_5 : List (List (List Nat)) := [[[69260890244209,53129164630404,10192971990330,889596669311,36510107357,561241890],[68405598093096,47047116950914,7037987648160,419260009725,8784115413,0],[24878536322602,14930937714940,1571266259738,48162111545,0,0],[3918883605463,1954905006163,111812342918,0,0,0],[222647604838,82973999806,0,0,0,0]],[[35063631616563,21664400009137,4198417170813,367652564485,15129485873,236215774],[33037056395589,18066058502831,2717006268082,161739156103,3377581068,0],[11367021564551,5392473410050,563933803088,17176466008,0,0],[1674595340444,668866122729,36928408502,0,0,0],[87429270525,27923412988,0,0,0,0]]]
def t0_6 : List (List (List Nat)) := [[[64831471851327,55115452071435,13000029355239,1518341959310,95751181387,3109162887,40167877],[80938667054601,62722014457035,12166615887908,1082344814008,46046335030,757597070,0],[39913865550102,27733847277946,4184801324521,252896247135,5446925314,0,0],[9672104804592,5870589593066,622012084972,19264694718,0,0,0],[1143030952439,578286337405,33246237794,0,0,0,0],[52027323460,19813462059,0,0,0,0,0]],[[36040873088092,25178219964137,6051721907727,713680837818,45068276549,1461853148,19044949],[43125982048118,27101921559466,5363042304994,482224302837,20550227881,336882307,0],[20241546959385,11292915707145,1735516300170,106069923885,2292132641,0,0],[4628298484484,2252206875186,241018381262,7540812560,0,0,0],[510198233969,211088009444,11951669699,0,0,0,0],[21296516874,7184398425,0,0,0,0,0]]]
def t0_7 : List (List (List Nat)) := [[[57646045667638,53453427347074,14896393451495,2169476765583,183873287842,9148441839,246992788,2759784],[87086060004124,74426720385165,17647119951024,2078895061127,133138080395,4447462374,60607440,0],[54325384849765,42321452084678,8244270372515,738264279102,31779140698,534280202,0,0],[17854642954828,12476301494794,1889221870397,114749388393,2493668194,0,0,0],[3245202660039,1982573028570,210689811812,6550671239,0,0,0,0],[306966949552,156609562457,9024977059,0,0,0,0,0],[11656875196,4497690769,0,0,0,0,0,0]],[[34764141247201,26966988163537,7690355638053,1136249105597,96714897148,4797124466,128828974,1442694],[50542545833097,35660752220847,8681981173506,1040583665201,67096576432,2237533501,30289807,0],[30159410145279,19167844653213,3843259542738,351146526944,15269961661,257064028,0,0],[9415032865602,5324551918092,829644207845,51526549758,1135842102,0,0,0],[1611426149365,798010919980,86667613731,2756394286,0,0,0,0],[141918088406,60167802003,3461749958,0,0,0,0,0],[4936345847,1728909663,0,0,0,0,0,0]]]
def t0_8 : List (List (List Nat)) := [[[49480919703111,49535048814594,15889504523603,2765593590357,293590463467,19641562057,810017985,18760823,184919],[87754597336355,81614389050709,22807584563017,3335946555732,284792316407,14349707360,396386466,4623351,0],[66260972835405,56796962941470,13498383588734,1595612958712,102768136842,3466359376,48062985,0,0],[27550740407012,21529595962867,4202422052677,377364846027,16317500746,276401871,0,0,0],[6790927462491,4761521419812,722294396567,43970422717,959072235,0,0,0,0],[987596011387,605779071398,64478610707,2008355939,0,0,0,0,0],[77880146975,39942314453,2304739311,0,0,0,0,0,0],[2536983029,986950309,0,0,0,0,0,0,0]],[[32003651052690,27234577054657,8951076849758,1584762887464,169448002214,11323395571,463769125,10649241,104715],[54832321627874,42793401738000,12304280591036,1836944655191,158437314577,7994486600,219644981,2537809,0],[39782531267006,28257785691181,6937473556445,840059793233,54864261040,1859845640,25726831,0,0],[15798913703859,10119553780412,2046727885284,188924345554,8318917887,142279682,0,0,0],[3693518221831,2108942166552,331637621006,20810673657,464448025,0,0,0,0],[505111127063,253299152928,27782733960,892979509,0,0,0,0,0],[37042696459,15983097503,929495763,0,0,0,0,0,0],[1104644271,397401553,0,0,0,0,0,0,0]]]
def t0_9 : List (List (List Nat)) := [[[41402865059074,44426333049939,16100825864362,3255503678867,414639950866,34790752458,1928185792,68030902,1381357,12189],[84309860696532,84552183902992,27166049481133,4739515768889,505023990190,33994270302,1416707005,33435971,341380,0],[74743963209009,69636823586658,19487628537792,2855962119665,244557546512,12382171568,344802475,4079092,0,0],[37618846744197,32304269195690,7686927724627,910160393214,58768639371,1990039616,27767217,0,0,0],[11730367688547,9184480110572,1794742565170,161389917731,6993605459,118852460,0,0,0,0],[2313167036455,1625410681543,246817446880,15043288066,328730963,0,0,0,0,0],[280371939481,172419886426,18369434148,572730269,0,0,0,0,0,0],[18956637264,9755129486,563324619,0,0,0,0,0,0,0],[540621395,211430094,0,0,0,0,0,0,0,0]],[[28435736359505,26314153900534,9766700757886,2010863907842,258462480640,21712335865,1197170736,41835776,840256,7372],[56141233372626,47959862097309,15848102229420,2825215238680,304720268472,20590870801,855627817,20028118,202151,0],[48023052338634,37635578905866,10880802479045,1635485007760,142254914067,7254765577,202074527,2377364,0,0],[23198874369695,16555895479117,4087652039595,498326690050,32814230957,1123832605,15750665,0,0,0],[6902135979825,4445672644688,904514477081,84060122610,3731453068,64457837,0,0,0,0],[1289639607580,741520105421,117347990223,7414666791,166810797,0,0,0,0,0],[146858136785,74329235374,8208809118,265714146,0,0,0,0,0,0],[9227499695,4033630519,236324873,0,0,0,0,0,0,0],[240858786,88380221,0,0,0,0,0,0,0,0]]]
def t0_10 : List (List (List Nat)) := [[[33987073250217,38877862284535,15697446557389,3612929803540,536319160476,54065036857,3758975988,178092467,5496197,99420,795],[78132204349742,83930998591764,30448908441888,6165369056011,786915607992,66240992965,3690385652,131358608,2709497,24619,0],[79537990386630,79854053402531,25679598301601,4485647279169,478823042799,32316289200,1352346819,32133804,331974,0,0],[47003222772537,43840200632660,12278400828560,1801338939767,154485645318,7839238269,219031948,2604990,0,0,0],[17741261861066,15252514434108,3632054502403,430448411794,27831118844,944244490,13212419,0,0,0,0],[4425556093206,3469384757662,678413048180,61055289150,2648898383,45093428,0,0,0,0,0],[727266168654,511751157724,77758319207,4742669501,103749277,0,0,0,0,0,0],[75564228657,46547545347,4962046793,154801249,0,0,0,0,0,0,0],[4471327651,2306023132,133230129,0,0,0,0,0,0,0,0],[113388968,44497991,0,0,0,0,0,0,0,0,0]],[[24576406790112,24563758221420,10142720697204,2377007239572,356441978826,36038417992,2498149456,117432866,3583285,64020,508],[54962412536187,50989326960412,18993786295985,3928844895613,507959314741,42990659933,2393187993,84678183,1728947,15509,0],[54193059442105,46419264999667,15395565613898,2757186904527,299083462408,20354899690,853538872,20214868,207204,0,0],[30874682707679,24267679145645,7042589940105,1063418327344,93012427859,4776234665,134195471,1596423,0,0,0],[11176970935053,8003499428891,1983870921597,242966144335,16086649717,554625533,7838108,0,0,0,0],[2658377554965,1719284717610,351270259888,32796918373,1463748396,25450030,0,0,0,0,0],[413662894740,239090123678,38007537264,2412944016,54577954,0,0,0,0,0,0],[40356701538,20568599754,2282721128,74251865,0,0,0,0,0,0,0],[2218267790,979286168,57680329,0,0,0,0,0,0,0,0],[51487999,19177216,0,0,0,0,0,0,0,0,0]]]
def t0_11 : List (List (List Nat)) := [[[27490960003689,33380718889887,14851302913360,3831688423358,649223891119,76374043980,6382725059,379312442,15706632,431024,7033,52],[70403921558714,80592943795089,32562334733186,7501367059759,1114963286096,112605442091,7851053833,373626038,11617359,212958,1744,0],[80915058768585,86981525202127,31574594117753,6398408728390,817568622744,68929789320,3849039583,137491112,2852339,26175,0,0],[54908590514108,55165556564504,17749899048568,3102707603731,331525729091,22405655467,939442197,22387101,232327,0,0,0],[24334561611977,22713320802851,6364530199853,934319485584,80199127422,4074568960,114037943,1359577,0,0,0,0],[7347693702657,6321723598650,1506075104240,178592124063,11556248565,392505178,5500424,0,0,0,0,0],[1527378759890,1198356131651,234430986906,21108863301,916476386,15617240,0,0,0,0,0,0],[215146589747,151530409865,23033755330,1405514542,30767008,0,0,0,0,0,0,0],[19561141922,12062935358,1286418728,40147682,0,0,0,0,0,0,0,0],[1029008689,531464659,30715055,0,0,0,0,0,0,0,0,0],[23490842,9239554,0,0,0,0,0,0,0,0,0,0]],[[20778572955063,22307638459003,10130699791479,2659509773303,455330416792,53782961316,4489167205,265254999,10879409,294881,4748,35],[51928054626318,51987390949767,21519443786140,5059356464294,761739886247,77410270745,5400948720,256013572,7896995,143121,1157,0],[58008932333953,53909873919978,20132233652690,4177564918029,542247226915,46118464547,2583231438,92125701,1900244,17275,0,0],[38102183262160,32698491435854,10872864641362,1953382052332,212708704796,14545178328,613535399,14639752,151505,0,0,0],[16270403935878,12815889657377,3729187488955,564887389016,49595259744,2558452379,72292293,866157,0,0,0,0],[4709510243854,3380776784753,840376215265,103251546481,6861791178,237635921,3376760,0,0,0,0,0],[932993666115,605263122998,124036144248,11618708048,520479216,9089243,0,0,0,0,0,0],[124388468096,72179839176,11511906368,733301538,16648191,0,0,0,0,0,0,0],[10615001114,5439198466,605815403,19774239,0,0,0,0,0,0,0,0],[518586105,230685923,13640413,0,0,0,0,0,0,0,0,0],[10837229,4083131,0,0,0,0,0,0,0,0,0,0]]]
def t0_12 : List (List (List Nat)) := [[[21979504569349,28230252057394,13717280049760,3919834512517,746197408291,100305064503,9787279359,699215058,36308041,1335890,33016,491,4],[62038177466967,75365256105320,33545920149583,8660215565864,1468556178590,172956095691,14477753208,862473690,35850654,990158,16340,122,0],[79432079516293,90969728570988,36770204219255,8475330197615,1260649281706,127445542674,8898025804,424298454,13233198,243776,2014,0,0],[60856095438943,65448581222306,23767061351692,4818612893380,616111794904,51990713941,2906660262,104004442,2163014,19927,0,0,0],[30970627179851,31129876498342,10019731394928,1752238386904,187339031626,12671107877,531853518,12692837,131999,0,0,0,0],[10980038359004,10253354838452,2874027890357,422079512241,36249738094,1843031968,51632311,616374,0,0,0,0,0],[2762728166949,2378144794392,566733895775,67228393907,4352357014,147926137,2074833,0,0,0,0,0,0],[492247383552,386417215482,75614953600,6810825601,295839769,5044429,0,0,0,0,0,0,0],[60671613101,42757762545,6501231902,396818897,8690150,0,0,0,0,0,0,0,0],[4903567200,3026125681,322793445,10076503,0,0,0,0,0,0,0,0,0],[232176099,120029490,6938339,0,0,0,0,0,0,0,0,0,0],[4819174,1898340,0,0,0,0,0,0,0,0,0,0,0]],[[17257775048118,19809987274074,9805467729504,2847959868626,547725853346,73969614478,7217547059,513584549,26470228,963707,23512,345,3],[47668895228169,51233567078062,23306782450753,6132149641730,1052839012134,124802172522,10463916331,621838449,25692857,703068,11463,85,0],[59514730265389,59652462315407,24735367839165,5828388127549,879954645450,89731340823,6287570878,299663435,9307643,170199,1392,0,0],[44294690792397,41216309154995,15419438858358,3206745212613,417365000683,35615369579,2003155612,71808042,1490876,13667,0,0,0],[21809915920744,18742640561141,6243807605851,1124242866420,122748430043,8420737905,356605955,8551045,89044,0,0,0,0],[7447582607339,5875575567635,1712997825265,260064503709,22893000688,1184686304,33602742,404507,0,0,0,0,0],[1795792430499,1291559020880,321711363023,39617152899,2639733191,91700015,1307871,0,0,0,0,0,0],[304840050979,198224917078,40712659876,3822607680,171688537,3007331,0,0,0,0,0,0,0],[35551588317,20693152228,3308389409,211255297,4808786,0,0,0,0,0,0,0,0],[2696233536,1387351726,154937450,5070025,0,0,0,0,0,0,0,0,0],[118545458,53048361,3145881,0,0,0,0,0,0,0,0,0,0],[2252890,856487,0,0,0,0,0,0,0,0,0,0,0]]]
def t0_13 : List (List (List Nat)) := [[[17409972450170,23582941376848,12423634461200,3894179555257,822636604347,124357058804,13871873223,1157302109,72240686,3332210,110344,2482,34,1],[53683968927283,68973262016762,33525371796688,9584168106879,1825490690897,245565811117,23985163774,1715964894,89293066,3296320,81920,1230,9,0],[75757536116030,92060337518239,40989082517817,10585737860413,1795968223911,211655031240,17732717490,1057659681,44040633,1219573,20212,152,0,0],[64661529411313,74076182925115,29949800893401,6905634288657,1027631032107,103950021653,7263288355,346712577,10829374,199925,1657,0,0,0],[37153022916646,39968785550452,14517868649542,2944321979486,376618829919,31798215432,1779009651,63715296,1326806,12245,0,0,0,0],[15125617444020,15208006839425,4896089391625,856466756808,91603140946,6198869262,260358104,6218804,64746,0,0,0,0,0],[4468617879719,4174177449128,1170272876115,171911004659,14769519670,751267424,21059291,251598,0,0,0,0,0,0],[963724767578,829843006238,197798103435,23469226801,1519887293,51679570,725273,0,0,0,0,0,0,0],[150246400889,117986437522,23092117475,2080410582,90393350,1541943,0,0,0,0,0,0,0,0],[16461068216,11605463576,1764897764,107745487,2360235,0,0,0,0,0,0,0,0,0],[1197402213,739306279,78873977,2462574,0,0,0,0,0,0,0,0,0,0],[51543992,26663899,1541527,0,0,0,0,0,0,0,0,0,0,0],[980822,386742,0,0,0,0,0,0,0,0,0,0,0,0]],[[14126027132985,17268957714057,9248383580840,2942733762558,627747085016,95358780151,10645583464,885785977,54977462,2514408,82347,1828,25,1],[42735331018170,49092169831087,24328499758075,7077255500694,1363830980125,184645942185,18073731853,1291239003,66890509,2451268,60313,895,7,0],[58976856651328,63437513435974,28893911390660,7614180953241,1309866834626,155649315954,13089989855,780868331,32419365,892599,14669,109,0,0],[49061891369848,49217036119374,20433933933547,4822477191135,729497817459,74565500853,5240175874,250653995,7820976,143843,1185,0,0,0],[27375219014415,25496068994399,9550735714408,1989407787435,259421150493,22188523228,1251489139,45018618,938728,8653,0,0,0,0],[10779835978815,9273292009849,3093435001552,557890616683,61027466736,4196002254,178177448,4286736,44823,0,0,0,0,0],[3066732989074,2422300335461,707223107087,107544821811,9484752749,491905789,13989285,168942,0,0,0,0,0,0],[633673545733,456405044196,113859839488,14044744381,937572394,32640313,466728,0,0,0,0,0,0,0],[94100844707,61301738241,12611655648,1186186915,53376937,936969,0,0,0,0,0,0,0,0],[9753129406,5690583617,911484593,58307073,1329773,0,0,0,0,0,0,0,0,0],[665620644,343628175,38454358,1260701,0,0,0,0,0,0,0,0,0,0],[26604897,11961835,710939,0,0,0,0,0,0,0,0,0,0,0],[463620,177515,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t0_14 : List (List (List Nat)) := [[[13686249673610,19501819601968,11069878909379,3775834819759,876356101815,147130907907,18465002982,1761480688,128409849,7119508,295480,8898,184,3,1],[45765195252742,62005552846574,32672335989523,10244112778887,2164864888159,327421529992,36547248967,3051757495,190733191,8814117,292722,6614,92,1,0],[70555285417833,90668668599968,44079891751222,12604831045360,2401662055708,323216668291,31587924470,2261636735,117813085,4355784,108499,1635,12,0,0],[66374321077952,80674364649424,35926431564608,9280530567880,1575024500130,185692273266,15565708357,929049590,38721176,1073649,17827,135,0,0,0],[42487858220881,48683802666163,19686838940277,4540278757794,675837186185,68389852283,4780892832,228357823,7138499,131934,1095,0,0,0,0],[19529409335625,21013694657784,7634040810489,1548551817879,198133829892,16734366663,936649686,33565279,699483,6462,0,0,0,0,0],[6625454873991,6662884157031,2145379683696,375358940448,40156336423,2718288503,114217584,2729594,28439,0,0,0,0,0,0],[1677725116526,1567503222924,439526395175,64576730527,5549302587,282355867,7917964,94644,0,0,0,0,0,0,0],[316594676021,272672484722,65001583514,7713804454,499659125,16994317,238586,0,0,0,0,0,0,0,0],[43873339220,34461296523,6745537622,607803881,26414173,450697,0,0,0,0,0,0,0,0,0],[4326134841,3050849635,464011225,28331060,620725,0,0,0,0,0,0,0,0,0,0],[286086942,176693894,18852909,588682,0,0,0,0,0,0,0,0,0,0,0],[11289230,5842419,337801,0,0,0,0,0,0,0,0,0,0,0,0],[198310,78246,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[11423679200629,14821811487439,8536530140505,2951871351662,691411114852,116643315872,14657390742,1395855419,101315595,5579397,229465,6832,140,2,1],[37564225815940,45945517746688,24626928551585,7844847481672,1675864913667,255031684899,28535180595,2381063881,148314908,6814265,224476,5020,69,1,0],[56782860304888,65265009604361,32371523549575,9427726532802,1819362879956,246752628148,24205630895,1734024481,90135025,3317345,82071,1226,9,0,0],[52217081258682,56199200906435,25620122229646,6759208531481,1164422013682,138604080029,11681066642,698635318,29099373,804454,13289,100,0,0,0],[32567744526359,32691149681470,13585320706426,3209883057025,486235834063,49783837683,3505735093,168108324,5261540,97143,804,0,0,0,0],[14533825079403,13545436067610,5078967081053,1059176283086,138308182114,11848989688,669627460,24145454,504962,4672,0,0,0,0,0],[4768309324334,4105093956738,1370787724937,247509419932,27112040786,1867102793,79435077,1915511,20086,0,0,0,0,0,0],[1162530645761,919080271222,268627808811,40898665019,3611926989,187619969,5345622,64701,0,0,0,0,0,0,0],[210150711067,151531727664,37847007070,4674298160,312466550,10895068,156074,0,0,0,0,0,0,0,0],[27735718238,18094348456,3727348205,351029953,15817856,278096,0,0,0,0,0,0,0,0,0],[2586864812,1512224042,242564497,15537748,354861,0,0,0,0,0,0,0,0,0,0],[160481605,83067394,9310519,305672,0,0,0,0,0,0,0,0,0,0,0],[5880034,2653720,157993,0,0,0,0,0,0,0,0,0,0,0,0],[94610,36432,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t0_15 : List (List (List Nat)) := [[[10691943911844,15990429071105,9728752305779,3586947264864,907200134874,167459215375,23349748210,2506572198,208955679,13529595,674857,25462,703,14,1,1],[38529889387566,54910382548029,31174023717564,10635376682300,2469081800660,414673223390,52064490074,4969585972,362559246,20123649,836544,25253,524,7,1,0],[64417231645745,87289160073086,46001787169363,14426176207013,3049390190488,461342837957,51516146885,4303898816,269174873,12450671,414046,9374,130,1,0,0],[66204938609165,85090026937621,41373420096115,11832963265551,2255096881847,303578053727,29679383015,2125976935,110813563,4100332,102251,1543,11,0,0,0],[46709949373081,56781085226931,25289305070294,6533788192681,1109095189301,130794379092,10967525526,654882051,27309316,757771,12595,95,0,0,0,0],[23919557750359,27411358575420,11085936741135,2557070727338,380701683286,38533613346,2694578330,128756049,4026951,74475,619,0,0,0,0,0],[9161930267982,9859564948083,3582253044408,726751897896,93002678922,7856770818,439882287,15769118,328772,3040,0,0,0,0,0,0],[2664154636955,2679563523496,862877126641,150989039119,16155619537,1093846960,45973812,1099065,11456,0,0,0,0,0,0,0],[590292348609,551587718236,154678911431,22728542208,1953438768,99413185,2788499,33342,0,0,0,0,0,0,0,0],[99013426560,85289355168,20333630230,2413263340,156340396,5318411,74684,0,0,0,0,0,0,0,0,0],[12349026730,9701348271,1899120169,171135544,7438251,126939,0,0,0,0,0,0,0,0,0,0],[1106984034,780799348,118762891,7251895,158907,0,0,0,0,0,0,0,0,0,0,0],[67105255,41454587,4423449,138132,0,0,0,0,0,0,0,0,0,0,0,0],[2444398,1265383,73168,0,0,0,0,0,0,0,0,0,0,0,0,0],[39874,15740,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[9145354726743,12555061024499,7736727519198,2888070415062,736639835727,136610114526,19077351288,2045749209,169975062,10946517,541996,20259,554,11,1,1],[32474966441389,42150036555998,24290778049074,8406430479101,1971064949929,332957496860,41907450628,3999071993,291009706,16077735,663959,19873,408,6,1,0],[53360360027005,65291144635171,35018360719268,11164278742850,2387458560786,363787437479,40768234064,3408514339,212834503,9808660,324372,7290,100,1,0,0],[53750553777794,61805049657842,30675416895042,8941273848090,1727271218331,234557822411,23044776998,1653985487,86175615,3180862,78983,1185,9,0,0,0],[37060310362399,39903965049035,18203712551324,4806658299836,828902546436,98788189007,8337944790,499591726,20855267,578137,9583,72,0,0,0,0],[18487625631246,18566415363583,7720955910683,1825840501045,276861747252,28381099801,2001462357,96142426,3015522,55821,464,0,0,0,0,0],[6874199087942,6410049895968,2405252350797,502031756525,65622189381,5628579693,318536877,11505127,241101,2236,0,0,0,0,0,0],[1932868890820,1665023608989,556419857041,100556357512,11026028863,760206112,32386827,782251,8219,0,0,0,0,0,0,0],[412286250990,326179981310,95414556127,14540159360,1285404146,66846717,1907127,23120,0,0,0,0,0,0,0,0],[66240471858,47805814653,11950911362,1477396588,98861988,3451066,49503,0,0,0,0,0,0,0,0,0],[7867323782,5138392910,1059541586,99883134,4505553,79304,0,0,0,0,0,0,0,0,0,0],[667001639,390511591,62708818,4021066,91934,0,0,0,0,0,0,0,0,0,0,0],[37928348,19673841,2207858,72565,0,0,0,0,0,0,0,0,0,0,0,0],[1282828,580718,34621,0,0,0,0,0,0,0,0,0,0,0,0,0],[19171,7417,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t0_16 : List (List (List Nat)) := [[[8309366129531,13017018504512,8450084637002,3348534155870,916550052338,184475934605,28290670456,3374827314,316618355,23443896,1365575,61913,2142,55,1,1,1],[32097426757621,48008680388064,29212418750340,10772078909367,2724952662487,503115708335,70173321222,7535961389,628541454,40725229,2033342,76825,2126,41,1,1,0],[57832111520104,82427003202095,46800931186200,15968843491224,3707924101856,622867740560,78225991438,7469340532,545178305,30278050,1259701,38072,791,11,1,0,0],[64457155634677,87351666241384,46039268064033,14439733008248,3052740145934,461942232856,51596127770,4311963329,269790066,12485813,415513,9417,131,1,0,0,0],[49683369137968,63861564773330,31054297465803,8882673631489,1693086025781,227963152740,22292077271,1597284337,83287419,3083297,76938,1162,9,0,0,0,0],[28042166082281,34091409086484,15184986779156,3923634219628,666117956680,78568054565,6589607806,393579433,16418367,455773,7580,58,0,0,0,0,0],[11966489752719,13714582767929,5546995979109,1279588955200,190531621996,19288185246,1349055916,64478793,2017272,37323,311,0,0,0,0,0,0],[3928689641723,4228211641998,1536335553337,311712991795,39894660337,3370761999,188756662,6768247,141155,1306,0,0,0,0,0,0,0],[999593302366,1005464179259,323802413381,56664662893,6063697100,410611371,17260834,412736,4304,0,0,0,0,0,0,0,0],[196867909810,183976418608,51594721990,7581908849,651704163,33170462,930574,11130,0,0,0,0,0,0,0,0,0],[29719545055,25602645996,6104215578,724518763,46941487,1597060,22431,0,0,0,0,0,0,0,0,0,0],[3369670862,2647478276,518294142,46707998,2030298,34653,0,0,0,0,0,0,0,0,0,0,0],[276891006,195325260,29711331,1814334,39760,0,0,0,0,0,0,0,0,0,0,0,0],[15494079,9572898,1021534,31902,0,0,0,0,0,0,0,0,0,0,0,0,0],[524088,271354,15691,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[7980,3151,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[7259255520914,10515885242940,6903032786226,2766179280477,763029294895,154252080548,23694280252,2824740057,264331020,19487823,1128336,50765,1740,44,1,1,1],[27681614977396,38011745509979,23434072133594,8753023430656,2234274254133,414742034423,57986760084,6227389945,518373947,33461427,1661652,62340,1711,33,1,1,0],[49120590533671,63772275292029,36768564271323,12732494476315,2987696148827,505167662521,63656676889,6083256567,443463480,24554938,1016863,30542,629,8,1,0,0],[53786275757844,65831650414759,35325269532147,11269166559200,2411743909633,367832017371,41268445659,3455136111,216114454,9980872,330936,7462,103,1,0,0,0],[40623736972592,46725771758436,23202737142264,6767420861232,1308331168744,177830926936,17490868492,1257051984,65601852,2426323,60397,909,7,0,0,0,0],[22403474701987,24130531456274,11013726439443,2910019040054,502212924761,59907707480,5061798832,303684646,12697060,352654,5860,45,0,0,0,0,0],[9312126155649,9355186859658,3892491796901,921088763761,139775809218,14341173175,1012414106,48693136,1529562,28366,236,0,0,0,0,0,0],[2967557516874,2768301046020,1039336784243,217077078488,28396401312,2437764416,138100812,4994041,104807,974,0,0,0,0,0,0,0],[730046047801,629173968937,210383787843,38046396158,4174973764,288098932,12286057,297098,3126,0,0,0,0,0,0,0,0],[138407369821,109562478750,32070026020,4890554487,432675195,22520362,643135,7806,0,0,0,0,0,0,0,0,0],[20012045026,14452906653,3615620452,447297175,29954822,1046559,15027,0,0,0,0,0,0,0,0,0,0],[2160568640,1412430788,291473769,27498370,1241391,21869,0,0,0,0,0,0,0,0,0,0,0],[167899374,98422101,15818669,1015160,23229,0,0,0,0,0,0,0,0,0,0,0,0],[8812645,4579063,514383,16921,0,0,0,0,0,0,0,0,0,0,0,0,0],[276783,125606,7497,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[3862,1500,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t0_17 : List (List (List Nat)) := [[[6429506294305,10531099757928,7265235103299,3079212281279,906827411983,197635547366,33058032161,4338016929,452300766,37691918,2510689,132920,5524,177,5,1,1,1],[26498529022568,41514308085757,26951556642179,10681285558022,2924037320959,588625746516,90288926984,10773558575,1011098076,74900228,4365498,198093,6861,176,4,1,1,0],[51178205388418,76553530072173,46585048665061,17179910695956,4346440292289,802619420514,111969051930,12027374720,1003463013,65043803,3249259,122854,3404,66,1,1,0,0],[61473012482370,87622176638821,49754219490796,16978052996457,3942707160420,662401643811,83205918100,7946628277,580179731,32233671,1341699,40576,843,11,1,0,0,0],[51385499288851,69641551036818,36707438873295,11513855317783,2434428214858,368427516934,41157903018,3440338149,215310539,9967816,331858,7525,105,1,0,0,0,0],[31685752885867,40730460765511,19807408075306,5666080710470,1080090648111,145445044822,14224970259,1019451091,53170187,1968957,49151,743,6,0,0,0,0,0],[14903136119195,18119119452126,8071061578413,2085620398376,354108964234,41771601167,3503939674,209318194,8733769,242518,4035,31,0,0,0,0,0,0],[5451063597097,6247735658878,2527086594199,582989670201,86814773452,8789494554,614837428,29391360,919725,17021,142,0,0,0,0,0,0,0],[1565907824267,1685390886916,612421648828,124263971271,15905184205,1343986602,75270240,2699388,56308,521,0,0,0,0,0,0,0,0],[354149014514,356250130077,114732783458,20079067872,2148819698,145523671,6118084,146316,1526,0,0,0,0,0,0,0,0,0],[62773701537,58666674425,16453272512,2417950485,207849226,10580038,296849,3551,0,0,0,0,0,0,0,0,0,0],[8614911160,7422008339,1769632314,210050039,13609967,463081,6505,0,0,0,0,0,0,0,0,0,0,0],[895379506,703529663,137734262,12412951,539597,9211,0,0,0,0,0,0,0,0,0,0,0,0],[67915246,47912753,7288359,445083,9755,0,0,0,0,0,0,0,0,0,0,0,0,0],[3528922,2180524,232694,7267,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[111410,57691,3337,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1591,629,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[5720577419571,8722809860891,6076522888899,2601316622013,771497489951,168829217334,28286208085,3710589942,386103905,32062574,2125196,111799,4611,146,4,1,1,1],[23312030344012,33776241562333,22179250003834,8891615363664,2454076431065,496461333918,76327201335,9109351417,853582742,63037029,3657571,164997,5673,144,3,1,1,0],[44424620143620,61015045034948,37628495718613,14061352563862,3591333577885,667121610664,93353956357,10036272765,836525636,54086100,2691280,101224,2786,53,1,1,0,0],[52534886042544,68219726667871,39346982169973,13631790607734,3200575134649,541543239001,68298652335,6533628355,476898101,26447287,1097333,33038,683,9,1,0,0,0],[43133067132569,52804770907988,28345634351960,9046917024144,1937281307677,295674466653,33200541947,2782458779,174251230,8059437,267714,6050,84,1,0,0,0,0],[26057752313786,29979107536122,14892546157610,4345740838947,840641123383,114340184439,11255300755,809694858,42305013,1566893,39071,590,5,0,0,0,0,0],[11974086236525,12900481398201,5890424856586,1557119178108,268884361011,32096266693,2714076034,162985317,6822074,189736,3158,24,0,0,0,0,0,0],[4265738833908,4286667834220,1784331917133,422441468893,64142858444,6585531795,465265928,22397849,704328,13079,109,0,0,0,0,0,0,0],[1189392934486,1109881399816,416878825610,87114273150,11402242268,979501244,55531440,2009921,42225,393,0,0,0,0,0,0,0,0],[260075658269,224223054349,75011041653,13572340505,1490212378,102901084,4391515,106287,1120,0,0,0,0,0,0,0,0,0],[44373853534,35141840635,10291599274,1570285668,139007714,7239946,206910,2514,0,0,0,0,0,0,0,0,0,0],[5832324950,4214554921,1054928309,130582352,8750167,305913,4396,0,0,0,0,0,0,0,0,0,0,0],[577170932,377594875,77970513,7360372,332483,5862,0,0,0,0,0,0,0,0,0,0,0,0],[41400057,24292952,3907180,250903,5745,0,0,0,0,0,0,0,0,0,0,0,0,0],[2017722,1049877,118030,3886,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[59149,26896,1607,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[774,302,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t0_18 : List (List (List Nat)) := [[[4956495660253,8474330757641,6191371099459,2794595154967,881051282157,206695201277,37446849410,5360514707,614876780,56948217,4269291,258463,12542,482,15,1,1,1,1],[21706696120151,35555986436496,24530986194586,10397717915867,3062418222569,667508454428,111669250278,14656471191,1528512196,127415628,8490664,449751,18706,598,15,1,1,1,0],[44730240274099,70080762873817,45499760268831,18033467841786,4937156384782,993987785548,152488127394,18198498379,1708299322,126582564,7380399,335057,11611,297,6,1,1,0,0],[57592675291656,86152481633815,52428983450936,19336322184058,4892400656483,903529114325,126062422688,13543391172,1130171753,73275429,3661649,138505,3839,74,1,1,0,0,0],[51882698197105,73955665603567,41995994833652,14331503018455,3328365682265,559240762744,70255881691,6710812132,490043296,27232152,1133848,34303,713,10,1,0,0,0,0],[34694752305615,47022980479786,24786472042014,7775087435474,1644037457035,248831134081,27800541897,2324128966,145478280,6736362,224334,5089,71,1,0,0,0,0,0],[17827962457237,22917900688988,11145526197962,3188436005719,607831418008,81857238434,8006700178,573883222,29936007,1108786,27686,419,3,0,0,0,0,0,0],[7187284024362,8738593966843,3892702200368,1005949281799,170806222245,20150260113,1690430056,100994753,4214611,117052,1948,15,0,0,0,0,0,0,0],[2300240337926,2636523489876,1066458404895,246038665073,36640400714,3709889940,259534916,12408039,388331,7188,60,0,0,0,0,0,0,0,0],[587358065573,632199776940,229730100530,46615443494,5966857377,504232035,28241956,1012936,21132,196,0,0,0,0,0,0,0,0,0],[119553728697,120267770289,38734185218,6779010130,725510170,49136466,2065949,49413,516,0,0,0,0,0,0,0,0,0,0],[19264624203,18004950425,5049687959,742120095,63796163,3247570,91126,1091,0,0,0,0,0,0,0,0,0,0,0],[2423505795,2088013546,497858544,59096122,3829229,130298,1831,0,0,0,0,0,0,0,0,0,0,0,0],[232508067,182697878,35768730,3223656,140140,2393,0,0,0,0,0,0,0,0,0,0,0,0,0],[16376235,11553691,1757557,107333,2353,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[794196,490765,52373,1636,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[23507,12174,704,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[316,125,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[4480259965584,7174746772105,5286413505528,2407600291313,763897450685,179885927776,32642140987,4672057087,535048262,49411478,3689124,222163,10711,408,12,1,1,1,1],[19428317186459,29628432862930,20644947626959,8840933139760,2623165572703,574341761306,96290481142,12641660848,1316743495,109480334,7267930,383082,15836,503,12,1,1,1,0],[39567494003376,57336954407578,37660300624016,15103224971930,4170301040174,844107915391,129860247147,15510695444,1454836244,107568818,6250703,282497,9735,248,5,1,1,0,0],[50251229363417,69028835712430,42582362548931,15918291905229,4067409691371,755962892194,105854532287,11389086878,950184084,61505872,3064827,115476,3185,61,1,1,0,0,0],[44558863037403,57872372927321,33388472159186,11571713989034,2718108871244,460154809948,58071059685,5559468120,406165236,22549677,936882,28254,585,8,1,0,0,0,0],[29263176482900,35831336750508,19239941552452,6142996577651,1316032790635,200963679581,22579809581,1893763349,118701707,5496010,182799,4138,58,1,0,0,0,0,0],[14730715940854,16950726328761,8423066308441,2458834678943,475850280878,64756815551,6378361298,459182831,24011880,890258,22227,336,3,0,0,0,0,0,0],[5801679057429,6251803356589,2855500774666,755134134193,130455311135,15580259096,1318261617,79219289,3318606,92388,1540,12,0,0,0,0,0,0,0],[1808393984305,1817668949551,756855338889,179255871089,27230101244,2797132463,197732151,9525254,299772,5572,47,0,0,0,0,0,0,0,0],[448182520975,418325958141,157180437386,32858802706,4302764959,369812444,20978023,759786,15974,149,0,0,0,0,0,0,0,0,0],[88197432737,76061403533,25454859194,4607652199,506139137,34967113,1493137,36162,382,0,0,0,0,0,0,0,0,0,0],[13679617024,10837470618,3175136227,484668876,42924509,2236763,63961,778,0,0,0,0,0,0,0,0,0,0,0],[1648092809,1191491719,298371424,36950073,2477147,86647,1246,0,0,0,0,0,0,0,0,0,0,0,0],[150543952,98547891,20359643,1922860,86902,1533,0,0,0,0,0,0,0,0,0,0,0,0,0],[10026705,5888346,947595,60882,1395,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[456086,237586,26727,881,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[12535,5710,342,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[155,61,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t0_19 : List (List (List Nat)) := [[[3808850972733,6787343753849,5235232005695,2507152678777,842477486473,211673236553,41289805518,6402785681,801243810,81643697,6802634,463498,25719,1152,42,2,1,1,1,1],[17661569813166,30197864900192,22063614900169,9959385541649,3140108035189,736734300177,133487934044,19111333487,2192528142,203109027,15230813,922404,44781,1720,52,2,1,1,1,0],[38673496533068,63350155997635,43708657841023,18527313438063,5457156265251,1189577946941,199027171862,26125304012,2725005499,227198269,15143655,802415,33387,1068,26,1,1,1,0,0],[53128220169108,83240984034258,54046007540892,21421703731905,5865121641893,1180899244799,181178737589,21624984746,2030231036,150463862,8774761,398473,13814,354,7,1,1,0,0,0],[51303684347471,76747221107911,46706912021261,17226707184401,4358869639767,805050862176,112331948696,12069532437,1007312030,65320374,3264796,123525,3425,66,1,1,0,0,0,0],[36973472754210,52705026017308,29929684045036,10214173500029,2372270669160,398620088516,50081447986,4784222232,349400153,19419407,808706,24472,509,7,1,0,0,0,0,0],[20603785326308,27925805344032,14720510289547,4617738409101,976463146666,147799876370,16514066904,1380702472,86434413,4002899,133328,3025,42,1,0,0,0,0,0,0],[9074763018715,11665954915641,5673585948756,1623115508884,309437892481,41674544429,4076585836,292215317,15244692,564715,14103,214,2,0,0,0,0,0,0,0],[3201134659025,3892173983332,1733854119480,448075272109,76084440785,8976243466,753075402,44996019,1877912,52162,869,7,0,0,0,0,0,0,0,0],[910662974686,1043824433324,422230491966,97414025941,14507560028,1468978766,102772237,4913773,153799,2848,24,0,0,0,0,0,0,0,0,0],[209280185328,225263490810,81858443487,16610659395,2126266040,179688954,10064905,361017,7533,70,0,0,0,0,0,0,0,0,0,0],[38725244906,38957558186,12547157027,2195976779,235027573,15918313,669323,16010,167,0,0,0,0,0,0,0,0,0,0,0],[5720078151,5346198948,1499427892,220366168,18944284,964404,27062,324,0,0,0,0,0,0,0,0,0,0,0,0],[664236478,572300830,136459694,16198182,1049617,35717,502,0,0,0,0,0,0,0,0,0,0,0,0,0],[59174121,46498695,9103696,820486,35670,609,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[3889959,2744524,417506,25498,559,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[176861,109294,11664,365,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[4927,2552,148,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[63,25,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[3490300702494,5858140758344,4551833281344,2197394291504,742652664316,187235391658,36578716589,5672155853,708893482,72059439,5983435,405876,22399,997,36,1,1,1,1,1],[16045536129414,25698087477112,18938124537177,8627255587832,2738207014342,645067751446,117112670339,16772563697,1922254809,177684036,13281345,800958,38684,1476,44,1,1,1,1,0],[34774994616727,53038389465003,36964349135981,15833789507884,4699581669894,1029397305268,172668549480,22682842497,2364367111,196761945,13076633,690192,28579,909,22,1,1,1,0,0],[47200503698125,68406480086361,44940585511140,18027934142355,4979583547780,1008332372975,155202274574,18548665007,1741038018,128842535,7494849,339166,11707,298,6,1,1,0,0,0],[44949593765412,61754358306411,38103319337777,14247992984870,3641883383621,677155722394,94866156718,10212807225,852644425,55238519,2755326,103943,2872,55,1,1,0,0,0,0],[31881833773959,41413419256324,23898208250158,8285004771178,1946764916346,329708016978,41628980362,3987655159,291528860,16198338,673654,20340,422,6,1,0,0,0,0,0],[17446592555323,21365603110770,11475130730059,3664900079427,785417050074,119985390083,13487692062,1131839465,70990580,3289492,109511,2482,35,1,0,0,0,0,0,0],[7527337362169,8663067447181,4305844265144,1257323512938,243410727599,33138286245,3265547952,235216425,12307876,456665,11412,173,2,0,0,0,0,0,0,0],[2593958483403,2795662169831,1277232817272,337865182670,58389235087,6976199156,590532844,35506019,1488307,41464,692,6,0,0,0,0,0,0,0,0],[718684304510,722497855027,300917894211,71292308238,10833545322,1113283674,78734411,3794780,119498,2223,19,0,0,0,0,0,0,0,0,0],[160299618936,149650932054,56244913889,11761812335,1540718199,132473012,7517992,272425,5731,54,0,0,0,0,0,0,0,0,0,0],[28676784195,24736702124,8280899781,1499440231,164768565,11387652,486479,11788,125,0,0,0,0,0,0,0,0,0,0,0],[4077068530,3230940002,946901722,144589496,12810170,667791,19104,233,0,0,0,0,0,0,0,0,0,0,0,0],[453398447,327907770,82143881,10176313,682479,23882,344,0,0,0,0,0,0,0,0,0,0,0,0,0],[38455858,25186104,5205479,491819,22236,393,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[2390459,1404779,226172,14538,334,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[101938,53152,5983,198,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[2637,1203,72,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[31,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t0_20 : List (List (List Nat)) := [[[2918959949010,5413767593921,4396248225686,2226365794099,794326819059,212795619598,44464153344,7424788678,1006582086,111902941,10258210,776823,48511,2485,104,4,1,1,1,1,1],[14285493446690,25457320265114,19636428510180,9404257548867,3160264551928,794068016450,154905799477,24023428969,3006645180,306411333,25535318,1740272,96595,4329,155,5,1,1,1,1,0],[33120510226355,56631071495792,41377844056812,18678395524364,5889404401710,1381854317670,250394002743,35851792238,4113508287,381114666,28584078,1731479,84084,3230,96,3,1,1,1,0,0],[48348906693321,79201072258395,54646518470424,23164454847231,6823297168785,1487453948407,248880704848,32671966653,3408198949,284195395,18945718,1004074,41788,1338,32,1,1,1,0,0,0],[49814618321620,78050970004674,50677531753649,20087196336682,5499956088869,1107429471124,169916906959,20282319572,1904353636,141151202,8232856,373933,12966,332,6,1,1,0,0,0,0],[38482866960633,57569248733227,35036357540032,12922677432251,3269939593809,603960663023,84277733798,9055867845,755859375,49019866,2450403,92728,2572,50,1,1,0,0,0,0,0],[23111357985756,32945480281050,18709192961601,6385098912417,1483006630411,249204628028,31310952748,2991291070,218476685,12143981,505789,15308,319,5,1,0,0,0,0,0,0],[11039090727543,14962363741204,7887252757548,2474245613515,523218059987,79198638375,8849496996,739929983,46324365,2145545,71472,1622,23,1,0,0,0,0,0,0,0],[4254296266404,5469160239852,2659902527107,760969549210,145078732326,19539646971,1911445454,137022698,7148885,264842,6615,101,1,0,0,0,0,0,0,0,0],[1333958117581,1621952727217,722546204942,186729551253,31708042788,3740957075,313866331,18754392,782767,21745,362,3,0,0,0,0,0,0,0,0,0],[341536408719,391484299812,158359110652,36536189753,5441351963,550987190,38549504,1843229,57696,1069,9,0,0,0,0,0,0,0,0,0,0],[71353216417,76803990023,27910172758,5663612872,724993667,61270391,3432060,123110,2569,24,0,0,0,0,0,0,0,0,0,0,0],[12102918109,12175737083,3921520513,686347306,73458869,4975473,209213,5005,53,0,0,0,0,0,0,0,0,0,0,0,0],[1650194244,1542361098,432585311,63576638,5465620,278248,7809,94,0,0,0,0,0,0,0,0,0,0,0,0,0],[177938821,153313582,36556580,4339437,281194,9569,135,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[14795051,11626109,2276230,205152,8919,153,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[911804,643330,97867,5977,131,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[39018,24113,2574,81,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1027,532,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[13,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[2706679790278,4752321662557,3883802215184,1980957480208,710446883762,190922485720,39951008019,6671618265,903515851,100240836,9162350,691228,42967,2189,91,3,1,1,1,1,1],[13147321076334,22068264263797,17149785167474,8280724073774,2799351882519,705987251952,137976333817,21405617618,2676754755,272283799,22628417,1536585,84910,3785,135,4,1,1,1,1,0],[30208301062256,48385156147057,35662939666188,16249686535671,5158855420745,1215715223785,220799737521,31637102381,3627879495,335572947,25103948,1515489,73285,2801,83,2,1,1,1,0,0],[43634133533983,66556853848208,46393609108146,19877206969539,5901288888169,1293038633059,216975053283,28516399683,2974077895,247666565,16472950,870301,36079,1150,28,1,1,1,0,0,0],[44410324114985,64369552505306,42295832545511,16970813253239,4688873113070,949774284576,146245268165,17486145215,1642193782,121606132,7079379,320664,11081,283,6,1,1,0,0,0,0],[33829667289597,46482282968071,28685378924093,10728799025751,2743109132023,510207093815,71504669601,7701265323,643299690,41702111,2081669,78600,2174,42,1,1,0,0,0,0,0],[19993939981219,25974402178090,14991660416508,5198501295107,1221852775335,207002132644,26145908300,2505618727,183273890,10189442,424059,12815,266,4,1,0,0,0,0,0,0],[9377708703807,11485559762229,6169877101986,1970984376538,422514267194,64566619281,7260676354,609549475,38250716,1773450,59081,1340,19,1,0,0,0,0,0,0,0],[3540152907817,4074790614858,2025704234771,591654504448,114572613867,15603007342,1538122987,110836437,5802377,215408,5387,82,1,0,0,0,0,0,0,0,0],[1084382826832,1168854827346,534112852245,141322532786,24429851922,2919729981,247241676,14871507,623659,17384,291,3,0,0,0,0,0,0,0,0,0],[270392154633,271865542913,113254841179,26838525662,4079501822,419350372,29667913,1430476,45066,839,8,0,0,0,0,0,0,0,0,0,0],[54826418769,51192587847,19244548320,4025399608,527447882,45364674,2575381,93359,1965,19,0,0,0,0,0,0,0,0,0,0,0],[8990677812,7756883833,2597332276,470428472,51708527,3574836,152769,3704,40,0,0,0,0,0,0,0,0,0,0,0,0],[1179884091,935241151,274166445,41876082,3711165,193523,5539,68,0,0,0,0,0,0,0,0,0,0,0,0,0],[121836212,88141582,22086766,2736996,183613,6428,93,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[9644605,6319154,1306480,123476,5585,99,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[562037,330470,53226,3423,79,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[22558,11771,1326,44,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[552,252,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[7,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t0_21 : List (List (List Nat)) := [[[2231705677667,4302366935273,3669013047009,1959049300712,739596788264,210439134075,46893419675,8388936990,1224762006,147513860,14753934,1229242,85317,4918,234,10,1,1,1,1,1,1],[11494708161430,21319532995735,17312915237781,8767926489953,3128347720077,838103428723,175133292326,29246391018,3965282254,440871787,40420354,3061424,191221,9797,408,14,1,1,1,1,1,0],[28127586728802,50125373735029,38664872245936,18517826784578,6223048376779,1563706064752,305061236171,47313116971,5921920476,603569642,50305637,3428933,190361,8533,305,9,1,1,1,1,0,0],[43475102870946,74337095950616,54315914476053,24519372233541,7731331712694,1814101295337,328733125989,47071231656,5401175478,500461210,37539412,2274266,110463,4244,127,3,1,1,1,0,0,0],[47598072214700,77972333735474,53799685179852,22805996259968,6717898027700,1464528304884,245055372891,32171517017,3356217238,279883975,18660221,989071,41170,1318,32,1,1,1,0,0,0,0],[39232640568001,61471725984577,39913490690668,15820950074510,4331952639252,872277266003,133842009742,15976992319,1500208883,111204383,6486780,294662,10219,262,5,1,1,0,0,0,0,0],[25256614261313,37783683744278,22995310397451,8481665034215,2146242273824,396424640333,55319844921,5944538891,496196725,32182205,1608865,60889,1689,33,1,1,0,0,0,0,0,0],[13001240417142,18533647246999,10525098655612,3592083284263,834317763188,140202750608,17616177598,1683033058,122931197,6833555,284637,8616,180,3,1,0,0,0,0,0,0,0],[5433744967963,7364981024064,3882422316425,1217942767783,257558399269,38987185102,4356489477,364272174,22806903,1056382,35193,799,12,1,0,0,0,0,0,0,0,0],[1861400769923,2392974565341,1163826678000,332963304799,63480613282,8549967492,836416564,59961067,3128493,115907,2896,44,1,0,0,0,0,0,0,0,0,0],[525285911098,638699947337,284530652275,73533034921,12486667301,1473226436,123607155,7386130,308294,8565,143,2,0,0,0,0,0,0,0,0,0,0],[122263528736,140145549108,56690774775,13079710291,1947999344,197257041,13801336,659927,20658,383,4,0,0,0,0,0,0,0,0,0,0,0],[23414458221,25203413189,9158875319,1858567239,237917037,20107146,1126329,40404,844,8,0,0,0,0,0,0,0,0,0,0,0,0],[3666045971,3688146358,1187876048,207905153,22252136,1507196,63378,1517,16,0,0,0,0,0,0,0,0,0,0,0,0,0],[464149325,433824370,121675500,17882706,1537379,78268,2197,27,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[46712150,40248091,9596956,1139214,73822,2513,36,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[3641219,2861349,560216,50492,2196,38,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[211205,149019,22670,1385,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[8536,5275,563,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[213,111,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[3,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[2090706122283,3833319160270,3287140256354,1766379324766,669981656503,191175453100,42657710478,7632113214,1113291317,133856199,13354529,1109067,76673,4399,209,9,1,1,1,1,1,1],[10698082778791,18784626290832,15353418052765,7832370378924,2809557679710,755216341245,158078459996,26407901064,3577908153,397163647,36325679,2742671,170652,8703,361,12,1,1,1,1,1,0],[25972863725788,43599611911800,33886614517634,16364819105583,5533391519068,1395856506121,272885426809,42350762884,5298234263,539227387,44841435,3047309,168549,7522,267,8,1,1,1,1,0,0],[39774666560175,63712903421865,46966745075435,21403970453755,6796664203051,1602085567820,291061453394,41719567493,4786109163,442934529,33155993,2003067,96950,3709,110,3,1,1,1,0,0,0],[43081543369353,65719598050656,45816373772665,19633420690236,5830181184636,1277787904365,214481118351,28198714066,2942186942,245133426,16314182,862529,35788,1141,27,1,1,1,0,0,0,0],[35074184784269,50842025074066,33411978762069,13408704899220,3705511030096,750779134317,115639073253,13831518351,1299509341,96276741,5608034,254193,8791,225,4,1,1,0,0,0,0,0],[22263175146743,30592609930706,18882234835412,7063575199276,1806393762388,336068282200,47113445290,5076011679,424178315,27510425,1374014,51914,1437,28,1,1,0,0,0,0,0,0],[11277702990920,14652384911642,8458191447201,2933509180335,689642720630,116866745868,14765471645,1415485182,103576347,5761129,239892,7254,151,2,1,0,0,0,0,0,0,0],[4628233049133,5669073243507,3045809967273,973176917370,208663230824,31894984545,3587704711,301294930,18914160,877318,29242,664,10,1,0,0,0,0,0,0,0,0],[1553035518604,1787753334850,888886780970,259670052436,50295647662,6851199136,675573116,48697158,2550274,94717,2370,36,1,0,0,0,0,0,0,0,0,0],[428134979412,461534548202,210934277355,55822607782,9651961451,1153838787,97733854,5880508,246697,6880,115,1,0,0,0,0,0,0,0,0,0,0],[97050244526,97590311253,40661478128,9637657076,1465265977,150658397,10661600,514221,16206,302,3,0,0,0,0,0,0,0,0,0,0,0],[18038508404,16845151975,6333650862,1325087090,173665069,14940234,848397,30765,648,7,0,0,0,0,0,0,0,0,0,0,0,0],[2730464562,2356131344,789086610,142949720,15716325,1086806,46457,1127,12,0,0,0,0,0,0,0,0,0,0,0,0,0],[332730427,263791863,77347365,11816651,1047467,54635,1564,20,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[32067007,23204483,5816042,720896,48374,1694,25,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[2379737,1559726,322560,30493,1380,25,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[130519,76778,12370,796,19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[4948,2584,291,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[115,53,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t0_22 : List (List (List Nat)) := [[[1702761311280,3407959482257,3045169295560,1709752484999,680944983996,205077471970,48545063170,9262404840,1448833868,187930723,20364438,1851193,141360,9056,485,22,1,1,1,1,1,1,1],[9206521761085,17748923957724,15136344530234,8082134083562,3051313383181,868224599038,193479327808,34613920166,5053844596,608745538,60890818,5073794,352202,20305,966,38,2,1,1,1,1,1,0],[23709627608889,43975418229525,35711582947162,18086063227840,6453159872226,1728891553624,361288904463,60336171602,8180951958,909645595,83406072,6317835,394674,20223,842,29,1,1,1,1,1,0,0],[38678201358294,68928140129810,53169381297212,25464939841339,8557862266314,2150448276371,419542041935,65071091182,8145007807,830202713,69200314,4717302,261919,11742,419,12,1,1,1,1,0,0,0],[44836747575478,76666189985397,56018438662778,25288337235411,7973958921817,1871078898052,339068562066,48553028804,5571469577,516270845,38728137,2346499,113984,4379,131,3,1,1,1,0,0,0,0],[39270948980539,64332003212109,44388600284756,18816864060727,5542933959118,1208409513235,202205554697,26547025304,2769577730,230975176,15400457,816359,33985,1088,26,1,1,1,0,0,0,0,0],[26974103493541,42264830639575,27442786383836,10877949468679,2978555296951,599771528663,92031248306,10986319632,1031636515,76474899,4461219,202667,7030,180,4,1,1,0,0,0,0,0,0],[14884239145223,22266903143820,13551868899118,4998578934776,1264885207503,233637016826,32604136291,3503670265,292466039,18969584,948390,35896,996,20,1,1,0,0,0,0,0,0,0],[6704143245228,9557035619955,5427408792003,1852327832466,430238590296,72300686925,9084636180,867962326,63399477,3524434,146811,4444,93,2,1,0,0,0,0,0,0,0,0],[2490601651442,3375827935035,1779570396123,558269602391,118058907970,17871144658,1996992494,166984929,10455189,484289,16135,367,6,1,0,0,0,0,0,0,0,0,0],[767868009623,987161671996,480111318036,137358122994,26188136586,3527238858,345065604,24737690,1290739,47822,1195,19,1,0,0,0,0,0,0,0,0,0,0],[196992192211,239526495448,106706015578,27576956602,4682906594,552516059,46358255,2770196,115631,3213,54,1,0,0,0,0,0,0,0,0,0,0,0],[42030154807,48177774367,19488693914,4496474703,669680387,67813679,4744752,226881,7103,132,2,0,0,0,0,0,0,0,0,0,0,0,0],[7429943953,7997681946,2906361374,589778776,75498933,6380744,357432,12822,268,3,0,0,0,0,0,0,0,0,0,0,0,0,0],[1080224992,1086745482,350020371,61261916,6556939,444125,18676,447,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[127646967,119308176,33462758,4918070,422811,21526,605,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[12043528,10377024,2474362,293723,19034,648,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[883572,694336,135943,12253,533,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[48404,34153,5196,318,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1854,1146,123,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[44,23,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[1609376875756,3076444806181,2762159231633,1559703399568,623802312923,188354394310,44641556898,8518919636,1331563601,172463487,18648192,1690475,128650,8209,438,20,1,1,1,1,1,1,1],[8652035244365,15864397374622,13605320140755,7311918371251,2773839543375,791656555478,176687487197,31621105605,4614128680,555006616,55399307,4603585,318492,18289,866,34,2,1,1,1,1,1,0],[22128891289078,38858212441052,31763631115778,16206066465444,5814274387073,1563208383709,327282561674,54690060312,7412277296,823130371,75322520,5690370,354314,18085,750,25,1,1,1,1,1,0,0],[35808089985949,60113628563051,46726756983526,22568882088547,7632469841461,1925766500426,376572411324,58459294305,7315940494,744877451,61972569,4213904,233234,10417,370,11,1,1,1,1,0,0,0],[41120542256197,65873453690207,48564898525804,22135501681942,7030188161656,1657474082563,301197330903,43184669691,4955838145,458822171,34361205,2077024,100596,3852,114,3,1,1,1,0,0,0,0],[35627564076704,54352770348057,37896395596506,16241920888167,4823923332125,1057468116763,177542568877,23348808259,2436956498,203116968,13523971,715391,29702,948,23,1,1,1,0,0,0,0,0],[24169656495498,35037921725905,23028687466408,9243127231948,2554803911992,517739915751,79764204606,9543185455,896895572,66473010,3873676,175670,6079,156,3,1,1,0,0,0,0,0,0],[13149350414938,18070357236925,11154650671450,4173427801300,1067476353847,198638232553,27853696707,3001776567,250922548,16279650,813431,30749,852,17,1,1,0,0,0,0,0,0,0],[5828209011658,7572793953196,4371983717222,1516543094284,356589807883,60439999188,7638039638,732411473,53609554,2982914,124258,3759,79,1,1,0,0,0,0,0,0,0,0],[2126041090331,2604368382948,1399417587071,447201399494,95903540827,14662194474,1649653186,138573557,8701692,403757,13463,306,5,1,0,0,0,0,0,0,0,0,0],[642063397630,739161168535,367564449225,107393123543,20804741760,2834559138,279568970,20157200,1055937,39231,982,15,1,0,0,0,0,0,0,0,0,0,0],[160910188354,173477903988,79294768117,20988244130,3629602161,433985137,36768072,2212831,92858,2591,44,1,0,0,0,0,0,0,0,0,0,0,0],[33435670875,33624889466,14011915694,3321666135,505101769,51944738,3676761,177378,5592,105,1,0,0,0,0,0,0,0,0,0,0,0,0],[5736543436,5357611882,2014719206,421577253,55261672,4755045,270079,9796,207,2,0,0,0,0,0,0,0,0,0,0,0,0,0],[806303438,695852595,233083672,42232403,4644016,321204,13734,334,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[91703647,72715166,21324832,3258470,288896,15072,432,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[8285480,5996819,1503357,186377,12509,439,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[578699,379395,78479,7421,336,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[29976,17640,2843,183,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1077,563,64,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[24,11,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t0_23 : List (List (List Nat)) := [[[1296853860756,2691572603255,2514799336382,1481176982112,620629737916,197233991753,49425319484,10018693856,1671537856,232307217,27111035,2670120,222462,15680,933,47,2,1,1,1,1,1,1,1],[7343572607647,14697798323524,13133318696113,7373993283915,2936902538816,884515403187,209384641758,39952021958,6249604235,810690773,87853526,7986843,609950,39080,2092,93,4,1,1,1,1,1,1,0],[19852620282470,38273503909115,32640137140287,17428618987261,6580079471344,1872343754110,417252967213,74649985563,10899793621,1312967120,131339944,10944891,759824,43810,2085,81,3,1,1,1,1,1,0,0],[34084307004284,63218383263286,51338941561544,26000838222153,9277320577146,2485572120382,519426066660,86748079545,11762565988,1307947883,119933561,9085363,567612,29088,1211,41,2,1,1,1,1,0,0,0],[41701926459308,74317284672440,57326963575793,27456492616142,9227286624829,2318705309086,452378286088,70165944176,8783036329,895273614,74628142,5087645,282505,12666,452,13,1,1,1,1,0,0,0,0],[38673447212502,66128073172643,48318865570510,21812763186903,6878127795465,1613970513661,292482578200,41883206947,4806258658,445381373,33411982,2024521,98351,3779,113,3,1,1,1,0,0,0,0,0],[28227211366446,46240940636526,31906156001183,13525539640893,3984303887137,868627541581,145351948980,19083320459,1990968532,166047352,11071842,586938,24436,783,19,1,1,1,0,0,0,0,0,0],[16618657529553,26039394535257,16907645440725,6702023584592,1835141573375,369535330111,56703927764,6769235310,635661512,47122984,2749069,124893,4332,111,2,1,1,0,0,0,0,0,0,0],[8023850395697,12003798032322,7305685616010,2694709932369,681900802627,125955605488,17577443075,1888926649,157680611,10227613,511353,19355,537,11,1,1,0,0,0,0,0,0,0,0],[3212522930562,4579612156366,2600762688826,887624828010,206169884665,34646840207,4353468364,415946017,30383093,1689073,70361,2130,45,1,1,0,0,0,0,0,0,0,0,0],[1074110834335,1455886641075,767476198016,240766943126,50916155146,7707511337,861280103,72019969,4509383,208883,6960,158,3,1,0,0,0,0,0,0,0,0,0,0],[301049667582,387027840316,188234036096,53853439957,10267562893,1382936564,135292841,9699279,506090,18752,469,8,1,0,0,0,0,0,0,0,0,0,0,0],[70796459049,86083192104,38349156452,9910964356,1683016913,198573910,16661333,995635,41560,1155,20,1,0,0,0,0,0,0,0,0,0,0,0,0],[13943152667,15982656523,6465273673,1491690730,222165889,22497337,1574100,75271,2357,44,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[2288761251,2463663069,895300022,181681366,23257606,1965619,110110,3950,83,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[310574409,312450731,100634916,17613596,1885217,127694,5370,129,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[34405907,32158445,9019618,1325632,113967,5803,163,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[3055253,2632502,627713,74514,4829,165,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[211696,166358,32571,2936,128,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[10987,7752,1180,73,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[400,247,27,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[10,5,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[1235162178099,2457934104783,2306076378476,1365159727167,574185628046,182902308331,45886104372,9302890308,1551160587,215302104,25079631,2464100,204695,14377,852,43,2,1,1,1,1,1,1,1],[6959531610204,13304287169335,11946101312457,6746310983951,2698543395775,814944668173,193185695899,36873891927,5765191983,746945592,80797175,7327740,557974,35626,1900,84,4,1,1,1,1,1,1,0],[18701778668010,34293423388657,29412578407929,15808996396592,5998102678373,1712144966364,382202615043,68417017497,9986054818,1201548166,119981011,9974749,690466,39675,1881,73,3,1,1,1,1,1,0,0],[31881688500268,55987226822026,45769384983263,23354614276288,8380143831236,2253434613306,471884470342,78871578113,10692525960,1187775719,108730861,8217907,511964,26149,1085,36,1,1,1,1,1,0,0,0],[38686533680341,64949743267166,50490576735131,24389681915738,8249413101890,2081777874249,407159177414,63222004227,7914076633,806027545,67084640,4563472,252712,11294,402,12,1,1,1,1,0,0,0,0],[35537245575063,56932740990828,41977389586323,19135273436848,6078197615567,1433269117541,260505513338,37358855167,4288395415,397149782,29753131,1799231,87185,3340,99,3,1,1,1,0,0,0,0,0],[25656723464655,39143889886080,27294949536793,11699703060772,3475368117664,761975164831,127955892318,16831368854,1757171504,146501342,9757743,516373,21449,685,17,1,1,1,0,0,0,0,0,0],[14918357745537,21627998045318,14216407754238,5706806653524,1577592820252,319758290768,49272158269,5896336504,554293752,41093103,2395476,108676,3763,97,2,1,1,0,0,0,0,0,0,0],[7101544308759,9759840959716,6025251558537,2254581839899,576759100574,107342406318,15054751319,1622791112,135684570,8805573,440122,16644,462,9,1,1,0,0,0,0,0,0,0,0],[2797861132435,3635588765584,2099137479246,728234584464,171257040595,29031908437,3669560217,351948219,25767337,1434122,59759,1809,38,1,1,0,0,0,0,0,0,0,0,0],[918551428155,1125283951174,604716012426,193268851397,41453020516,6338571925,713287678,59929675,3764144,174702,5827,133,2,1,0,0,0,0,0,0,0,0,0,0],[252183723096,290340081534,144393223402,42193437769,8175108842,1114004544,109892666,7924967,415245,15432,387,6,1,0,0,0,0,0,0,0,0,0,0,0],[57934157538,62463413366,28554403527,7558935676,1307393960,156347874,13248451,797496,33473,934,16,1,0,0,0,0,0,0,0,0,0,0,0,0],[11112182304,11175927228,4657678513,1104295337,167946696,17274420,1222936,59010,1861,35,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1770330078,1653535351,621883870,130146062,17062473,1468392,83417,3027,64,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[232240113,200448051,67151142,12168833,1338327,92581,3959,97,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[24762421,19637616,5759864,880248,78055,4073,117,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[2105671,1524291,382190,47389,3181,112,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[138898,91083,18844,1783,81,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[6816,4013,647,42,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[233,122,14,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[5,3,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t0 : List (List (List (List Nat))) := [t0_0, t0_1, t0_2, t0_3, t0_4, t0_5, t0_6, t0_7, t0_8, t0_9, t0_10, t0_11, t0_12, t0_13, t0_14, t0_15, t0_16, t0_17, t0_18, t0_19, t0_20, t0_21, t0_22, t0_23]
def wM : List (List Nat) := [[0,3,6],[0,3,6],[0,3,6],[0,3,6],[0,3,6],[0,4,5],[0,4,5],[0,4,5],[0,4,5],[0,4,5],[0,5,4],[0,5,4],[0,5,4],[0,5,4],[0,5,4],[0,6,3],[0,6,3],[0,6,3],[0,6,3],[0,6,3],[0,7,2],[0,7,2],[0,7,2],[0,7,2],[0,7,2],[0,7,2],[0,8,1],[0,8,1],[0,8,1],[0,8,1],[0,8,1],[0,8,1],[0,8,1],[0,8,1],[1,2,6],[1,2,6],[1,2,6],[1,2,6],[1,2,6],[1,2,6],[1,2,6],[1,3,5],[1,3,5],[1,3,5],[1,3,5],[1,3,5],[1,4,4],[1,4,4],[1,4,4],[1,4,4],[1,4,4],[1,5,3],[1,5,3],[1,5,3],[1,5,3],[1,5,3],[1,6,2],[1,6,2],[1,6,2],[1,6,2],[1,6,2],[1,7,1],[1,7,1],[1,7,1],[1,7,1],[1,7,1],[1,7,1],[1,7,1],[1,8,0],[1,8,0],[1,8,0],[1,8,0],[1,8,0],[1,8,0],[1,8,0],[1,8,0],[1,8,0],[2,1,6],[2,1,6],[2,1,6],[2,1,6],[2,1,6],[2,1,6],[2,1,6],[2,2,5],[2,2,5],[2,2,5],[2,2,5],[2,2,5],[2,2,5],[2,3,4],[2,3,4],[2,3,4],[2,3,4],[2,4,3],[2,4,3],[2,4,3],[2,4,3],[2,5,2],[2,5,2],[2,5,2],[2,5,2],[2,5,2],[2,6,1],[2,6,1],[2,6,1],[2,6,1],[2,6,1],[2,7,0],[2,7,0],[2,7,0],[2,7,0],[2,7,0],[2,7,0],[2,7,0],[3,0,6],[3,0,6],[3,0,6],[3,0,6],[3,0,6],[3,0,6],[3,1,5],[3,1,5],[3,1,5],[3,1,5],[3,1,5],[3,1,5],[3,2,4],[3,2,4],[3,2,4],[3,2,4],[3,3,3],[3,3,3],[3,3,3],[3,3,3],[3,4,2],[3,4,2],[3,4,2],[3,4,2],[3,5,1],[3,5,1],[3,5,1],[3,5,1],[3,5,1],[3,6,0],[3,6,0],[3,6,0],[3,6,0],[3,6,0],[3,6,0],[4,0,5],[4,0,5],[4,0,5],[4,0,5],[4,0,5],[4,0,5],[4,1,4],[4,1,4],[4,1,4],[4,1,4],[4,1,4],[4,2,3],[4,2,3],[4,2,3],[4,2,3],[4,3,2],[4,3,2],[4,3,2],[4,3,2],[4,4,1],[4,4,1],[4,4,1],[4,4,1],[4,5,0],[4,5,0],[4,5,0],[4,5,0],[4,5,0],[5,0,4],[5,0,4],[5,0,4],[5,0,4],[5,0,4],[5,1,3],[5,1,3],[5,1,3],[5,1,3],[5,1,3],[5,2,2],[5,2,2],[5,2,2],[5,2,2],[5,2,2],[5,3,1],[5,3,1],[5,3,1],[5,3,1],[5,4,0],[5,4,0],[5,4,0],[5,4,0],[5,4,0],[6,0,3],[6,0,3],[6,0,3],[6,0,3],[6,0,3],[6,0,3],[6,1,2],[6,1,2],[6,1,2],[6,1,2],[6,1,2],[6,2,1],[6,2,1],[6,2,1],[6,2,1],[6,2,1],[6,3,0],[6,3,0],[6,3,0],[6,3,0],[6,3,0],[7,0,2],[7,0,2],[7,0,2],[7,0,2],[7,0,2],[7,0,2],[7,1,1],[7,1,1],[7,1,1],[7,1,1],[7,1,1],[7,1,1],[7,2,0],[7,2,0],[7,2,0],[7,2,0],[7,2,0],[7,2,0],[8,0,1],[8,0,1],[8,0,1],[8,0,1],[8,0,1],[8,0,1],[8,0,1],[8,1,0],[8,1,0],[8,1,0],[8,1,0],[8,1,0],[8,1,0],[8,1,0]]
def w1 : List (List Nat) := [[0,0,5,4],[0,0,5,4],[0,0,6,3],[0,0,6,3],[0,0,7,2],[0,0,7,2],[0,0,7,2],[0,1,4,4],[0,1,4,4],[0,1,5,3],[0,1,5,3],[0,1,6,2],[0,1,6,2],[0,1,7,1],[0,1,7,1],[0,1,7,1],[0,2,3,4],[0,2,4,3],[0,2,5,2],[0,2,6,1],[0,2,6,1],[0,2,7,0],[0,2,7,0],[0,2,7,0],[0,3,2,4],[0,3,3,3],[0,3,4,2],[0,3,5,1],[0,3,6,0],[0,3,6,0],[0,4,1,4],[0,4,1,4],[0,4,2,3],[0,4,3,2],[0,4,4,1],[0,4,5,0],[0,4,5,0],[0,5,0,4],[0,5,0,4],[0,5,1,3],[0,5,1,3],[0,5,2,2],[0,5,3,1],[0,5,4,0],[0,5,4,0],[0,6,0,3],[0,6,0,3],[0,6,1,2],[0,6,1,2],[0,6,2,1],[0,6,2,1],[0,6,3,0],[0,6,3,0],[0,7,0,2],[0,7,0,2],[0,7,1,1],[0,7,1,1],[0,7,2,0],[0,7,2,0],[1,0,4,4],[1,0,4,4],[1,0,5,3],[1,0,5,3],[1,0,6,2],[1,0,6,2],[1,0,7,1],[1,0,7,1],[1,0,7,1],[1,1,3,4],[1,1,3,4],[1,1,4,3],[1,1,5,2],[1,1,5,2],[1,1,6,1],[1,1,6,1],[1,1,7,0],[1,1,7,0],[1,1,7,0],[1,2,2,4],[1,2,3,3],[1,2,4,2],[1,2,5,1],[1,2,6,0],[1,2,6,0],[1,3,1,4],[1,3,1,4],[1,3,2,3],[1,3,3,2],[1,3,4,1],[1,3,5,0],[1,3,5,0],[1,4,0,4],[1,4,0,4],[1,4,1,3],[1,4,2,2],[1,4,3,1],[1,4,4,0],[1,5,0,3],[1,5,0,3],[1,5,1,2],[1,5,2,1],[1,5,3,0],[1,6,0,2],[1,6,0,2],[1,6,1,1],[1,6,1,1],[1,6,2,0],[1,6,2,0],[1,7,0,1],[1,7,0,1],[1,7,1,0],[1,7,1,0],[2,0,3,4],[2,0,3,4],[2,0,4,3],[2,0,4,3],[2,0,5,2],[2,0,5,2],[2,0,6,1],[2,0,6,1],[2,0,7,0],[2,0,7,0],[2,0,7,0],[2,1,2,4],[2,1,3,3],[2,1,4,2],[2,1,5,1],[2,1,6,0],[2,1,6,0],[2,2,1,4],[2,2,1,4],[2,2,2,3],[2,2,3,2],[2,2,4,1],[2,2,5,0],[2,2,5,0],[2,3,0,4],[2,3,0,4],[2,3,1,3],[2,3,2,2],[2,3,3,1],[2,3,4,0],[2,4,0,3],[2,4,0,3],[2,4,1,2],[2,4,2,1],[2,4,3,0],[2,5,0,2],[2,5,0,2],[2,5,1,1],[2,5,2,0],[2,6,0,1],[2,6,0,1],[2,6,1,0],[2,6,1,0],[2,7,0,0],[2,7,0,0],[3,0,2,4],[3,0,2,4],[3,0,3,3],[3,0,4,2],[3,0,5,1],[3,0,5,1],[3,0,6,0],[3,0,6,0],[3,1,1,4],[3,1,1,4],[3,1,2,3],[3,1,3,2],[3,1,4,1],[3,1,5,0],[3,1,5,0],[3,2,0,4],[3,2,0,4],[3,2,1,3],[3,2,2,2],[3,2,3,1],[3,2,4,0],[3,3,0,3],[3,3,0,3],[3,3,1,2],[3,3,2,1],[3,3,3,0],[3,4,0,2],[3,4,1,1],[3,4,2,0],[3,5,0,1],[3,5,0,1],[3,5,1,0],[3,6,0,0],[3,6,0,0],[4,0,1,4],[4,0,1,4],[4,0,2,3],[4,0,3,2],[4,0,4,1],[4,0,5,0],[4,0,5,0],[4,1,0,4],[4,1,0,4],[4,1,1,3],[4,1,2,2],[4,1,3,1],[4,1,4,0],[4,2,0,3],[4,2,0,3],[4,2,1,2],[4,2,2,1],[4,2,3,0],[4,3,0,2],[4,3,1,1],[4,3,2,0],[4,4,0,1],[4,4,1,0],[4,5,0,0],[4,5,0,0],[5,0,0,4],[5,0,0,4],[5,0,1,3],[5,0,1,3],[5,0,2,2],[5,0,3,1],[5,0,4,0],[5,0,4,0],[5,1,0,3],[5,1,0,3],[5,1,1,2],[5,1,2,1],[5,1,3,0],[5,2,0,2],[5,2,0,2],[5,2,1,1],[5,2,2,0],[5,3,0,1],[5,3,0,1],[5,3,1,0],[5,4,0,0],[5,4,0,0],[6,0,0,3],[6,0,0,3],[6,0,1,2],[6,0,1,2],[6,0,2,1],[6,0,2,1],[6,0,3,0],[6,0,3,0],[6,1,0,2],[6,1,0,2],[6,1,1,1],[6,1,2,0],[6,2,0,1],[6,2,0,1],[6,2,1,0],[6,3,0,0],[6,3,0,0]]
def w0 : List (List Nat) := [[0,0,1,8],[0,0,1,8],[0,0,1,8],[0,0,1,8],[0,0,1,8],[0,0,2,7],[0,0,2,7],[0,0,2,7],[0,0,3,6],[0,0,3,6],[0,0,4,5],[0,0,4,5],[0,0,5,4],[0,0,5,4],[0,0,6,3],[0,0,6,3],[0,0,7,2],[0,0,7,2],[0,0,7,2],[0,0,8,1],[0,0,8,1],[0,0,8,1],[0,0,8,1],[0,0,8,1],[0,0,8,1],[0,1,0,8],[0,1,0,8],[0,1,0,8],[0,1,0,8],[0,1,0,8],[0,1,1,7],[0,1,1,7],[0,1,1,7],[0,1,2,6],[0,1,2,6],[0,1,3,5],[0,1,4,4],[0,1,5,3],[0,1,6,2],[0,1,6,2],[0,1,7,1],[0,1,7,1],[0,1,7,1],[0,1,8,0],[0,1,8,0],[0,1,8,0],[0,1,8,0],[0,1,8,0],[0,2,0,7],[0,2,0,7],[0,2,0,7],[0,2,1,6],[0,2,1,6],[0,2,2,5],[0,2,3,4],[0,2,4,3],[0,2,5,2],[0,2,6,1],[0,2,6,1],[0,2,7,0],[0,2,7,0],[0,2,7,0],[0,3,0,6],[0,3,0,6],[0,3,1,5],[0,3,1,5],[0,3,2,4],[0,3,3,3],[0,3,4,2],[0,3,5,1],[0,3,6,0],[0,3,6,0],[0,4,0,5],[0,4,0,5],[0,4,1,4],[0,4,2,3],[0,4,3,2],[0,4,4,1],[0,4,5,0],[0,4,5,0],[0,5,0,4],[0,5,0,4],[0,5,1,3],[0,5,1,3],[0,5,2,2],[0,5,3,1],[0,5,3,1],[0,5,4,0],[0,5,4,0],[0,6,0,3],[0,6,0,3],[0,6,0,3],[0,6,1,2],[0,6,1,2],[0,6,2,1],[0,6,2,1],[0,6,3,0],[0,6,3,0],[0,6,3,0],[1,0,0,8],[1,0,0,8],[1,0,0,8],[1,0,0,8],[1,0,0,8],[1,0,1,7],[1,0,1,7],[1,0,2,6],[1,0,2,6],[1,0,3,5],[1,0,4,4],[1,0,5,3],[1,0,6,2],[1,0,6,2],[1,0,7,1],[1,0,7,1],[1,0,8,0],[1,0,8,0],[1,0,8,0],[1,0,8,0],[1,0,8,0],[1,1,0,7],[1,1,0,7],[1,1,1,6],[1,1,2,5],[1,1,3,4],[1,1,4,3],[1,1,5,2],[1,1,6,1],[1,1,7,0],[1,1,7,0],[1,2,0,6],[1,2,0,6],[1,2,1,5],[1,2,2,4],[1,2,3,3],[1,2,4,2],[1,2,5,1],[1,2,6,0],[1,3,0,5],[1,3,1,4],[1,3,2,3],[1,3,3,2],[1,3,4,1],[1,3,5,0],[1,4,0,4],[1,4,1,3],[1,4,2,2],[1,4,3,1],[1,4,4,0],[1,5,0,3],[1,5,1,2],[1,5,2,1],[1,5,3,0],[1,6,0,2],[1,6,0,2],[1,6,1,1],[1,6,1,1],[1,6,2,0],[1,6,2,0],[2,0,0,7],[2,0,0,7],[2,0,0,7],[2,0,1,6],[2,0,2,5],[2,0,3,4],[2,0,4,3],[2,0,5,2],[2,0,6,1],[2,0,7,0],[2,0,7,0],[2,1,0,6],[2,1,0,6],[2,1,1,5],[2,1,2,4],[2,1,3,3],[2,1,4,2],[2,1,5,1],[2,1,6,0],[2,2,0,5],[2,2,1,4],[2,2,2,3],[2,2,3,2],[2,2,4,1],[2,2,5,0],[2,3,0,4],[2,3,1,3],[2,3,2,2],[2,3,3,1],[2,3,4,0],[2,4,0,3],[2,4,1,2],[2,4,2,1],[2,4,3,0],[2,5,0,2],[2,5,1,1],[2,5,2,0],[2,6,0,1],[2,6,0,1],[2,6,1,0],[2,6,1,0],[3,0,0,6],[3,0,0,6],[3,0,1,5],[3,0,2,4],[3,0,3,3],[3,0,4,2],[3,0,5,1],[3,0,6,0],[3,0,6,0],[3,1,0,5],[3,1,1,4],[3,1,2,3],[3,1,3,2],[3,1,4,1],[3,1,5,0],[3,2,0,4],[3,2,1,3],[3,2,2,2],[3,2,3,1],[3,2,4,0],[3,3,0,3],[3,3,1,2],[3,3,2,1],[3,3,3,0],[3,4,0,2],[3,4,1,1],[3,4,2,0],[3,5,0,1],[3,5,1,0],[3,6,0,0],[3,6,0,0],[4,0,0,5],[4,0,0,5],[4,0,1,4],[4,0,2,3],[4,0,3,2],[4,0,4,1],[4,0,5,0],[4,0,5,0],[4,1,0,4],[4,1,1,3],[4,1,2,2],[4,1,3,1],[4,1,4,0],[4,2,0,3],[4,2,1,2],[4,2,2,1],[4,2,3,0],[4,3,0,2],[4,3,1,1],[4,3,2,0],[4,4,0,1],[4,4,1,0],[4,5,0,0],[4,5,0,0]]
def wL : List (List Nat) := [[0,1,19],[0,1,19],[0,1,19],[0,2,18],[0,2,18],[0,2,18],[0,3,17],[0,3,17],[0,3,17],[0,4,16],[0,4,16],[0,5,15],[0,5,15],[0,6,14],[0,6,14],[0,7,13],[0,7,13],[0,8,12],[0,8,12],[0,9,11],[0,10,10],[0,11,9],[0,12,8],[0,13,7],[1,0,19],[1,0,19],[1,0,19],[1,0,19],[1,1,18],[1,1,18],[1,1,18],[1,2,17],[1,2,17],[1,2,17],[1,3,16],[1,3,16],[1,3,16],[1,4,15],[1,4,15],[1,4,15],[1,5,14],[1,5,14],[1,6,13],[1,6,13],[1,7,12],[1,7,12],[1,8,11],[1,8,11],[1,9,10],[1,9,10],[1,10,9],[1,11,8],[1,12,7],[1,13,6],[1,14,5],[2,0,18],[2,0,18],[2,0,18],[2,1,17],[2,1,17],[2,1,17],[2,2,16],[2,2,16],[2,2,16],[2,3,15],[2,3,15],[2,3,15],[2,4,14],[2,4,14],[2,4,14],[2,5,13],[2,5,13],[2,6,12],[2,6,12],[2,7,11],[2,7,11],[2,8,10],[2,8,10],[2,9,9],[2,9,9],[2,10,8],[2,10,8],[2,11,7],[2,12,6],[2,13,5],[2,14,4],[3,0,17],[3,0,17],[3,0,17],[3,1,16],[3,1,16],[3,1,16],[3,2,15],[3,2,15],[3,2,15],[3,3,14],[3,3,14],[3,3,14],[3,4,13],[3,4,13],[3,5,12],[3,5,12],[3,6,11],[3,6,11],[3,7,10],[3,7,10],[3,8,9],[3,8,9],[3,9,8],[3,9,8],[3,10,7],[3,10,7],[3,11,6],[3,11,6],[3,12,5],[3,12,5],[3,13,4],[3,13,4],[3,14,3],[3,14,3],[4,0,16],[4,0,16],[4,1,15],[4,1,15],[4,2,14],[4,2,14],[4,3,13],[4,3,13],[4,4,12],[4,4,12],[4,5,11],[4,5,11],[4,6,10],[4,6,10],[4,7,9],[4,7,9],[4,8,8],[4,8,8],[4,9,7],[4,9,7],[4,10,6],[4,10,6],[4,11,5],[4,11,5],[4,12,4],[4,12,4],[4,13,3],[4,13,3],[4,14,2],[4,14,2],[5,0,15],[5,1,14],[5,2,13],[5,2,13],[5,3,12],[5,3,12],[5,4,11],[5,4,11],[5,5,10],[5,5,10],[5,6,9],[5,6,9],[5,7,8],[5,7,8],[5,8,7],[5,8,7],[5,9,6],[5,9,6],[5,10,5],[5,10,5],[5,11,4],[5,11,4],[5,12,3],[5,12,3],[5,13,2],[5,13,2],[5,14,1],[5,14,1],[6,1,13],[6,2,12],[6,3,11],[6,4,10],[6,4,10],[6,5,9],[6,5,9],[6,6,8],[6,6,8],[6,7,7],[6,7,7],[6,8,6],[6,8,6],[6,9,5],[6,9,5],[6,10,4],[6,10,4],[6,11,3],[6,11,3],[6,12,2],[6,12,2],[6,13,1],[6,13,1],[6,14,0],[7,2,11],[7,3,10],[7,4,9],[7,5,8],[7,6,7],[7,6,7],[7,7,6],[7,7,6],[7,8,5],[7,8,5],[7,9,4],[7,9,4],[7,10,3],[7,10,3],[7,11,2],[7,11,2],[7,12,1],[7,12,1],[7,13,0],[7,13,0],[7,13,0],[8,4,8],[8,5,7],[8,6,6],[8,7,5],[8,7,5],[8,8,4],[8,8,4],[8,9,3],[8,9,3],[8,10,2],[8,10,2],[8,11,1],[8,11,1],[8,11,1],[8,12,0],[8,12,0],[8,12,0],[9,4,7],[9,5,6],[9,6,5],[9,7,4],[9,7,4],[9,8,3],[9,8,3],[9,9,2],[9,9,2],[9,10,1],[9,10,1],[9,10,1],[9,11,0],[9,11,0],[9,11,0]]
def hM : List (List (List Nat)) := [[[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[77,0,231],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[150,0,450],[150,0,450],[150,0,450],[150,0,450],[150,0,450],[150,0,450],[150,0,450],[150,0,450],[150,0,450],[150,0,450],[150,0,450],[150,0,450],[150,0,450],[150,0,450],[150,0,450],[150,0,450],[150,0,450],[150,0,450],[150,0,450],[150,0,450],[150,0,450],[150,0,450],[150,0,450],[150,0,450],[150,0,450],[150,0,450],[150,0,450],[150,0,450],[178,0,534],[178,0,534],[178,0,534],[178,0,534],[178,0,534],[178,0,534],[178,0,534],[178,0,534],[178,0,534],[178,0,534],[178,0,534],[178,0,534],[178,0,534],[178,0,534],[178,0,534],[178,0,534],[178,0,534],[178,0,534],[178,0,534],[178,0,534],[178,0,534],[178,0,534],[178,0,534],[178,0,534],[202,0,606],[202,0,606],[202,0,606],[202,0,606],[202,0,606],[202,0,606],[202,0,606],[202,0,606],[202,0,606],[202,0,606],[202,0,606],[202,0,606],[202,0,606],[202,0,606],[202,0,606],[202,0,606],[202,0,606],[202,0,606],[202,0,606],[202,0,606],[202,0,606],[223,0,669],[223,0,669],[223,0,669],[223,0,669],[223,0,669],[223,0,669],[223,0,669],[223,0,669],[223,0,669],[223,0,669],[223,0,669],[223,0,669],[223,0,669],[223,0,669],[223,0,669],[223,0,669],[223,0,669],[223,0,669],[241,0,723],[241,0,723],[241,0,723],[241,0,723],[241,0,723],[241,0,723],[241,0,723],[241,0,723],[241,0,723],[241,0,723],[241,0,723],[241,0,723],[241,0,723],[241,0,723]],[[114,0,1134],[114,0,1134],[114,0,1134],[114,0,1134],[114,0,1134],[145,0,1165],[145,0,1165],[145,0,1165],[145,0,1165],[145,0,1165],[172,0,1192],[172,0,1192],[172,0,1192],[172,0,1192],[172,0,1192],[197,0,1217],[197,0,1217],[197,0,1217],[197,0,1217],[197,0,1217],[218,0,1238],[218,0,1238],[218,0,1238],[218,0,1238],[218,0,1238],[218,0,1238],[238,0,1258],[238,0,1258],[238,0,1258],[238,0,1258],[238,0,1258],[238,0,1258],[238,0,1258],[238,0,1258],[77,0,1097],[77,0,1097],[77,0,1097],[77,0,1097],[77,0,1097],[77,0,1097],[77,0,1097],[114,0,1134],[114,0,1134],[114,0,1134],[114,0,1134],[114,0,1134],[145,0,1165],[145,0,1165],[145,0,1165],[145,0,1165],[145,0,1165],[172,0,1192],[172,0,1192],[172,0,1192],[172,0,1192],[172,0,1192],[197,0,1217],[197,0,1217],[197,0,1217],[197,0,1217],[197,0,1217],[218,0,1238],[218,0,1238],[218,0,1238],[218,0,1238],[218,0,1238],[218,0,1238],[218,0,1238],[238,0,1258],[238,0,1258],[238,0,1258],[238,0,1258],[238,0,1258],[238,0,1258],[238,0,1258],[238,0,1258],[238,0,1258],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[77,0,1097],[77,0,1097],[77,0,1097],[77,0,1097],[77,0,1097],[77,0,1097],[114,0,1134],[114,0,1134],[114,0,1134],[114,0,1134],[145,0,1165],[145,0,1165],[145,0,1165],[145,0,1165],[172,0,1192],[172,0,1192],[172,0,1192],[172,0,1192],[172,0,1192],[197,0,1217],[197,0,1217],[197,0,1217],[197,0,1217],[197,0,1217],[218,0,1238],[218,0,1238],[218,0,1238],[218,0,1238],[218,0,1238],[218,0,1238],[218,0,1238],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[77,0,1097],[77,0,1097],[77,0,1097],[77,0,1097],[114,0,1134],[114,0,1134],[114,0,1134],[114,0,1134],[145,0,1165],[145,0,1165],[145,0,1165],[145,0,1165],[172,0,1192],[172,0,1192],[172,0,1192],[172,0,1192],[172,0,1192],[197,0,1217],[197,0,1217],[197,0,1217],[197,0,1217],[197,0,1217],[197,0,1217],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[77,0,1097],[77,0,1097],[77,0,1097],[77,0,1097],[114,0,1134],[114,0,1134],[114,0,1134],[114,0,1134],[145,0,1165],[145,0,1165],[145,0,1165],[145,0,1165],[172,0,1192],[172,0,1192],[172,0,1192],[172,0,1192],[172,0,1192],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[77,0,1097],[77,0,1097],[77,0,1097],[77,0,1097],[77,0,1097],[114,0,1134],[114,0,1134],[114,0,1134],[114,0,1134],[145,0,1165],[145,0,1165],[145,0,1165],[145,0,1165],[145,0,1165],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[77,0,1097],[77,0,1097],[77,0,1097],[77,0,1097],[77,0,1097],[114,0,1134],[114,0,1134],[114,0,1134],[114,0,1134],[114,0,1134],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[77,0,1097],[77,0,1097],[77,0,1097],[77,0,1097],[77,0,1097],[77,0,1097],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[5,0,5],[5,0,5],[5,0,5],[5,0,5],[5,0,5],[10,0,10],[10,0,10],[10,0,10],[10,0,10],[10,0,10],[15,0,15],[15,0,15],[15,0,15],[15,0,15],[15,0,15],[20,0,20],[20,0,20],[20,0,20],[20,0,20],[20,0,20],[20,0,20],[20,0,20],[26,0,26],[26,0,26],[26,0,26],[26,0,26],[26,0,26],[26,0,26],[26,0,26],[26,0,26],[26,0,26],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[7,0,7],[7,0,7],[7,0,7],[7,0,7],[17,0,17],[17,0,17],[17,0,17],[17,0,17],[27,0,27],[27,0,27],[27,0,27],[27,0,27],[27,0,27],[37,0,37],[37,0,37],[37,0,37],[37,0,37],[37,0,37],[47,0,47],[47,0,47],[47,0,47],[47,0,47],[47,0,47],[47,0,47],[47,0,47],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[7,0,7],[7,0,7],[7,0,7],[7,0,7],[20,0,20],[20,0,20],[20,0,20],[20,0,20],[34,0,34],[34,0,34],[34,0,34],[34,0,34],[48,0,48],[48,0,48],[48,0,48],[48,0,48],[48,0,48],[63,0,63],[63,0,63],[63,0,63],[63,0,63],[63,0,63],[63,0,63],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[6,0,6],[6,0,6],[6,0,6],[6,0,6],[6,0,6],[19,0,19],[19,0,19],[19,0,19],[19,0,19],[36,0,36],[36,0,36],[36,0,36],[36,0,36],[54,0,54],[54,0,54],[54,0,54],[54,0,54],[72,0,72],[72,0,72],[72,0,72],[72,0,72],[72,0,72],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[12,0,12],[12,0,12],[12,0,12],[12,0,12],[12,0,12],[30,0,30],[30,0,30],[30,0,30],[30,0,30],[30,0,30],[51,0,51],[51,0,51],[51,0,51],[51,0,51],[73,0,73],[73,0,73],[73,0,73],[73,0,73],[73,0,73],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[17,0,17],[17,0,17],[17,0,17],[17,0,17],[17,0,17],[40,0,40],[40,0,40],[40,0,40],[40,0,40],[40,0,40],[66,0,66],[66,0,66],[66,0,66],[66,0,66],[66,0,66],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[23,0,23],[23,0,23],[23,0,23],[23,0,23],[23,0,23],[23,0,23],[51,0,51],[51,0,51],[51,0,51],[51,0,51],[51,0,51],[51,0,51],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[29,0,29],[29,0,29],[29,0,29],[29,0,29],[29,0,29],[29,0,29],[29,0,29]],[[230,0,1530],[230,0,1530],[230,0,1530],[230,0,1530],[230,0,1530],[202,0,1530],[202,0,1530],[202,0,1530],[202,0,1530],[202,0,1530],[174,0,1530],[174,0,1530],[174,0,1530],[174,0,1530],[174,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[101,0,1530],[101,0,1530],[101,0,1530],[101,0,1530],[101,0,1530],[101,0,1530],[50,0,1530],[50,0,1530],[50,0,1530],[50,0,1530],[50,0,1530],[50,0,1530],[50,0,1530],[50,0,1530],[230,0,1530],[230,0,1530],[230,0,1530],[230,0,1530],[230,0,1530],[230,0,1530],[230,0,1530],[202,0,1530],[202,0,1530],[202,0,1530],[202,0,1530],[202,0,1530],[174,0,1530],[174,0,1530],[174,0,1530],[174,0,1530],[174,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[101,0,1530],[101,0,1530],[101,0,1530],[101,0,1530],[101,0,1530],[50,0,1530],[50,0,1530],[50,0,1530],[50,0,1530],[50,0,1530],[50,0,1530],[50,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[230,0,1530],[230,0,1530],[230,0,1530],[230,0,1530],[230,0,1530],[230,0,1530],[230,0,1530],[202,0,1530],[202,0,1530],[202,0,1530],[202,0,1530],[202,0,1530],[202,0,1530],[174,0,1530],[174,0,1530],[174,0,1530],[174,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[101,0,1530],[101,0,1530],[101,0,1530],[101,0,1530],[101,0,1530],[50,0,1530],[50,0,1530],[50,0,1530],[50,0,1530],[50,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[230,0,1530],[230,0,1530],[230,0,1530],[230,0,1530],[230,0,1530],[230,0,1530],[202,0,1530],[202,0,1530],[202,0,1530],[202,0,1530],[202,0,1530],[202,0,1530],[174,0,1530],[174,0,1530],[174,0,1530],[174,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[101,0,1530],[101,0,1530],[101,0,1530],[101,0,1530],[50,0,1530],[50,0,1530],[50,0,1530],[50,0,1530],[50,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[202,0,1530],[202,0,1530],[202,0,1530],[202,0,1530],[202,0,1530],[202,0,1530],[174,0,1530],[174,0,1530],[174,0,1530],[174,0,1530],[174,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[101,0,1530],[101,0,1530],[101,0,1530],[101,0,1530],[50,0,1530],[50,0,1530],[50,0,1530],[50,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[174,0,1530],[174,0,1530],[174,0,1530],[174,0,1530],[174,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[101,0,1530],[101,0,1530],[101,0,1530],[101,0,1530],[101,0,1530],[50,0,1530],[50,0,1530],[50,0,1530],[50,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[101,0,1530],[101,0,1530],[101,0,1530],[101,0,1530],[101,0,1530],[50,0,1530],[50,0,1530],[50,0,1530],[50,0,1530],[50,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[101,0,1530],[101,0,1530],[101,0,1530],[101,0,1530],[101,0,1530],[101,0,1530],[50,0,1530],[50,0,1530],[50,0,1530],[50,0,1530],[50,0,1530],[50,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[50,0,1530],[50,0,1530],[50,0,1530],[50,0,1530],[50,0,1530],[50,0,1530],[50,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[29,0,68],[29,0,68],[29,0,68],[29,0,68],[29,0,68],[29,0,68],[29,0,68],[24,0,68],[24,0,68],[24,0,68],[24,0,68],[24,0,68],[19,0,68],[19,0,68],[19,0,68],[19,0,68],[19,0,68],[14,0,68],[14,0,68],[14,0,68],[14,0,68],[14,0,68],[8,0,68],[8,0,68],[8,0,68],[8,0,68],[8,0,68],[0,0,68],[0,0,68],[0,0,68],[0,0,68],[0,0,68],[0,0,68],[0,0,68],[0,0,68],[0,0,68],[0,0,68],[0,0,68],[0,0,68],[0,0,68],[0,0,68],[0,0,68],[0,0,68],[65,0,154],[65,0,154],[65,0,154],[65,0,154],[65,0,154],[65,0,154],[65,0,154],[55,0,154],[55,0,154],[55,0,154],[55,0,154],[55,0,154],[55,0,154],[45,0,154],[45,0,154],[45,0,154],[45,0,154],[35,0,154],[35,0,154],[35,0,154],[35,0,154],[24,0,154],[24,0,154],[24,0,154],[24,0,154],[24,0,154],[9,0,154],[9,0,154],[9,0,154],[9,0,154],[9,0,154],[0,0,154],[0,0,154],[0,0,154],[0,0,154],[0,0,154],[0,0,154],[0,0,154],[96,0,230],[96,0,230],[96,0,230],[96,0,230],[96,0,230],[96,0,230],[80,0,230],[80,0,230],[80,0,230],[80,0,230],[80,0,230],[80,0,230],[66,0,230],[66,0,230],[66,0,230],[66,0,230],[52,0,230],[52,0,230],[52,0,230],[52,0,230],[36,0,230],[36,0,230],[36,0,230],[36,0,230],[16,0,230],[16,0,230],[16,0,230],[16,0,230],[16,0,230],[0,0,230],[0,0,230],[0,0,230],[0,0,230],[0,0,230],[0,0,230],[103,0,300],[103,0,300],[103,0,300],[103,0,300],[103,0,300],[103,0,300],[85,0,300],[85,0,300],[85,0,300],[85,0,300],[85,0,300],[67,0,300],[67,0,300],[67,0,300],[67,0,300],[47,0,300],[47,0,300],[47,0,300],[47,0,300],[22,0,300],[22,0,300],[22,0,300],[22,0,300],[0,0,300],[0,0,300],[0,0,300],[0,0,300],[0,0,300],[102,0,356],[102,0,356],[102,0,356],[102,0,356],[102,0,356],[80,0,356],[80,0,356],[80,0,356],[80,0,356],[80,0,356],[56,0,356],[56,0,356],[56,0,356],[56,0,356],[56,0,356],[27,0,356],[27,0,356],[27,0,356],[27,0,356],[0,0,356],[0,0,356],[0,0,356],[0,0,356],[0,0,356],[94,0,404],[94,0,404],[94,0,404],[94,0,404],[94,0,404],[94,0,404],[65,0,404],[65,0,404],[65,0,404],[65,0,404],[65,0,404],[32,0,404],[32,0,404],[32,0,404],[32,0,404],[32,0,404],[0,0,404],[0,0,404],[0,0,404],[0,0,404],[0,0,404],[75,0,446],[75,0,446],[75,0,446],[75,0,446],[75,0,446],[75,0,446],[37,0,446],[37,0,446],[37,0,446],[37,0,446],[37,0,446],[37,0,446],[0,0,446],[0,0,446],[0,0,446],[0,0,446],[0,0,446],[0,0,446],[43,0,482],[43,0,482],[43,0,482],[43,0,482],[43,0,482],[43,0,482],[43,0,482],[0,0,482],[0,0,482],[0,0,482],[0,0,482],[0,0,482],[0,0,482],[0,0,482]],[[94,0,1020],[94,0,1020],[94,0,1020],[94,0,1020],[94,0,1020],[97,0,1020],[97,0,1020],[97,0,1020],[97,0,1020],[97,0,1020],[96,0,1020],[96,0,1020],[96,0,1020],[96,0,1020],[96,0,1020],[88,0,1020],[88,0,1020],[88,0,1020],[88,0,1020],[88,0,1020],[70,0,1020],[70,0,1020],[70,0,1020],[70,0,1020],[70,0,1020],[70,0,1020],[41,0,1020],[41,0,1020],[41,0,1020],[41,0,1020],[41,0,1020],[41,0,1020],[41,0,1020],[41,0,1020],[64,0,1020],[64,0,1020],[64,0,1020],[64,0,1020],[64,0,1020],[64,0,1020],[64,0,1020],[76,0,1020],[76,0,1020],[76,0,1020],[76,0,1020],[76,0,1020],[79,0,1020],[79,0,1020],[79,0,1020],[79,0,1020],[79,0,1020],[73,0,1020],[73,0,1020],[73,0,1020],[73,0,1020],[73,0,1020],[59,0,1020],[59,0,1020],[59,0,1020],[59,0,1020],[59,0,1020],[34,0,1020],[34,0,1020],[34,0,1020],[34,0,1020],[34,0,1020],[34,0,1020],[34,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[30,0,1020],[30,0,1020],[30,0,1020],[30,0,1020],[30,0,1020],[30,0,1020],[30,0,1020],[52,0,1020],[52,0,1020],[52,0,1020],[52,0,1020],[52,0,1020],[52,0,1020],[62,0,1020],[62,0,1020],[62,0,1020],[62,0,1020],[60,0,1020],[60,0,1020],[60,0,1020],[60,0,1020],[49,0,1020],[49,0,1020],[49,0,1020],[49,0,1020],[49,0,1020],[28,0,1020],[28,0,1020],[28,0,1020],[28,0,1020],[28,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[24,0,1020],[24,0,1020],[24,0,1020],[24,0,1020],[24,0,1020],[24,0,1020],[42,0,1020],[42,0,1020],[42,0,1020],[42,0,1020],[47,0,1020],[47,0,1020],[47,0,1020],[47,0,1020],[40,0,1020],[40,0,1020],[40,0,1020],[40,0,1020],[23,0,1020],[23,0,1020],[23,0,1020],[23,0,1020],[23,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[19,0,1020],[19,0,1020],[19,0,1020],[19,0,1020],[19,0,1020],[31,0,1020],[31,0,1020],[31,0,1020],[31,0,1020],[31,0,1020],[31,0,1020],[31,0,1020],[31,0,1020],[18,0,1020],[18,0,1020],[18,0,1020],[18,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[13,0,1020],[13,0,1020],[13,0,1020],[13,0,1020],[13,0,1020],[20,0,1020],[20,0,1020],[20,0,1020],[20,0,1020],[20,0,1020],[13,0,1020],[13,0,1020],[13,0,1020],[13,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[7,0,1020],[7,0,1020],[7,0,1020],[7,0,1020],[7,0,1020],[7,0,1020],[7,0,1020],[7,0,1020],[7,0,1020],[7,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0]]]
def h1 : List (List (List Nat)) := [[[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[59,0,413],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[112,0,784],[157,0,1099],[157,0,1099],[157,0,1099],[157,0,1099],[157,0,1099],[157,0,1099],[157,0,1099],[157,0,1099],[157,0,1099],[157,0,1099],[157,0,1099],[157,0,1099],[157,0,1099],[157,0,1099],[157,0,1099],[157,0,1099],[157,0,1099],[157,0,1099],[157,0,1099],[157,0,1099],[157,0,1099],[157,0,1099],[157,0,1099],[157,0,1099],[157,0,1099],[157,0,1099],[157,0,1099],[157,0,1099],[157,0,1099],[157,0,1099],[157,0,1099],[157,0,1099],[157,0,1099],[157,0,1099],[191,0,1337],[191,0,1337],[191,0,1337],[191,0,1337],[191,0,1337],[191,0,1337],[191,0,1337],[191,0,1337],[191,0,1337],[191,0,1337],[191,0,1337],[191,0,1337],[191,0,1337],[191,0,1337],[191,0,1337],[191,0,1337],[191,0,1337],[191,0,1337],[191,0,1337],[191,0,1337],[191,0,1337],[191,0,1337],[191,0,1337],[191,0,1337],[191,0,1337],[216,0,1512],[216,0,1512],[216,0,1512],[216,0,1512],[216,0,1512],[216,0,1512],[216,0,1512],[216,0,1512],[216,0,1512],[216,0,1512],[216,0,1512],[216,0,1512],[216,0,1512],[216,0,1512],[216,0,1512],[216,0,1512],[216,0,1512],[216,0,1512],[216,0,1512],[216,0,1512],[216,0,1512],[216,0,1512],[238,0,1666],[238,0,1666],[238,0,1666],[238,0,1666],[238,0,1666],[238,0,1666],[238,0,1666],[238,0,1666],[238,0,1666],[238,0,1666],[238,0,1666],[238,0,1666],[238,0,1666],[238,0,1666],[238,0,1666],[238,0,1666],[238,0,1666]],[[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[58,255,1959],[58,255,1959],[58,255,1959],[58,255,1959],[58,255,1959],[58,255,1959],[58,255,1959],[58,255,1959],[58,255,1959],[105,255,2100],[105,255,2100],[105,255,2100],[105,255,2100],[105,255,2100],[105,255,2100],[105,255,2100],[105,255,2100],[144,255,2217],[144,255,2217],[144,255,2217],[144,255,2217],[144,255,2217],[144,255,2217],[176,255,2313],[176,255,2313],[176,255,2313],[176,255,2313],[176,255,2313],[176,255,2313],[176,255,2313],[201,255,2388],[201,255,2388],[201,255,2388],[201,255,2388],[201,255,2388],[201,255,2388],[201,255,2388],[201,255,2388],[223,255,2454],[223,255,2454],[223,255,2454],[223,255,2454],[223,255,2454],[223,255,2454],[223,255,2454],[223,255,2454],[243,255,2514],[243,255,2514],[243,255,2514],[243,255,2514],[243,255,2514],[243,255,2514],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[58,255,1959],[58,255,1959],[58,255,1959],[58,255,1959],[58,255,1959],[58,255,1959],[58,255,1959],[58,255,1959],[58,255,1959],[58,255,1959],[105,255,2100],[105,255,2100],[105,255,2100],[105,255,2100],[105,255,2100],[105,255,2100],[144,255,2217],[144,255,2217],[144,255,2217],[144,255,2217],[144,255,2217],[144,255,2217],[144,255,2217],[176,255,2313],[176,255,2313],[176,255,2313],[176,255,2313],[176,255,2313],[176,255,2313],[201,255,2388],[201,255,2388],[201,255,2388],[201,255,2388],[201,255,2388],[223,255,2454],[223,255,2454],[223,255,2454],[223,255,2454],[223,255,2454],[223,255,2454],[243,255,2514],[243,255,2514],[243,255,2514],[243,255,2514],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[58,255,1959],[58,255,1959],[58,255,1959],[58,255,1959],[58,255,1959],[58,255,1959],[105,255,2100],[105,255,2100],[105,255,2100],[105,255,2100],[105,255,2100],[105,255,2100],[105,255,2100],[144,255,2217],[144,255,2217],[144,255,2217],[144,255,2217],[144,255,2217],[144,255,2217],[176,255,2313],[176,255,2313],[176,255,2313],[176,255,2313],[176,255,2313],[201,255,2388],[201,255,2388],[201,255,2388],[201,255,2388],[223,255,2454],[223,255,2454],[223,255,2454],[223,255,2454],[243,255,2514],[243,255,2514],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[58,255,1959],[58,255,1959],[58,255,1959],[58,255,1959],[58,255,1959],[58,255,1959],[58,255,1959],[105,255,2100],[105,255,2100],[105,255,2100],[105,255,2100],[105,255,2100],[105,255,2100],[144,255,2217],[144,255,2217],[144,255,2217],[144,255,2217],[144,255,2217],[176,255,2313],[176,255,2313],[176,255,2313],[201,255,2388],[201,255,2388],[201,255,2388],[223,255,2454],[223,255,2454],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[58,255,1959],[58,255,1959],[58,255,1959],[58,255,1959],[58,255,1959],[58,255,1959],[105,255,2100],[105,255,2100],[105,255,2100],[105,255,2100],[105,255,2100],[144,255,2217],[144,255,2217],[144,255,2217],[176,255,2313],[176,255,2313],[201,255,2388],[201,255,2388],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[58,255,1959],[58,255,1959],[58,255,1959],[58,255,1959],[58,255,1959],[105,255,2100],[105,255,2100],[105,255,2100],[105,255,2100],[144,255,2217],[144,255,2217],[144,255,2217],[176,255,2313],[176,255,2313],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[58,255,1959],[58,255,1959],[58,255,1959],[58,255,1959],[105,255,2100],[105,255,2100],[105,255,2100],[144,255,2217],[144,255,2217]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[7,0,21],[7,0,21],[7,0,21],[7,0,21],[7,0,21],[7,0,21],[7,0,21],[7,0,21],[7,0,21],[7,0,21],[16,0,48],[16,0,48],[16,0,48],[16,0,48],[16,0,48],[16,0,48],[24,0,72],[24,0,72],[24,0,72],[24,0,72],[24,0,72],[24,0,72],[24,0,72],[30,0,90],[30,0,90],[30,0,90],[30,0,90],[30,0,90],[30,0,90],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[37,0,111],[45,0,135],[45,0,135],[45,0,135],[45,0,135],[45,0,135],[45,0,135],[53,0,159],[53,0,159],[53,0,159],[53,0,159],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[16,0,48],[16,0,48],[16,0,48],[16,0,48],[16,0,48],[16,0,48],[35,0,105],[35,0,105],[35,0,105],[35,0,105],[35,0,105],[35,0,105],[35,0,105],[49,0,147],[49,0,147],[49,0,147],[49,0,147],[49,0,147],[49,0,147],[62,0,186],[62,0,186],[62,0,186],[62,0,186],[62,0,186],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[88,0,264],[88,0,264],[88,0,264],[88,0,264],[102,0,306],[102,0,306],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[27,0,81],[27,0,81],[27,0,81],[27,0,81],[27,0,81],[27,0,81],[27,0,81],[52,0,156],[52,0,156],[52,0,156],[52,0,156],[52,0,156],[52,0,156],[73,0,219],[73,0,219],[73,0,219],[73,0,219],[73,0,219],[92,0,276],[92,0,276],[92,0,276],[110,0,330],[110,0,330],[110,0,330],[127,0,381],[127,0,381],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[35,0,105],[35,0,105],[35,0,105],[35,0,105],[35,0,105],[35,0,105],[67,0,201],[67,0,201],[67,0,201],[67,0,201],[67,0,201],[94,0,282],[94,0,282],[94,0,282],[118,0,354],[118,0,354],[139,0,417],[139,0,417],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[42,0,126],[42,0,126],[42,0,126],[42,0,126],[42,0,126],[80,0,240],[80,0,240],[80,0,240],[80,0,240],[112,0,336],[112,0,336],[112,0,336],[139,0,417],[139,0,417],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[50,0,150],[50,0,150],[50,0,150],[50,0,150],[93,0,279],[93,0,279],[93,0,279],[129,0,387],[129,0,387]],[[191,255,2996],[191,255,2996],[217,255,3022],[217,255,3022],[237,255,3042],[237,255,3042],[237,255,3042],[166,255,2971],[166,255,2971],[191,255,2996],[191,255,2996],[217,255,3022],[217,255,3022],[237,255,3042],[237,255,3042],[237,255,3042],[137,255,2942],[166,255,2971],[191,255,2996],[217,255,3022],[217,255,3022],[237,255,3042],[237,255,3042],[237,255,3042],[103,255,2908],[137,255,2942],[166,255,2971],[191,255,2996],[217,255,3022],[217,255,3022],[59,255,2864],[59,255,2864],[103,255,2908],[137,255,2942],[166,255,2971],[191,255,2996],[191,255,2996],[0,255,2805],[0,255,2805],[59,255,2864],[59,255,2864],[103,255,2908],[137,255,2942],[166,255,2971],[166,255,2971],[0,255,2805],[0,255,2805],[59,255,2864],[59,255,2864],[103,255,2908],[103,255,2908],[137,255,2942],[137,255,2942],[0,255,2805],[0,255,2805],[59,255,2864],[59,255,2864],[103,255,2908],[103,255,2908],[166,255,2971],[166,255,2971],[191,255,2996],[191,255,2996],[217,255,3022],[217,255,3022],[237,255,3042],[237,255,3042],[237,255,3042],[137,255,2942],[137,255,2942],[166,255,2971],[191,255,2996],[191,255,2996],[217,255,3022],[217,255,3022],[237,255,3042],[237,255,3042],[237,255,3042],[103,255,2908],[137,255,2942],[166,255,2971],[191,255,2996],[217,255,3022],[217,255,3022],[59,255,2864],[59,255,2864],[103,255,2908],[137,255,2942],[166,255,2971],[191,255,2996],[191,255,2996],[0,255,2805],[0,255,2805],[59,255,2864],[103,255,2908],[137,255,2942],[166,255,2971],[0,255,2805],[0,255,2805],[59,255,2864],[103,255,2908],[137,255,2942],[0,255,2805],[0,255,2805],[59,255,2864],[59,255,2864],[103,255,2908],[103,255,2908],[0,255,2805],[0,255,2805],[59,255,2864],[59,255,2864],[137,255,2942],[137,255,2942],[166,255,2971],[166,255,2971],[191,255,2996],[191,255,2996],[217,255,3022],[217,255,3022],[237,255,3042],[237,255,3042],[237,255,3042],[103,255,2908],[137,255,2942],[166,255,2971],[191,255,2996],[217,255,3022],[217,255,3022],[59,255,2864],[59,255,2864],[103,255,2908],[137,255,2942],[166,255,2971],[191,255,2996],[191,255,2996],[0,255,2805],[0,255,2805],[59,255,2864],[103,255,2908],[137,255,2942],[166,255,2971],[0,255,2805],[0,255,2805],[59,255,2864],[103,255,2908],[137,255,2942],[0,255,2805],[0,255,2805],[59,255,2864],[103,255,2908],[0,255,2805],[0,255,2805],[59,255,2864],[59,255,2864],[0,255,2805],[0,255,2805],[103,255,2908],[103,255,2908],[137,255,2942],[166,255,2971],[191,255,2996],[191,255,2996],[217,255,3022],[217,255,3022],[59,255,2864],[59,255,2864],[103,255,2908],[137,255,2942],[166,255,2971],[191,255,2996],[191,255,2996],[0,255,2805],[0,255,2805],[59,255,2864],[103,255,2908],[137,255,2942],[166,255,2971],[0,255,2805],[0,255,2805],[59,255,2864],[103,255,2908],[137,255,2942],[0,255,2805],[59,255,2864],[103,255,2908],[0,255,2805],[0,255,2805],[59,255,2864],[0,255,2805],[0,255,2805],[59,255,2864],[59,255,2864],[103,255,2908],[137,255,2942],[166,255,2971],[191,255,2996],[191,255,2996],[0,255,2805],[0,255,2805],[59,255,2864],[103,255,2908],[137,255,2942],[166,255,2971],[0,255,2805],[0,255,2805],[59,255,2864],[103,255,2908],[137,255,2942],[0,255,2805],[59,255,2864],[103,255,2908],[0,255,2805],[59,255,2864],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[59,255,2864],[59,255,2864],[103,255,2908],[137,255,2942],[166,255,2971],[166,255,2971],[0,255,2805],[0,255,2805],[59,255,2864],[103,255,2908],[137,255,2942],[0,255,2805],[0,255,2805],[59,255,2864],[103,255,2908],[0,255,2805],[0,255,2805],[59,255,2864],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[59,255,2864],[59,255,2864],[103,255,2908],[103,255,2908],[137,255,2942],[137,255,2942],[0,255,2805],[0,255,2805],[59,255,2864],[103,255,2908],[0,255,2805],[0,255,2805],[59,255,2864],[0,255,2805],[0,255,2805]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[27,0,263],[27,0,263],[34,0,270],[34,0,270],[42,0,278],[42,0,278],[50,0,286],[50,0,286],[50,0,286],[21,0,257],[21,0,257],[27,0,263],[34,0,270],[34,0,270],[42,0,278],[42,0,278],[50,0,286],[50,0,286],[50,0,286],[14,0,250],[21,0,257],[27,0,263],[34,0,270],[42,0,278],[42,0,278],[6,0,242],[6,0,242],[14,0,250],[21,0,257],[27,0,263],[34,0,270],[34,0,270],[0,0,236],[0,0,236],[6,0,242],[14,0,250],[21,0,257],[27,0,263],[0,0,236],[0,0,236],[6,0,242],[14,0,250],[21,0,257],[0,0,236],[0,0,236],[6,0,242],[6,0,242],[14,0,250],[14,0,250],[0,0,236],[0,0,236],[6,0,242],[6,0,242],[43,0,491],[43,0,491],[55,0,503],[55,0,503],[68,0,516],[68,0,516],[83,0,531],[83,0,531],[97,0,545],[97,0,545],[97,0,545],[30,0,478],[43,0,491],[55,0,503],[68,0,516],[83,0,531],[83,0,531],[14,0,462],[14,0,462],[30,0,478],[43,0,491],[55,0,503],[68,0,516],[68,0,516],[0,0,448],[0,0,448],[14,0,462],[30,0,478],[43,0,491],[55,0,503],[0,0,448],[0,0,448],[14,0,462],[30,0,478],[43,0,491],[0,0,448],[0,0,448],[14,0,462],[30,0,478],[0,0,448],[0,0,448],[14,0,462],[14,0,462],[0,0,448],[0,0,448],[47,0,675],[47,0,675],[65,0,693],[83,0,711],[101,0,729],[101,0,729],[121,0,749],[121,0,749],[24,0,652],[24,0,652],[47,0,675],[65,0,693],[83,0,711],[101,0,729],[101,0,729],[0,0,628],[0,0,628],[24,0,652],[47,0,675],[65,0,693],[83,0,711],[0,0,628],[0,0,628],[24,0,652],[47,0,675],[65,0,693],[0,0,628],[24,0,652],[47,0,675],[0,0,628],[0,0,628],[24,0,652],[0,0,628],[0,0,628],[33,0,797],[33,0,797],[62,0,826],[86,0,850],[108,0,872],[129,0,893],[129,0,893],[0,0,764],[0,0,764],[33,0,797],[62,0,826],[86,0,850],[108,0,872],[0,0,764],[0,0,764],[33,0,797],[62,0,826],[86,0,850],[0,0,764],[33,0,797],[62,0,826],[0,0,764],[33,0,797],[0,0,764],[0,0,764],[0,0,864],[0,0,864],[41,0,905],[41,0,905],[76,0,940],[104,0,968],[129,0,993],[129,0,993],[0,0,864],[0,0,864],[41,0,905],[76,0,940],[104,0,968],[0,0,864],[0,0,864],[41,0,905],[76,0,940],[0,0,864],[0,0,864],[41,0,905],[0,0,864],[0,0,864],[0,0,952],[0,0,952],[51,0,1003],[51,0,1003],[91,0,1043],[91,0,1043],[122,0,1074],[122,0,1074],[0,0,952],[0,0,952],[51,0,1003],[91,0,1043],[0,0,952],[0,0,952],[51,0,1003],[0,0,952],[0,0,952]],[[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[23,255,1808],[23,255,1808],[31,255,1816],[31,255,1816],[41,255,1826],[41,255,1826],[49,255,1834],[49,255,1834],[49,255,1834],[32,255,1817],[45,255,1830],[59,255,1844],[76,255,1861],[76,255,1861],[90,255,1875],[90,255,1875],[90,255,1875],[35,255,1820],[51,255,1836],[69,255,1854],[87,255,1872],[108,255,1893],[108,255,1893],[27,255,1812],[27,255,1812],[50,255,1835],[71,255,1856],[93,255,1878],[114,255,1899],[114,255,1899],[0,255,1785],[0,255,1785],[35,255,1820],[35,255,1820],[64,255,1849],[89,255,1874],[114,255,1899],[114,255,1899],[0,255,1785],[0,255,1785],[45,255,1830],[45,255,1830],[79,255,1864],[79,255,1864],[107,255,1892],[107,255,1892],[0,255,1785],[0,255,1785],[53,255,1838],[53,255,1838],[93,255,1878],[93,255,1878],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[16,255,1801],[16,255,1801],[23,255,1808],[31,255,1816],[31,255,1816],[41,255,1826],[41,255,1826],[49,255,1834],[49,255,1834],[49,255,1834],[21,255,1806],[32,255,1817],[45,255,1830],[59,255,1844],[76,255,1861],[76,255,1861],[18,255,1803],[18,255,1803],[35,255,1820],[51,255,1836],[69,255,1854],[87,255,1872],[87,255,1872],[0,255,1785],[0,255,1785],[27,255,1812],[50,255,1835],[71,255,1856],[93,255,1878],[0,255,1785],[0,255,1785],[35,255,1820],[64,255,1849],[89,255,1874],[0,255,1785],[0,255,1785],[45,255,1830],[45,255,1830],[79,255,1864],[79,255,1864],[0,255,1785],[0,255,1785],[53,255,1838],[53,255,1838],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[10,255,1795],[16,255,1801],[23,255,1808],[31,255,1816],[41,255,1826],[41,255,1826],[10,255,1795],[10,255,1795],[21,255,1806],[32,255,1817],[45,255,1830],[59,255,1844],[59,255,1844],[0,255,1785],[0,255,1785],[18,255,1803],[35,255,1820],[51,255,1836],[69,255,1854],[0,255,1785],[0,255,1785],[27,255,1812],[50,255,1835],[71,255,1856],[0,255,1785],[0,255,1785],[35,255,1820],[64,255,1849],[0,255,1785],[0,255,1785],[45,255,1830],[45,255,1830],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[4,255,1789],[4,255,1789],[10,255,1795],[16,255,1801],[23,255,1808],[31,255,1816],[31,255,1816],[0,255,1785],[0,255,1785],[10,255,1795],[21,255,1806],[32,255,1817],[45,255,1830],[0,255,1785],[0,255,1785],[18,255,1803],[35,255,1820],[51,255,1836],[0,255,1785],[27,255,1812],[50,255,1835],[0,255,1785],[0,255,1785],[35,255,1820],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[4,255,1789],[10,255,1795],[16,255,1801],[23,255,1808],[0,255,1785],[0,255,1785],[10,255,1795],[21,255,1806],[32,255,1817],[0,255,1785],[18,255,1803],[35,255,1820],[0,255,1785],[27,255,1812],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[4,255,1789],[10,255,1795],[16,255,1801],[0,255,1785],[0,255,1785],[10,255,1795],[21,255,1806],[0,255,1785],[0,255,1785],[18,255,1803],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[4,255,1789],[10,255,1795],[0,255,1785],[0,255,1785],[10,255,1795],[0,255,1785],[0,255,1785]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[2,0,2],[2,0,2],[4,0,4],[4,0,4],[4,0,4],[0,0,0],[0,0,0],[0,0,0],[2,0,2],[6,0,6],[6,0,6],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[1,0,1],[4,0,4],[4,0,4],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[1,0,1],[3,0,3],[0,0,0],[0,0,0],[0,0,0],[2,0,2],[4,0,4],[0,0,0],[0,0,0],[2,0,2],[2,0,2],[6,0,6],[6,0,6],[0,0,0],[0,0,0],[4,0,4],[4,0,4],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[2,0,2],[6,0,6],[6,0,6],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[2,0,2],[7,0,7],[7,0,7],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[1,0,1],[5,0,5],[0,0,0],[0,0,0],[0,0,0],[2,0,2],[5,0,5],[0,0,0],[0,0,0],[2,0,2],[7,0,7],[0,0,0],[0,0,0],[6,0,6],[6,0,6],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[2,0,2],[6,0,6],[6,0,6],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[1,0,1],[6,0,6],[0,0,0],[0,0,0],[0,0,0],[2,0,2],[5,0,5],[0,0,0],[2,0,2],[7,0,7],[0,0,0],[0,0,0],[6,0,6],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[2,0,2],[5,0,5],[0,0,0],[0,0,0],[0,0,0],[2,0,2],[6,0,6],[0,0,0],[2,0,2],[7,0,7],[0,0,0],[6,0,6],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[2,0,2],[5,0,5],[0,0,0],[0,0,0],[2,0,2],[7,0,7],[0,0,0],[0,0,0],[6,0,6],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[2,0,2],[6,0,6],[0,0,0],[0,0,0],[6,0,6],[0,0,0],[0,0,0]],[[217,255,3315],[217,255,3315],[176,255,3315],[176,255,3315],[128,255,3315],[128,255,3315],[128,255,3315],[217,255,3315],[217,255,3315],[176,255,3315],[176,255,3315],[128,255,3315],[128,255,3315],[71,255,3315],[71,255,3315],[71,255,3315],[217,255,3315],[176,255,3315],[128,255,3315],[71,255,3315],[71,255,3315],[0,255,3315],[0,255,3315],[0,255,3315],[217,255,3315],[176,255,3315],[128,255,3315],[71,255,3315],[0,255,3315],[0,255,3315],[217,255,3315],[217,255,3315],[176,255,3315],[128,255,3315],[71,255,3315],[0,255,3315],[0,255,3315],[217,255,3315],[217,255,3315],[176,255,3315],[176,255,3315],[128,255,3315],[71,255,3315],[0,255,3315],[0,255,3315],[176,255,3315],[176,255,3315],[128,255,3315],[128,255,3315],[71,255,3315],[71,255,3315],[0,255,3315],[0,255,3315],[128,255,3315],[128,255,3315],[71,255,3315],[71,255,3315],[0,255,3315],[0,255,3315],[217,255,3315],[217,255,3315],[176,255,3315],[176,255,3315],[128,255,3315],[128,255,3315],[71,255,3315],[71,255,3315],[71,255,3315],[217,255,3315],[217,255,3315],[176,255,3315],[128,255,3315],[128,255,3315],[71,255,3315],[71,255,3315],[0,255,3315],[0,255,3315],[0,255,3315],[217,255,3315],[176,255,3315],[128,255,3315],[71,255,3315],[0,255,3315],[0,255,3315],[217,255,3315],[217,255,3315],[176,255,3315],[128,255,3315],[71,255,3315],[0,255,3315],[0,255,3315],[217,255,3315],[217,255,3315],[176,255,3315],[128,255,3315],[71,255,3315],[0,255,3315],[176,255,3315],[176,255,3315],[128,255,3315],[71,255,3315],[0,255,3315],[128,255,3315],[128,255,3315],[71,255,3315],[71,255,3315],[0,255,3315],[0,255,3315],[71,255,3315],[71,255,3315],[0,255,3315],[0,255,3315],[217,255,3315],[217,255,3315],[176,255,3315],[176,255,3315],[128,255,3315],[128,255,3315],[71,255,3315],[71,255,3315],[0,255,3315],[0,255,3315],[0,255,3315],[217,255,3315],[176,255,3315],[128,255,3315],[71,255,3315],[0,255,3315],[0,255,3315],[217,255,3315],[217,255,3315],[176,255,3315],[128,255,3315],[71,255,3315],[0,255,3315],[0,255,3315],[217,255,3315],[217,255,3315],[176,255,3315],[128,255,3315],[71,255,3315],[0,255,3315],[176,255,3315],[176,255,3315],[128,255,3315],[71,255,3315],[0,255,3315],[128,255,3315],[128,255,3315],[71,255,3315],[0,255,3315],[71,255,3315],[71,255,3315],[0,255,3315],[0,255,3315],[0,255,3315],[0,255,3315],[217,255,3315],[217,255,3315],[176,255,3315],[128,255,3315],[71,255,3315],[71,255,3315],[0,255,3315],[0,255,3315],[217,255,3315],[217,255,3315],[176,255,3315],[128,255,3315],[71,255,3315],[0,255,3315],[0,255,3315],[217,255,3315],[217,255,3315],[176,255,3315],[128,255,3315],[71,255,3315],[0,255,3315],[176,255,3315],[176,255,3315],[128,255,3315],[71,255,3315],[0,255,3315],[128,255,3315],[71,255,3315],[0,255,3315],[71,255,3315],[71,255,3315],[0,255,3315],[0,255,3315],[0,255,3315],[217,255,3315],[217,255,3315],[176,255,3315],[128,255,3315],[71,255,3315],[0,255,3315],[0,255,3315],[217,255,3315],[217,255,3315],[176,255,3315],[128,255,3315],[71,255,3315],[0,255,3315],[176,255,3315],[176,255,3315],[128,255,3315],[71,255,3315],[0,255,3315],[128,255,3315],[71,255,3315],[0,255,3315],[71,255,3315],[0,255,3315],[0,255,3315],[0,255,3315],[217,255,3315],[217,255,3315],[176,255,3315],[176,255,3315],[128,255,3315],[71,255,3315],[0,255,3315],[0,255,3315],[176,255,3315],[176,255,3315],[128,255,3315],[71,255,3315],[0,255,3315],[128,255,3315],[128,255,3315],[71,255,3315],[0,255,3315],[71,255,3315],[71,255,3315],[0,255,3315],[0,255,3315],[0,255,3315],[176,255,3315],[176,255,3315],[128,255,3315],[128,255,3315],[71,255,3315],[71,255,3315],[0,255,3315],[0,255,3315],[128,255,3315],[128,255,3315],[71,255,3315],[0,255,3315],[71,255,3315],[71,255,3315],[0,255,3315],[0,255,3315],[0,255,3315]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[49,0,354],[49,0,354],[38,0,354],[38,0,354],[25,0,354],[25,0,354],[13,0,354],[13,0,354],[13,0,354],[49,0,354],[49,0,354],[38,0,354],[25,0,354],[25,0,354],[13,0,354],[13,0,354],[0,0,354],[0,0,354],[0,0,354],[49,0,354],[38,0,354],[25,0,354],[13,0,354],[0,0,354],[0,0,354],[49,0,354],[49,0,354],[38,0,354],[25,0,354],[13,0,354],[0,0,354],[0,0,354],[49,0,354],[49,0,354],[38,0,354],[25,0,354],[13,0,354],[0,0,354],[38,0,354],[38,0,354],[25,0,354],[13,0,354],[0,0,354],[25,0,354],[25,0,354],[13,0,354],[13,0,354],[0,0,354],[0,0,354],[13,0,354],[13,0,354],[0,0,354],[0,0,354],[93,0,672],[93,0,672],[74,0,672],[74,0,672],[51,0,672],[51,0,672],[26,0,672],[26,0,672],[0,0,672],[0,0,672],[0,0,672],[93,0,672],[74,0,672],[51,0,672],[26,0,672],[0,0,672],[0,0,672],[93,0,672],[93,0,672],[74,0,672],[51,0,672],[26,0,672],[0,0,672],[0,0,672],[93,0,672],[93,0,672],[74,0,672],[51,0,672],[26,0,672],[0,0,672],[74,0,672],[74,0,672],[51,0,672],[26,0,672],[0,0,672],[51,0,672],[51,0,672],[26,0,672],[0,0,672],[26,0,672],[26,0,672],[0,0,672],[0,0,672],[0,0,672],[0,0,672],[131,0,942],[131,0,942],[105,0,942],[74,0,942],[40,0,942],[40,0,942],[0,0,942],[0,0,942],[131,0,942],[131,0,942],[105,0,942],[74,0,942],[40,0,942],[0,0,942],[0,0,942],[131,0,942],[131,0,942],[105,0,942],[74,0,942],[40,0,942],[0,0,942],[105,0,942],[105,0,942],[74,0,942],[40,0,942],[0,0,942],[74,0,942],[40,0,942],[0,0,942],[40,0,942],[40,0,942],[0,0,942],[0,0,942],[0,0,942],[159,0,1146],[159,0,1146],[128,0,1146],[92,0,1146],[50,0,1146],[0,0,1146],[0,0,1146],[159,0,1146],[159,0,1146],[128,0,1146],[92,0,1146],[50,0,1146],[0,0,1146],[128,0,1146],[128,0,1146],[92,0,1146],[50,0,1146],[0,0,1146],[92,0,1146],[50,0,1146],[0,0,1146],[50,0,1146],[0,0,1146],[0,0,1146],[0,0,1146],[180,0,1296],[180,0,1296],[145,0,1296],[145,0,1296],[105,0,1296],[58,0,1296],[0,0,1296],[0,0,1296],[145,0,1296],[145,0,1296],[105,0,1296],[58,0,1296],[0,0,1296],[105,0,1296],[105,0,1296],[58,0,1296],[0,0,1296],[58,0,1296],[58,0,1296],[0,0,1296],[0,0,1296],[0,0,1296],[161,0,1428],[161,0,1428],[117,0,1428],[117,0,1428],[65,0,1428],[65,0,1428],[0,0,1428],[0,0,1428],[117,0,1428],[117,0,1428],[65,0,1428],[0,0,1428],[65,0,1428],[65,0,1428],[0,0,1428],[0,0,1428],[0,0,1428]],[[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[46,255,1901],[46,255,1901],[34,255,1901],[34,255,1901],[22,255,1901],[22,255,1901],[11,255,1901],[11,255,1901],[11,255,1901],[84,255,1995],[64,255,1995],[42,255,1995],[21,255,1995],[21,255,1995],[0,255,1995],[0,255,1995],[0,255,1995],[117,255,2073],[91,255,2073],[62,255,2073],[32,255,2073],[0,255,2073],[0,255,2073],[144,255,2137],[144,255,2137],[113,255,2137],[79,255,2137],[42,255,2137],[0,255,2137],[0,255,2137],[165,255,2187],[165,255,2187],[130,255,2187],[130,255,2187],[92,255,2187],[50,255,2187],[0,255,2187],[0,255,2187],[146,255,2231],[146,255,2231],[104,255,2231],[104,255,2231],[57,255,2231],[57,255,2231],[0,255,2231],[0,255,2231],[118,255,2271],[118,255,2271],[65,255,2271],[65,255,2271],[0,255,2271],[0,255,2271],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[46,255,1901],[46,255,1901],[34,255,1901],[22,255,1901],[22,255,1901],[11,255,1901],[11,255,1901],[0,255,1901],[0,255,1901],[0,255,1901],[84,255,1995],[64,255,1995],[42,255,1995],[21,255,1995],[0,255,1995],[0,255,1995],[117,255,2073],[117,255,2073],[91,255,2073],[62,255,2073],[32,255,2073],[0,255,2073],[0,255,2073],[144,255,2137],[144,255,2137],[113,255,2137],[79,255,2137],[42,255,2137],[0,255,2137],[130,255,2187],[130,255,2187],[92,255,2187],[50,255,2187],[0,255,2187],[104,255,2231],[104,255,2231],[57,255,2231],[57,255,2231],[0,255,2231],[0,255,2231],[65,255,2271],[65,255,2271],[0,255,2271],[0,255,2271],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[46,255,1901],[34,255,1901],[22,255,1901],[11,255,1901],[0,255,1901],[0,255,1901],[84,255,1995],[84,255,1995],[64,255,1995],[42,255,1995],[21,255,1995],[0,255,1995],[0,255,1995],[117,255,2073],[117,255,2073],[91,255,2073],[62,255,2073],[32,255,2073],[0,255,2073],[113,255,2137],[113,255,2137],[79,255,2137],[42,255,2137],[0,255,2137],[92,255,2187],[92,255,2187],[50,255,2187],[0,255,2187],[57,255,2231],[57,255,2231],[0,255,2231],[0,255,2231],[0,255,2271],[0,255,2271],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[46,255,1901],[46,255,1901],[34,255,1901],[22,255,1901],[11,255,1901],[0,255,1901],[0,255,1901],[84,255,1995],[84,255,1995],[64,255,1995],[42,255,1995],[21,255,1995],[0,255,1995],[91,255,2073],[91,255,2073],[62,255,2073],[32,255,2073],[0,255,2073],[79,255,2137],[42,255,2137],[0,255,2137],[50,255,2187],[50,255,2187],[0,255,2187],[0,255,2231],[0,255,2231],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[46,255,1901],[46,255,1901],[34,255,1901],[22,255,1901],[11,255,1901],[0,255,1901],[64,255,1995],[64,255,1995],[42,255,1995],[21,255,1995],[0,255,1995],[62,255,2073],[32,255,2073],[0,255,2073],[42,255,2137],[0,255,2137],[0,255,2187],[0,255,2187],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[34,255,1901],[34,255,1901],[22,255,1901],[11,255,1901],[0,255,1901],[42,255,1995],[42,255,1995],[21,255,1995],[0,255,1995],[32,255,2073],[32,255,2073],[0,255,2073],[0,255,2137],[0,255,2137],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[22,255,1901],[22,255,1901],[11,255,1901],[0,255,1901],[21,255,1995],[21,255,1995],[0,255,1995],[0,255,2073],[0,255,2073]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[5,0,14],[5,0,14],[3,0,14],[0,0,14],[0,0,14],[0,0,14],[0,0,14],[0,0,14],[0,0,14],[0,0,14],[12,0,32],[8,0,32],[3,0,32],[0,0,32],[0,0,32],[0,0,32],[19,0,48],[19,0,48],[14,0,48],[8,0,48],[3,0,48],[0,0,48],[0,0,48],[24,0,60],[24,0,60],[18,0,60],[11,0,60],[5,0,60],[0,0,60],[22,0,74],[22,0,74],[14,0,74],[7,0,74],[0,0,74],[17,0,90],[17,0,90],[9,0,90],[9,0,90],[0,0,90],[0,0,90],[11,0,106],[11,0,106],[0,0,106],[0,0,106],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[12,0,32],[8,0,32],[3,0,32],[0,0,32],[0,0,32],[0,0,32],[27,0,70],[27,0,70],[20,0,70],[11,0,70],[3,0,70],[0,0,70],[0,0,70],[39,0,98],[39,0,98],[30,0,98],[19,0,98],[8,0,98],[0,0,98],[38,0,124],[38,0,124],[25,0,124],[12,0,124],[0,0,124],[30,0,150],[30,0,150],[15,0,150],[0,0,150],[18,0,176],[18,0,176],[0,0,176],[0,0,176],[0,0,204],[0,0,204],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[21,0,54],[21,0,54],[15,0,54],[8,0,54],[3,0,54],[0,0,54],[0,0,54],[41,0,104],[41,0,104],[31,0,104],[19,0,104],[8,0,104],[0,0,104],[45,0,146],[45,0,146],[30,0,146],[15,0,146],[0,0,146],[38,0,184],[20,0,184],[0,0,184],[24,0,220],[24,0,220],[0,0,220],[0,0,254],[0,0,254],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[27,0,70],[27,0,70],[20,0,70],[12,0,70],[5,0,70],[0,0,70],[40,0,134],[40,0,134],[26,0,134],[12,0,134],[0,0,134],[39,0,188],[20,0,188],[0,0,188],[26,0,236],[0,0,236],[0,0,278],[0,0,278],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[24,0,84],[24,0,84],[15,0,84],[7,0,84],[0,0,84],[31,0,160],[31,0,160],[15,0,160],[0,0,160],[24,0,224],[24,0,224],[0,0,224],[0,0,278],[0,0,278],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[18,0,100],[18,0,100],[9,0,100],[0,0,100],[18,0,186],[18,0,186],[0,0,186],[0,0,258],[0,0,258]],[[155,255,2805],[155,255,2805],[140,255,2805],[140,255,2805],[113,255,2805],[113,255,2805],[113,255,2805],[134,255,2805],[134,255,2805],[120,255,2805],[120,255,2805],[99,255,2805],[99,255,2805],[62,255,2805],[62,255,2805],[62,255,2805],[110,255,2805],[103,255,2805],[84,255,2805],[54,255,2805],[54,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[81,255,2805],[83,255,2805],[71,255,2805],[44,255,2805],[0,255,2805],[0,255,2805],[47,255,2805],[47,255,2805],[59,255,2805],[56,255,2805],[36,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[33,255,2805],[33,255,2805],[38,255,2805],[27,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[21,255,2805],[21,255,2805],[18,255,2805],[18,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[10,255,2805],[10,255,2805],[0,255,2805],[0,255,2805],[134,255,2805],[134,255,2805],[120,255,2805],[120,255,2805],[99,255,2805],[99,255,2805],[62,255,2805],[62,255,2805],[62,255,2805],[110,255,2805],[110,255,2805],[103,255,2805],[84,255,2805],[84,255,2805],[54,255,2805],[54,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[81,255,2805],[83,255,2805],[71,255,2805],[44,255,2805],[0,255,2805],[0,255,2805],[47,255,2805],[47,255,2805],[59,255,2805],[56,255,2805],[36,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[33,255,2805],[38,255,2805],[27,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[21,255,2805],[18,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[10,255,2805],[10,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[110,255,2805],[110,255,2805],[103,255,2805],[103,255,2805],[84,255,2805],[84,255,2805],[54,255,2805],[54,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[81,255,2805],[83,255,2805],[71,255,2805],[44,255,2805],[0,255,2805],[0,255,2805],[47,255,2805],[47,255,2805],[59,255,2805],[56,255,2805],[36,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[33,255,2805],[38,255,2805],[27,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[21,255,2805],[18,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[10,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[81,255,2805],[81,255,2805],[83,255,2805],[71,255,2805],[44,255,2805],[44,255,2805],[0,255,2805],[0,255,2805],[47,255,2805],[47,255,2805],[59,255,2805],[56,255,2805],[36,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[33,255,2805],[38,255,2805],[27,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[21,255,2805],[18,255,2805],[0,255,2805],[0,255,2805],[10,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[47,255,2805],[47,255,2805],[59,255,2805],[56,255,2805],[36,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[33,255,2805],[38,255,2805],[27,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[21,255,2805],[18,255,2805],[0,255,2805],[0,255,2805],[10,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[33,255,2805],[33,255,2805],[38,255,2805],[27,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[21,255,2805],[18,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[10,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[21,255,2805],[21,255,2805],[18,255,2805],[18,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[10,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[21,0,236],[21,0,236],[19,0,236],[19,0,236],[15,0,236],[15,0,236],[10,0,236],[10,0,236],[10,0,236],[16,0,236],[16,0,236],[15,0,236],[12,0,236],[12,0,236],[8,0,236],[8,0,236],[0,0,236],[0,0,236],[0,0,236],[10,0,236],[11,0,236],[9,0,236],[6,0,236],[0,0,236],[0,0,236],[4,0,236],[4,0,236],[6,0,236],[6,0,236],[4,0,236],[0,0,236],[0,0,236],[0,0,236],[0,0,236],[2,0,236],[2,0,236],[2,0,236],[0,0,236],[0,0,236],[0,0,236],[0,0,236],[0,0,236],[0,0,236],[0,0,236],[0,0,236],[0,0,236],[0,0,236],[0,0,236],[0,0,236],[0,0,236],[0,0,236],[0,0,236],[0,0,236],[33,0,448],[33,0,448],[31,0,448],[31,0,448],[25,0,448],[25,0,448],[16,0,448],[16,0,448],[0,0,448],[0,0,448],[0,0,448],[22,0,448],[24,0,448],[20,0,448],[12,0,448],[0,0,448],[0,0,448],[10,0,448],[10,0,448],[15,0,448],[15,0,448],[9,0,448],[0,0,448],[0,0,448],[0,0,448],[0,0,448],[6,0,448],[8,0,448],[6,0,448],[0,0,448],[0,0,448],[0,0,448],[2,0,448],[2,0,448],[0,0,448],[0,0,448],[0,0,448],[0,0,448],[0,0,448],[0,0,448],[0,0,448],[0,0,448],[0,0,448],[0,0,448],[0,0,448],[35,0,628],[35,0,628],[37,0,628],[31,0,628],[19,0,628],[19,0,628],[0,0,628],[0,0,628],[18,0,628],[18,0,628],[25,0,628],[24,0,628],[15,0,628],[0,0,628],[0,0,628],[0,0,628],[0,0,628],[12,0,628],[15,0,628],[11,0,628],[0,0,628],[0,0,628],[0,0,628],[6,0,628],[6,0,628],[0,0,628],[0,0,628],[2,0,628],[0,0,628],[0,0,628],[0,0,628],[0,0,628],[0,0,628],[0,0,628],[25,0,764],[25,0,764],[33,0,764],[32,0,764],[20,0,764],[0,0,764],[0,0,764],[0,0,764],[0,0,764],[17,0,764],[21,0,764],[15,0,764],[0,0,764],[0,0,764],[0,0,764],[10,0,764],[9,0,764],[0,0,764],[0,0,764],[4,0,764],[0,0,764],[0,0,764],[0,0,764],[0,0,764],[0,0,764],[0,0,864],[0,0,864],[21,0,864],[21,0,864],[26,0,864],[19,0,864],[0,0,864],[0,0,864],[0,0,864],[0,0,864],[13,0,864],[12,0,864],[0,0,864],[0,0,864],[0,0,864],[6,0,864],[0,0,864],[0,0,864],[0,0,864],[0,0,864],[0,0,864],[0,0,864],[0,0,952],[0,0,952],[17,0,952],[17,0,952],[15,0,952],[15,0,952],[0,0,952],[0,0,952],[0,0,952],[0,0,952],[8,0,952],[0,0,952],[0,0,952],[0,0,952],[0,0,952],[0,0,952],[0,0,952]],[[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[15,255,1785],[15,255,1785],[13,255,1785],[13,255,1785],[12,255,1785],[12,255,1785],[8,255,1785],[8,255,1785],[8,255,1785],[21,255,1785],[19,255,1785],[15,255,1785],[11,255,1785],[11,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[23,255,1785],[22,255,1785],[18,255,1785],[11,255,1785],[0,255,1785],[0,255,1785],[19,255,1785],[19,255,1785],[21,255,1785],[19,255,1785],[12,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[15,255,1785],[15,255,1785],[16,255,1785],[11,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[13,255,1785],[13,255,1785],[10,255,1785],[10,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[8,255,1785],[8,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[10,255,1785],[10,255,1785],[9,255,1785],[8,255,1785],[8,255,1785],[6,255,1785],[6,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[13,255,1785],[12,255,1785],[10,255,1785],[7,255,1785],[0,255,1785],[0,255,1785],[12,255,1785],[12,255,1785],[13,255,1785],[11,255,1785],[7,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[11,255,1785],[11,255,1785],[7,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[9,255,1785],[7,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[6,255,1785],[6,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[6,255,1785],[5,255,1785],[5,255,1785],[4,255,1785],[0,255,1785],[0,255,1785],[6,255,1785],[6,255,1785],[6,255,1785],[5,255,1785],[4,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[6,255,1785],[5,255,1785],[3,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[6,255,1785],[4,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[4,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[2,255,1785],[2,255,1785],[2,255,1785],[2,255,1785],[2,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[2,255,1785],[1,255,1785],[1,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[2,255,1785],[1,255,1785],[0,255,1785],[0,255,1785],[2,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0]]]
def h0 : List (List (List Nat)) := [[[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[99,99,594],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[159,159,954],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[231,231,1386],[231,231,1386],[231,231,1386],[231,231,1386],[231,231,1386],[231,231,1386],[231,231,1386],[231,231,1386],[231,231,1386],[231,231,1386],[231,231,1386],[231,231,1386],[231,231,1386],[231,231,1386],[231,231,1386],[231,231,1386],[231,231,1386],[231,231,1386],[231,231,1386],[231,231,1386],[231,231,1386],[231,231,1386],[231,231,1386],[231,231,1386]],[[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[126,510,1908],[126,510,1908],[126,510,1908],[126,510,1908],[126,510,1908],[126,510,1908],[126,510,1908],[126,510,1908],[126,510,1908],[126,510,1908],[126,510,1908],[126,510,1908],[126,510,1908],[126,510,1908],[163,510,2019],[163,510,2019],[163,510,2019],[163,510,2019],[163,510,2019],[163,510,2019],[163,510,2019],[163,510,2019],[163,510,2019],[163,510,2019],[191,510,2103],[191,510,2103],[191,510,2103],[191,510,2103],[191,510,2103],[191,510,2103],[191,510,2103],[191,510,2103],[213,510,2169],[213,510,2169],[213,510,2169],[213,510,2169],[213,510,2169],[213,510,2169],[213,510,2169],[213,510,2169],[213,510,2169],[233,510,2229],[233,510,2229],[233,510,2229],[233,510,2229],[233,510,2229],[233,510,2229],[233,510,2229],[233,510,2229],[233,510,2229],[233,510,2229],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[126,510,1908],[126,510,1908],[126,510,1908],[126,510,1908],[126,510,1908],[126,510,1908],[126,510,1908],[126,510,1908],[163,510,2019],[163,510,2019],[163,510,2019],[163,510,2019],[163,510,2019],[163,510,2019],[191,510,2103],[191,510,2103],[191,510,2103],[191,510,2103],[191,510,2103],[213,510,2169],[213,510,2169],[213,510,2169],[213,510,2169],[233,510,2229],[233,510,2229],[233,510,2229],[233,510,2229],[233,510,2229],[233,510,2229],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[126,510,1908],[126,510,1908],[126,510,1908],[126,510,1908],[126,510,1908],[126,510,1908],[163,510,2019],[163,510,2019],[163,510,2019],[163,510,2019],[163,510,2019],[191,510,2103],[191,510,2103],[191,510,2103],[191,510,2103],[213,510,2169],[213,510,2169],[213,510,2169],[233,510,2229],[233,510,2229],[233,510,2229],[233,510,2229],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[126,510,1908],[126,510,1908],[126,510,1908],[126,510,1908],[126,510,1908],[163,510,2019],[163,510,2019],[163,510,2019],[163,510,2019],[191,510,2103],[191,510,2103],[191,510,2103],[213,510,2169],[213,510,2169],[233,510,2229],[233,510,2229],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[74,510,1752],[126,510,1908],[126,510,1908],[126,510,1908],[126,510,1908],[163,510,2019],[163,510,2019],[163,510,2019],[191,510,2103],[191,510,2103],[213,510,2169],[213,510,2169]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[25,0,75],[25,0,75],[25,0,75],[25,0,75],[25,0,75],[25,0,75],[25,0,75],[25,0,75],[25,0,75],[25,0,75],[48,0,144],[48,0,144],[48,0,144],[48,0,144],[48,0,144],[48,0,144],[48,0,144],[48,0,144],[62,0,186],[62,0,186],[62,0,186],[62,0,186],[62,0,186],[62,0,186],[72,0,216],[72,0,216],[72,0,216],[72,0,216],[72,0,216],[80,0,240],[80,0,240],[80,0,240],[80,0,240],[89,0,267],[89,0,267],[89,0,267],[89,0,267],[89,0,267],[89,0,267],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[46,0,138],[46,0,138],[46,0,138],[46,0,138],[46,0,138],[46,0,138],[46,0,138],[46,0,138],[79,0,237],[79,0,237],[79,0,237],[79,0,237],[79,0,237],[79,0,237],[101,0,303],[101,0,303],[101,0,303],[101,0,303],[101,0,303],[117,0,351],[117,0,351],[117,0,351],[117,0,351],[130,0,390],[130,0,390],[130,0,390],[143,0,429],[143,0,429],[143,0,429],[143,0,429],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[57,0,171],[57,0,171],[57,0,171],[57,0,171],[57,0,171],[57,0,171],[98,0,294],[98,0,294],[98,0,294],[98,0,294],[98,0,294],[126,0,378],[126,0,378],[126,0,378],[126,0,378],[147,0,441],[147,0,441],[147,0,441],[164,0,492],[164,0,492],[180,0,540],[180,0,540],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[66,0,198],[66,0,198],[66,0,198],[66,0,198],[66,0,198],[113,0,339],[113,0,339],[113,0,339],[113,0,339],[146,0,438],[146,0,438],[146,0,438],[171,0,513],[171,0,513],[191,0,573],[191,0,573]],[[59,765,2354],[59,765,2354],[59,765,2354],[59,765,2354],[59,765,2354],[104,765,2399],[104,765,2399],[104,765,2399],[139,765,2434],[139,765,2434],[168,765,2463],[168,765,2463],[190,765,2485],[190,765,2485],[208,765,2503],[208,765,2503],[224,765,2519],[224,765,2519],[224,765,2519],[239,765,2534],[239,765,2534],[239,765,2534],[239,765,2534],[239,765,2534],[239,765,2534],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[59,765,2354],[59,765,2354],[59,765,2354],[104,765,2399],[104,765,2399],[139,765,2434],[168,765,2463],[190,765,2485],[208,765,2503],[208,765,2503],[224,765,2519],[224,765,2519],[224,765,2519],[239,765,2534],[239,765,2534],[239,765,2534],[239,765,2534],[239,765,2534],[0,765,2295],[0,765,2295],[0,765,2295],[59,765,2354],[59,765,2354],[104,765,2399],[139,765,2434],[168,765,2463],[190,765,2485],[208,765,2503],[208,765,2503],[224,765,2519],[224,765,2519],[224,765,2519],[0,765,2295],[0,765,2295],[59,765,2354],[59,765,2354],[104,765,2399],[139,765,2434],[168,765,2463],[190,765,2485],[208,765,2503],[208,765,2503],[0,765,2295],[0,765,2295],[59,765,2354],[104,765,2399],[139,765,2434],[168,765,2463],[190,765,2485],[190,765,2485],[0,765,2295],[0,765,2295],[59,765,2354],[59,765,2354],[104,765,2399],[139,765,2434],[139,765,2434],[168,765,2463],[168,765,2463],[0,765,2295],[0,765,2295],[0,765,2295],[59,765,2354],[59,765,2354],[104,765,2399],[104,765,2399],[139,765,2434],[139,765,2434],[139,765,2434],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[59,765,2354],[59,765,2354],[104,765,2399],[104,765,2399],[139,765,2434],[168,765,2463],[190,765,2485],[208,765,2503],[208,765,2503],[224,765,2519],[224,765,2519],[239,765,2534],[239,765,2534],[239,765,2534],[239,765,2534],[239,765,2534],[0,765,2295],[0,765,2295],[59,765,2354],[104,765,2399],[139,765,2434],[168,765,2463],[190,765,2485],[208,765,2503],[224,765,2519],[224,765,2519],[0,765,2295],[0,765,2295],[59,765,2354],[104,765,2399],[139,765,2434],[168,765,2463],[190,765,2485],[208,765,2503],[0,765,2295],[59,765,2354],[104,765,2399],[139,765,2434],[168,765,2463],[190,765,2485],[0,765,2295],[59,765,2354],[104,765,2399],[139,765,2434],[168,765,2463],[0,765,2295],[59,765,2354],[104,765,2399],[139,765,2434],[0,765,2295],[0,765,2295],[59,765,2354],[59,765,2354],[104,765,2399],[104,765,2399],[0,765,2295],[0,765,2295],[0,765,2295],[59,765,2354],[104,765,2399],[139,765,2434],[168,765,2463],[190,765,2485],[208,765,2503],[224,765,2519],[224,765,2519],[0,765,2295],[0,765,2295],[59,765,2354],[104,765,2399],[139,765,2434],[168,765,2463],[190,765,2485],[208,765,2503],[0,765,2295],[59,765,2354],[104,765,2399],[139,765,2434],[168,765,2463],[190,765,2485],[0,765,2295],[59,765,2354],[104,765,2399],[139,765,2434],[168,765,2463],[0,765,2295],[59,765,2354],[104,765,2399],[139,765,2434],[0,765,2295],[59,765,2354],[104,765,2399],[0,765,2295],[0,765,2295],[59,765,2354],[59,765,2354],[0,765,2295],[0,765,2295],[59,765,2354],[104,765,2399],[139,765,2434],[168,765,2463],[190,765,2485],[208,765,2503],[208,765,2503],[0,765,2295],[59,765,2354],[104,765,2399],[139,765,2434],[168,765,2463],[190,765,2485],[0,765,2295],[59,765,2354],[104,765,2399],[139,765,2434],[168,765,2463],[0,765,2295],[59,765,2354],[104,765,2399],[139,765,2434],[0,765,2295],[59,765,2354],[104,765,2399],[0,765,2295],[59,765,2354],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[59,765,2354],[104,765,2399],[139,765,2434],[168,765,2463],[190,765,2485],[190,765,2485],[0,765,2295],[59,765,2354],[104,765,2399],[139,765,2434],[168,765,2463],[0,765,2295],[59,765,2354],[104,765,2399],[139,765,2434],[0,765,2295],[59,765,2354],[104,765,2399],[0,765,2295],[59,765,2354],[0,765,2295],[0,765,2295]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,99,297],[0,99,297],[0,99,297],[0,99,297],[0,99,297],[17,99,314],[17,99,314],[34,99,331],[34,99,331],[45,99,342],[56,99,353],[64,99,361],[71,99,368],[71,99,368],[79,99,376],[79,99,376],[88,99,385],[88,99,385],[88,99,385],[88,99,385],[88,99,385],[0,99,297],[0,99,297],[17,99,314],[34,99,331],[45,99,342],[56,99,353],[64,99,361],[71,99,368],[79,99,376],[79,99,376],[0,99,297],[0,99,297],[17,99,314],[34,99,331],[45,99,342],[56,99,353],[64,99,361],[71,99,368],[0,99,297],[17,99,314],[34,99,331],[45,99,342],[56,99,353],[64,99,361],[0,99,297],[17,99,314],[34,99,331],[45,99,342],[56,99,353],[0,99,297],[17,99,314],[34,99,331],[45,99,342],[0,99,297],[0,99,297],[17,99,314],[17,99,314],[34,99,331],[34,99,331],[0,159,477],[0,159,477],[0,159,477],[31,159,508],[57,159,534],[77,159,554],[94,159,571],[107,159,584],[118,159,595],[130,159,607],[130,159,607],[0,159,477],[0,159,477],[31,159,508],[57,159,534],[77,159,554],[94,159,571],[107,159,584],[118,159,595],[0,159,477],[31,159,508],[57,159,534],[77,159,554],[94,159,571],[107,159,584],[0,159,477],[31,159,508],[57,159,534],[77,159,554],[94,159,571],[0,159,477],[31,159,508],[57,159,534],[77,159,554],[0,159,477],[31,159,508],[57,159,534],[0,159,477],[0,159,477],[31,159,508],[31,159,508],[0,200,600],[0,200,600],[42,200,642],[76,200,676],[102,200,702],[124,200,724],[141,200,741],[155,200,755],[155,200,755],[0,200,600],[42,200,642],[76,200,676],[102,200,702],[124,200,724],[141,200,741],[0,200,600],[42,200,642],[76,200,676],[102,200,702],[124,200,724],[0,200,600],[42,200,642],[76,200,676],[102,200,702],[0,200,600],[42,200,642],[76,200,676],[0,200,600],[42,200,642],[0,200,600],[0,200,600],[0,231,693],[0,231,693],[51,231,744],[91,231,784],[122,231,815],[148,231,841],[168,231,861],[168,231,861],[0,231,693],[51,231,744],[91,231,784],[122,231,815],[148,231,841],[0,231,693],[51,231,744],[91,231,784],[122,231,815],[0,231,693],[51,231,744],[91,231,784],[0,231,693],[51,231,744],[0,231,693],[0,231,693]],[[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[12,510,1542],[12,510,1542],[12,510,1542],[22,510,1552],[22,510,1552],[30,510,1560],[36,510,1566],[42,510,1572],[49,510,1579],[49,510,1579],[56,510,1586],[56,510,1586],[56,510,1586],[63,510,1593],[63,510,1593],[63,510,1593],[63,510,1593],[63,510,1593],[0,510,1530],[0,510,1530],[0,510,1530],[23,510,1553],[23,510,1553],[40,510,1570],[54,510,1584],[65,510,1595],[76,510,1606],[87,510,1617],[87,510,1617],[98,510,1628],[98,510,1628],[98,510,1628],[0,510,1530],[0,510,1530],[31,510,1561],[31,510,1561],[54,510,1584],[73,510,1603],[89,510,1619],[104,510,1634],[118,510,1648],[118,510,1648],[0,510,1530],[0,510,1530],[37,510,1567],[66,510,1596],[90,510,1620],[110,510,1640],[128,510,1658],[128,510,1658],[0,510,1530],[0,510,1530],[43,510,1573],[43,510,1573],[77,510,1607],[105,510,1635],[105,510,1635],[128,510,1658],[128,510,1658],[0,510,1530],[0,510,1530],[0,510,1530],[50,510,1580],[50,510,1580],[89,510,1619],[89,510,1619],[120,510,1650],[120,510,1650],[120,510,1650],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[12,510,1542],[22,510,1552],[30,510,1560],[36,510,1566],[42,510,1572],[49,510,1579],[56,510,1586],[56,510,1586],[0,510,1530],[0,510,1530],[23,510,1553],[40,510,1570],[54,510,1584],[65,510,1595],[76,510,1606],[87,510,1617],[0,510,1530],[31,510,1561],[54,510,1584],[73,510,1603],[89,510,1619],[104,510,1634],[0,510,1530],[37,510,1567],[66,510,1596],[90,510,1620],[110,510,1640],[0,510,1530],[43,510,1573],[77,510,1607],[105,510,1635],[0,510,1530],[0,510,1530],[50,510,1580],[50,510,1580],[89,510,1619],[89,510,1619],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[12,510,1542],[22,510,1552],[30,510,1560],[36,510,1566],[42,510,1572],[49,510,1579],[0,510,1530],[23,510,1553],[40,510,1570],[54,510,1584],[65,510,1595],[76,510,1606],[0,510,1530],[31,510,1561],[54,510,1584],[73,510,1603],[89,510,1619],[0,510,1530],[37,510,1567],[66,510,1596],[90,510,1620],[0,510,1530],[43,510,1573],[77,510,1607],[0,510,1530],[0,510,1530],[50,510,1580],[50,510,1580],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[12,510,1542],[22,510,1552],[30,510,1560],[36,510,1566],[42,510,1572],[0,510,1530],[23,510,1553],[40,510,1570],[54,510,1584],[65,510,1595],[0,510,1530],[31,510,1561],[54,510,1584],[73,510,1603],[0,510,1530],[37,510,1567],[66,510,1596],[0,510,1530],[43,510,1573],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[12,510,1542],[22,510,1552],[30,510,1560],[36,510,1566],[0,510,1530],[23,510,1553],[40,510,1570],[54,510,1584],[0,510,1530],[31,510,1561],[54,510,1584],[0,510,1530],[37,510,1567],[0,510,1530],[0,510,1530]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[5,0,5],[8,0,8],[10,0,10],[12,0,12],[14,0,14],[16,0,16],[16,0,16],[0,0,0],[0,0,0],[5,0,5],[13,0,13],[18,0,18],[21,0,21],[24,0,24],[27,0,27],[0,0,0],[8,0,8],[18,0,18],[24,0,24],[28,0,28],[32,0,32],[0,0,0],[10,0,10],[22,0,22],[29,0,29],[34,0,34],[0,0,0],[12,0,12],[25,0,25],[33,0,33],[0,0,0],[0,0,0],[14,0,14],[14,0,14],[29,0,29],[29,0,29],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[5,0,5],[12,0,12],[17,0,17],[20,0,20],[23,0,23],[26,0,26],[0,0,0],[12,0,12],[23,0,23],[31,0,31],[36,0,36],[41,0,41],[0,0,0],[17,0,17],[31,0,31],[41,0,41],[48,0,48],[0,0,0],[20,0,20],[37,0,37],[49,0,49],[0,0,0],[23,0,23],[42,0,42],[0,0,0],[0,0,0],[26,0,26],[26,0,26],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[8,0,8],[16,0,16],[22,0,22],[26,0,26],[30,0,30],[0,0,0],[17,0,17],[30,0,30],[40,0,40],[47,0,47],[0,0,0],[23,0,23],[40,0,40],[53,0,53],[0,0,0],[27,0,27],[48,0,48],[0,0,0],[31,0,31],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[10,0,10],[19,0,19],[26,0,26],[31,0,31],[0,0,0],[20,0,20],[35,0,35],[47,0,47],[0,0,0],[27,0,27],[47,0,47],[0,0,0],[32,0,32],[0,0,0],[0,0,0]],[[240,765,2805],[240,765,2805],[240,765,2805],[240,765,2805],[240,765,2805],[224,765,2805],[224,765,2805],[224,765,2805],[206,765,2805],[206,765,2805],[187,765,2805],[187,765,2805],[165,765,2805],[165,765,2805],[136,765,2805],[136,765,2805],[101,765,2805],[101,765,2805],[101,765,2805],[56,765,2805],[56,765,2805],[56,765,2805],[56,765,2805],[56,765,2805],[56,765,2805],[240,765,2805],[240,765,2805],[240,765,2805],[240,765,2805],[240,765,2805],[224,765,2805],[224,765,2805],[224,765,2805],[206,765,2805],[206,765,2805],[187,765,2805],[165,765,2805],[136,765,2805],[101,765,2805],[101,765,2805],[56,765,2805],[56,765,2805],[56,765,2805],[0,765,2805],[0,765,2805],[0,765,2805],[0,765,2805],[0,765,2805],[224,765,2805],[224,765,2805],[224,765,2805],[206,765,2805],[206,765,2805],[187,765,2805],[165,765,2805],[136,765,2805],[101,765,2805],[56,765,2805],[56,765,2805],[0,765,2805],[0,765,2805],[0,765,2805],[206,765,2805],[206,765,2805],[187,765,2805],[187,765,2805],[165,765,2805],[136,765,2805],[101,765,2805],[56,765,2805],[0,765,2805],[0,765,2805],[187,765,2805],[187,765,2805],[165,765,2805],[136,765,2805],[101,765,2805],[56,765,2805],[0,765,2805],[0,765,2805],[165,765,2805],[165,765,2805],[136,765,2805],[136,765,2805],[101,765,2805],[56,765,2805],[56,765,2805],[0,765,2805],[0,765,2805],[136,765,2805],[136,765,2805],[136,765,2805],[101,765,2805],[101,765,2805],[56,765,2805],[56,765,2805],[0,765,2805],[0,765,2805],[0,765,2805],[240,765,2805],[240,765,2805],[240,765,2805],[240,765,2805],[240,765,2805],[224,765,2805],[224,765,2805],[206,765,2805],[206,765,2805],[187,765,2805],[165,765,2805],[136,765,2805],[101,765,2805],[101,765,2805],[56,765,2805],[56,765,2805],[0,765,2805],[0,765,2805],[0,765,2805],[0,765,2805],[0,765,2805],[224,765,2805],[224,765,2805],[206,765,2805],[187,765,2805],[165,765,2805],[136,765,2805],[101,765,2805],[56,765,2805],[0,765,2805],[0,765,2805],[206,765,2805],[206,765,2805],[187,765,2805],[165,765,2805],[136,765,2805],[101,765,2805],[56,765,2805],[0,765,2805],[187,765,2805],[165,765,2805],[136,765,2805],[101,765,2805],[56,765,2805],[0,765,2805],[165,765,2805],[136,765,2805],[101,765,2805],[56,765,2805],[0,765,2805],[136,765,2805],[101,765,2805],[56,765,2805],[0,765,2805],[101,765,2805],[101,765,2805],[56,765,2805],[56,765,2805],[0,765,2805],[0,765,2805],[224,765,2805],[224,765,2805],[224,765,2805],[206,765,2805],[187,765,2805],[165,765,2805],[136,765,2805],[101,765,2805],[56,765,2805],[0,765,2805],[0,765,2805],[206,765,2805],[206,765,2805],[187,765,2805],[165,765,2805],[136,765,2805],[101,765,2805],[56,765,2805],[0,765,2805],[187,765,2805],[165,765,2805],[136,765,2805],[101,765,2805],[56,765,2805],[0,765,2805],[165,765,2805],[136,765,2805],[101,765,2805],[56,765,2805],[0,765,2805],[136,765,2805],[101,765,2805],[56,765,2805],[0,765,2805],[101,765,2805],[56,765,2805],[0,765,2805],[56,765,2805],[56,765,2805],[0,765,2805],[0,765,2805],[206,765,2805],[206,765,2805],[187,765,2805],[165,765,2805],[136,765,2805],[101,765,2805],[56,765,2805],[0,765,2805],[0,765,2805],[187,765,2805],[165,765,2805],[136,765,2805],[101,765,2805],[56,765,2805],[0,765,2805],[165,765,2805],[136,765,2805],[101,765,2805],[56,765,2805],[0,765,2805],[136,765,2805],[101,765,2805],[56,765,2805],[0,765,2805],[101,765,2805],[56,765,2805],[0,765,2805],[56,765,2805],[0,765,2805],[0,765,2805],[0,765,2805],[187,765,2805],[187,765,2805],[165,765,2805],[136,765,2805],[101,765,2805],[56,765,2805],[0,765,2805],[0,765,2805],[165,765,2805],[136,765,2805],[101,765,2805],[56,765,2805],[0,765,2805],[136,765,2805],[101,765,2805],[56,765,2805],[0,765,2805],[101,765,2805],[56,765,2805],[0,765,2805],[56,765,2805],[0,765,2805],[0,765,2805],[0,765,2805]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[89,99,495],[89,99,495],[89,99,495],[89,99,495],[89,99,495],[80,99,495],[80,99,495],[72,99,495],[72,99,495],[64,99,495],[56,99,495],[45,99,495],[34,99,495],[34,99,495],[17,99,495],[17,99,495],[0,99,495],[0,99,495],[0,99,495],[0,99,495],[0,99,495],[80,99,495],[80,99,495],[72,99,495],[64,99,495],[56,99,495],[45,99,495],[34,99,495],[17,99,495],[0,99,495],[0,99,495],[72,99,495],[72,99,495],[64,99,495],[56,99,495],[45,99,495],[34,99,495],[17,99,495],[0,99,495],[64,99,495],[56,99,495],[45,99,495],[34,99,495],[17,99,495],[0,99,495],[56,99,495],[45,99,495],[34,99,495],[17,99,495],[0,99,495],[45,99,495],[34,99,495],[17,99,495],[0,99,495],[34,99,495],[34,99,495],[17,99,495],[17,99,495],[0,99,495],[0,99,495],[131,159,795],[131,159,795],[131,159,795],[118,159,795],[106,159,795],[93,159,795],[76,159,795],[56,159,795],[30,159,795],[0,159,795],[0,159,795],[118,159,795],[118,159,795],[106,159,795],[93,159,795],[76,159,795],[56,159,795],[30,159,795],[0,159,795],[106,159,795],[93,159,795],[76,159,795],[56,159,795],[30,159,795],[0,159,795],[93,159,795],[76,159,795],[56,159,795],[30,159,795],[0,159,795],[76,159,795],[56,159,795],[30,159,795],[0,159,795],[56,159,795],[30,159,795],[0,159,795],[30,159,795],[30,159,795],[0,159,795],[0,159,795],[153,200,1000],[153,200,1000],[138,200,1000],[121,200,1000],[99,200,1000],[73,200,1000],[39,200,1000],[0,200,1000],[0,200,1000],[138,200,1000],[121,200,1000],[99,200,1000],[73,200,1000],[39,200,1000],[0,200,1000],[121,200,1000],[99,200,1000],[73,200,1000],[39,200,1000],[0,200,1000],[99,200,1000],[73,200,1000],[39,200,1000],[0,200,1000],[73,200,1000],[39,200,1000],[0,200,1000],[39,200,1000],[0,200,1000],[0,200,1000],[0,200,1000],[165,231,1155],[165,231,1155],[145,231,1155],[119,231,1155],[88,231,1155],[48,231,1155],[0,231,1155],[0,231,1155],[145,231,1155],[119,231,1155],[88,231,1155],[48,231,1155],[0,231,1155],[119,231,1155],[88,231,1155],[48,231,1155],[0,231,1155],[88,231,1155],[48,231,1155],[0,231,1155],[48,231,1155],[0,231,1155],[0,231,1155],[0,231,1155]],[[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[64,510,1678],[64,510,1678],[64,510,1678],[64,510,1678],[64,510,1678],[56,510,1678],[56,510,1678],[56,510,1678],[49,510,1678],[49,510,1678],[42,510,1678],[36,510,1678],[30,510,1678],[22,510,1678],[22,510,1678],[11,510,1678],[11,510,1678],[11,510,1678],[0,510,1678],[0,510,1678],[0,510,1678],[0,510,1678],[0,510,1678],[98,510,1782],[98,510,1782],[98,510,1782],[86,510,1782],[86,510,1782],[75,510,1782],[64,510,1782],[53,510,1782],[39,510,1782],[21,510,1782],[21,510,1782],[0,510,1782],[0,510,1782],[0,510,1782],[116,510,1856],[116,510,1856],[102,510,1856],[102,510,1856],[87,510,1856],[71,510,1856],[52,510,1856],[28,510,1856],[0,510,1856],[0,510,1856],[125,510,1912],[125,510,1912],[107,510,1912],[87,510,1912],[63,510,1912],[34,510,1912],[0,510,1912],[0,510,1912],[125,510,1956],[125,510,1956],[102,510,1956],[102,510,1956],[74,510,1956],[40,510,1956],[40,510,1956],[0,510,1956],[0,510,1956],[117,510,1996],[117,510,1996],[117,510,1996],[86,510,1996],[86,510,1996],[47,510,1996],[47,510,1996],[0,510,1996],[0,510,1996],[0,510,1996],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[56,510,1678],[56,510,1678],[49,510,1678],[42,510,1678],[36,510,1678],[30,510,1678],[22,510,1678],[11,510,1678],[0,510,1678],[0,510,1678],[86,510,1782],[86,510,1782],[75,510,1782],[64,510,1782],[53,510,1782],[39,510,1782],[21,510,1782],[0,510,1782],[102,510,1856],[87,510,1856],[71,510,1856],[52,510,1856],[28,510,1856],[0,510,1856],[107,510,1912],[87,510,1912],[63,510,1912],[34,510,1912],[0,510,1912],[102,510,1956],[74,510,1956],[40,510,1956],[0,510,1956],[86,510,1996],[86,510,1996],[47,510,1996],[47,510,1996],[0,510,1996],[0,510,1996],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[49,510,1678],[49,510,1678],[42,510,1678],[36,510,1678],[30,510,1678],[22,510,1678],[11,510,1678],[0,510,1678],[75,510,1782],[64,510,1782],[53,510,1782],[39,510,1782],[21,510,1782],[0,510,1782],[87,510,1856],[71,510,1856],[52,510,1856],[28,510,1856],[0,510,1856],[87,510,1912],[63,510,1912],[34,510,1912],[0,510,1912],[74,510,1956],[40,510,1956],[0,510,1956],[47,510,1996],[47,510,1996],[0,510,1996],[0,510,1996],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[42,510,1678],[36,510,1678],[30,510,1678],[22,510,1678],[11,510,1678],[0,510,1678],[64,510,1782],[53,510,1782],[39,510,1782],[21,510,1782],[0,510,1782],[71,510,1856],[52,510,1856],[28,510,1856],[0,510,1856],[63,510,1912],[34,510,1912],[0,510,1912],[40,510,1956],[0,510,1956],[0,510,1996],[0,510,1996],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[36,510,1678],[30,510,1678],[22,510,1678],[11,510,1678],[0,510,1678],[53,510,1782],[39,510,1782],[21,510,1782],[0,510,1782],[52,510,1856],[28,510,1856],[0,510,1856],[34,510,1912],[0,510,1912],[0,510,1956],[0,510,1956]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[17,0,50],[17,0,50],[15,0,50],[13,0,50],[11,0,50],[9,0,50],[6,0,50],[0,0,50],[0,0,50],[0,0,50],[28,0,96],[28,0,96],[25,0,96],[22,0,96],[19,0,96],[14,0,96],[5,0,96],[0,0,96],[33,0,124],[29,0,124],[25,0,124],[19,0,124],[8,0,124],[0,0,124],[34,0,144],[29,0,144],[22,0,144],[10,0,144],[0,0,144],[33,0,160],[25,0,160],[12,0,160],[0,0,160],[29,0,178],[29,0,178],[14,0,178],[14,0,178],[0,0,178],[0,0,178],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[27,0,92],[27,0,92],[24,0,92],[21,0,92],[18,0,92],[13,0,92],[5,0,92],[0,0,92],[42,0,158],[37,0,158],[32,0,158],[24,0,158],[12,0,158],[0,0,158],[48,0,202],[41,0,202],[31,0,202],[16,0,202],[0,0,202],[48,0,234],[36,0,234],[19,0,234],[0,0,234],[41,0,260],[22,0,260],[0,0,260],[25,0,286],[25,0,286],[0,0,286],[0,0,286],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[30,0,114],[26,0,114],[22,0,114],[16,0,114],[7,0,114],[0,0,114],[46,0,196],[39,0,196],[29,0,196],[15,0,196],[0,0,196],[51,0,252],[38,0,252],[20,0,252],[0,0,252],[45,0,294],[24,0,294],[0,0,294],[28,0,328],[0,0,328],[0,0,360],[0,0,360],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[31,0,132],[26,0,132],[19,0,132],[9,0,132],[0,0,132],[46,0,226],[34,0,226],[18,0,226],[0,0,226],[45,0,292],[24,0,292],[0,0,292],[29,0,342],[0,0,342],[0,0,382],[0,0,382]],[[49,765,2295],[49,765,2295],[49,765,2295],[49,765,2295],[49,765,2295],[76,765,2295],[76,765,2295],[76,765,2295],[92,765,2295],[92,765,2295],[102,765,2295],[102,765,2295],[102,765,2295],[102,765,2295],[91,765,2295],[91,765,2295],[73,765,2295],[73,765,2295],[73,765,2295],[46,765,2295],[46,765,2295],[46,765,2295],[46,765,2295],[46,765,2295],[46,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[41,765,2295],[41,765,2295],[41,765,2295],[64,765,2295],[64,765,2295],[77,765,2295],[84,765,2295],[77,765,2295],[63,765,2295],[63,765,2295],[39,765,2295],[39,765,2295],[39,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[33,765,2295],[33,765,2295],[52,765,2295],[62,765,2295],[62,765,2295],[52,765,2295],[33,765,2295],[33,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[26,765,2295],[26,765,2295],[41,765,2295],[44,765,2295],[41,765,2295],[26,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[20,765,2295],[28,765,2295],[28,765,2295],[20,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[13,765,2295],[13,765,2295],[17,765,2295],[13,765,2295],[13,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[8,765,2295],[8,765,2295],[8,765,2295],[8,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[41,765,2295],[41,765,2295],[64,765,2295],[64,765,2295],[77,765,2295],[84,765,2295],[77,765,2295],[63,765,2295],[63,765,2295],[39,765,2295],[39,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[33,765,2295],[52,765,2295],[62,765,2295],[62,765,2295],[52,765,2295],[33,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[26,765,2295],[41,765,2295],[44,765,2295],[41,765,2295],[26,765,2295],[0,765,2295],[0,765,2295],[20,765,2295],[28,765,2295],[28,765,2295],[20,765,2295],[0,765,2295],[0,765,2295],[13,765,2295],[17,765,2295],[13,765,2295],[0,765,2295],[0,765,2295],[8,765,2295],[8,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[4,765,2295],[4,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[33,765,2295],[52,765,2295],[62,765,2295],[62,765,2295],[52,765,2295],[33,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[26,765,2295],[41,765,2295],[44,765,2295],[41,765,2295],[26,765,2295],[0,765,2295],[0,765,2295],[20,765,2295],[28,765,2295],[28,765,2295],[20,765,2295],[0,765,2295],[0,765,2295],[13,765,2295],[17,765,2295],[13,765,2295],[0,765,2295],[0,765,2295],[8,765,2295],[8,765,2295],[0,765,2295],[0,765,2295],[4,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[26,765,2295],[41,765,2295],[44,765,2295],[41,765,2295],[26,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[20,765,2295],[28,765,2295],[28,765,2295],[20,765,2295],[0,765,2295],[0,765,2295],[13,765,2295],[17,765,2295],[13,765,2295],[0,765,2295],[0,765,2295],[8,765,2295],[8,765,2295],[0,765,2295],[0,765,2295],[4,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[20,765,2295],[28,765,2295],[28,765,2295],[20,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[13,765,2295],[17,765,2295],[13,765,2295],[0,765,2295],[0,765,2295],[8,765,2295],[8,765,2295],[0,765,2295],[0,765,2295],[4,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,99,297],[0,99,297],[0,99,297],[0,99,297],[0,99,297],[9,99,297],[9,99,297],[14,99,297],[14,99,297],[15,99,297],[18,99,297],[15,99,297],[13,99,297],[13,99,297],[9,99,297],[9,99,297],[0,99,297],[0,99,297],[0,99,297],[0,99,297],[0,99,297],[0,99,297],[0,99,297],[7,99,297],[10,99,297],[11,99,297],[11,99,297],[10,99,297],[7,99,297],[0,99,297],[0,99,297],[0,99,297],[0,99,297],[5,99,297],[7,99,297],[5,99,297],[7,99,297],[5,99,297],[0,99,297],[0,99,297],[3,99,297],[2,99,297],[2,99,297],[3,99,297],[0,99,297],[0,99,297],[0,99,297],[0,99,297],[0,99,297],[0,99,297],[0,99,297],[0,99,297],[0,99,297],[0,99,297],[0,99,297],[0,99,297],[0,99,297],[0,99,297],[0,99,297],[0,99,297],[0,159,477],[0,159,477],[0,159,477],[12,159,477],[19,159,477],[23,159,477],[23,159,477],[19,159,477],[12,159,477],[0,159,477],[0,159,477],[0,159,477],[0,159,477],[9,159,477],[14,159,477],[14,159,477],[14,159,477],[9,159,477],[0,159,477],[0,159,477],[6,159,477],[7,159,477],[7,159,477],[6,159,477],[0,159,477],[0,159,477],[2,159,477],[2,159,477],[2,159,477],[0,159,477],[0,159,477],[0,159,477],[0,159,477],[0,159,477],[0,159,477],[0,159,477],[0,159,477],[0,159,477],[0,159,477],[0,159,477],[0,159,477],[0,200,600],[0,200,600],[14,200,600],[23,200,600],[24,200,600],[23,200,600],[14,200,600],[0,200,600],[0,200,600],[0,200,600],[10,200,600],[14,200,600],[14,200,600],[10,200,600],[0,200,600],[0,200,600],[5,200,600],[7,200,600],[5,200,600],[0,200,600],[0,200,600],[2,200,600],[2,200,600],[0,200,600],[0,200,600],[0,200,600],[0,200,600],[0,200,600],[0,200,600],[0,200,600],[0,200,600],[0,231,693],[0,231,693],[15,231,693],[21,231,693],[21,231,693],[15,231,693],[0,231,693],[0,231,693],[0,231,693],[9,231,693],[12,231,693],[9,231,693],[0,231,693],[0,231,693],[5,231,693],[5,231,693],[0,231,693],[0,231,693],[2,231,693],[0,231,693],[0,231,693],[0,231,693],[0,231,693],[0,231,693]],[[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[4,510,1530],[4,510,1530],[4,510,1530],[4,510,1530],[4,510,1530],[3,510,1530],[3,510,1530],[3,510,1530],[4,510,1530],[4,510,1530],[4,510,1530],[4,510,1530],[4,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[4,510,1530],[4,510,1530],[4,510,1530],[4,510,1530],[4,510,1530],[4,510,1530],[4,510,1530],[4,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[3,510,1530],[3,510,1530],[4,510,1530],[4,510,1530],[4,510,1530],[3,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[3,510,1530],[4,510,1530],[4,510,1530],[3,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[3,510,1530],[3,510,1530],[4,510,1530],[3,510,1530],[3,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[4,510,1530],[4,510,1530],[4,510,1530],[4,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[2,510,1530],[1,510,1530],[1,510,1530],[1,510,1530],[1,510,1530],[2,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[1,510,1530],[1,510,1530],[1,510,1530],[1,510,1530],[1,510,1530],[0,510,1530],[0,510,1530],[1,510,1530],[1,510,1530],[1,510,1530],[1,510,1530],[0,510,1530],[0,510,1530],[1,510,1530],[1,510,1530],[1,510,1530],[0,510,1530],[0,510,1530],[1,510,1530],[1,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[2,510,1530],[2,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0]]]
def l14 : List Nat := [0, 3101687442547706308529158122488997411957227081, 115451335668099249756703469280049957173567762668, 296587662581450330458771770016201330438842068663, 455826761048607107902114758291927748423949849470, 587637819320523178482120452799145597512864004448, 695620543856599494749094033551516588066884361254, 784117034631575828268319448548081836893641757561]
end ShrincsGolfCandidate.CodeW.Mean

end
