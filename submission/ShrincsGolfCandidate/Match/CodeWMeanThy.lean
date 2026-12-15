-- PiHiker, modified 2026-12-15. Use the direct four-case proof from PR 924.
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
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
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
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
        fin_cases c
        · exact ind_iff ⟨fun h => h rfl, fun h _ => h⟩
        all_goals
          apply ind_t
          intro h
          exact absurd h (by decide)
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

private def n0List (U t : ℕ) (c : Fin 4) : ℕ :=
  (List.range 64).countP fun u => decide (clsN 0 (u % U) (t % U) = c)

private theorem n0_eq_list (U t : ℕ) (c : Fin 4) : n0 U t c = n0List U t c := by
  unfold n0 n0List
  have h1 : ∀ n : ℕ, ((Finset.range n).filter fun u => clsN 0 (u % U) (t % U) = c).card =
      (List.range n).countP fun u => decide (clsN 0 (u % U) (t % U) = c) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.range_add_one, Finset.filter_insert, List.range_succ, List.countP_append,
        List.countP_singleton]
      by_cases hp : clsN 0 (n % U) (t % U) = c
      · rw [if_pos hp, Finset.card_insert_of_notMem (by simp), decide_eq_true hp, ih]; simp [Nat.add_comm]
      · rw [if_neg hp, decide_eq_false hp, ih]; simp
  exact h1 64

private theorem n0List_16 : ∀ t < 64, ∀ c : Fin 4, n0List 16 t c = wts 16 c := by decide +kernel
private theorem n0List_32 : ∀ t < 64, ∀ c : Fin 4, n0List 32 t c = wts 32 c := by decide +kernel
private theorem n0List_64 : ∀ t < 64, ∀ c : Fin 4, n0List 64 t c = wts 64 c := by decide +kernel

theorem n0_eq : ∀ U ∈ [16, 32, 64], ∀ t < 64, ∀ c, n0 U t c = wts U c := by
  intro U hU t ht c
  rw [n0_eq_list]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
  rcases hU with rfl | rfl | rfl
  · exact n0List_16 t ht c
  · exact n0List_32 t ht c
  · exact n0List_64 t ht c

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
    fn (Nat.min (tz 2 m x (nth [] wl i) 1) (cond (cond (bt m 2) (cond (Nat.beq (nth 0 (nth [] wl i) 2) 0) (ag 2 1 x) false) false) 12 99)) fun b =>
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
  set B : ℕ := Nat.min (tz 2 m x u 1) (cond (cond (bt m 2) (cond (Nat.beq (nth 0 u 2) 0) (ag 2 1 x) false) false) 12 99) with hB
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
  have y14 : nth 0 y 1 ≤ 12 := by
    rw [← y1]
    rcases Nat.lt_or_ge v (words 14).length with hv | hv
    · have e : digitsOf 14 v = (words 14)[v] := by rw [digitsOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv]; rfl
      have sp := words_spec 14 (by norm_num) _ (List.getElem_mem hv)
      rw [dgt, e]
      exact sp.2.2 1 (by rw [sp.1]; decide)
    · rw [dgt, digitsOf, List.getD_eq_getElem?_getD (l := words 14), List.getElem?_eq_none hv]; simp
  have hs : (∀ j ∈ bs 3 m, ¬ mtL 14 j 0 w x v) ↔ (∀ j ∈ bs 3 m, ¬ (agr 2 j 0 x ∧ (¬ agr 2 (j + 1) 0 x ∨ u.getD j 0 ≤ y.getD j 0))) ∧
      ¬ (m / 2 ^ 2 % 2 = 1 ∧ nth 0 u 2 = 0 ∧ agr 2 1 0 x ∧ nth 0 y 1 = 12) := by
    have m2 : 2 ∈ bs 3 m ↔ m / 2 ^ 2 % 2 = 1 := by rw [bs, mem_filter, mem_range]; exact and_iff_right (by norm_num)
    have mm : ∀ j, mt 14 j 0 w x v ↔ agr 2 j 0 x ∧ (¬ agr 2 (j + 1) 0 x ∨ u.getD j 0 ≤ y.getD j 0) := fun j => by
      unfold mt dgt digitsOf; rw [h.hL, h.hw, hu, hy, nth_eq]
    have u2 : dgt 14 w 2 = nth 0 u 2 := by rw [nth_eq, dgt, digitsOf, h.hw, hu, nth_eq]
    unfold mtL
    rw [u2, y1, show cap 14 1 = 12 from rfl, ← m2]
    simp only [mm, not_or]
    constructor
    · exact fun h => ⟨fun j hj => (h j hj).1, fun ⟨a, b⟩ => (h 2 a).2 ⟨rfl, b⟩⟩
    · rintro ⟨a, b⟩ j hj; exact ⟨a j hj, fun ⟨e, c⟩ => b ⟨e ▸ hj, c⟩⟩
  have hBi : nth 0 y 1 < B ↔ nth 0 y 1 < tz 2 m x u 1 ∧ ¬ (m / 2 ^ 2 % 2 = 1 ∧ nth 0 u 2 = 0 ∧ agr 2 1 0 x ∧ nth 0 y 1 = 12) := by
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
def tM_1 : List (List (List Nat)) := [[[0,0]],[[27874788351070,3127499741230]]]
def tM_2 : List (List (List Nat)) := [[[0,0,0]],[[44166735316217,9314321893690,390937467654]],[[137181283069985,77069510512107,4178946735955]]]
def tM_3 : List (List (List Nat)) := [[[0,0,0,0]],[[55079064836121,19557390818017,1893036905437,48867183457]],[[161529725413785,93079865397014,13750310611417,522368341995]],[[216304399951231,161137137425284,23511698378561,911902418776]]]
def tM_4 : List (List (List Nat)) := [[[0,0,0,0,0]],[[68116723700746,31540714835974,5263705838809,327722946771,6108397933]],[[174544134022488,114921297892811,25207511249319,2233366551103,65296042750]],[[230595388783159,178925227999346,41934624225180,3785322431926,113987802347]],[[261479809323781,231390972139695,52646221639752,4851584614725,148101800827]]]
def tM_5 : List (List (List Nat)) := [[[0,0,0,0,0,0]],[[82889669037396,46990400913627,10606695089601,1143400149874,52352035046,763549742]],[[182231087391928,138017834062162,39543188295934,5357630221506,343493034473,8162005344]],[[234466991052776,200300835957629,61588544000911,8756246756580,578960320817,14248475294]],[[264441004892327,246670726949710,76903626046468,10980414797751,740930274000,18512725104]],[[282521987032610,285855061845623,86776864413587,12460955848782,853669856460,21533775741]]]
def tM_6 : List (List (List Nat)) := [[[0,0,0,0,0,0,0]],[[97572041984816,66477198255490,18725762492775,2776710722960,220236873950,7967337718,95443718]],[[186249865477940,161144941993863,56581535502111,10259673450311,1009305855357,50976906258,1020250668]],[[232391933231063,221189585597469,83054465417107,15868567034602,1632627994696,85594417206,1781059412]],[[259351811280255,263259840685493,101305101944445,19608741001729,2045193045647,109426558895,2314090638]],[[276188546127241,296579509601437,114102388339091,22045301132872,2323394867077,126046702041,2691721968]],[[286999474274360,325551285196791,122696760411638,23715435967770,2515695877326,138028474230,2967991310]]]
def tM_7 : List (List (List Nat)) := [[[0,0,0,0,0,0,0,0]],[[110428829893723,89272684032711,30430632510978,5691756175011,626942494173,39272621173,1173833882,11930465]],[[187008557491965,183417647198355,76076952318232,17207238234234,2281049494081,176584199535,7377147901,127531334]],[[226337451795943,239977552150401,105933806382684,25238293193611,3505402169566,283689994237,12352349289,222632427]],[[249501482090003,278087505807660,126089049759591,30568292362501,4312315372324,355065100114,15779604193,289261330]],[[264240122295527,306966558771289,140439931246236,34127877972417,4843665436260,403575848458,18173084003,336465246]],[[273970057043453,330954884305657,150830122969359,36533777973899,5208304370031,437492435800,19901457216,370998914]],[[280485986466230,352231666662008,158088309009693,38252815940830,5466562925999,461865536725,21190224973,397092467]]]
def tM_8 : List (List (List Nat)) := [[[0,2705829396480,0,0,0,0,0,0,0]],[[120273279789623,113783660014388,46097772252355,10480258738877,1466078190244,128319052364,6636832891,168968819,1491309]],[[184704185690645,203842576260733,97625308507627,26407770310110,4396253225866,459554562143,29371984382,1047772815,15941417]],[[217366713735465,255773866008921,129619196493239,36868040145214,6427310215184,702500508305,46956355034,1750674554,27829054]],[[236665721398356,289851262726701,150791993772084,43722358558368,7752275522191,862155859181,58727111180,2235111066,36157667]],[[249078025212714,314912158105424,165835800307703,48358776530468,8626105393396,968205470440,66769613170,2573791282,42058156]],[[257408088689310,335043967074519,176979768427848,51561244503914,9219024646073,1041362469645,72434672141,2818669394,46374865]],[[263111125331160,352320273631035,185291898076009,53819693466954,9639695931475,1093391684206,76543132687,3001530695,49636559]]]
def tM_9 : List (List (List Nat)) := [[[0,10654203248640,1522029035520,0,0,0,0,0,0,0]],[[126555608624579,138100457583923,65471046935884,17712915080133,3021229082180,337416943441,24487194708,1078058362,23901051,186414]],[[179639828332524,221451383442050,120571616960356,37970153855120,7602666156078,1000983270244,86428491127,4708410289,146675268,1992678]],[[206234365139820,268001196489149,153406033513686,50643636906200,10604368659308,1458272457065,131555715088,7499391210,244663181,3478632]],[[221960739249479,297975928811359,174782857246633,58839767561122,12537375445951,1754359795357,161216353184,9373507792,312221451,4519709]],[[232141224314610,319566250315081,189877522363634,64408728158467,13816425616675,1949384004016,181052257758,10658867642,359493383,5257270]],[[239045296981975,336494520202322,201127443611004,68319779353044,14687637665290,2082318229042,194812217858,11569012635,393707080,5796859]],[[243838505485889,350654536873620,209733921046538,71123381815917,15302092407725,2176541087829,204653270534,12233268342,419285409,6204570]]]
def tM_10 : List (List (List Nat)) := [[[0,24415882444800,6658877030400,634178764800,0,0,0,0,0,0,0]],[[129264001129030,160465345104690,87709294900251,27768848949216,5641848583917,770038532919,71553421657,4433766540,169874682,3335125,23302]],[[172261772494814,235490954794862,144048915065546,51844550821969,12137405445877,1927671506426,209921561953,15446901447,733733106,20297367,249085]],[[193582760353101,276339070958718,176536299904353,66329757105323,16200828008772,2683280630504,304816329411,23430227467,1165274582,33811506,434829]],[[206186413942067,302274754398512,197412833625218,75591905698383,18786149805183,3165291567102,366083120620,28683738357,1455718610,43131753,564964]],[[214378587098515,320680080669240,212058925475045,81890830301730,20499928354230,3481566993478,406534613608,32215848649,1655483828,49657857,657159]],[[219973186843998,334857096044634,222976325699643,86360314242518,21675582133023,3696345267906,434241033772,34678353932,1797481896,54385061,724608]],[[223893884281861,346484665708807,231414732021474,89615332599899,22507636300431,3847817368358,453919057342,36449036140,1901597410,57922435,775572]]]
def tM_11 : List (List (List Nat)) := [[[0,42727794278400,16785919180800,3051985305600,217998950400,0,0,0,0,0,0,0]],[[128753176714246,179552525933011,111597269066705,40723784337311,9683142280461,1575484950387,179229275490,14257351146,770639230,26131585,460328,2913]],[[163102028080980,245527438379621,167098601174900,67791656727458,18193803152881,3386950430619,445641520631,41383463008,2654152848,111810340,2782541,31136]],[[179985978712777,280720201310828,198264817747608,83571163407808,23321812351846,4517311791768,618884803206,59914694872,4014239589,177155637,4630015,54354]],[[189958224482986,302824039671186,218084305411825,93567873783085,26552007519923,5229103358680,728869599312,71871640006,4910617347,221212690,5904478,70621]],[[196456929748612,318338728769652,231909337884152,100363755196380,28695297652545,5695100304383,800886404857,79793625102,5515844891,251581416,6797381,82145]],[[200916579828963,330131869153419,242195431172822,105216573168348,30175454876339,6011720597278,849848090389,85245008970,5939617152,273232213,7444593,90576]],[[204062544670308,339658191777613,250176852681628,108792586325504,31230456759667,6234775811195,884419592866,89129445558,6245786401,289162882,7929275,96947]]]
def tM_12 : List (List (List Nat)) := [[[0,63404994723840,32045845708800,8392959590400,1144494489600,65399685120,0,0,0,0,0,0,0]],[[125575438616498,194560906785672,135798472187630,56330861328033,15435072514417,2939342797681,398866360474,38899507551,2704849395,129632317,3942052,62971,365]],[[152707136790062,251455551313710,188802938672382,85396758643923,25888148477818,5535289698160,854984118800,96019521497,7773478008,441956063,16731252,378489,3892]],[[165945912911689,281304393849993,217931400406276,101912337313588,31998262723044,7097000296997,1138721260029,133041347898,11225390671,666806081,26458366,629199,6795]],[[173757076900194,299891695702479,236299419856931,112297628626068,35816893579215,8070305131923,1316296223834,156495495595,13453770455,815223692,33025582,802186,8828]],[[178856165608820,312829560703098,249050324456328,119352649446085,38352499089028,8706740518458,1431910583732,171865494700,14935475013,915779110,37560328,923442,10269]],[[182367491874178,322565074547594,258514094863841,124411265404617,40113614612530,9140182787540,1510230674315,182344015813,15959477219,986444463,40800844,1011382,11322]],[[184856337636908,330336123707375,265864806931585,128170477776328,41378417962068,9446147795336,1565345908993,189759061548,16691795238,1037708410,43191805,1077281,12119]]]
def tM_13 : List (List (List Nat)) := [[[0,84187107164160,51516558213120,17358166425600,3409639833600,371960709120,17712414720,0,0,0,0,0,0,0]],[[120349004409519,205177642602474,159064646691942,74077291398158,23067365375185,5061403248866,803955367059,93575161390,7986237105,493202761,21229213,585138,8551,46]],[[141583501259014,253446458519405,208386458170619,104117946093687,35237887091409,8522387358570,1513837579258,199777524874,19570479559,1404547762,71729414,2466183,51146,487]],[[151881497349896,278427738137954,235015533204268,120833717638301,42178902190788,10543897132721,1939777525909,265642391375,27057811289,2023670226,107998637,3893644,84956,850]],[[157951118926058,293876715218938,251692081936499,131281903133444,46490481709846,11793898118832,2203356452866,306723765180,31798582444,2423751923,131973715,4858449,108289,1104]],[[161917885655314,304560197599845,263222456583497,138374708304169,49355759299924,12611032025547,2374336238574,333425565391,34911839413,2690675833,148263203,5525611,124652,1284]],[[164656422966717,312536187936534,271759286987346,143474854457260,51355591582986,13169304403896,2490030601121,351518364599,37041391699,2875860737,159746187,6003264,136524,1416]],[[166604423239083,318842677302353,278387806723936,147288170981467,52801998778468,13564840048274,2571366995102,364259829709,38552505132,3008772410,168105647,6356474,145426,1515]]]
def tM_14 : List (List (List Nat)) := [[[0,103239761264640,73663718768640,30051325624320,7594197811200,1193373941760,108488540160,4428103680,0,0,0,0,0,0,0]],[[113670957147828,211476687785142,180368603415163,93279665534591,32603734597891,8128463769516,1487493784673,202678133055,20653538714,1567008543,87034560,3399734,85682,1154,6]],[[130165434363267,251869769367900,225272122824811,123349052654711,46156191897138,12474494196039,2508821270381,381075937698,43894786815,3813164424,245802853,11395679,358921,6873,61]],[[138124113261108,272541919998710,249163855504188,139795115846936,53731768340475,14953088474604,3104065851736,487810263930,58269148441,5261590508,353448181,17127225,565888,11408,107]],[[142810284616321,285253846966991,264041052838778,150024657572598,58415509264989,16476829582363,3469299558097,553563412723,67220264163,6179004300,423096290,20920969,705901,14539,138]],[[145875308696181,293998907798744,274293036811866,156964997400475,61531113929386,17473401832885,3705749533468,596053415680,73040566277,6783039299,469706071,23504651,802834,16735,161]],[[147995339529932,300486838571412,281865986146640,161965870854328,63714935670006,18156699657218,3865826098310,624738946868,76991415994,7197631681,502154149,25330790,872341,18329,177]],[[149507456308939,305577532778443,287740490988905,165721993092859,65304387816776,18642993285171,3978458764171,644882468573,79778518798,7492702053,525521585,26664176,923834,19524,190]]]
def tM_15 : List (List (List Nat)) := [[[0,119337394176000,96787276185600,46039824230400,14086558886400,2847824179200,372929356800,29059430400,1037836800,0,0,0,0,0,0,0]],[[106068580991958,213799912077194,198962962979214,113184383792560,43924699923583,12289749347848,2555009856029,401047714028,47845824728,4336037761,296110082,14942403,534236,12402,155,1]],[[118802447217905,247214425015394,239096511793469,142480580461116,58461534816869,17480577211607,3931396338188,676576526801,89754594740,9172018763,715782064,41881313,1778003,51672,919,8]],[[124920786169198,264156801801598,260192185574205,158276778545822,66454651665505,20384233330284,4715034423617,836728799237,114759070220,12155879476,985893074,60116753,2668124,81370,1525,14]],[[128520115707154,274526382442622,273265820373282,168062819191005,71378672908425,22161722577029,5192906633246,934470402357,130122314468,14013078797,1157121473,71930932,3258003,101476,1943,18]],[[130875569691126,281629878956928,282249726529892,174699217337061,74657662005362,23325511623010,5502080630361,997395744088,140037488890,15222506782,1270167863,79858816,3660533,115410,2236,21]],[[132507166071242,286873108159689,288872213064646,179488683475883,76964673988504,24126454210865,5711737893092,1039804002218,146731702763,16045535071,1348016182,85394779,3945686,125414,2449,23]],[[133673336219990,290961266929064,294003130316936,183098488456647,78653135085237,24699218961586,5859569813287,1069549423470,151434677534,16627447513,1403588762,89393845,4154431,132837,2609,24]]]
def tM : List (List (List (List Nat))) := [tM_0, tM_1, tM_2, tM_3, tM_4, tM_5, tM_6, tM_7, tM_8, tM_9, tM_10, tM_11, tM_12, tM_13, tM_14, tM_15]
def t1_0 : List (List (List Nat)) := [[[0]]]
def t1_1 : List (List (List Nat)) := [[[0,0]],[[4294089610104,485898748724]]]
def t1_2 : List (List (List Nat)) := [[[0,0,0]],[[6125408446469,931553934602,30368671796],[268380600632,30368671796,0]],[[38093156918380,18876604078791,653755186469],[2196283987829,806223981736,0]]]
def t1_3 : List (List (List Nat)) := [[[0,0,0,0]],[[7398254848506,1610152558574,99670454286,1898041988],[765676055809,116444241826,3796083975,0],[16773787540,1898041988,0,0]],[[41486462242486,20170833545508,1782911960624,40859699155],[4933295644541,2109380238564,91248698013,0],[137267749240,50388998859,0,0]],[[76933283750262,48146831496979,4020739767503,86091185980],[9414519910648,5098479456153,245610064689,0],[205901623859,75583498288,0,0]]]
def t1_4 : List (List (List Nat)) := [[[0,0,0,0,0]],[[8457229118518,2402046376147,230121474501,8819924229,118627625],[1387172784095,301903604733,18688210179,355882873,0],[71782130233,10916647672,355882873,0,0],[1048361722,118627625,0,0,0]],[[43188216836261,21978114283942,2931952540869,149127260396,2553731198],[7953947723474,3619462368983,330483821206,8256774823,0],[467860561356,189935795138,8852356055,0,0],[8579234328,3149312429,0,0,0]],[[79098045702522,49094584551022,6641986345610,328580149086,5380699124],[14847076082645,8352579540189,793582403711,20731328167,0],[827701869773,405804261351,20074597687,0,0],[12868851492,4723968643,0,0,0]],[[107210544995367,76421072704680,9749902721896,475494069688,7627751510],[20756760396688,13302228812480,1209603731958,31562262385,0],[1176814988831,637309932020,30701258087,0,0],[17158468655,6298624858,0,0,0]]]
def t1_5 : List (List (List Nat)) := [[[0,0,0,0,0,0]],[[9429139695304,3281258199868,427114996025,25774262220,713152817,7414227],[2114307279630,600511594037,57530368626,2204981058,29656907,0],[173396598012,37737950592,2336026273,44485360,0,0],[5981844187,909720640,29656907,0,0,0],[65522608,7414227,0,0,0,0]],[[44018117927442,23945555162874,4154946893670,322664232940,11676407704,159608200],[11022613781062,5403985031026,725724587455,37782618951,675656627,0],[1005195718748,442272238573,41072216938,1069320680,0,0],[39211884058,15502207836,750104281,0,0,0],[536202146,196832027,0,0,0,0]],[[79097768929201,50639739216266,9124970057667,711751091987,25366503919,336293696],[20187447657887,11830422697917,1665571397255,88942354291,1632001706,0],[1814876990353,958946523470,93581144447,2550370366,0,0],[66687265321,30809597294,1549910396,0,0,0],[804303219,295248041,0,0,0,0]],[[106924653164146,76281906763250,13523568868876,1033280303399,36499582100,476734470],[27936141899597,18283904707520,2531075278983,133545272908,2449375869,0],[2552140755825,1499314622234,143386004278,3891470030,0,0],[93492134749,47094312030,2312492684,0,0,0],[1072404291,393664054,0,0,0,0]],[[128057693844705,100502390947870,16900879864449,1275106126674,44896382648,583191663],[34350282450515,24691152170668,3239146780044,167754271640,3077018954,0],[3243243811983,2078473251950,189000583119,4931603498,0,0],[122584894670,66386451252,3198047718,0,0,0],[1340505364,492080067,0,0,0,0]]]
def t1_6 : List (List (List Nat)) := [[[0,0,0,0,0,0,0]],[[10338659035837,4244096109247,695032675017,57705645316,2529041789,54691274,463390],[2946606154783,1025393187459,133473436258,8054456944,222860256,2316946,0],[330360512443,93829936569,8989120098,344528291,4633892,0,0],[18062145627,3931036520,243336071,4633892,0,0,0],[467331578,71071925,2316946,0,0,0,0],[4095163,463390,0,0,0,0,0]],[[44359654915398,25944411769925,5458537503997,564138793172,31065244747,877022602,9975513],[14059840722241,7464183436254,1294630594197,101417669119,3726369184,52204052,0],[1743429613166,835884204227,112713509188,5950484573,109061082,0,0],[105392403202,45434990005,4263464637,113714061,0,0,0],[3073905190,1195839280,59183520,0,0,0,0],[33512635,12302002,0,0,0,0,0]],[[77872404532046,52318367445329,11548005425558,1217132541511,67372149794,1887296783,21018356],[25202165474125,15568531375885,2847493759898,229756879647,8621643597,123018463,0],[3132418380677,1763166649664,250957311315,13746885710,261398255,0,0],[185082802826,93675279198,9228296711,256267548,0,0,0],[5102697737,2266026766,115322403,0,0,0,0],[50268952,18453003,0,0,0,0,0]],[[104528341015566,76715447227408,16972050083696,1770384089724,97114225151,2705049053,29795905],[34523738165353,23401040004972,4282126264667,342702856552,12815794879,182881897,0],[4360750539196,2698668226818,382714240373,20819489861,396302869,0,0],[259562592485,144031466604,14039015849,387747670,0,0,0],[7089583294,3397297082,169134797,0,0,0,0],[67025269,24604004,0,0,0,0,0]],[[125099661430637,98942332617763,21384067024541,2189360267574,119471609924,3321943528,36449479],[42211968863247,30896164783499,5503607128196,431551372910,16021501385,228763164,0],[5464936846499,3653757583086,502713292326,26707594095,500538904,0,0],[333415574815,199480132565,18873554261,508103201,0,0,0],[9219462007,4716531429,230632987,0,0,0,0],[83781586,30755005,0,0,0,0,0]],[[140743981430413,119625019797192,24730623106750,2502153189028,135998021921,3787721881,41526677],[48453482696042,38152626926425,6481981484289,499603683326,18398957945,263659010,0],[6440677959472,4629591032001,607340021259,31453925933,576941054,0,0],[405405476498,259809156494,23625072890,616450438,0,0,0],[11492333876,6223729805,299816974,0,0,0,0],[100537903,36906006,0,0,0,0,0]]]
def t1_7 : List (List (List Nat)) := [[[0,0,0,0,0,0,0,0]],[[11168191852355,5282610258280,1039047386946,109671094538,6648763614,228335201,4050656,28962],[3876997138439,1591536040968,260637253132,21639616994,948390671,20509228,173771,0],[552488654022,192261222649,25026269299,1510210677,41786298,434428,0,0],[41295064056,11728742072,1123640013,43066037,579237,0,0,0],[1693326153,368534674,22812757,434428,0,0,0,0],[35049869,5330395,173771,0,0,0,0,0],[255948,28962,0,0,0,0,0,0]],[[44374891934773,27924151088097,6839359488056,875859703960,64483099527,2759320636,64016858,623470],[17031177429716,9788992414446,2053352893438,212897713097,11804602364,336613683,3886223,0],[2674242494160,1397184075280,242269447653,19088950001,708380694,10079071,0,0],[219690885802,103778154123,14032442182,747723102,13923447,0,0,0],[9923320040,4219840635,398769104,10806099,0,0,0,0],[231066727,88924411,4467846,0,0,0,0,0],[2094540,768876,0,0,0,0,0,0]],[[75925672872231,53924754654159,13927131085891,1834024767400,137186671129,5913023675,136824192,1313648],[29803512624318,19534356118083,4334725232985,464783325336,26415552073,768010665,9002302,0],[4733122838039,2843807204109,521997004634,42703017214,1636564770,24026045,0,0],[387205475944,211460060660,30188812996,1673014051,32354113,0,0,0],[17059710234,8365664267,827397301,23224372,0,0,0,0],[377340087,162903357,8360963,0,0,0,0,0],[3141810,1153313,0,0,0,0,0,0]],[[100916614471295,77245493691769,20188985752262,2652658481738,197510872812,8480511005,195554640,1862245],[40365836256583,28641398722239,6422507629337,687348935096,38975813772,1133291284,13292363,0],[6516594351724,4252963940155,786489586204,64185975786,2458410077,36199048,0,0],[539288693334,320417402400,45853099974,2531486677,49003159,0,0,0],[23827655065,12683421216,1247324146,34805155,0,0,0,0],[520994261,240699979,12108675,0,0,0,0,0],[4189080,1537751,0,0,0,0,0,0]],[[120349558967687,97896368853590,25370843846701,3288111426022,242930583275,10410081928,239866447,2278093],[49041427683809,37086889737776,8221782632826,866367401344,48690141999,1411887502,16575791,0],[8082232697550,5635964642605,1026881853438,82329103717,3116896666,45581380,0,0],[683053397609,434405296556,61062847349,3306464291,63040132,0,0,0],[30697564251,17486212472,1686596684,46171012,0,0,0,0],[673585506,330244354,16336750,0,0,0,0,0],[5236350,1922188,0,0,0,0,0,0]],[[135362447373155,116557215381112,29515318423833,3764400047127,276648940660,11843920462,273361259,2595418],[56107758222247,45020107826265,9721214428456,1005313163198,56017842853,1619691149,19074106,0],[9442410730619,6999807685888,1238992993394,97198462707,3627836898,52537504,0,0],[817297896635,553169511053,75492078651,3993739386,74586969,0,0,0],[37592170710,22760780499,2138537476,57266714,0,0,0,0],[835113824,431536480,21045187,0,0,0,0,0],[6283619,2306626,0,0,0,0,0,0]],[[146872756956994,133870985643073,32678402684321,4125471406911,301768910201,12920681970,299086888,2841828],[61784782174118,52585511911667,10915014655444,1113477010360,61549703232,1775544168,20999291,0],[10599199339760,8345887140156,1417933449689,109288305728,4024772051,57675409,0,0],[939265535757,675148692167,88570419767,4587030866,84137238,0,0,0],[44341223992,28416626492,2583992348,67424267,0,0,0,0],[1005579215,544576358,26233986,0,0,0,0,0],[7330889,2691063,0,0,0,0,0,0]]]
def t1_8 : List (List (List Nat)) := [[[0,0,0,0,0,0,0,0,0]],[[11897336896656,6377734374195,1463048863964,187005984872,14488152077,690167011,19468187,292695,1811],[4887405141166,2311141987998,454583231789,47981103861,2908834081,99896651,1772162,12671,0],[848093124034,348148508962,57014399123,4733666218,207460460,4486394,38013,0,0],[80571262045,28038094970,3649664273,220239058,6093836,63354,0,0,0],[4516647632,1282831165,122898127,4710348,63354,0,0,0,0],[148166039,32246784,1996117,38013,0,0,0,0,0],[2555720,388675,12671,0,0,0,0,0,0],[15997,1811,0,0,0,0,0,0,0]],[[44120862091378,29851648793182,8292610743517,1259511647320,115647864819,6620977833,232102230,4576238,38967],[19904746420134,12364136824570,3016249066159,386474193174,28545512534,1227660776,28670949,281856,0],[3787493005945,2150691778273,450171153165,46781634999,2606496702,74842088,872831,0,0],[393954359434,203511186081,35281608121,2791423651,104314526,1500158,0,0,0],[24166361272,11295472217,1530365046,82087881,1545597,0,0,0,0],[870964394,366755451,34834128,954622,0,0,0,0,0],[16875899,6444305,327296,0,0,0,0,0,0],[130909,48055,0,0,0,0,0,0,0]],[[73525232705179,55364121023847,16258677793672,2552835358062,239636251725,13932103503,492941916,9730771,82103],[33956511934753,23677170098293,6120430058920,813444174832,61764690076,2718045470,64681556,644747,0],[6568780512003,4218427908850,936091416195,101132206162,5819702301,172144314,2064272,0,0],[687751085479,404176170235,74171597882,6107488333,236573479,3523760,0,0,0],[41892677148,22344820070,3190577165,177904912,3473656,0,0,0,0],[1472841776,704922676,69839851,1974084,0,0,0,0,0],[27235098,11511253,594643,0,0,0,0,0,0],[196364,72083,0,0,0,0,0,0,0]],[[96607155418759,77643564480665,23203164943413,3655932953027,343046786664,19924858296,704304187,13877733,116391],[45420954997546,33940073160112,8919281634575,1189348727334,90359974663,3980632542,94910846,947163,0],[8933502508007,6169176918261,1388809968072,150406380416,8664403119,256946543,3093214,0,0],[948286700352,600818430164,111465843312,9185580503,356183226,5325138,0,0,0],[58262568054,33543596697,4816391478,268074718,5238020,0,0,0,0],[2049017434,1056316338,104359909,2932115,0,0,0,0,0],[37430598,16816806,852902,0,0,0,0,0,0],[261818,96110,0,0,0,0,0,0,0]],[[114592189918501,96926661648437,28964770775161,4525423949651,421773841162,24424298055,863137640,17006964,142381],[54784688929484,43209654849156,11330555489254,1495739379982,112750283711,4948656417,117932570,1178368,0],[10974064207725,8022007047828,1797278495499,192318871847,10974171283,323627160,3884824,0,0],[1187054614939,798298732441,146970125595,11944721975,457958230,6788845,0,0,0],[74201753172,45444769884,6456331599,353932489,6825697,0,0,0,0],[2640387101,1448446794,141205135,3906736,0,0,0,0,0],[48184665,22856594,1141184,0,0,0,0,0,0],[327272,120137,0,0,0,0,0,0,0]],[[128610169066498,113947436457086,33665332267816,5190625955792,480371140840,27761886410,981589145,19374369,162214],[62417634325158,51698006970571,13369541574313,1738015278485,129818294645,5674827362,135169045,1354346,0],[12726932976252,9795059149805,2158942979814,227020865986,12800273851,374536460,4475726,0,0],[1404275169074,996758700468,180172637050,14368989127,542806869,7945280,0,0,0],[89576815296,58012043773,8083769397,434785383,8240856,0,0,0,0],[3242121587,1880485448,179958189,4894494,0,0,0,0,0],[59497299,29630616,1459489,0,0,0,0,0,0],[392727,144165,0,0,0,0,0,0,0]],[[139515870364802,129358359569910,37427354373271,5694920221403,524352221329,30253830537,1071005469,21194737,177615],[68591788855325,59595197524039,15055130987079,1927269501080,142871850050,6221469123,148175976,1490070,0],[14210886875880,11499244763935,2470590084403,255295441966,14241411621,413493690,4917169,0,0],[1597834884461,1194677936279,210226758405,16451615514,612908966,8863291,0,0,0],[104067981441,71052113587,9640858912,508487603,9472594,0,0,0,0],[3843580237,2346776125,219421934,5853641,0,0,0,0,0],[71368500,37138873,1807816,0,0,0,0,0,0],[458181,168192,0,0,0,0,0,0,0]]]
def t1_9 : List (List (List Nat)) := [[[0,0,0,0,0,0,0,0,0,0]],[[12519631899320,7505147891323,1967346203247,295087788989,27810528227,1698102819,66547268,1591924,20764,114],[5955729411803,3189583777405,731524431982,93502992436,7244076039,345083506,9734094,146348,906,0],[1222181586732,577785497000,113645807948,11995275966,727208521,24974163,443041,3168,0,0],[141348854006,58024751494,9502399854,788944370,34576744,747733,6336,0,0,0],[10071407756,3504761872,456208035,27529883,761730,7920,0,0,0,0],[451664764,128283117,12289813,471035,6336,0,0,0,0,0],[12347170,2687232,166344,3168,0,0,0,0,0,0],[182552,27763,906,0,0,0,0,0,0,0],[1000,114,0,0,0,0,0,0,0,0]],[[43615414265150,31690314162448,9811239566926,1716413966997,188179898192,13467482266,631439146,18767668,321964,2436],[22641024605060,15168217874682,4196081606578,636745922994,58537508447,3360169111,118211841,2340870,20052,0],[5068281280144,3118656841804,758567758440,97234593174,7199032476,310751069,7292158,72168,0,0],[638989202224,359617340664,75153551493,7823221699,437446109,12624662,148312,0,0,0],[49615607027,25415945926,4405574172,349642186,13133911,190360,0,0,0,0],[2426961425,1125402468,152704006,8231714,156264,0,0,0,0,0],[72747485,30407917,2899209,80120,0,0,0,0,0,0],[1206883,458178,23460,0,0,0,0,0,0,0],[8182,3004,0,0,0,0,0,0,0,0]],[[70814786278256,56585518644789,18532871589848,3363858415149,378627158180,27650037089,1317083276,39581642,681877,5132],[37641310685997,27940892098225,8193977356804,1292821292392,122451438468,7209325718,259354216,5232561,45429,0],[8590937262981,5896714584456,1521445552982,203019189740,15532635100,690886652,16675850,169314,0,0],[1097229474424,692780065567,153433219695,16634209330,963567684,28768809,349252,0,0,0],[85528646797,49364438598,9043825441,747131078,29114525,437339,0,0,0,0],[4149007264,2171434353,309754884,17332502,340484,0,0,0,0,0],[121425585,57007815,5651913,160546,0,0,0,0,0,0],[1930403,802566,41671,0,0,0,0,0,0,0],[12273,4506,0,0,0,0,0,0,0,0]],[[91902896492401,77800652528388,26019002175006,4759083093165,537274889444,39300714360,1874590921,56385575,970832,7275],[49692854743859,39219286013339,11737486194443,1865510075351,177294373484,10467178095,377712115,7643883,66473,0],[11530710579221,8442081298809,2219668454180,298090934727,22883955532,1021455905,24761286,252524,0,0],[1494881334949,1009492375892,227274891804,24760624293,1438609099,43119354,526147,0,0,0],[117913893485,72935953216,13533469976,1121073093,43779479,660198,0,0,0,0],[5758337016,3232544251,464539071,25980755,510634,0,0,0,0,0],[168330210,84589404,8377898,236564,0,0,0,0,0,0],[2643691,1161867,59314,0,0,0,0,0,0,0],[16364,6007,0,0,0,0,0,0,0,0]],[[108303670154968,95814927126823,32208247304308,5866859822533,659196392211,48087151149,2292549144,69013034,1188893,8899],[59465259513692,49179375705495,14772215826521,2334923311600,220633740926,12981241201,468000332,9478300,82547,0],[14030448409648,10793701901216,2843015219111,379086000151,28897362954,1283881683,31052240,316450,0,0],[1850850899168,1316947565018,296355042682,32002125353,1843681230,54916357,667105,0,0,0],[148469759381,97022227208,17947902558,1471238216,56890942,850909,0,0,0,0],[7354082962,4371183890,624427907,34509774,670777,0,0,0,0,0],[216735788,115368426,11318960,315495,0,0,0,0,0,0],[3391890,1567058,78833,0,0,0,0,0,0,0],[20455,7509,0,0,0,0,0,0,0,0]],[[121142625140523,111417398731264,37290910509638,6727636579353,750781862757,54605542003,2602826714,78454664,1353979,10139],[67421110523346,58107601341016,17347191159692,2711052384844,254034431469,14878992455,535608595,10855374,94785,0],[16158117747634,12987612505943,3393441832654,446617268089,33699100350,1487127823,35820296,364380,0,0],[2168749486772,1616661489394,360205175325,38337719701,2182398342,64397978,776313,0,0,0],[177138126581,121591904621,22232839948,1794672577,68473043,1011634,0,0,0,0],[8924262062,5583809383,787366223,42849389,820960,0,0,0,0,0],[266340494,149293095,14449015,397124,0,0,0,0,0,0],[4174999,2018138,100229,0,0,0,0,0,0,0],[24546,9011,0,0,0,0,0,0,0,0]],[[131221359750660,125265229604126,41441724134811,7390388716529,819698406927,59481141444,2835184496,85608551,1481034,11101],[73880282815175,66241928285652,19509763441968,3008823213055,279732148821,16317756723,586520568,11899004,104231,0],[17952792488321,15048293819572,3871769094129,502051593332,37513328933,1644723512,39447196,400453,0,0],[2448403858941,1907906279915,417911280581,43768979328,2462768766,72002992,861279,0,0,0],[203524936757,146354168373,26275968378,2085721171,78522907,1145993,0,0,0,0],[10439670875,6852356670,948351295,50755912,957890,0,0,0,0,0],[316479288,186009900,17693242,478842,0,0,0,0,0,0],[4993019,2515108,123501,0,0,0,0,0,0,0],[28637,10512,0,0,0,0,0,0,0,0]]]
def t1_10 : List (List (List Nat)) := [[[0,0,0,0,0,0,0,0,0,0,0]],[[13042448201963,8643488817683,2548582687777,438798527427,48703232904,3627597189,182567853,6073443,126089,1453,8],[7063847528157,4225986769835,1106849526814,165986881306,15643422128,955182836,37432838,895458,11680,64,0],[1676999739950,897256231956,205741246495,26297716623,2037396386,97054736,2737714,41161,255,0,0],[229220979033,108334780688,21308588991,2249114244,136351598,4682656,83071,594,0,0,0],[19877182595,8159730679,1336274980,110945302,4862355,105150,891,0,0,0,0],[1133033373,394285711,51323404,3097112,85695,891,0,0,0,0,0],[42343572,12026543,1152170,44160,594,0,0,0,0,0,0],[992184,215939,13367,255,0,0,0,0,0,0,0],[12836,1953,64,0,0,0,0,0,0,0,0],[63,8,0,0,0,0,0,0,0,0,0]],[[42869667199806,33398926402180,11383453679804,2247283672380,285596963378,24476930330,1435805743,57044321,1472652,22370,153],[25196719892509,18168516587653,5602668994508,978561467024,107287070484,7687386480,361144737,10760082,185107,1406,0],[6495226531926,4319126138267,1191036503217,180613875072,16619769009,955915105,33719739,669909,5764,0,0],[963746976041,588776458873,142888505610,18321326099,1358955681,58825224,1385425,13780,0,0,0],[90704459302,50699016292,10582142894,1103015204,61847265,1791857,21167,0,0,0,0],[5614245599,2857285588,495222246,39397241,1485842,21664,0,0,0,0,0],[228280520,105204260,14291756,773395,14774,0,0,0,0,0,0],[5856225,2433804,232745,6474,0,0,0,0,0,0,0],[84939,32100,1654,0,0,0,0,0,0,0,0],[512,188,0,0,0,0,0,0,0,0,0]],[[67877787436049,57554027684599,20736783954735,4257168675165,557162858705,48886434382,2924695962,118136533,3088505,47224,321],[40841877105872,32264879294654,10540691267843,1917509695764,217002925617,15974354816,768991834,23424990,410621,3160,0],[10749658002285,7880188633455,2304401468929,364232312827,34659365017,2054664447,74593370,1522778,13422,0,0],[1621824036867,1098327586722,282572148231,37764651399,2901142511,129824569,3158928,32411,0,0,0],[154272954852,96026888542,21210872837,2302983594,133901627,4019807,49162,0,0,0,0],[9570561903,5441653232,994729874,82309832,3219070,48614,0,0,0,0,0],[385725632,198752046,28311527,1587521,31315,0,0,0,0,0,0],[9672401,4470552,443300,12639,0,0,0,0,0,0,0],[134914,55355,2886,0,0,0,0,0,0,0,0],[768,282,0,0,0,0,0,0,0,0,0]],[[86985698300858,77664611791749,28631962088877,5942189888859,782181319049,68895349436,4135308565,167526659,4389168,67145,455],[53202172368350,44400485620599,14838587993523,2727772412117,310510428935,22960667485,1110141214,33965041,597674,4610,0],[14232913568824,11055222987999,3304118525035,527289960930,50458472909,3005817983,109686845,2251248,19938,0,0],[2180890557111,1569065370046,411867803865,55501466931,4285458604,192721674,4715599,48667,0,0,0],[210307259275,139376238198,31327806911,3423347469,199882451,6028809,74147,0,0,0,0],[13183315765,7993618626,1481412228,123066906,4826699,73177,0,0,0,0,0],[534164658,293687226,42189255,2366663,46700,0,0,0,0,0,0],[13367290,6578345,652411,18493,0,0,0,0,0,0,0],[184249,79543,4083,0,0,0,0,0,0,0,0],[1023,376,0,0,0,0,0,0,0,0,0]],[[101776903264336,94456985340491,35118163016624,7282894252863,956108143395,84057533791,5043681559,204522712,5366574,82179,557],[63138726799122,54907833012103,18488099975293,3392294925356,384785746372,28381338827,1371140123,41979964,739858,5716,0],[17153998472384,13919180955002,4185896267012,665862759894,63424417846,3765166839,137161455,2814368,24938,0,0],[2671510110830,2013035605608,530806427172,71193726447,5465223952,244652436,5968164,61473,0,0,0],[261836297244,182208150231,41058130016,4458669614,258509008,7751397,94876,0,0,0,0],[16661100022,10634237313,1970960828,162461308,6319510,95106,0,0,0,0,0],[683073166,396156185,56747596,3153595,61642,0,0,0,0,0,0],[17190447,8926689,879324,24646,0,0,0,0,0,0,0],[235765,106599,5397,0,0,0,0,0,0,0,0],[1279,470,0,0,0,0,0,0,0,0,0]],[[113369416198339,108775012775675,40447473171554,8334697001892,1087984223674,95348671621,5716760729,232022619,6098834,93567,634],[71204034688776,64158141350722,21578927227533,3928824383907,442557394056,32499844253,1567119667,47979960,846803,6558,0],[19619204049728,16533952973301,4959833402283,781776673658,73848086873,4358172655,158186639,3239737,28698,0,0],[3103177143123,2434773285501,639461068096,84872789192,6452758485,286682503,6952875,71294,0,0,0],[309161499083,224612640530,50334322906,5403122771,309908126,9206786,111747,0,0,0,0],[19993456177,13357678991,2458174605,200141922,7695243,114538,0,0,0,0,0],[831474438,505857718,71833671,3942253,76131,0,0,0,0,0,0],[21123007,11512348,1122410,31085,0,0,0,0,0,0,0],[289464,136523,6828,0,0,0,0,0,0,0,0],[1535,564,0,0,0,0,0,0,0,0,0]],[[122517900390910,121277384035544,44836282457505,9155660838068,1187901755952,103806428121,6219966648,252677300,6655222,102338,694],[77761414263639,72438720574105,24189621942866,4358424125242,487331838414,35637333551,1715108406,52504851,928109,7209,0],[21690942883372,18941855747262,5633372258693,877562947570,82172334621,4821150787,174325649,3562649,31543,0,0],[3479188463065,2835461121851,737252264066,96597809972,7270665590,320575103,7727866,78859,0,0,0],[351988680070,266270689558,58992853071,6246005544,354267262,10425897,125455,0,0,0,0],[23131771205,16127572969,2930722310,235248395,8936001,131493,0,0,0,0,0],[976967157,621288914,87048099,4710557,89796,0,0,0,0,0,0],[25123405,14313227,1376990,37647,0,0,0,0,0,0,0],[345345,169315,8376,0,0,0,0,0,0,0,0],[1790,657,0,0,0,0,0,0,0,0,0]]]
def t1_11 : List (List (List Nat)) := [[[0,0,0,0,0,0,0,0,0,0,0,0]],[[13479573393449,9778523873919,3201463966250,622154693984,79487444023,6988718186,429844787,18387372,531199,9740,101,1],[8200918830013,5417005602592,1594336170479,274297628382,30439520565,2267248243,114104909,3795902,78806,908,5,0],[2213887424549,1321840142374,345948537930,51870900409,4888569415,298494637,11697762,279831,3650,20,0,0],[349781371423,186967088858,42862759687,5478690964,424457581,20219737,570358,8576,54,0,0,0],[35825454774,16927309483,3329467030,351424101,21304938,731665,12980,93,0,0,0,0],[2484647825,1019966335,167034373,13868163,607795,13144,112,0,0,0,0,0],[118024310,41071429,5346188,322616,8927,93,0,0,0,0,0,0],[3780677,1073799,102873,3943,54,0,0,0,0,0,0,0],[77515,16871,1045,20,0,0,0,0,0,0,0,0],[892,136,5,0,0,0,0,0,0,0,0,0],[4,1,0,0,0,0,0,0,0,0,0,0]],[[41899948013002,34937106145257,12991781696007,2851564632904,411268021303,40984091534,2883068454,143342064,4943590,112855,1539,10],[27531693006637,21320753185370,7240693119179,1426673478228,181183980869,15532334693,911997037,36284167,938194,14276,98,0],[8040992328764,5763562051975,1771805624999,309070111092,33886178964,2430290202,114347785,3413343,58847,449,0,0],[1374493206230,908669830415,249947363398,37882738012,3488467670,200960238,7103722,141488,1222,0,0,0],[152267929869,92499859329,22408460365,2873937188,213478962,9261366,218741,2185,0,0,0,0],[11422717687,6350159813,1324135334,138164366,7764049,225634,2677,0,0,0,0,0],[587524734,297466555,51551914,4109088,155465,2278,0,0,0,0,0,0],[20435967,9371651,1274318,69173,1328,0,0,0,0,0,0,0],[458171,189536,18169,508,0,0,0,0,0,0,0,0],[5903,2223,116,0,0,0,0,0,0,0,0,0],[32,12,0,0,0,0,0,0,0,0,0,0]],[[64771188342933,58242306553409,22854298300643,5222430284319,777385481691,79507008781,5719230414,290025408,10177262,235595,3240,21],[43545882057817,36583273565000,13140995495391,2699483356449,354416298547,31257886146,1883130185,76743791,2028905,31464,218,0],[12993280585284,10161206180999,3308660589827,602116066556,68326347513,5052358853,244698543,7512276,132992,1037,0,0],[2263065530793,1640993166087,478271071525,75615873469,7212833306,429290201,15669258,322116,2865,0,0,0],[254430074028,170324093668,43679940586,5839459106,449597240,20191544,493717,5099,0,0,0,0],[19259798933,11843602568,2608546813,283351773,16510048,497319,6111,0,0,0,0,0],[991843671,556858518,101552028,8409007,329608,4996,0,0,0,0,0,0],[34191581,17389508,2473155,138857,2748,0,0,0,0,0,0,0],[750200,342269,33936,971,0,0,0,0,0,0,0,0],[9324,3785,198,0,0,0,0,0,0,0,0,0],[48,18,0,0,0,0,0,0,0,0,0,0]],[[81970689933235,77210937931494,31033868262848,7186097141720,1078327524343,110919885370,8017744587,408420368,14390033,334150,4601,29],[55976574718575,49407081974533,18180417563743,3783316587646,500695161555,44428009335,2691516307,110293584,2931246,45659,317,0],[16969591946903,13981717042238,4661580968409,858734600207,98194174874,7306088249,356007733,10997829,195882,1535,0,0],[3002112568149,2299380893487,685418425184,109568502075,10525254312,630287048,23152234,479115,4288,0,0,0],[342484564377,242713347138,63542469433,8575339283,664325400,30009541,738444,7676,0,0,0,0],[26254245977,17122552983,3839457585,420152159,24603910,744989,9208,0,0,0,0,0],[1364675499,813628591,150502918,12522050,492456,7493,0,0,0,0,0,0],[47248288,25527288,3663524,205906,4075,0,0,0,0,0,0,0],[1033996,500048,49627,1411,0,0,0,0,0,0,0,0],[12705,5405,279,0,0,0,0,0,0,0,0,0],[64,24,0,0,0,0,0,0,0,0,0,0]],[[95195820180361,92808260814267,37701110055483,8746758875535,1311544934482,134801244797,9745177611,496997880,17544085,408213,5629,35],[65872795755440,60313016017264,22417721656562,4669884612416,617093850418,54680395900,3311583877,135820863,3615953,56442,392,0],[20259008467731,17355225387335,5839813965544,1075711193686,122706170251,9110223610,443468748,13701950,244287,1916,0,0],[3639100362423,2904844604971,872885462181,139352012982,13340161905,796420811,29198256,603680,5401,0,0,0],[421669527305,312177962774,82263107025,11071819808,853854006,38415651,942383,9772,0,0,0,0],[32815748482,22410753394,5048563287,550165423,32036835,965082,11874,0,0,0,0,0],[1728707389,1081714826,200552879,16591183,648086,9797,0,0,0,0,0,0],[60447054,34340584,4925137,274761,5393,0,0,0,0,0,0,0],[1327962,675406,66704,1878,0,0,0,0,0,0,0,0],[16222,7204,367,0,0,0,0,0,0,0,0,0],[80,30,0,0,0,0,0,0,0,0,0,0]],[[105548998400863,105930045926640,43165750917843,9977545790643,1489665983674,152672882951,11026054175,562623878,19891794,463787,6407,40],[73870400605797,69765409385109,25990321678475,5388201378699,708223471021,62515881933,3778792243,154935841,4128723,64565,450,0],[23011720147384,20378239837593,6866055321702,1257253296868,142494307968,10527066862,510811699,15756613,280798,2204,0,0],[4192274092926,3467327081271,1042140933599,165198853142,15696077584,931321744,33986030,700272,6250,0,0,0],[493113324667,379193399838,99822353674,13326108940,1019012264,45510578,1109453,11440,0,0,0,0],[38966402509,27710617752,6227643321,672521397,38798878,1158873,14143,0,0,0,0,0],[2082713235,1360426067,251237892,20581298,796012,11917,0,0,0,0,0,0],[73712600,43805587,6246911,344936,6701,0,0,0,0,0,0,0],[1630920,868140,85063,2370,0,0,0,0,0,0,0,0],[19875,9182,462,0,0,0,0,0,0,0,0,0],[96,36,0,0,0,0,0,0,0,0,0,0]],[[113741175582960,117234110284658,47677953128425,10947475052990,1625672813978,166103070053,11983415234,611729270,21659817,506105,7007,44],[80370847146450,78101566553094,29010083490932,5967776443371,779356732858,68512849913,4132597002,169348467,4516117,70755,494,0],[25315748222551,23115230752034,7757158738834,1407906504313,158372325022,11638344488,562792806,17324890,308508,2422,0,0],[4670070701072,3991409218973,1193559548543,187342932386,17648658370,1040377869,37777270,775391,6901,0,0,0],[556905951535,443576894114,116043680937,15325818220,1160913959,51448535,1245877,12770,0,0,0,0],[44651703877,32967902139,7354186945,785130847,44836582,1327250,16060,0,0,0,0,0],[2421679980,1645979634,301355328,24395699,933445,13831,0,0,0,0,0,0],[86858837,53804998,7598466,414625,7966,0,0,0,0,0,0,0],[1940271,1076870,104413,2877,0,0,0,0,0,0,0,0],[23665,11340,565,0,0,0,0,0,0,0,0,0],[112,42,0,0,0,0,0,0,0,0,0,0]]]
def t1_12 : List (List (List Nat)) := [[[0,0,0,0,0,0,0,0,0,0,0,0,0]],[[13843619986189,10902360842174,3920646682429,848337800973,122607832419,12431734994,904008905,47321103,1759489,44910,738,7,1],[9361882728993,6760320682238,2206567859405,428095129776,54656525919,4804743753,295518291,12641319,365199,6696,70,1,0],[2834713233417,1866519787891,548472185002,94303115357,10463585195,779366584,39223563,1304842,27090,312,2,0,0],[508823905460,303201116894,79293178876,11887081344,1120297158,68405021,2680738,64128,837,5,0,0,0],[60188527614,32141621198,7367036822,941650010,72953647,3475268,98031,1474,10,0,0,0,0],[4927330592,2327505054,457801717,48320814,2929429,100604,1785,13,0,0,0,0,0],[284699230,116871143,19139356,1589061,69644,1507,13,0,0,0,0,0,0],[11591674,4033801,525073,31686,877,10,0,0,0,0,0,0,0],[324902,92280,8841,339,5,0,0,0,0,0,0,0,0],[5922,1289,80,2,0,0,0,0,0,0,0,0,0],[62,10,1,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0]],[[40729304529362,36270500351469,14613993355435,3526753868170,568278856280,64460273997,5281288633,315112077,13599882,414533,8485,105,1],[29613771265149,24572154947298,9107927964764,1995059910790,287426459086,28633373295,2014776806,100241322,3460309,79068,1079,7,0],[9674221159141,7455198253433,2524486188579,496641927262,63037396825,5405123774,317610420,12650283,327507,4990,35,0,0],[1874311292117,1336973472715,409973376553,71441626997,7832889449,562188116,26484086,791753,13674,105,0,0,0],[239251987945,157423633023,43214903507,6546933508,603238852,34794749,1232031,24589,213,0,0,0,0],[21126359574,12775378641,3090403079,396429737,29481848,1281305,30332,304,0,0,0,0,0],[1316789969,728820864,151852041,15858284,892738,26009,310,0,0,0,0,0,0],[57920888,29202017,5060424,403990,15325,226,0,0,0,0,0,0,0],[1759998,803859,109390,5953,115,0,0,0,0,0,0,0,0],[35040,14441,1388,39,0,0,0,0,0,0,0,0,0],[407,153,8,0,0,0,0,0,0,0,0,0,0],[2,1,0,0,0,0,0,0,0,0,0,0,0]],[[61541289616472,58629993187773,24866238852617,6248501937048,1040591839784,121363628057,10187856049,621312934,27358245,849118,17645,221,2],[45747539804544,40826245605097,15969283224416,3647796059730,543896212829,55809293680,4033401121,205776825,7275564,170005,2365,15,0],[15269545344592,12722040421450,4554205578827,935036150864,122933361769,10873286877,657758763,26948877,717235,11217,79,0,0],[3017668158831,2338890273544,758906253649,138025864126,15682348829,1162599985,56513951,1743249,31049,244,0,0,0],[391884488209,281470235592,81752517831,12918596290,1233730233,73600085,2695319,55650,498,0,0,0,0],[35067654064,23241558255,5941119458,793969165,61201156,2754530,67561,701,0,0,0,0,0],[2202980412,1340627167,294426978,31977835,1865501,56314,695,0,0,0,0,0,0],[96953860,53848228,9796997,811398,31850,484,0,0,0,0,0,0,0],[2919985,1468713,208548,11719,233,0,0,0,0,0,0,0,0],[56959,25704,2548,74,0,0,0,0,0,0,0,0,0],[639,257,14,0,0,0,0,0,0,0,0,0,0],[3,2,0,0,0,0,0,0,0,0,0,0,0]],[[76936630758749,76430432395748,33214654093066,8472200553800,1424985693201,167422543032,14141700057,867402945,38402264,1197729,24984,313,2],[58048778772269,54165371792319,21717055244259,5034668122434,758088021937,78374776302,5702124482,292796941,10418076,244876,3424,22,0],[19675092999285,17184750597696,6305162408639,1313093604964,174275857656,15530409443,946056555,39033005,1046140,16467,116,0,0],[3948769057107,3216386838940,1068994116612,197023051096,22583666912,1686485927,82566228,2565637,46032,364,0,0,0],[520539979923,393794495602,117011039019,18711974440,1801264695,108206088,3990873,83011,748,0,0,0,0],[47228525878,33032674210,8621610885,1163964446,90340598,4092189,101055,1056,0,0,0,0,0],[3001904875,1930845165,431788486,47274010,2773171,84178,1044,0,0,0,0,0,0],[133229713,78291634,14451081,1203243,47403,723,0,0,0,0,0,0,0],[4026948,2143475,307230,17290,343,0,0,0,0,0,0,0,0],[78323,37321,3706,106,0,0,0,0,0,0,0,0,0],[869,365,19,0,0,0,0,0,0,0,0,0,0],[4,2,0,0,0,0,0,0,0,0,0,0,0]],[[88679527773056,90856111042587,39959688698798,10233740079838,1722937833127,202490480663,17116191493,1051416236,46650295,1458653,30500,383,3],[67739612859824,65321709423894,26499143298469,6163823249237,928401731502,95961472492,6983918158,359044358,12800411,301604,4227,27,0],[23270513377095,21049272165660,7810393625704,1630588428638,216312006306,19259562069,1172940758,48425729,1299719,20497,145,0,0],[4737804652730,4005253722041,1345207573421,248286282237,28420941336,2118954886,103640891,3220177,57806,458,0,0,0],[633907079803,498817898531,149618379245,23932164282,2298430252,137735365,5070945,105359,949,0,0,0,0],[58374289632,42561512177,11197674031,1510111576,116817747,5273988,129877,1353,0,0,0,0,0],[3762689861,2528405514,568913960,62130841,3628849,109678,1355,0,0,0,0,0,0],[169014576,103976175,19266619,1597695,62598,950,0,0,0,0,0,0,0],[5151729,2875538,412540,23079,455,0,0,0,0,0,0,0,0],[100457,50195,4966,141,0,0,0,0,0,0,0,0,0],[1107,485,25,0,0,0,0,0,0,0,0,0,0],[5,2,0,0,0,0,0,0,0,0,0,0,0]],[[97846150952458,102848406681520,45465708843919,11626120180675,1951640162055,228850492129,19325982611,1187578954,52763910,1653129,34644,436,3],[75528931885684,74857788523426,30507647558517,7079356617648,1062284537244,109464073316,7952970591,408712873,14581895,344115,4833,31,0],[26253621690174,24455676336075,9110478471781,1895739227232,250313469148,22198898384,1348368760,55591774,1491572,23534,166,0,0],[5414788383443,4723972098338,1591712310535,292535459867,33299733240,2470594455,120392616,3730883,66856,529,0,0,0],[734599842255,597873223133,179745092181,28601419135,2729227106,162603950,5957565,123277,1106,0,0,0,0],[68625479209,51871950862,13664011191,1831420439,140654403,6307768,154394,1599,0,0,0,0,0],[4486764845,3133005475,704912188,76444552,4429823,132879,1629,0,0,0,0,0,0],[204186925,130832930,24204305,1991566,77376,1164,0,0,0,0,0,0,0],[6288734,3663102,523690,29049,567,0,0,0,0,0,0,0,0],[123287,64315,6324,177,0,0,0,0,0,0,0,0,0],[1354,615,32,0,0,0,0,0,0,0,0,0,0],[6,3,0,0,0,0,0,0,0,0,0,0,0]],[[105104745006192,113061741953802,50010669100044,12730199380219,2127460063353,248742108141,20979352884,1289284175,57345037,1799928,37805,477,3],[81849920554914,83160477735928,33889437588404,7821426810380,1167402024979,119845136060,8688871659,446198989,15924885,376289,5296,34,0],[28739321946331,27494733147984,10234652688250,2116201510793,277696529422,24512700574,1484285729,61082483,1637563,25841,183,0,0],[5994983883367,5382350394215,1810698109810,330388986939,37344872026,2755268225,133700627,4130242,73842,583,0,0,0],[823485362087,691202101369,207293724849,32720696508,3098017042,183380998,6682732,137642,1230,0,0,0,0],[77956954915,60906556237,15988708512,2124241533,161766127,7201253,175096,1802,0,0,0,0,0],[5166943026,3737683782,837144721,89933236,5164650,153648,1869,0,0,0,0,0,0],[238280291,158507863,29155732,2375425,91423,1363,0,0,0,0,0,0,0],[7424082,4497376,638443,35060,678,0,0,0,0,0,0,0,0],[146652,79593,7761,216,0,0,0,0,0,0,0,0,0],[1610,757,38,0,0,0,0,0,0,0,0,0,0],[7,3,0,0,0,0,0,0,0,0,0,0,0]]]
def t1_13 : List (List (List Nat)) := [[[0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[14141517692883,12009786192198,4701568116132,1119981445800,180563770566,20742424022,1741743305,107917199,4914873,161568,3694,55,1,1],[10543496161691,8255733136129,2955941125816,637760010730,92029041341,9325222044,678006679,35490828,1319617,33683,553,6,1,0],[3541995555493,2546855795039,829121989277,160640455266,20498692020,1801778908,110819360,4740495,136950,2511,26,1,0,0],[712590154755,467735974973,137222827851,23579105240,2615896299,194841646,9805891,326211,6773,78,1,0,0,0],[95680989274,56902600218,14869965840,2228827752,210055718,12825942,502639,12024,157,1,0,0,0,0],[9038757302,4822241100,1105055524,141247502,10943047,521291,14705,222,2,0,0,0,0,0],[616082644,290938132,57225215,6040102,366179,12576,224,2,0,0,0,0,0,0],[30503489,12521909,2050646,170257,7462,162,2,0,0,0,0,0,0,0],[1086720,378169,49226,2971,83,1,0,0,0,0,0,0,0,0],[27076,7690,737,29,1,0,0,0,0,0,0,0,0,0],[445,97,6,1,0,0,0,0,0,0,0,0,0,0],[5,1,1,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0]],[[39385133219348,37373431596147,16224975778829,4268029045178,759234848004,96478974170,9012935629,626919141,32481863,1238852,33841,628,8,1],[31420442796480,27865642878955,11194532615643,2696074494120,433865446385,49179195662,4028452410,240403643,10380098,316560,6483,81,1,0],[11361712551295,9388544031094,3470618402591,758967499773,109247370259,10880268225,765749816,38119763,1316864,30114,412,3,0,0],[2462999282542,1890273348434,638534412591,125457477699,15916724915,1365006719,80259155,3199571,82919,1265,9,0,0,0],[356414433560,253215815612,77485203199,13491095667,1479183455,106230055,5009421,149943,2594,20,0,0,0,0],[36265915568,23769462014,6514135579,986519766,90943137,5251051,186190,3723,33,0,0,0,0,0],[2660564252,1602823162,387262862,49685319,3698616,160983,3819,39,0,0,0,0,0,0],[141793292,78194949,16281308,1701509,95928,2801,34,0,0,0,0,0,0,0],[5447081,2736639,474203,37907,1441,22,0,0,0,0,0,0,0,0],[146930,66883,9108,497,10,0,0,0,0,0,0,0,0,0],[2631,1081,104,3,0,0,0,0,0,0,0,0,0,0],[28,11,1,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0]],[[58229916132126,58704991934051,26751366208815,7323063889166,1347194686189,176238000107,16893560886,1202952686,63700927,2479710,69021,1302,15,1],[47449764778804,44922995615911,18993246832335,4768094142882,794576286336,92854241452,7818962340,478839858,21195715,662107,13868,175,2,0],[17527468396353,15534736020758,6056010661748,1381814662855,206133668451,21187934296,1535497763,78628162,2792997,65640,920,6,0,0],[3877704476832,3206827920343,1143966052339,234600947359,30856741753,2733473757,165764702,6813960,182112,2863,21,0,0,0],[571691808596,439597469019,142139501267,25823526864,2935232524,217913435,10616471,328460,5873,47,0,0,0,0],[59108951687,42101124851,12187044328,1924004635,183825690,10981206,402972,8344,75,0,0,0,0,0],[4389560969,2883908838,734900965,98141194,7568929,341105,8383,88,0,0,0,0,0,0],[235574263,142064318,31114204,3377794,197177,5961,74,0,0,0,0,0,0,0],[9050391,4979817,903972,74860,2942,45,0,0,0,0,0,0,0,0],[242008,120572,17094,961,20,0,0,0,0,0,0,0,0,0],[4250,1900,189,6,0,0,0,0,0,0,0,0,0,0],[44,18,1,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0]],[[71941959196332,75324532888994,35163331226598,9782229097866,1820253789023,240216942046,23196974255,1663004194,88633052,3471504,97162,1841,22,1],[59456918680453,58606042973911,25398744221967,6479719110084,1092120630132,128757223742,10925858188,673998186,30048689,945203,19924,253,2,0],[22289473286331,20618304734803,8240912633759,1910227301343,288111781786,29873527945,2181991441,112593857,4030427,95439,1347,9,0,0],[5006113436118,4331074067521,1583753879585,329717674888,43821175740,3914841137,239283748,9914422,267118,4233,30,0,0,0],[749205739124,604016312438,200057065916,36856709782,4229677763,316542893,15542382,484743,8738,70,0,0,0,0],[78586332391,58803996277,17413569595,2783642893,268244446,16144516,596960,12458,113,0,0,0,0,0],[5913067092,4088192857,1063638313,143559112,11153373,506071,12526,132,0,0,0,0,0,0],[320831253,203879071,45465201,4977433,292276,8886,111,0,0,0,0,0,0,0],[12420719,7207853,1327452,110557,4361,67,0,0,0,0,0,0,0,0],[333136,175053,25056,1412,29,0,0,0,0,0,0,0,0,0],[5832,2744,273,8,0,0,0,0,0,0,0,0,0,0],[59,25,2,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0]],[[82308091822234,88606182237854,41895191795912,11720888601163,2186346468508,288925449258,27939300568,2006749980,107216148,4211390,118222,2246,26,1],[68813363802488,69870381390553,30669476303338,7864782528666,1328103482704,156721654914,13312497588,822545780,36753850,1159273,24508,312,2,0],[26123921154174,24941182202040,10094780758156,2350487837595,354957550876,36817292849,2690650933,139004717,4984925,118310,1674,11,0,0],[5946991001244,5320947440431,1969491150017,411529980766,54720587480,4887069496,298701411,12383817,334047,5301,38,0,0,0],[902685675434,754168748859,252664447776,46673237685,5354183098,400292293,19641127,612509,11044,88,0,0,0,0],[96058500054,74640084585,22334849599,3575764695,344128524,20674984,763386,15915,144,0,0,0,0,0],[7330419919,5273607483,1384535722,186913166,14488817,655719,16192,170,0,0,0,0,0,0],[402953331,266976585,59971398,6557771,383819,11629,144,0,0,0,0,0,0,0],[15770657,9559672,1769484,146966,5771,88,0,0,0,0,0,0,0,0],[426054,234200,33592,1883,38,0,0,0,0,0,0,0,0,0],[7471,3677,365,11,0,0,0,0,0,0,0,0,0,0],[75,33,2,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0]],[[90367039912718,99527426346878,47362939633647,13253662363473,2468216423052,325665146589,31469825836,2261078464,120955351,4760208,133937,2550,30,1],[76287585824258,79377681584791,35058631437505,8986526457886,1513992496568,178259853784,15121775004,934079482,41766072,1319264,27945,357,3,0],[29277736711963,28695351271139,11682075486096,2716957262306,409037976571,42301446126,3085019181,159210602,5708745,135570,1920,13,0,0],[6745017472935,6207232674134,2309864655874,481721706036,63807950449,5677538232,346014345,14317105,385739,6118,44,0,0,0],[1037062152287,892974213081,300587221277,55372971912,6322992109,470615977,23005416,715269,12866,103,0,0,0,0],[111856259801,89767435575,26967568673,4301891847,411809111,24612956,904587,18779,170,0,0,0,0,0],[8653556765,6443816873,1696743063,228037948,17570973,790536,19413,202,0,0,0,0,0,0],[482019250,331289374,74543875,8107887,471429,14189,175,0,0,0,0,0,0,0],[19089232,12029026,2226863,183816,7167,109,0,0,0,0,0,0,0,0],[520358,297882,42647,2374,47,0,0,0,0,0,0,0,0,0],[9161,4697,463,14,0,0,0,0,0,0,0,0,0,0],[92,41,3,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0]],[[96744056073596,108736169221571,51867555872283,14473553154773,2686070138499,353504776962,34116282217,2450947571,131220388,5172126,145824,2783,33,1],[82337074383398,87562515465580,38749354487948,9897817000931,1660573008882,194884431764,16499481115,1018365923,45542414,1439936,30551,391,3,0],[31892835776201,32001560161061,13047516427979,3021720144478,452697072722,46630642870,3391404946,174734310,6260743,148684,2107,14,0,0],[7423846774840,7007066951393,2609998564286,541620583228,71340883216,6317954245,383667408,15833641,425812,6745,48,0,0,0],[1154464492445,1021531724079,343974076144,63005904100,7149552725,529253611,25757033,797875,14306,114,0,0,0,0],[126046846578,104164141374,31279428968,4957869314,471342934,27999283,1023554,21146,190,0,0,0,0,0],[9876433190,7589213132,1995723589,266327630,20369273,910242,22211,230,0,0,0,0,0,0],[557225105,396048027,88904863,9595797,553560,16538,202,0,0,0,0,0,0,0],[22335862,14584982,2690348,220262,8517,128,0,0,0,0,0,0,0,0],[615040,365459,52059,2873,56,0,0,0,0,0,0,0,0,0],[10894,5799,568,16,0,0,0,0,0,0,0,0,0,0],[109,51,3,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t1_14 : List (List (List Nat)) := [[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[14373475551174,13094256923683,5539973316620,1439411706539,255897123014,32835433061,3127268244,223962113,12083531,486904,14342,297,5,1,1],[11740253676327,9903678768768,3855334529115,914539707194,147037730249,16865914951,1415370288,87682724,3993334,131274,3001,45,1,1,0],[4337794517945,3379314331400,1205618645163,259539328234,37408081808,3788776861,275440214,14418149,536095,13684,225,3,1,0,0],[967764711229,692951819690,225003195971,43535168318,5552404764,487981788,30013577,1283884,37091,681,8,1,0,0,0],[145539468985,95233531854,27894670670,4790181427,531353936,39577210,1991822,66262,1376,16,1,0,0,0,0],[15593093145,9255186041,2416774854,362184510,34134055,2084216,81679,1954,26,1,0,0,0,0,0],[1225417303,653146951,149642936,19127266,1481871,70592,1992,30,1,0,0,0,0,0,0],[71528898,33769605,6642213,701084,42503,1460,26,1,0,0,0,0,0,0,0],[3098011,1271757,208269,17292,758,17,1,0,0,0,0,0,0,0,0],[98107,34141,4444,269,8,1,0,0,0,0,0,0,0,0,0],[2200,625,60,3,1,0,0,0,0,0,0,0,0,0,0],[33,8,1,1,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[37896320752966,38229243528953,17798656949168,5068228951239,986057438088,138663389580,14535747276,1154051282,69746020,3193960,109153,2702,46,1,1],[32938312052511,31143470859103,13483309595488,3539643806731,628762474183,79824477456,7453170078,518326952,26857246,1024548,27993,520,6,1,0],[13070140297280,11549776166471,4628343477768,1112809738639,178888751164,20265701674,1659757082,99062901,4278854,130549,2675,34,1,0,0],[3137226538054,2583091430564,952665768574,208037654703,29923077752,2979453595,209730027,10445393,361062,8262,113,1,0,0,0],[508057785722,388546519086,130979663231,25706575276,3260133699,279626108,16449861,656273,17023,260,2,0,0,0,0],[58609154744,41497207111,12675997216,2205474255,241813356,17375105,820034,24571,426,4,0,0,0,0,0],[4954553644,3236667601,885777741,134104522,12367617,714728,25372,508,5,0,0,0,0,0,0],[310760092,186621521,45044683,5779972,430619,18766,446,5,0,0,0,0,0,0,0],[14461781,7950870,1654555,173017,9767,286,4,0,0,0,0,0,0,0,0],[493049,246978,42794,3425,131,2,0,0,0,0,0,0,0,0,0],[11957,5427,740,41,1,0,0,0,0,0,0,0,0,0,0],[195,80,8,1,0,0,0,0,0,0,0,0,0,0,0],[2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[54876039698638,58464247057970,28487925189804,8432457927401,1696645248299,245782346174,26463932139,2153430080,133179113,6233867,217531,5491,95,2,1],[48664721801567,48805330226815,22174037942905,6062066983677,1115200266550,146044485822,14027440423,1001731963,53242301,2082077,58276,1107,13,1,0],[19719247444972,18561910393416,7822796368505,1961025840232,326752076367,38218911486,3224011268,197945085,8790886,275731,5804,74,1,0,0],[4831105680799,4255199385272,1653273499347,376669179038,56179813525,5779223874,419492611,21530149,767049,18094,255,2,0,0,0],[797730643901,655326711372,232977359632,47708762046,6274031182,556210486,33779374,1391421,37288,589,5,0,0,0,0],[93667552273,71518089509,23047024897,4181522939,475247440,35308610,1722518,53394,958,8,0,0,0,0,0],[8038146537,5683065732,1639807524,258583139,24706037,1476946,54268,1126,11,0,0,0,0,0,0],[509894295,332428352,84462063,11269047,869211,39202,965,11,0,0,0,0,0,0,0],[23878043,14285708,3120664,338568,19770,599,8,0,0,0,0,0,0,0,0],[813871,444177,80459,6662,262,4,0,0,0,0,0,0,0,0,0],[19570,9670,1369,77,2,0,0,0,0,0,0,0,0,0,0],[313,139,14,1,0,0,0,0,0,0,0,0,0,0,0],[3,2,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[67032776429152,73903495659050,36869033116732,11098084727649,2261137528375,330822357587,35921592012,2945452561,183492434,8649654,303858,7716,134,2,1],[60244863984066,62666345168932,29172189199851,8111678417495,1511081566228,199872534852,19363870529,1393963107,74671370,2942673,82977,1586,19,1,0],[24759639534824,24228441411273,10467123935899,2668410278505,450114939884,53168755741,4524259693,280090602,12542134,396640,8416,108,1,0,0],[6155265088737,5648585908476,2250030696191,521084489777,78641197538,8167325430,597975904,30951612,1112192,26461,376,3,0,0,0],[1031526033368,884776332968,322399858894,67054843524,8916230947,797658245,48855398,2029688,54869,873,7,0,0,0,0],[122898536638,98173321395,32401374230,5963730905,684684197,51303322,2523545,78891,1427,12,0,0,0,0,0],[10693882636,7924276038,2338603036,373527157,36009415,2169618,80351,1681,16,0,0,0,0,0,0],[686886788,470065874,121911996,16443839,1278111,58051,1439,16,0,0,0,0,0,0,0],[32499207,20433370,4544027,497275,29216,890,12,0,0,0,0,0,0,0,0],[1115561,640278,117656,9799,387,6,0,0,0,0,0,0,0,0,0],[26893,13974,1998,113,3,0,0,0,0,0,0,0,0,0,0],[429,200,20,1,0,0,0,0,0,0,0,0,0,0,0],[4,2,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[76137251508863,86075679340740,43509008549496,13186844309441,2696666761136,395476642141,43030549146,3536490920,220915994,10446484,368213,9381,164,2,1],[69169602240330,73906009743585,34865463400586,9758384415843,1823812063017,241714121316,23458441301,1692199933,90878762,3592132,101621,1949,23,1,0],[28765064753713,28965096061668,12681537692782,3252648385644,550170960472,65084149162,5545557950,343902223,15433752,489387,10414,134,1,0,0],[7242348398410,6851852146334,2765581988684,643985692198,97392284333,10123980599,741859283,38447056,1383947,32996,470,4,0,0,0],[1230081803915,1089809567681,402233279712,84050314541,11191012927,1001443042,61354766,2550763,69033,1100,8,0,0,0,0],[148598279698,122846082603,41040629765,7581849087,870887310,65229264,3207523,100278,1814,15,0,0,0,0,0],[13111089088,10073916578,3006457188,481432766,46393095,2792131,103303,2159,20,0,0,0,0,0,0],[853516119,606791954,158930348,21464648,1666117,75533,1869,20,0,0,0,0,0,0,0],[40877514,26748316,5996831,656186,38462,1168,15,0,0,0,0,0,0,0,0],[1417126,847933,156737,13031,513,8,0,0,0,0,0,0,0,0,0],[34378,18646,2673,151,3,0,0,0,0,0,0,0,0,0,0],[548,266,27,1,0,0,0,0,0,0,0,0,0,0,0],[6,3,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[83180488510694,95982510471404,48871668236171,14836313454321,3032511610585,444359763314,48332301408,3973913916,248542309,11774751,415990,10625,186,2,1],[76251511519088,83281563332580,39573300843622,11088763768946,2070287953862,274000456304,26568446713,1916391815,102994022,4076770,115555,2221,26,1,0],[32030668108912,33022730233056,14560809128685,3736889825191,631029579375,74501231839,6338558500,392805355,17629865,559437,11919,154,1,0,0],[8154213838058,7912271239555,3215516544821,748742380578,112974008187,11712969960,856471599,44324664,1594386,38008,541,4,0,0,0],[1401601357690,1275945513609,473992128406,98975671679,13139161642,1171949248,71600006,2970216,80254,1278,10,0,0,0,0],[171472689552,145939800311,49046603442,9047796721,1035499997,77257789,3785740,117997,2129,17,0,0,0,0,0],[15327989789,12149140432,3644766712,582339227,55877082,3347846,123342,2568,24,0,0,0,0,0,0],[1010899584,742886793,195407082,26309838,2032243,91664,2257,24,0,0,0,0,0,0,0],[49016127,33221754,7470735,814243,47466,1433,18,0,0,0,0,0,0,0,0],[1717635,1066611,197447,16337,639,10,0,0,0,0,0,0,0,0,0],[41995,23677,3392,190,4,0,0,0,0,0,0,0,0,0,0],[672,339,34,1,0,0,0,0,0,0,0,0,0,0,0],[7,3,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[88743975991079,104261573593432,53276903184761,16151573116906,3293104677650,481536814631,52314981368,4300556969,269148098,12767923,451909,11567,203,3,1],[81964293880952,91271765492651,43515832466576,12170277938267,2265212675757,299000642818,28942388161,2086043580,112122350,4441658,126072,2428,29,1,0],[34724323412632,36554958422524,16168270099116,4139167399746,696390279304,81949948599,6955891799,430448369,19307379,612701,13063,168,1,0,0],[8924211670256,8856566363499,3609271588243,837851986447,125878885389,13000531661,947764026,48943267,1757952,41870,596,4,0,0,0],[1550023411144,1445726639702,538334863786,111997343610,14795550341,1313814666,79972412,3307713,89157,1416,11,0,0,0,0],[191775405384,167541313059,56410278033,10361290333,1179400030,87552110,4271497,132628,2384,19,0,0,0,0,0],[17347681794,14141578916,4247519914,675277901,64409941,3837612,140671,2914,27,0,0,0,0,0,0],[1158135767,877078352,230785113,30899190,2371443,106313,2603,27,0,0,0,0,0,0,0],[56833774,39776381,8938648,968179,56055,1681,21,0,0,0,0,0,0,0,0],[2013720,1293737,239032,19643,763,12,0,0,0,0,0,0,0,0,0],[49674,29022,4144,230,5,0,0,0,0,0,0,0,0,0,0],[798,418,41,2,0,0,0,0,0,0,0,0,0,0,0],[8,4,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t1_15 : List (List (List Nat)) := [[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[14534407667385,14145215754252,6430607190831,1808616539526,351199198064,49752152599,5298016122,430708321,26879737,1283987,46385,1238,24,1,1,1],[12941603699584,11702149035977,4917835521446,1270726762573,224987005720,28792830206,2738328642,195993762,10573090,426041,12549,260,4,1,1,0],[5221971764900,4380546263312,1697831307359,401501661048,64427296582,7382562450,619283623,38361192,1747084,57433,1313,20,1,1,0,0],[1281085668393,993048313906,353029310656,75830023532,10916898292,1105178161,80336729,4205294,156361,3991,66,1,1,0,0,0],[213552272393,152278480133,49317738717,9529525834,1214736346,106746016,6565470,280850,8114,149,2,1,0,0,0,0],[25608460988,16705183914,4885292026,838399993,92986939,6926012,348569,11596,241,3,1,0,0,0,0,0],[2280545391,1350956184,352505455,52818575,4977883,303949,11912,285,4,1,0,0,0,0,0,0],[153354528,81660261,18705367,2390909,185234,8824,249,4,1,0,0,0,0,0,0,0],[7825585,3693551,726492,76681,4649,160,3,1,0,0,0,0,0,0,0,0],[301196,123643,20249,1682,74,2,1,0,0,0,0,0,0,0,0,0],[8585,2988,389,24,1,1,0,0,0,0,0,0,0,0,0,0],[175,50,5,1,1,0,0,0,0,0,0,0,0,0,0,0],[3,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[36291188858994,38829352093108,19309502870809,5918083200741,1249818201034,192619538044,22378770145,1995838854,137769917,7361701,302094,9354,212,4,1,1],[34161552056062,34349685649344,15950498403426,4532634424483,880486247112,123679042393,12955193309,1028097354,62120393,2844604,97216,2407,41,1,1,0],[14767143286799,13917550424398,6011340465016,1575452000665,279529760632,35460920753,3309561409,230126223,11924695,454983,12434,231,3,1,0,0],[3890791406270,3427083682980,1370273313465,328970597782,52834500972,5982509906,489895389,29243076,1263484,38563,791,10,1,0,0,0],[697801135848,572718216313,210792169098,45974865699,6608553431,657889403,46317091,2307672,79810,1828,25,1,0,0,0,0],[90094135815,68688969167,23113577261,4532121333,574580740,49288437,2900809,115802,3006,46,1,0,0,0,0,0],[8634580653,6095558036,1859172836,323278064,35445204,2547960,120339,3609,63,1,0,0,0,0,0,0],[624009999,406502252,111113848,16818062,1551567,89732,3189,64,1,0,0,0,0,0,0,0],[34171993,20466062,4935625,633397,47223,2061,50,1,0,0,0,0,0,0,0,0],[1411082,773768,160942,16839,952,28,1,0,0,0,0,0,0,0,0,0],[43240,21605,3744,300,12,1,0,0,0,0,0,0,0,0,0,0],[953,432,59,4,1,0,0,0,0,0,0,0,0,0,0,0],[15,6,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[51515668284483,57913494471047,30055255955833,9561792041778,2087355443950,331454304023,39576246217,3620414283,255972466,13994707,587113,18570,429,7,1,1],[49413065844423,52410836489475,25467201983156,7526992855224,1513763287565,219382237478,23649855233,1928142793,119556801,5614606,196706,4989,87,1,1,0],[21801778583359,21758293282167,9856064321462,2690179446111,494627294189,64796328171,6230211754,445675633,23742816,931203,26157,499,6,1,0,0],[5862376702345,5489145266395,2306065643780,577116192421,96103964125,11243763325,949381522,58379214,2598081,81706,1726,22,1,0,0,0],[1072443647655,939251991529,363743252630,82733708021,12332525655,1268948645,92188774,4738164,169125,3999,57,1,0,0,0,0],[141081327887,115201491075,40822375386,8346196623,1097024523,97279052,5912739,243867,6547,104,1,0,0,0,0,0],[13751778537,10433779465,3351646570,607220427,68985546,5126784,250304,7768,140,2,0,0,0,0,0,0],[1008077241,708044513,203685063,32079086,3064141,183238,6738,140,2,0,0,0,0,0,0,0],[55790241,36125464,9153226,1220003,94091,4246,105,2,0,0,0,0,0,0,0,0],[2316966,1376483,299958,32520,1899,58,1,0,0,0,0,0,0,0,0,0],[70964,38452,6952,576,23,1,0,0,0,0,0,0,0,0,0,0],[1551,761,108,7,1,0,0,0,0,0,0,0,0,0,0,0],[23,10,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[62246606986357,72185260755909,38322168047987,12401827593073,2743610144772,440411622730,53077718906,4896609658,348972991,19227405,812726,25890,602,10,1,1],[60461807634756,66292334883615,32981401415879,9919038761534,2021793614788,296230277990,32238288173,2651364448,165787644,7850420,277285,7087,124,2,1,0],[27040360356642,27955174635246,12973849641781,3603523880006,671420544378,88913205608,8630572559,622901328,33475299,1324417,37525,722,9,1,0,0],[7374218229398,7167624185979,3086333633465,785811783347,132558956732,15673140285,1335855158,82885417,3721959,118114,2517,33,1,0,0,0],[1368646339025,1246862986843,494953147208,114472934657,17275212041,1795556464,131648495,6827386,245935,5870,84,1,0,0,0,0],[182678950170,155470730275,56451908659,11725640009,1559019373,139567837,8558801,356173,9650,154,2,0,0,0,0,0],[18060933637,14308170742,4705866056,865075583,99311014,7445924,366649,11480,208,2,0,0,0,0,0,0],[1341781805,985628641,289908212,46254498,4459058,268816,9965,209,2,0,0,0,0,0,0,0],[75149528,50961008,13176221,1775700,138028,6273,156,2,0,0,0,0,0,0,0,0],[3151401,1962735,435307,47610,2798,86,2,0,0,0,0,0,0,0,0,0],[97153,55220,10126,844,34,1,0,0,0,0,0,0,0,0,0,0],[2127,1095,157,9,1,0,0,0,0,0,0,0,0,0,0,0],[32,15,2,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[70206684347244,83289767493162,44803619797122,14611743223265,3247811966483,523044829054,63208228321,5847190422,417983698,23107615,980300,31344,732,12,1,1],[68884783613804,77387013870506,39024289807177,11825595438254,2421089284740,355777695535,38813715412,3200225603,200682086,9533723,337937,8669,153,2,1,0],[31150347123298,33051537522730,15550718791488,4350824257145,813910432703,108055010093,10510595118,760279920,40964468,1625578,46209,892,11,1,0,0],[8597093158660,8590869551710,3750477783025,961474106959,162755507900,19282582196,1646237596,102332611,4605509,146534,3132,41,1,0,0,0],[1615980311061,1516216485544,610153052181,142002367059,21490466049,2236961825,164206046,8527814,307732,7359,106,1,0,0,0,0],[218566050346,191922988314,70622003008,14749681744,1965191170,176078012,10804788,450042,12207,196,2,0,0,0,0,0],[21902951098,17935814806,5974336422,1103258336,126814194,9509727,468312,14667,266,3,0,0,0,0,0,0],[1649160444,1254442421,373336339,59769623,5764088,347316,12868,270,3,0,0,0,0,0,0,0],[93550611,65807516,17193399,2322072,180398,8188,203,3,0,0,0,0,0,0,0,0],[3968021,2567882,574511,62881,3690,113,2,0,0,0,0,0,0,0,0,0],[123444,73016,13476,1122,45,1,0,0,0,0,0,0,0,0,0,0],[2718,1457,209,12,1,0,0,0,0,0,0,0,0,0,0,0],[40,20,2,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[76330813503490,92239767683211,50006292779557,16352887911757,3636723627250,585608069945,70772834216,6550917914,468874451,25968723,1104206,35397,828,14,1,1],[75522240591537,86539762185391,43984842848314,13360675575058,2735584229910,401761659246,43813574135,3613121631,226764883,10788441,383154,9852,174,2,1,0],[34471964979239,37362012777560,17718203360634,4967141863826,928817459596,123177381106,11971041519,865644313,46656606,1853134,52750,1020,12,1,0,0],[9611933228363,9826951425056,4323898509933,1110175044166,187747925985,22207804259,1893303485,117587185,5290507,168366,3600,47,1,0,0,0],[1826936298580,1756720911031,712391377450,165961598326,25078150684,2604776863,190830210,9895783,356742,8526,122,1,0,0,0,0],[250042461845,225414881123,83561276174,17458732962,2321206840,207413117,12695416,527661,14287,228,2,0,0,0,0,0],[25369055439,21367210458,7166725408,1323034639,151662056,11336085,556519,17380,315,3,0,0,0,0,0,0],[1934332586,1516226813,454067094,72615323,6979616,418970,15466,323,3,0,0,0,0,0,0,0],[111093585,80684595,21192205,2856643,221061,9991,247,3,0,0,0,0,0,0,0,0],[4766831,3190976,716826,78238,4570,139,2,0,0,0,0,0,0,0,0,0],[149760,91796,16985,1408,56,1,0,0,0,0,0,0,0,0,0,0],[3320,1847,265,15,1,0,0,0,0,0,0,0,0,0,0,0],[49,25,3,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[81156050658588,99658251324789,54265125273848,17742079620472,3939316721089,633331934528,76467176560,7076763931,506797914,28102539,1196951,38449,902,15,1,1],[80855782360083,94268346917188,48120124807695,14608005766175,2984743403372,437453654974,47637818100,3925956261,246422183,11732198,417196,10745,190,3,1,0],[37196887979393,41074892788601,19561239899230,5478141758108,1021731725491,135153710282,13109561217,946854652,51009396,2026274,57715,1117,14,1,0,0],[10462722833357,10914439615701,4821958544107,1236193877486,208415872708,24577193766,2090145419,129583999,5823693,185223,3960,52,1,0,0,0],[2007831495120,1973092143052,803215166550,186745387593,28117541657,2910081133,212557773,10996290,395681,9443,135,1,0,0,0,0],[277672848317,256259158227,95330280023,19867033706,2630596344,234107794,14278589,591663,15978,255,2,0,0,0,0,0],[28485902726,24605056824,8278101713,1523437596,173834574,12934683,632401,19676,355,3,0,0,0,0,0,0],[2197160939,1769486540,531216700,84636551,8093988,483449,17763,369,4,0,0,0,0,0,0,0],[127667769,95444892,25110767,3370103,259365,11659,287,3,0,0,0,0,0,0,0,0],[5540166,3824752,859755,93370,5422,163,3,0,0,0,0,0,0,0,0,0],[175833,111352,20590,1697,67,1,0,0,0,0,0,0,0,0,0,0],[3929,2261,324,18,1,0,0,0,0,0,0,0,0,0,0,0],[58,30,3,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t1_16 : List (List (List Nat)) := [[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,1277025750,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[14616510076133,15147302121434,7365768938075,2228899055485,469079889462,72661328498,8550360730,777794410,55137670,3048294,130612,4276,105,2,1,1,1],[14130937047143,13643302239219,6155426299298,1719628619237,332104911130,46859709467,4977196503,404068485,25203075,1203738,43486,1161,22,1,1,1,0],[6190481577347,5565642468277,2327588589104,599128935853,105788566545,13515068459,1284173529,91879994,4956136,199707,5883,122,2,1,1,0,0],[1658619545752,1383822832903,534048049447,125903812562,20164245681,2308214722,193544608,11987873,545964,17948,411,7,1,1,0,0,0],[303979984934,234483581521,83067152299,17803377265,2560102982,259053845,18828921,985616,36648,936,16,1,1,0,0,0,0],[40388627664,28682578071,9265505309,1787950050,227790779,20014878,1231026,52660,1522,28,1,1,0,0,0,0,0],[4023049204,2616328087,763908857,131018475,14529210,1082190,54464,1812,38,1,1,0,0,0,0,0,0],[306307772,181097912,47218470,7073917,666681,40708,1596,39,1,1,0,0,0,0,0,0,0],[17992019,9571542,2192036,280185,21708,1035,30,1,1,0,0,0,0,0,0,0,0],[815386,384745,75677,7988,485,17,1,1,0,0,0,0,0,0,0,0,0],[28238,11592,1899,158,7,1,1,0,0,0,0,0,0,0,0,0,0],[732,255,34,2,1,1,0,0,0,0,0,0,0,0,0,0,0],[14,4,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[34596414655691,39171902298188,20733512844380,6806559619792,1550626870080,259862249012,33132913776,3278283284,254380903,15532298,743883,27657,783,17,1,1,1],[35090263603458,37431523596731,18566714825694,5678401827379,1197179064815,184268114800,21388126778,1906222230,131526632,7026234,288281,8925,202,4,1,1,0],[16421942523895,16463888845721,7628012154094,2164021849831,419858015821,58924807930,6168646032,489353767,29562813,1353675,46263,1146,20,1,1,0,0],[4714887162391,4430381145333,1909446970789,499660686378,88561318854,11227323227,1047456935,72823952,3773768,144009,3936,74,1,1,0,0,0],[928380238798,815316746251,325332783888,78000550800,12517061374,1416714506,115997270,6924885,299275,9138,188,3,1,0,0,0,0],[132758141498,108647929253,39915425432,8696269682,1249325492,124351027,8755735,436384,15099,346,5,1,0,0,0,0,0],[14240442168,10827358724,3637592488,712678907,90327673,7749238,456242,18224,474,8,1,0,0,0,0,0,0],[1166680129,821484997,250226604,43487270,4768106,342881,16204,487,9,1,0,0,0,0,0,0,0],[73605352,47832125,13060929,1976453,182395,10556,376,8,1,0,0,0,0,0,0,0,0],[3576098,2136787,514928,66089,4931,216,6,1,0,0,0,0,0,0,0,0,0],[132702,72603,15095,1580,90,3,1,0,0,0,0,0,0,0,0,0,0],[3693,1841,319,26,1,1,0,0,0,0,0,0,0,0,0,0,0],[75,34,5,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[2,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[48181340289358,57066235662252,31435141179999,10695259274854,2516653953018,434448576198,56938450306,5781194606,459751460,28742510,1408435,53547,1549,33,1,1,1],[49722473231583,55685199357116,28824119202490,9155484781517,1997135359027,317116818106,37887674119,3470169967,245788892,13469456,566721,17988,418,7,1,1,0],[23737660911962,25072674182766,12149534908271,3584855800718,720372075956,104390610919,11259491742,918968804,57072992,2685878,94344,2401,42,1,1,0,0],[6953408050648,6908045555089,3120009900248,850093836792,156166528458,20454882176,1967643057,140891476,7516642,295363,8317,160,2,1,0,0,0],[1396673832689,1301384782209,545061084459,136163139108,22654925182,2650125488,223859633,13777792,613963,19342,410,6,1,0,0,0,0],[203617134100,177407332333,68491452729,15551211699,2316233205,238298379,17319274,890880,31837,754,11,1,0,0,0,0,0],[22241083400,18062522503,6380875570,1302431612,171069832,15168672,922339,38071,1024,17,1,0,0,0,0,0,0],[1852055736,1397230397,447493661,80951934,9191483,683082,33364,1037,19,1,0,0,0,0,0,0,0],[118443767,82702434,23724181,3731594,356280,21308,784,17,1,0,0,0,0,0,0,0,0],[5812111,3740639,945334,125869,9705,438,11,1,0,0,0,0,0,0,0,0,0],[216811,128002,27831,3015,177,6,1,0,0,0,0,0,0,0,0,0,0],[6029,3246,586,49,2,1,0,0,0,0,0,0,0,0,0,0,0],[121,59,9,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[2,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[57614131610564,70194245479144,39515491258380,13675828736279,3262673356263,569764668441,75425757938,7728295999,619884941,39076338,1930423,73974,2156,47,1,1,1],[60161200713468,69440672309845,36769015617038,11885660032456,2629306929980,422406651074,50985250385,4713670881,336856930,18622230,790334,25299,592,10,1,1,0],[29094914515480,31734732886563,15742782565764,4728256445454,963540271531,141262180450,15392877768,1268281957,79493148,3775227,133821,3435,61,1,1,0,0],[8638929505338,8880222816928,4108339819268,1139406603269,212220632944,28115860673,2732030456,197492472,10635325,421858,11991,232,3,1,0,0,0],[1759726377332,1699834957104,729513790408,185449897874,31269729016,3698397350,315505070,19602698,881838,28048,600,8,1,0,0,0,0],[260234040264,235501395940,93165063852,21513082743,3245035770,337370289,24754678,1285308,46372,1109,16,1,0,0,0,0,0],[28832955982,24364859528,8816553400,1828483309,243003784,21759187,1335242,55623,1510,25,1,0,0,0,0,0,0],[2434377299,1914141554,627428300,115176824,13217340,991187,48837,1531,28,1,0,0,0,0,0,0,0],[157708186,114940161,33699625,5370114,517547,31208,1158,25,1,0,0,0,0,0,0,0,0],[7827690,5264931,1357273,182731,14202,646,17,1,0,0,0,0,0,0,0,0,0],[294695,181995,40260,4401,259,8,1,0,0,0,0,0,0,0,0,0,0],[8245,4646,851,71,3,1,0,0,0,0,0,0,0,0,0,0,0],[166,85,13,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[3,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[64544659766878,80279265258018,45783403517472,15977223883055,3832875032393,672035344296,89261649833,9175096344,738386369,46714341,2316679,89132,2609,57,1,1,1],[68035538378468,80284025097353,43084668927215,14043159377139,3123229169906,503659671010,60982471564,5654885724,405411655,22490618,958127,30791,723,12,1,1,0],[33246726492794,37129721849019,18674219127438,5654627430118,1158142615172,170379617116,18618040962,1538231590,96699732,4607539,163909,4223,75,1,1,0,0],[9983188975459,10523958529659,4937402729061,1380194986411,258262642350,34319854975,3343039812,242246949,13080368,520399,14840,288,4,1,0,0,0],[2058074691822,2042142970976,888855354240,227655467843,38544543819,4570450031,390685704,24323408,1096731,34974,750,10,1,0,0,0,0],[308216641164,287002540308,115139608893,26771991959,4052388068,422144444,31022742,1613362,58317,1398,20,1,0,0,0,0,0],[34596991981,30134244894,11054405697,2306789698,307414074,27564388,1693213,70616,1919,31,1,0,0,0,0,0,0],[2959733127,2402879563,797997524,147257189,16931328,1270618,62635,1964,36,1,0,0,0,0,0,0,0],[194234501,146409889,43451164,6952656,670761,40448,1501,32,1,0,0,0,0,0,0,0,0],[9758500,6799494,1772022,239252,18597,845,21,1,0,0,0,0,0,0,0,0,0],[371342,237937,53121,5815,342,11,1,0,0,0,0,0,0,0,0,0,0],[10476,6133,1131,95,4,1,0,0,0,0,0,0,0,0,0,0,0],[212,112,17,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[3,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[69845599887796,88331681715817,50782276387765,17784742887437,4272374931893,749506263622,99600237448,10246296464,825695547,52334765,2601355,100346,2945,64,1,1,1],[74197155124095,89136149021463,48230520603435,15773153777257,3511635116386,566396515730,68587073081,6363105967,456639750,25371091,1082972,34884,821,14,1,1,0],[36573339045038,41638433903434,21118119347148,6414436309034,1314619274711,193354259678,21122498006,1745271187,109778272,5236371,186561,4816,86,1,1,0,0],[11087312541178,11932214907198,5645744322143,1582576332074,296197485412,39334112956,3828668069,277329978,14976054,596146,17015,330,4,1,0,0,0],[2309490466764,2343129008552,1028553088509,264060415950,44696834456,5293852847,451980479,28114868,1267110,40404,866,12,1,0,0,0,0],[349725537559,333518428951,134927407582,31432382622,4754135555,494433905,36274178,1883836,68021,1629,24,1,0,0,0,0,0],[39717527694,35489996602,13125431639,2742576908,365004868,32658388,2001781,83322,2260,37,1,0,0,0,0,0,0],[3439011109,2869301193,960258414,177314980,20348576,1523059,74879,2342,43,1,0,0,0,0,0,0,0],[228442829,177279279,52983809,8477052,815799,49042,1813,38,1,0,0,0,0,0,0,0,0],[11613201,8345563,2188266,295172,22873,1036,26,1,0,0,0,0,0,0,0,0,0],[446734,295738,66349,7249,425,13,1,0,0,0,0,0,0,0,0,0,0],[12718,7705,1425,119,5,1,0,0,0,0,0,0,0,0,0,0,0],[258,142,21,2,1,0,0,0,0,0,0,0,0,0,0,0,0],[4,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[74009375298664,94955471461018,54858268163598,19226351816150,4614917736018,808738936899,107396959705,11047349817,890726849,56518928,2813751,108750,3198,70,2,1,1],[79127487681645,96547177902083,52499572045724,17177011448867,3819611160561,615173265587,74412761699,6900239376,495257997,27536299,1176795,37966,895,15,1,1,0],[39287140250965,45484378086315,23183680373223,7042773196587,1441093174558,211559839413,23076558682,1904977233,119785991,5714997,203752,5265,94,2,1,0,0],[12006414873925,13157502280589,6256441304686,1753383659615,327505944717,43392054336,4215466453,304924990,16452513,654688,18687,363,5,1,0,0,0],[2523215727923,2610528156146,1151548066147,295457751699,49889210137,5892755124,501914785,31162386,1402497,44676,957,13,1,0,0,0,0],[385787232830,375755322398,152736350056,35544017492,5360503366,555741819,40656596,2106381,75904,1815,26,1,0,0,0,0,0],[44266941286,40464666128,15032331199,3136216529,416001011,37088426,2265858,94038,2544,41,1,0,0,0,0,0,0],[3874724381,3312790333,1113199703,205129776,23451427,1748325,85633,2669,49,1,0,0,0,0,0,0,0],[260274607,207339367,62184692,9922595,950874,56912,2096,44,1,0,0,0,0,0,0,0,0],[13379663,9887529,2599623,349502,26957,1215,30,1,0,0,0,0,0,0,0,0,0],[520184,354748,79723,8675,505,16,1,0,0,0,0,0,0,0,0,0,0],[14948,9346,1729,143,6,1,0,0,0,0,0,0,0,0,0,0,0],[306,174,25,2,1,0,0,0,0,0,0,0,0,0,0,0,0],[5,3,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t1_17 : List (List (List Nat)) := [[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,9497879016,678419930,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,678419930,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[14611927738449,16081230347829,8334298527347,2700322663782,612058340959,102853055495,13245467894,1332421088,105754136,6644635,329662,12805,384,9,1,1,1,1],[15286193743511,15710815420151,7576925505039,2275156745994,475608409506,73276647457,8589059227,779359041,55174566,3048682,130612,4276,105,2,1,1,1,0],[7234183149581,6945755962777,3117843203480,867265372427,166921397040,23495036257,2491669802,202117383,12602528,601869,21743,581,11,1,1,1,0,0],[2104862140172,1881967525313,783313925844,200868233917,35371491386,4511165920,428251836,30629304,1652046,66569,1961,41,1,1,1,0,0,0],[421343228744,349681239630,134380953836,31584589012,5048740296,577344670,48390771,2996969,136491,4487,103,2,1,1,0,0,0,0],[61541103268,47244292894,16678611983,3566818553,512311586,51816312,3765785,197124,7330,188,4,1,1,0,0,0,0,0],[6789367376,4802156853,1547322435,298185668,37969749,3335813,205171,8777,254,5,1,1,0,0,0,0,0,0],[577825197,374638741,109212977,18719565,2075602,154599,7781,259,6,1,1,0,0,0,0,0,0,0],[38398170,22658024,5903299,884240,83336,5089,200,5,1,1,0,0,0,0,0,0,0,0],[2001423,1063725,243560,31132,2412,115,4,1,1,0,0,0,0,0,0,0,0,0],[81561,38475,7568,799,49,2,1,1,0,0,0,0,0,0,0,0,0,0],[2568,1054,173,15,1,1,1,0,0,0,0,0,0,0,0,0,0,0],[61,22,3,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[2,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[32836660646910,39260546006230,22048842529276,7721241149560,1887569761948,341740543623,47436233202,5155607201,444138024,30499369,1669618,72456,2463,65,2,1,1,1],[35729192796513,40340165052710,21297841087957,6976475835855,1586413187060,265464697751,33808178220,3342208929,259179467,15818310,757339,28150,797,17,1,1,1,0],[18005724883859,19155017852869,9480847411138,2894774363768,609532220663,93729171962,10871595022,968447677,66798632,3567647,146358,4531,103,2,1,1,0,0],[5598360417402,5597028614857,2587706775566,732962367001,142045860275,19919528767,2084210184,165286249,9983736,457137,15624,387,7,1,1,0,0,0],[1201466714538,1125811804758,484230408141,126532612116,22405598342,2838757757,264756467,18404943,953790,36402,996,19,1,1,0,0,0,0],[188652486562,165223247734,65805325276,15758039763,2526894310,285892250,23405611,1397409,60406,1845,38,1,1,0,0,0,0,0],[22413660589,18294930062,6710106018,1460483291,209712161,20870533,1469685,73270,2537,59,1,1,0,0,0,0,0,0],[2055141048,1558713642,522928468,102378471,12972633,1113024,65552,2620,69,2,1,0,0,0,0,0,0,0],[146971253,103247744,31413007,5456811,598308,43039,2036,62,2,1,0,0,0,0,0,0,0,0],[8225249,5333681,1455082,220149,20322,1177,42,1,1,0,0,0,0,0,0,0,0,0],[359058,214108,51563,6619,494,22,1,1,0,0,0,0,0,0,0,0,0,0],[12097,6606,1373,144,9,1,1,0,0,0,0,0,0,0,0,0,0,0],[309,154,27,3,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[6,3,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[44901735138611,55942325827232,32612764735917,11816583991742,2980794279900,555630952749,79266138035,8841655611,780858805,54926812,3078098,136683,4752,127,3,1,1,1],[49625964361056,58583621909451,32193670561984,10935471163915,2570697183366,443614864483,58150111035,5908278470,470408649,29457032,1446485,55135,1600,35,1,1,1,0],[25495743037145,28449979117374,14689005310735,4657862619452,1015055341646,161115922572,19252221742,1764418759,125103946,6865913,289426,9208,215,4,1,1,0,0],[8084301750893,8505332264708,4110234863754,1210607779654,243017193268,35200964807,3797072167,310072873,19275415,908313,31960,815,15,1,1,0,0,0],[1769589990638,1750599484307,788402885316,214419144618,39348381079,5151629489,495587874,35503427,1895756,74583,2104,41,1,1,0,0,0,0],[283344280301,262824295280,109757408501,27368855256,4549010000,531914789,44934550,2766827,123392,3892,83,2,1,0,0,0,0,0],[34306242548,29748684883,11451303794,2595486942,386213748,39720392,2887094,148573,5314,126,2,1,0,0,0,0,0,0],[3201685654,2587307638,911363245,185717152,24373068,2160554,131389,5426,146,3,1,0,0,0,0,0,0,0],[232601509,174579533,55756929,10071512,1142753,84910,4148,129,3,1,0,0,0,0,0,0,0,0],[13188392,9159932,2620736,411689,39286,2350,87,2,1,0,0,0,0,0,0,0,0,0],[581175,372003,93787,12475,962,44,2,1,0,0,0,0,0,0,0,0,0,0],[19676,11552,2507,272,16,1,1,0,0,0,0,0,0,0,0,0,0,0],[501,269,49,4,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[10,5,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[53160048073040,67959948383336,40444934427846,14903055292762,3812440657342,719228855270,103697032256,11678992031,1040851251,73859390,4174774,186953,6554,177,4,1,1,1],[59399329458104,72079717775484,40477884092297,13991031907866,3336624983419,582883989135,77236662173,7925706338,636991690,40255249,1994706,76716,2246,49,1,1,1,0],[30895315765687,35501960765620,18747551578760,6051369808585,1337960168358,214988923354,25969621826,2403986006,172094834,9534556,405730,13030,306,5,1,1,0,0],[9924393267369,10771896040181,5327957317040,1597654446510,325363044776,47703341548,5201252486,429011924,26929568,1281352,45527,1172,21,1,1,0,0,0],[2201969292453,2251440211046,1038350946114,287486458680,53506868216,7088561966,689134488,49861338,2688577,106822,3043,59,1,1,0,0,0,0],[357521789207,343377919141,146887329016,37275334662,6280446591,742749949,63388137,3941438,177506,5655,122,2,1,0,0,0,0,0],[43902133867,39487177135,15569434582,3589019431,540969351,56236139,4127724,214462,7745,186,3,1,0,0,0,0,0,0],[4154900380,3488354406,1258101957,260493491,34595979,3097527,190133,7925,216,4,1,0,0,0,0,0,0,0],[305945141,238930543,78065545,14309021,1641108,123061,6065,191,4,1,0,0,0,0,0,0,0,0],[17565000,12710944,3715377,591282,56959,3435,128,3,1,0,0,0,0,0,0,0,0,0],[782562,522486,134318,18064,1404,64,2,1,0,0,0,0,0,0,0,0,0,0],[26726,16380,3615,395,24,1,1,0,0,0,0,0,0,0,0,0,0,0],[685,383,70,6,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[13,7,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[59170748643544,77078842107450,46455244786206,17266529818673,4444285824264,842344558896,121920812539,13781045763,1232653705,87804133,4983103,224097,7889,213,5,1,1,1],[66697685019450,82580244687259,46988124206897,16384121406672,3931096153235,689836554700,91750228309,9447713845,761993019,48334992,2404639,92870,2731,60,1,1,1,0],[35031421551467,41129912487216,22016453950439,7168976182219,1594392760835,257286124309,31187297443,2896372290,208035901,11567044,494110,15932,376,7,1,1,0,0],[11372508055883,12630571430972,6334996849541,1916115868530,392401412386,57758478078,6317583449,522640188,32908206,1571061,56021,1448,26,1,1,0,0,0],[2551988717232,2674069098670,1250899622891,349258455204,65341831418,8686922469,846886805,61437386,3322017,132391,3783,74,1,1,0,0,0,0],[419344878258,413403624553,179391240562,45890522814,7768255497,921486159,78828163,4912615,221782,7084,153,2,1,0,0,0,0,0],[52140805435,48215244852,19283422252,4478485564,677779318,70631914,5194197,270373,9784,235,4,1,0,0,0,0,0,0],[4998124325,4321275534,1580364346,329428857,43896712,3937537,242032,10103,275,5,1,0,0,0,0,0,0,0],[372779602,300281930,99428908,18330895,2107630,158235,7806,245,5,1,0,0,0,0,0,0,0,0],[21670223,16200563,4794643,766633,73970,4463,166,4,1,0,0,0,0,0,0,0,0,0],[976722,674720,175402,23671,1841,84,3,1,0,0,0,0,0,0,0,0,0,0],[33695,21398,4767,522,31,1,1,0,0,0,0,0,0,0,0,0,0,0],[870,505,93,8,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[17,9,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[63740497834395,84294313082041,51216690699206,19115719193033,4930532466936,935581326961,135540043902,15337131122,1373842216,98046677,5577191,251472,8878,241,5,1,1,1],[72368925819027,91067635791604,52252647282229,18294124576745,4397477760648,772342764409,102787418567,10592677061,855345426,54344406,2709094,104875,3091,68,2,1,1,0],[38317780067663,45780464005112,24717764454965,8080251985641,1799860380416,290595447455,35234766759,3273762468,235339045,13101682,560594,18111,428,7,1,1,0,0],[12550234368974,14202765173947,7186634278823,2181828135392,447362756137,65858837811,7202932350,595933016,37539777,1793684,64036,1658,30,1,1,0,0,0],[2843594209168,3040395871260,1435067767007,402069256759,75285213697,10006444963,975050489,70712314,3823561,152433,4359,85,2,1,0,0,0,0],[472137198296,475653612838,208273991187,53445355350,9050803196,1072907955,91698586,5710426,257679,8228,177,3,1,0,0,0,0,0],[59354588606,56177612766,22670064668,5279116864,798887698,83159905,6107363,317526,11479,276,4,1,0,0,0,0,0,0],[5755325126,5101343353,1882017925,393144873,52355415,4688897,287709,11989,326,6,1,0,0,0,0,0,0,0],[434324300,359272899,119955711,22147885,2543540,190574,9380,294,6,1,0,0,0,0,0,0,0,0],[25545027,19644265,5858579,937421,90292,5434,202,5,1,0,0,0,0,0,0,0,0,0],[1164381,828772,216908,29268,2271,103,3,1,0,0,0,0,0,0,0,0,0,0],[40581,26596,5958,652,39,2,1,0,0,0,0,0,0,0,0,0,0,0],[1056,634,117,10,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[20,11,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[67317526061386,90187106235237,55082788177868,20588904430686,5309846111018,1006988199577,145826272507,16501654152,1478977885,105661596,6019338,271911,9620,261,6,1,1,1],[76886890223165,98116653682016,56598351762303,19841043149055,4767319335831,836556540760,111252339202,11461702465,925730582,58859193,2937581,113895,3363,74,2,1,1,0],[40983717215111,49711528742926,26987053561521,8831533903510,1965760115239,316990971103,38393924085,3564983141,256236691,14269802,611030,19762,468,8,1,1,0,0],[13523841440685,15556690490942,7915536419629,2405104667858,492614939359,72405928579,7907606310,653562238,41147024,1965792,70197,1818,33,1,1,0,0,0],[3089432886104,3362091521088,1595822890158,447350674515,83644200704,11095827967,1079247022,78157175,4221862,168204,4808,94,2,1,0,0,0,0],[517556148411,531447591901,234008621808,60061579386,10152849111,1200757597,102401142,6365167,286796,9147,197,3,1,0,0,0,0,0],[65692122149,63467458256,25752701423,5995854882,905347917,93988049,6884867,357134,12885,309,5,1,0,0,0,0,0,0],[6435005321,5831386790,2162700096,451488382,59967175,5354129,327557,13613,369,6,1,0,0,0,0,0,0,0],[490792564,415738187,139488700,25724319,2945245,219914,10788,337,7,1,0,0,0,0,0,0,0,0],[29179688,23016567,6894103,1101179,105695,6337,234,5,1,0,0,0,0,0,0,0,0,0],[1344310,983093,258215,34758,2686,122,3,1,0,0,0,0,0,0,0,0,0,0],[47324,31919,7169,782,46,2,1,0,0,0,0,0,0,0,0,0,0,0],[1243,768,142,12,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[24,14,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t1_18 : List (List (List Nat)) := [[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,38288324782,5342556947,254407474,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,5342556947,381611211,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,254407474,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[14514872281935,16925720195196,9321286266624,3221126706201,782368957076,141714532585,19813877736,2182787003,191696526,13491858,761054,34241,1217,34,1,1,1,1,1],[16381618476949,17878594425482,9185681077616,2950987461208,663665317726,110778303643,14190097039,1421953901,112583830,7064512,350309,13605,408,10,1,1,1,1,0],[8338421737854,8525629982090,4091172372485,1222889748708,254646156109,39112869025,4574480276,414500708,29322531,1619729,69388,2272,56,1,1,1,1,0,0],[2621859628855,2503909035439,1118448861965,309795404146,59425744891,8344243797,883554229,71612685,4463746,213162,7701,206,4,1,1,1,0,0,0],[570092455639,507003987611,210046950111,53663374740,9424408803,1199910209,113805924,8136610,438825,17683,521,11,1,1,1,0,0,0,0],[90956708848,75098938845,28740602754,6734810288,1074489074,122747578,10284021,636856,29005,954,22,1,1,1,0,0,0,0,0],[11029849608,8427726888,2965046767,632711960,90773373,9176787,666858,34908,1298,34,1,1,1,0,0,0,0,0,0],[1039321837,732196683,235327659,45289770,5763967,506329,31143,1333,39,1,1,1,0,0,0,0,0,0,0],[77154644,49873263,14515891,2486543,275666,20533,1034,35,1,1,1,0,0,0,0,0,0,0,0],[4546068,2677360,697035,104390,9839,601,24,1,1,1,0,0,0,0,0,0,0,0,0],[212897,113045,25879,3308,257,13,1,1,1,0,0,0,0,0,0,0,0,0,0],[7881,3717,731,78,5,1,1,1,0,0,0,0,0,0,0,0,0,0,0],[228,94,16,2,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[5,2,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[31034579003379,39103511594529,23236222534282,8648699303816,2258688909639,439366520198,65954649622,7810426689,739573816,56411847,3474313,172374,6840,215,6,1,1,1,1],[36086903762266,43031256239621,24105852450839,8422339097154,2054844610837,371395875620,51481617186,5589235953,481098662,33017277,1806621,78372,2663,70,2,1,1,1,0],[19491984406411,21952196938323,11565913195552,3782344885948,858962948482,143590055186,18272588409,1805310463,139933161,8537486,408645,15186,430,9,1,1,1,0,0],[6527992677283,6926507375056,3421187834820,1042909751268,219331790793,33696937601,3905963187,347788025,23981427,1280583,52528,1626,37,1,1,1,0,0,0],[1517508707805,1513109034145,698147783958,197453182378,38224917523,5356455736,560185683,44412444,2682274,122813,4198,104,2,1,1,0,0,0,0],[259743558636,242743744001,104208560038,27194166070,4811119488,609229602,56803159,3948355,204621,7811,214,4,1,1,0,0,0,0,0],[33887802773,29603008770,11769816878,2815290690,451145998,51025204,4176956,249401,10783,330,7,1,1,0,0,0,0,0,0],[3441586107,2802333868,1026258680,223171242,32031113,3187317,224470,11194,388,9,1,1,0,0,0,0,0,0,0],[275433501,208430537,69836221,13663651,1730977,148526,8750,350,10,1,1,0,0,0,0,0,0,0,0],[17470655,12247813,3722524,646385,70873,5100,242,8,1,1,0,0,0,0,0,0,0,0,0],[878357,568488,154965,23442,2165,126,5,1,1,0,0,0,0,0,0,0,0,0,0],[34806,20718,4987,641,48,3,1,1,0,0,0,0,0,0,0,0,0,0,0],[1074,586,122,13,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[26,13,3,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[41701516066365,54566478927068,33577290994662,12909516726624,3475017869490,695480724447,107256294896,13033594881,1265286901,98877297,6235816,316692,12859,412,11,1,1,1,1],[49160312709192,61071509379674,35523926980605,12850398410526,3238015266911,603208716180,86040185751,9599923808,848414154,59744242,3353062,149173,5198,139,3,1,1,1,0],[27051325974631,31833304682651,17452588021190,5918471470413,1389819081674,239698845906,31416235838,3192871267,254374649,15944825,784022,29935,871,19,1,1,1,0,0],[9234167749819,10268588046684,5288437011781,1674001671384,364385897039,57801229954,6905552555,633006050,44907612,2466800,104111,3318,78,2,1,1,0,0,0],[2188692127704,2294112631928,1105698275331,325071966848,65178260262,9434946880,1017522087,83106051,5168815,243766,8587,220,4,1,1,0,0,0,0],[382013433257,376416046538,169058317468,45893473161,8412214107,1100667052,105863546,7585165,405208,15954,451,9,1,1,0,0,0,0,0],[50810449725,46933832068,19545345763,4864960698,807718306,94392074,7972639,490991,21906,692,15,1,1,0,0,0,0,0,0],[5257012487,4538732861,1742268066,394208984,58599710,6023716,437783,22533,807,20,1,1,0,0,0,0,0,0,0],[428065275,344358300,120968816,24611301,3227044,285945,17388,719,20,1,1,0,0,0,0,0,0,0,0],[27571314,20597186,6561162,1183442,134177,9967,487,16,1,1,0,0,0,0,0,0,0,0,0],[1403721,970274,276926,43448,4144,248,10,1,1,0,0,0,0,0,0,0,0,0,0],[56127,35750,8993,1195,93,5,1,1,0,0,0,0,0,0,0,0,0,0,0],[1740,1016,220,24,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[41,22,4,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[48903613882432,65515463534908,41110121524235,16067428809656,4386254261806,888689209220,138565706730,17008927399,1666972212,131465324,8365661,428634,17557,568,15,1,1,1,1],[58233808037920,74189903906494,44052740585844,16210731977902,4144484957875,781880252304,112790334046,12715830165,1134877189,80680645,4570757,205250,7219,195,4,1,1,1,0],[32422156888439,39192643900442,21954419760942,7577090807251,1805697144728,315407204392,41810455153,4293983083,345532153,21871323,1085926,41866,1230,27,1,1,1,0,0],[11205638674473,12822122818118,6752530844208,2176000319082,480707000793,77224193428,9330755351,864322555,61938892,3436370,146487,4715,111,2,1,1,0,0,0],[2690750987835,2907116189205,1433717235062,429163304652,87318381385,12798269932,1395665985,115181136,7236452,344737,12268,317,6,1,1,0,0,0,0],[476028904077,484313129377,222679225109,61540972329,11442971213,1515421904,147340224,10665399,575524,22891,653,13,1,1,0,0,0,0,0],[64197271122,61331094189,26153002231,6624709131,1115119411,131830374,11251357,699865,31540,1006,22,1,1,0,0,0,0,0,0],[6735247223,6023899039,2367594665,544801182,82042981,8525788,625813,32526,1176,29,1,1,0,0,0,0,0,0,0],[556014517,464054656,166835709,34485822,4576279,409609,25144,1049,29,1,1,0,0,0,0,0,0,0,0],[36286218,28162605,9173333,1678855,192413,14425,711,23,1,1,0,0,0,0,0,0,0,0,0],[1869916,1344454,391843,62277,5996,362,14,1,1,0,0,0,0,0,0,0,0,0,0],[75558,50111,12849,1727,135,7,1,1,0,0,0,0,0,0,0,0,0,0,0],[2361,1438,317,35,3,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[56,31,6,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[54097521849026,73725444821007,46828910276343,18464679071742,5073974817911,1033358202238,161827699679,19943817321,1962279934,155378426,9929061,510980,21024,683,18,1,1,1,1],[64945128448228,84271280115250,50680327479724,18818470874995,4843026849628,918337611086,133041792369,15057572503,1349049259,96287862,5477753,247056,8728,237,5,1,1,1,0],[36491322146778,44985649339542,25535367735428,8893690226249,2133281638153,374468263876,49842427692,5137970053,414975264,26367917,1314506,50895,1501,33,1,1,1,0,0],[12737871887965,14884407094099,7946682012770,2584314184920,574531056640,92729780055,11247177166,1045487452,75183024,4186412,179152,5789,137,3,1,1,0,0,0],[3091499238779,3415759749162,1708439704968,516045287447,105632723889,15550169471,1701723078,140890417,8880314,424493,15161,393,7,1,1,0,0,0,0],[553170215047,576398405077,268846164309,74958962724,14017127336,1863662207,181766893,13195294,714131,28492,816,16,1,1,0,0,0,0,0],[75495338022,73980095188,32006364628,8176292315,1383420423,164115255,14044666,875806,39571,1266,28,1,1,0,0,0,0,0,0],[8018923548,7367848694,2937801563,681384689,103078739,10742839,790311,41161,1491,36,1,1,0,0,0,0,0,0,0],[670341055,575639980,209890821,43698562,5820950,522205,32111,1342,37,1,1,0,0,0,0,0,0,0,0],[44295927,35426725,11696555,2154101,247618,18594,918,29,1,1,0,0,0,0,0,0,0,0,0],[2310265,1714225,505962,80830,7799,471,18,1,1,0,0,0,0,0,0,0,0,0,0],[94393,64698,16778,2263,176,8,1,1,0,0,0,0,0,0,0,0,0,0,0],[2978,1876,417,46,3,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[71,41,8,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[2,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[58022294278476,80165298594967,51328507620012,20332135440111,5602012074479,1142813354510,179205387112,22115392275,2179443161,172912251,11075169,571465,23580,768,20,1,1,1,1],[70124896924904,92343383437701,55999555214780,20889338045361,5389447388299,1023444361438,148430031319,16818024467,1508851372,107880490,6150130,278052,9849,268,6,1,1,1,0],[39698514554295,49721804324670,28468932908321,9960622519205,2394706600173,420862841869,56063002369,5784076541,467672354,29759352,1486245,57665,1705,38,1,1,1,0,0],[13972333847798,16608019580488,8946534750967,2922469517062,651046775159,105174741617,12763040613,1187025583,85427861,4762146,204081,6606,157,3,1,1,0,0,0],[3421779704338,3850773699260,1943797607706,589670772900,120917151460,17810458378,1949405409,161427975,10179126,486929,17408,452,9,1,1,0,0,0,0],[618244045123,657053361379,309351230137,86605373111,16218041637,2156747114,210312311,15264987,826176,32972,944,19,1,1,0,0,0,0,0],[85254536832,85333509557,37269175178,9556688104,1618634827,191983809,16420314,1023389,46221,1478,32,1,1,0,0,0,0,0,0],[9154641644,8604593130,3463412442,805992840,121997797,12706913,933910,48595,1759,43,1,1,0,0,0,0,0,0,0],[773950643,680940493,250585578,52318681,6969552,624598,38356,1600,44,1,1,0,0,0,0,0,0,0,0],[51730075,42455935,14141462,2610045,299878,22485,1108,35,1,1,0,0,0,0,0,0,0,0,0],[2728618,2080968,619248,99069,9548,576,22,1,1,0,0,0,0,0,0,0,0,0,0],[112689,79512,20770,2803,218,10,1,1,0,0,0,0,0,0,0,0,0,0,0],[3590,2331,522,58,4,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[87,52,10,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[2,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[61083080150890,85388808613762,54965923716439,21817322926926,6014003933942,1226733710047,192345423018,23741555397,2341125274,185933946,11926437,616489,25490,832,21,1,1,1,1],[74232853011554,98997220052364,60368138619894,22562488229755,5822541032571,1105288522554,160240684666,18154867236,1629340390,116585131,6654135,301293,10691,292,6,1,1,1,0],[42285797012027,53691306315836,30918448956245,10837221471877,2605465977299,457611003440,60918191761,6282665853,508002568,32340137,1616465,62789,1859,41,1,1,1,0,0],[14986012412148,18078168703310,9796199175605,3205320450931,713874163228,115217078751,13968295505,1298232704,93402954,5207130,223244,7231,172,3,1,1,0,0,0],[3698021736740,4228695721622,2147531102223,652431033636,133713974177,19671018800,2150313715,177884714,11209387,536037,19163,497,9,1,1,0,0,0,0],[673715431160,728479768222,345097291532,96731679027,18098818366,2403117275,233963609,16958645,916876,36563,1047,21,1,1,0,0,0,0,0],[93738431802,95590462774,42007777911,10781871615,1823957664,215928658,18432825,1146853,51722,1652,36,1,1,0,0,0,0,0,0],[10162070640,9745221645,3946575519,918961743,138878676,14432962,1058376,54956,1985,48,1,1,0,0,0,0,0,0,0],[867774473,780144199,288796068,60304877,8017598,716675,43896,1827,50,1,1,0,0,0,0,0,0,0,0],[58604758,49223314,16487014,3041811,348651,26066,1281,41,1,1,0,0,0,0,0,0,0,0,0],[3123713,2441844,730291,116721,11218,674,25,1,1,0,0,0,0,0,0,0,0,0,0],[130331,94406,24766,3337,259,12,1,1,0,0,0,0,0,0,0,0,0,0,0],[4191,2799,628,69,5,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[102,62,12,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[2,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t1_19 : List (List (List Nat)) := [[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,111025011541,22733692840,2114762125,75527219,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,22733692840,3172143187,151054438,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,2114762125,151054438,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,75527219,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[14322933536742,17659808429351,10308525282163,3787282091611,981709504866,190679558982,28756250197,3441566823,331186107,25803860,1631121,83467,3435,113,3,1,1,1,1,1],[17390107504724,20111024080633,10977529499147,3759371798729,905197632951,162673228080,22591841300,2475662318,216592216,15207380,856728,38526,1369,38,1,1,1,1,1,0],[9483408575521,10301544589899,5267778956860,1684654458654,377309070802,62758113225,8016551471,801704124,63393966,3975169,197062,7653,229,6,1,1,1,1,0,0],[3208519893551,3264333477085,1558913651407,463913428540,96234504251,14736569658,1719758564,155612597,11000090,607443,26021,852,21,1,1,1,1,0,0,0],[754203579066,716586422080,318561072009,87872153126,16800045468,2353311259,248805582,20149350,1255528,59952,2166,58,2,1,1,1,0,0,0,0],[130743203692,115674829045,47705881201,12143503091,2126984672,270346944,25617927,1830895,98736,3979,118,3,1,1,1,0,0,0,0,0],[17320871548,14229490176,5423484904,1267105390,201772657,23026765,1928438,119411,5439,179,5,1,1,1,0,0,0,0,0,0],[1793859993,1364348075,478380428,101860683,14596860,1474999,107174,5611,209,6,1,1,1,0,0,0,0,0,0,0],[147391130,103428923,33158514,6373015,810657,71203,4380,188,6,1,1,1,0,0,0,0,0,0,0,0],[9695860,6248728,1815867,310862,34459,2567,130,5,1,1,1,0,0,0,0,0,0,0,0,0],[512890,301479,78430,11744,1107,68,3,1,1,1,0,0,0,0,0,0,0,0,0,0],[21799,11564,2647,339,27,2,1,1,1,0,0,0,0,0,0,0,0,0,0,0],[739,349,69,8,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[20,9,2,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[29210936491581,38712930398780,24279290453124,9574866778688,2660995421508,553550081014,89358939117,11452348524,1182291890,99172478,6786774,378920,17191,629,19,1,1,1,1,1],[36175306716155,45465452413937,26949662247836,10007287588307,2607866875210,506324079668,75882829217,8974231463,848886525,64697726,3982173,197475,7832,246,6,1,1,1,1,0],[20856914730175,24812643428408,13872487397988,4838978587755,1179021686570,212871135959,29482490368,3198693019,275182490,18877243,1032542,44779,1521,40,1,1,1,1,0,0],[7488845701476,8413371073650,4423776266604,1444335561923,327587219490,54707942616,6956699503,686931506,53223419,3246232,155345,5772,164,4,1,1,1,0,0,0],[1875606503321,1985063393483,978500153785,297820124759,62560632345,9603282410,1112487796,99015338,6825682,364424,14947,463,11,1,1,1,0,0,0,0],[347803014884,345906853440,159290365444,44986670517,8700125030,1218309516,127356538,10094475,609581,27910,954,24,1,1,1,0,0,0,0,0],[49470174059,46115734487,19761218268,5150384744,910440539,115230769,10741015,746534,38690,1477,41,1,1,1,0,0,0,0,0,0],[5517266139,4807971991,1908468191,456020356,73031546,8257419,675899,40360,1746,54,2,1,1,0,0,0,0,0,0,0],[489049513,397307835,145294967,31570259,4529362,450650,31741,1584,55,2,1,1,0,0,0,0,0,0,0,0],[34711034,26212534,8772435,1715352,217267,18644,1099,44,2,1,1,0,0,0,0,0,0,0,0,0],[1977599,1383794,420190,72936,7998,576,28,1,1,1,0,0,0,0,0,0,0,0,0,0],[90237,58304,15882,2403,222,13,1,1,1,0,0,0,0,0,0,0,0,0,0,0],[3274,1946,468,61,5,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[94,51,11,2,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[3,2,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[38601369706034,52966859507308,34322130642362,13958322567332,3993666240916,854046245449,141559091564,18610298515,1969345418,169234329,11860159,677935,31483,1178,35,1,1,1,1,1],[48364661680990,63124619576916,38763749829868,14879623464614,4000576125656,800029740480,123328738114,14986009944,1455281795,113800364,7184209,365349,14860,477,12,1,1,1,1,0],[28386128367108,35165825537973,20411274620172,7371775924379,1855447796556,345409198366,49252239929,5495381310,485825525,34232750,1923042,85658,2990,81,2,1,1,1,0,0],[10381872135515,12179894349164,6662109696207,2255361963082,528984391733,91163014673,11943733583,1213800209,96728213,6066493,298542,11412,333,8,1,1,1,0,0,0],[2649889155570,2937022284052,1508869904948,476760863704,103648986699,16428459165,1961919806,179828378,12760461,701284,29620,945,23,1,1,1,0,0,0,0],[500947154138,523227048379,251532841772,73814519217,14781627638,2138055035,230488570,18823663,1170979,55249,1948,50,1,1,1,0,0,0,0,0],[72645943120,71315199849,31945259774,8656214982,1584746955,207196785,19921099,1427262,76261,3004,85,2,1,1,0,0,0,0,0,0],[8258132639,7598386522,3155931529,784138004,130039747,15186508,1282287,78966,3524,112,3,1,1,0,0,0,0,0,0,0],[745546301,641082711,245445987,55441579,8232864,845791,61453,3163,114,3,1,1,0,0,0,0,0,0,0,0],[53823270,43118318,15108379,3069035,402043,35607,2165,90,3,1,1,0,0,0,0,0,0,0,0,0],[3112715,2315448,735785,132528,15015,1115,55,2,1,1,0,0,0,0,0,0,0,0,0,0],[143773,98945,28176,4416,421,26,1,1,1,0,0,0,0,0,0,0,0,0,0,0],[5261,3336,838,112,9,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[151,88,19,3,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[4,2,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[44859106114284,62896033266014,41514574445115,17154198362924,4976836837926,1077551959705,180620953283,23993634823,2564076339,222437914,15733807,907627,42533,1606,49,2,1,1,1,1],[56722167271376,75763485314679,47441770560437,18517059899825,5051211670820,1023175393880,159568720990,19599023591,1922706415,151837559,9678524,496938,20405,662,17,1,1,1,1,0],[33664155213381,42745608824563,25323321426110,9304673931358,2376835214059,448256388309,64670569691,7294464088,651569461,46375241,2631190,118371,4173,113,3,1,1,1,0,0],[12458608912624,15005106182543,8384243713617,2888884474406,687781916585,120084530537,15918365506,1635427242,131691438,8344000,414822,16019,472,11,1,1,1,0,0,0],[3219830405659,3669601320062,1927310602779,619983516737,136818104661,21968113747,2654101533,245917791,17632850,979098,41785,1347,32,1,1,1,0,0,0,0],[616673123073,663386291549,326232562774,97474232012,19810479666,2902004894,316421288,26118370,1641694,78265,2788,72,2,1,1,0,0,0,0,0],[90641239268,91792478128,42079548184,11607674480,2155949771,285355501,27739500,2008220,108409,4315,124,3,1,1,0,0,0,0,0,0],[10446346817,9930926530,4221937835,1067462390,179489709,21207744,1809693,112578,5075,162,4,1,1,0,0,0,0,0,0,0],[956176730,850755079,333356214,76570473,11519301,1196461,87808,4564,165,4,1,1,0,0,0,0,0,0,0,0],[69967174,58077716,20817164,4295784,569533,50955,3128,131,4,1,1,0,0,0,0,0,0,0,0,0],[4098654,3163032,1027294,187723,21498,1612,80,3,1,1,0,0,0,0,0,0,0,0,0,0],[191550,136913,39795,6317,608,37,2,1,1,0,0,0,0,0,0,0,0,0,0,0],[7081,4668,1194,161,13,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[204,124,28,3,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[5,3,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[49331734922487,70256892979488,46917175190562,19558660129590,5713548796651,1243962278205,209509972284,27952184700,2999635948,261323814,18565065,1075814,50651,1921,58,2,1,1,1,1],[62848790954250,85364476380868,54112353004902,21313899126959,5854805850704,1192577028845,186869179616,23050979374,2270755017,180077193,11528579,594612,24530,799,21,1,1,1,1,0],[37622151720512,48635704945479,29183722182957,10823267637339,2784068635059,527938564124,76517132782,8666655295,777264650,55548535,3165106,143025,5065,138,3,1,1,1,0,0],[14053930996130,17254414098266,9770251406627,3398306407757,814654063941,142992568321,19038658941,1963785871,158744033,10097806,504083,19550,578,13,1,1,1,0,0,0],[3668835375434,4267959402523,2272664322357,738023694449,163965731139,26460719909,3210164627,298552660,21485074,1197476,51305,1661,40,1,1,1,0,0,0,0],[710254483811,780961314023,389528716351,117483693997,24031885364,3537123663,387150979,32066845,2022427,96754,3460,90,2,1,1,0,0,0,0,0],[105587636241,109450037552,50903489649,14171272719,2648158806,352025115,34338687,2493714,135034,5392,155,4,1,1,0,0,0,0,0,0],[12313882595,11999768143,5176267707,1320348358,223254990,26480414,2266446,141379,6391,205,5,1,1,0,0,0,0,0,0,0],[1140925414,1042109376,414296558,95953915,14507206,1511750,111230,5795,210,6,1,1,0,0,0,0,0,0,0,0],[84518771,72126287,26222337,5452256,725922,65120,4005,168,5,1,1,0,0,0,0,0,0,0,0,0],[5011511,3981823,1310967,241157,27712,2081,103,4,1,1,0,0,0,0,0,0,0,0,0,0],[236946,174611,51403,8204,792,48,2,1,1,0,0,0,0,0,0,0,0,0,0,0],[8852,6024,1559,211,17,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[258,161,36,4,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[6,4,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[52690990383111,75982318670822,51138674660691,21422810405960,6277573597880,1369670244112,231072103114,30878838622,3319571213,289786648,20635598,1198967,56612,2154,66,2,1,1,1,1],[67546486437100,92983691966884,59426471179801,23523202138034,6481264031897,1322792092714,207586999363,25643350236,2530142509,201020972,12897391,666854,27585,901,23,1,1,1,1,0],[40717817233995,53403074497050,32319439549185,12046114657455,3107627382478,590345908959,85673004649,9715417684,872507357,62456827,3565614,161480,5732,157,4,1,1,1,0,0],[15327816472702,19113265366029,10919567786953,3817045283676,917548134932,161304081110,21499224599,2219702234,179628456,11441774,572110,22230,659,15,1,1,1,0,0,0],[4035141658274,4773317747640,2565320678964,837182614120,186468250332,30131200096,3658277635,340457139,24520505,1368084,58690,1903,46,1,1,1,0,0,0,0],[788297840975,882524070409,444389719565,134677994066,27611954274,4068110904,445477209,36911443,2329114,111504,3990,104,2,1,1,0,0,0,0,0],[118335091212,125060296940,58731246786,16426369091,3075597857,409115429,39913108,2898656,156984,6270,180,4,1,1,0,0,0,0,0,0],[13943297545,13872537981,6043179677,1548186539,262194333,31107926,2661948,166000,7503,240,6,1,1,0,0,0,0,0,0,0],[1305854803,1219536330,489608166,113844696,17231671,1795444,132027,6874,249,6,1,1,0,0,0,0,0,0,0,0],[97810615,85470509,31373793,6545737,872058,78186,4804,201,6,1,1,0,0,0,0,0,0,0,0,0],[5864483,4778436,1587800,292894,33659,2525,125,4,1,1,0,0,0,0,0,0,0,0,0,0],[280313,212157,62993,10075,972,59,3,1,1,0,0,0,0,0,0,0,0,0,0,0],[10580,7406,1931,261,21,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[311,200,45,5,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[7,5,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[55300661509500,80596092746438,54535804833075,22902131545555,6717467729938,1466107425601,247389260508,33071475384,3557729654,310905275,22170833,1290406,61052,2328,71,2,1,1,1,1],[71255505435279,99219815861436,63768638913588,25303258176495,6977301469999,1424190725853,223494255529,27612437527,2725693313,216737620,13922271,720928,29875,978,25,1,1,1,1,0],[43201586978107,57366917683087,34922110299806,13047116185366,3367977757492,639735482220,92816564066,10524502386,945371094,67711030,3869074,175434,6236,171,4,1,1,1,0,0],[16367122452567,20684588363781,11889456357766,4165651936577,1001782464050,176052260176,23453015540,2420567007,195871828,12479803,624375,24281,720,16,1,1,1,0,0,0],[4339207771347,5207963592045,2816625599702,921215909879,205229865015,33143216840,4020878803,373968376,26924558,1502129,64454,2090,50,1,1,1,0,0,0,0],[854248425393,971466372317,492363479386,149523280155,30654668883,4512508844,493626004,40863685,2576781,123309,4412,115,3,1,1,0,0,0,0,0],[129307713355,138989805129,65706923788,18411422666,3446203403,457887095,44612002,3235991,175078,6987,201,4,1,1,0,0,0,0,0,0],[15372717576,15576502888,6830975883,1752789089,296658995,35145878,3002609,186960,8438,270,6,1,1,0,0,0,0,0,0,0],[1453385838,1384244757,559435570,130243366,19694452,2048422,150341,7813,283,7,1,1,0,0,0,0,0,0,0,0],[109938962,98115764,36248930,7569091,1007013,90097,5524,230,7,1,1,0,0,0,0,0,0,0,0,0],[6658599,5549262,1855249,342335,39271,2939,145,5,1,1,0,0,0,0,0,0,0,0,0,0],[321506,249257,74423,11899,1145,69,3,1,1,0,0,0,0,0,0,0,0,0,0,0],[12255,8800,2306,311,25,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[363,240,54,6,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[9,5,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t1 : List (List (List (List Nat))) := [t1_0, t1_1, t1_2, t1_3, t1_4, t1_5, t1_6, t1_7, t1_8, t1_9, t1_10, t1_11, t1_12, t1_13, t1_14, t1_15, t1_16, t1_17, t1_18, t1_19]
def t0_0 : List (List (List Nat)) := [[[0]],[[0]]]
def t0_1 : List (List (List Nat)) := [[[12074962668734,771594226816]],[[6037481334367,385797113408]]]
def t0_2 : List (List (List Nat)) := [[[37979017182506,14563556693694,574963475861],[9039011628712,2441700626133,0]],[[15700717504029,4660809855687,167853188553],[3391780657372,682762115298,0]]]
def t0_3 : List (List (List Nat)) := [[[59384727654269,33326892269588,3067566866551,76587724762],[28657618021248,13429613459437,676560987846,0],[3318567589891,1163456657303,0,0]],[[25151193990073,10889702445975,984913313904,24179437042],[11349127114708,4042759067113,189006191187,0],[1209567856252,327286542264,0,0]]]
def t0_4 : List (List (List Nat)) := [[[69086238293706,46924963602520,6664719796494,371959633132,6911791801],[50703334050085,30209510031247,3018256474447,87662011969,0],[12087897773595,6030138800337,325284368286,0,0],[925194311040,350282362053,0,0,0]],[[32079818424860,17179361642840,2447559225671,134922076921,2517996216],[22320641793841,10369607375619,1022204897550,28694139976,0],[4992306990652,1950807780613,100534971993,0,0],[352448082727,109891615657,0,0,0]]]
def t0_5 : List (List (List Nat)) := [[[69831559422240,53997765792202,10178041657009,879919154377,35680198336,535444060],[69199263661085,48125385778132,7046224704660,415689773788,8621948969,0],[25278615867733,15420201558663,1577914396160,47833353415,0,0],[4006947714612,2052305349600,112762202374,0,0,0],[229848016863,90199287493,0,0,0,0]],[[35802382617207,22312822597184,4279008941333,368365116084,14807523860,223427325],[33865462283488,18767152811334,2789118140072,162920314689,3317988053,0],[11711246542693,5671292005792,584571594206,17416864911,0,0],[1737501784353,717357147505,38841508521,0,0,0],[91698620554,31041780749,0,0,0,0]]]
def t0_6 : List (List (List Nat)) := [[[65200999420679,55813986759237,12992144537327,1508534146456,94552701740,3039687752,38483027],[81577483788099,63778706876913,12177092501573,1076489006266,45543718133,743324349,0],[40343483032572,28364023899665,4195552628610,251719660328,5391707764,0,0],[9814406412229,6057178562143,625021152243,19186656610,0,0,0],[1166401730996,605833396392,33520642188,0,0,0,0],[53555597609,21439898998,0,0,0,0,0]],[[36601356380750,25754319653759,6148919332894,717180123841,44649936571,1421520552,18034995],[43918894148961,27886540198434,5477278258172,486553494475,20422965098,328418224,0],[20685334163816,11713033286438,1784245175667,107544483004,2285496310,0,0],[4751299255346,2363047328477,250040224647,7693733132,0,0,0],[527094845264,225522196510,12566729905,0,0,0,0],[22217255521,7927489287,0,0,0,0,0]]]
def t0_7 : List (List (List Nat)) := [[[57879878200934,53995867226265,14892103756620,2160077483599,182412738556,9028838426,241591657,2651835],[87570158822783,75393931985511,17657588044365,2070893522775,132162195260,4394966024,59465611,0],[54733062091200,43034200448582,8257659119963,735670821202,31553015004,528218742,0,0],[18035288642560,12755462858091,1894813335830,114374157345,2475615250,0,0,0],[3289879909172,2044043617133,211713593406,6530521399,0,0,0,0],[312833874207,163838169274,9095670916,0,0,0,0,0],[11977095572,4852766491,0,0,0,0,0,0]],[[35176099922255,27450468175762,7793000099908,1142591761510,96330589516,4722278124,124893737,1368837],[51246997702474,36455929153799,8831609175012,1049640198571,66995304495,2207177028,29423178,0],[30656350282035,19704403095441,3928162150830,355500135835,15287766148,254066120,0,0],[9600355424282,5515106745512,853247778309,52402191475,1140641458,0,0,0],[1649992233728,835631860732,89896546814,2819914673,0,0,0,0],[146166686366,64086398484,3636124799,0,0,0,0,0],[5129956000,1897240527,0,0,0,0,0,0]]]
def t0_8 : List (List (List Nat)) := [[[49626696253743,49947561272953,15886942985904,2756857457623,291961905641,19472405148,799218480,18358381,178072],[88106772436521,82460998343234,22816677477187,3326133903110,283269443937,14232206798,391525710,4536570,0],[66617728279864,57538346964571,13512656356282,1591132599112,102216352769,3438003809,47487645,0,0],[27748984725750,21889844080740,4210401518450,376333081611,16226187465,274040578,0,0,0],[6856528239088,4866643640112,724500799568,43851682485,953278601,0,0,0,0],[1000562369529,624226607838,64785433763,2002960648,0,0,0,0,0],[79300218306,41746682824,2321976221,0,0,0,0,0,0],[2603538012,1062881658,0,0,0,0,0,0,0]],[[32299514442624,27624381858930,9050518226944,1593372406386,169207225896,11216635872,454876789,10310799,99567],[55425959495983,43545283359279,12477448542900,1851379806120,158520895855,7932068223,215761835,2461351,0],[40288485886286,28870797778061,7060226915820,849040057294,55009866516,1848280292,25304331,0,0],[16036577963884,10393915057667,2092319698334,191592574369,8361101121,141624155,0,0,0],[3760016509404,2181832496016,341028102849,21194907144,468137008,0,0,0,0],[516199852037,264803290389,28802101563,914611767,0,0,0,0,0],[38063379661,16982291412,975129969,0,0,0,0,0,0],[1144652084,434251995,0,0,0,0,0,0,0]]]
def t0_9 : List (List (List Nat)) := [[[41492856701853,44735937831317,16099142030537,3247573988425,412924667515,34576703194,1910814087,67114042,1352211,11757],[84558680695634,85270574228009,27173303076764,4728375912320,502943450320,33787575855,1404381981,33016252,334999,0],[75038799347425,70364549668961,19501389896824,2849343560074,243521008843,12304795902,341766805,4028622,0,0],[37816039128740,32725578892302,7696627679803,908043533281,58504716399,1976805319,27509438,0,0,0],[11812179209459,9337192956253,1798346459860,161007982020,6959407942,117984213,0,0,0,0],[2334789728742,1660940262142,247574265671,15006719736,326934082,0,0,0,0,0],[283933625784,177605523614,18454969339,571293923,0,0,0,0,0,0],[19291314428,10189480096,567393031,0,0,0,0,0,0,0],[554366563,227421194,0,0,0,0,0,0,0,0]],[[28644468275266,26619253565307,9857384660994,2020888872546,258424015634,21582671405,1181874078,40950231,813276,7024],[56622067520246,48635369423308,16031823511624,2844698730818,305146071355,20494306189,845680287,19628071,195959,0],[48503885273583,38281890696845,11037122086151,1650377542987,142694180003,7230080418,199931932,2332075,0,0],[23471679359578,16905466322687,4160392845238,504176555918,32978264984,1121506444,15598021,0,0,0],[6998237574193,4562697274831,924566615052,85319335105,3758453205,64416461,0,0,0,0],[1311173940806,766366223538,120629107168,7556416186,168471574,0,0,0,0,0],[149856620647,77597696539,8504282272,272259984,0,0,0,0,0,0],[9464740703,4277228026,247631420,0,0,0,0,0,0,0],[249023899,96255055,0,0,0,0,0,0,0,0]]]
def t0_10 : List (List (List Nat)) := [[[34042251280177,39108196211280,15696286957257,3605888518203,534588525406,53813627878,3734394774,176439735,5421651,97353,768],[78304172276531,84526907574678,30454421759132,6153463036860,784326360234,65927883016,3666229994,130169273,2674934,24161,0],[79771463513969,80538744499449,25692006765045,4476904898139,477174015499,32156118579,1343152739,31837017,327770,0,0],[47185882401504,44299555529179,12288995074446,1797740960635,153915539176,7797360478,217434528,2579485,0,0,0],[17832433037214,15451077285707,3637009783857,429556356353,27718660495,938670723,13106052,0,0,0,0],[4455748463003,3526791510779,679808618265,60922785403,2636934666,44792376,0,0,0,0,0],[733911703139,522859900427,77996077651,4731825246,103214504,0,0,0,0,0,0],[76502769681,47935726156,4984761329,154427433,0,0,0,0,0,0,0],[4548557870,2407711605,134168811,0,0,0,0,0,0,0,0],[116211498,47825662,0,0,0,0,0,0,0,0,0]],[[24721571952706,24797181762856,10221800407417,2387589270553,356613486415,35897037632,2475891364,115691130,3503597,61974,485],[55340028935704,51572888773784,19176553148931,3952322120926,508831248536,42865718562,2373995083,83496416,1692244,15035,0],[54626700362432,47060591901054,15577108250308,2778487673587,300001158977,20316802749,847389940,19947075,202958,0,0],[31163334704716,24674850886123,7144203364183,1073824696476,93439365882,4772470278,133330318,1576149,0,0,0],[11299759079409,8168222699874,2019012518784,245948541565,16188844699,554836684,7793150,0,0,0,0],[2693006033553,1763345233957,358972656023,33300989448,1476127362,25492843,0,0,0,0,0],[420139394202,246884814548,39053614382,2459623084,55181244,0,0,0,0,0,0],[41131464125,21448134721,2363267467,76082965,0,0,0,0,0,0,0],[2272061553,1036721195,60373663,0,0,0,0,0,0,0,0],[53139333,20830580,0,0,0,0,0,0,0,0,0]]]
def t0_11 : List (List (List Nat)) := [[[27524621498512,33551005725040,14850514883382,3825565277656,647538773644,76094914989,6350868289,376726518,15557781,425157,6889,50],[70520727282346,81078751742829,32566445655017,7489250277385,1111961312783,112178566198,7810800471,371054889,11509097,210211,1712,0],[81093876189562,87605257021185,31585297399432,6387796281472,815236173837,68651922901,3828164667,136501940,2825064,25838,0,0],[55068841514643,55640799841725,17760632692826,3097352889461,330504206471,22307465628,933913228,22213555,229963,0,0,0],[24428079887609,22951552440657,6370585872017,932623411797,79927516715,4054765204,113292916,1347918,0,0,0,0],[7384930692567,6403890414539,1508216050095,178248216000,11512513137,390349570,5459699,0,0,0,0,0],[1537642234238,1218116729165,234919102736,21065478195,912536156,15518541,0,0,0,0,0,0],[217082372255,154804186279,23103932065,1402419791,30614094,0,0,0,0,0,0,0],[19800424239,12420654712,1292235888,40052886,0,0,0,0,0,0,0,0],[1046521506,554750066,30927806,0,0,0,0,0,0,0,0,0],[24067329,9925346,0,0,0,0,0,0,0,0,0,0]],[[20878333428514,22483033747193,10197329060189,2669934172452,455682577327,53640048234,4460237312,262388219,10704397,288167,4599,33],[52217325016268,52476152578347,21692479982131,5085401246986,763086683075,77267307427,5369879066,253413186,7775530,139990,1122,0],[58384209415625,54516806828470,20328829133105,4204932682749,543796364472,46071655917,2570040466,91239643,1872012,16908,0,0],[38389082712797,33141236563764,11001537869476,1969377614523,213576306796,14543175201,610779220,14505313,149306,0,0,0],[16413577794397,13026153401220,3782769129031,570615797252,49867222330,2560530292,72010428,858490,0,0,0,0],[4758257513959,3448736359886,855119277262,104544472541,6910778324,238080030,3365564,0,0,0,0,0],[944464547693,620406451772,126719243414,11798832223,525237572,9117220,0,0,0,0,0,0],[126230911857,74477135005,11823547268,747490143,16841949,0,0,0,0,0,0,0],[10808334370,5666249726,626786189,20258676,0,0,0,0,0,0,0,0],[530553181,243884329,14263432,0,0,0,0,0,0,0,0,0],[11168942,4425665,0,0,0,0,0,0,0,0,0,0]]]
def t0_12 : List (List (List Nat)) := [[[21999955400284,28355544804913,13716778226720,3914611757837,744605928459,100008988850,9748659072,695548883,36052845,1323036,32566,481,4],[62116390449056,75755887882955,33549002020842,8648371646944,1465265753816,172418793198,14417970148,857795812,35594664,980728,16128,120,0],[79565390277914,91523636824453,36779184413778,8463269446078,1257629187041,127020317214,8858661533,421850845,13133934,241382,1987,0,0],[60990761303479,65920639187348,23777365535019,4811395201689,614508419717,51801005472,2892596825,103350856,2145477,19718,0,0,0],[31060604240061,31398781683507,10026527295357,1749449343507,186801696833,12619707542,528986935,12604102,130814,0,0,0,0],[11021905407470,10360945725018,2876917251515,421360183424,36133574129,1834592438,51317039,611490,0,0,0,0,0],[2776596307369,2409017886576,567559081451,67105015693,4336565468,147150043,2060248,0,0,0,0,0,0],[495521304744,392774111037,75773465085,6797313042,294607578,5013642,0,0,0,0,0,0,0],[61211841349,43678594341,6520980879,395966033,8647960,0,0,0,0,0,0,0,0],[4962938233,3115524712,324240831,10053042,0,0,0,0,0,0,0,0,0],[236088546,125265902,6985847,0,0,0,0,0,0,0,0,0,0],[4936318,2038541,0,0,0,0,0,0,0,0,0,0,0]],[[17325639117087,19939870076291,9860099671513,2857712797941,548209776700,73832733444,7182853457,509409851,26151571,947473,22972,334,3],[47885990053142,51632811861331,23464310890490,6159278263444,1054618869269,124652329808,10419277171,617086607,25396362,691643,11209,82,0],[59828840699360,60205434757578,24936902385130,5860801909889,882219706072,89683818907,6263963801,297496087,9203680,167503,1361,0,0],[44566038938541,41672250495520,15570514297009,3228806521545,418852204842,35621830368,1996622951,71312911,1474590,13454,0,0,0],[21965442755621,18991458127250,6317432874941,1133726522780,123324665853,8428764297,355615965,8494376,88082,0,0,0,0],[7509697124398,5969977587627,1737402907076,262745031695,23030702469,1186831688,33525790,401906,0,0,0,0,0],[1813434650267,1316973362418,327288713115,40116560697,2659770332,91955616,1305526,0,0,0,0,0,0],[308404245610,203080046457,41580871663,3881847628,173322190,3019140,0,0,0,0,0,0,0],[36053572187,21338116349,3396524539,215319562,4866152,0,0,0,0,0,0,0,0],[2743174071,1444079180,160206742,5192984,0,0,0,0,0,0,0,0,0],[121167930,56020418,3286776,0,0,0,0,0,0,0,0,0,0],[2319179,926721,0,0,0,0,0,0,0,0,0,0,0]]]
def t0_13 : List (List (List Nat)) := [[[17422351855982,23674773002456,12423352900693,3889801413080,821172701564,124054806735,13827509004,1152481467,71847729,3308244,109271,2448,34,1],[53735707628027,69283839391926,33527739249907,9572971769248,1822044909143,244930902490,23903816636,1708441024,88787954,3272107,81127,1214,9,0],[75854712533848,92542174528007,40996505860123,10572734160580,1792318470483,211063008515,17667700654,1052667924,43774591,1210124,20009,150,0,0],[64770783409915,74530045866177,29959317709382,6896623502363,1025352447023,103630677908,7234005514,344916667,10757911,198246,1639,0,0,0],[37235272464558,40258108084422,14525026374142,2940206801497,375696502012,31689442407,1771001978,63346825,1317051,12131,0,0,0,0],[15169417352870,15339593807016,4899637999770,855175916947,91352538494,6174954533,259031234,6178026,64207,0,0,0,0,0],[4485565618770,4217987464742,1171489374717,171630158909,14723884019,747958155,20936147,249700,0,0,0,0,0,0],[968531291491,840607014481,198090413875,23427513066,1514523726,51416399,720342,0,0,0,0,0,0,0],[151238797200,119924324408,23140724510,2076378294,90024628,1532744,0,0,0,0,0,0,0,0],[16606616795,11854866627,1770247579,107517555,2348951,0,0,0,0,0,0,0,0,0],[1211800691,761092105,79225623,2456893,0,0,0,0,0,0,0,0,0,0],[52406823,27823821,1552001,0,0,0,0,0,0,0,0,0,0,0],[1004512,415210,0,0,0,0,0,0,0,0,0,0,0,0]],[[14171787754977,17363988919521,9292203215414,2951500252355,628308961676,95232550890,10606383527,880225910,54468321,2482121,80922,1786,24,1],[42895476305794,49411647313406,24467433539593,7104145567593,1365951510608,184498384620,18014868910,1283607495,66294723,2420768,59301,875,6,0],[59232624603926,63925906660831,29091596052511,7650195794590,1312849355301,155609573764,13052664746,776494910,32139017,881727,14428,107,0,0],[49308377742096,49666331617386,20600980974569,4850460453300,731747570819,74589568132,5227303770,249314865,7754660,142110,1166,0,0,0],[27534871112097,25773241775206,9644039523467,2003451015646,260459606474,22209633423,1248906612,44787536,930840,8549,0,0,0,0],[10853065036780,9394131130356,3129646084650,562662889602,61336785465,4202924326,177880794,4265422,44446,0,0,0,0,0],[3091126628050,2460483551590,717194959032,108659457151,9544760158,493106842,13971768,168121,0,0,0,0,0,0],[639620533130,465216465394,115809340276,14221691543,944924336,32749948,466347,0,0,0,0,0,0,0],[95154043590,62775452610,12876897443,1204476990,53894926,941134,0,0,0,0,0,0,0,0],[9885271431,5864762224,935406735,59419341,1345800,0,0,0,0,0,0,0,0,0],[676769294,357432371,39741528,1290931,0,0,0,0,0,0,0,0,0,0],[27172664,12620214,742237,0,0,0,0,0,0,0,0,0,0,0],[476814,191798,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t0_14 : List (List (List Nat)) := [[[13693717295111,19568906698895,11069759386965,3772220108789,875039864914,146832233627,18416276512,1755515777,127852677,7079671,293317,8810,182,3,1],[45799058682713,62250150899823,32674219174482,10233819960324,2161389669945,326708753648,36443971482,3040742457,189858114,8762602,290524,6549,90,1,0],[70624777064755,91080676753406,44085998095017,12591398458797,2397488754945,322451276353,31490790424,2252774947,117229218,4328508,107637,1618,12,0,0],[66460387333888,81099234976526,35934986918718,9269947188595,1572027878704,185207776836,15512874304,925033745,38510034,1066287,17673,133,0,0,0],[42559947078977,48983279172111,19694026015064,4534697092568,674414628674,68190942435,4762748835,227253245,7094975,130925,1085,0,0,0,0],[19572649614420,21166159096707,7638098189687,1546487315964,197667979383,16679520689,932627890,33381225,694645,6406,0,0,0,0,0],[6644597179594,6720595450238,2146999373764,374813748790,40049898499,2708144556,113656448,2712419,28212,0,0,0,0,0,0],[1684065060825,1583956855519,439993035375,64474196495,5532567749,281143663,7872961,93952,0,0,0,0,0,0,0],[318166845259,276207337375,65098561869,7700384996,497928139,16909467,236999,0,0,0,0,0,0,0,0],[44161787713,35026707066,6759773363,606644000,26307909,448049,0,0,0,0,0,0,0,0,0],[4364207520,3116319561,465415665,28271753,617787,0,0,0,0,0,0,0,0,0,0],[289511283,181891945,18936638,587332,0,0,0,0,0,0,0,0,0,0,0],[11477371,6096090,340084,0,0,0,0,0,0,0,0,0,0,0,0],[203080,83993,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[11454297703681,14890650410659,8571046896331,2959503129581,692002013970,116529846964,14615063472,1388936035,100577013,5523432,226397,6712,136,2,1],[37680640621572,46196813402015,24746304046034,7870455944891,1678207753720,254892336234,28462389048,2369921759,147271030,6747717,221549,4934,67,1,0],[56986362118348,65685368542760,32558546316886,9465738164944,1822987560245,246727115301,24151684698,1726315559,89516753,3285484,81017,1205,9,0,0],[52433617042136,56626143603463,25796042015310,6792415053363,1167513870434,138655164398,11658725133,695665951,28902964,796777,13119,98,0,0,0],[32724224566346,32985048826140,13696146643865,3228943633302,487892853493,49827770539,3500140842,167420707,5226241,96212,794,0,0,0,0],[14614932807065,13690281316146,5128280148858,1066747427137,138899572419,11866208224,668776123,24049715,501558,4626,0,0,0,0,0],[4799335319261,4157682481252,1386690382590,249637280226,27255542634,1871021390,79360998,1908087,19948,0,0,0,0,0,0],[1171400092753,933322247401,272374449780,41322372154,3635419040,188153274,5342566,64453,0,0,0,0,0,0,0],[212045740082,154408528949,38487208649,4732931799,314957450,10935544,156046,0,0,0,0,0,0,0,0],[28034605942,18522339090,3804732964,356403328,15972644,279419,0,0,0,0,0,0,0,0,0],[2620688879,1557794140,248845350,15831344,359147,0,0,0,0,0,0,0,0,0,0],[163082042,86354422,9617820,312919,0,0,0,0,0,0,0,0,0,0,0],[6001737,2797609,164845,0,0,0,0,0,0,0,0,0,0,0,0],[97228,39317,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t0_15 : List (List (List Nat)) := [[[10696433172601,16039299262644,9728744236897,3584001852524,906039630758,167172173326,23298222631,2499554950,208216619,13468995,670997,25273,697,14,1,1],[38551843047221,55101456829338,31175575800332,10626133674349,2465685251574,413906171290,51940552218,4954620389,361187058,20027984,831527,25060,518,7,1,0],[64466104218654,87636374074420,46006822292109,14412782852898,3044829394937,460410589829,51382044871,4289741757,268065461,12386550,411378,9298,129,1,0,0],[66271056259870,85478972070318,41380975513188,11821134934173,2251393541321,302900503275,29593864870,2118234288,110308534,4077050,101528,1530,11,0,0,0],[46770940448494,57081330142965,25296267938678,6526710178212,1107077428479,130468715852,10932158346,652209177,27169820,752954,12495,95,0,0,0,0],[23960250669632,27580417808918,11090327132516,2554052966457,379928064549,38425580323,2684754710,128160569,4003614,73938,614,0,0,0,0,0],[9182216692752,9931209030142,3584247343932,725813675305,92789932861,7831747973,438051793,15685619,326587,3014,0,0,0,0,0,0],[2671840144381,2702788793134,863545685763,150775157446,16113697308,1089854732,45753384,1092335,11368,0,0,0,0,0,0,0],[592517581257,557377979984,154845389337,22693140253,1947642947,98993643,2772946,33104,0,0,0,0,0,0,0,0],[99503690030,86394597993,20364155295,2409125034,155805424,5292205,74195,0,0,0,0,0,0,0,0,0],[12429964956,9860405831,1903134820,170812339,7408602,126201,0,0,0,0,0,0,0,0,0,0],[1116695693,797539069,119121993,7236820,158160,0,0,0,0,0,0,0,0,0,0,0],[67906012,42672748,4443044,137817,0,0,0,0,0,0,0,0,0,0,0,0],[2485015,1320255,73660,0,0,0,0,0,0,0,0,0,0,0,0,0],[40831,16894,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[9165701944264,12604509725478,7763509799252,2894543392135,737220805532,136509733738,19033239495,2037584835,168980536,10858975,536271,19981,544,11,1,1],[32558530313610,42344862856908,24391137043618,8430030086044,1973507806951,332829043331,41821801064,3983956326,289358889,15951942,657081,19606,401,6,1,0],[53519125484069,65645170641178,35190050288173,11202741861116,2391592813017,363779101084,40695396760,3396231665,211652795,9732817,321043,7193,99,1,0,0],[53935498744235,62198591281954,30853360487481,8978597842161,1731209173825,234643227999,23009437074,1648267617,85702862,3156308,78171,1169,8,0,0,0],[37207890300145,40203089893334,18328554976251,4830781456119,831306771736,98865828393,8327285898,497924368,20741121,573636,9484,71,0,0,0,0],[18572969763956,18730918018176,7783627690179,1836811066939,277862157392,28416697713,1999430004,95830578,2998888,55378,459,0,0,0,0,0],[6911087516880,6477561832208,2428427683601,505638037951,65913792109,5638616588,318301475,11468590,239747,2218,0,0,0,0,0,0],[1944976563732,1686028948570,562814254001,101420809535,11085835506,762023126,32372487,779799,8171,0,0,0,0,0,0,0],[415319008100,331158575314,96731292713,14690249355,1293886651,67053795,1906900,23047,0,0,0,0,0,0,0,0],[66817406929,48700200043,12150793908,1495814203,99655851,3464651,49515,0,0,0,0,0,0,0,0,0],[7949375245,5258240563,1081283021,101399780,4549730,79696,0,0,0,0,0,0,0,0,0,0],[675460571,402123342,64313258,4096327,93042,0,0,0,0,0,0,0,0,0,0,0],[38525809,20442439,2279843,74267,0,0,0,0,0,0,0,0,0,0,0,0],[1308699,611810,36103,0,0,0,0,0,0,0,0,0,0,0,0,0],[19689,7996,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t0_16 : List (List (List Nat)) := [[[8312055543081,13052527430053,8450146752110,3346161062346,915543946065,184206571428,28237918301,3366916723,315690877,23358094,1359304,61553,2126,55,1,1,1],[32111536082227,48156887524271,29213734760034,10763941563145,2721719734885,502318951403,70031365289,7516829089,626554005,40565214,2023399,76354,2110,41,1,1,0],[57865980218680,82715974426396,46805112575195,15955878938984,3703123899369,621786547494,78052293805,7448532183,543289988,30148161,1253011,37821,784,10,1,0,0],[64506853197244,87701022485930,46045871135965,14427045955071,3048390861069,461054919679,51469048309,4298628380,268753128,12426471,413075,9349,130,1,0,0,0],[49733436814815,64154605851400,31060868704879,8874178773266,1690410840996,227474393225,22230594691,1591743352,82928088,3066851,76432,1153,8,0,0,0,0],[28078949005158,34272155012011,15189539893770,3919530988124,664942396337,78378515940,6569076861,392033237,16338023,453014,7523,57,0,0,0,0,0],[11986883260674,13799312451879,5549306172247,1278120317899,190153552494,19235429935,1344268315,64189359,2005967,37064,308,0,0,0,0,0,0],[3937388699743,4258966393090,1537216484591,311319262034,39805072840,3360231188,187987489,6733233,140240,1295,0,0,0,0,0,0,0],[1002473943920,1014183038265,324057546064,56585741069,6048185270,409134918,17179411,410254,4271,0,0,0,0,0,0,0,0],[197608838640,185907785339,51650750711,7570250794,649791542,33032073,925448,11051,0,0,0,0,0,0,0,0,0],[29866415850,25934338593,6113416736,723288274,46782181,1589259,22285,0,0,0,0,0,0,0,0,0,0],[3391710728,2690864088,519391006,46620396,2022255,34453,0,0,0,0,0,0,0,0,0,0,0],[279315114,199510230,29801108,1810579,39574,0,0,0,0,0,0,0,0,0,0,0,0],[15678588,9853992,1026052,31829,0,0,0,0,0,0,0,0,0,0,0,0,0],[532779,283111,15797,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[8171,3382,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[7272695068736,10551155100025,6923552417681,2771552264926,763572884174,154164058408,23649598437,2815511906,263068931,19361404,1118745,50210,1716,44,1,1,1],[27740944172793,38160948193303,23516906866212,8774184381068,2236706896881,414624680403,57889908014,6208049971,515963936,33248032,1647724,61668,1687,32,1,1,0],[49242381432082,64064982360932,36922229683616,12770071526098,2992175084693,505175730855,63563473708,6065170991,441436434,24399414,1008372,30215,621,8,1,0,0],[53940497133901,66185171495695,35499273692278,11309274639448,2416459258281,367955173891,41216401026,3445239404,215134068,9917460,328155,7381,102,1,0,0,0],[40758472105401,47019887365505,23337296941314,6796248926676,1311562958822,177952284893,17472402910,1253561381,65303712,2410706,59881,899,7,0,0,0,0],[22489509544546,24309128226849,11088971266191,2924792377235,503749569223,59971712027,5057531391,302861948,12638693,350331,5808,44,0,0,0,0,0],[9353611550444,9436971382301,3923887707599,926651654485,140299010623,14362738322,1011788124,48563572,1522379,28173,234,0,0,0,0,0,0],[2982941007318,2797061512103,1049270517088,218637256300,28525461030,2442644614,138048854,4980892,104298,967,0,0,0,0,0,0,0],[734469363119,637004345225,212779353983,38372557041,4197925395,288842233,12284694,296318,3110,0,0,0,0,0,0,0,0],[139393641562,111212798641,32508240978,4940776419,435550025,22593784,643253,7785,0,0,0,0,0,0,0,0,0],[20181184411,14719894457,3675476165,452835132,30195843,1050821,15035,0,0,0,0,0,0,0,0,0,0],[2182476539,1444980117,297392831,27912550,1253544,21980,0,0,0,0,0,0,0,0,0,0,0],[169973736,101315531,16219185,1033990,23508,0,0,0,0,0,0,0,0,0,0,0,0],[8948163,4756024,530977,17314,0,0,0,0,0,0,0,0,0,0,0,0,0],[282244,132260,7814,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[3964,1616,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t0_17 : List (List (List Nat)) := [[[6431111719555,10556840452410,7265335998373,3077318725971,905967724691,197387905613,33005500378,4329417572,451190053,37577477,2501248,132297,5492,176,5,1,1,1],[26507524136284,41628546299653,26952692657211,10674241673349,2921028689811,587822552171,90132573372,10750304514,1008400368,74654038,4347824,197102,6818,174,4,1,1,0],[51201368382491,76791417272088,46588553271145,17167672225130,4341545853328,801415750249,111755599419,11998789211,1000517471,64809060,3234864,122185,3381,65,1,1,0,0],[61509658117847,87930869010623,49759962841286,16964907529910,3937811915910,661300783380,83029702334,7925622018,578285170,32104346,1335102,40332,837,11,1,0,0,0],[51425537774302,69921076370859,36713527618722,11504116829676,2431073192440,367743845243,41060263798,3430131358,214520574,9922867,330025,7474,104,1,0,0,0,0],[31717873715445,40917838259738,19811979509919,5660823965139,1078428238240,145141582699,14186879742,1016028309,52949016,1958879,48843,737,6,0,0,0,0,0],[14922743379141,18215352134220,8073612756705,2083491096885,353496774033,41672959732,3493272721,208516671,8692234,241096,4006,31,0,0,0,0,0,0],[5460364120488,6286378487641,2528173335224,582333073283,86645252674,8765851444,612694584,29262039,914685,16906,141,0,0,0,0,0,0,0],[1569375132634,1697658020453,612779590648,124109308064,15869909200,1339841706,74967803,2685638,55950,517,0,0,0,0,0,0,0,0],[355168902761,359340269967,114824184430,20051418553,2143375072,145005606,6089536,145446,1515,0,0,0,0,0,0,0,0,0],[63009698981,59282568912,16471245301,2414264702,207243670,10536235,295227,3526,0,0,0,0,0,0,0,0,0,0],[8657430047,7518146891,1772306967,209695598,13564033,460833,6463,0,0,0,0,0,0,0,0,0,0,0],[901227788,715055164,138025962,12389778,537468,9158,0,0,0,0,0,0,0,0,0,0,0,0],[68508996,48938882,7310372,444165,9709,0,0,0,0,0,0,0,0,0,0,0,0,0],[3570889,2244520,233722,7251,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[113255,60189,3359,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1629,675,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[5729406295036,8747816883856,6092077086107,2605696804890,771986996052,168752335905,28241998925,3700523491,384578004,31891358,2110429,110808,4559,144,4,1,1,1],[23353751546047,33889312740935,22246559606771,8910156926588,2456409927149,496353812945,76221211266,9085766705,850283967,62704550,3632379,163547,5610,142,3,1,1,0],[44516691657568,61253258397230,37763091037471,14096992822176,3595984038023,667142336897,93239814982,10011287318,833332788,53801413,2672716,100333,2755,53,1,1,0,0],[52660862447702,68530370781728,39512317535781,13673292850678,3205940499513,541702970195,68226294910,6517882886,475083431,26306986,1089677,32744,675,9,1,0,0,0],[43252706151126,53085581125261,28485363452095,9079757380588,1941361481033,295846720661,33170858792,2775927003,173584115,8015929,265807,5995,83,1,0,0,0,0],[26141389488135,30165748241875,14978685193209,4364467961971,842824016598,114443301553,11247171349,807831963,42140557,1558203,38784,584,5,0,0,0,0,0],[12018613546838,12994847333419,5930464321659,1565068603381,269734877397,32136760976,2712610587,162615477,6794895,188645,3134,24,0,0,0,0,0,0],[4284156279650,4323692324998,1798626866569,424996004368,64388155817,6596546698,465106472,22347385,701425,13000,109,0,0,0,0,0,0,0],[1195374760686,1121273339716,420831906569,87739198184,11454740739,981605010,55524458,2005391,42043,391,0,0,0,0,0,0,0,0],[261606421569,226980647803,75857855541,13688210287,1498460769,103179330,4392028,106045,1115,0,0,0,0,0,0,0,0,0],[44681474644,35665143643,10430971632,1586318781,139933489,7264295,206991,2508,0,0,0,0,0,0,0,0,0,0],[5880359734,4291565880,1072234071,132188031,8820506,307184,4399,0,0,0,0,0,0,0,0,0,0,0],[582883856,386207526,79539534,7470390,335727,5892,0,0,0,0,0,0,0,0,0,0,0,0],[41900264,25000252,4005214,255519,5814,0,0,0,0,0,0,0,0,0,0,0,0,0],[2048121,1090081,121803,3975,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[60294,28309,1674,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[794,325,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t0_18 : List (List (List Nat)) := [[[4957450472647,8492950516900,6191488476543,2793096769939,880325864963,206471529294,37395771846,5351453767,613598702,56803093,4255951,257470,12483,479,15,1,1,1,1],[21712387556489,35643549084752,24531974630895,10391708519573,3059671989802,666719235741,111502667746,14629384513,1525042981,127061923,8461871,447886,18610,595,15,1,1,1,0],[44745892719399,70274718784787,45502724677032,18022160525394,4932299105546,992693385025,152237140544,18161366024,1704019676,126195133,7352862,333534,11547,295,6,1,1,0,0],[57619238882434,86421361067268,52433975407199,19323097275932,4887085715537,902223789205,125831653988,13512613792,1127016382,73025503,3646438,137805,3816,74,1,1,0,0,0],[51913988067863,74217055751303,42001569063835,14320763327623,3324349594512,558338518934,70111804577,6693692097,488505270,27127656,1128547,34108,708,10,1,0,0,0,0],[34721973809158,47212168199488,24790952731611,7768680318495,1641822342538,248380086109,27736244940,2317424367,144960936,6707030,223143,5056,70,1,0,0,0,0,0],[17846106233913,23023511519832,11148240575307,3185538382295,606912359878,81689564011,7985684072,571998373,29814496,1103264,27517,416,3,0,0,0,0,0,0],[7196758790881,8785059705931,3893974672837,1004938850765,170515004862,20103356288,1685363606,100614623,4194948,116381,1934,15,0,0,0,0,0,0,0],[2304167976082,2652842942628,1066926637014,245765074458,36569623101,3700021733,258641307,12354172,386234,7140,60,0,0,0,0,0,0,0,0],[588658623403,636803269938,229866062480,46557997113,5953733990,502690399,28129545,1007830,21000,194,0,0,0,0,0,0,0,0,0],[119897864403,121311189380,38765267068,6769746366,723683645,48962705,2056379,49122,512,0,0,0,0,0,0,0,0,0,0],[19336996961,18193973498,5055225553,740995403,63611203,3234194,90631,1083,0,0,0,0,0,0,0,0,0,0,0],[2435456680,2115056837,498612365,58996832,3816353,129667,1819,0,0,0,0,0,0,0,0,0,0,0,0],[234025322,185690273,35844520,3217656,139588,2379,0,0,0,0,0,0,0,0,0,0,0,0,0],[16519271,11801062,1762864,107112,2342,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[803632,505164,52604,1632,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[23896,12701,709,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[324,134,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[4486031758545,7192388400730,5298097340491,2411117219818,764325006936,179818856377,32599262290,4661401023,533276593,49191523,3667887,220543,10613,404,12,1,1,1,1],[19457409945731,29713355499960,20698914473724,8856864066931,2625335720191,574242257150,96177671917,12614036614,1312462533,108996858,7226258,380299,15692,497,12,1,1,1,0],[39636215950473,57528196044913,37776027652401,15136186372440,4174960781706,844135819252,129725552340,15477957837,1450144358,107092571,6214631,280430,9646,245,5,1,1,0,0],[50352307964467,69296662353501,42735641227673,15959879805254,4073259027822,756153737912,105758667711,11365702410,947115449,61230172,3046851,114617,3156,60,1,1,0,0,0],[44662580824427,58133783443614,33529025646944,11607640801803,2722997532190,460380911999,58026205207,5548292260,404839831,22446377,931244,28039,580,8,1,0,0,0,0],[29341988759113,36020115763287,19334647166197,6165561700663,1318939799180,201115690961,22565499097,1890013513,118306869,5470045,181660,4105,57,1,0,0,0,0,0],[14776647063906,17055192552623,8471600131965,2469496675387,477126129571,64825127513,6375260486,458281858,23929752,885882,22082,333,3,0,0,0,0,0,0],[5822651784543,6297053831941,2874804322213,758997300289,130876692267,15601998355,1317832059,79064310,3306831,91911,1529,12,0,0,0,0,0,0,0],[1815990741426,1833201116444,762878634665,180338826842,27335593225,2802133556,197702718,9506553,298658,5542,47,0,0,0,0,0,0,0,0],[450377998920,422574402458,158659954660,33093783803,4322717702,370642923,20979061,758278,15912,148,0,0,0,0,0,0,0,0,0],[88703688957,76987249137,25739993491,4646805114,508948728,35064499,1493548,36089,380,0,0,0,0,0,0,0,0,0,0],[13772230227,10997269599,3217793801,489589119,43210317,2244431,63995,776,0,0,0,0,0,0,0,0,0,0,0],[1661368584,1213061392,303227227,37401488,2497010,87011,1247,0,0,0,0,0,0,0,0,0,0,0,0],[152003677,100776133,20766126,1951402,87746,1541,0,0,0,0,0,0,0,0,0,0,0,0,0],[10145574,6058392,971187,61994,1412,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[462840,246614,27575,901,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[12774,6007,356,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[159,65,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t0_19 : List (List (List Nat)) := [[[3809416658246,6800785874610,5235351147485,2505975511460,841872015596,211474303666,41241160094,6393492330,799822797,81467436,6784774,462016,25618,1147,41,2,1,1,1,1],[17665145125088,30264642488402,22064475140269,9954322910188,3137643008391,735975759199,133315443365,19080905687,2188265753,202629094,15187154,919196,44592,1711,51,2,1,1,1,0],[38683957815187,63506941002359,43711184234733,18517059002140,5452447068145,1188226682283,198742909682,26079287527,2719143728,226604521,15095704,799339,33232,1062,26,1,1,1,0,0],[53147181190962,83472237570517,54050353906318,21408732481215,5859526330986,1179409912058,180890713804,21582522070,2025357836,150024926,8743752,396770,13743,352,7,1,1,0,0,0],[51327641950352,76987436288975,46711979212038,17215250089877,4354248961842,803917047783,112131915298,12042927409,1004593458,65105887,3251801,122931,3405,66,1,1,0,0,0,0],[36995942310627,52891707998667,29934000846538,10206688058541,2369463250643,397989799314,49980960658,4772307348,348332504,19347088,805051,24338,506,7,1,0,0,0,0,0],[20620025382071,28038336429337,14723317212223,4613999877774,975167460590,147536175604,16476523299,1376794108,86133435,3985874,132638,3006,42,1,0,0,0,0,0,0],[9084022593704,11719774798611,5675015805159,1621660906263,308975588103,41590232028,4066028449,291269689,15183824,561954,14019,212,2,0,0,0,0,0,0,0],[3205360196443,3912885880898,1734433352807,447630115834,75955927086,8955550640,750841882,44828608,1869262,51867,863,7,0,0,0,0,0,0,0,0],[912218713461,1050288702243,422418407935,97306628794,14479738589,1465100573,102421253,4892632,152977,2829,24,0,0,0,0,0,0,0,0,0],[209743584137,226904272744,81907291391,16590325177,2121615678,179142757,10025096,359210,7486,70,0,0,0,0,0,0,0,0,0,0],[38836681381,39295590913,12557273803,2192991228,234438408,15862273,666237,15916,166,0,0,0,0,0,0,0,0,0,0,0],[5741556775,5402326142,1501076457,220033496,18889539,960445,26916,322,0,0,0,0,0,0,0,0,0,0,0,0],[667510100,579712521,136666557,16171045,1046096,35545,499,0,0,0,0,0,0,0,0,0,0,0,0,0],[59560031,47260186,9122992,818962,35530,606,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[3923915,2803275,418766,25445,557,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[178961,112500,11716,364,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[5009,2662,149,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[65,27,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[3494057437670,5870533990364,4560542361846,2200181922502,743016960795,187176892426,36537844885,5661163904,706906193,71789150,5954575,403412,22230,988,35,1,1,1,1,1],[16065672233996,25761378062879,18980897877262,8640715632003,2740173591993,644974557261,116995478493,16741307501,1916943800,177020176,13217253,796089,38392,1463,43,1,1,1,1,0],[34825716813611,53190119955712,37062272043899,15863620273504,4704112172841,1029426477257,172514637948,22641833883,2357860349,196021778,13012827,685946,28360,901,22,1,1,1,0,0],[47280345250765,68633611354723,45079695832662,18068475254579,4985733300589,1008545691794,155080444896,18515882976,1736219574,128349732,7457510,337034,11616,296,6,1,1,0,0,0],[45037651417738,61992430593463,38240877482011,14285958933230,3647487241633,677433854390,94801877247,10195044592,850250181,55021722,2741184,103270,2849,55,1,1,0,0,0,0],[31954121871470,41599046364528,23998784677276,8311047250966,1950431920261,329916232973,41605426752,3980788357,290691236,16132534,670061,20203,419,6,1,0,0,0,0,0],[17492379158407,21477205665230,11531469082905,3678456444704,787207373231,120090972435,13481669907,1129898544,70780153,3275543,108899,2464,35,1,0,0,0,0,0,0],[7550220126084,8715972661787,4330548903894,1262791779096,244077147082,33176825060,3264514328,234812435,12269932,454627,11344,172,2,0,0,0,0,0,0,0],[2603107069409,2815708556067,1285820202145,339593728782,58580357064,6986585063,590430971,35444579,1483496,41267,688,6,0,0,0,0,0,0,0,0],[721632411083,728614073878,303297839481,71722109227,10875839386,1115362672,78733577,3788123,119089,2212,19,0,0,0,0,0,0,0,0,0],[161067200455,151156850084,56770808241,11845618358,1547888475,132779257,7519298,271937,5710,54,0,0,0,0,0,0,0,0,0,0],[28837874665,25035147297,8373018879,1512121619,165683731,11419971,486666,11766,124,0,0,0,0,0,0,0,0,0,0,0],[4104116050,3278180247,959534783,146049373,12895327,670107,19116,232,0,0,0,0,0,0,0,0,0,0,0,0],[456982139,333797015,83471513,10299903,687934,23983,344,0,0,0,0,0,0,0,0,0,0,0,0,0],[38822261,25751381,5308705,499074,22451,395,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[2418347,1445068,231765,14801,338,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[103426,55159,6171,202,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[2687,1265,75,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[32,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t0_20 : List (List (List Nat)) := [[[2919293745027,5423453960474,4396360241998,2225446780072,793826275739,212621060561,44418654562,7415477902,1005048463,111696677,10235374,774734,48353,2475,103,4,1,1,1,1,1],[14287723938122,25508013206577,19637173558645,9400039281063,3158084145515,793352853602,154731550157,23990298318,3001608565,305790906,25472973,1735152,96252,4310,154,5,1,1,1,1,0],[33127430798038,56756834168417,41380007940776,18669245808244,5884930635223,1380479481710,250082267157,35797010005,4105869485,380259226,28506760,1725842,83755,3214,96,3,1,1,1,0,0],[48362252429088,79397730770373,54650313095191,23152010396080,6817562056318,1485809996141,248535658224,32616278343,3401130831,283482501,18888432,1000422,41605,1331,32,1,1,1,0,0,0],[49832627605088,78268351264410,50682121874952,20075320182625,5494818035000,1106062919520,169653101093,20243519380,1899913418,140752593,8204805,372399,12902,330,6,1,1,0,0,0,0],[38500984726065,57749781968463,35040468115133,12914244967346,3266530398984,603124615000,84130440228,9036313682,753865715,48862979,2440926,92296,2558,50,1,1,0,0,0,0,0],[23125474536137,33062340335218,18712034624030,6380489818689,1481274464164,248815914391,31249047337,2983961480,217821040,12099659,503554,15227,317,5,1,0,0,0,0,0,0],[11047818341552,15022719948734,7888808747675,2472266263765,522530908922,79058834161,8829609555,737861979,46165324,2136562,71109,1612,23,1,0,0,0,0,0,0,0],[4258644714913,5494410647023,2660587897151,760293973753,144863722053,19500444305,1906539790,136583676,7120655,263563,6576,100,1,0,0,0,0,0,0,0,0],[1335720508611,1630588272061,722791046225,186545402213,31654819830,3732388889,312941972,18685154,779192,21623,360,3,0,0,0,0,0,0,0,0,0],[342120072736,393909521671,158430222379,36496140481,5430967561,549539853,38418568,1835346,57390,1062,9,0,0,0,0,0,0,0,0,0,0],[71511210320,77363526439,27926918932,5656710524,723413959,61084871,3418543,122497,2553,24,0,0,0,0,0,0,0,0,0,0,0],[12137738553,12281394643,3924692522,685417371,73275250,4958009,208252,4976,52,0,0,0,0,0,0,0,0,0,0,0,0],[1656388646,1558553744,433061741,63480910,5449860,277108,7766,93,0,0,0,0,0,0,0,0,0,0,0,0,0],[178815437,155298997,36612041,4332181,280253,9523,134,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[14891499,11816488,2281055,204771,8884,152,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[919760,657099,98162,5965,131,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[39481,24820,2585,81,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1044,555,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[13,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[2709115273175,4760997329133,3890251429807,1983142940810,710751005754,190871495887,39912650170,6660534429,901352319,99921089,9124958,687698,42696,2172,90,3,1,1,1,1,1],[13161165871152,22115120185015,17183350823536,8291933378486,2801095386599,705899131866,137857191213,21371302211,2670416064,271415530,22535653,1528691,84371,3756,133,4,1,1,1,1,0],[30245368914307,48504308555764,35744652193928,16276183156012,5163148473560,1215740390820,220628826144,31587693047,3619289821,334491336,24999453,1507573,72813,2779,82,2,1,1,1,0,0],[43696336200497,66746717730787,46517545093998,19915796721123,5907556778805,1293264090895,216825821711,28472657887,2966968243,246851703,16402649,865636,35841,1140,27,1,1,1,0,0,0],[44483728809864,64582258363399,42427288786223,17009752878423,4695058444231,950098168955,146157353227,17459616724,1638195079,121194031,7048127,318885,11005,281,5,1,1,0,0,0,0],[33894425661424,46660376834800,28789031138146,10757761711441,2747526353382,510475202499,71468123207,7689638284,641691060,41555332,2072085,78145,2158,42,1,1,0,0,0,0,0],[20038245742653,26090001235993,15054664855789,5214969512893,1224227490851,207153844000,26135060653,2501832829,182799572,10151897,422007,12737,264,4,1,0,0,0,0,0,0],[9401770090459,11545092241455,6200075324076,1978303544734,423497995649,64629179642,7258427096,608622718,38147483,1766557,58778,1332,19,1,0,0,0,0,0,0,0],[3550680179590,4099475283347,2037276843260,594230348215,114890662328,15622358716,1537826233,110665952,5785925,214519,5357,81,1,0,0,0,0,0,0,0,0],[1088126515392,1177167799240,537685575842,142044764256,24510491728,2924269762,247226563,14848236,621788,17308,289,3,0,0,0,0,0,0,0,0,0],[271478799782,274148371371,114145520233,26999902492,4095498439,420156696,29670564,1428185,44922,835,7,0,0,0,0,0,0,0,0,0,0],[55083866251,51703673475,19423419444,4053975018,529906111,45471583,2576058,93205,1959,19,0,0,0,0,0,0,0,0,0,0,0],[9040257450,7849762507,2626051122,474389316,51995525,3585105,152840,3697,39,0,0,0,0,0,0,0,0,0,0,0,0],[1187577022,948817700,277802186,42296798,3735779,194198,5542,68,0,0,0,0,0,0,0,0,0,0,0,0,0],[122783818,89714004,22441624,2770062,185076,6455,93,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[9735142,6460096,1332238,125288,5639,100,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[568505,339892,54535,3484,80,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[22883,12213,1367,45,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[562,265,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[7,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t0_21 : List (List (List Nat)) := [[[2231901805559,4309334895300,3669113236707,1958335787103,739186474532,210287774575,46851535390,8379798476,1223149259,147280156,14725874,1226437,85083,4902,233,10,1,1,1,1,1,1],[11496090323590,21357854248980,17313555476901,8764445770797,3126443845694,837440462243,174961027744,29211283102,3959527908,440102345,40335748,3053748,190646,9762,406,14,1,1,1,1,1,0],[28132121141397,50225549010035,38666729781061,18509778750342,6218873494265,1562338321420,304728814709,47250119076,5912380968,602399939,50188728,3419393,189728,8499,303,9,1,1,1,1,0,0],[43484375713839,74502644315780,54319235928777,24507662475134,7725589136414,1812338137782,328334130034,47001297023,5391454201,499376514,37441786,2267184,110051,4225,126,3,1,1,1,0,0,0],[47611385921745,78166363553373,53803837829255,22793991027926,6712351640620,1462939554652,244722431142,32117892520,3349427765,279201137,18605530,985597,40997,1311,32,1,1,1,0,0,0,0],[39246945307135,61643218599508,39917375760995,15811746724795,4327962785322,871216657834,133637513980,15946963744,1496779077,110897167,6465215,293486,10170,261,5,1,1,0,0,0,0,0],[25268569449164,37902321285588,22998143574819,8476201318073,2144029593481,395882233384,55224375127,5931880569,494908070,32080971,1602762,60612,1680,33,1,1,0,0,0,0,0,0],[13009208370400,18599449932308,10526750935275,3589516640157,833351837283,139986052682,17581692261,1678953979,122566740,6808950,283398,8571,179,3,1,0,0,0,0,0,0,0],[5438049638535,7394711113666,3883205303077,1216976241777,257222476152,38918855060,4346774901,363262761,22729343,1052006,35016,794,11,1,0,0,0,0,0,0,0,0],[1863305555404,2404028131883,1164130937362,332669568337,63387040331,8532909220,834282894,59770230,3116230,115352,2879,44,1,0,0,0,0,0,0,0,0,0],[525980311919,642101659560,284627975480,73460875960,12465795880,1469866832,123244834,7359003,306895,8517,142,2,0,0,0,0,0,0,0,0,0,0],[122472516419,141013935768,56716383009,13065428069,1944293802,196740626,13754630,657116,20549,380,4,0,0,0,0,0,0,0,0,0,0,0],[23466303694,25387050213,9164390603,1856308917,237399930,20046421,1121906,40203,838,8,0,0,0,0,0,0,0,0,0,0,0,0],[3676591850,3720152916,1188838923,207624106,22196621,1501917,63087,1508,16,0,0,0,0,0,0,0,0,0,0,0,0,0],[465891247,438378947,121809662,17855827,1532952,77948,2185,27,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[46942218,40769287,9611523,1137312,73575,2501,36,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[3664950,2908200,561404,50398,2187,38,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[213047,152209,22739,1382,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[8637,5430,566,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[217,115,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[3,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[2092279336624,3839374752900,3291889385666,1768076743712,670231281945,191131092041,42622218866,7621160460,1110996958,133490241,13308031,1104259,76264,4371,207,8,1,1,1,1,1,1],[10707545634641,18819116667419,15379531716366,7841589473746,2811074927488,755132640814,157959685186,26371218451,3570594228,396074654,36198177,2730662,169734,8646,358,12,1,1,1,1,1,0],[25999715300012,43692345476346,33953976156462,16387974074230,5537370711896,1395873715463,272700475373,42293230320,5287368097,537727716,44681020,3033689,167623,7472,265,8,1,1,1,1,0,0],[39822538265530,63869620640392,47075386834447,21439947952240,6802883660070,1602312638026,290884606743,41663655319,4776162337,441672559,33033924,1993840,96402,3684,109,3,1,1,1,0,0,0],[43141750425080,65906471160857,45939406082905,19672333967746,5836789327951,1278147778817,214365800752,28161157176,2935935910,244411581,16251828,858400,35578,1133,27,1,1,1,0,0,0,0],[35131004961732,51009244970915,33516037636816,13439896898753,3710625203833,751106647956,115585275927,13813095547,1296664222,95981349,5585604,252918,8737,223,4,1,1,0,0,0,0,0],[22304944795687,30709156104740,18950446671252,7082809021100,1809395704475,336273232749,47095174095,5069212317,423214202,27421818,1368221,51640,1428,28,1,1,0,0,0,0,0,0],[11302201550810,14717179029934,8493668492374,2942847366239,691012475775,116961084876,14760996510,1413568428,103330217,5741511,238818,7213,150,2,1,0,0,0,0,0,0,0],[4639878406446,5698257299024,3060669939464,976798061861,209156170189,31927959202,3586956403,300880417,18866846,874138,29102,660,10,1,0,0,0,0,0,0,0,0],[1557566696720,1798507282103,893944227396,260800449730,50436561529,6860079583,675504474,48628752,2543513,94349,2358,36,1,0,0,0,0,0,0,0,0,0],[429586142922,464793826271,212338665850,56107418743,9683990395,1155687449,97735898,5872031,245999,6851,115,1,0,0,0,0,0,0,0,0,0,0],[97433461561,98404064975,40979652092,9695446312,1471025195,150953948,10663334,513456,16157,301,3,0,0,0,0,0,0,0,0,0,0,0],[18121806537,17012193463,6392214092,1334460085,174474615,14975902,848675,30717,646,7,0,0,0,0,0,0,0,0,0,0,0,0],[2745286382,2384161458,797765892,144148386,15803434,1089953,46481,1125,12,0,0,0,0,0,0,0,0,0,0,0,0,0],[334868119,267598001,78367761,11934844,1054396,54827,1566,19,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[32313030,23616100,5909013,729565,48758,1701,25,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[2401797,1594332,328888,30939,1393,25,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[132004,78957,12673,810,19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[5018,2680,301,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[117,56,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t0_22 : List (List (List Nat)) := [[[1702876029047,3412963843042,3045255785085,1709201238137,680611161323,204947609912,48507045641,9253596579,1447176162,187673303,20331132,1847582,141031,9031,484,22,1,1,1,1,1,1,1],[9207372560674,17777781153063,15136889572341,8079286677828,3049669961658,867619147497,193312237286,34577591872,5047460519,607824984,60780924,5062882,351300,20243,963,38,2,1,1,1,1,1,0],[23712571536654,44054704731806,35713176969455,18079073518303,6449325038125,1727557552533,360943025139,60265879570,8169469730,908116296,83238681,6302727,393551,20155,839,28,1,1,1,1,1,0,0],[38684567311787,69066223327161,53172293232616,25454108766619,8552229567194,2148604403874,419094667035,64986498700,8132232755,828641169,69044802,4704665,261084,11697,417,12,1,1,1,1,0,0,0],[44846440485562,76837244909013,56022194604366,25276467065240,7968125611408,1869288983710,338664058061,48482254669,5561652494,515178154,38630068,2339407,113573,4361,130,3,1,1,1,0,0,0,0],[39282029830804,64492321969488,44392255617181,18807094264270,5538412640700,1207115000855,201934561242,26503439277,2764068440,230422158,15356261,813559,33846,1083,26,1,1,1,0,0,0,0,0],[26983994099667,42382871503709,27445581227146,10871690471920,2975838083278,599049479239,91892144941,10965915683,1029309048,76266735,4446632,201873,6997,179,4,1,1,0,0,0,0,0,0],[14891309855511,22336878417910,13553591708779,4995386767090,1263590965959,233319837001,32548344787,3496279152,291714362,18910603,944839,35734,991,19,1,1,0,0,0,0,0,0,0],[6708261135954,9590988811245,5428279253001,1851013330980,429743426840,72189623082,9066970213,865874089,63213044,3511859,146178,4421,92,2,1,0,0,0,0,0,0,0,0],[2492577389691,3389461411328,1779934503540,557828958910,117905640841,17839973260,1992562503,166524855,10419860,482297,16055,364,6,1,0,0,0,0,0,0,0,0,0],[768654376836,991723059172,480238037569,137237459240,26149673565,3520227856,344188916,24659309,1285705,47595,1188,18,1,0,0,0,0,0,0,0,0,0,0],[197252707340,240802504107,106742740989,27549984407,4675101086,551259736,46222796,2760057,115108,3195,54,1,0,0,0,0,0,0,0,0,0,0,0],[42102008642,48476343572,19497531910,4491577470,668409265,67636543,4728734,225917,7065,131,2,0,0,0,0,0,0,0,0,0,0,0,0],[7446395708,8055959665,2908115741,589063570,75335112,6361508,356031,12759,266,3,0,0,0,0,0,0,0,0,0,0,0,0,0],[1083332123,1096176871,350304492,61179228,6540602,442571,18591,445,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[128125949,120560757,33499683,4910686,421595,21438,601,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[12102835,10511399,2478119,293233,18970,645,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[889329,705705,136232,12230,531,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[48826,34883,5212,317,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1876,1179,123,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[45,24,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[1610389734209,3080661528963,2765639863427,1561011284249,624004345330,188315933794,44609146286,8508291950,1329186689,172056649,18592401,1684206,128066,8164,435,20,1,1,1,1,1,1,1],[8658468652239,15889660205146,13625484319205,7319418934420,2775139122735,791577141341,176571193064,31582817331,4605937608,553689913,55231706,4586283,317028,18187,861,34,2,1,1,1,1,1,0],[22148189571152,38929819761014,31818573065681,16226015271827,5817893006475,1563215292306,327087081761,54625070214,7399035239,821143501,75089494,5668457,352645,17982,745,25,1,1,1,1,1,0,0],[35844532819289,60241552291691,46820642945023,22601819426432,7638499428959,1925985704035,376369048659,58390478332,7302652189,743029598,61774587,4197119,232098,10356,368,11,1,1,1,1,0,0,0],[41169218097400,66035211598002,48677951715733,22173512934477,7037050881259,1657858048768,301051684992,43133922926,4946604943,457642055,34246873,2068395,100085,3828,114,3,1,1,1,0,0,0,0],[35676508813191,54506819327861,37998483538380,16274583629540,4829644447683,1057850454266,177467047990,23321240810,2432262806,202571049,13476741,712267,29543,942,23,1,1,1,0,0,0,0,0],[24208138359889,35152659239383,23100468725715,9264834768521,2558444419330,518002537009,79735227828,9531801010,895096998,66284975,3859376,174858,6045,155,3,1,1,0,0,0,0,0,0],[13173596986623,18138845048956,11194910920888,4184857791806,1069290470699,198771859316,27845473629,2998140188,250395163,16230859,810237,30598,847,17,1,1,0,0,0,0,0,0,0],[5840654360601,7606092481002,4390281933806,1521385057916,357309016331,60492127874,7636366200,731506254,53490709,2973382,123736,3740,78,1,1,0,0,0,0,0,0,0,0],[2131301369733,2617695778685,1406224051574,448866847617,96132406943,14678057019,1649434430,138398028,8681220,402374,13402,304,5,1,0,0,0,0,0,0,0,0,0],[643906351978,743580443220,369647965627,107860292849,20863394385,2838349647,279559692,20130915,1053285,39086,977,15,1,0,0,0,0,0,0,0,0,0,0],[161447079087,174695537019,79820518044,21095126822,3641686319,434695349,36771093,2209847,92607,2580,44,1,0,0,0,0,0,0,0,0,0,0,0],[33565726646,33903601381,14121076460,3341529588,507089274,52048078,3677560,177129,5576,104,1,0,0,0,0,0,0,0,0,0,0,0,0],[5762658921,5410434737,2033264198,424549499,55519147,4766498,270180,9782,206,2,0,0,0,0,0,0,0,0,0,0,0,0,0],[810622083,704085754,235635857,42585237,4669713,322139,13741,333,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[92285503,73758961,21604913,3290935,290803,15125,432,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[8348317,6102686,1527285,188609,12608,440,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[584007,387775,80012,7529,339,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[30314,18139,2912,187,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1092,584,66,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[25,12,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t0_23 : List (List (List Nat)) := [[[1296920634766,2695161258048,2514872034673,1480752974595,620359980920,197123624986,49391242943,10010339675,1669867997,232030645,27072683,2665638,222019,15643,931,47,2,1,1,1,1,1,1,1],[7344092847076,14719451339115,13133778099639,7371681926067,2935498459503,883969810114,209225288394,39915213575,6242702127,809623505,87716111,7972027,608609,38978,2086,93,4,1,1,1,1,1,1,0],[19854514841451,38335891540527,32641501643293,17422616878742,6576606339716,1871065360433,416900816716,74573608698,10886410843,1311043926,131111253,10922285,757964,43683,2078,81,3,1,1,1,1,1,0,0],[34088628205702,63332596057549,51341494943978,25990971745122,9271895969292,2483686411463,518937864439,86649056301,11746428076,1305804292,119699657,9064327,566054,28993,1207,41,2,1,1,1,1,0,0,0],[41708883983043,74466401493636,57330360075117,27444984138966,9221291252570,2316743778702,451902920791,70076197234,8769507760,893623483,74464207,5074360,281630,12620,450,13,1,1,1,1,0,0,0,0],[38681882249586,66275799571411,48322295152331,21802643278824,6873147542957,1612442991819,292137689574,41822936393,4797910605,444453745,33328887,2018526,98005,3763,112,3,1,1,1,0,0,0,0,0],[28235222219350,46356286713523,31908893161040,13518582032487,3981080266172,867704870201,145158935355,19052305918,1987052712,165654797,11040516,584956,24338,779,19,1,1,1,0,0,0,0,0,0],[16624773886633,26112173503904,16909418123313,6698195641607,1833478172109,369093418053,56618840534,6756763748,634240139,46995988,2740180,124410,4312,111,2,1,1,0,0,0,0,0,0,0],[8027671181411,12041542027673,7306633454867,2692999043031,681206595765,125785506819,17547535855,1884966883,157278177,10196060,509455,19269,535,11,1,1,0,0,0,0,0,0,0,0],[3214499093778,4595888958162,2601185695077,886997813063,205933542477,34593836395,4345040309,414950204,30294236,1683083,70060,2119,45,1,1,0,0,0,0,0,0,0,0,0],[1074963666111,1461768143332,767634725271,240577590471,50850259228,7694110790,859376143,71822302,4494210,208028,6925,157,3,1,0,0,0,0,0,0,0,0,0,0],[301358127371,388816579495,188284032805,53806265611,10252519133,1380194605,134950042,9668639,504123,18663,466,8,1,0,0,0,0,0,0,0,0,0,0,0],[70890109181,86541845537,38362409558,9901292166,1680216905,198123264,16612751,991999,41372,1149,20,1,0,0,0,0,0,0,0,0,0,0,0,0],[13966991961,16081714670,6468213285,1490068883,221744807,22438660,1568795,74951,2344,44,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[2293829141,2481616388,895841317,181461340,23207197,1959700,109679,3931,82,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[311467683,315162425,100716681,17589847,1880524,127247,5346,128,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[34535000,32496068,9029576,1323644,113639,5779,162,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[3070297,2666591,628666,74390,4813,164,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[213075,169082,32641,2931,128,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[11083,7918,1183,72,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[405,255,27,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[10,5,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[1235812271501,2460864712488,2308617072993,1366160633107,574347244485,182869131818,45856869749,9292747853,1548749324,214861385,25014766,2456233,203899,14310,847,43,2,1,1,1,1,1,1,1],[6963884350881,13322712373964,11961569951325,6752356128312,2699641556816,814869778119,193073717385,36834780250,5756259654,745404273,80585305,7303956,555767,35456,1889,84,4,1,1,1,1,1,1,0],[18715550360471,34348336776333,29456971476268,15825969604997,6001339457988,1712140805453,382000445256,68345572728,9970442449,1199018685,119658340,9941470,687658,39480,1870,73,3,1,1,1,1,1,0,0],[31909160812347,56090622464540,45849502043938,23384288939803,8385871985318,2253638357400,471656966152,78789683247,10675479040,1185198498,108427993,8189454,509803,26016,1078,36,1,1,1,1,1,0,0,0],[38725382496092,65087928916432,50592785203725,24426074155573,8256365927780,2082173325443,406981455795,63156199580,7901094895,804209102,66889445,4546940,251596,11234,399,12,1,1,1,1,0,0,0,0],[35578718409668,57072279245607,42075523853512,19168641425263,6084408517962,1433698225843,260403956441,37319614486,4281101699,396211001,29662018,1792360,86779,3321,99,3,1,1,1,0,0,0,0,0],[25691456819519,39254489694675,27368617124364,11723477212626,3479626282576,762296653117,127912358681,16813426918,1754051369,146136006,9726082,514281,21343,681,17,1,1,1,0,0,0,0,0,0],[14941759416820,21698542764530,14260726238442,5720299099788,1579893465597,319937649813,49258076056,5889926189,553259724,40984313,2387189,108206,3743,96,2,1,1,0,0,0,0,0,0,0],[7114445842241,9796663391554,6046972514986,2260780680573,577755299259,107419713279,15051367526,1620983768,135417078,8780679,438490,16567,459,9,1,1,0,0,0,0,0,0,0,0],[2803748416388,3651496161526,2107904130781,730563797262,171606289099,29058156146,3668990830,351544996,25713351,1429769,59521,1800,38,1,1,0,0,0,0,0,0,0,0,0],[920791662320,1131012780675,607648830898,193988740692,41552655813,6345657516,713234303,59858759,3755717,174130,5802,132,2,1,0,0,0,0,0,0,0,0,0,0],[252897554104,292066894537,145208979738,42376795508,8198253613,1115528256,109894727,7915243,414246,15377,385,6,1,0,0,0,0,0,0,0,0,0,0,0],[58124884839,62899566862,28743039403,7597356599,1311755476,156607675,13250154,796477,33386,931,16,1,0,0,0,0,0,0,0,0,0,0,0,0],[11154856614,11268094030,4693826307,1110882358,168607780,17309131,1223251,58931,1856,35,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1778292618,1669758933,627586024,131060931,17141902,1471950,83452,3022,64,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[233469988,202808766,67883599,12270172,1345720,92851,3962,96,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[24917888,19918287,5835230,888989,78569,4088,117,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[2121485,1551092,388251,47955,3207,112,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[140161,93087,19211,1808,82,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[6893,4126,663,43,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[236,127,15,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[5,3,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def t0 : List (List (List (List Nat))) := [t0_0, t0_1, t0_2, t0_3, t0_4, t0_5, t0_6, t0_7, t0_8, t0_9, t0_10, t0_11, t0_12, t0_13, t0_14, t0_15, t0_16, t0_17, t0_18, t0_19, t0_20, t0_21, t0_22, t0_23]
def wM : List (List Nat) := [[0,3,6],[0,3,6],[0,3,6],[0,3,6],[0,4,5],[0,4,5],[0,4,5],[0,4,5],[0,5,4],[0,5,4],[0,5,4],[0,5,4],[0,6,3],[0,6,3],[0,6,3],[0,6,3],[0,6,3],[0,7,2],[0,7,2],[0,7,2],[0,7,2],[0,7,2],[0,7,2],[0,8,1],[0,8,1],[0,8,1],[0,8,1],[0,8,1],[0,8,1],[0,8,1],[0,8,1],[1,2,6],[1,2,6],[1,2,6],[1,2,6],[1,2,6],[1,2,6],[1,2,6],[1,3,5],[1,3,5],[1,3,5],[1,3,5],[1,3,5],[1,4,4],[1,4,4],[1,4,4],[1,4,4],[1,4,4],[1,5,3],[1,5,3],[1,5,3],[1,5,3],[1,5,3],[1,6,2],[1,6,2],[1,6,2],[1,6,2],[1,6,2],[1,6,2],[1,7,1],[1,7,1],[1,7,1],[1,7,1],[1,7,1],[1,7,1],[1,7,1],[1,8,0],[1,8,0],[1,8,0],[1,8,0],[1,8,0],[1,8,0],[1,8,0],[1,8,0],[1,8,0],[2,1,6],[2,1,6],[2,1,6],[2,1,6],[2,1,6],[2,1,6],[2,1,6],[2,2,5],[2,2,5],[2,2,5],[2,2,5],[2,2,5],[2,2,5],[2,3,4],[2,3,4],[2,3,4],[2,3,4],[2,3,4],[2,4,3],[2,4,3],[2,4,3],[2,4,3],[2,4,3],[2,5,2],[2,5,2],[2,5,2],[2,5,2],[2,5,2],[2,6,1],[2,6,1],[2,6,1],[2,6,1],[2,6,1],[2,7,0],[2,7,0],[2,7,0],[2,7,0],[2,7,0],[2,7,0],[2,7,0],[3,0,6],[3,0,6],[3,0,6],[3,0,6],[3,0,6],[3,0,6],[3,0,6],[3,1,5],[3,1,5],[3,1,5],[3,1,5],[3,1,5],[3,1,5],[3,2,4],[3,2,4],[3,2,4],[3,2,4],[3,2,4],[3,3,3],[3,3,3],[3,3,3],[3,3,3],[3,4,2],[3,4,2],[3,4,2],[3,4,2],[3,5,1],[3,5,1],[3,5,1],[3,5,1],[3,5,1],[3,6,0],[3,6,0],[3,6,0],[3,6,0],[3,6,0],[4,0,5],[4,0,5],[4,0,5],[4,0,5],[4,0,5],[4,0,5],[4,1,4],[4,1,4],[4,1,4],[4,1,4],[4,1,4],[4,2,3],[4,2,3],[4,2,3],[4,2,3],[4,3,2],[4,3,2],[4,3,2],[4,3,2],[4,4,1],[4,4,1],[4,4,1],[4,4,1],[4,5,0],[4,5,0],[4,5,0],[4,5,0],[4,5,0],[5,0,4],[5,0,4],[5,0,4],[5,0,4],[5,0,4],[5,1,3],[5,1,3],[5,1,3],[5,1,3],[5,1,3],[5,2,2],[5,2,2],[5,2,2],[5,2,2],[5,2,2],[5,3,1],[5,3,1],[5,3,1],[5,3,1],[5,4,0],[5,4,0],[5,4,0],[5,4,0],[5,4,0],[6,0,3],[6,0,3],[6,0,3],[6,0,3],[6,0,3],[6,1,2],[6,1,2],[6,1,2],[6,1,2],[6,1,2],[6,2,1],[6,2,1],[6,2,1],[6,2,1],[6,2,1],[6,3,0],[6,3,0],[6,3,0],[6,3,0],[6,3,0],[7,0,2],[7,0,2],[7,0,2],[7,0,2],[7,0,2],[7,0,2],[7,1,1],[7,1,1],[7,1,1],[7,1,1],[7,1,1],[7,1,1],[7,2,0],[7,2,0],[7,2,0],[7,2,0],[7,2,0],[7,2,0],[8,0,1],[8,0,1],[8,0,1],[8,0,1],[8,0,1],[8,0,1],[8,0,1],[8,1,0],[8,1,0],[8,1,0],[8,1,0],[8,1,0],[8,1,0],[8,1,0]]
def w1 : List (List Nat) := [[0,0,5,4],[0,0,6,3],[0,0,6,3],[0,0,7,2],[0,0,7,2],[0,0,7,2],[0,1,4,4],[0,1,5,3],[0,1,6,2],[0,1,6,2],[0,1,7,1],[0,1,7,1],[0,1,7,1],[0,2,3,4],[0,2,4,3],[0,2,5,2],[0,2,6,1],[0,2,6,1],[0,2,7,0],[0,2,7,0],[0,2,7,0],[0,3,2,4],[0,3,3,3],[0,3,4,2],[0,3,5,1],[0,3,6,0],[0,3,6,0],[0,4,1,4],[0,4,1,4],[0,4,2,3],[0,4,3,2],[0,4,4,1],[0,4,4,1],[0,4,5,0],[0,4,5,0],[0,5,0,4],[0,5,0,4],[0,5,1,3],[0,5,1,3],[0,5,2,2],[0,5,3,1],[0,5,3,1],[0,5,4,0],[0,5,4,0],[0,6,0,3],[0,6,0,3],[0,6,1,2],[0,6,1,2],[0,6,2,1],[0,6,2,1],[0,6,3,0],[0,6,3,0],[0,7,0,2],[0,7,0,2],[0,7,0,2],[0,7,1,1],[0,7,1,1],[0,7,1,1],[0,7,2,0],[0,7,2,0],[0,7,2,0],[1,0,4,4],[1,0,4,4],[1,0,5,3],[1,0,5,3],[1,0,6,2],[1,0,6,2],[1,0,7,1],[1,0,7,1],[1,0,7,1],[1,1,3,4],[1,1,3,4],[1,1,4,3],[1,1,5,2],[1,1,5,2],[1,1,6,1],[1,1,6,1],[1,1,7,0],[1,1,7,0],[1,1,7,0],[1,2,2,4],[1,2,3,3],[1,2,4,2],[1,2,5,1],[1,2,6,0],[1,2,6,0],[1,3,1,4],[1,3,1,4],[1,3,2,3],[1,3,3,2],[1,3,4,1],[1,3,5,0],[1,3,5,0],[1,4,0,4],[1,4,0,4],[1,4,1,3],[1,4,2,2],[1,4,3,1],[1,4,4,0],[1,4,4,0],[1,5,0,3],[1,5,0,3],[1,5,1,2],[1,5,2,1],[1,5,3,0],[1,5,3,0],[1,6,0,2],[1,6,0,2],[1,6,1,1],[1,6,1,1],[1,6,2,0],[1,6,2,0],[1,7,0,1],[1,7,0,1],[1,7,1,0],[1,7,1,0],[2,0,3,4],[2,0,3,4],[2,0,4,3],[2,0,4,3],[2,0,5,2],[2,0,5,2],[2,0,6,1],[2,0,6,1],[2,0,7,0],[2,0,7,0],[2,0,7,0],[2,1,2,4],[2,1,2,4],[2,1,3,3],[2,1,4,2],[2,1,5,1],[2,1,6,0],[2,1,6,0],[2,2,1,4],[2,2,1,4],[2,2,2,3],[2,2,3,2],[2,2,4,1],[2,2,5,0],[2,2,5,0],[2,3,0,4],[2,3,0,4],[2,3,1,3],[2,3,2,2],[2,3,3,1],[2,3,4,0],[2,4,0,3],[2,4,0,3],[2,4,1,2],[2,4,2,1],[2,4,3,0],[2,5,0,2],[2,5,0,2],[2,5,1,1],[2,5,2,0],[2,6,0,1],[2,6,0,1],[2,6,1,0],[2,6,1,0],[2,7,0,0],[2,7,0,0],[3,0,2,4],[3,0,2,4],[3,0,3,3],[3,0,4,2],[3,0,5,1],[3,0,5,1],[3,0,6,0],[3,0,6,0],[3,1,1,4],[3,1,1,4],[3,1,2,3],[3,1,3,2],[3,1,4,1],[3,1,5,0],[3,1,5,0],[3,2,0,4],[3,2,0,4],[3,2,1,3],[3,2,2,2],[3,2,3,1],[3,2,4,0],[3,3,0,3],[3,3,0,3],[3,3,1,2],[3,3,2,1],[3,3,3,0],[3,4,0,2],[3,4,1,1],[3,4,2,0],[3,5,0,1],[3,5,0,1],[3,5,1,0],[3,6,0,0],[4,0,1,4],[4,0,1,4],[4,0,2,3],[4,0,3,2],[4,0,4,1],[4,0,5,0],[4,0,5,0],[4,1,0,4],[4,1,0,4],[4,1,1,3],[4,1,2,2],[4,1,3,1],[4,1,4,0],[4,2,0,3],[4,2,0,3],[4,2,1,2],[4,2,2,1],[4,2,3,0],[4,3,0,2],[4,3,1,1],[4,3,2,0],[4,4,0,1],[4,4,1,0],[4,5,0,0],[5,0,0,4],[5,0,0,4],[5,0,1,3],[5,0,1,3],[5,0,2,2],[5,0,3,1],[5,0,4,0],[5,0,4,0],[5,1,0,3],[5,1,0,3],[5,1,1,2],[5,1,2,1],[5,1,3,0],[5,2,0,2],[5,2,0,2],[5,2,1,1],[5,2,2,0],[5,3,0,1],[5,3,1,0],[5,4,0,0],[6,0,0,3],[6,0,0,3],[6,0,1,2],[6,0,1,2],[6,0,2,1],[6,0,2,1],[6,0,3,0],[6,0,3,0],[6,1,0,2],[6,1,0,2],[6,1,1,1],[6,1,2,0],[6,2,0,1],[6,2,0,1],[6,2,1,0],[6,3,0,0]]
def w0 : List (List Nat) := [[0,0,0,8],[0,0,0,8],[0,0,0,8],[0,0,0,8],[0,0,0,8],[0,0,0,8],[0,0,0,8],[0,0,0,8],[0,0,0,8],[0,0,0,8],[0,0,0,8],[0,0,0,8],[0,0,1,7],[0,0,1,7],[0,0,1,7],[0,0,1,7],[0,0,1,7],[0,0,2,6],[0,0,2,6],[0,0,2,6],[0,0,3,5],[0,0,3,5],[0,0,4,4],[0,0,4,4],[0,0,5,3],[0,0,5,3],[0,0,6,2],[0,0,6,2],[0,0,6,2],[0,0,7,1],[0,0,7,1],[0,0,7,1],[0,0,7,1],[0,0,7,1],[0,0,8,0],[0,0,8,0],[0,0,8,0],[0,0,8,0],[0,0,8,0],[0,0,8,0],[0,0,8,0],[0,0,8,0],[0,1,0,7],[0,1,0,7],[0,1,0,7],[0,1,0,7],[0,1,0,7],[0,1,1,6],[0,1,1,6],[0,1,1,6],[0,1,2,5],[0,1,2,5],[0,1,3,4],[0,1,3,4],[0,1,4,3],[0,1,4,3],[0,1,5,2],[0,1,5,2],[0,1,6,1],[0,1,6,1],[0,1,6,1],[0,1,7,0],[0,1,7,0],[0,1,7,0],[0,1,7,0],[0,2,0,6],[0,2,0,6],[0,2,0,6],[0,2,1,5],[0,2,1,5],[0,2,2,4],[0,2,2,4],[0,2,3,3],[0,2,4,2],[0,2,5,1],[0,2,5,1],[0,2,6,0],[0,2,6,0],[0,2,6,0],[0,3,0,5],[0,3,0,5],[0,3,1,4],[0,3,1,4],[0,3,2,3],[0,3,3,2],[0,3,4,1],[0,3,5,0],[0,3,5,0],[0,4,0,4],[0,4,0,4],[0,4,1,3],[0,4,1,3],[0,4,2,2],[0,4,3,1],[0,4,3,1],[0,4,4,0],[0,4,4,0],[0,5,0,3],[0,5,0,3],[0,5,1,2],[0,5,1,2],[0,5,2,1],[0,5,3,0],[0,5,3,0],[0,5,3,0],[0,6,0,2],[0,6,0,2],[0,6,0,2],[0,6,1,1],[0,6,1,1],[0,6,1,1],[0,6,2,0],[0,6,2,0],[0,6,2,0],[1,0,0,7],[1,0,0,7],[1,0,0,7],[1,0,0,7],[1,0,0,7],[1,0,1,6],[1,0,1,6],[1,0,2,5],[1,0,2,5],[1,0,3,4],[1,0,4,3],[1,0,5,2],[1,0,5,2],[1,0,6,1],[1,0,6,1],[1,0,7,0],[1,0,7,0],[1,0,7,0],[1,0,7,0],[1,0,7,0],[1,1,0,6],[1,1,0,6],[1,1,0,6],[1,1,1,5],[1,1,2,4],[1,1,3,3],[1,1,4,2],[1,1,5,1],[1,1,6,0],[1,1,6,0],[1,2,0,5],[1,2,0,5],[1,2,1,4],[1,2,2,3],[1,2,3,2],[1,2,4,1],[1,2,5,0],[1,3,0,4],[1,3,1,3],[1,3,2,2],[1,3,3,1],[1,3,4,0],[1,4,0,3],[1,4,1,2],[1,4,2,1],[1,4,3,0],[1,5,0,2],[1,5,1,1],[1,5,2,0],[1,6,0,1],[1,6,0,1],[1,6,1,0],[1,6,1,0],[1,6,1,0],[2,0,0,6],[2,0,0,6],[2,0,0,6],[2,0,1,5],[2,0,2,4],[2,0,3,3],[2,0,4,2],[2,0,5,1],[2,0,5,1],[2,0,6,0],[2,0,6,0],[2,1,0,5],[2,1,0,5],[2,1,1,4],[2,1,2,3],[2,1,3,2],[2,1,4,1],[2,1,5,0],[2,2,0,4],[2,2,4,0],[2,3,0,3],[2,3,1,2],[2,3,2,1],[2,3,3,0],[2,4,0,2],[2,4,1,1],[2,4,2,0],[2,5,0,1],[2,5,1,0],[2,5,1,0],[2,6,0,0],[2,6,0,0],[3,0,0,5],[3,0,0,5],[3,0,1,4],[3,0,2,3],[3,0,3,2],[3,0,4,1],[3,0,5,0],[3,0,5,0],[3,1,0,4],[3,1,1,3],[3,1,2,2],[3,1,3,1],[3,1,4,0],[3,2,0,3],[3,2,1,2],[3,2,2,1],[3,2,3,0],[3,3,0,2],[3,3,1,1],[3,3,2,0],[3,4,0,1],[3,4,1,0],[3,5,0,0],[3,5,0,0],[4,0,0,4],[4,0,0,4],[4,0,1,3],[4,0,2,2],[4,0,3,1],[4,0,4,0],[4,0,4,0],[4,1,0,3],[4,1,1,2],[4,1,2,1],[4,1,3,0],[4,2,0,2],[4,2,1,1],[4,2,2,0],[4,3,0,1],[4,3,1,0],[4,4,0,0],[4,4,0,0],[5,0,0,3],[5,0,0,3],[5,0,1,2],[5,0,2,1],[5,0,3,0],[5,0,3,0],[5,1,0,2],[5,1,1,1],[5,1,2,0],[5,2,0,1],[5,2,1,0],[5,3,0,0],[5,3,0,0]]
def wL : List (List Nat) := [[0,0,19],[0,0,19],[0,0,19],[0,0,19],[0,0,19],[0,1,18],[0,1,18],[0,1,18],[0,1,18],[0,2,17],[0,2,17],[0,2,17],[0,2,17],[0,3,16],[0,3,16],[0,3,16],[0,4,15],[0,4,15],[0,4,15],[0,5,14],[0,5,14],[0,6,13],[0,6,13],[0,7,12],[0,7,12],[0,8,11],[0,8,11],[0,9,10],[0,10,9],[0,11,8],[1,0,18],[1,0,18],[1,0,18],[1,0,18],[1,1,17],[1,1,17],[1,1,17],[1,1,17],[1,2,16],[1,2,16],[1,2,16],[1,2,16],[1,3,15],[1,3,15],[1,3,15],[1,4,14],[1,4,14],[1,4,14],[1,5,13],[1,5,13],[1,5,13],[1,6,12],[1,6,12],[1,7,11],[1,7,11],[1,8,10],[1,8,10],[1,9,9],[1,9,9],[1,10,8],[1,11,7],[1,12,6],[2,0,17],[2,0,17],[2,0,17],[2,0,17],[2,1,16],[2,1,16],[2,1,16],[2,2,15],[2,2,15],[2,2,15],[2,3,14],[2,3,14],[2,3,14],[2,4,13],[2,4,13],[2,4,13],[2,5,12],[2,5,12],[2,5,12],[2,6,11],[2,6,11],[2,7,10],[2,7,10],[2,8,9],[2,8,9],[2,9,8],[2,9,8],[2,10,7],[2,10,7],[2,11,6],[2,11,6],[2,12,5],[3,0,16],[3,0,16],[3,0,16],[3,1,15],[3,1,15],[3,1,15],[3,2,14],[3,2,14],[3,2,14],[3,3,13],[3,3,13],[3,3,13],[3,4,12],[3,4,12],[3,4,12],[3,5,11],[3,5,11],[3,6,10],[3,6,10],[3,7,9],[3,7,9],[3,8,8],[3,8,8],[3,9,7],[3,9,7],[3,10,6],[3,10,6],[3,11,5],[3,11,5],[3,12,4],[3,12,4],[4,0,15],[4,0,15],[4,1,14],[4,1,14],[4,2,13],[4,2,13],[4,3,12],[4,3,12],[4,4,11],[4,4,11],[4,5,10],[4,5,10],[4,6,9],[4,6,9],[4,7,8],[4,7,8],[4,8,7],[4,8,7],[4,9,6],[4,9,6],[4,10,5],[4,10,5],[4,11,4],[4,11,4],[4,12,3],[4,12,3],[5,0,14],[5,1,13],[5,1,13],[5,2,12],[5,2,12],[5,3,11],[5,3,11],[5,4,10],[5,4,10],[5,5,9],[5,5,9],[5,6,8],[5,6,8],[5,7,7],[5,7,7],[5,8,6],[5,8,6],[5,9,5],[5,9,5],[5,10,4],[5,10,4],[5,11,3],[5,11,3],[5,12,2],[5,12,2],[6,1,12],[6,2,11],[6,3,10],[6,3,10],[6,4,9],[6,4,9],[6,5,8],[6,5,8],[6,6,7],[6,6,7],[6,7,6],[6,7,6],[6,8,5],[6,8,5],[6,9,4],[6,9,4],[6,10,3],[6,10,3],[6,11,2],[6,11,2],[6,11,2],[6,12,1],[6,12,1],[6,12,1],[7,2,10],[7,3,9],[7,4,8],[7,5,7],[7,5,7],[7,6,6],[7,6,6],[7,7,5],[7,7,5],[7,8,4],[7,8,4],[7,9,3],[7,9,3],[7,9,3],[7,10,2],[7,10,2],[7,10,2],[7,11,1],[7,11,1],[7,11,1],[7,12,0],[7,12,0],[8,3,8],[8,4,7],[8,5,6],[8,6,5],[8,6,5],[8,7,4],[8,7,4],[8,8,3],[8,8,3],[8,9,2],[8,9,2],[8,9,2],[8,10,1],[8,10,1],[8,10,1],[8,11,0],[8,11,0],[8,11,0],[9,4,6],[9,5,5],[9,6,4],[9,6,4],[9,7,3],[9,7,3],[9,8,2],[9,8,2],[9,8,2],[9,9,1],[9,9,1],[9,9,1],[9,10,0],[9,10,0],[9,10,0]]
def hM : List (List (List Nat)) := [[[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785],[255,0,1785]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[31,0,93],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[75,0,225],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[115,0,345],[151,0,453],[151,0,453],[151,0,453],[151,0,453],[151,0,453],[151,0,453],[151,0,453],[151,0,453],[151,0,453],[151,0,453],[151,0,453],[151,0,453],[151,0,453],[151,0,453],[151,0,453],[151,0,453],[151,0,453],[151,0,453],[151,0,453],[151,0,453],[151,0,453],[151,0,453],[151,0,453],[151,0,453],[151,0,453],[151,0,453],[151,0,453],[151,0,453],[179,0,537],[179,0,537],[179,0,537],[179,0,537],[179,0,537],[179,0,537],[179,0,537],[179,0,537],[179,0,537],[179,0,537],[179,0,537],[179,0,537],[179,0,537],[179,0,537],[179,0,537],[179,0,537],[179,0,537],[179,0,537],[179,0,537],[179,0,537],[179,0,537],[179,0,537],[179,0,537],[179,0,537],[203,0,609],[203,0,609],[203,0,609],[203,0,609],[203,0,609],[203,0,609],[203,0,609],[203,0,609],[203,0,609],[203,0,609],[203,0,609],[203,0,609],[203,0,609],[203,0,609],[203,0,609],[203,0,609],[203,0,609],[203,0,609],[203,0,609],[203,0,609],[223,0,669],[223,0,669],[223,0,669],[223,0,669],[223,0,669],[223,0,669],[223,0,669],[223,0,669],[223,0,669],[223,0,669],[223,0,669],[223,0,669],[223,0,669],[223,0,669],[223,0,669],[223,0,669],[223,0,669],[223,0,669],[241,0,723],[241,0,723],[241,0,723],[241,0,723],[241,0,723],[241,0,723],[241,0,723],[241,0,723],[241,0,723],[241,0,723],[241,0,723],[241,0,723],[241,0,723],[241,0,723]],[[115,0,1135],[115,0,1135],[115,0,1135],[115,0,1135],[146,0,1166],[146,0,1166],[146,0,1166],[146,0,1166],[173,0,1193],[173,0,1193],[173,0,1193],[173,0,1193],[197,0,1217],[197,0,1217],[197,0,1217],[197,0,1217],[197,0,1217],[218,0,1238],[218,0,1238],[218,0,1238],[218,0,1238],[218,0,1238],[218,0,1238],[238,0,1258],[238,0,1258],[238,0,1258],[238,0,1258],[238,0,1258],[238,0,1258],[238,0,1258],[238,0,1258],[77,0,1097],[77,0,1097],[77,0,1097],[77,0,1097],[77,0,1097],[77,0,1097],[77,0,1097],[115,0,1135],[115,0,1135],[115,0,1135],[115,0,1135],[115,0,1135],[146,0,1166],[146,0,1166],[146,0,1166],[146,0,1166],[146,0,1166],[173,0,1193],[173,0,1193],[173,0,1193],[173,0,1193],[173,0,1193],[197,0,1217],[197,0,1217],[197,0,1217],[197,0,1217],[197,0,1217],[197,0,1217],[218,0,1238],[218,0,1238],[218,0,1238],[218,0,1238],[218,0,1238],[218,0,1238],[218,0,1238],[238,0,1258],[238,0,1258],[238,0,1258],[238,0,1258],[238,0,1258],[238,0,1258],[238,0,1258],[238,0,1258],[238,0,1258],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[77,0,1097],[77,0,1097],[77,0,1097],[77,0,1097],[77,0,1097],[77,0,1097],[115,0,1135],[115,0,1135],[115,0,1135],[115,0,1135],[115,0,1135],[146,0,1166],[146,0,1166],[146,0,1166],[146,0,1166],[146,0,1166],[173,0,1193],[173,0,1193],[173,0,1193],[173,0,1193],[173,0,1193],[197,0,1217],[197,0,1217],[197,0,1217],[197,0,1217],[197,0,1217],[218,0,1238],[218,0,1238],[218,0,1238],[218,0,1238],[218,0,1238],[218,0,1238],[218,0,1238],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[77,0,1097],[77,0,1097],[77,0,1097],[77,0,1097],[77,0,1097],[115,0,1135],[115,0,1135],[115,0,1135],[115,0,1135],[146,0,1166],[146,0,1166],[146,0,1166],[146,0,1166],[173,0,1193],[173,0,1193],[173,0,1193],[173,0,1193],[173,0,1193],[197,0,1217],[197,0,1217],[197,0,1217],[197,0,1217],[197,0,1217],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[77,0,1097],[77,0,1097],[77,0,1097],[77,0,1097],[115,0,1135],[115,0,1135],[115,0,1135],[115,0,1135],[146,0,1166],[146,0,1166],[146,0,1166],[146,0,1166],[173,0,1193],[173,0,1193],[173,0,1193],[173,0,1193],[173,0,1193],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[77,0,1097],[77,0,1097],[77,0,1097],[77,0,1097],[77,0,1097],[115,0,1135],[115,0,1135],[115,0,1135],[115,0,1135],[146,0,1166],[146,0,1166],[146,0,1166],[146,0,1166],[146,0,1166],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[77,0,1097],[77,0,1097],[77,0,1097],[77,0,1097],[77,0,1097],[115,0,1135],[115,0,1135],[115,0,1135],[115,0,1135],[115,0,1135],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[77,0,1097],[77,0,1097],[77,0,1097],[77,0,1097],[77,0,1097],[77,0,1097],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056],[36,0,1056]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[4,0,4],[4,0,4],[4,0,4],[4,0,4],[4,0,4],[8,0,8],[8,0,8],[8,0,8],[8,0,8],[8,0,8],[12,0,12],[12,0,12],[12,0,12],[12,0,12],[12,0,12],[12,0,12],[17,0,17],[17,0,17],[17,0,17],[17,0,17],[17,0,17],[17,0,17],[17,0,17],[23,0,23],[23,0,23],[23,0,23],[23,0,23],[23,0,23],[23,0,23],[23,0,23],[23,0,23],[23,0,23],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[7,0,7],[7,0,7],[7,0,7],[7,0,7],[7,0,7],[16,0,16],[16,0,16],[16,0,16],[16,0,16],[16,0,16],[25,0,25],[25,0,25],[25,0,25],[25,0,25],[25,0,25],[34,0,34],[34,0,34],[34,0,34],[34,0,34],[34,0,34],[45,0,45],[45,0,45],[45,0,45],[45,0,45],[45,0,45],[45,0,45],[45,0,45],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[7,0,7],[7,0,7],[7,0,7],[7,0,7],[7,0,7],[20,0,20],[20,0,20],[20,0,20],[20,0,20],[34,0,34],[34,0,34],[34,0,34],[34,0,34],[48,0,48],[48,0,48],[48,0,48],[48,0,48],[48,0,48],[62,0,62],[62,0,62],[62,0,62],[62,0,62],[62,0,62],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[7,0,7],[7,0,7],[7,0,7],[7,0,7],[7,0,7],[20,0,20],[20,0,20],[20,0,20],[20,0,20],[38,0,38],[38,0,38],[38,0,38],[38,0,38],[56,0,56],[56,0,56],[56,0,56],[56,0,56],[74,0,74],[74,0,74],[74,0,74],[74,0,74],[74,0,74],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[13,0,13],[13,0,13],[13,0,13],[13,0,13],[13,0,13],[31,0,31],[31,0,31],[31,0,31],[31,0,31],[31,0,31],[53,0,53],[53,0,53],[53,0,53],[53,0,53],[75,0,75],[75,0,75],[75,0,75],[75,0,75],[75,0,75],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[18,0,18],[18,0,18],[18,0,18],[18,0,18],[18,0,18],[41,0,41],[41,0,41],[41,0,41],[41,0,41],[41,0,41],[68,0,68],[68,0,68],[68,0,68],[68,0,68],[68,0,68],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[23,0,23],[23,0,23],[23,0,23],[23,0,23],[23,0,23],[23,0,23],[51,0,51],[51,0,51],[51,0,51],[51,0,51],[51,0,51],[51,0,51],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[29,0,29],[29,0,29],[29,0,29],[29,0,29],[29,0,29],[29,0,29],[29,0,29]],[[230,0,1530],[230,0,1530],[230,0,1530],[230,0,1530],[203,0,1530],[203,0,1530],[203,0,1530],[203,0,1530],[174,0,1530],[174,0,1530],[174,0,1530],[174,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[100,0,1530],[100,0,1530],[100,0,1530],[100,0,1530],[100,0,1530],[100,0,1530],[49,0,1530],[49,0,1530],[49,0,1530],[49,0,1530],[49,0,1530],[49,0,1530],[49,0,1530],[49,0,1530],[230,0,1530],[230,0,1530],[230,0,1530],[230,0,1530],[230,0,1530],[230,0,1530],[230,0,1530],[203,0,1530],[203,0,1530],[203,0,1530],[203,0,1530],[203,0,1530],[174,0,1530],[174,0,1530],[174,0,1530],[174,0,1530],[174,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[100,0,1530],[100,0,1530],[100,0,1530],[100,0,1530],[100,0,1530],[100,0,1530],[49,0,1530],[49,0,1530],[49,0,1530],[49,0,1530],[49,0,1530],[49,0,1530],[49,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[230,0,1530],[230,0,1530],[230,0,1530],[230,0,1530],[230,0,1530],[230,0,1530],[230,0,1530],[203,0,1530],[203,0,1530],[203,0,1530],[203,0,1530],[203,0,1530],[203,0,1530],[174,0,1530],[174,0,1530],[174,0,1530],[174,0,1530],[174,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[100,0,1530],[100,0,1530],[100,0,1530],[100,0,1530],[100,0,1530],[49,0,1530],[49,0,1530],[49,0,1530],[49,0,1530],[49,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[230,0,1530],[230,0,1530],[230,0,1530],[230,0,1530],[230,0,1530],[230,0,1530],[230,0,1530],[203,0,1530],[203,0,1530],[203,0,1530],[203,0,1530],[203,0,1530],[203,0,1530],[174,0,1530],[174,0,1530],[174,0,1530],[174,0,1530],[174,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[100,0,1530],[100,0,1530],[100,0,1530],[100,0,1530],[49,0,1530],[49,0,1530],[49,0,1530],[49,0,1530],[49,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[203,0,1530],[203,0,1530],[203,0,1530],[203,0,1530],[203,0,1530],[203,0,1530],[174,0,1530],[174,0,1530],[174,0,1530],[174,0,1530],[174,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[100,0,1530],[100,0,1530],[100,0,1530],[100,0,1530],[49,0,1530],[49,0,1530],[49,0,1530],[49,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[174,0,1530],[174,0,1530],[174,0,1530],[174,0,1530],[174,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[100,0,1530],[100,0,1530],[100,0,1530],[100,0,1530],[100,0,1530],[49,0,1530],[49,0,1530],[49,0,1530],[49,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[141,0,1530],[100,0,1530],[100,0,1530],[100,0,1530],[100,0,1530],[100,0,1530],[49,0,1530],[49,0,1530],[49,0,1530],[49,0,1530],[49,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[100,0,1530],[100,0,1530],[100,0,1530],[100,0,1530],[100,0,1530],[100,0,1530],[49,0,1530],[49,0,1530],[49,0,1530],[49,0,1530],[49,0,1530],[49,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[49,0,1530],[49,0,1530],[49,0,1530],[49,0,1530],[49,0,1530],[49,0,1530],[49,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530],[0,0,1530]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[27,0,62],[27,0,62],[27,0,62],[27,0,62],[27,0,62],[27,0,62],[27,0,62],[23,0,62],[23,0,62],[23,0,62],[23,0,62],[23,0,62],[19,0,62],[19,0,62],[19,0,62],[19,0,62],[19,0,62],[14,0,62],[14,0,62],[14,0,62],[14,0,62],[14,0,62],[8,0,62],[8,0,62],[8,0,62],[8,0,62],[8,0,62],[8,0,62],[0,0,62],[0,0,62],[0,0,62],[0,0,62],[0,0,62],[0,0,62],[0,0,62],[0,0,62],[0,0,62],[0,0,62],[0,0,62],[0,0,62],[0,0,62],[0,0,62],[0,0,62],[0,0,62],[64,0,150],[64,0,150],[64,0,150],[64,0,150],[64,0,150],[64,0,150],[64,0,150],[55,0,150],[55,0,150],[55,0,150],[55,0,150],[55,0,150],[55,0,150],[46,0,150],[46,0,150],[46,0,150],[46,0,150],[46,0,150],[36,0,150],[36,0,150],[36,0,150],[36,0,150],[36,0,150],[24,0,150],[24,0,150],[24,0,150],[24,0,150],[24,0,150],[9,0,150],[9,0,150],[9,0,150],[9,0,150],[9,0,150],[0,0,150],[0,0,150],[0,0,150],[0,0,150],[0,0,150],[0,0,150],[0,0,150],[97,0,230],[97,0,230],[97,0,230],[97,0,230],[97,0,230],[97,0,230],[97,0,230],[82,0,230],[82,0,230],[82,0,230],[82,0,230],[82,0,230],[82,0,230],[68,0,230],[68,0,230],[68,0,230],[68,0,230],[68,0,230],[53,0,230],[53,0,230],[53,0,230],[53,0,230],[36,0,230],[36,0,230],[36,0,230],[36,0,230],[16,0,230],[16,0,230],[16,0,230],[16,0,230],[16,0,230],[0,0,230],[0,0,230],[0,0,230],[0,0,230],[0,0,230],[105,0,302],[105,0,302],[105,0,302],[105,0,302],[105,0,302],[105,0,302],[86,0,302],[86,0,302],[86,0,302],[86,0,302],[86,0,302],[67,0,302],[67,0,302],[67,0,302],[67,0,302],[46,0,302],[46,0,302],[46,0,302],[46,0,302],[21,0,302],[21,0,302],[21,0,302],[21,0,302],[0,0,302],[0,0,302],[0,0,302],[0,0,302],[0,0,302],[103,0,358],[103,0,358],[103,0,358],[103,0,358],[103,0,358],[80,0,358],[80,0,358],[80,0,358],[80,0,358],[80,0,358],[55,0,358],[55,0,358],[55,0,358],[55,0,358],[55,0,358],[26,0,358],[26,0,358],[26,0,358],[26,0,358],[0,0,358],[0,0,358],[0,0,358],[0,0,358],[0,0,358],[94,0,406],[94,0,406],[94,0,406],[94,0,406],[94,0,406],[64,0,406],[64,0,406],[64,0,406],[64,0,406],[64,0,406],[31,0,406],[31,0,406],[31,0,406],[31,0,406],[31,0,406],[0,0,406],[0,0,406],[0,0,406],[0,0,406],[0,0,406],[74,0,446],[74,0,446],[74,0,446],[74,0,446],[74,0,446],[74,0,446],[36,0,446],[36,0,446],[36,0,446],[36,0,446],[36,0,446],[36,0,446],[0,0,446],[0,0,446],[0,0,446],[0,0,446],[0,0,446],[0,0,446],[42,0,482],[42,0,482],[42,0,482],[42,0,482],[42,0,482],[42,0,482],[42,0,482],[0,0,482],[0,0,482],[0,0,482],[0,0,482],[0,0,482],[0,0,482],[0,0,482]],[[94,0,1020],[94,0,1020],[94,0,1020],[94,0,1020],[98,0,1020],[98,0,1020],[98,0,1020],[98,0,1020],[96,0,1020],[96,0,1020],[96,0,1020],[96,0,1020],[88,0,1020],[88,0,1020],[88,0,1020],[88,0,1020],[88,0,1020],[69,0,1020],[69,0,1020],[69,0,1020],[69,0,1020],[69,0,1020],[69,0,1020],[40,0,1020],[40,0,1020],[40,0,1020],[40,0,1020],[40,0,1020],[40,0,1020],[40,0,1020],[40,0,1020],[63,0,1020],[63,0,1020],[63,0,1020],[63,0,1020],[63,0,1020],[63,0,1020],[63,0,1020],[76,0,1020],[76,0,1020],[76,0,1020],[76,0,1020],[76,0,1020],[78,0,1020],[78,0,1020],[78,0,1020],[78,0,1020],[78,0,1020],[73,0,1020],[73,0,1020],[73,0,1020],[73,0,1020],[73,0,1020],[59,0,1020],[59,0,1020],[59,0,1020],[59,0,1020],[59,0,1020],[59,0,1020],[33,0,1020],[33,0,1020],[33,0,1020],[33,0,1020],[33,0,1020],[33,0,1020],[33,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[29,0,1020],[29,0,1020],[29,0,1020],[29,0,1020],[29,0,1020],[29,0,1020],[29,0,1020],[51,0,1020],[51,0,1020],[51,0,1020],[51,0,1020],[51,0,1020],[51,0,1020],[61,0,1020],[61,0,1020],[61,0,1020],[61,0,1020],[61,0,1020],[60,0,1020],[60,0,1020],[60,0,1020],[60,0,1020],[60,0,1020],[49,0,1020],[49,0,1020],[49,0,1020],[49,0,1020],[49,0,1020],[28,0,1020],[28,0,1020],[28,0,1020],[28,0,1020],[28,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[23,0,1020],[23,0,1020],[23,0,1020],[23,0,1020],[23,0,1020],[23,0,1020],[41,0,1020],[41,0,1020],[41,0,1020],[41,0,1020],[41,0,1020],[47,0,1020],[47,0,1020],[47,0,1020],[47,0,1020],[40,0,1020],[40,0,1020],[40,0,1020],[40,0,1020],[23,0,1020],[23,0,1020],[23,0,1020],[23,0,1020],[23,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[18,0,1020],[18,0,1020],[18,0,1020],[18,0,1020],[18,0,1020],[31,0,1020],[31,0,1020],[31,0,1020],[31,0,1020],[31,0,1020],[31,0,1020],[31,0,1020],[31,0,1020],[18,0,1020],[18,0,1020],[18,0,1020],[18,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[13,0,1020],[13,0,1020],[13,0,1020],[13,0,1020],[13,0,1020],[20,0,1020],[20,0,1020],[20,0,1020],[20,0,1020],[20,0,1020],[13,0,1020],[13,0,1020],[13,0,1020],[13,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[7,0,1020],[7,0,1020],[7,0,1020],[7,0,1020],[7,0,1020],[7,0,1020],[7,0,1020],[7,0,1020],[7,0,1020],[7,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020],[0,0,1020]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0]]]
def h1 : List (List (List Nat)) := [[[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570],[255,255,3570]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[61,0,427],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[116,0,812],[162,0,1134],[162,0,1134],[162,0,1134],[162,0,1134],[162,0,1134],[162,0,1134],[162,0,1134],[162,0,1134],[162,0,1134],[162,0,1134],[162,0,1134],[162,0,1134],[162,0,1134],[162,0,1134],[162,0,1134],[162,0,1134],[162,0,1134],[162,0,1134],[162,0,1134],[162,0,1134],[162,0,1134],[162,0,1134],[162,0,1134],[162,0,1134],[162,0,1134],[162,0,1134],[162,0,1134],[162,0,1134],[162,0,1134],[162,0,1134],[162,0,1134],[162,0,1134],[162,0,1134],[195,0,1365],[195,0,1365],[195,0,1365],[195,0,1365],[195,0,1365],[195,0,1365],[195,0,1365],[195,0,1365],[195,0,1365],[195,0,1365],[195,0,1365],[195,0,1365],[195,0,1365],[195,0,1365],[195,0,1365],[195,0,1365],[195,0,1365],[195,0,1365],[195,0,1365],[195,0,1365],[195,0,1365],[195,0,1365],[195,0,1365],[195,0,1365],[219,0,1533],[219,0,1533],[219,0,1533],[219,0,1533],[219,0,1533],[219,0,1533],[219,0,1533],[219,0,1533],[219,0,1533],[219,0,1533],[219,0,1533],[219,0,1533],[219,0,1533],[219,0,1533],[219,0,1533],[219,0,1533],[219,0,1533],[219,0,1533],[219,0,1533],[219,0,1533],[239,0,1673],[239,0,1673],[239,0,1673],[239,0,1673],[239,0,1673],[239,0,1673],[239,0,1673],[239,0,1673],[239,0,1673],[239,0,1673],[239,0,1673],[239,0,1673],[239,0,1673],[239,0,1673],[239,0,1673],[239,0,1673]],[[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[57,255,1956],[57,255,1956],[57,255,1956],[57,255,1956],[57,255,1956],[57,255,1956],[57,255,1956],[103,255,2094],[103,255,2094],[103,255,2094],[103,255,2094],[103,255,2094],[103,255,2094],[103,255,2094],[103,255,2094],[142,255,2211],[142,255,2211],[142,255,2211],[142,255,2211],[142,255,2211],[142,255,2211],[172,255,2301],[172,255,2301],[172,255,2301],[172,255,2301],[172,255,2301],[172,255,2301],[172,255,2301],[172,255,2301],[198,255,2379],[198,255,2379],[198,255,2379],[198,255,2379],[198,255,2379],[198,255,2379],[198,255,2379],[198,255,2379],[198,255,2379],[221,255,2448],[221,255,2448],[221,255,2448],[221,255,2448],[221,255,2448],[221,255,2448],[221,255,2448],[221,255,2448],[240,255,2505],[240,255,2505],[240,255,2505],[240,255,2505],[240,255,2505],[240,255,2505],[240,255,2505],[240,255,2505],[240,255,2505],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[57,255,1956],[57,255,1956],[57,255,1956],[57,255,1956],[57,255,1956],[57,255,1956],[57,255,1956],[57,255,1956],[57,255,1956],[57,255,1956],[103,255,2094],[103,255,2094],[103,255,2094],[103,255,2094],[103,255,2094],[103,255,2094],[142,255,2211],[142,255,2211],[142,255,2211],[142,255,2211],[142,255,2211],[142,255,2211],[142,255,2211],[172,255,2301],[172,255,2301],[172,255,2301],[172,255,2301],[172,255,2301],[172,255,2301],[172,255,2301],[198,255,2379],[198,255,2379],[198,255,2379],[198,255,2379],[198,255,2379],[198,255,2379],[221,255,2448],[221,255,2448],[221,255,2448],[221,255,2448],[221,255,2448],[221,255,2448],[240,255,2505],[240,255,2505],[240,255,2505],[240,255,2505],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[57,255,1956],[57,255,1956],[57,255,1956],[57,255,1956],[57,255,1956],[57,255,1956],[57,255,1956],[103,255,2094],[103,255,2094],[103,255,2094],[103,255,2094],[103,255,2094],[103,255,2094],[103,255,2094],[142,255,2211],[142,255,2211],[142,255,2211],[142,255,2211],[142,255,2211],[142,255,2211],[172,255,2301],[172,255,2301],[172,255,2301],[172,255,2301],[172,255,2301],[198,255,2379],[198,255,2379],[198,255,2379],[198,255,2379],[221,255,2448],[221,255,2448],[221,255,2448],[221,255,2448],[240,255,2505],[240,255,2505],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[57,255,1956],[57,255,1956],[57,255,1956],[57,255,1956],[57,255,1956],[57,255,1956],[57,255,1956],[103,255,2094],[103,255,2094],[103,255,2094],[103,255,2094],[103,255,2094],[103,255,2094],[142,255,2211],[142,255,2211],[142,255,2211],[142,255,2211],[142,255,2211],[172,255,2301],[172,255,2301],[172,255,2301],[198,255,2379],[198,255,2379],[198,255,2379],[221,255,2448],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[57,255,1956],[57,255,1956],[57,255,1956],[57,255,1956],[57,255,1956],[57,255,1956],[103,255,2094],[103,255,2094],[103,255,2094],[103,255,2094],[103,255,2094],[142,255,2211],[142,255,2211],[142,255,2211],[172,255,2301],[172,255,2301],[198,255,2379],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[57,255,1956],[57,255,1956],[57,255,1956],[57,255,1956],[57,255,1956],[103,255,2094],[103,255,2094],[103,255,2094],[103,255,2094],[142,255,2211],[142,255,2211],[172,255,2301],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[57,255,1956],[57,255,1956],[57,255,1956],[57,255,1956],[103,255,2094],[103,255,2094],[103,255,2094],[142,255,2211]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[6,0,18],[6,0,18],[6,0,18],[6,0,18],[6,0,18],[6,0,18],[6,0,18],[6,0,18],[6,0,18],[6,0,18],[13,0,39],[13,0,39],[13,0,39],[13,0,39],[13,0,39],[13,0,39],[21,0,63],[21,0,63],[21,0,63],[21,0,63],[21,0,63],[21,0,63],[21,0,63],[27,0,81],[27,0,81],[27,0,81],[27,0,81],[27,0,81],[27,0,81],[27,0,81],[35,0,105],[35,0,105],[35,0,105],[35,0,105],[35,0,105],[35,0,105],[44,0,132],[44,0,132],[44,0,132],[44,0,132],[44,0,132],[44,0,132],[52,0,156],[52,0,156],[52,0,156],[52,0,156],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[15,0,45],[15,0,45],[15,0,45],[15,0,45],[15,0,45],[15,0,45],[15,0,45],[32,0,96],[32,0,96],[32,0,96],[32,0,96],[32,0,96],[32,0,96],[32,0,96],[46,0,138],[46,0,138],[46,0,138],[46,0,138],[46,0,138],[46,0,138],[59,0,177],[59,0,177],[59,0,177],[59,0,177],[59,0,177],[74,0,222],[74,0,222],[74,0,222],[74,0,222],[89,0,267],[89,0,267],[89,0,267],[89,0,267],[103,0,309],[103,0,309],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[26,0,78],[26,0,78],[26,0,78],[26,0,78],[26,0,78],[26,0,78],[26,0,78],[50,0,150],[50,0,150],[50,0,150],[50,0,150],[50,0,150],[50,0,150],[71,0,213],[71,0,213],[71,0,213],[71,0,213],[71,0,213],[90,0,270],[90,0,270],[90,0,270],[110,0,330],[110,0,330],[110,0,330],[129,0,387],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[34,0,102],[65,0,195],[65,0,195],[65,0,195],[65,0,195],[65,0,195],[92,0,276],[92,0,276],[92,0,276],[116,0,348],[116,0,348],[139,0,417],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[41,0,123],[41,0,123],[41,0,123],[41,0,123],[41,0,123],[78,0,234],[78,0,234],[78,0,234],[78,0,234],[110,0,330],[110,0,330],[137,0,411],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[49,0,147],[49,0,147],[49,0,147],[49,0,147],[91,0,273],[91,0,273],[91,0,273],[127,0,381]],[[193,255,2998],[217,255,3022],[217,255,3022],[237,255,3042],[237,255,3042],[237,255,3042],[167,255,2972],[193,255,2998],[217,255,3022],[217,255,3022],[237,255,3042],[237,255,3042],[237,255,3042],[136,255,2941],[167,255,2972],[193,255,2998],[217,255,3022],[217,255,3022],[237,255,3042],[237,255,3042],[237,255,3042],[100,255,2905],[136,255,2941],[167,255,2972],[193,255,2998],[217,255,3022],[217,255,3022],[55,255,2860],[55,255,2860],[100,255,2905],[136,255,2941],[167,255,2972],[167,255,2972],[193,255,2998],[193,255,2998],[0,255,2805],[0,255,2805],[55,255,2860],[55,255,2860],[100,255,2905],[136,255,2941],[136,255,2941],[167,255,2972],[167,255,2972],[0,255,2805],[0,255,2805],[55,255,2860],[55,255,2860],[100,255,2905],[100,255,2905],[136,255,2941],[136,255,2941],[0,255,2805],[0,255,2805],[0,255,2805],[55,255,2860],[55,255,2860],[55,255,2860],[100,255,2905],[100,255,2905],[100,255,2905],[167,255,2972],[167,255,2972],[193,255,2998],[193,255,2998],[217,255,3022],[217,255,3022],[237,255,3042],[237,255,3042],[237,255,3042],[136,255,2941],[136,255,2941],[167,255,2972],[193,255,2998],[193,255,2998],[217,255,3022],[217,255,3022],[237,255,3042],[237,255,3042],[237,255,3042],[100,255,2905],[136,255,2941],[167,255,2972],[193,255,2998],[217,255,3022],[217,255,3022],[55,255,2860],[55,255,2860],[100,255,2905],[136,255,2941],[167,255,2972],[193,255,2998],[193,255,2998],[0,255,2805],[0,255,2805],[55,255,2860],[100,255,2905],[136,255,2941],[167,255,2972],[167,255,2972],[0,255,2805],[0,255,2805],[55,255,2860],[100,255,2905],[136,255,2941],[136,255,2941],[0,255,2805],[0,255,2805],[55,255,2860],[55,255,2860],[100,255,2905],[100,255,2905],[0,255,2805],[0,255,2805],[55,255,2860],[55,255,2860],[136,255,2941],[136,255,2941],[167,255,2972],[167,255,2972],[193,255,2998],[193,255,2998],[217,255,3022],[217,255,3022],[237,255,3042],[237,255,3042],[237,255,3042],[100,255,2905],[100,255,2905],[136,255,2941],[167,255,2972],[193,255,2998],[217,255,3022],[217,255,3022],[55,255,2860],[55,255,2860],[100,255,2905],[136,255,2941],[167,255,2972],[193,255,2998],[193,255,2998],[0,255,2805],[0,255,2805],[55,255,2860],[100,255,2905],[136,255,2941],[167,255,2972],[0,255,2805],[0,255,2805],[55,255,2860],[100,255,2905],[136,255,2941],[0,255,2805],[0,255,2805],[55,255,2860],[100,255,2905],[0,255,2805],[0,255,2805],[55,255,2860],[55,255,2860],[0,255,2805],[0,255,2805],[100,255,2905],[100,255,2905],[136,255,2941],[167,255,2972],[193,255,2998],[193,255,2998],[217,255,3022],[217,255,3022],[55,255,2860],[55,255,2860],[100,255,2905],[136,255,2941],[167,255,2972],[193,255,2998],[193,255,2998],[0,255,2805],[0,255,2805],[55,255,2860],[100,255,2905],[136,255,2941],[167,255,2972],[0,255,2805],[0,255,2805],[55,255,2860],[100,255,2905],[136,255,2941],[0,255,2805],[55,255,2860],[100,255,2905],[0,255,2805],[0,255,2805],[55,255,2860],[0,255,2805],[55,255,2860],[55,255,2860],[100,255,2905],[136,255,2941],[167,255,2972],[193,255,2998],[193,255,2998],[0,255,2805],[0,255,2805],[55,255,2860],[100,255,2905],[136,255,2941],[167,255,2972],[0,255,2805],[0,255,2805],[55,255,2860],[100,255,2905],[136,255,2941],[0,255,2805],[55,255,2860],[100,255,2905],[0,255,2805],[55,255,2860],[0,255,2805],[0,255,2805],[0,255,2805],[55,255,2860],[55,255,2860],[100,255,2905],[136,255,2941],[167,255,2972],[167,255,2972],[0,255,2805],[0,255,2805],[55,255,2860],[100,255,2905],[136,255,2941],[0,255,2805],[0,255,2805],[55,255,2860],[100,255,2905],[0,255,2805],[55,255,2860],[0,255,2805],[0,255,2805],[0,255,2805],[55,255,2860],[55,255,2860],[100,255,2905],[100,255,2905],[136,255,2941],[136,255,2941],[0,255,2805],[0,255,2805],[55,255,2860],[100,255,2905],[0,255,2805],[0,255,2805],[55,255,2860],[0,255,2805]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[31,0,275],[31,0,275],[38,0,282],[38,0,282],[44,0,288],[44,0,288],[52,0,296],[52,0,296],[52,0,296],[24,0,268],[24,0,268],[31,0,275],[38,0,282],[38,0,282],[44,0,288],[44,0,288],[52,0,296],[52,0,296],[52,0,296],[16,0,260],[24,0,268],[31,0,275],[38,0,282],[44,0,288],[44,0,288],[7,0,251],[7,0,251],[16,0,260],[24,0,268],[31,0,275],[38,0,282],[38,0,282],[0,0,244],[0,0,244],[7,0,251],[16,0,260],[24,0,268],[31,0,275],[31,0,275],[0,0,244],[0,0,244],[7,0,251],[16,0,260],[24,0,268],[24,0,268],[0,0,244],[0,0,244],[7,0,251],[7,0,251],[16,0,260],[16,0,260],[0,0,244],[0,0,244],[7,0,251],[7,0,251],[46,0,510],[46,0,510],[60,0,524],[60,0,524],[74,0,538],[74,0,538],[87,0,551],[87,0,551],[101,0,565],[101,0,565],[101,0,565],[32,0,496],[32,0,496],[46,0,510],[60,0,524],[74,0,538],[87,0,551],[87,0,551],[15,0,479],[15,0,479],[32,0,496],[46,0,510],[60,0,524],[74,0,538],[74,0,538],[0,0,464],[0,0,464],[15,0,479],[32,0,496],[46,0,510],[60,0,524],[0,0,464],[0,0,464],[15,0,479],[32,0,496],[46,0,510],[0,0,464],[0,0,464],[15,0,479],[32,0,496],[0,0,464],[0,0,464],[15,0,479],[15,0,479],[0,0,464],[0,0,464],[49,0,697],[49,0,697],[69,0,717],[89,0,737],[108,0,756],[108,0,756],[126,0,774],[126,0,774],[25,0,673],[25,0,673],[49,0,697],[69,0,717],[89,0,737],[108,0,756],[108,0,756],[0,0,648],[0,0,648],[25,0,673],[49,0,697],[69,0,717],[89,0,737],[0,0,648],[0,0,648],[25,0,673],[49,0,697],[69,0,717],[0,0,648],[25,0,673],[49,0,697],[0,0,648],[0,0,648],[25,0,673],[0,0,648],[33,0,813],[33,0,813],[63,0,843],[89,0,869],[113,0,893],[135,0,915],[135,0,915],[0,0,780],[0,0,780],[33,0,813],[63,0,843],[89,0,869],[113,0,893],[0,0,780],[0,0,780],[33,0,813],[63,0,843],[89,0,869],[0,0,780],[33,0,813],[63,0,843],[0,0,780],[33,0,813],[0,0,780],[0,0,876],[0,0,876],[40,0,916],[40,0,916],[76,0,952],[106,0,982],[133,0,1009],[133,0,1009],[0,0,876],[0,0,876],[40,0,916],[76,0,952],[106,0,982],[0,0,876],[0,0,876],[40,0,916],[76,0,952],[0,0,876],[40,0,916],[0,0,876],[0,0,956],[0,0,956],[48,0,1004],[48,0,1004],[89,0,1045],[89,0,1045],[122,0,1078],[122,0,1078],[0,0,956],[0,0,956],[48,0,1004],[89,0,1045],[0,0,956],[0,0,956],[48,0,1004],[0,0,956]],[[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[23,255,1808],[31,255,1816],[40,255,1825],[40,255,1825],[48,255,1833],[48,255,1833],[48,255,1833],[33,255,1818],[46,255,1831],[59,255,1844],[74,255,1859],[74,255,1859],[88,255,1873],[88,255,1873],[88,255,1873],[35,255,1820],[52,255,1837],[70,255,1855],[87,255,1872],[106,255,1891],[106,255,1891],[25,255,1810],[25,255,1810],[48,255,1833],[70,255,1855],[92,255,1877],[92,255,1877],[112,255,1897],[112,255,1897],[0,255,1785],[0,255,1785],[32,255,1817],[32,255,1817],[61,255,1846],[87,255,1872],[87,255,1872],[112,255,1897],[112,255,1897],[0,255,1785],[0,255,1785],[41,255,1826],[41,255,1826],[75,255,1860],[75,255,1860],[104,255,1889],[104,255,1889],[0,255,1785],[0,255,1785],[0,255,1785],[48,255,1833],[48,255,1833],[48,255,1833],[88,255,1873],[88,255,1873],[88,255,1873],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[16,255,1801],[16,255,1801],[23,255,1808],[31,255,1816],[31,255,1816],[40,255,1825],[40,255,1825],[48,255,1833],[48,255,1833],[48,255,1833],[21,255,1806],[33,255,1818],[46,255,1831],[59,255,1844],[74,255,1859],[74,255,1859],[18,255,1803],[18,255,1803],[35,255,1820],[52,255,1837],[70,255,1855],[87,255,1872],[87,255,1872],[0,255,1785],[0,255,1785],[25,255,1810],[48,255,1833],[70,255,1855],[92,255,1877],[92,255,1877],[0,255,1785],[0,255,1785],[32,255,1817],[61,255,1846],[87,255,1872],[87,255,1872],[0,255,1785],[0,255,1785],[41,255,1826],[41,255,1826],[75,255,1860],[75,255,1860],[0,255,1785],[0,255,1785],[48,255,1833],[48,255,1833],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[10,255,1795],[10,255,1795],[16,255,1801],[23,255,1808],[31,255,1816],[40,255,1825],[40,255,1825],[10,255,1795],[10,255,1795],[21,255,1806],[33,255,1818],[46,255,1831],[59,255,1844],[59,255,1844],[0,255,1785],[0,255,1785],[18,255,1803],[35,255,1820],[52,255,1837],[70,255,1855],[0,255,1785],[0,255,1785],[25,255,1810],[48,255,1833],[70,255,1855],[0,255,1785],[0,255,1785],[32,255,1817],[61,255,1846],[0,255,1785],[0,255,1785],[41,255,1826],[41,255,1826],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[4,255,1789],[4,255,1789],[10,255,1795],[16,255,1801],[23,255,1808],[31,255,1816],[31,255,1816],[0,255,1785],[0,255,1785],[10,255,1795],[21,255,1806],[33,255,1818],[46,255,1831],[0,255,1785],[0,255,1785],[18,255,1803],[35,255,1820],[52,255,1837],[0,255,1785],[25,255,1810],[48,255,1833],[0,255,1785],[0,255,1785],[32,255,1817],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[4,255,1789],[10,255,1795],[16,255,1801],[23,255,1808],[0,255,1785],[0,255,1785],[10,255,1795],[21,255,1806],[33,255,1818],[0,255,1785],[18,255,1803],[35,255,1820],[0,255,1785],[25,255,1810],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[4,255,1789],[10,255,1795],[16,255,1801],[0,255,1785],[0,255,1785],[10,255,1795],[21,255,1806],[0,255,1785],[18,255,1803],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[4,255,1789],[10,255,1795],[0,255,1785],[0,255,1785],[10,255,1795],[0,255,1785]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[1,0,1],[1,0,1],[3,0,3],[3,0,3],[3,0,3],[0,0,0],[0,0,0],[0,0,0],[1,0,1],[3,0,3],[3,0,3],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[1,0,1],[3,0,3],[3,0,3],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[1,0,1],[3,0,3],[3,0,3],[0,0,0],[0,0,0],[0,0,0],[2,0,2],[4,0,4],[4,0,4],[0,0,0],[0,0,0],[2,0,2],[2,0,2],[6,0,6],[6,0,6],[0,0,0],[0,0,0],[4,0,4],[4,0,4],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[2,0,2],[5,0,5],[5,0,5],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[2,0,2],[6,0,6],[6,0,6],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[1,0,1],[5,0,5],[0,0,0],[0,0,0],[0,0,0],[2,0,2],[5,0,5],[0,0,0],[0,0,0],[2,0,2],[7,0,7],[0,0,0],[0,0,0],[6,0,6],[6,0,6],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[2,0,2],[6,0,6],[6,0,6],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[2,0,2],[7,0,7],[0,0,0],[0,0,0],[0,0,0],[2,0,2],[6,0,6],[0,0,0],[2,0,2],[7,0,7],[0,0,0],[0,0,0],[6,0,6],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[2,0,2],[5,0,5],[0,0,0],[0,0,0],[0,0,0],[2,0,2],[7,0,7],[0,0,0],[2,0,2],[7,0,7],[0,0,0],[6,0,6],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[2,0,2],[5,0,5],[0,0,0],[0,0,0],[2,0,2],[7,0,7],[0,0,0],[6,0,6],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[2,0,2],[6,0,6],[0,0,0],[0,0,0],[6,0,6],[0,0,0]],[[218,255,3315],[178,255,3315],[178,255,3315],[129,255,3315],[129,255,3315],[129,255,3315],[218,255,3315],[178,255,3315],[129,255,3315],[129,255,3315],[70,255,3315],[70,255,3315],[70,255,3315],[218,255,3315],[178,255,3315],[129,255,3315],[70,255,3315],[70,255,3315],[0,255,3315],[0,255,3315],[0,255,3315],[218,255,3315],[178,255,3315],[129,255,3315],[70,255,3315],[0,255,3315],[0,255,3315],[218,255,3315],[218,255,3315],[178,255,3315],[129,255,3315],[70,255,3315],[70,255,3315],[0,255,3315],[0,255,3315],[218,255,3315],[218,255,3315],[178,255,3315],[178,255,3315],[129,255,3315],[70,255,3315],[70,255,3315],[0,255,3315],[0,255,3315],[178,255,3315],[178,255,3315],[129,255,3315],[129,255,3315],[70,255,3315],[70,255,3315],[0,255,3315],[0,255,3315],[129,255,3315],[129,255,3315],[129,255,3315],[70,255,3315],[70,255,3315],[70,255,3315],[0,255,3315],[0,255,3315],[0,255,3315],[218,255,3315],[218,255,3315],[178,255,3315],[178,255,3315],[129,255,3315],[129,255,3315],[70,255,3315],[70,255,3315],[70,255,3315],[218,255,3315],[218,255,3315],[178,255,3315],[129,255,3315],[129,255,3315],[70,255,3315],[70,255,3315],[0,255,3315],[0,255,3315],[0,255,3315],[218,255,3315],[178,255,3315],[129,255,3315],[70,255,3315],[0,255,3315],[0,255,3315],[218,255,3315],[218,255,3315],[178,255,3315],[129,255,3315],[70,255,3315],[0,255,3315],[0,255,3315],[218,255,3315],[218,255,3315],[178,255,3315],[129,255,3315],[70,255,3315],[0,255,3315],[0,255,3315],[178,255,3315],[178,255,3315],[129,255,3315],[70,255,3315],[0,255,3315],[0,255,3315],[129,255,3315],[129,255,3315],[70,255,3315],[70,255,3315],[0,255,3315],[0,255,3315],[70,255,3315],[70,255,3315],[0,255,3315],[0,255,3315],[218,255,3315],[218,255,3315],[178,255,3315],[178,255,3315],[129,255,3315],[129,255,3315],[70,255,3315],[70,255,3315],[0,255,3315],[0,255,3315],[0,255,3315],[218,255,3315],[218,255,3315],[178,255,3315],[129,255,3315],[70,255,3315],[0,255,3315],[0,255,3315],[218,255,3315],[218,255,3315],[178,255,3315],[129,255,3315],[70,255,3315],[0,255,3315],[0,255,3315],[218,255,3315],[218,255,3315],[178,255,3315],[129,255,3315],[70,255,3315],[0,255,3315],[178,255,3315],[178,255,3315],[129,255,3315],[70,255,3315],[0,255,3315],[129,255,3315],[129,255,3315],[70,255,3315],[0,255,3315],[70,255,3315],[70,255,3315],[0,255,3315],[0,255,3315],[0,255,3315],[0,255,3315],[218,255,3315],[218,255,3315],[178,255,3315],[129,255,3315],[70,255,3315],[70,255,3315],[0,255,3315],[0,255,3315],[218,255,3315],[218,255,3315],[178,255,3315],[129,255,3315],[70,255,3315],[0,255,3315],[0,255,3315],[218,255,3315],[218,255,3315],[178,255,3315],[129,255,3315],[70,255,3315],[0,255,3315],[178,255,3315],[178,255,3315],[129,255,3315],[70,255,3315],[0,255,3315],[129,255,3315],[70,255,3315],[0,255,3315],[70,255,3315],[70,255,3315],[0,255,3315],[0,255,3315],[218,255,3315],[218,255,3315],[178,255,3315],[129,255,3315],[70,255,3315],[0,255,3315],[0,255,3315],[218,255,3315],[218,255,3315],[178,255,3315],[129,255,3315],[70,255,3315],[0,255,3315],[178,255,3315],[178,255,3315],[129,255,3315],[70,255,3315],[0,255,3315],[129,255,3315],[70,255,3315],[0,255,3315],[70,255,3315],[0,255,3315],[0,255,3315],[218,255,3315],[218,255,3315],[178,255,3315],[178,255,3315],[129,255,3315],[70,255,3315],[0,255,3315],[0,255,3315],[178,255,3315],[178,255,3315],[129,255,3315],[70,255,3315],[0,255,3315],[129,255,3315],[129,255,3315],[70,255,3315],[0,255,3315],[70,255,3315],[0,255,3315],[0,255,3315],[178,255,3315],[178,255,3315],[129,255,3315],[129,255,3315],[70,255,3315],[70,255,3315],[0,255,3315],[0,255,3315],[129,255,3315],[129,255,3315],[70,255,3315],[0,255,3315],[70,255,3315],[70,255,3315],[0,255,3315],[0,255,3315]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[53,0,366],[53,0,366],[43,0,366],[43,0,366],[29,0,366],[29,0,366],[14,0,366],[14,0,366],[14,0,366],[53,0,366],[53,0,366],[43,0,366],[29,0,366],[29,0,366],[14,0,366],[14,0,366],[0,0,366],[0,0,366],[0,0,366],[53,0,366],[43,0,366],[29,0,366],[14,0,366],[0,0,366],[0,0,366],[53,0,366],[53,0,366],[43,0,366],[29,0,366],[14,0,366],[0,0,366],[0,0,366],[53,0,366],[53,0,366],[43,0,366],[29,0,366],[14,0,366],[0,0,366],[0,0,366],[43,0,366],[43,0,366],[29,0,366],[14,0,366],[0,0,366],[0,0,366],[29,0,366],[29,0,366],[14,0,366],[14,0,366],[0,0,366],[0,0,366],[14,0,366],[14,0,366],[0,0,366],[0,0,366],[99,0,696],[99,0,696],[81,0,696],[81,0,696],[57,0,696],[57,0,696],[29,0,696],[29,0,696],[0,0,696],[0,0,696],[0,0,696],[99,0,696],[99,0,696],[81,0,696],[57,0,696],[29,0,696],[0,0,696],[0,0,696],[99,0,696],[99,0,696],[81,0,696],[57,0,696],[29,0,696],[0,0,696],[0,0,696],[99,0,696],[99,0,696],[81,0,696],[57,0,696],[29,0,696],[0,0,696],[81,0,696],[81,0,696],[57,0,696],[29,0,696],[0,0,696],[57,0,696],[57,0,696],[29,0,696],[0,0,696],[29,0,696],[29,0,696],[0,0,696],[0,0,696],[0,0,696],[0,0,696],[137,0,972],[137,0,972],[112,0,972],[80,0,972],[43,0,972],[43,0,972],[0,0,972],[0,0,972],[137,0,972],[137,0,972],[112,0,972],[80,0,972],[43,0,972],[0,0,972],[0,0,972],[137,0,972],[137,0,972],[112,0,972],[80,0,972],[43,0,972],[0,0,972],[112,0,972],[112,0,972],[80,0,972],[43,0,972],[0,0,972],[80,0,972],[43,0,972],[0,0,972],[43,0,972],[43,0,972],[0,0,972],[0,0,972],[164,0,1170],[164,0,1170],[134,0,1170],[97,0,1170],[52,0,1170],[0,0,1170],[0,0,1170],[164,0,1170],[164,0,1170],[134,0,1170],[97,0,1170],[52,0,1170],[0,0,1170],[134,0,1170],[134,0,1170],[97,0,1170],[52,0,1170],[0,0,1170],[97,0,1170],[52,0,1170],[0,0,1170],[52,0,1170],[0,0,1170],[0,0,1170],[184,0,1314],[184,0,1314],[150,0,1314],[150,0,1314],[109,0,1314],[59,0,1314],[0,0,1314],[0,0,1314],[150,0,1314],[150,0,1314],[109,0,1314],[59,0,1314],[0,0,1314],[109,0,1314],[109,0,1314],[59,0,1314],[0,0,1314],[59,0,1314],[0,0,1314],[0,0,1314],[164,0,1434],[164,0,1434],[119,0,1434],[119,0,1434],[65,0,1434],[65,0,1434],[0,0,1434],[0,0,1434],[119,0,1434],[119,0,1434],[65,0,1434],[0,0,1434],[65,0,1434],[65,0,1434],[0,0,1434],[0,0,1434]],[[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[46,255,1899],[34,255,1899],[22,255,1899],[22,255,1899],[11,255,1899],[11,255,1899],[11,255,1899],[83,255,1991],[64,255,1991],[42,255,1991],[21,255,1991],[21,255,1991],[0,255,1991],[0,255,1991],[0,255,1991],[116,255,2069],[91,255,2069],[62,255,2069],[32,255,2069],[0,255,2069],[0,255,2069],[141,255,2129],[141,255,2129],[111,255,2129],[77,255,2129],[41,255,2129],[41,255,2129],[0,255,2129],[0,255,2129],[163,255,2181],[163,255,2181],[129,255,2181],[129,255,2181],[91,255,2181],[49,255,2181],[49,255,2181],[0,255,2181],[0,255,2181],[146,255,2227],[146,255,2227],[104,255,2227],[104,255,2227],[56,255,2227],[56,255,2227],[0,255,2227],[0,255,2227],[117,255,2265],[117,255,2265],[117,255,2265],[63,255,2265],[63,255,2265],[63,255,2265],[0,255,2265],[0,255,2265],[0,255,2265],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[46,255,1899],[46,255,1899],[34,255,1899],[22,255,1899],[22,255,1899],[11,255,1899],[11,255,1899],[0,255,1899],[0,255,1899],[0,255,1899],[83,255,1991],[64,255,1991],[42,255,1991],[21,255,1991],[0,255,1991],[0,255,1991],[116,255,2069],[116,255,2069],[91,255,2069],[62,255,2069],[32,255,2069],[0,255,2069],[0,255,2069],[141,255,2129],[141,255,2129],[111,255,2129],[77,255,2129],[41,255,2129],[0,255,2129],[0,255,2129],[129,255,2181],[129,255,2181],[91,255,2181],[49,255,2181],[0,255,2181],[0,255,2181],[104,255,2227],[104,255,2227],[56,255,2227],[56,255,2227],[0,255,2227],[0,255,2227],[63,255,2265],[63,255,2265],[0,255,2265],[0,255,2265],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[46,255,1899],[46,255,1899],[34,255,1899],[22,255,1899],[11,255,1899],[0,255,1899],[0,255,1899],[83,255,1991],[83,255,1991],[64,255,1991],[42,255,1991],[21,255,1991],[0,255,1991],[0,255,1991],[116,255,2069],[116,255,2069],[91,255,2069],[62,255,2069],[32,255,2069],[0,255,2069],[111,255,2129],[111,255,2129],[77,255,2129],[41,255,2129],[0,255,2129],[91,255,2181],[91,255,2181],[49,255,2181],[0,255,2181],[56,255,2227],[56,255,2227],[0,255,2227],[0,255,2227],[0,255,2265],[0,255,2265],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[46,255,1899],[46,255,1899],[34,255,1899],[22,255,1899],[11,255,1899],[0,255,1899],[0,255,1899],[83,255,1991],[83,255,1991],[64,255,1991],[42,255,1991],[21,255,1991],[0,255,1991],[91,255,2069],[91,255,2069],[62,255,2069],[32,255,2069],[0,255,2069],[77,255,2129],[41,255,2129],[0,255,2129],[49,255,2181],[49,255,2181],[0,255,2181],[0,255,2227],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[46,255,1899],[46,255,1899],[34,255,1899],[22,255,1899],[11,255,1899],[0,255,1899],[64,255,1991],[64,255,1991],[42,255,1991],[21,255,1991],[0,255,1991],[62,255,2069],[32,255,2069],[0,255,2069],[41,255,2129],[0,255,2129],[0,255,2181],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[34,255,1899],[34,255,1899],[22,255,1899],[11,255,1899],[0,255,1899],[42,255,1991],[42,255,1991],[21,255,1991],[0,255,1991],[32,255,2069],[0,255,2069],[0,255,2129],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[22,255,1899],[22,255,1899],[11,255,1899],[0,255,1899],[21,255,1991],[21,255,1991],[0,255,1991],[0,255,2069]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[5,0,12],[5,0,12],[3,0,12],[0,0,12],[0,0,12],[0,0,12],[0,0,12],[0,0,12],[0,0,12],[0,0,12],[11,0,26],[8,0,26],[3,0,26],[0,0,26],[0,0,26],[0,0,26],[18,0,42],[18,0,42],[14,0,42],[8,0,42],[3,0,42],[0,0,42],[0,0,42],[23,0,54],[23,0,54],[18,0,54],[11,0,54],[5,0,54],[0,0,54],[0,0,54],[23,0,70],[23,0,70],[15,0,70],[7,0,70],[0,0,70],[0,0,70],[19,0,88],[19,0,88],[9,0,88],[9,0,88],[0,0,88],[0,0,88],[11,0,104],[11,0,104],[0,0,104],[0,0,104],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[12,0,30],[12,0,30],[8,0,30],[3,0,30],[0,0,30],[0,0,30],[0,0,30],[26,0,64],[26,0,64],[20,0,64],[11,0,64],[3,0,64],[0,0,64],[0,0,64],[38,0,92],[38,0,92],[30,0,92],[19,0,92],[8,0,92],[0,0,92],[38,0,118],[38,0,118],[25,0,118],[12,0,118],[0,0,118],[32,0,148],[32,0,148],[16,0,148],[0,0,148],[20,0,178],[20,0,178],[0,0,178],[0,0,178],[0,0,206],[0,0,206],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[21,0,52],[21,0,52],[15,0,52],[8,0,52],[3,0,52],[0,0,52],[0,0,52],[40,0,100],[40,0,100],[31,0,100],[19,0,100],[8,0,100],[0,0,100],[45,0,142],[45,0,142],[30,0,142],[15,0,142],[0,0,142],[38,0,180],[20,0,180],[0,0,180],[25,0,220],[25,0,220],[0,0,220],[0,0,258],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[27,0,68],[27,0,68],[20,0,68],[12,0,68],[5,0,68],[0,0,68],[40,0,130],[40,0,130],[26,0,130],[12,0,130],[0,0,130],[39,0,184],[20,0,184],[0,0,184],[26,0,232],[0,0,232],[0,0,278],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[24,0,82],[24,0,82],[15,0,82],[7,0,82],[0,0,82],[31,0,156],[31,0,156],[15,0,156],[0,0,156],[24,0,220],[0,0,220],[0,0,274],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[18,0,98],[18,0,98],[9,0,98],[0,0,98],[18,0,182],[18,0,182],[0,0,182],[0,0,254]],[[157,255,2805],[142,255,2805],[142,255,2805],[114,255,2805],[114,255,2805],[114,255,2805],[134,255,2805],[122,255,2805],[100,255,2805],[100,255,2805],[61,255,2805],[61,255,2805],[61,255,2805],[108,255,2805],[103,255,2805],[85,255,2805],[53,255,2805],[53,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[78,255,2805],[81,255,2805],[70,255,2805],[43,255,2805],[0,255,2805],[0,255,2805],[43,255,2805],[43,255,2805],[56,255,2805],[53,255,2805],[34,255,2805],[34,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[29,255,2805],[29,255,2805],[34,255,2805],[24,255,2805],[24,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[16,255,2805],[16,255,2805],[14,255,2805],[14,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[6,255,2805],[6,255,2805],[6,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[134,255,2805],[134,255,2805],[122,255,2805],[122,255,2805],[100,255,2805],[100,255,2805],[61,255,2805],[61,255,2805],[61,255,2805],[108,255,2805],[108,255,2805],[103,255,2805],[85,255,2805],[85,255,2805],[53,255,2805],[53,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[78,255,2805],[81,255,2805],[70,255,2805],[43,255,2805],[0,255,2805],[0,255,2805],[43,255,2805],[43,255,2805],[56,255,2805],[53,255,2805],[34,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[29,255,2805],[34,255,2805],[24,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[16,255,2805],[14,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[6,255,2805],[6,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[108,255,2805],[108,255,2805],[103,255,2805],[103,255,2805],[85,255,2805],[85,255,2805],[53,255,2805],[53,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[78,255,2805],[78,255,2805],[81,255,2805],[70,255,2805],[43,255,2805],[0,255,2805],[0,255,2805],[43,255,2805],[43,255,2805],[56,255,2805],[53,255,2805],[34,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[29,255,2805],[34,255,2805],[24,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[16,255,2805],[14,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[6,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[78,255,2805],[78,255,2805],[81,255,2805],[70,255,2805],[43,255,2805],[43,255,2805],[0,255,2805],[0,255,2805],[43,255,2805],[43,255,2805],[56,255,2805],[53,255,2805],[34,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[29,255,2805],[34,255,2805],[24,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[16,255,2805],[14,255,2805],[0,255,2805],[0,255,2805],[6,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[43,255,2805],[43,255,2805],[56,255,2805],[53,255,2805],[34,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[29,255,2805],[34,255,2805],[24,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[16,255,2805],[14,255,2805],[0,255,2805],[0,255,2805],[6,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[29,255,2805],[29,255,2805],[34,255,2805],[24,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[16,255,2805],[14,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[6,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[16,255,2805],[16,255,2805],[14,255,2805],[14,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[6,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805],[0,255,2805]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[25,0,244],[25,0,244],[24,0,244],[24,0,244],[19,0,244],[19,0,244],[11,0,244],[11,0,244],[11,0,244],[19,0,244],[19,0,244],[19,0,244],[16,0,244],[16,0,244],[9,0,244],[9,0,244],[0,0,244],[0,0,244],[0,0,244],[12,0,244],[14,0,244],[12,0,244],[7,0,244],[0,0,244],[0,0,244],[5,0,244],[5,0,244],[8,0,244],[8,0,244],[5,0,244],[0,0,244],[0,0,244],[0,0,244],[0,0,244],[3,0,244],[3,0,244],[3,0,244],[0,0,244],[0,0,244],[0,0,244],[0,0,244],[0,0,244],[0,0,244],[0,0,244],[0,0,244],[0,0,244],[0,0,244],[0,0,244],[0,0,244],[0,0,244],[0,0,244],[0,0,244],[0,0,244],[0,0,244],[0,0,244],[36,0,464],[36,0,464],[36,0,464],[36,0,464],[31,0,464],[31,0,464],[19,0,464],[19,0,464],[0,0,464],[0,0,464],[0,0,464],[24,0,464],[24,0,464],[27,0,464],[24,0,464],[15,0,464],[0,0,464],[0,0,464],[11,0,464],[11,0,464],[17,0,464],[17,0,464],[11,0,464],[0,0,464],[0,0,464],[0,0,464],[0,0,464],[7,0,464],[9,0,464],[7,0,464],[0,0,464],[0,0,464],[0,0,464],[2,0,464],[2,0,464],[0,0,464],[0,0,464],[0,0,464],[0,0,464],[0,0,464],[0,0,464],[0,0,464],[0,0,464],[0,0,464],[0,0,464],[0,0,464],[37,0,648],[37,0,648],[40,0,648],[35,0,648],[22,0,648],[22,0,648],[0,0,648],[0,0,648],[19,0,648],[19,0,648],[27,0,648],[26,0,648],[17,0,648],[0,0,648],[0,0,648],[0,0,648],[0,0,648],[13,0,648],[16,0,648],[12,0,648],[0,0,648],[0,0,648],[0,0,648],[6,0,648],[6,0,648],[0,0,648],[0,0,648],[2,0,648],[0,0,648],[0,0,648],[0,0,648],[0,0,648],[0,0,648],[25,0,780],[25,0,780],[34,0,780],[33,0,780],[21,0,780],[0,0,780],[0,0,780],[0,0,780],[0,0,780],[17,0,780],[21,0,780],[15,0,780],[0,0,780],[0,0,780],[0,0,780],[9,0,780],[8,0,780],[0,0,780],[0,0,780],[3,0,780],[0,0,780],[0,0,780],[0,0,780],[0,0,780],[0,0,876],[0,0,876],[20,0,876],[20,0,876],[25,0,876],[18,0,876],[0,0,876],[0,0,876],[0,0,876],[0,0,876],[11,0,876],[10,0,876],[0,0,876],[0,0,876],[0,0,876],[4,0,876],[0,0,876],[0,0,876],[0,0,876],[0,0,876],[0,0,956],[0,0,956],[13,0,956],[13,0,956],[12,0,956],[12,0,956],[0,0,956],[0,0,956],[0,0,956],[0,0,956],[5,0,956],[0,0,956],[0,0,956],[0,0,956],[0,0,956],[0,0,956]],[[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[15,255,1785],[13,255,1785],[12,255,1785],[12,255,1785],[8,255,1785],[8,255,1785],[8,255,1785],[21,255,1785],[19,255,1785],[15,255,1785],[11,255,1785],[11,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[23,255,1785],[22,255,1785],[18,255,1785],[11,255,1785],[0,255,1785],[0,255,1785],[17,255,1785],[17,255,1785],[19,255,1785],[17,255,1785],[11,255,1785],[11,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[12,255,1785],[12,255,1785],[13,255,1785],[9,255,1785],[9,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[9,255,1785],[9,255,1785],[7,255,1785],[7,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[4,255,1785],[4,255,1785],[4,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[10,255,1785],[10,255,1785],[9,255,1785],[8,255,1785],[8,255,1785],[6,255,1785],[6,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[13,255,1785],[12,255,1785],[10,255,1785],[7,255,1785],[0,255,1785],[0,255,1785],[12,255,1785],[12,255,1785],[13,255,1785],[11,255,1785],[7,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[9,255,1785],[9,255,1785],[6,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[6,255,1785],[5,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[3,255,1785],[3,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[6,255,1785],[6,255,1785],[5,255,1785],[5,255,1785],[4,255,1785],[0,255,1785],[0,255,1785],[6,255,1785],[6,255,1785],[6,255,1785],[5,255,1785],[4,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[6,255,1785],[5,255,1785],[3,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[4,255,1785],[3,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[2,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[2,255,1785],[2,255,1785],[2,255,1785],[2,255,1785],[2,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[2,255,1785],[1,255,1785],[1,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[2,255,1785],[1,255,1785],[0,255,1785],[0,255,1785],[1,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785],[0,255,1785]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0]]]
def h0 : List (List (List Nat)) := [[[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060],[255,765,3060]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[114,114,684],[168,168,1008],[168,168,1008],[168,168,1008],[168,168,1008],[168,168,1008],[168,168,1008],[168,168,1008],[168,168,1008],[168,168,1008],[168,168,1008],[168,168,1008],[168,168,1008],[168,168,1008],[168,168,1008],[168,168,1008],[168,168,1008],[168,168,1008],[168,168,1008],[168,168,1008],[168,168,1008],[168,168,1008],[168,168,1008],[168,168,1008],[168,168,1008],[168,168,1008],[168,168,1008],[168,168,1008],[168,168,1008],[168,168,1008],[168,168,1008],[168,168,1008],[168,168,1008],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[200,200,1200],[224,224,1344],[224,224,1344],[224,224,1344],[224,224,1344],[224,224,1344],[224,224,1344],[224,224,1344],[224,224,1344],[224,224,1344],[224,224,1344],[224,224,1344],[224,224,1344],[224,224,1344],[224,224,1344],[224,224,1344],[224,224,1344],[224,224,1344],[224,224,1344],[242,242,1452],[242,242,1452],[242,242,1452],[242,242,1452],[242,242,1452],[242,242,1452],[242,242,1452],[242,242,1452],[242,242,1452],[242,242,1452],[242,242,1452],[242,242,1452],[242,242,1452]],[[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[146,510,1968],[146,510,1968],[146,510,1968],[146,510,1968],[146,510,1968],[146,510,1968],[146,510,1968],[146,510,1968],[146,510,1968],[146,510,1968],[146,510,1968],[146,510,1968],[146,510,1968],[146,510,1968],[178,510,2064],[178,510,2064],[178,510,2064],[178,510,2064],[178,510,2064],[178,510,2064],[178,510,2064],[178,510,2064],[178,510,2064],[203,510,2139],[203,510,2139],[203,510,2139],[203,510,2139],[203,510,2139],[203,510,2139],[203,510,2139],[203,510,2139],[203,510,2139],[223,510,2199],[223,510,2199],[223,510,2199],[223,510,2199],[223,510,2199],[223,510,2199],[223,510,2199],[223,510,2199],[239,510,2247],[239,510,2247],[239,510,2247],[239,510,2247],[239,510,2247],[239,510,2247],[239,510,2247],[239,510,2247],[239,510,2247],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[146,510,1968],[146,510,1968],[146,510,1968],[146,510,1968],[146,510,1968],[146,510,1968],[146,510,1968],[178,510,2064],[178,510,2064],[178,510,2064],[178,510,2064],[178,510,2064],[203,510,2139],[203,510,2139],[203,510,2139],[203,510,2139],[223,510,2199],[223,510,2199],[223,510,2199],[239,510,2247],[239,510,2247],[239,510,2247],[239,510,2247],[239,510,2247],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[146,510,1968],[146,510,1968],[178,510,2064],[178,510,2064],[178,510,2064],[178,510,2064],[203,510,2139],[203,510,2139],[203,510,2139],[223,510,2199],[223,510,2199],[223,510,2199],[239,510,2247],[239,510,2247],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[146,510,1968],[146,510,1968],[146,510,1968],[146,510,1968],[178,510,2064],[178,510,2064],[178,510,2064],[203,510,2139],[203,510,2139],[223,510,2199],[223,510,2199],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[94,510,1812],[94,510,1812],[94,510,1812],[94,510,1812],[146,510,1968],[146,510,1968],[146,510,1968],[178,510,2064],[178,510,2064],[203,510,2139],[203,510,2139],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[94,510,1812],[94,510,1812],[94,510,1812],[146,510,1968],[146,510,1968],[178,510,2064],[178,510,2064]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[42,0,126],[42,0,126],[42,0,126],[42,0,126],[42,0,126],[42,0,126],[42,0,126],[42,0,126],[42,0,126],[42,0,126],[65,0,195],[65,0,195],[65,0,195],[65,0,195],[65,0,195],[65,0,195],[65,0,195],[79,0,237],[79,0,237],[79,0,237],[79,0,237],[79,0,237],[88,0,264],[88,0,264],[88,0,264],[88,0,264],[97,0,291],[97,0,291],[97,0,291],[105,0,315],[105,0,315],[105,0,315],[105,0,315],[105,0,315],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[62,0,186],[62,0,186],[62,0,186],[62,0,186],[62,0,186],[62,0,186],[62,0,186],[95,0,285],[95,0,285],[116,0,348],[116,0,348],[116,0,348],[116,0,348],[130,0,390],[130,0,390],[130,0,390],[143,0,429],[143,0,429],[143,0,429],[154,0,462],[154,0,462],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[73,0,219],[73,0,219],[73,0,219],[73,0,219],[73,0,219],[113,0,339],[113,0,339],[113,0,339],[113,0,339],[136,0,408],[136,0,408],[136,0,408],[154,0,462],[154,0,462],[170,0,510],[170,0,510],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[81,0,243],[81,0,243],[81,0,243],[81,0,243],[126,0,378],[126,0,378],[126,0,378],[153,0,459],[153,0,459],[174,0,522],[174,0,522],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[88,0,264],[88,0,264],[88,0,264],[137,0,411],[137,0,411],[167,0,501],[167,0,501]],[[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[76,765,2371],[76,765,2371],[76,765,2371],[76,765,2371],[76,765,2371],[123,765,2418],[123,765,2418],[123,765,2418],[156,765,2451],[156,765,2451],[182,765,2477],[182,765,2477],[201,765,2496],[201,765,2496],[218,765,2513],[218,765,2513],[218,765,2513],[233,765,2528],[233,765,2528],[233,765,2528],[233,765,2528],[233,765,2528],[247,765,2542],[247,765,2542],[247,765,2542],[247,765,2542],[247,765,2542],[247,765,2542],[247,765,2542],[247,765,2542],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[76,765,2371],[76,765,2371],[76,765,2371],[123,765,2418],[123,765,2418],[156,765,2451],[156,765,2451],[182,765,2477],[182,765,2477],[201,765,2496],[201,765,2496],[218,765,2513],[218,765,2513],[218,765,2513],[233,765,2528],[233,765,2528],[233,765,2528],[233,765,2528],[0,765,2295],[0,765,2295],[0,765,2295],[76,765,2371],[76,765,2371],[123,765,2418],[123,765,2418],[156,765,2451],[182,765,2477],[201,765,2496],[201,765,2496],[218,765,2513],[218,765,2513],[218,765,2513],[0,765,2295],[0,765,2295],[76,765,2371],[76,765,2371],[123,765,2418],[156,765,2451],[182,765,2477],[201,765,2496],[201,765,2496],[0,765,2295],[0,765,2295],[76,765,2371],[76,765,2371],[123,765,2418],[156,765,2451],[156,765,2451],[182,765,2477],[182,765,2477],[0,765,2295],[0,765,2295],[76,765,2371],[76,765,2371],[123,765,2418],[156,765,2451],[156,765,2451],[156,765,2451],[0,765,2295],[0,765,2295],[0,765,2295],[76,765,2371],[76,765,2371],[76,765,2371],[123,765,2418],[123,765,2418],[123,765,2418],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[76,765,2371],[76,765,2371],[123,765,2418],[123,765,2418],[156,765,2451],[182,765,2477],[201,765,2496],[201,765,2496],[218,765,2513],[218,765,2513],[233,765,2528],[233,765,2528],[233,765,2528],[233,765,2528],[233,765,2528],[0,765,2295],[0,765,2295],[0,765,2295],[76,765,2371],[123,765,2418],[156,765,2451],[182,765,2477],[201,765,2496],[218,765,2513],[218,765,2513],[0,765,2295],[0,765,2295],[76,765,2371],[123,765,2418],[156,765,2451],[182,765,2477],[201,765,2496],[0,765,2295],[76,765,2371],[123,765,2418],[156,765,2451],[182,765,2477],[0,765,2295],[76,765,2371],[123,765,2418],[156,765,2451],[0,765,2295],[76,765,2371],[123,765,2418],[0,765,2295],[0,765,2295],[76,765,2371],[76,765,2371],[76,765,2371],[0,765,2295],[0,765,2295],[0,765,2295],[76,765,2371],[123,765,2418],[156,765,2451],[182,765,2477],[201,765,2496],[201,765,2496],[218,765,2513],[218,765,2513],[0,765,2295],[0,765,2295],[76,765,2371],[123,765,2418],[156,765,2451],[182,765,2477],[201,765,2496],[0,765,2295],[182,765,2477],[0,765,2295],[76,765,2371],[123,765,2418],[156,765,2451],[0,765,2295],[76,765,2371],[123,765,2418],[0,765,2295],[76,765,2371],[76,765,2371],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[76,765,2371],[123,765,2418],[156,765,2451],[182,765,2477],[201,765,2496],[201,765,2496],[0,765,2295],[76,765,2371],[123,765,2418],[156,765,2451],[182,765,2477],[0,765,2295],[76,765,2371],[123,765,2418],[156,765,2451],[0,765,2295],[76,765,2371],[123,765,2418],[0,765,2295],[76,765,2371],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[76,765,2371],[123,765,2418],[156,765,2451],[182,765,2477],[182,765,2477],[0,765,2295],[76,765,2371],[123,765,2418],[156,765,2451],[0,765,2295],[76,765,2371],[123,765,2418],[0,765,2295],[76,765,2371],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[76,765,2371],[123,765,2418],[156,765,2451],[156,765,2451],[0,765,2295],[76,765,2371],[123,765,2418],[0,765,2295],[76,765,2371],[0,765,2295],[0,765,2295]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,114,342],[0,114,342],[0,114,342],[0,114,342],[0,114,342],[29,114,371],[29,114,371],[48,114,390],[48,114,390],[61,114,403],[72,114,414],[80,114,422],[80,114,422],[88,114,430],[88,114,430],[97,114,439],[97,114,439],[97,114,439],[97,114,439],[97,114,439],[0,114,342],[0,114,342],[0,114,342],[29,114,371],[48,114,390],[61,114,403],[72,114,414],[80,114,422],[88,114,430],[88,114,430],[0,114,342],[0,114,342],[29,114,371],[48,114,390],[61,114,403],[72,114,414],[80,114,422],[0,114,342],[29,114,371],[48,114,390],[61,114,403],[72,114,414],[0,114,342],[29,114,371],[48,114,390],[61,114,403],[0,114,342],[29,114,371],[48,114,390],[0,114,342],[0,114,342],[29,114,371],[29,114,371],[29,114,371],[0,168,504],[0,168,504],[0,168,504],[44,168,548],[73,168,577],[93,168,597],[109,168,613],[121,168,625],[121,168,625],[133,168,637],[133,168,637],[0,168,504],[0,168,504],[44,168,548],[73,168,577],[93,168,597],[109,168,613],[121,168,625],[0,168,504],[109,168,613],[0,168,504],[44,168,548],[73,168,577],[93,168,597],[0,168,504],[44,168,548],[73,168,577],[0,168,504],[44,168,548],[44,168,548],[0,168,504],[0,168,504],[0,200,600],[0,200,600],[55,200,655],[90,200,690],[114,200,714],[133,200,733],[148,200,748],[148,200,748],[0,200,600],[55,200,655],[90,200,690],[114,200,714],[133,200,733],[0,200,600],[55,200,655],[90,200,690],[114,200,714],[0,200,600],[55,200,655],[90,200,690],[0,200,600],[55,200,655],[0,200,600],[0,200,600],[0,224,672],[0,224,672],[63,224,735],[103,224,775],[131,224,803],[153,224,825],[153,224,825],[0,224,672],[63,224,735],[103,224,775],[131,224,803],[0,224,672],[63,224,735],[103,224,775],[0,224,672],[63,224,735],[0,224,672],[0,224,672],[0,242,726],[0,242,726],[70,242,796],[114,242,840],[145,242,871],[145,242,871],[0,242,726],[70,242,796],[114,242,840],[0,242,726],[70,242,796],[0,242,726],[0,242,726]],[[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[26,510,1556],[26,510,1556],[26,510,1556],[37,510,1567],[37,510,1567],[46,510,1576],[46,510,1576],[54,510,1584],[54,510,1584],[61,510,1591],[61,510,1591],[69,510,1599],[69,510,1599],[69,510,1599],[76,510,1606],[76,510,1606],[76,510,1606],[76,510,1606],[0,510,1530],[0,510,1530],[0,510,1530],[39,510,1569],[39,510,1569],[58,510,1588],[58,510,1588],[74,510,1604],[88,510,1618],[100,510,1630],[100,510,1630],[112,510,1642],[112,510,1642],[112,510,1642],[0,510,1530],[0,510,1530],[48,510,1578],[48,510,1578],[73,510,1603],[94,510,1624],[111,510,1641],[126,510,1656],[126,510,1656],[0,510,1530],[0,510,1530],[56,510,1586],[56,510,1586],[87,510,1617],[112,510,1642],[112,510,1642],[132,510,1662],[132,510,1662],[0,510,1530],[0,510,1530],[63,510,1593],[63,510,1593],[99,510,1629],[127,510,1657],[127,510,1657],[127,510,1657],[0,510,1530],[0,510,1530],[0,510,1530],[69,510,1599],[69,510,1599],[69,510,1599],[110,510,1640],[110,510,1640],[110,510,1640],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[26,510,1556],[37,510,1567],[46,510,1576],[54,510,1584],[61,510,1591],[69,510,1599],[69,510,1599],[0,510,1530],[0,510,1530],[39,510,1569],[58,510,1588],[74,510,1604],[88,510,1618],[100,510,1630],[0,510,1530],[48,510,1578],[73,510,1603],[94,510,1624],[111,510,1641],[0,510,1530],[56,510,1586],[87,510,1617],[112,510,1642],[0,510,1530],[63,510,1593],[99,510,1629],[0,510,1530],[0,510,1530],[69,510,1599],[69,510,1599],[69,510,1599],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[26,510,1556],[37,510,1567],[46,510,1576],[54,510,1584],[61,510,1591],[0,510,1530],[88,510,1618],[0,510,1530],[48,510,1578],[73,510,1603],[94,510,1624],[0,510,1530],[56,510,1586],[87,510,1617],[0,510,1530],[63,510,1593],[63,510,1593],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[26,510,1556],[37,510,1567],[46,510,1576],[54,510,1584],[0,510,1530],[39,510,1569],[58,510,1588],[74,510,1604],[0,510,1530],[48,510,1578],[73,510,1603],[0,510,1530],[56,510,1586],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[26,510,1556],[37,510,1567],[46,510,1576],[0,510,1530],[39,510,1569],[58,510,1588],[0,510,1530],[48,510,1578],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[26,510,1556],[37,510,1567],[0,510,1530],[39,510,1569],[0,510,1530],[0,510,1530]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[12,0,12],[17,0,17],[20,0,20],[22,0,22],[24,0,24],[26,0,26],[26,0,26],[0,0,0],[0,0,0],[17,0,17],[25,0,25],[30,0,30],[34,0,34],[38,0,38],[0,0,0],[20,0,20],[30,0,30],[37,0,37],[42,0,42],[0,0,0],[22,0,22],[34,0,34],[42,0,42],[0,0,0],[24,0,24],[38,0,38],[0,0,0],[0,0,0],[26,0,26],[26,0,26],[26,0,26],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[17,0,17],[24,0,24],[29,0,29],[32,0,32],[35,0,35],[0,0,0],[50,0,50],[0,0,0],[30,0,30],[44,0,44],[55,0,55],[0,0,0],[33,0,33],[50,0,50],[0,0,0],[36,0,36],[36,0,36],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[20,0,20],[28,0,28],[34,0,34],[38,0,38],[0,0,0],[30,0,30],[43,0,43],[53,0,53],[0,0,0],[36,0,36],[52,0,52],[0,0,0],[40,0,40],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[22,0,22],[31,0,31],[38,0,38],[0,0,0],[33,0,33],[48,0,48],[0,0,0],[40,0,40],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[24,0,24],[34,0,34],[0,0,0],[36,0,36],[0,0,0],[0,0,0]],[[243,765,2805],[243,765,2805],[243,765,2805],[243,765,2805],[243,765,2805],[243,765,2805],[243,765,2805],[243,765,2805],[243,765,2805],[243,765,2805],[243,765,2805],[243,765,2805],[228,765,2805],[228,765,2805],[228,765,2805],[228,765,2805],[228,765,2805],[211,765,2805],[211,765,2805],[211,765,2805],[193,765,2805],[193,765,2805],[172,765,2805],[172,765,2805],[147,765,2805],[147,765,2805],[114,765,2805],[114,765,2805],[114,765,2805],[70,765,2805],[70,765,2805],[70,765,2805],[70,765,2805],[70,765,2805],[0,765,2805],[0,765,2805],[0,765,2805],[0,765,2805],[0,765,2805],[0,765,2805],[0,765,2805],[0,765,2805],[228,765,2805],[228,765,2805],[228,765,2805],[228,765,2805],[228,765,2805],[211,765,2805],[211,765,2805],[211,765,2805],[193,765,2805],[193,765,2805],[172,765,2805],[172,765,2805],[147,765,2805],[147,765,2805],[114,765,2805],[114,765,2805],[70,765,2805],[70,765,2805],[70,765,2805],[0,765,2805],[0,765,2805],[0,765,2805],[0,765,2805],[211,765,2805],[211,765,2805],[211,765,2805],[193,765,2805],[193,765,2805],[172,765,2805],[172,765,2805],[147,765,2805],[114,765,2805],[70,765,2805],[70,765,2805],[0,765,2805],[0,765,2805],[0,765,2805],[193,765,2805],[193,765,2805],[172,765,2805],[172,765,2805],[147,765,2805],[114,765,2805],[70,765,2805],[0,765,2805],[0,765,2805],[172,765,2805],[172,765,2805],[147,765,2805],[147,765,2805],[114,765,2805],[70,765,2805],[70,765,2805],[0,765,2805],[0,765,2805],[147,765,2805],[147,765,2805],[114,765,2805],[114,765,2805],[70,765,2805],[0,765,2805],[0,765,2805],[0,765,2805],[114,765,2805],[114,765,2805],[114,765,2805],[70,765,2805],[70,765,2805],[70,765,2805],[0,765,2805],[0,765,2805],[0,765,2805],[228,765,2805],[228,765,2805],[228,765,2805],[228,765,2805],[228,765,2805],[211,765,2805],[211,765,2805],[193,765,2805],[193,765,2805],[172,765,2805],[147,765,2805],[114,765,2805],[114,765,2805],[70,765,2805],[70,765,2805],[0,765,2805],[0,765,2805],[0,765,2805],[0,765,2805],[0,765,2805],[211,765,2805],[211,765,2805],[211,765,2805],[193,765,2805],[172,765,2805],[147,765,2805],[114,765,2805],[70,765,2805],[0,765,2805],[0,765,2805],[193,765,2805],[193,765,2805],[172,765,2805],[147,765,2805],[114,765,2805],[70,765,2805],[0,765,2805],[172,765,2805],[147,765,2805],[114,765,2805],[70,765,2805],[0,765,2805],[147,765,2805],[114,765,2805],[70,765,2805],[0,765,2805],[114,765,2805],[70,765,2805],[0,765,2805],[70,765,2805],[70,765,2805],[0,765,2805],[0,765,2805],[0,765,2805],[211,765,2805],[211,765,2805],[211,765,2805],[193,765,2805],[172,765,2805],[147,765,2805],[114,765,2805],[70,765,2805],[70,765,2805],[0,765,2805],[0,765,2805],[193,765,2805],[193,765,2805],[172,765,2805],[147,765,2805],[114,765,2805],[70,765,2805],[0,765,2805],[172,765,2805],[0,765,2805],[147,765,2805],[114,765,2805],[70,765,2805],[0,765,2805],[114,765,2805],[70,765,2805],[0,765,2805],[70,765,2805],[0,765,2805],[0,765,2805],[0,765,2805],[0,765,2805],[193,765,2805],[193,765,2805],[172,765,2805],[147,765,2805],[114,765,2805],[70,765,2805],[0,765,2805],[0,765,2805],[172,765,2805],[147,765,2805],[114,765,2805],[70,765,2805],[0,765,2805],[147,765,2805],[114,765,2805],[70,765,2805],[0,765,2805],[114,765,2805],[70,765,2805],[0,765,2805],[70,765,2805],[0,765,2805],[0,765,2805],[0,765,2805],[172,765,2805],[172,765,2805],[147,765,2805],[114,765,2805],[70,765,2805],[0,765,2805],[0,765,2805],[147,765,2805],[114,765,2805],[70,765,2805],[0,765,2805],[114,765,2805],[70,765,2805],[0,765,2805],[70,765,2805],[0,765,2805],[0,765,2805],[0,765,2805],[147,765,2805],[147,765,2805],[114,765,2805],[70,765,2805],[0,765,2805],[0,765,2805],[114,765,2805],[70,765,2805],[0,765,2805],[70,765,2805],[0,765,2805],[0,765,2805],[0,765,2805]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[92,114,570],[92,114,570],[92,114,570],[92,114,570],[92,114,570],[83,114,570],[83,114,570],[75,114,570],[75,114,570],[65,114,570],[55,114,570],[42,114,570],[42,114,570],[25,114,570],[25,114,570],[0,114,570],[0,114,570],[0,114,570],[0,114,570],[0,114,570],[83,114,570],[83,114,570],[83,114,570],[75,114,570],[65,114,570],[55,114,570],[42,114,570],[25,114,570],[0,114,570],[0,114,570],[75,114,570],[75,114,570],[65,114,570],[55,114,570],[42,114,570],[25,114,570],[0,114,570],[65,114,570],[55,114,570],[42,114,570],[25,114,570],[0,114,570],[55,114,570],[42,114,570],[25,114,570],[0,114,570],[42,114,570],[25,114,570],[0,114,570],[25,114,570],[25,114,570],[0,114,570],[0,114,570],[0,114,570],[127,168,840],[127,168,840],[127,168,840],[114,168,840],[100,168,840],[85,168,840],[65,168,840],[39,168,840],[39,168,840],[0,168,840],[0,168,840],[114,168,840],[114,168,840],[100,168,840],[85,168,840],[65,168,840],[39,168,840],[0,168,840],[100,168,840],[0,168,840],[85,168,840],[65,168,840],[39,168,840],[0,168,840],[65,168,840],[39,168,840],[0,168,840],[39,168,840],[0,168,840],[0,168,840],[0,168,840],[0,168,840],[140,200,1000],[140,200,1000],[123,200,1000],[105,200,1000],[81,200,1000],[49,200,1000],[0,200,1000],[0,200,1000],[123,200,1000],[105,200,1000],[81,200,1000],[49,200,1000],[0,200,1000],[105,200,1000],[81,200,1000],[49,200,1000],[0,200,1000],[81,200,1000],[49,200,1000],[0,200,1000],[49,200,1000],[0,200,1000],[0,200,1000],[0,200,1000],[143,224,1120],[143,224,1120],[122,224,1120],[94,224,1120],[57,224,1120],[0,224,1120],[0,224,1120],[122,224,1120],[94,224,1120],[57,224,1120],[0,224,1120],[94,224,1120],[57,224,1120],[0,224,1120],[57,224,1120],[0,224,1120],[0,224,1120],[0,224,1120],[136,242,1210],[136,242,1210],[105,242,1210],[64,242,1210],[0,242,1210],[0,242,1210],[105,242,1210],[64,242,1210],[0,242,1210],[64,242,1210],[0,242,1210],[0,242,1210],[0,242,1210]],[[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[72,510,1718],[72,510,1718],[72,510,1718],[72,510,1718],[72,510,1718],[64,510,1718],[64,510,1718],[64,510,1718],[57,510,1718],[57,510,1718],[50,510,1718],[50,510,1718],[42,510,1718],[42,510,1718],[33,510,1718],[33,510,1718],[21,510,1718],[21,510,1718],[21,510,1718],[0,510,1718],[0,510,1718],[0,510,1718],[0,510,1718],[105,510,1822],[105,510,1822],[105,510,1822],[93,510,1822],[93,510,1822],[81,510,1822],[81,510,1822],[67,510,1822],[51,510,1822],[31,510,1822],[31,510,1822],[0,510,1822],[0,510,1822],[0,510,1822],[118,510,1886],[118,510,1886],[102,510,1886],[102,510,1886],[85,510,1886],[65,510,1886],[39,510,1886],[0,510,1886],[0,510,1886],[122,510,1936],[122,510,1936],[102,510,1936],[102,510,1936],[78,510,1936],[47,510,1936],[47,510,1936],[0,510,1936],[0,510,1936],[117,510,1976],[117,510,1976],[90,510,1976],[90,510,1976],[54,510,1976],[0,510,1976],[0,510,1976],[0,510,1976],[101,510,2008],[101,510,2008],[101,510,2008],[62,510,2008],[62,510,2008],[62,510,2008],[0,510,2008],[0,510,2008],[0,510,2008],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[64,510,1718],[64,510,1718],[64,510,1718],[57,510,1718],[50,510,1718],[42,510,1718],[33,510,1718],[21,510,1718],[0,510,1718],[0,510,1718],[93,510,1822],[93,510,1822],[81,510,1822],[67,510,1822],[51,510,1822],[31,510,1822],[0,510,1822],[102,510,1886],[85,510,1886],[65,510,1886],[39,510,1886],[0,510,1886],[102,510,1936],[78,510,1936],[47,510,1936],[0,510,1936],[90,510,1976],[54,510,1976],[0,510,1976],[62,510,2008],[62,510,2008],[0,510,2008],[0,510,2008],[0,510,2008],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[57,510,1718],[57,510,1718],[50,510,1718],[42,510,1718],[33,510,1718],[21,510,1718],[0,510,1718],[81,510,1822],[0,510,1822],[85,510,1886],[65,510,1886],[39,510,1886],[0,510,1886],[78,510,1936],[47,510,1936],[0,510,1936],[54,510,1976],[0,510,1976],[0,510,1976],[0,510,2008],[0,510,2008],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[50,510,1718],[42,510,1718],[33,510,1718],[21,510,1718],[0,510,1718],[67,510,1822],[51,510,1822],[31,510,1822],[0,510,1822],[65,510,1886],[39,510,1886],[0,510,1886],[47,510,1936],[0,510,1936],[0,510,1976],[0,510,1976],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[42,510,1718],[33,510,1718],[21,510,1718],[0,510,1718],[51,510,1822],[31,510,1822],[0,510,1822],[39,510,1886],[0,510,1886],[0,510,1936],[0,510,1936],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[33,510,1718],[21,510,1718],[0,510,1718],[31,510,1822],[0,510,1822],[0,510,1886],[0,510,1886]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[22,0,84],[22,0,84],[22,0,84],[20,0,84],[18,0,84],[16,0,84],[13,0,84],[8,0,84],[0,0,84],[0,0,84],[33,0,130],[33,0,130],[29,0,130],[25,0,130],[20,0,130],[12,0,130],[0,0,130],[36,0,158],[31,0,158],[25,0,158],[15,0,158],[0,0,158],[35,0,176],[28,0,176],[17,0,176],[0,0,176],[32,0,194],[19,0,194],[0,0,194],[22,0,210],[22,0,210],[0,0,210],[0,0,210],[0,0,210],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[31,0,124],[31,0,124],[28,0,124],[25,0,124],[20,0,124],[13,0,124],[0,0,124],[44,0,190],[0,0,190],[47,0,232],[37,0,232],[23,0,232],[0,0,232],[42,0,260],[26,0,260],[0,0,260],[29,0,286],[0,0,286],[0,0,286],[0,0,308],[0,0,308],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[34,0,146],[30,0,146],[24,0,146],[15,0,146],[0,0,146],[46,0,226],[36,0,226],[22,0,226],[0,0,226],[44,0,272],[27,0,272],[0,0,272],[31,0,308],[0,0,308],[0,0,340],[0,0,340],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[34,0,162],[27,0,162],[17,0,162],[0,0,162],[41,0,252],[25,0,252],[0,0,252],[31,0,306],[0,0,306],[0,0,348],[0,0,348],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[30,0,176],[19,0,176],[0,0,176],[28,0,274],[0,0,274],[0,0,334],[0,0,334]],[[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[54,765,2295],[54,765,2295],[54,765,2295],[54,765,2295],[54,765,2295],[82,765,2295],[82,765,2295],[82,765,2295],[96,765,2295],[96,765,2295],[101,765,2295],[101,765,2295],[95,765,2295],[95,765,2295],[80,765,2295],[80,765,2295],[80,765,2295],[53,765,2295],[53,765,2295],[53,765,2295],[53,765,2295],[53,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[45,765,2295],[45,765,2295],[45,765,2295],[70,765,2295],[70,765,2295],[80,765,2295],[80,765,2295],[81,765,2295],[81,765,2295],[69,765,2295],[69,765,2295],[46,765,2295],[46,765,2295],[46,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[37,765,2295],[37,765,2295],[58,765,2295],[58,765,2295],[63,765,2295],[58,765,2295],[40,765,2295],[40,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[30,765,2295],[30,765,2295],[45,765,2295],[44,765,2295],[33,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[22,765,2295],[22,765,2295],[30,765,2295],[24,765,2295],[24,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[14,765,2295],[14,765,2295],[16,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[8,765,2295],[8,765,2295],[8,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[45,765,2295],[45,765,2295],[70,765,2295],[70,765,2295],[80,765,2295],[81,765,2295],[69,765,2295],[69,765,2295],[46,765,2295],[46,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[37,765,2295],[58,765,2295],[63,765,2295],[58,765,2295],[40,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[30,765,2295],[45,765,2295],[44,765,2295],[33,765,2295],[0,765,2295],[0,765,2295],[22,765,2295],[30,765,2295],[24,765,2295],[0,765,2295],[0,765,2295],[14,765,2295],[16,765,2295],[0,765,2295],[0,765,2295],[8,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[37,765,2295],[58,765,2295],[63,765,2295],[58,765,2295],[40,765,2295],[40,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[30,765,2295],[45,765,2295],[44,765,2295],[33,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[14,765,2295],[16,765,2295],[0,765,2295],[0,765,2295],[8,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[30,765,2295],[45,765,2295],[44,765,2295],[33,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[22,765,2295],[30,765,2295],[24,765,2295],[0,765,2295],[0,765,2295],[14,765,2295],[16,765,2295],[0,765,2295],[0,765,2295],[8,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[22,765,2295],[30,765,2295],[24,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[14,765,2295],[16,765,2295],[0,765,2295],[0,765,2295],[8,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[14,765,2295],[16,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[8,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295],[0,765,2295]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,114,342],[0,114,342],[0,114,342],[0,114,342],[0,114,342],[9,114,342],[9,114,342],[16,114,342],[16,114,342],[18,114,342],[19,114,342],[15,114,342],[15,114,342],[10,114,342],[10,114,342],[0,114,342],[0,114,342],[0,114,342],[0,114,342],[0,114,342],[0,114,342],[0,114,342],[0,114,342],[7,114,342],[12,114,342],[13,114,342],[12,114,342],[8,114,342],[0,114,342],[0,114,342],[0,114,342],[0,114,342],[5,114,342],[8,114,342],[7,114,342],[6,114,342],[0,114,342],[0,114,342],[3,114,342],[3,114,342],[3,114,342],[0,114,342],[0,114,342],[0,114,342],[0,114,342],[0,114,342],[0,114,342],[0,114,342],[0,114,342],[0,114,342],[0,114,342],[0,114,342],[0,114,342],[0,114,342],[0,168,504],[0,168,504],[0,168,504],[12,168,504],[22,168,504],[24,168,504],[22,168,504],[14,168,504],[14,168,504],[0,168,504],[0,168,504],[0,168,504],[0,168,504],[9,168,504],[16,168,504],[15,168,504],[11,168,504],[0,168,504],[0,168,504],[0,168,504],[0,168,504],[2,168,504],[3,168,504],[0,168,504],[0,168,504],[0,168,504],[0,168,504],[0,168,504],[0,168,504],[0,168,504],[0,168,504],[0,168,504],[0,200,600],[0,200,600],[14,200,600],[24,200,600],[23,200,600],[17,200,600],[0,200,600],[0,200,600],[0,200,600],[10,200,600],[15,200,600],[12,200,600],[0,200,600],[0,200,600],[5,200,600],[7,200,600],[0,200,600],[0,200,600],[2,200,600],[0,200,600],[0,200,600],[0,200,600],[0,200,600],[0,200,600],[0,224,672],[0,224,672],[14,224,672],[20,224,672],[16,224,672],[0,224,672],[0,224,672],[0,224,672],[8,224,672],[10,224,672],[0,224,672],[0,224,672],[4,224,672],[0,224,672],[0,224,672],[0,224,672],[0,224,672],[0,224,672],[0,242,726],[0,242,726],[11,242,726],[13,242,726],[0,242,726],[0,242,726],[0,242,726],[6,242,726],[0,242,726],[0,242,726],[0,242,726],[0,242,726],[0,242,726]],[[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[6,510,1530],[6,510,1530],[6,510,1530],[7,510,1530],[7,510,1530],[7,510,1530],[7,510,1530],[7,510,1530],[7,510,1530],[7,510,1530],[7,510,1530],[6,510,1530],[6,510,1530],[6,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[7,510,1530],[7,510,1530],[9,510,1530],[9,510,1530],[9,510,1530],[9,510,1530],[7,510,1530],[7,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[7,510,1530],[7,510,1530],[9,510,1530],[9,510,1530],[7,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[7,510,1530],[7,510,1530],[9,510,1530],[7,510,1530],[7,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[7,510,1530],[7,510,1530],[7,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[6,510,1530],[6,510,1530],[6,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[4,510,1530],[4,510,1530],[3,510,1530],[4,510,1530],[4,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[4,510,1530],[4,510,1530],[4,510,1530],[4,510,1530],[0,510,1530],[0,510,1530],[3,510,1530],[4,510,1530],[3,510,1530],[0,510,1530],[0,510,1530],[4,510,1530],[4,510,1530],[0,510,1530],[0,510,1530],[4,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[2,510,1530],[1,510,1530],[1,510,1530],[2,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[1,510,1530],[1,510,1530],[0,510,1530],[0,510,1530],[2,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530],[0,510,1530]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0]]]
def l14 : List Nat := [0, 3579302356708132098791800224683861143870930527, 116395608448389362157334492871506978940015972832, 298465510953800286814098197912196951308808271480, 457964733343369956628820767367898430319528977692, 589699493785579967948369642124747594465930770981, 697505688843560738577944056188670816029114767411, 785819667268632213404911663118802888727629629438]
end ShrincsGolfCandidate.CodeW.Mean

end
