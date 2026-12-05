import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# RHO-B1 · base-`B` digit extraction (packed kernel outputs)

* `digit_extract`: `(Σ_{i<F} c_i B^i) / B^g % B = c_g` when every `c_i < B`.
* `bal_extract`: signed version, `c_g = ((V + OFF) / B^g % B) − B/2` when every `|c_i| < B/2`.
* `sum_range_mul`: `Σ_{i < a·b} g i = Σ_{p<a} Σ_{q<b} g (p·b + q)` (nested field layouts).
Kernel-checked, standard axioms only.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

open scoped BigOperators

theorem digits_sum_lt (B : Nat) (c : Nat → Nat) : ∀ F, (∀ i < F, c i < B) →
    ∑ i ∈ Finset.range F, c i * B ^ i < B ^ F
  | 0, _ => by simp
  | F + 1, h => by
    rw [Finset.sum_range_succ, pow_succ]
    have ih := digits_sum_lt B c F (fun i hi => h i (by omega))
    have hF := h F (by omega)
    have : c F * B ^ F ≤ (B - 1) * B ^ F := Nat.mul_le_mul_right _ (by omega)
    have hB : 1 ≤ B := by omega
    calc ∑ i ∈ Finset.range F, c i * B ^ i + c F * B ^ F < B ^ F + (B - 1) * B ^ F := by omega
      _ = B ^ F * B := by
        rw [Nat.sub_mul, one_mul, mul_comm B (B ^ F)]
        have : B ^ F ≤ B ^ F * B := Nat.le_mul_of_pos_right _ (by omega)
        omega

theorem digit_extract (B : Nat) (c : Nat → Nat) : ∀ F, (∀ i < F, c i < B) → ∀ g < F,
    (∑ i ∈ Finset.range F, c i * B ^ i) / B ^ g % B = c g
  | 0, _, g, hg => absurd hg (by omega)
  | F + 1, h, g, hg => by
    have hB : 0 < B := by have := h 0 (by omega); omega
    rw [Finset.sum_range_succ]
    by_cases hgF : g = F
    · subst hgF
      have hlt := digits_sum_lt B c g (fun i hi => h i (by omega))
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hB), Nat.div_eq_of_lt hlt, zero_add,
        Nat.mod_eq_of_lt (h g (by omega))]
    · have hg' : g < F := by omega
      have hsplit : c F * B ^ F = (c F * B ^ (F - g - 1) * B) * B ^ g := by
        rw [mul_assoc, mul_assoc, ← pow_succ', ← pow_add]; congr 2; omega
      rw [hsplit, Nat.add_mul_div_right _ _ (Nat.pow_pos hB), Nat.add_mul_mod_self_right]
      exact digit_extract B c F (fun i hi => h i (by omega)) g hg'

/-- Signed (balanced) digits. -/
theorem bal_extract (B : Nat) (hB : 0 < B) (c : Nat → Int) (F : Nat)
    (hc : ∀ i < F, -((B / 2 : Nat) : Int) ≤ c i ∧ c i < ((B - B / 2 : Nat) : Int)) (g : Nat) (hg : g < F) :
    c g = (((∑ i ∈ Finset.range F, c i * (B : Int) ^ i) + ∑ i ∈ Finset.range F, ((B / 2 : Nat) : Int) * (B : Int) ^ i).toNat
        / B ^ g % B : Nat) - ((B / 2 : Nat) : Int) := by
  set d : Nat → Nat := fun i => (c i + ((B / 2 : Nat) : Int)).toNat with hd
  have hdc : ∀ i < F, (d i : Int) = c i + ((B / 2 : Nat) : Int) := by
    intro i hi; simp only [hd]; rw [Int.toNat_of_nonneg (by have := (hc i hi).1; omega)]
  have hdB : ∀ i < F, d i < B := by
    intro i hi; have := hdc i hi; have := (hc i hi).2; omega
  have hsum : (∑ i ∈ Finset.range F, c i * (B : Int) ^ i) + ∑ i ∈ Finset.range F, ((B / 2 : Nat) : Int) * (B : Int) ^ i
      = ((∑ i ∈ Finset.range F, d i * B ^ i : Nat) : Int) := by
    rw [← Finset.sum_add_distrib, Nat.cast_sum]
    apply Finset.sum_congr rfl; intro i hi
    rw [Nat.cast_mul, Nat.cast_pow, hdc i (Finset.mem_range.mp hi)]; ring
  rw [hsum, Int.toNat_natCast, digit_extract B d F hdB g hg, hdc g hg]; ring

theorem sum_range_mul {M : Type} [AddCommMonoid M] (g : Nat → M) (b : Nat) : ∀ a,
    ∑ i ∈ Finset.range (a * b), g i = ∑ p ∈ Finset.range a, ∑ q ∈ Finset.range b, g (p * b + q)
  | 0 => by simp
  | a + 1 => by
    rw [Nat.succ_mul, Finset.sum_range_add, sum_range_mul g b a, Finset.sum_range_succ]

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
