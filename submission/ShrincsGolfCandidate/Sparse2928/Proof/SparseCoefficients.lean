import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

namespace ShrincsGolfCandidate.Sparse2928.Coeff
open scoped BigOperators

def base : Nat := 4294967296
def geom (d : Nat) : Nat := ((1 <<< (32*d)) - 1) / (base-1)
def coeff (v x : Nat) : Nat := (x >>> (32*v)) % base

theorem geom_eq_sum (d : Nat) : geom d = ∑ i : Fin d, base^i.val := by
  rw [Fin.sum_univ_eq_sum_range, Nat.geomSum_eq (by decide : 2 ≤ base)]
  simp only [geom, Nat.shiftLeft_eq, one_mul, pow_mul]
  rfl

theorem coeff_eq (v x : Nat) : coeff v x = x / base^v % base := by
  rw [coeff, Nat.shiftRight_eq_div_pow, pow_mul]
  rfl

/-- Extract the coefficient of a packed generating polynomial with fewer
than `base` terms globally. This also bounds any possible carry from below. -/
theorem coeff_sum {α : Type*} (s : Finset α) (f : α → Nat) (v : Nat) (hs : s.card < base) :
    coeff v (∑ a ∈ s, base^(f a)) = (s.filter fun a => f a = v).card := by
  classical
  let lo := ∑ a ∈ s, if f a < v then base^(f a) else 0
  let mid := (s.filter fun a => f a = v).card
  let hi := ∑ a ∈ s, if v < f a then base^(f a - (v+1)) else 0
  have hb : 0 < base := by decide
  have hpow : 0 < base^v := Nat.pow_pos hb
  have hlo : lo < base^v := by
    cases v with
    | zero => simp [lo]
    | succ v =>
      calc
        lo ≤ ∑ _a ∈ s, base^v := by
          apply Finset.sum_le_sum; intro a _
          split_ifs with ha
          · exact Nat.pow_le_pow_right hb (by omega)
          · exact Nat.zero_le _
        _ = s.card * base^v := by simp
        _ < base^(v+1) := by
          rw [pow_succ, Nat.mul_comm (base^v)]; exact Nat.mul_lt_mul_of_pos_right hs (Nat.pow_pos hb)
  have hx : (∑ a ∈ s, base^(f a)) = lo + (mid + hi * base) * base^v := by
    dsimp only [lo, mid, hi]
    rw [Finset.card_filter]
    simp only [Nat.add_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rcases lt_trichotomy (f a) v with h|h|h
    · simp [h, Nat.ne_of_lt h, Nat.not_lt.mpr (Nat.le_of_lt h)]
    · simp [h]
    · have hx : f a = f a - (v+1) + (1+v) := by omega
      conv_lhs => rw [hx, pow_add, pow_add, pow_one]
      simp [h, Nat.ne_of_gt h, Nat.not_lt.mpr (Nat.le_of_lt h), Nat.mul_assoc]
  have hm : mid < base := lt_of_le_of_lt (Finset.card_filter_le _ _) hs
  rw [hx, coeff_eq, Nat.add_mul_div_right _ _ hpow, Nat.div_eq_of_lt hlo, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]

/-- Each factor selects one digit. Its bound may differ at every coordinate. -/
theorem coeff_geom_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cap : ι → Nat) (v : Nat) (hs : (∏ i, cap i) < base) :
    coeff v (∏ i, geom (cap i)) =
      (Finset.univ.filter (fun a : ∀ i, Fin (cap i) => ∑ i, (a i).val = v)).card := by
  have hx : (∏ i, geom (cap i)) = ∑ a : ∀ i, Fin (cap i), base^(∑ i, (a i).val) := by
    simp_rw [geom_eq_sum]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hx, coeff_sum]
  simpa using hs

end ShrincsGolfCandidate.Sparse2928.Coeff
