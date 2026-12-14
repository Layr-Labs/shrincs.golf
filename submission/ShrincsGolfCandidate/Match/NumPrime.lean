import ShrincsGolfCandidate.Match.NumSheet
import ShrincsGolfCandidate.S2795.RedFieldLucas
import Mathlib.LinearAlgebra.Vandermonde
/-! The modulus `PF` of the chain starts is prime. PF = 135 * 2^121 - 7 of 2758; certificate from `lucas_s2758.txt`. -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000
namespace Match2769
open ShrincsGolfCandidate.S2795.Red
private theorem prime_0 : Nat.Prime 33863831 :=
  prime_of_lucasOk (a := 14) (qs := [2, 5, 7, 11, 13, 17, 199])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
private theorem prime_1 : Nat.Prime 1683683761 :=
  prime_of_lucasOk (a := 13) (qs := [2, 2, 2, 2, 3, 5, 11, 109, 5851])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
private theorem prime_2 : Nat.Prime 2706323 :=
  prime_of_lucasOk (a := 2) (qs := [2, 19, 229, 311])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
private theorem prime_3 : Nat.Prime 5169076931 :=
  prime_of_lucasOk (a := 2) (qs := [2, 5, 191, 2706323])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, prime_2, by simp⟩) (by decide +kernel)
private theorem prime_4 : Nat.Prime 76108586129 :=
  prime_of_lucasOk (a := 3) (qs := [2, 2, 2, 2, 179, 307, 86561])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
private theorem prime_5 : Nat.Prime 152217172259 :=
  prime_of_lucasOk (a := 2) (qs := [2, 76108586129])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, prime_4, by simp⟩) (by decide +kernel)
theorem prime_PF : Nat.Prime PF :=
  prime_of_lucasOk (a := 3) (qs := [2, 2, 2, 33863831, 1683683761, 5169076931, 152217172259])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, prime_0, prime_1, prime_3, prime_5, by simp⟩) (by decide +kernel)

/-! The field of the final round's seeds is different from the chain
field. Each Lucas check below uses powers modulo a single prime. -/
open ShrincsGolfCandidate.S2769 (P_D)

private theorem primeD_10253 : Nat.Prime 10253 :=
  prime_of_lucasOk (a := 2) (qs := [2, 2, 11, 233])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩)
    (by decide +kernel)
private theorem primeD_29333 : Nat.Prime 29333 :=
  prime_of_lucasOk (a := 2) (qs := [2, 2, 7333])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by simp⟩)
    (by decide +kernel)
private theorem primeD_4454477 : Nat.Prime 4454477 :=
  prime_of_lucasOk (a := 2) (qs := [2, 2, 13, 17, 5039])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩)
    (by decide +kernel)
private theorem primeD_957119 : Nat.Prime 957119 :=
  prime_of_lucasOk (a := 7) (qs := [2, 373, 1283])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by simp⟩)
    (by decide +kernel)
private theorem primeD_42113237 : Nat.Prime 42113237 :=
  prime_of_lucasOk (a := 2) (qs := [2, 2, 11, 957119])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, primeD_957119, by simp⟩)
    (by decide +kernel)
private theorem primeD_13147 : Nat.Prime 13147 :=
  prime_of_lucasOk (a := 2) (qs := [2, 3, 7, 313])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩)
    (by decide +kernel)
private theorem primeD_21821 : Nat.Prime 21821 :=
  prime_of_lucasOk (a := 2) (qs := [2, 2, 5, 1091])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩)
    (by decide +kernel)
private theorem primeD_62826870453001 : Nat.Prime 62826870453001 :=
  prime_of_lucasOk (a := 11) (qs := [2, 2, 2, 3, 5, 5, 5, 73, 13147, 21821])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, primeD_13147, primeD_21821, by simp⟩)
    (by decide +kernel)
private def factorsD := [2, 2, 2, 2, 2, 3, 10253, 29333, 4454477, 42113237, 62826870453001]
private theorem primesD : ∀ q ∈ factorsD, Nat.Prime q := by
  simp only [factorsD, List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    primeD_10253, primeD_29333, primeD_4454477, primeD_42113237, primeD_62826870453001, by simp⟩
private theorem lucasD : lucasOk P_D 5 factorsD = true := by decide +kernel
theorem prime_PD : Nat.Prime P_D := prime_of_lucasOk primesD lucasD

private theorem lucas_order {p a : Nat} {qs : List Nat} (hq : ∀ q ∈ qs, q.Prime)
    (h : lucasOk p a qs = true) : orderOf (a : ZMod p) = p - 1 := by
  simp only [lucasOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, hp⟩, hb⟩, h3⟩, h4⟩ := h
  have one : ∀ e, e < 2 ^ 130 → (powModGo p 130 a e 1 % p = 1 ↔ (a : ZMod p) ^ e = 1) := by
    intro e he
    have hc := powModGo_cast p 130 a e 1 he
    rw [Nat.cast_one, one_mul] at hc
    rw [← hc, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt h1]
  refine orderOf_eq_of_pow_and_pow_div_prime (tsub_pos_of_lt h1) ((one _ hb).mp h3) ?_
  intro q hqp hqd
  rw [← hp] at hqd
  obtain ⟨r, hr, hd⟩ := (Nat.Prime.prime hqp).dvd_prod_iff.mp hqd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hqp (hq r hr)).mp hd
  exact fun hc => h4 q hr ((one _ (lt_of_le_of_lt (Nat.div_le_self _ _) hb)).mpr hc)

theorem generator_PD : orderOf (5 : ZMod P_D) = P_D - 1 := by
  simpa only [Nat.cast_ofNat] using lucas_order primesD lucasD
end Match2769

namespace ShrincsGolfCandidate.S2769.Red.Newton

/-! The transpose argument eliminates the binomial coefficients one
power at a time, then applies the ordinary Vandermonde determinant. -/
variable {p n : Nat} [Fact p.Prime]

private theorem column (x k : Nat) :
    (x : ZMod p) * x.choose k =
      (k + 1 : ZMod p) * x.choose (k + 1) + k * (x.choose k : ZMod p) := by
  have e := Nat.add_one_mul_choose_eq x k
  rw [Nat.choose_succ_succ'] at e
  have ee := congrArg (Nat.cast : Nat → ZMod p) e
  push_cast at ee
  linear_combination ee

theorem rank (x : Fin n → Nat) (hx : Function.Injective fun i => (x i : ZMod p)) :
    Function.Bijective (fun (a : Fin n → ZMod p) (i : Fin n) =>
      ∑ j : Fin n, ((x i).choose j.val : ZMod p) * a j) := by
  let B : Matrix (Fin n) (Fin n) (ZMod p) := Matrix.of fun i j => ((x i).choose j.val : ZMod p)
  change Function.Bijective B.mulVec
  rw [← Finite.injective_iff_bijective, Matrix.mulVec_injective_iff_isUnit,
    ← Matrix.isUnit_transpose, ← Matrix.mulVec_injective_iff_isUnit]
  intro a b hab
  have step : ∀ (m j : Nat), m + j < n →
      (∑ i, (x i : ZMod p) ^ m * (x i).choose j * a i) =
      (∑ i, (x i : ZMod p) ^ m * (x i).choose j * b i) := by
    intro m
    induction m with
    | zero =>
      intro j hj
      simpa only [pow_zero, one_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, B,
        Matrix.of_apply] using congrFun hab ⟨j, by omega⟩
    | succ m ih =>
      intro j hj
      have split (u : Fin n → ZMod p) :
          (∑ i, (x i : ZMod p) ^ (m+1) * (x i).choose j * u i) =
          (j + 1 : ZMod p) * (∑ i, (x i : ZMod p) ^ m * (x i).choose (j+1) * u i) +
          j * (∑ i, (x i : ZMod p) ^ m * (x i).choose j * u i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_succ, mul_assoc ((x i : ZMod p) ^ m), column]
        ring
      rw [split, split, ih (j+1) (by omega), ih j (by omega)]
  have hu : IsUnit (Matrix.vandermonde fun i => (x i : ZMod p)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      (Matrix.det_vandermonde_ne_zero_iff.mpr hx))
  apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_transpose _).mpr hu)
  funext j
  simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
    Nat.choose_zero_right, Nat.cast_one, mul_one] using step j.val 0 (by omega)

local instance fieldD : Fact P_D.Prime := ⟨Match2769.prime_PD⟩

/-- The suffix starting with difference of order k. -/
def series (x : Nat) : Nat → List Nat → ZMod P_D
  | _, [] => 0
  | k, d :: ds => (x.choose k : ZMod P_D) * d + series x (k+1) ds

private def prev (x : Nat) : Nat → ZMod P_D
  | 0 => 0
  | k + 1 => x.choose k

private theorem next (x k : Nat) :
    ((x+1).choose k : ZMod P_D) = (x.choose k : ZMod P_D) + prev x k := by
  cases k with
  | zero => simp [prev]
  | succ k => rw [Nat.choose_succ_succ, Nat.cast_add, prev, add_comm]

private theorem shift (x : Nat) : ∀ (k : Nat) (ds : List Nat),
    series x k (diffStep ds) + prev x k * ds.headD 0 = series (x+1) k ds
  | _, [] => by simp [series, diffStep]
  | k, [d] => by simp only [series, diffStep, List.headD_cons, next]; ring
  | k, d :: e :: ds => by
    have ih := shift x (k+1) (e :: ds)
    rw [List.headD_cons, prev] at ih
    rw [diffStep, series, ZMod.natCast_mod, Nat.cast_add, List.headD_cons, series, next, ← ih]
    ring

private theorem high_zero (k : Nat) (ds : List Nat) : series 0 (k+1) ds = 0 := by
  induction ds generalizing k with
  | nil => rfl
  | cons d ds ih => simp [series, ih]

theorem eval (x : Nat) (ds : List Nat) :
    (((diffStep^[x] ds).headD 0 : Nat) : ZMod P_D) = series x 0 ds := by
  induction x generalizing ds with
  | zero => cases ds <;> simp [series, high_zero]
  | succ x ih =>
    rw [Function.iterate_succ_apply, ih, ← shift, prev, zero_mul, add_zero]

theorem series_ofFn (x : Nat) (k : Nat) (a : Fin n → Nat) :
    series x k (List.ofFn a) = ∑ j : Fin n, (x.choose (k+j.val) : ZMod P_D) * a j := by
  induction n generalizing k with
  | zero => simp [series]
  | succ n ih =>
    rw [List.ofFn_succ, series, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

private theorem diff_range (ds : List Nat) (h : ∀ d ∈ ds, d < P_D) :
    ∀ d ∈ diffStep ds, d < P_D := by
  induction ds with
  | nil => simp [diffStep]
  | cons a ds ih =>
    cases ds with
    | nil => exact h
    | cons b ds =>
      rw [diffStep, List.forall_mem_cons]
      exact ⟨Nat.mod_lt _ Match2769.prime_PD.pos, ih (fun d hd => h d (List.mem_cons_of_mem _ hd))⟩

theorem seed_range (xs : List (BitVec 256)) : ∀ d ∈ seedDiffs xs, d < P_D := by
  intro d hd
  rcases List.mem_append.mp hd with h|h
  · exact of_decide_eq_true (List.mem_filter.mp h).2
  · rw [(List.mem_replicate.mp h).2]
    exact Match2769.prime_PD.pos

/-- Exact evaluation of the row written by the signer, at every valid offset. -/
theorem seed_at : ∀ (n x : Nat) (ds : List Nat), x < n → (∀ d ∈ ds, d < P_D) →
    (seedRow n ds)[x]? = some (seedNode (BitVec.ofNat 128 (series x 0 ds).val))
  | 0, _, _, h, _ => by omega
  | n+1, 0, ds, _, h => by
    have hd : ds.headD 0 < P_D := by
      cases ds with
      | nil => exact Match2769.prime_PD.pos
      | cons a as => exact h a (by simp)
    rw [← eval, Function.iterate_zero_apply, ZMod.val_natCast, Nat.mod_eq_of_lt hd]
    cases n <;> rfl
  | 1, _+1, _, h, _ => by omega
  | n+2, x+1, ds, h, hd => by
    rw [seedRow, List.getElem?_cons_succ, seed_at (n+1) x _ (by omega) (diff_range _ hd),
      ← shift, prev, zero_mul, add_zero]

/-- At up to 125 distinct seed indices the low differences have full rank.
Any fixed higher differences contribute only the translation b. -/
theorem low_bijective (x : Fin n → Fin 2048) (hx : Function.Injective x)
    (b : Fin n → ZMod P_D) :
    Function.Bijective (fun (a : Fin n → ZMod P_D) (i : Fin n) =>
      (∑ j : Fin n, ((x i).val.choose j.val : ZMod P_D) * a j) + b i) := by
  have ht : Function.Injective fun i => ((x i).val : ZMod P_D) := by
    intro i j e
    have lt (i) : (x i).val < P_D := (x i).isLt.trans (by decide)
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt i), Nat.mod_eq_of_lt (lt j)] at e
    exact hx (Fin.ext e)
  exact (Equiv.addRight b).bijective.comp (rank (p := P_D) (fun i => (x i).val) ht)

theorem series_append (x k : Nat) (a b : List Nat) :
    series x k (a ++ b) = series x k a + series x (k+a.length) b := by
  induction a generalizing k with
  | nil => simp [series]
  | cons d ds ih =>
    rw [List.cons_append, series, series, ih, add_assoc (_ : ZMod P_D), List.length_cons,
      show k + 1 + ds.length = k + (ds.length + 1) by omega]

/-- With the high difference fixed (zero after a single rejection), the
first 125 differences determine any 125 distinct evaluations bijectively. -/
theorem first125 (x : Fin 125 → Fin 2048) (hx : Function.Injective x) (hi : Nat) :
    Function.Bijective (fun (a : Fin 125 → ZMod P_D) i =>
      series (x i).val 0 (List.ofFn (fun j => (a j).val) ++ [hi])) := by
  simp only [series_append, List.length_ofFn, Nat.zero_add, series_ofFn, ZMod.natCast_zmod_val]
  exact low_bijective x hx (fun i => series (x i).val 125 [hi])

end ShrincsGolfCandidate.S2769.Red.Newton
