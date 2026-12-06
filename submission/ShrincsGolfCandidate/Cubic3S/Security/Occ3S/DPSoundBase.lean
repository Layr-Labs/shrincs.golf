import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore
import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalMid
import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalTerm
import ShrincsGolfCandidate.Lib.PmfUb320
import Mathlib.Tactic
import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UpwardClosureCert3

/-!
# `Cubic3S` DP Soundness Base: `avgQ`, `zipDotTail`, `binomPtsPow2`, `Wloc` & `gleaf` Soundness

Establishes the exact `ℚ` semantics and soundness lemmas for every building block in `DPCore.lean`:
1. `avgQ p n f`: exact rational expectation under `Bin(n, p)`, with `avgQ_eq_sum`, `avgQ_comm`,
   `avgQ_mono_n`, `avgQ_thin` (`Bin(Bin(n, p), q) = Bin(n, p * q)`), and `avgQ_cast_eq_avg`.
2. `div160_sound`, `mul160_sound`, `zipDotTail_eq`, `binomPtsPow2_sound`, and
   `avgQ_pow2_le_zipDotTail`.
3. `exactGLeaf_le_gleaf160` and `exactWloc_le_wloc160` connecting `LocalMid.probMidCov` and
   `LocalTerm.probTermCov` to `Wloc.wloc160Pair` and `Wloc.gleaf160`.

No `sorry`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPSound

open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalMid
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalTerm
  (probTermCov probTermCov_nonneg probTermCov_le_one probTermCov_le_lt160
   termCovCount_zero_same lt160 TERM_M_CAP)
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Wloc
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore
open scoped BigOperators

set_option maxHeartbeats 1200000

private theorem gleaf160List_length : gleaf160List.length = 17 := by decide

attribute [local irreducible] wloc160ByM lm160ByM gleaf160List bin7Row SCALE_160 SCALE_MASK

private theorem nat_le_div_ceil_mul (a d : Nat) (hd : 0 < d) :
    a ≤ ((a + (d - 1)) / d) * d := by
  have h1 := Nat.div_add_mod (a + (d - 1)) d
  have h2 := Nat.mod_lt (a + (d - 1)) hd
  rw [Nat.mul_comm] at h1
  omega

/-! ### 1. Exact Rational Binomial Expectation `avgQ` -/

/-- Exact expectation under `Bin(n, p)` in `ℚ`. -/
def avgQ (p : ℚ) : Nat → (Nat → ℚ) → ℚ
  | 0, f => f 0
  | n + 1, f => (1 - p) * avgQ p n f + p * avgQ p n (fun r => f (r + 1))

theorem avgQ_congr (p : ℚ) (n : Nat) {f g : Nat → ℚ} (h : ∀ r ≤ n, f r = g r) :
    avgQ p n f = avgQ p n g := by
  induction n generalizing f g with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    simp only [avgQ]
    rw [ih (fun r hr => h r (by omega)), ih (fun r hr => h (r + 1) (by omega))]

theorem avgQ_const (p c : ℚ) (n : Nat) : avgQ p n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [avgQ, ih]; ring

theorem avgQ_add (p : ℚ) (n : Nat) (f g : Nat → ℚ) :
    avgQ p n (fun r => f r + g r) = avgQ p n f + avgQ p n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [avgQ, ih]; ring

theorem avgQ_mul_left (p c : ℚ) (n : Nat) (f : Nat → ℚ) :
    avgQ p n (fun r => c * f r) = c * avgQ p n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [avgQ, ih]; ring

theorem avgQ_mono {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : Nat) {f g : Nat → ℚ}
    (h : ∀ r ≤ n, f r ≤ g r) : avgQ p n f ≤ avgQ p n g := by
  induction n generalizing f g with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih (fun r hr => h r (by omega))) (sub_nonneg.mpr hp1))
      (mul_le_mul_of_nonneg_left (ih (fun r hr => h (r + 1) (by omega))) hp0)

theorem avgQ_nonneg {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : Nat) {f : Nat → ℚ}
    (hf : ∀ r ≤ n, 0 ≤ f r) : 0 ≤ avgQ p n f := by
  rw [← avgQ_const p 0 n]; exact avgQ_mono hp0 hp1 n hf

theorem avgQ_le_one {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : Nat) {f : Nat → ℚ}
    (hf : ∀ r ≤ n, f r ≤ 1) : avgQ p n f ≤ 1 := by
  rw [← avgQ_const p 1 n]; exact avgQ_mono hp0 hp1 n hf

theorem avgQ_comm (p q : ℚ) (m n : Nat) (f : Nat → Nat → ℚ) :
    avgQ p m (fun a => avgQ q n (fun b => f a b)) =
    avgQ q n (fun b => avgQ p m (fun a => f a b)) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    simp only [avgQ, ih]
    rw [← avgQ_mul_left q (1 - p), ← avgQ_mul_left q p, ← avgQ_add]

theorem avgQ_le_avgQ_succ {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : Nat) {f : Nat → ℚ}
    (hf : ∀ r ≤ n, f r ≤ f (r + 1)) : avgQ p n f ≤ avgQ p (n + 1) f := by
  simp only [avgQ]
  have h1 : avgQ p n f ≤ avgQ p n (fun r => f (r + 1)) := avgQ_mono hp0 hp1 n hf
  have : avgQ p n f = (1 - p) * avgQ p n f + p * avgQ p n f := by ring
  linarith [mul_le_mul_of_nonneg_left h1 hp0]

theorem avgQ_mono_n {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : Nat → ℚ}
    (hf : Monotone f) {n n' : Nat} (hle : n ≤ n') : avgQ p n f ≤ avgQ p n' f := by
  induction hle with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (avgQ_le_avgQ_succ hp0 hp1 _ (fun r _ => hf (Nat.le_succ r)))

/-- **Exact Binomial Thinning**: `Bin(Bin(n, p), q) = Bin(n, p * q)`. -/
theorem avgQ_thin (p q : ℚ) (n : Nat) (f : Nat → ℚ) :
    avgQ p n (fun k => avgQ q k f) = avgQ (p * q) n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [avgQ]
    have hstep : avgQ p n (fun r => (1 - q) * avgQ q r f + q * avgQ q r (fun s => f (s + 1))) =
        (1 - q) * avgQ p n (fun r => avgQ q r f) + q * avgQ p n (fun r => avgQ q r (fun s => f (s + 1))) := by
      rw [avgQ_add, avgQ_mul_left, avgQ_mul_left]
    rw [hstep, ih f, ih (fun s => f (s + 1))]
    ring

/-- Explicit binomial PMF expansion of `avgQ p n f`. -/
theorem avgQ_eq_sum (p : ℚ) (n : Nat) (f : Nat → ℚ) :
    avgQ p n f = ∑ k ∈ Finset.range (n + 1),
      (Nat.choose n k : ℚ) * p ^ k * (1 - p) ^ (n - k) * f k := by
  induction n generalizing f with
  | zero => simp [avgQ]
  | succ n ih =>
    simp only [avgQ, ih]
    rw [Finset.mul_sum, Finset.mul_sum]
    have hL : (∑ k ∈ Finset.range (n + 1), (1 - p) * ((Nat.choose n k : ℚ) * p ^ k * (1 - p) ^ (n - k) * f k)) =
        (1 - p) ^ (n + 1) * f 0 +
        ∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : ℚ) * p ^ (k + 1) * (1 - p) ^ (n - k) * f (k + 1) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero]
      rw [add_comm]
      congr 1
      · rw [pow_succ']; ring
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k < n := Finset.mem_range.mp hk
        have hsub : n - (k + 1) + 1 = n - k := by omega
        rw [← hsub, pow_succ']; ring
    have hR : (∑ k ∈ Finset.range (n + 1), p * ((Nat.choose n k : ℚ) * p ^ k * (1 - p) ^ (n - k) * f (k + 1))) =
        (∑ k ∈ Finset.range n, (Nat.choose n k : ℚ) * p ^ (k + 1) * (1 - p) ^ (n - k) * f (k + 1)) +
        p ^ (n + 1) * f (n + 1) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_; rw [pow_succ']; ring
      · rw [pow_succ']; ring
    rw [hL, hR]
    -- Expand RHS range (n + 2) at 0 and n + 1
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, mul_one, one_mul,
      Nat.sub_zero, Nat.sub_self]
    have hmid : (∑ k ∈ Finset.range n,
        (Nat.choose (n + 1) (k + 1) : ℚ) * p ^ (k + 1) * (1 - p) ^ (n + 1 - (k + 1)) * f (k + 1)) =
      (∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : ℚ) * p ^ (k + 1) * (1 - p) ^ (n - k) * f (k + 1)) +
      (∑ k ∈ Finset.range n, (Nat.choose n k : ℚ) * p ^ (k + 1) * (1 - p) ^ (n - k) * f (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ, Nat.add_sub_add_right]
      push_cast; ring
    rw [hmid]; ring

/-- Bridge to `Lib.NegAssoc.avg` in `ℝ`. -/
theorem avgQ_cast_eq_avg (p : ℚ) (n : Nat) (f : Nat → ℚ) :
    (avgQ p n f : ℝ) = ShrincsGolfCandidate.Lib.NegAssoc.avg (p : ℝ) n (fun k => (f k : ℝ)) := by
  induction n generalizing f with
  | zero => simp [avgQ, ShrincsGolfCandidate.Lib.NegAssoc.avg]
  | succ n ih =>
    simp only [avgQ, ShrincsGolfCandidate.Lib.NegAssoc.avg, Rat.cast_add, Rat.cast_mul, Rat.cast_sub,
      Rat.cast_one, ih]; ring

/-! ### 2. Soundness of `div160`, `mul160`, `zipDotTail`, and `binomPtsPow2` -/

theorem scale160_eq : SCALE_160 = 2 ^ 160 := by unfold SCALE_160; rfl
theorem scaleMask_eq : SCALE_MASK = SCALE_160 - 1 := by unfold SCALE_MASK; rfl
theorem scale160_pos : 0 < SCALE_160 := by rw [scale160_eq]; positivity
theorem scale160_pos_q : (0 : ℚ) < (SCALE_160 : ℚ) := by exact_mod_cast scale160_pos

theorem div160_le_scale (acc : Nat) : div160 acc ≤ SCALE_160 := by
  unfold div160; dsimp only; split_ifs with h <;> [exact h; exact le_rfl]

theorem div160_sound {x : ℚ} {acc : Nat} (hx1 : x ≤ 1)
    (hacc : x ≤ (acc : ℚ) / ((SCALE_160 : ℚ) * (SCALE_160 : ℚ))) :
    x ≤ (div160 acc : ℚ) / (SCALE_160 : ℚ) := by
  unfold div160; dsimp only
  split_ifs with h
  · have hceil : acc ≤ ((SCALE_MASK + acc) >>> 160) * SCALE_160 := by
      rw [Nat.shiftRight_eq_div_pow, scaleMask_eq, ← scale160_eq, Nat.add_comm]
      exact nat_le_div_ceil_mul acc SCALE_160 scale160_pos
    have hq : (acc : ℚ) ≤ (((SCALE_MASK + acc) >>> 160 : Nat) : ℚ) * (SCALE_160 : ℚ) := by
      exact_mod_cast hceil
    have hS : (0 : ℚ) < SCALE_160 := scale160_pos_q
    calc x ≤ (acc : ℚ) / (SCALE_160 * SCALE_160) := hacc
      _ ≤ ((((SCALE_MASK + acc) >>> 160 : Nat) : ℚ) * SCALE_160) / (SCALE_160 * SCALE_160) :=
          div_le_div_of_nonneg_right hq (by positivity)
      _ = (((SCALE_MASK + acc) >>> 160 : Nat) : ℚ) / SCALE_160 := by
          field_simp
  · rw [div_self (ne_of_gt scale160_pos_q)]; exact hx1

theorem mul160_sound {x y : ℚ} {a b : Nat} (_hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx1 : x ≤ 1) (hy1 : y ≤ 1)
    (ha : x ≤ (a : ℚ) / SCALE_160) (hb : y ≤ (b : ℚ) / SCALE_160) :
    x * y ≤ (mul160 a b : ℚ) / SCALE_160 := by
  apply div160_sound (mul_le_one₀ hx1 hy0 hy1)
  have hmul : x * y ≤ ((a : ℚ) / SCALE_160) * ((b : ℚ) / SCALE_160) :=
    mul_le_mul ha hb hy0 (by positivity)
  simpa [Nat.cast_mul, div_mul_div_comm] using hmul

/-- Exact sum identity for `zipDotTail` (places `vs.getD k SCALE_160` on the left of `*` so
    Lean's kernel never reduces `Nat.mul x (2^160)` when `vs = []`). -/
theorem zipDotTail_eq (ps vs : List Nat) (acc : Nat) :
    zipDotTail ps vs acc =
      acc + ∑ k ∈ Finset.range ps.length, vs.getD k SCALE_160 * ps.getD k 0 := by
  induction ps generalizing vs acc with
  | nil =>
    change acc = acc + ∑ k ∈ Finset.range 0, _
    simp
  | cons p ps ih =>
    cases vs with
    | nil =>
      have h1 : zipDotTail (p :: ps) [] acc = zipDotTail ps [] (acc + SCALE_160 * p) := rfl
      rw [h1, ih, List.length_cons, Finset.sum_range_succ']
      have h2 : ∀ k, ([] : List Nat).getD (k + 1) SCALE_160 * (p :: ps).getD (k + 1) 0 =
          ([] : List Nat).getD k SCALE_160 * ps.getD k 0 := fun _ => rfl
      have h3 : ([] : List Nat).getD 0 SCALE_160 * (p :: ps).getD 0 0 = SCALE_160 * p := rfl
      rw [h3, Finset.sum_congr rfl (fun k _ => h2 k), Nat.add_assoc, Nat.add_comm (SCALE_160 * p)]
    | cons v vs =>
      have h1 : zipDotTail (p :: ps) (v :: vs) acc = zipDotTail ps vs (acc + p * v) := rfl
      rw [h1, ih, List.length_cons, Finset.sum_range_succ']
      have h2 : ∀ k, (v :: vs).getD (k + 1) SCALE_160 * (p :: ps).getD (k + 1) 0 =
          vs.getD k SCALE_160 * ps.getD k 0 := fun _ => rfl
      have h3 : (v :: vs).getD 0 SCALE_160 * (p :: ps).getD 0 0 = v * p := rfl
      rw [h3, Finset.sum_congr rfl (fun k _ => h2 k), Nat.mul_comm p v, Nat.add_assoc, Nat.add_comm (v * p)]

/-- Helper: per-entry upper bound for `binomPtsPow2`. -/
private theorem binomPtsPow2_val_bound (n sh raw : Nat) :
    SCALE_160 * raw ≤
      (if sh * n ≤ 160 then raw <<< (160 - sh * n)
       else divCeilPow2 raw (sh * n - 160)) * 2 ^ (sh * n) := by
  by_cases hle : sh * n ≤ 160
  · rw [if_pos hle, Nat.shiftLeft_eq]
    have hsc : SCALE_160 = 2 ^ (160 - sh * n) * 2 ^ (sh * n) := by
      rw [scale160_eq, ← pow_add, Nat.sub_add_cancel hle]
    rw [hsc]; ring_nf; exact le_rfl
  · rw [if_neg hle]
    unfold divCeilPow2
    have hpos : sh * n - 160 ≠ 0 := by omega
    simp only [beq_iff_eq, hpos, ↓reduceIte, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul]
    have hd_pos : 0 < 2 ^ (sh * n - 160) := by positivity
    have hceil := nat_le_div_ceil_mul raw (2 ^ (sh * n - 160)) hd_pos
    have hpow2 : 2 ^ (sh * n) = SCALE_160 * 2 ^ (sh * n - 160) := by
      rw [scale160_eq, ← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow2, Nat.add_comm (2 ^ (sh * n - 160) - 1) raw]
    calc SCALE_160 * raw
        ≤ SCALE_160 * (((raw + (2 ^ (sh * n - 160) - 1)) / 2 ^ (sh * n - 160)) * 2 ^ (sh * n - 160)) :=
          Nat.mul_le_mul_left _ hceil
      _ = ((raw + (2 ^ (sh * n - 160) - 1)) / 2 ^ (sh * n - 160)) * (SCALE_160 * 2 ^ (sh * n - 160)) := by
          ring

/-- Exact specification of `binomPtsPow2.go` (proves length and per-entry upper bound). -/
private theorem binomPtsPow2_go_spec (n sh : Nat) :
    ∀ (rem k c powB : Nat) (acc : List Nat),
      k = rem → k ≤ n → c = Nat.choose n k → powB = ((1 <<< sh) - 1) ^ (n - k) →
      (binomPtsPow2.go n ((1 <<< sh) - 1) (sh * n) k rem c powB acc).length = rem + 1 + acc.length ∧
      (∀ j, j ≤ rem →
        let raw := Nat.choose n j * ((1 <<< sh) - 1) ^ (n - j)
        let entry := (binomPtsPow2.go n ((1 <<< sh) - 1) (sh * n) k rem c powB acc).getD j 0
        SCALE_160 * raw ≤ entry * 2 ^ (sh * n)) ∧
      (∀ j, j < acc.length →
        (binomPtsPow2.go n ((1 <<< sh) - 1) (sh * n) k rem c powB acc).getD (rem + 1 + j) 0 =
          acc.getD j 0) := by
  intro rem
  induction rem with
  | zero =>
    intro k c powB acc hk hkn hc hpow
    subst hk hc hpow
    have hval := binomPtsPow2_val_bound n sh (Nat.choose n 0 * ((1 <<< sh) - 1) ^ (n - 0))
    refine ⟨by simp [binomPtsPow2.go, Nat.add_comm], ?_, ?_⟩
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simpa [binomPtsPow2.go] using hval
    · intro j _
      simp [binomPtsPow2.go, Nat.add_comm]
  | succ rem' ih =>
    intro k c powB acc hk hkn hc hpow
    subst hk hc hpow
    have hcNext : Nat.choose n (rem' + 1) * (rem' + 1) / (n - (rem' + 1) + 1) = Nat.choose n rem' := by
      have hden : n - (rem' + 1) + 1 = n - rem' := by omega
      have hpos : 0 < n - rem' := by omega
      rw [hden]
      have hid : Nat.choose n (rem' + 1) * (rem' + 1) = Nat.choose n rem' * (n - rem') := by
        have h1 := Nat.choose_succ_right_eq n rem'
        linarith
      rw [hid, Nat.mul_div_cancel _ hpos]
    have hpowNext : ((1 <<< sh) - 1) ^ (n - (rem' + 1)) * ((1 <<< sh) - 1) =
        ((1 <<< sh) - 1) ^ (n - rem') := by
      rw [← pow_succ, show n - (rem' + 1) + 1 = n - rem' by omega]
    set curVal := if sh * n ≤ 160 then
        (Nat.choose n (rem' + 1) * ((1 <<< sh) - 1) ^ (n - (rem' + 1))) <<< (160 - sh * n)
      else divCeilPow2 (Nat.choose n (rem' + 1) * ((1 <<< sh) - 1) ^ (n - (rem' + 1))) (sh * n - 160)
    have hcur : SCALE_160 * (Nat.choose n (rem' + 1) * ((1 <<< sh) - 1) ^ (n - (rem' + 1))) ≤
        curVal * 2 ^ (sh * n) :=
      binomPtsPow2_val_bound n sh _
    have hrec := ih rem' (Nat.choose n rem') (((1 <<< sh) - 1) ^ (n - rem')) (curVal :: acc)
      rfl (by omega) rfl rfl
    have hstep : binomPtsPow2.go n ((1 <<< sh) - 1) (sh * n) (rem' + 1) (rem' + 1)
        (Nat.choose n (rem' + 1)) (((1 <<< sh) - 1) ^ (n - (rem' + 1))) acc =
        binomPtsPow2.go n ((1 <<< sh) - 1) (sh * n) rem' rem'
        (Nat.choose n rem') (((1 <<< sh) - 1) ^ (n - rem')) (curVal :: acc) := by
      simp only [binomPtsPow2.go, Nat.add_sub_cancel, hcNext, hpowNext, curVal]
    rw [hstep]
    refine ⟨by rw [hrec.1]; simp; omega, ?_, ?_⟩
    · intro j hj
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · exact hrec.2.1 j (by omega)
      · have hacc0 := hrec.2.2 0 (by simp)
        simp only [Nat.add_zero, List.getD_cons_zero] at hacc0
        rw [hacc0]; exact hcur
    · intro j hj
      have haccj := hrec.2.2 (j + 1) (by simp; omega)
      simp only [List.getD_cons_succ, show rem' + 1 + (j + 1) = rem' + 1 + 1 + j by omega] at haccj
      exact haccj

theorem binomPtsPow2_length (n sh : Nat) : (binomPtsPow2 n sh).length = n + 1 := by
  unfold binomPtsPow2
  have h := (binomPtsPow2_go_spec n sh n n 1 1 [] rfl le_rfl (by simp) (by simp)).1
  simpa using h

theorem binomPtsPow2_sound (n sh k : Nat) (_hsh : 1 ≤ sh) (hkn : k ≤ n) :
    (Nat.choose n k : ℚ) * (1 / (2 ^ sh : ℚ)) ^ k * (1 - 1 / (2 ^ sh : ℚ)) ^ (n - k) ≤
      ((binomPtsPow2 n sh).getD k 0 : ℚ) / (SCALE_160 : ℚ) := by
  have hnat := (binomPtsPow2_go_spec n sh n n 1 1 [] rfl le_rfl (by simp) (by simp)).2.1 k hkn
  dsimp only at hnat
  have hsh_eq : (1 <<< sh) - 1 = 2 ^ sh - 1 := by rw [Nat.shiftLeft_eq, one_mul]
  have hgo_eq : binomPtsPow2.go n ((1 <<< sh) - 1) (sh * n) n n 1 1 [] = binomPtsPow2 n sh := rfl
  rw [hgo_eq, hsh_eq] at hnat
  have h1sub : (1 : ℚ) - 1 / (2 ^ sh : ℚ) = ((2 ^ sh - 1 : Nat) : ℚ) / (2 ^ sh : ℚ) := by
    have hge : 1 ≤ 2 ^ sh := Nat.one_le_two_pow
    rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    field_simp
  rw [h1sub]
  have hpow : ((2 ^ sh : ℚ) ^ k) * ((2 ^ sh : ℚ) ^ (n - k)) = (2 ^ (sh * n) : ℚ) := by
    rw [← pow_add, Nat.add_sub_cancel' hkn, ← pow_mul]
  have hlhs : (Nat.choose n k : ℚ) * (1 / (2 ^ sh : ℚ)) ^ k * (((2 ^ sh - 1 : Nat) : ℚ) / (2 ^ sh : ℚ)) ^ (n - k) =
      ((Nat.choose n k * (2 ^ sh - 1) ^ (n - k) : Nat) : ℚ) / (2 ^ (sh * n) : ℚ) := by
    rw [one_div_pow, div_pow, ← hpow]; push_cast; ring
  rw [hlhs, div_le_div_iff₀ (by positivity) scale160_pos_q]
  have hq : (SCALE_160 : ℚ) * ((Nat.choose n k * (2 ^ sh - 1) ^ (n - k) : Nat) : ℚ) ≤
      ((binomPtsPow2 n sh).getD k 0 : ℚ) * (2 ^ (sh * n) : ℚ) := by exact_mod_cast hnat
  linarith

/-- **Master `avgQ` → `zipDotTail` Soundness**:
    bounds `avgQ (1 / 2^sh) n f` directly by `div160 (zipDotTail (binomPtsPow2 n sh) vs 0) / 2^160`. -/
theorem avgQ_pow2_le_zipDotTail (n sh : Nat) (hsh : 1 ≤ sh) {f : Nat → ℚ} {vs : List Nat}
    (hf0 : ∀ k ≤ n, 0 ≤ f k) (hf1 : ∀ k ≤ n, f k ≤ 1)
    (hvs : ∀ k ≤ n, f k ≤ (vs.getD k SCALE_160 : ℚ) / SCALE_160) :
    avgQ (1 / (2 ^ sh : ℚ)) n f ≤
      (div160 (zipDotTail (binomPtsPow2 n sh) vs 0) : ℚ) / SCALE_160 := by
  have hp0 : (0 : ℚ) ≤ 1 / (2 ^ sh : ℚ) := by positivity
  have hp1 : 1 / (2 ^ sh : ℚ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_two_pow
  apply div160_sound (avgQ_le_one hp0 hp1 n hf1)
  rw [avgQ_eq_sum, zipDotTail_eq, Nat.zero_add, binomPtsPow2_length]
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hp_le := binomPtsPow2_sound n sh k hsh hkn
  have hv_le := hvs k hkn
  have hmul : (Nat.choose n k : ℚ) * (1 / (2 ^ sh : ℚ)) ^ k * (1 - 1 / (2 ^ sh : ℚ)) ^ (n - k) * f k ≤
      (((binomPtsPow2 n sh).getD k 0 : ℚ) / SCALE_160) * ((vs.getD k SCALE_160 : ℚ) / SCALE_160) :=
    mul_le_mul hp_le hv_le (hf0 k hkn) (by positivity)
  simpa [Nat.cast_mul, div_mul_div_comm, mul_comm] using hmul

/-! ### 3. Exact `gleaf160` and `wloc160` Soundness -/

def exactGLeaf (m : Nat) : ℚ :=
  avgQ (1 / 4) m (fun v => probTermCov 0 m v)

theorem exactGLeaf_nonneg (m : Nat) : 0 ≤ exactGLeaf m :=
  avgQ_nonneg (by norm_num) (by norm_num) m fun v _ => probTermCov_nonneg 0 m v

theorem exactGLeaf_le_one (m : Nat) : exactGLeaf m ≤ 1 :=
  avgQ_le_one (by norm_num) (by norm_num) m fun v _ => probTermCov_le_one 0 m v

theorem exactGLeaf_le_gleaf160 (m : Nat) :
    exactGLeaf m ≤ (gleaf160 m : ℚ) / SCALE_160 := by
  by_cases hm : m ≤ 16
  · have hok := List.all_eq_true.mp gleaf160_ok m (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    have hnat : gleafNum m ≤ gleaf160 m * 4 ^ m := by
      have hsh := hok.1
      rw [Nat.shiftLeft_eq, show 2 ^ (2 * m) = 4 ^ m by rw [pow_mul]; norm_num] at hsh
      exact hsh
    have hfold : ∀ (n : Nat) (g : Nat → Nat),
        (List.range n).foldl (fun acc i => acc + g i) 0 = ∑ i ∈ Finset.range n, g i := by
      intro n g
      induction n with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; rfl
    have hnum_eq : gleafNum m = ∑ v ∈ Finset.range m, Nat.choose m (v + 1) * 3 ^ (m - (v + 1)) * lt160 m (v + 1) := by
      unfold gleafNum; exact hfold m _
    unfold exactGLeaf
    rw [avgQ_eq_sum, Finset.sum_range_succ']
    have hz : probTermCov 0 m 0 = 0 := by
      unfold probTermCov; rw [termCovCount_zero_same]; simp
    rw [hz, mul_zero, add_zero]
    have hbound : (∑ v ∈ Finset.range m,
        (Nat.choose m (v + 1) : ℚ) * (1 / 4 : ℚ) ^ (v + 1) * (1 - 1 / 4 : ℚ) ^ (m - (v + 1)) * probTermCov 0 m (v + 1)) ≤
      (gleafNum m : ℚ) / ((4 ^ m : ℚ) * SCALE_160) := by
      rw [hnum_eq, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun v hv => ?_
      have hvm : v + 1 ≤ m := by have := Finset.mem_range.mp hv; omega
      have hlt : probTermCov 0 m (v + 1) ≤ (lt160 m (v + 1) : ℚ) / SCALE_160 := by
        have hS : LocalTerm.SCALE_160 = SCALE_160 := by unfold LocalTerm.SCALE_160 SCALE_160; rfl
        rw [← hS]; exact probTermCov_le_lt160 0 m (v + 1) hvm
      have hcoef : (Nat.choose m (v + 1) : ℚ) * (1 / 4 : ℚ) ^ (v + 1) * (1 - 1 / 4 : ℚ) ^ (m - (v + 1)) =
          ((Nat.choose m (v + 1) * 3 ^ (m - (v + 1)) : Nat) : ℚ) / (4 ^ m : ℚ) := by
        have h34 : (1 : ℚ) - 1 / 4 = 3 / 4 := by norm_num
        rw [h34, one_div_pow, div_pow]
        have h4 : (4 : ℚ) ^ (v + 1) * (4 : ℚ) ^ (m - (v + 1)) = 4 ^ m := by
          rw [← pow_add, Nat.add_sub_cancel' hvm]
        push_cast; rw [← h4]; ring
      rw [hcoef]
      calc ((Nat.choose m (v + 1) * 3 ^ (m - (v + 1)) : Nat) : ℚ) / 4 ^ m * probTermCov 0 m (v + 1)
          ≤ ((Nat.choose m (v + 1) * 3 ^ (m - (v + 1)) : Nat) : ℚ) / 4 ^ m * ((lt160 m (v + 1) : ℚ) / SCALE_160) :=
            mul_le_mul_of_nonneg_left hlt (by positivity)
        _ = ((Nat.choose m (v + 1) * 3 ^ (m - (v + 1)) * lt160 m (v + 1) : Nat) : ℚ) / (4 ^ m * SCALE_160) := by
            push_cast; ring
    calc _ ≤ (gleafNum m : ℚ) / (4 ^ m * SCALE_160) := hbound
      _ ≤ ((gleaf160 m * 4 ^ m : Nat) : ℚ) / (4 ^ m * SCALE_160) := by
          exact div_le_div_of_nonneg_right (by exact_mod_cast hnat) (by positivity)
      _ = (gleaf160 m : ℚ) / SCALE_160 := by push_cast; field_simp
  · have hgl : gleaf160 m = SCALE_160 := by
      unfold gleaf160
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [gleaf160List_length]; omega)]
      rfl
    rw [hgl, div_self (ne_of_gt scale160_pos_q)]
    exact exactGLeaf_le_one m

/-- Exact one-row local transition operator `E_{v ~ Bin(m, 1/8), a ~ Bin(n1, 1/8)}[probMidCov(m, v, n1 - a) * g(v + a)]`. -/
def exactWloc (m n1 : Nat) (g : Nat → ℚ) : ℚ :=
  avgQ (1 / 8) m fun v => avgQ (1 / 8) n1 fun a => probMidCov 0 m v (n1 - a) * g (v + a)

theorem exactWloc_nonneg (m n1 : Nat) {g : Nat → ℚ} (hg0 : ∀ k ≤ m + n1, 0 ≤ g k) :
    0 ≤ exactWloc m n1 g := by
  refine avgQ_nonneg (by norm_num) (by norm_num) m fun v hv =>
    avgQ_nonneg (by norm_num) (by norm_num) n1 fun a ha =>
      mul_nonneg (probMidCov_nonneg 0 m v (n1 - a)) (hg0 (v + a) (by omega))

theorem exactWloc_le_one (m n1 : Nat) {g : Nat → ℚ} (hg0 : ∀ k ≤ m + n1, 0 ≤ g k)
    (hg1 : ∀ k ≤ m + n1, g k ≤ 1) : exactWloc m n1 g ≤ 1 := by
  refine avgQ_le_one (by norm_num) (by norm_num) m fun v hv =>
    avgQ_le_one (by norm_num) (by norm_num) n1 fun a ha =>
      mul_le_one₀ (probMidCov_le_one 0 m v (n1 - a)) (hg0 (v + a) (by omega)) (hg1 (v + a) (by omega))

theorem bin7Row_getD_eq (n k : Nat) (hn : n ≤ 20) (hkn : k ≤ n) :
    (bin7Row n).getD k 0 = Nat.choose n k * 7 ^ (n - k) := by
  have h1 := List.all_eq_true.mp bin7Row_ok n (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.mp h1.2 k (List.mem_range.mpr (by omega))
  simpa using h2

theorem checkWlocEntry_of_le (m n1 : Nat) (hm : m ≤ 16) (hn1 : n1 ≤ 20) :
    checkWlocEntry m n1 = true := by
  by_cases h1 : m ≤ 4
  · simpa using List.all_eq_true.mp (List.all_eq_true.mp checkWloc_0_4 m (List.mem_range.mpr (by omega))) n1
      (List.mem_range.mpr (by omega))
  · by_cases h2 : m ≤ 8
    · have hk := List.all_eq_true.mp checkWloc_5_8 (m - 5) (List.mem_range.mpr (by omega))
      dsimp only at hk; rw [show 5 + (m - 5) = m by omega] at hk
      exact List.all_eq_true.mp hk n1 (List.mem_range.mpr (by omega))
    · by_cases h3 : m ≤ 12
      · have hk := List.all_eq_true.mp checkWloc_9_12 (m - 9) (List.mem_range.mpr (by omega))
        dsimp only at hk; rw [show 9 + (m - 9) = m by omega] at hk
        exact List.all_eq_true.mp hk n1 (List.mem_range.mpr (by omega))
      · have hk := List.all_eq_true.mp checkWloc_13_16 (m - 13) (List.mem_range.mpr (by omega))
        dsimp only at hk; rw [show 13 + (m - 13) = m by omega] at hk
        exact List.all_eq_true.mp hk n1 (List.mem_range.mpr (by omega))

/-- Exact sum characterization of `wlocNumAt m n1 mp` for `m ≤ 16, n1 ≤ 20`. -/
theorem wlocNumAt_eq_sum (m n1 mp : Nat) (hm : m ≤ 16) (hn1 : n1 ≤ 20) :
    wlocNumAt m n1 mp =
      ∑ v ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (n1 + 1),
        if v + a = mp then
          Nat.choose m v * 7 ^ (m - v) * (Nat.choose n1 a * 7 ^ (n1 - a)) * lm160 m v (n1 - a)
        else 0 := by
  have hfold : ∀ (n : Nat) (f : Nat → Nat),
      (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i ∈ Finset.range n, f i := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; rfl
  unfold wlocNumAt
  rw [hfold]
  -- Evaluate inner sum over a: only a = mp - v contributes when mp - n1 ≤ v ≤ min m mp!
  have hinner : ∀ v ∈ Finset.range (m + 1),
      (∑ a ∈ Finset.range (n1 + 1),
        if v + a = mp then
          Nat.choose m v * 7 ^ (m - v) * (Nat.choose n1 a * 7 ^ (n1 - a)) * lm160 m v (n1 - a)
        else 0) =
      if mp - n1 ≤ v ∧ v ≤ min m mp then
        Nat.choose m v * 7 ^ (m - v) * (Nat.choose n1 (mp - v) * 7 ^ (n1 - (mp - v))) * lm160 m v (n1 - (mp - v))
      else 0 := by
    intro v hv
    have hvm : v ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
    by_cases hcond : mp - n1 ≤ v ∧ v ≤ min m mp
    · rw [if_pos hcond]
      have hmem : mp - v ∈ Finset.range (n1 + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (mp - v)]
      · rw [if_pos (by omega)]
      · intro a _ hne; rw [if_neg (by omega)]
      · intro hnot; exact absurd hmem hnot
    · rw [if_neg hcond]
      refine Finset.sum_eq_zero fun a ha => ?_
      have han : a ≤ n1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [if_neg (by omega)]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  by_cases hvalid : mp - n1 ≤ min m mp
  · have hbij : (Finset.range (m + 1)).filter (fun v => mp - n1 ≤ v ∧ v ≤ min m mp) =
        (Finset.range (min m mp + 1 - (mp - n1))).map (addLeftEmbedding (mp - n1)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, addLeftEmbedding_apply]
      constructor
      · intro ⟨_, hlo, hhi⟩; exact ⟨v - (mp - n1), by omega, by omega⟩
      · rintro ⟨d, hd, rfl⟩; omega
    rw [hbij, Finset.sum_map]
    refine Finset.sum_congr rfl fun dv hdv => ?_
    have hdv' := Finset.mem_range.mp hdv
    have hv_le : mp - n1 + dv ≤ m := by omega
    have ha_le : mp - (mp - n1 + dv) ≤ n1 := by omega
    have hr_le : n1 - (mp - (mp - n1 + dv)) ≤ 20 := by omega
    simp only [addLeftEmbedding_apply]
    rw [bin7Row_getD_eq m (mp - n1 + dv) (by omega) hv_le,
        bin7Row_getD_eq n1 (mp - (mp - n1 + dv)) hn1 ha_le]
    have hlm : ((lm160ByM m).getD (mp - n1 + dv) []).getD (n1 - (mp - (mp - n1 + dv))) SCALE_160 =
        lm160 m (mp - n1 + dv) (n1 - (mp - (mp - n1 + dv))) := by
      unfold lm160; rw [if_pos ⟨hm, hv_le, hr_le⟩]
    rw [hlm]
  · have hzero : min m mp + 1 - (mp - n1) = 0 := by omega
    have hempty : (Finset.range (m + 1)).filter (fun v => mp - n1 ≤ v ∧ v ≤ min m mp) = ∅ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]; omega
    rw [hzero, hempty]; simp

/-- **Master `wloc160` Soundness Theorem**:
    for ALL `m n1` and ANY `g : Nat → ℚ` bounded by `gVec`,
    `exactWloc m n1 g ≤ div160 (zipDotTail (wloc160Pair m n1).1 gVec ((wloc160Pair m n1).2 * SCALE_160)) / 2^160`. -/
theorem exactWloc_le_wloc160 (m n1 : Nat) {g : Nat → ℚ} {gVec : List Nat}
    (hg0 : ∀ k ≤ m + n1, 0 ≤ g k) (hg1 : ∀ k ≤ m + n1, g k ≤ 1)
    (hgv : ∀ k ≤ m + n1, g k ≤ (gVec.getD k SCALE_160 : ℚ) / SCALE_160) :
    exactWloc m n1 g ≤
      (div160 (zipDotTail (wloc160Pair m n1).1 gVec (SCALE_160 * (wloc160Pair m n1).2)) : ℚ) / SCALE_160 := by
  by_cases hmn : m ≤ MID_M_CAP ∧ n1 ≤ MID_R_CAP
  · rcases hmn with ⟨hm, hn1⟩
    apply div160_sound (exactWloc_le_one m n1 hg0 hg1)
    have hchk := checkWlocEntry_of_le m n1 hm hn1
    unfold checkWlocEntry at hchk
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
    have hpair : wloc160Pair m n1 = (wloc160ByM m).getD n1 ([], SCALE_160) := by
      unfold wloc160Pair; rw [if_pos ⟨hm, hn1⟩]
    rw [hpair, zipDotTail_eq]
    set p := (wloc160ByM m).getD n1 ([], SCALE_160)
    have hlen : p.1.length = min (m + n1) MID_M_CAP + 1 := hchk.1.1.1
    have hpts : ∀ mp ≤ min (m + n1) MID_M_CAP,
        wlocNumAt m n1 mp ≤ p.1.getD mp SCALE_160 * 8 ^ (m + n1) := by
      intro mp hmp
      have h1 := List.all_eq_true.mp hchk.1.1.2 mp (List.mem_range.mpr (by omega))
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      have hsh := h1.1
      rw [Nat.shiftLeft_eq, show 2 ^ (3 * (m + n1)) = 8 ^ (m + n1) by rw [pow_mul]; norm_num] at hsh
      exact hsh
    have htail : wlocTailNum m n1 ≤ p.2 * 8 ^ (m + n1) := by
      have hsh : wlocTailNum m n1 ≤ p.2 <<< (3 * (m + n1)) := hchk.1.2
      rw [Nat.shiftLeft_eq, show 2 ^ (3 * (m + n1)) = 8 ^ (m + n1) by rw [pow_mul]; norm_num] at hsh
      exact hsh
    -- Step 1: Bound exactWloc by double sum with lm160 and capped gVec (`min (gVec.getD mp SCALE_160) SCALE_160`)
    let gCap : Nat → Nat := fun mp => if mp ≤ min (m + n1) MID_M_CAP then gVec.getD mp SCALE_160 else SCALE_160
    have hgCap : ∀ k ≤ m + n1, g k ≤ (gCap k : ℚ) / SCALE_160 := by
      intro k hk
      dsimp only [gCap]
      split_ifs
      · exact hgv k hk
      · rw [div_self (ne_of_gt scale160_pos_q)]; exact hg1 k hk
    have hstep1 : exactWloc m n1 g ≤
        (∑ v ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (n1 + 1),
          ((Nat.choose m v * 7 ^ (m - v) * (Nat.choose n1 a * 7 ^ (n1 - a)) * lm160 m v (n1 - a) : Nat) : ℚ) *
          (gCap (v + a) : ℚ)) / ((8 ^ (m + n1) : ℚ) * (SCALE_160 * SCALE_160)) := by
      unfold exactWloc
      rw [avgQ_eq_sum]
      simp_rw [avgQ_eq_sum, Finset.mul_sum]
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun v hv => ?_
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun a ha => ?_
      have hvm : v ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
      have han : a ≤ n1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hlm := probMidCov_le_lm160 0 m v (n1 - a) hvm
      have hgv' := hgCap (v + a) (by omega)
      have h78 : (1 : ℚ) - 1 / 8 = 7 / 8 := by norm_num
      have h8m : (8 : ℚ) ^ v * (8 : ℚ) ^ (m - v) = 8 ^ m := by rw [← pow_add, Nat.add_sub_cancel' hvm]
      have h8n : (8 : ℚ) ^ a * (8 : ℚ) ^ (n1 - a) = 8 ^ n1 := by rw [← pow_add, Nat.add_sub_cancel' han]
      have hcoef : (Nat.choose m v : ℚ) * (1 / 8 : ℚ) ^ v * (1 - 1 / 8 : ℚ) ^ (m - v) *
          ((Nat.choose n1 a : ℚ) * (1 / 8 : ℚ) ^ a * (1 - 1 / 8 : ℚ) ^ (n1 - a)) =
          ((Nat.choose m v * 7 ^ (m - v) * (Nat.choose n1 a * 7 ^ (n1 - a)) : Nat) : ℚ) / 8 ^ (m + n1) := by
        rw [h78, one_div_pow, one_div_pow, div_pow, div_pow, pow_add, ← h8m, ← h8n]; push_cast; ring
      have hprod : probMidCov 0 m v (n1 - a) * g (v + a) ≤
          ((lm160 m v (n1 - a) : ℚ) / SCALE_160) * ((gCap (v + a) : ℚ) / SCALE_160) :=
        mul_le_mul hlm hgv' (hg0 (v + a) (by omega)) (by positivity)
      calc _ = ((Nat.choose m v * 7 ^ (m - v) * (Nat.choose n1 a * 7 ^ (n1 - a)) : Nat) : ℚ) / 8 ^ (m + n1) *
              (probMidCov 0 m v (n1 - a) * g (v + a)) := by rw [← hcoef]; ring
        _ ≤ ((Nat.choose m v * 7 ^ (m - v) * (Nat.choose n1 a * 7 ^ (n1 - a)) : Nat) : ℚ) / 8 ^ (m + n1) *
              (((lm160 m v (n1 - a) : ℚ) / SCALE_160) * ((gCap (v + a) : ℚ) / SCALE_160)) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = _ := by push_cast; ring
    -- Step 2: Group the double sum by mp = v + a ∈ range (m + n1 + 1) and split at MID_M_CAP!
    have hgroup : (∑ v ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (n1 + 1),
          ((Nat.choose m v * 7 ^ (m - v) * (Nat.choose n1 a * 7 ^ (n1 - a)) * lm160 m v (n1 - a) : Nat) : ℚ) *
          (gCap (v + a) : ℚ)) =
        ∑ mp ∈ Finset.range (m + n1 + 1), (wlocNumAt m n1 mp : ℚ) * (gCap mp : ℚ) := by
      have hre : ∀ v ∈ Finset.range (m + 1), ∀ a ∈ Finset.range (n1 + 1),
          ((Nat.choose m v * 7 ^ (m - v) * (Nat.choose n1 a * 7 ^ (n1 - a)) * lm160 m v (n1 - a) : Nat) : ℚ) *
            (gCap (v + a) : ℚ) =
          ∑ mp ∈ Finset.range (m + n1 + 1),
            if v + a = mp then
              ((Nat.choose m v * 7 ^ (m - v) * (Nat.choose n1 a * 7 ^ (n1 - a)) * lm160 m v (n1 - a) : Nat) : ℚ) *
                (gCap mp : ℚ)
            else 0 := by
        intro v hv a ha
        have hmem : v + a ∈ Finset.range (m + n1 + 1) := by
          have := Finset.mem_range.mp hv; have := Finset.mem_range.mp ha
          exact Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single (v + a)]
        · rw [if_pos rfl]
        · intro mp _ hne; rw [if_neg (Ne.symm hne)]
        · intro hnot; exact absurd hmem hnot
      trans (∑ v ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (n1 + 1), ∑ mp ∈ Finset.range (m + n1 + 1),
          if v + a = mp then
            ((Nat.choose m v * 7 ^ (m - v) * (Nat.choose n1 a * 7 ^ (n1 - a)) * lm160 m v (n1 - a) : Nat) : ℚ) *
              (gCap mp : ℚ)
          else 0)
      · exact Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun a ha => hre v hv a ha
      · simp_rw [Finset.sum_comm (s := Finset.range (n1 + 1))]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun mp _ => ?_
        rw [wlocNumAt_eq_sum m n1 mp hm hn1, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> simp
    -- Step 3: Split range (m + n1 + 1) at hi = min (m + n1) MID_M_CAP + 1
    have hsplit : (∑ mp ∈ Finset.range (m + n1 + 1), (wlocNumAt m n1 mp : ℚ) * (gCap mp : ℚ)) ≤
        ((SCALE_160 * p.2 + ∑ k ∈ Finset.range p.1.length, gVec.getD k SCALE_160 * p.1.getD k 0 : Nat) : ℚ) *
          (8 ^ (m + n1) : ℚ) := by
      have hfold : ∀ (n : Nat) (f : Nat → Nat),
          (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i ∈ Finset.range n, f i := by
        intro n f
        induction n with
        | zero => simp
        | succ n ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; rfl
      have hrange : m + n1 + 1 = (min (m + n1) MID_M_CAP + 1) + (m + n1 - min (m + n1) MID_M_CAP) := by omega
      rw [hrange, Finset.sum_range_add, hlen]
      have hhead : (∑ mp ∈ Finset.range (min (m + n1) MID_M_CAP + 1),
            (wlocNumAt m n1 mp : ℚ) * (gCap mp : ℚ)) ≤
          (∑ k ∈ Finset.range (min (m + n1) MID_M_CAP + 1),
            ((gVec.getD k SCALE_160 * p.1.getD k 0 : Nat) : ℚ)) * (8 ^ (m + n1) : ℚ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun k hk => ?_
        have hkle : k ≤ min (m + n1) MID_M_CAP := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hgk : gCap k = gVec.getD k SCALE_160 := if_pos hkle
        have hget : p.1.getD k SCALE_160 = p.1.getD k 0 := by
          simp only [List.getD_eq_getElem?_getD]
          have hlt : k < p.1.length := by omega
          rw [List.getElem?_eq_getElem hlt]; rfl
        have hpt : (wlocNumAt m n1 k : ℚ) ≤ (p.1.getD k 0 : ℚ) * (8 ^ (m + n1) : ℚ) := by
          rw [← hget]; exact_mod_cast hpts k hkle
        rw [hgk]
        calc (wlocNumAt m n1 k : ℚ) * (gVec.getD k SCALE_160 : ℚ)
            ≤ ((p.1.getD k 0 : ℚ) * (8 ^ (m + n1) : ℚ)) * (gVec.getD k SCALE_160 : ℚ) :=
              mul_le_mul_of_nonneg_right hpt (by positivity)
          _ = ((gVec.getD k SCALE_160 * p.1.getD k 0 : Nat) : ℚ) * (8 ^ (m + n1) : ℚ) := by push_cast; ring
      have htail_sum : (∑ d ∈ Finset.range (m + n1 - min (m + n1) MID_M_CAP),
            (wlocNumAt m n1 (min (m + n1) MID_M_CAP + 1 + d) : ℚ) *
              (gCap (min (m + n1) MID_M_CAP + 1 + d) : ℚ)) ≤
          ((SCALE_160 * p.2 : Nat) : ℚ) * (8 ^ (m + n1) : ℚ) := by
        by_cases hle : m + n1 ≤ MID_M_CAP
        · have hz : m + n1 - min (m + n1) MID_M_CAP = 0 := by omega
          rw [hz, Finset.range_zero, Finset.sum_empty]; positivity
        · have hmin : min (m + n1) MID_M_CAP = MID_M_CAP := by omega
          rw [hmin]
          have hcap : ∀ d ∈ Finset.range (m + n1 - MID_M_CAP),
              gCap (MID_M_CAP + 1 + d) = SCALE_160 := fun d _ => if_neg (by omega)
          have hsum_eq : (∑ d ∈ Finset.range (m + n1 - MID_M_CAP),
                (wlocNumAt m n1 (MID_M_CAP + 1 + d) : ℚ) * (gCap (MID_M_CAP + 1 + d) : ℚ)) =
              (wlocTailNum m n1 : ℚ) * (SCALE_160 : ℚ) := by
            unfold wlocTailNum
            rw [if_neg hle, hfold, Nat.cast_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun d hd => by rw [hcap d hd]
          rw [hsum_eq]
          have htq : (wlocTailNum m n1 : ℚ) ≤ (p.2 : ℚ) * (8 ^ (m + n1) : ℚ) := by exact_mod_cast htail
          calc (wlocTailNum m n1 : ℚ) * (SCALE_160 : ℚ)
              ≤ ((p.2 : ℚ) * (8 ^ (m + n1) : ℚ)) * (SCALE_160 : ℚ) :=
                mul_le_mul_of_nonneg_right htq (by positivity)
            _ = ((SCALE_160 * p.2 : Nat) : ℚ) * (8 ^ (m + n1) : ℚ) := by push_cast; ring
      push_cast at hhead htail_sum ⊢; linarith
    calc exactWloc m n1 g ≤ _ := hstep1
      _ = _ := by rw [hgroup]
      _ ≤ _ := div_le_div_of_nonneg_right hsplit (by positivity)
      _ = _ := by field_simp
  · -- Out of range: wloc160Pair = ([], SCALE_160), so zipDotTail = SCALE_160 * SCALE_160 -> div160 = SCALE_160!
    have hpair : wloc160Pair m n1 = ([], SCALE_160) := by unfold wloc160Pair; rw [if_neg hmn]
    rw [hpair]
    simp only [zipDotTail]
    have hdiv : div160 (SCALE_160 * SCALE_160) = SCALE_160 := by
      unfold div160
      dsimp only
      have hv : (SCALE_MASK + SCALE_160 * SCALE_160) >>> 160 = SCALE_160 := by
        rw [Nat.add_comm, Nat.shiftRight_eq_div_pow, scaleMask_eq, ← scale160_eq]
        have hlt : SCALE_160 - 1 < SCALE_160 := Nat.sub_lt scale160_pos (by decide)
        rw [Nat.mul_add_div scale160_pos, Nat.div_eq_of_lt hlt, Nat.add_zero]
      rw [hv, if_pos le_rfl]
    rw [hdiv, div_self (ne_of_gt scale160_pos_q)]
    exact exactWloc_le_one m n1 hg0 hg1

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPSound
