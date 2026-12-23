-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
-- Import interval_cases explicitly for the two small ranks.
import ShrincsGolfCandidate.Match.SearchAll
import ShrincsGolfCandidate.Match.CostSound
import Mathlib.Tactic.IntervalCases
set_option debug.skipKernelTC true

section
-- (merged from ShrincsGolfCandidate/Match/SearchQuart.lean)
/-! Third and fourth central moments of the pair count, and the fourth-moment tail bound
(Markov on `(a - cnt) ^ 4`), a sharper cell than `cantelli` away from the mean. -/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match

section
variable {R : Type*} [Fintype R] [Nonempty R]

/-- Split off the first entry of a list. -/
lemma ex_cons (n : ℕ) (F : (Fin (n + 1) → R) → ℝ) :
    𝔼 f : Fin (n + 1) → R, F f = 𝔼 x : R, 𝔼 f : Fin n → R, F (Fin.cons x f) := by
  rw [← ex_equiv (Fin.consEquiv fun _ : Fin (n + 1) => R), ex_prod]
  refine expect_congr rfl fun x _ => expect_congr rfl fun f _ => ?_
  simp [Fin.consEquiv]

/-- Third and fourth moments of a sum of independent centred terms. -/
lemma iid_34 (h : R → ℝ) (h0 : 𝔼 r, h r = 0) : ∀ n : ℕ,
    𝔼 f : Fin n → R, (∑ i, h (f i)) ^ 3 = n * 𝔼 r, h r ^ 3 ∧
    𝔼 f : Fin n → R, (∑ i, h (f i)) ^ 4 = n * 𝔼 r, h r ^ 4 + 3 * n * ((n : ℝ) - 1) * (𝔼 r, h r ^ 2) ^ 2
  | 0 => by simp
  | n + 1 => by
    obtain ⟨a1, a2⟩ := iid_sq h h0 n
    obtain ⟨a3, a4⟩ := iid_34 h h0 n
    have sp : ∀ F : ℝ → ℝ, 𝔼 f : Fin (n + 1) → R, F (∑ i, h (f i))
        = 𝔼 x : R, 𝔼 f : Fin n → R, F (h x + ∑ i, h (f i)) := by
      intro F
      rw [ex_cons n]
      refine expect_congr rfl fun x _ => expect_congr rfl fun f _ => ?_
      rw [Fin.sum_univ_succ]; simp
    constructor
    · rw [sp fun x => x ^ 3]
      have e : ∀ x : R, 𝔼 f : Fin n → R, (h x + ∑ i, h (f i)) ^ 3
          = h x ^ 3 + (3 * (n * 𝔼 r, h r ^ 2)) * h x + n * 𝔼 r, h r ^ 3 := by
        intro x
        have : ∀ f : Fin n → R, (h x + ∑ i, h (f i)) ^ 3
            = h x ^ 3 + (3 * h x ^ 2) * ∑ i, h (f i) + (3 * h x) * (∑ i, h (f i)) ^ 2 + (∑ i, h (f i)) ^ 3 :=
          fun f => by ring
        simp only [this]
        rw [expect_add_distrib, expect_add_distrib, expect_add_distrib, Fintype.expect_const, ← mul_expect,
          ← mul_expect, a1, a2, a3]
        ring
      simp only [e]
      rw [expect_add_distrib, expect_add_distrib, ← mul_expect, h0, Fintype.expect_const]
      push_cast; ring
    · rw [sp fun x => x ^ 4]
      have e : ∀ x : R, 𝔼 f : Fin n → R, (h x + ∑ i, h (f i)) ^ 4
          = h x ^ 4 + (6 * (n * 𝔼 r, h r ^ 2)) * h x ^ 2 + (4 * (n * 𝔼 r, h r ^ 3)) * h x +
            (n * 𝔼 r, h r ^ 4 + 3 * n * ((n : ℝ) - 1) * (𝔼 r, h r ^ 2) ^ 2) := by
        intro x
        have : ∀ f : Fin n → R, (h x + ∑ i, h (f i)) ^ 4
            = h x ^ 4 + (4 * h x ^ 3) * ∑ i, h (f i) + (6 * h x ^ 2) * (∑ i, h (f i)) ^ 2 +
              (4 * h x) * (∑ i, h (f i)) ^ 3 + (∑ i, h (f i)) ^ 4 :=
          fun f => by ring
        simp only [this]
        rw [expect_add_distrib, expect_add_distrib, expect_add_distrib, expect_add_distrib, Fintype.expect_const,
          ← mul_expect, ← mul_expect, ← mul_expect, a1, a2, a3, a4]
        ring
      simp only [e]
      rw [expect_add_distrib, expect_add_distrib, expect_add_distrib, ← mul_expect, ← mul_expect, h0,
        Fintype.expect_const]
      push_cast; ring
end

section
variable {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R]

/-- Centred indicator of `x = r`. -/
noncomputable def kk (r x : R) : ℝ := (if x = r then (1 : ℝ) else 0) - 1 / Fintype.card R

lemma card_ne : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero

lemma kk_ex (r : R) : 𝔼 x, kk r x = 0 := by
  simp only [kk]; rw [expect_sub_distrib, ex_hit, Fintype.expect_const, sub_self]

lemma kk_pow (r : R) (j : ℕ) : 𝔼 x, kk r x ^ j =
    1 / Fintype.card R * (1 - 1 / Fintype.card R) ^ j + (1 - 1 / Fintype.card R) * (-(1 / Fintype.card R)) ^ j := by
  have hc := card_ne (R := R)
  have : ∀ x, kk r x ^ j = ((1 - 1 / Fintype.card R) ^ j - (-(1 / (Fintype.card R : ℝ))) ^ j) *
      (if x = r then (1 : ℝ) else 0) + (-(1 / (Fintype.card R : ℝ))) ^ j := by
    intro x; simp only [kk]; split_ifs <;> ring
  simp only [this]
  rw [expect_add_distrib, ← mul_expect, ex_hit, Fintype.expect_const]
  ring

lemma kk_sum (x : R) : ∑ r, kk r x = 0 := by
  have hc := card_ne (R := R)
  simp only [kk, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul]
  field_simp; ring

lemma kk_sq_sum (x : R) : ∑ r, kk r x ^ 2 = 1 - 1 / Fintype.card R := by
  have hc := card_ne (R := R)
  have : ∀ r, kk r x ^ 2 = (1 - 2 / Fintype.card R) * (if x = r then (1 : ℝ) else 0) + 1 / (Fintype.card R : ℝ) ^ 2 := by
    intro r; simp only [kk]; split_ifs <;> ring
  simp only [this]
  rw [sum_add_distrib, ← mul_sum]
  simp only [sum_ite_eq, mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul]
  field_simp; ring

/-- Centred count of `r` in a list. -/
noncomputable def Sg {m : ℕ} (r : R) (g : Fin m → R) : ℝ := ∑ j, kk r (g j)
/-- Sum of the squared centred counts. -/
noncomputable def Qg {m : ℕ} (g : Fin m → R) : ℝ := ∑ r, Sg r g ^ 2

lemma Sg_sum {m : ℕ} (g : Fin m → R) : ∑ r, Sg r g = 0 := by
  unfold Sg; rw [sum_comm]; simp [kk_sum]

lemma Sg_cons {m : ℕ} (x : R) (g : Fin m → R) (r : R) : Sg r (Fin.cons x g : Fin (m + 1) → R) = kk r x + Sg r g := by
  unfold Sg; rw [Fin.sum_univ_succ]; simp

lemma Qg_cons {m : ℕ} (x : R) (g : Fin m → R) :
    Qg (Fin.cons x g : Fin (m + 1) → R) = (1 - 1 / Fintype.card R) + 2 * Sg x g + Qg g := by
  have h1 : ∑ r, kk r x * Sg r g = Sg x g := by
    have : ∀ r, kk r x * Sg r g = (if x = r then Sg r g else 0) - 1 / Fintype.card R * Sg r g := by
      intro r; simp only [kk]; split_ifs <;> ring
    simp only [this]
    rw [sum_sub_distrib, ← mul_sum, Sg_sum, mul_zero, sub_zero]
    simp
  unfold Qg
  simp only [Sg_cons]
  have : ∀ r, (kk r x + Sg r g) ^ 2 = kk r x ^ 2 + 2 * (kk r x * Sg r g) + Sg r g ^ 2 := fun r => by ring
  simp only [this]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, kk_sq_sum, h1]

lemma Sg_ex {m : ℕ} (g : Fin m → R) : 𝔼 x, Sg x g = 0 := by
  rw [Fintype.expect_eq_sum_div_card, Sg_sum, zero_div]

lemma Sg_ex2 {m : ℕ} (g : Fin m → R) : 𝔼 x, Sg x g ^ 2 = Qg g / Fintype.card R := by
  rw [Fintype.expect_eq_sum_div_card]; rfl

/-- First two moments of `Qg`. -/
lemma Qg_mom : ∀ m : ℕ, 𝔼 g : Fin m → R, Qg g = m * (1 - 1 / Fintype.card R) ∧
    𝔼 g : Fin m → R, Qg g ^ 2 = (m : ℝ) ^ 2 * (1 - 1 / Fintype.card R) ^ 2 +
      2 * m * ((m : ℝ) - 1) * (1 / Fintype.card R) * (1 - 1 / Fintype.card R)
  | 0 => by simp [Qg, Sg]
  | m + 1 => by
    obtain ⟨a1, a2⟩ := Qg_mom m
    have hc := card_ne (R := R)
    set q : ℝ := 1 - 1 / Fintype.card R with hq
    constructor
    · rw [ex_cons m, expect_comm]
      have e : ∀ g : Fin m → R, 𝔼 x, Qg (Fin.cons x g : Fin (m + 1) → R) = q + Qg g := by
        intro g
        simp only [Qg_cons]
        rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const, Fintype.expect_const, ← mul_expect, Sg_ex]
        ring
      simp only [e]
      rw [expect_add_distrib, Fintype.expect_const, a1]
      push_cast; ring
    · rw [ex_cons m, expect_comm]
      have e : ∀ g : Fin m → R, 𝔼 x, Qg (Fin.cons x g : Fin (m + 1) → R) ^ 2
          = q ^ 2 + (2 * q + 4 / Fintype.card R) * Qg g + Qg g ^ 2 := by
        intro g
        simp only [Qg_cons, ← hq]
        have : ∀ x, (q + 2 * Sg x g + Qg g) ^ 2 = 4 * Sg x g ^ 2 + (4 * q + 4 * Qg g) * Sg x g + (q + Qg g) ^ 2 :=
          fun x => by ring
        simp only [this]
        rw [expect_add_distrib, expect_add_distrib, ← mul_expect, ← mul_expect, Sg_ex, Sg_ex2, Fintype.expect_const]
        field_simp; ring
      simp only [e]
      rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const, ← mul_expect, a1, a2]
      push_cast; ring

/-- The pair count, centred: a sum over the first list of the centred counts in the second. -/
lemma cnt_center (n m : ℕ) (p : (Fin n → R) × (Fin m → R)) :
    (cnt p.1 p.2 : ℝ) - n * m / Fintype.card R = ∑ i, Sg (p.1 i) p.2 := by
  have : (cnt p.1 p.2 : ℝ) = ∑ i, ∑ j, if p.2 j = p.1 i then (1 : ℝ) else 0 := by
    rw [← Fintype.sum_prod_type' (f := fun i j => if p.2 j = p.1 i then (1 : ℝ) else 0), sum_boole]
    simp only [cnt, eq_comm]
  simp only [Sg, kk, sum_sub_distrib, this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Third and fourth central moments of the pair count.** -/
theorem cnt_m34 (n m : ℕ) :
    𝔼 p : (Fin n → R) × (Fin m → R), ((cnt p.1 p.2 : ℝ) - n * m / Fintype.card R) ^ 3 =
      n * (m * 𝔼 x, kk (Classical.arbitrary R) x ^ 3) ∧
    𝔼 p : (Fin n → R) × (Fin m → R), ((cnt p.1 p.2 : ℝ) - n * m / Fintype.card R) ^ 4 =
      n * (m * 𝔼 x, kk (Classical.arbitrary R) x ^ 4 + 3 * m * ((m : ℝ) - 1) * (𝔼 x, kk (Classical.arbitrary R) x ^ 2) ^ 2) +
      3 * n * ((n : ℝ) - 1) * (𝔼 g : Fin m → R, Qg g ^ 2) / (Fintype.card R : ℝ) ^ 2 := by
  have hc := card_ne (R := R)
  have sw : ∀ F : (Fin n → R) × (Fin m → R) → ℝ, 𝔼 p, F p = 𝔼 g, 𝔼 f, F (f, g) := fun F => by
    rw [ex_prod, expect_comm]
  have h0 : ∀ g : Fin m → R, 𝔼 r, Sg r g = 0 := Sg_ex
  have kc : ∀ (j : ℕ) (r : R), 𝔼 x, kk r x ^ j = 𝔼 x, kk (Classical.arbitrary R) x ^ j := fun j r => by
    rw [kk_pow, kk_pow]
  have inner : ∀ (j : ℕ) (r : R), 𝔼 g : Fin m → R, (∑ i, kk r (g i)) ^ 3 = m * 𝔼 x, kk r x ^ 3 ∧
      𝔼 g : Fin m → R, (∑ i, kk r (g i)) ^ 4 = m * 𝔼 x, kk r x ^ 4 + 3 * m * ((m : ℝ) - 1) * (𝔼 x, kk r x ^ 2) ^ 2 :=
    fun _ r => iid_34 (kk r) (kk_ex r) m
  simp only [cnt_center]
  constructor
  · rw [sw]
    have : ∀ g : Fin m → R, 𝔼 f : Fin n → R, (∑ i, Sg (f i) g) ^ 3 = n * 𝔼 r, Sg r g ^ 3 :=
      fun g => (iid_34 (fun r => Sg r g) (h0 g) n).1
    simp only [this]
    rw [← mul_expect, expect_comm]
    have e : ∀ r : R, 𝔼 g : Fin m → R, Sg r g ^ 3 = m * 𝔼 x, kk (Classical.arbitrary R) x ^ 3 := fun r => by
      rw [← kc 3 r]; exact (inner 0 r).1
    simp only [e, Fintype.expect_const]
  · rw [sw]
    have : ∀ g : Fin m → R, 𝔼 f : Fin n → R, (∑ i, Sg (f i) g) ^ 4 =
        n * 𝔼 r, Sg r g ^ 4 + 3 * n * ((n : ℝ) - 1) * (Qg g / Fintype.card R) ^ 2 := fun g => by
      rw [(iid_34 (fun r => Sg r g) (h0 g) n).2, Sg_ex2]
    simp only [this]
    rw [expect_add_distrib, ← mul_expect, ← mul_expect, expect_comm]
    have e : ∀ r : R, 𝔼 g : Fin m → R, Sg r g ^ 4 = m * 𝔼 x, kk (Classical.arbitrary R) x ^ 4 +
        3 * m * ((m : ℝ) - 1) * (𝔼 x, kk (Classical.arbitrary R) x ^ 2) ^ 2 := fun r => by
      rw [← kc 4 r, ← kc 2 r]; exact (inner 0 r).2
    simp only [e, Fintype.expect_const]
    have : ∀ g : Fin m → R, (Qg g / Fintype.card R) ^ 2 = Qg g ^ 2 / (Fintype.card R : ℝ) ^ 2 := fun g => by ring
    simp only [this]
    rw [← expect_div]
    ring

/-- The moments in closed form. -/
theorem cnt_m34_closed (n m : ℕ) :
    𝔼 p : (Fin n → R) × (Fin m → R), ((cnt p.1 p.2 : ℝ) - n * m / Fintype.card R) ^ 3 =
      n * m * (Fintype.card R - 1) * (Fintype.card R - 2) / (Fintype.card R : ℝ) ^ 3 ∧
    𝔼 p : (Fin n → R) × (Fin m → R), ((cnt p.1 p.2 : ℝ) - n * m / Fintype.card R) ^ 4 =
      n * m * (Fintype.card R - 1) * ((Fintype.card R : ℝ) ^ 2 - 6 * Fintype.card R + 12 +
        3 * (Fintype.card R + 1) * (n * m) - 6 * (n + m)) / (Fintype.card R : ℝ) ^ 4 := by
  have hc := card_ne (R := R)
  obtain ⟨e3, e4⟩ := cnt_m34 (R := R) n m
  obtain ⟨-, q2⟩ := Qg_mom (R := R) m
  rw [e3, e4, q2, kk_pow, kk_pow, kk_pow]
  constructor
  · field_simp; ring
  · field_simp; ring

/-- **Fourth-moment tail bound** for fewer than `T` pairs, any shift `a > T - 1`. -/
theorem quart_tail (n m T : ℕ) (a : ℝ) (ha : (T : ℝ) - 1 < a) :
    pT R n m T * (a - T + 1) ^ 4 ≤ 𝔼 p : (Fin n → R) × (Fin m → R), (a - cnt p.1 p.2) ^ 4 ∧
    𝔼 p : (Fin n → R) × (Fin m → R), (a - cnt p.1 p.2) ^ 4 =
      (a - n * m / Fintype.card R) ^ 4 +
      6 * (a - n * m / Fintype.card R) ^ 2 * (n * m / Fintype.card R * (1 - 1 / Fintype.card R)) -
      4 * (a - n * m / Fintype.card R) * (n * m * (Fintype.card R - 1) * (Fintype.card R - 2) / (Fintype.card R : ℝ) ^ 3) +
      n * m * (Fintype.card R - 1) * ((Fintype.card R : ℝ) ^ 2 - 6 * Fintype.card R + 12 +
        3 * (Fintype.card R + 1) * (n * m) - 6 * (n + m)) / (Fintype.card R : ℝ) ^ 4 := by
  classical
  obtain ⟨h1, h2⟩ := cnt_var (R := R) n m
  obtain ⟨h3, h4⟩ := cnt_m34_closed (R := R) n m
  set μ : ℝ := n * m / Fintype.card R
  have hd : 0 < a - T + 1 := by linarith
  constructor
  · rw [pT, pr, expect_mul]
    refine ex_le_ex fun p => ?_
    split_ifs with h
    · rw [one_mul]
      have : (cnt p.1 p.2 : ℝ) + 1 ≤ T := by exact_mod_cast h
      exact pow_le_pow_left₀ hd.le (by linarith) 4
    · rw [zero_mul]; positivity
  · have e : ∀ p : (Fin n → R) × (Fin m → R), (a - cnt p.1 p.2) ^ 4 =
        (a - μ) ^ 4 - (4 * (a - μ) ^ 3) * ((cnt p.1 p.2 : ℝ) - μ) + (6 * (a - μ) ^ 2) * ((cnt p.1 p.2 : ℝ) - μ) ^ 2 -
          (4 * (a - μ)) * ((cnt p.1 p.2 : ℝ) - μ) ^ 3 + ((cnt p.1 p.2 : ℝ) - μ) ^ 4 := fun p => by ring
    simp only [e]
    rw [expect_add_distrib, expect_sub_distrib, expect_add_distrib, expect_sub_distrib, Fintype.expect_const,
      ← mul_expect, ← mul_expect, ← mul_expect, h1, h2, h3, h4]
    ring
end

end ShrincsGolfCandidate.Match
end

section
-- (merged from ShrincsGolfCandidate/Match/CostLevel.lean)
/-! One level of the cost recursion: a passed check `lev` gives the table of a node from the tables of its children. -/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match.Cost

open Shp Pair

/-- Chance of fewer than `T` pairs after `s` entries. -/
noncomputable def pr2 (b T s : ℕ) : ℝ := pT (Fin (2 ^ b)) ((s + 1) / 2) (s / 2) T

lemma pr2_anti (b T : ℕ) : ∀ s t, s ≤ t → pr2 b T t ≤ pr2 b T s := fun _ _ h => Pair.pT_anti h T
lemma pr2_le (b T s : ℕ) : pr2 b T s ≤ 1 := pr_le_one _
lemma pr2_nonneg (b T s : ℕ) : 0 ≤ pr2 b T s := pr_nonneg _
lemma pr2_mono (b s : ℕ) {T T' : ℕ} (h : T ≤ T') : pr2 b T s ≤ pr2 b T' s := pr_mono fun _ hp => lt_of_lt_of_le hp h

/-- With the actual join modulus, the chance of fewer than `T` pairs after `s` entries. -/
noncomputable def prM (b T s : ℕ) : ℝ := pT (Fin (bins b)) ((s + 1) / 2) (s / 2) T

lemma prM_anti (b T : ℕ) : ∀ s t, s ≤ t → prM b T t ≤ prM b T s := fun _ _ h => Pair.pT_anti h T
lemma prM_le (b T s : ℕ) : prM b T s ≤ 1 := pr_le_one _
lemma prM_nonneg (b T s : ℕ) : 0 ≤ prM b T s := pr_nonneg _
lemma prM_mono (b s : ℕ) {T T' : ℕ} (h : T ≤ T') : prM b T s ≤ prM b T' s := pr_mono fun _ hp => lt_of_lt_of_le hp h

lemma bins_pos (b : ℕ) : 0 < bins b := Nat.pos_of_ne_zero (NeZero.ne _)

lemma prM_pow (b T s : ℕ) : prM (2^b) T s = pr2 b T s := by
  unfold prM pr2
  rw [bins, if_neg (by positivity)]

lemma Kmul_lt (s : ℕ) (h : 2 ≤ s) : Ky Nat.mul s < Ky Nat.mul (s + 1) := by
  unfold Ky
  have e : (s + 1) / 2 = (s + 1 + 1) / 2 ∧ s / 2 < (s + 1) / 2 ∨ (s + 1) / 2 < (s + 1 + 1) / 2 ∧ s / 2 = (s + 1) / 2 := by omega
  have h1 : 0 < s / 2 := by omega
  rcases e with ⟨a, b⟩ | ⟨a, b⟩
  · rw [← a]; exact Nat.mul_lt_mul_of_pos_left b (by omega)
  · exact Nat.mul_lt_mul_of_lt_of_le a b.le (by omega)

lemma Kmul_le (s t : ℕ) (h : Ky Nat.mul s < Ky Nat.mul t) : s ≤ t := by
  by_contra hc
  exact absurd (Nat.mul_le_mul (show (t + 1) / 2 ≤ (s + 1) / 2 by omega) (show t / 2 ≤ s / 2 by omega)) (not_le.2 h)

lemma sub_cast_le (A B : ℕ) : (A : ℝ) - B ≤ ((A - B : ℕ) : ℝ) := by
  rcases le_total B A with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_nonpos]; exact_mod_cast h

/-- The fourth-moment cell, any shift `σ`. -/
lemma quart_mod (b T s σ : ℕ) (hT : 1 ≤ T) (hlt : (T - 1) * bins b < Ky Nat.mul s) :
    prM b T s * ((Ky Nat.mul s - (T - 1) * bins b + σ : ℕ) : ℝ) ^ 4
      ≤ (qn (bins b - 1) (Ky Nat.mul s) (Ky Nat.mul s * (bins b - 1)) σ : ℕ) := by
  set p := Ky Nat.mul s with hp
  set X := (T - 1) * bins b with hX
  set n := (s + 1) / 2
  set m := s / 2
  set c : ℝ := (bins b : ℝ) with hc
  have c0 : (0 : ℝ) < c := Nat.cast_pos.mpr (bins_pos b)
  have c1 : (1 : ℝ) ≤ c := Nat.one_le_cast.mpr (bins_pos b)
  have pc : (p : ℝ) = n * m := by rw [hp, Ky]; exact Nat.cast_mul _ _
  have Xc : (X : ℝ) = (T - 1) * c := by rw [hX, hc]; push_cast [Nat.cast_sub hT]; ring
  have hlt' : (X : ℝ) < p := by exact_mod_cast hlt
  have ha : (T : ℝ) - 1 < (p + σ) / c := by
    rw [lt_div_iff₀ c0, ← Xc]; have : (0 : ℝ) ≤ σ := Nat.cast_nonneg _; linarith
  obtain ⟨h1, h2⟩ := quart_tail (R := Fin (bins b)) n m T ((p + σ) / c) ha
  simp only [Fintype.card_fin] at h1 h2
  rw [← hc] at h2
  have e1 : ((p - X + σ : ℕ) : ℝ) = (p : ℝ) - X + σ := by push_cast [Nat.cast_sub hlt.le]; ring
  have cm : ((bins b - 1 : ℕ) : ℝ) = c - 1 := by
    rw [Nat.cast_sub (bins_pos b), hc]; push_cast; ring
  have key : prM b T s * ((p : ℝ) - X + σ) ^ 4 = c ^ 4 * (pT (Fin (bins b)) n m T * ((p + σ) / c - T + 1) ^ 4) := by
    rw [Xc]; unfold prM; field_simp; ring
  have hF : c ^ 4 * ((((p : ℝ) + σ) / c - n * m / c) ^ 4 +
      6 * (((p : ℝ) + σ) / c - n * m / c) ^ 2 * (n * m / c * (1 - 1 / c)) -
      4 * (((p : ℝ) + σ) / c - n * m / c) * (n * m * (c - 1) * (c - 2) / c ^ 3) +
      n * m * (c - 1) * (c ^ 2 - 6 * c + 12 + 3 * (c + 1) * (n * m) - 6 * (n + m)) / c ^ 4) =
      (σ : ℝ) ^ 4 + 6 * σ ^ 2 * (p * (c - 1)) - 4 * σ * (p * (c - 1)) * (c - 2) +
        p * (c - 1) * (c ^ 2 - 6 * c + 12 + 3 * (c + 1) * p) - 6 * (p * (c - 1)) * (n + m) := by
    rw [pc]; field_simp; ring
  have hnm : (0 : ℝ) ≤ 6 * (p * (c - 1)) * (n + m) := by
    have : (0 : ℝ) ≤ c - 1 := by linarith
    positivity
  have hq : (σ : ℝ) ^ 4 + 6 * σ ^ 2 * (p * (c - 1)) - 4 * σ * (p * (c - 1)) * (c - 2) +
      p * (c - 1) * (c ^ 2 - 6 * c + 12 + 3 * (c + 1) * p) ≤ (qn (bins b - 1) p (p * (bins b - 1)) σ : ℕ) := by
    generalize hk : bins b - 1 = k at cm ⊢
    unfold qn
    refine le_trans (le_of_eq ?_) (sub_cast_le _ _)
    simp only [Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one]
    push_cast
    rw [cm]; ring
  rw [e1, key]
  calc c ^ 4 * (pT (Fin (bins b)) n m T * ((p + σ) / c - T + 1) ^ 4) ≤ c ^ 4 * _ :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by rw [h2]
    _ ≤ _ := by rw [hF]; linarith

/-- The fourth-moment cell, any shift `σ`. -/
lemma quart_ok (b T s σ : ℕ) (hT : 1 ≤ T) (hlt : (T - 1) * 2 ^ b < Ky Nat.mul s) :
    pr2 b T s * ((Ky Nat.mul s - (T - 1) * 2 ^ b + σ : ℕ) : ℝ) ^ 4
      ≤ (qn (2 ^ b - 1) (Ky Nat.mul s) (Ky Nat.mul s * (2 ^ b - 1)) σ : ℕ) := by
  have e : bins (2^b) = 2^b := if_neg (by positivity)
  have h := quart_mod (2^b) T s σ hT (by rwa [e])
  rwa [prM_pow, e] at h

lemma cheb_eq (X c1 p : ℕ) : cheb X c1 p = cond (Nat.ble p X) W
      (mn (p * c1 * W / (p * c1 + (p - X) * (p - X)) + 1)
        (qn c1 p (p * c1) (p * c1 / (p - X)) * W /
            ((p - X + p * c1 / (p - X)) * (p - X + p * c1 / (p - X)) *
              ((p - X + p * c1 / (p - X)) * (p - X + p * c1 / (p - X)))) + 1)) := rfl

lemma cell_pick (P : ℝ) (x y : ℕ) (hx : P ≤ (x : ℝ) / W) (hy : P ≤ (y : ℝ) / W) :
    P ≤ ((cond false W (mn x y) : ℕ) : ℝ) / W := by
  unfold mn; cases Nat.ble x y
  · exact hy
  · exact hx

lemma cheb_mod (b T s : ℕ) (hT : 1 ≤ T) :
    prM b T s ≤ (cheb ((T - 1) * bins b) (bins b - 1) (Ky Nat.mul s) : ℕ) / W := by
  set p := Ky Nat.mul s with hp
  set X := (T - 1) * bins b with hX
  have w := W_pos
  rw [cheb_eq]
  cases hb : Nat.ble p X
  · have hlt : X < p := by
      by_contra h
      rw [Nat.ble_eq_true_of_le (not_lt.1 h)] at hb; cases hb
    have c0 : (0 : ℝ) < bins b := Nat.cast_pos.mpr (bins_pos b)
    have pc : (p : ℝ) = ((s + 1) / 2 : ℕ) * (s / 2 : ℕ) := by rw [hp, Ky]; exact Nat.cast_mul _ _
    have Xc : (X : ℝ) = (T - 1) * bins b := by rw [hX]; push_cast [Nat.cast_sub hT]; ring
    have hlt' : (X : ℝ) < p := by exact_mod_cast hlt
    set v : ℕ := p * (bins b - 1) with hv
    set d : ℕ := p - X with hd
    have hA : prM b T s ≤ ((v * W / (v + d * d) + 1 : ℕ) : ℝ) / W := by
      have hc := cantelli (R := Fin (bins b)) ((s + 1) / 2) (s / 2) T (p / bins b) (p / bins b * (1 - 1 / bins b))
        (by rw [pc]; simp) (by simp) (by rw [lt_div_iff₀ c0, ← Xc]; exact hlt')
      have vc : (v : ℝ) = p * (bins b - 1) := by
        rw [hv]; push_cast [Nat.cast_sub (bins_pos b)]; ring
      have dc : (d : ℝ) = p - X := by rw [hd, Nat.cast_sub hlt.le]
      have d0 : 0 < d * d := Nat.mul_pos (by omega) (by omega)
      have d0' : (0 : ℝ) < v + d * d := by exact_mod_cast Nat.add_pos_right v d0
      have e1 : (p : ℝ) / bins b * (1 - 1 / bins b) / (p / bins b * (1 - 1 / bins b) + (p / bins b - T + 1) ^ 2) = v / (v + d * d) := by
        have : (p : ℝ) / bins b - T + 1 = d / bins b := by rw [dc, Xc]; field_simp; ring
        have h2 : (p : ℝ) / bins b * (1 - 1 / bins b) = v / (bins b) ^ 2 := by rw [vc]; field_simp
        rw [this, h2, div_pow, ← add_div, div_div_div_cancel_right₀ (by positivity), pow_two (d : ℝ)]
      rw [e1] at hc
      refine hc.trans ?_
      have h3 : v * W < (v + d * d) * (v * W / (v + d * d) + 1) := Nat.lt_mul_div_succ _ (Nat.add_pos_right v d0)
      rw [div_le_div_iff₀ d0' w]
      have : ((v * W : ℕ) : ℝ) ≤ ((v + d * d) * (v * W / (v + d * d) + 1) : ℕ) := by exact_mod_cast h3.le
      push_cast at this ⊢
      linarith
    have hQ : prM b T s ≤ ((qn (bins b - 1) p v (v / d) * W / ((d + v / d) * (d + v / d) * ((d + v / d) * (d + v / d))) + 1 : ℕ) : ℝ) / W := by
      have hq := quart_mod b T s (v / d) hT hlt
      set ee : ℕ := d + v / d
      have e0 : 0 < ee := Nat.add_pos_left (by omega) _
      have e4 : (0 : ℝ) < (ee : ℝ) ^ 4 := by positivity
      set Q := qn (bins b - 1) p v (v / d)
      have h3 : Q * W < (ee * ee * (ee * ee)) * (Q * W / (ee * ee * (ee * ee)) + 1) := Nat.lt_mul_div_succ _ (by positivity)
      set D := Q * W / (ee * ee * (ee * ee))
      have h3' : (Q : ℝ) * W ≤ (ee : ℝ) ^ 4 * ((D : ℝ) + 1) := by
        have h := (Nat.cast_le (α := ℝ)).2 h3.le
        push_cast at h
        linarith [show (ee : ℝ) ^ 4 * ((D : ℝ) + 1) = (ee : ℝ) * ee * (ee * ee) * ((D : ℝ) + 1) by ring]
      have hq' : prM b T s * (ee : ℝ) ^ 4 ≤ Q := hq
      rw [le_div_iff₀ w]
      push_cast
      refine le_of_mul_le_mul_right ?_ e4
      calc prM b T s * W * (ee : ℝ) ^ 4 = (prM b T s * (ee : ℝ) ^ 4) * W := by ring
        _ ≤ (Q : ℝ) * W := mul_le_mul_of_nonneg_right hq' w.le
        _ ≤ (ee : ℝ) ^ 4 * ((D : ℝ) + 1) := h3'
        _ = ((D : ℝ) + 1) * (ee : ℝ) ^ 4 := by ring
    exact cell_pick _ _ _ hA hQ
  · simp only [cond_true]
    rw [div_self w.ne']
    exact prM_le b T s

lemma cheb_ok (b T s : ℕ) (hT : 1 ≤ T) :
    pr2 b T s ≤ (cheb ((T - 1) * 2 ^ b) (2 ^ b - 1) (Ky Nat.mul s) : ℕ) / W := by
  have h := cheb_mod (2^b) T s hT
  rwa [prM_pow, show bins (2^b) = 2^b from if_neg (by positivity)] at h

/-- The rows of the pair table. -/
lemma prow_ok (b T : ℕ) (hT : T < thresholds (2 ^ b)) : Rw (pr2 b (T + 1)) T 2 (prow b) := by
  have key : ∀ (rs : List ℕ) (t : ℕ), (∀ i, ∀ h : i < rs.length, ∃ h' : t + i < (tab b).length, rs[i] = (tab b)[t + i]) →
      Rw (pr2 b (T + 1)) T t rs := by
    intro rs
    induction rs with
    | nil => intro t _; trivial
    | cons r rs ih =>
      intro t h
      obtain ⟨h1, h2⟩ := h 0 (by simp)
      refine ⟨?_, ih (t + 1) fun i hi => ?_⟩
      · have := pair_law (R := Fin (2 ^ b)) (b := b) (by simp) h1 hT
        simp only [List.getElem_cons_zero, add_zero] at h2 this
        rw [h2]
        refine this.trans (le_of_eq ?_)
        rw [W]; push_cast
        rw [div_eq_div_iff (by norm_num) (by norm_num)]; ring
      · obtain ⟨h3, h4⟩ := h (i + 1) (by simpa using hi)
        have e : t + (i + 1) = t + 1 + i := by ring
        refine ⟨by omega, ?_⟩
        rw [List.getElem_cons_succ] at h4
        rw [h4]; congr 1
  refine key _ 2 fun i hi => ?_
  have e : prow b = (tab b).drop 2 := by rw [prow, ← List.drop_one, ← List.drop_one, List.drop_drop]
  have hi' : i < ((tab b).drop 2).length := by rw [← e]; exact hi
  have hl : 2 + i < (tab b).length := by rw [List.length_drop] at hi'; omega
  refine ⟨hl, ?_⟩
  simp only [e, List.getElem_drop]

/-- Growing table. -/
def Mon (A : List ℕ) : Prop := ∀ i, i + 1 < A.length → A.getD i 0 ≤ A.getD (i + 1) 0

/-- Right side of the recursion. -/
noncomputable def rhs (E b : ℕ) (G : ℕ → ℝ) (T : ℕ) : ℝ := G 0 + ∑ t ∈ range E, pr2 b T t * (G (t + 1) - G t)

lemma rhs_eq (E b : ℕ) (G : ℕ → ℝ) (T : ℕ) : rhs E b G T = G 0 + Dd E G (pr2 b T) 0 := by
  rw [rhs, Dd, range_eq_Ico]

lemma rhs_mono {E b : ℕ} {G : ℕ → ℝ} (hG : ∀ t < E, G t ≤ G (t + 1)) {T T' : ℕ} (h : T ≤ T') : rhs E b G T ≤ rhs E b G T' :=
  add_le_add_right (sum_le_sum fun t ht => mul_le_mul_of_nonneg_right (pr2_mono b t h)
    (sub_nonneg.2 (hG t (mem_range.1 ht)))) _

/-- A passed mean bounds the recursion. -/
lemma rhs_of_inv {E b T R v : ℕ} {G : ℕ → ℝ} (h : Inv E G (pr2 b T) R 0 W 0) (hv : R ≤ v * W) : rhs E b G T ≤ v / S := by
  have w := W_pos
  have s := S_pos
  unfold Inv at h
  have hv' : (R : ℝ) ≤ v * W := by exact_mod_cast hv
  rw [rhs_eq, le_div_iff₀ s]
  rw [div_self w.ne', one_mul, Nat.cast_zero, zero_add] at h
  have : W * ((G 0 + Dd E G (pr2 b T) 0) * S) ≤ W * (v : ℝ) := by nlinarith
  exact le_of_mul_le_mul_left this w

/-- Right side of the recursion. -/
noncomputable def rhsM (E b : ℕ) (G : ℕ → ℝ) (T : ℕ) : ℝ := G 0 + ∑ t ∈ range E, prM b T t * (G (t + 1) - G t)

lemma rhsM_eq (E b : ℕ) (G : ℕ → ℝ) (T : ℕ) : rhsM E b G T = G 0 + Dd E G (prM b T) 0 := by
  rw [rhsM, Dd, range_eq_Ico]

lemma rhsM_mono {E b : ℕ} {G : ℕ → ℝ} (hG : ∀ t < E, G t ≤ G (t + 1)) {T T' : ℕ} (h : T ≤ T') : rhsM E b G T ≤ rhsM E b G T' :=
  add_le_add_right (sum_le_sum fun t ht => mul_le_mul_of_nonneg_right (prM_mono b t h)
    (sub_nonneg.2 (hG t (mem_range.1 ht)))) _

/-- A passed mean bounds the recursion. -/
lemma rhsM_of_inv {E b T R v : ℕ} {G : ℕ → ℝ} (h : Inv E G (prM b T) R 0 W 0) (hv : R ≤ v * W) : rhsM E b G T ≤ v / S := by
  have w := W_pos
  have s := S_pos
  unfold Inv at h
  have hv' : (R : ℝ) ≤ v * W := by exact_mod_cast hv
  rw [rhsM_eq, le_div_iff₀ s]
  rw [div_self w.ne', one_mul, Nat.cast_zero, zero_add] at h
  have : W * ((G 0 + Dd E G (prM b T) 0) * S) ≤ W * (v : ℝ) := by nlinarith
  exact le_of_mul_le_mul_left this w

/-- Use every point while a CDF column is available. The rest of the
grid still gets the Cantelli and fourth-moment checks. -/
noncomputable def runWide (u : ℕ → ℕ) (gE : ℕ) (xs : List ℕ) : Pl → ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => Pl → ℕ → ℕ → ℕ) (run u gE)
    (fun x _ ih l => Pl.rec (motive := fun _ => ℕ → ℕ → ℕ) (run u gE .nil)
      (fun p g t _ q acc => one (mn (u p) x) g q acc (ih t)) l) xs

lemma runWide_ok {E b T gE : ℕ} {G : ℕ → ℝ} {u : ℕ → ℕ}
    (hG : ∀ s < E, G s ≤ G (s+1))
    (hu : ∀ s ≤ E, prM b T s ≤ u (Ky Nat.mul s) / W)
    (he : G E * S ≤ gE) :
    ∀ (xs : List ℕ) (l : Pl) (t s q acc : ℕ), Column (bins b) T t xs →
    2 ≤ t → Sq Nat.mul E G t l → s < t → s ≤ E → prM b T s ≤ q / W →
    Inv E G (prM b T) (runWide u gE xs l q acc) s q acc
  | [], l, t, s, q, acc, _, ht, hl, hst, hs, hq => by
    have hk : Ky Nat.mul s < Ky Nat.mul t := by
      by_cases h : s < 2
      · have : Ky Nat.mul s = 0 := by interval_cases s <;> decide
        rw [this, Ky]
        exact Nat.mul_pos (by omega) (by omega)
      exact (Kmul_lt s (by omega)).trans_le
        (Nat.mul_le_mul (by omega : (s+1+1)/2 ≤ (t+1)/2) (by omega : (s+1)/2 ≤ t/2))
    exact run_ok hG (prM_anti b T) hu he Kmul_le l _ s q acc
      (hl.okp Kmul_lt ht hk) le_rfl hs hq
  | _::_, .nil, _, s, q, acc, _, _, _, _, hs, hq =>
    run_ok hG (prM_anti b T) hu he Kmul_le .nil _ s q acc trivial le_rfl hs hq
  | x::xs, .cons p g l, t, s, q, acc, hx, ht, ⟨a,d,e,hl⟩, hst, _, hq => by
    have hv : prM b T t ≤ (mn (u p) x : ℝ) / W := by
      apply cell_pick
      · rw [d]; exact hu t a
      · simpa only [W, prM, Nat.cast_ofNat, show (2:ℝ)^32 = 4294967296 by norm_num] using hx.head
    exact one_ok hG (prM_anti b T) hst.le a hq hv e fun s' q' acc' h' hq' =>
      runWide_ok hG hu he xs l (t+1) s' q' acc' hx.tail (by omega) hl (by omega) (by omega) hq'

private lemma roundedW (n : ℕ) : n ≤ (n + W - 1) / W * W := by
  have h := Nat.lt_mul_div_succ (n + W - 1) (by decide : 0 < W)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm W] at h
  omega

/-- The extra column starts at two reads. Pass [] to use the analytic
bound with the legacy tables where available. Round up once, at the end. -/
noncomputable def cdfM (c : ℕ) (G : Pl) (T : ℕ) (xs : List ℕ) : ℕ :=
  (runWide (cheb ((T-1)*c) (c-1)) (lastG G 0) (tighter xs (legacy c T)) G W 0 + W - 1) / W

theorem cdfM_ok {E b T : ℕ} {G : ℕ → ℝ} {l : Pl} {xs : List ℕ}
    (hn : 2 ≤ E) (hm : ∀ s < E, G s ≤ G (s+1))
    (hg : Sq Nat.mul E G 2 l) (ht : 0 < T) (hx : Column (bins b) T 2 xs) :
    rhsM E b G T ≤ (cdfM (bins b) l T xs : ℝ) / S := by
  have inv := runWide_ok hm (fun s _ => cheb_mod b T s ht)
    (lastG_ok 0 hg (Or.inr hn)) _ l 2 0 W 0 (hx.tighter (legacy_ok _ ht))
    le_rfl hg (by decide) (Nat.zero_le _) (by rw [div_self W_pos.ne']; exact prM_le _ _ _)
  exact rhsM_of_inv inv (roundedW _)

/-- A block of consecutive root prices. A block passes the remaining
survival bound and the accumulated charge on to the next block. -/
noncomputable def priceBlock (u : ℕ → ℕ) (gs : List ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ × ℕ) (fun _ q acc => (q,acc))
    (fun g _ ih s q acc => fn (u s) fun v => fn (s+1) fun s' =>
      cond (Nat.blt v q) (fn (acc + g*(q-v)) (ih s' v)) (ih s' q acc)) gs

/-- Domination of the actual price function at the supplied points. -/
def PricesAt (E : ℕ) (G : ℕ → ℝ) : ℕ → List ℕ → Prop
  | _, [] => True
  | s, g::gs => s ≤ E ∧ G s * S ≤ g ∧ PricesAt E G (s+1) gs

/-- Each chunk has consecutive lengths. The tail may skip lengths, for
instance after survival has fallen to a single unit. -/
def putPrices (s : ℕ) (gs : List ℕ) (tail : Pl) : Pl :=
  match gs with
  | [] => tail
  | g::gs => .cons s g (putPrices (s+1) gs tail)

/-- A checked transition can be substituted into any remaining search. -/
lemma priceBlock_run {u : ℕ → ℕ} {gs : List ℕ} {s q acc q' acc' : ℕ}
    (ok : priceBlock u gs s q acc = (q',acc')) (gE : ℕ) (tail : Pl) :
    run u gE (putPrices s gs tail) q acc = run u gE tail q' acc' := by
  induction gs generalizing s q acc with
  | nil =>
    change (q,acc) = (q',acc') at ok
    cases ok
    rfl
  | cons g gs ih =>
    change (cond (Nat.blt (u s) q) (priceBlock u gs (s+1) (u s) (acc+g*(q-u s)))
      (priceBlock u gs (s+1) q acc)) = _ at ok
    let k := run u gE (putPrices (s+1) gs tail)
    change cond (Nat.blt (u s) q) (k (u s) (acc+g*(q-u s))) (k q acc) = _
    cases h : Nat.blt (u s) q
    · rw [h, cond_false] at ok
      exact ih ok
    · rw [h, cond_true] at ok
      exact ih ok

lemma putPrices_ok {E s p : ℕ} {G : ℕ → ℝ} {gs : List ℕ} {tail : Pl}
    (hp : p < s) (hg : PricesAt E G s gs)
    (ht : Okp Nat.add E G (s+gs.length-1) tail) :
    Okp Nat.add E G p (putPrices s gs tail) := by
  induction gs generalizing p s with
  | nil => exact ht.mono (by simp; omega)
  | cons g gs ih =>
    obtain ⟨hs,hg,rest⟩ := hg
    refine ⟨⟨s,hs,by rw [Ky, Nat.add_eq]; omega,hg⟩,hp,ih (Nat.lt_succ_self s) rest ?_⟩
    rwa [List.length_cons, show s+(gs.length+1) = s+1+gs.length by omega] at ht

theorem rhsM_blocks {E b T gE R : ℕ} {G : ℕ → ℝ} {u : ℕ → ℕ} {l : Pl}
    (hm : ∀ s < E, G s ≤ G (s+1))
    (hu : ∀ s ≤ E, prM b T s ≤ u s / W) (he : G E * S ≤ gE)
    (hl : Okp Nat.add E G 0 l) (ok : run u gE l W 0 ≤ R*W) :
    rhsM E b G T ≤ (R:ℝ) / S := by
  have add (s : ℕ) : Ky Nat.add s = s := by rw [Ky, Nat.add_eq]; omega
  apply rhsM_of_inv _ ok
  exact run_ok hm (prM_anti b T) (fun s hs => by rw [add]; exact hu s hs) he
    (fun s t h => by rw [add,add] at h; exact h.le) _ 0 0 W 0 hl
    (by rw [add]) (Nat.zero_le _) (by rw [div_self W_pos.ne']; exact prM_le _ _ _)

/-- Length of the next cell. -/
def stp2 (D T : ℕ) : ℕ := if T < D then 1 else T / D

lemma cells_ok {E b gE M D : ℕ} {G : ℕ → ℝ} {Gl : Pl} (hG : ∀ t < E, G t ≤ G (t + 1)) (hGl : Sq Nat.mul E G 2 Gl) (hE : G E * S ≤ gE) :
    ∀ (vs : List ℕ) (T pv : ℕ) (l cs : Pl) (k : ℕ), cells (2 ^ b) gE D M (prow b) Gl vs T pv l cs = true → 1 ≤ T → k ≤ T →
      Okp Nat.mul E G 0 l → Okp Nat.mul E G 0 cs → ∀ i < (expd D vs T k).length,
        rhs E b G (T - k + 1 + i) ≤ ((expd D vs T k).getD i 0 : ℝ) / S ∧ pv ≤ (expd D vs T k).getD i 0 ∧
        (i + 1 < (expd D vs T k).length → (expd D vs T k).getD i 0 ≤ (expd D vs T k).getD (i + 1) 0)
  | [], _, _, _, _, _, _, _, _, _, _, i, hi => by simp [expd] at hi
  | v :: vs, T, pv, l, cs, k, h, hT, hk, hl, hc, i, hi => by
    set X := (T - 1) * 2 ^ b with hX
    set thr := X + (X / 8 + (16 * 2 ^ b + M)) with hthr
    have hstep : T + cond (Nat.blt T D) 1 (T / D) = T + stp2 D T := by
      unfold stp2
      by_cases h : T < D
      · rw [if_pos h, show Nat.blt T D = true from Nat.ble_eq_true_of_le h]; rfl
      · rw [if_neg h, show Nat.blt T D = false from Bool.eq_false_iff.2 fun h' => h (Nat.le_of_ble_eq_true h')]; rfl
    have h' : cond (Nat.ble pv v) (cond (Nat.ble
          (cond (Nat.ble T (thresholds (2 ^ b))) (run0 (cheb X (2 ^ b - 1)) gE (headP (dropP thr cs)) (T - 1) (dropP thr cs) (prow b) Gl W 0)
            (run1 (cheb X (2 ^ b - 1)) gE (headP (dropP thr cs)) (dropP thr cs) (dropP X l) W 0))
          (v * W)) (cells (2 ^ b) gE D M (prow b) Gl vs (T + cond (Nat.blt T D) 1 (T / D)) v (dropP X l) (dropP thr cs)) false) false = true := h
    rw [hstep] at h'
    obtain ⟨h1, h2, h3⟩ : Nat.ble pv v = true ∧ Nat.ble
          (cond (Nat.ble T (thresholds (2 ^ b))) (run0 (cheb X (2 ^ b - 1)) gE (headP (dropP thr cs)) (T - 1) (dropP thr cs) (prow b) Gl W 0)
            (run1 (cheb X (2 ^ b - 1)) gE (headP (dropP thr cs)) (dropP thr cs) (dropP X l) W 0)) (v * W) = true ∧
          cells (2 ^ b) gE D M (prow b) Gl vs (T + stp2 D T) v (dropP X l) (dropP thr cs) = true := by
      revert h'
      generalize Nat.ble pv v = a
      generalize Nat.ble _ (v * W) = c
      cases a <;> cases c <;> simp
    have h1 := Nat.le_of_ble_eq_true h1
    have h2 := Nat.le_of_ble_eq_true h2
    have hl' := dropP_ok X hl
    have hc' := dropP_ok thr hc
    have w := W_pos
    have q0 : pr2 b T 0 ≤ (W : ℕ) / W := by rw [div_self w.ne']; exact pr2_le _ _ _
    have hv : rhs E b G T ≤ v / S := by
      refine rhs_of_inv (R := _) ?_ h2
      cases hlim : Nat.ble T (thresholds (2 ^ b))
      · exact run1_ok hG (pr2_anti b T) (fun s _ => cheb_ok b T s hT) hE Kmul_le _ _ 0 0 W 0 hl' hc' (by simp [Ky]) (Nat.zero_le _) q0
      · have hlim := Nat.le_of_ble_eq_true hlim
        refine run0_ok hG (pr2_anti b T) (fun s _ => cheb_ok b T s hT) hE Kmul_le Kmul_lt (T - 1) _ _ _ 2 0 0 W 0 ?_ le_rfl hGl
          (by decide) hc' (by simp [Ky]) (Nat.zero_le _) q0
        have := prow_ok b (T - 1) (by omega)
        rwa [Nat.sub_add_cancel hT] at this
    have hs : stp2 D T ≤ T + stp2 D T := Nat.le_add_left _ _
    have ih := cells_ok (M := M) (D := D) hG hGl hE vs (T + stp2 D T) v (dropP X l) (dropP thr cs) (stp2 D T) h3 (by omega) hs hl' hc'
    have e : expd D (v :: vs) T k = List.replicate k v ++ expd D vs (T + stp2 D T) (stp2 D T) := rfl
    rw [e] at hi ⊢
    set L := expd D vs (T + stp2 D T) (stp2 D T)
    have left : ∀ i < k, (List.replicate k v ++ L).getD i 0 = v := fun i hi => by
      rw [List.getD_append _ _ _ _ (by simpa using hi)]; simp [List.getD_eq_getElem?_getD, hi]
    have right : ∀ i, k ≤ i → (List.replicate k v ++ L).getD i 0 = L.getD (i - k) 0 := fun i hi => by
      rw [List.getD_append_right _ _ _ _ (by simpa using hi)]; simp
    rw [List.length_append, List.length_replicate] at hi ⊢
    by_cases hik : i < k
    · rw [left i hik]
      refine ⟨(rhs_mono hG (by omega)).trans hv, h1, fun hi1 => ?_⟩
      by_cases h4 : i + 1 < k
      · rw [left _ h4]
      · rw [right _ (by omega)]; exact (ih (i + 1 - k) (by omega)).2.1
    · rw [right i (by omega)]
      obtain ⟨a1, a2, a3⟩ := ih (i - k) (by omega)
      refine ⟨?_, h1.trans a2, fun hi1 => ?_⟩
      · rwa [show T + stp2 D T - stp2 D T + 1 + (i - k) = T - k + 1 + i by omega] at a1
      · rw [right _ (by omega), show i + 1 - k = i - k + 1 by omega]
        exact a3 (by omega)

section
variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V] (π : V → N) (res : ∀ b, N → Fin (bins b)) (z : ℝ)

/-- `A` bounds the moments below the node. -/
def Bd (s : Shp) (A : List ℕ) : Prop := ∀ j ≤ s.cap, Mo π res z s j ≤ (A.getD j 0 : ℝ) / S

variable {π res z}

lemma cost_mono (hz : 1 ≤ z) {A B : List ℕ} (mA : Mon A) (mB : Mon B) {C : ℕ} (hA : C < A.length) (hB : C < B.length) :
    ∀ t < 2 * C, cost z A B t ≤ cost z A B (t + 1) := by
  intro t ht
  have s := S_pos
  unfold cost
  have h1 : A.getD ((t + 1) / 2) 0 ≤ A.getD ((t + 1 + 1) / 2) 0 := by
    rcases (by omega : (t + 1 + 1) / 2 = (t + 1) / 2 ∨ (t + 1 + 1) / 2 = (t + 1) / 2 + 1) with h | h
    · rw [h]
    · rw [h]; exact mA _ (by omega)
  have h2 : B.getD (t / 2) 0 ≤ B.getD ((t + 1) / 2) 0 := by
    rcases (by omega : (t + 1) / 2 = t / 2 ∨ (t + 1) / 2 = t / 2 + 1) with h | h
    · rw [h]
    · rw [h]; exact mB _ (by omega)
  have h1' : (A.getD ((t + 1) / 2) 0 : ℝ) ≤ A.getD ((t + 1 + 1) / 2) 0 := by exact_mod_cast h1
  have h2' : (B.getD (t / 2) 0 : ℝ) ≤ B.getD ((t + 1) / 2) 0 := by exact_mod_cast h2
  have h3 : z ^ t ≤ z ^ (t + 1) := pow_le_pow_right₀ hz (by omega)
  gcongr

/-- The recursion with the tables of the children. -/
lemma join_rhs [Nonempty V] (hz : 1 ≤ z) {A B : List ℕ} (mA : Mon A) (mB : Mon B) {C : ℕ}
    (hA : C < A.length) (hB : C < B.length) (b n T : ℕ) (l r : Shp) (hb : Bal fun v => res b (π v)) (hc : l.cap = r.cap) (hC : l.cap ≤ C)
    (hl : Bd π res z l A) (hr : Bd π res z r B) : Mo π res z (join b n l r) T ≤ rhsM (2 * C) b (cost z A B) T := by
  have hm := cost_mono hz mA mB hA hB
  have h := Mo_join π res z hz b n T l r hb hc (fun j => (A.getD j 0 : ℝ) / S) (fun j => (B.getD j 0 : ℝ) / S) hl
    (fun j hj => hr j (by omega)) (prM b T) (fun s _ => le_rfl) (fun s hs => hm s (by omega))
  refine h.trans ?_
  unfold rhsM
  refine add_le_add (le_of_eq (by simp [cost])) ?_
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun t ht _ =>
    mul_nonneg (prM_nonneg _ _ _) (sub_nonneg.2 (hm t (mem_range.1 ht)))

/-- A child table times the likelihood-ratio allowance for its draws. -/
def BdMul (π : V → N) (res : ∀ b, N → Fin (bins b)) (z d : ℝ) (s : Shp) (A : List ℕ) :=
  ∀ j ≤ s.cap, Mo π res z s j ≤ d * ((A.getD j 0 : ℝ) / S)

/-- Multiply child allowances and charge this join once. The initial
cost is nonnegative, so it too may be multiplied by the join allowance. -/
theorem join_rhs_scaled [Nonempty V] (hz : 1 ≤ z) {A B : List ℕ} (mA : Mon A) (mB : Mon B) {C : ℕ}
    (hA : C < A.length) (hB : C < B.length) (b n T : ℕ) (l r : Shp)
    {d e ρ : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (hρ : 1 ≤ ρ)
    (hb : ∀ s < l.cap + l.cap, pr (fun h : Fin l.cap ⊕ Fin l.cap → V =>
      (disc (eqr (res b)) (List.ofFn fun i => π (h (Sum.inl i)))
        (List.ofFn fun i => π (h (Sum.inr i))) s).length < T) ≤ ρ * prM b T s)
    (hc : l.cap = r.cap) (hC : l.cap ≤ C)
    (hl : BdMul π res z d l A) (hr : BdMul π res z e r B) :
    Mo π res z (join b n l r) T ≤ ρ * (d*e) * rhsM (2*C) b (cost z A B) T := by
  let L := fun j => d * ((A.getD j 0 : ℝ) / S)
  let H := fun j => e * ((B.getD j 0 : ℝ) / S)
  have f (s : ℕ) : z^s * (L ((s+1)/2) * H (s/2)) = (d*e)*cost z A B s := by
    unfold L H cost
    ring
  have hm := cost_mono hz mA mB hA hB
  have h := Mo_join_of_tail π res z hz b n T l r ρ hb hc L H hl (fun j hj => hr j (by omega))
    (fun s hs => by rw [f,f]; exact mul_le_mul_of_nonneg_left (hm s (by omega)) (mul_nonneg hd he))
  refine h.trans ?_
  unfold rhsM
  rw [mul_add, Finset.mul_sum]
  refine add_le_add ?_ ?_
  · have eq : L 0 * H 0 = (d*e)*cost z A B 0 := by simpa using f 0
    rw [eq, mul_assoc ρ]
    apply le_mul_of_one_le_left _ hρ
    unfold cost
    rw [pow_zero]
    positivity
  · have nn : 0 ≤ ρ := zero_le_one.trans hρ
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))
      (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
       (fun t ht _ => mul_nonneg (by positivity)
         (mul_nonneg (prM_nonneg _ _ _) (sub_nonneg.2 (hm t (mem_range.1 ht))))))
    rw [f, f]
    unfold prM
    ring

lemma full_ok {zn b C : ℕ} {A B vs : List ℕ} (hz : 1 ≤ z) (hzn : z * S ≤ zn) (mA : Mon A) (mB : Mon B)
    (a0 : A.getD 0 0 = S) (b0 : B.getD 0 0 = S) (h : lev zn b C A B vs = true) :
    (C < A.length ∧ C < B.length) ∧ Mon (full 200 vs) ∧ (full 200 vs).getD 0 0 = S ∧
      ∀ T < (full 200 vs).length, rhs (2 * C) b (cost z A B) T ≤ ((full 200 vs).getD T 0 : ℝ) / S := by
  simp only [lev, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1 := Nat.le_of_ble_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  have h3 := Nat.le_of_ble_eq_true h3
  have z0 : 0 ≤ z := by linarith
  have s := S_pos
  have hg := grid_ok Nat.mul z0 hzn h3 h1 h2
  have hm := cost_mono hz mA mB h1 h2
  rw [fn_eq] at h4
  have k := cells_ok hm hg (lastG_ok 0 hg (Or.inr (by omega))) vs 1 S _ _ 1 h4 le_rfl le_rfl
    (hg.okp Kmul_lt le_rfl (by decide)) (thin_ok Kmul_lt 48 2 le_rfl (by decide) hg)
  refine ⟨⟨h1, h2⟩, fun i hi => ?_, rfl, fun T hT => ?_⟩
  · simp only [full, List.length_cons] at hi ⊢
    cases i with
    | zero => exact (k 0 (by omega)).2.1
    | succ i => exact (k i (by omega)).2.2 (by omega)
  · simp only [full, List.length_cons] at hT ⊢
    cases T with
    | zero =>
      have : ∀ t, pr2 b 0 t = 0 := fun t => by simp [pr2, pT, pr]
      simp only [rhs, this, zero_mul, sum_const_zero, add_zero]
      rw [cost, show (0 + 1) / 2 = 0 from rfl, a0, b0, pow_zero, List.getD_cons_zero, div_self s.ne']
      norm_num
    | succ T =>
      have := (k T (by omega)).1
      rw [show 1 - 1 + 1 + T = T + 1 by omega] at this
      rwa [List.getD_cons_succ]

end

end ShrincsGolfCandidate.Match.Cost
end
