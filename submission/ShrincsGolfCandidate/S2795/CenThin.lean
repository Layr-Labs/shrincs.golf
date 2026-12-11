import VCVio.OracleComp.ProbComp
import VCVio.EvalDist.Expectation
import Mathlib.Data.Nat.Choose.Basic

/-!
# Signatures at one position (`CenThin.lean`)

`n` independent digests, position `p` with probability `r p`, few-time choice uniform. `at1 p t` lists the choices that the tape `t` has
at `p`. First part: law of one position. Second part: two positions are almost independent if only short lists count.
-/

namespace ShrincsGolfCandidate.S2795.Cen

open OracleComp OracleComp.EvalDist
open scoped BigOperators ENNReal

set_option linter.unusedSectionVars false

variable {Pos Body D : Type} [Fintype Pos] [DecidableEq Pos] [Fintype Body]

/-- Mean over a uniform body, and over a list of `k` of them. -/
noncomputable def mC (φ : Body → ℝ≥0∞) : ℝ≥0∞ := (Fintype.card Body : ℝ≥0∞)⁻¹ * ∑ b, φ b
noncomputable def mL : Nat → (List Body → ℝ≥0∞) → ℝ≥0∞
  | 0, φ => φ []
  | k + 1, φ => mC fun b => mL k fun l => φ (b :: l)

theorem mC_mono {φ ψ : Body → ℝ≥0∞} (h : ∀ b, φ b ≤ ψ b) : mC φ ≤ mC ψ := by
  unfold mC; gcongr; exact h _
theorem mC_add (φ ψ : Body → ℝ≥0∞) : mC (fun b => φ b + ψ b) = mC φ + mC ψ := by
  unfold mC; rw [Finset.sum_add_distrib, mul_add]
theorem mC_mul (c : ℝ≥0∞) (φ : Body → ℝ≥0∞) : mC (fun b => c * φ b) = c * mC φ := by
  unfold mC; rw [← Finset.mul_sum]; ring
theorem mC_mul' (c : ℝ≥0∞) (φ : Body → ℝ≥0∞) : mC (fun b => φ b * c) = mC φ * c := by
  unfold mC; rw [← Finset.sum_mul]; ring
theorem mC_const [Nonempty Body] (c : ℝ≥0∞) : mC (fun _ : Body => c) = c := by
  unfold mC
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _), one_mul]

theorem mL_mono : ∀ (k : Nat) {φ ψ : List Body → ℝ≥0∞}, (∀ l, l.length = k → φ l ≤ ψ l) → mL k φ ≤ mL k ψ
  | 0, _, _, h => h [] rfl
  | k + 1, _, _, h => mC_mono fun b => mL_mono k fun l hl => h (b :: l) (by simp [hl])

/-- The bodies of `t` at position `p`. -/
def at1 (pos : D → Pos) (bod : D → Body) (p : Pos) (t : List D) : List Body := t.filterMap fun x => if pos x = p then some (bod x) else none

theorem at1_cons (pos : D → Pos) (bod : D → Body) (p : Pos) (x : D) (t : List D) :
    at1 pos bod p (x :: t) = if pos x = p then bod x :: at1 pos bod p t else at1 pos bod p t := by
  unfold at1; rw [List.filterMap_cons]; split_ifs <;> rfl

/-- `d` draws position `p` with probability `r p` and a uniform body; `T n` is a tape of `n` draws. -/
structure Law (pos : D → Pos) (bod : D → Body) (r : Pos → ℝ≥0∞) (d : ProbComp D) (T : Nat → ProbComp (List D)) : Prop where
  one : ∑ p, r p = 1
  draw : ∀ F : Pos → Body → ℝ≥0∞, expectedValue d (fun x => F (pos x) (bod x)) = ∑ p, r p * mC (F p)
  zero : ∀ g, expectedValue (T 0) g = g []
  succ : ∀ n g, expectedValue (T (n + 1)) g = expectedValue d fun x => expectedValue (T n) fun t => g (x :: t)

theorem ev_const (mx : ProbComp D) (c : ℝ≥0∞) : expectedValue mx (fun _ => c) = c := expectedValue_const (by simp) c
theorem ev_mul (mx : ProbComp D) (c : ℝ≥0∞) (g : D → ℝ≥0∞) : expectedValue mx (fun x => c * g x) = c * expectedValue mx g := by
  simp only [mul_comm c]; exact expectedValue_mul_const mx g c
theorem ev_sum {ι : Type} (mx : ProbComp D) (s : Finset ι) (g : ι → D → ℝ≥0∞) :
    expectedValue mx (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, expectedValue mx (g i) := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact ev_const mx 0
  | cons a s ha ih => simp only [Finset.sum_cons]; rw [expectedValue_add, ih]

/-- Probability of every other position. -/
noncomputable def oth (r : Pos → ℝ≥0∞) (p : Pos) : ℝ≥0∞ := ∑ q ∈ Finset.univ.erase p, r q

section
variable {pos : D → Pos} {bod : D → Body} {r : Pos → ℝ≥0∞} {d : ProbComp D} {T : Nat → ProbComp (List D)} [Nonempty Body]

/-- One more digest, seen from position `p`. -/
theorem Law.step (L : Law pos bod r d T) (p : Pos) (φ : List Body → ℝ≥0∞) (n : Nat) :
    expectedValue (T (n + 1)) (fun t => φ (at1 pos bod p t)) =
      r p * mC (fun b => expectedValue (T n) fun t => φ (b :: at1 pos bod p t)) + oth r p * expectedValue (T n) fun t => φ (at1 pos bod p t) := by
  rw [L.succ]
  have h := L.draw fun q b => expectedValue (T n) fun t => φ (if q = p then b :: at1 pos bod p t else at1 pos bod p t)
  simp only [at1_cons]
  rw [h, ← Finset.add_sum_erase _ _ (Finset.mem_univ p), oth, Finset.sum_mul]
  congr 1
  · simp only [↓reduceIte]
  · refine Finset.sum_congr rfl fun q hq => ?_
    simp only [if_neg (Finset.ne_of_mem_erase hq), mC_const]

theorem Law.oth_le (L : Law pos bod r d T) (p : Pos) : oth r p ≤ 1 := by
  rw [← L.one]; exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
theorem Law.add_oth (L : Law pos bod r d T) (p : Pos) : r p + oth r p = 1 := by
  rw [← L.one]; exact Finset.add_sum_erase _ _ (Finset.mem_univ p)

/-- **Load law**: exactly `k` digests at `p`. -/
theorem Law.eq_load (L : Law pos bod r d T) (p : Pos) : ∀ (n k : Nat) (φ : List Body → ℝ≥0∞),
    expectedValue (T n) (fun t => if (at1 pos bod p t).length = k then φ (at1 pos bod p t) else 0) =
      (n.choose k : ℝ≥0∞) * r p ^ k * oth r p ^ (n - k) * mL k φ
  | 0, 0, φ => by rw [L.zero]; simp [at1, mL]
  | 0, k + 1, φ => by rw [L.zero]; simp [at1]
  | n + 1, 0, φ => by
      rw [L.step p (fun l => if l.length = 0 then φ l else 0) n, L.eq_load p n 0 φ]
      have : mC (fun b : Body => expectedValue (T n) fun t => if (b :: at1 pos bod p t).length = 0 then φ (b :: at1 pos bod p t) else 0) = 0 := by
        simp only [List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, ev_const]; exact mC_const 0
      rw [this]; simp [pow_succ]; ring
  | n + 1, k + 1, φ => by
      rw [L.step p (fun l => if l.length = k + 1 then φ l else 0) n, L.eq_load p n (k + 1) φ]
      have : mC (fun b : Body => expectedValue (T n) fun t => if (b :: at1 pos bod p t).length = k + 1 then φ (b :: at1 pos bod p t) else 0) =
          (n.choose k : ℝ≥0∞) * r p ^ k * oth r p ^ (n - k) * mL (k + 1) φ := by
        simp only [List.length_cons, Nat.add_right_cancel_iff]
        have e : ∀ b : Body, _ := fun b => L.eq_load p n k fun l => φ (b :: l)
        simp only [e]
        rw [mC_mul]; rfl
      rw [this, Nat.choose_succ_succ, Nat.succ_sub_succ]
      rcases Nat.lt_or_ge n (k + 1) with h | h
      · rw [Nat.choose_eq_zero_of_lt h]; push_cast; ring
      · rw [show n - k = (n - (k + 1)) + 1 by omega]; push_cast; ring

/-- At least `m` digests at `p`. -/
theorem Law.ge_load (L : Law pos bod r d T) (p : Pos) : ∀ n m : Nat,
    expectedValue (T n) (fun t => if m ≤ (at1 pos bod p t).length then 1 else 0) ≤ (n.choose m : ℝ≥0∞) * r p ^ m
  | n, 0 => by simp only [Nat.zero_le, if_true, ev_const]; simp
  | 0, m + 1 => by rw [L.zero]; simp [at1]
  | n + 1, m + 1 => by
      rw [L.step p (fun l => if m + 1 ≤ l.length then 1 else 0) n]
      simp only [List.length_cons, Nat.add_le_add_iff_right, mC_const]
      refine (add_le_add (mul_le_mul' le_rfl (L.ge_load p n m)) (mul_le_mul' (L.oth_le p) (L.ge_load p n (m + 1)))).trans (le_of_eq ?_)
      rw [Nat.choose_succ_succ]; push_cast; ring

/-- A function of loads `1..K` against load weights `w`. -/
theorem Law.le_loads (L : Law pos bod r d T) (p : Pos) (n K : Nat) (φ : List Body → ℝ≥0∞) (h0 : φ [] = 0) (hK : ∀ l, K < l.length → φ l = 0)
    (w : Nat → ℝ≥0∞) (hw : ∀ i < K, (n.choose (i + 1) : ℝ≥0∞) * r p ^ (i + 1) * oth r p ^ (n - (i + 1)) ≤ w (i + 1)) :
    expectedValue (T n) (fun t => φ (at1 pos bod p t)) ≤ ∑ i ∈ Finset.range K, w (i + 1) * mL (i + 1) φ := by
  have e : ∀ t, φ (at1 pos bod p t) ≤ ∑ i ∈ Finset.range K, if (at1 pos bod p t).length = i + 1 then φ (at1 pos bod p t) else 0 := fun t => by
    generalize at1 pos bod p t = l
    rcases Nat.eq_zero_or_pos l.length with h | h
    · rw [List.length_eq_zero_iff.mp h, h0]; exact zero_le
    · rcases Nat.lt_or_ge K l.length with h' | h'
      · rw [hK l h']; exact zero_le
      · refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.mpr (show l.length - 1 < K by omega)))
        rw [if_pos (by omega)]
  refine (expectedValue_mono _ e).trans ?_
  rw [ev_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [L.eq_load]
  exact mul_le_mul' (hw i (Finset.mem_range.mp hi)) le_rfl

/-! ### Two positions -/

noncomputable def oth2 (r : Pos → ℝ≥0∞) (p q : Pos) : ℝ≥0∞ := ∑ x ∈ (Finset.univ.erase p).erase q, r x

theorem oth_eq {p q : Pos} (h : p ≠ q) (r : Pos → ℝ≥0∞) : oth r p = r q + oth2 r p q :=
  (Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ q⟩)).symm

theorem oth2_comm (r : Pos → ℝ≥0∞) (p q : Pos) : oth2 r p q = oth2 r q p := by unfold oth2; rw [Finset.erase_right_comm]

theorem Law.step2 (L : Law pos bod r d T) {p q : Pos} (h : p ≠ q) (φ ψ : List Body → ℝ≥0∞) (n : Nat) :
    expectedValue (T (n + 1)) (fun t => φ (at1 pos bod p t) * ψ (at1 pos bod q t)) =
      r p * mC (fun b => expectedValue (T n) fun t => φ (b :: at1 pos bod p t) * ψ (at1 pos bod q t)) +
      (r q * mC (fun b => expectedValue (T n) fun t => φ (at1 pos bod p t) * ψ (b :: at1 pos bod q t)) +
        oth2 r p q * expectedValue (T n) fun t => φ (at1 pos bod p t) * ψ (at1 pos bod q t)) := by
  rw [L.succ]
  have e := L.draw fun x b => expectedValue (T n) fun t =>
    φ (if x = p then b :: at1 pos bod p t else at1 pos bod p t) * ψ (if x = q then b :: at1 pos bod q t else at1 pos bod q t)
  simp only [at1_cons]
  rw [e, ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase (Finset.univ.erase p) _ (Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ q⟩), oth2, Finset.sum_mul]
  congr 1
  · simp only [↓reduceIte, if_neg h]
  congr 1
  · simp only [↓reduceIte, if_neg h.symm]
  · refine Finset.sum_congr rfl fun x hx => ?_
    have h1 := Finset.ne_of_mem_erase hx
    have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
    simp only [if_neg h1, if_neg h2, mC_const]

/-- **Two positions**: a factor `γ` per signature pays for the dependence. -/
theorem Law.two (L : Law pos bod r d T) {p q : Pos} (h : p ≠ q) {γ : ℝ≥0∞} (hp : 1 ≤ γ * oth r p) (hq : 1 ≤ γ * oth r q) :
    ∀ (n : Nat) (φ ψ : List Body → ℝ≥0∞), expectedValue (T n) (fun t => φ (at1 pos bod p t) * ψ (at1 pos bod q t)) ≤
      expectedValue (T n) (fun t => γ ^ (at1 pos bod p t).length * φ (at1 pos bod p t)) *
        expectedValue (T n) (fun t => γ ^ (at1 pos bod q t).length * ψ (at1 pos bod q t))
  | 0, φ, ψ => by simp only [L.zero]; simp [at1]
  | n + 1, φ, ψ => by
      rw [L.step2 h, L.step p (fun l => γ ^ l.length * φ l), L.step q (fun l => γ ^ l.length * ψ l)]
      have i1 := mC_mono fun b => L.two h hp hq n (fun l => φ (b :: l)) ψ
      have i2 := mC_mono fun b => L.two h hp hq n φ (fun l => ψ (b :: l))
      have i3 := L.two h hp hq n φ ψ
      rw [mC_mul'] at i1
      rw [mC_mul] at i2
      simp only [List.length_cons, pow_succ', mul_assoc, ev_mul, mC_mul]
      set G0 := expectedValue (T n) fun t => γ ^ (at1 pos bod p t).length * φ (at1 pos bod p t)
      set H0 := expectedValue (T n) fun t => γ ^ (at1 pos bod q t).length * ψ (at1 pos bod q t)
      set G1 := mC fun b => expectedValue (T n) fun t => γ ^ (at1 pos bod p t).length * φ (b :: at1 pos bod p t)
      set H1 := mC fun b => expectedValue (T n) fun t => γ ^ (at1 pos bod q t).length * ψ (b :: at1 pos bod q t)
      have hc : oth2 r p q ≤ oth r p * oth r q := by
        have e := L.add_oth p
        have e1 := oth_eq h r
        have e2 := oth_eq h.symm r
        rw [← oth2_comm] at e2
        rw [e1] at e
        rw [e1, e2]
        calc oth2 r p q = oth2 r p q * (r p + (r q + oth2 r p q)) := by rw [e, mul_one]
          _ ≤ oth2 r p q * (r p + (r q + oth2 r p q)) + r p * r q := le_self_add
          _ = _ := by ring
      calc _ ≤ r p * (G1 * H0) + (r q * (G0 * H1) + oth r p * oth r q * (G0 * H0)) := by gcongr
        _ ≤ r p * (G1 * H0) * (γ * oth r q) + (r q * (G0 * H1) * (γ * oth r p) + oth r p * oth r q * (G0 * H0)) := by
            exact add_le_add (le_mul_of_one_le_right zero_le hq) (add_le_add (le_mul_of_one_le_right zero_le hp) le_rfl)
        _ ≤ r p * (G1 * H0) * (γ * oth r q) + (r q * (G0 * H1) * (γ * oth r p) + oth r p * oth r q * (G0 * H0)) +
              r p * (γ * G1) * (r q * (γ * H1)) := le_self_add
        _ = _ := by ring

/-- **Second moment** of a weighted sum over positions, when only lists of length at most `K` count. -/
theorem Law.second (L : Law pos bod r d T) {γ : ℝ≥0∞} (h1 : 1 ≤ γ) (hg : ∀ p, 1 ≤ γ * oth r p) (n K : Nat) (f : Pos → List Body → ℝ≥0∞)
    (hK : ∀ p l, K < l.length → f p l = 0) :
    expectedValue (T n) (fun t => (∑ p, r p * f p (at1 pos bod p t)) ^ 2) ≤
      ∑ p, r p ^ 2 * expectedValue (T n) (fun t => f p (at1 pos bod p t) ^ 2) +
        γ ^ (2 * K) * expectedValue (T n) (fun t => ∑ p, r p * f p (at1 pos bod p t)) ^ 2 := by
  have hk : ∀ p, expectedValue (T n) (fun t => γ ^ (at1 pos bod p t).length * f p (at1 pos bod p t)) ≤
      γ ^ K * expectedValue (T n) fun t => f p (at1 pos bod p t) := fun p => by
    rw [← ev_mul]
    refine expectedValue_mono _ fun t => ?_
    generalize at1 pos bod p t = l
    rcases Nat.lt_or_ge K l.length with h | h
    · rw [hK p l h, mul_zero, mul_zero]
    · exact mul_le_mul' (pow_le_pow_right₀ h1 h) le_rfl
  set m : Pos → ℝ≥0∞ := fun p => expectedValue (T n) fun t => f p (at1 pos bod p t) with hm
  have e : ∀ p q, r p * r q * expectedValue (T n) (fun t => f p (at1 pos bod p t) * f q (at1 pos bod q t)) ≤
      (if q = p then r p ^ 2 * expectedValue (T n) (fun t => f p (at1 pos bod p t) ^ 2) else 0) + γ ^ (2 * K) * ((r p * m p) * (r q * m q)) := by
    intro p q
    by_cases h : q = p
    · subst h; rw [if_pos rfl]; refine le_trans (le_of_eq ?_) le_self_add
      simp only [sq]
    · rw [if_neg h, zero_add]
      calc _ ≤ r p * r q * ((γ ^ K * m p) * (γ ^ K * m q)) :=
            mul_le_mul' le_rfl ((L.two (Ne.symm h) (hg p) (hg q) n _ _).trans (mul_le_mul' (hk p) (hk q)))
        _ = _ := by rw [two_mul, pow_add]; ring
  calc _ = ∑ p, ∑ q, r p * r q * expectedValue (T n) (fun t => f p (at1 pos bod p t) * f q (at1 pos bod q t)) := by
        have e0 : ∀ t : List D, (∑ p, r p * f p (at1 pos bod p t)) ^ 2 =
            ∑ p, ∑ q, r p * r q * (f p (at1 pos bod p t) * f q (at1 pos bod q t)) := fun t => by
          rw [sq, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
        simp only [e0, ev_sum, ev_mul]
    _ ≤ ∑ p, ∑ q, ((if q = p then r p ^ 2 * expectedValue (T n) (fun t => f p (at1 pos bod p t) ^ 2) else 0) +
          γ ^ (2 * K) * ((r p * m p) * (r q * m q))) := Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => e p q
    _ = _ := by
        have e1 : ∑ p, ∑ q, γ ^ (2 * K) * ((r p * m p) * (r q * m q)) = γ ^ (2 * K) * (∑ p, r p * m p) ^ 2 := by
          rw [sq, Finset.sum_mul_sum]; simp only [Finset.mul_sum]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [e1, ev_sum]; simp only [ev_mul, hm]

end

end ShrincsGolfCandidate.S2795.Cen
