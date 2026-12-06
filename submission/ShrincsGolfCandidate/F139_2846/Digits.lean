import ShrincsGolf
import Mathlib.Data.BitVec
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Hypertree parameters and fixed-sum WOTS unranking. -/

namespace ShrincsGolfCandidate.F139_2846.Digits

open BigOperators

def htN : Fin 4 → Nat
  | ⟨0, _⟩ => 1024
  | ⟨1, _⟩ => 1024
  | ⟨2, _⟩ => 512
  | ⟨3, _⟩ => 256

def htH : Fin 4 → Nat
  | ⟨0, _⟩ => 10
  | ⟨1, _⟩ => 10
  | ⟨2, _⟩ => 9
  | ⟨3, _⟩ => 8

def htW : Fin 4 → Nat
  | 0 => 36
  | 1 => 43
  | 2 => 54
  | 3 => 70

def htL : Fin 4 → Nat
  | 0 => 23
  | 1 => 22
  | 2 => 21
  | 3 => 20

def htTargetSum : Fin 4 → Nat
  | 0 => 360
  | 1 => 403
  | 2 => 448
  | 3 => 506

def htT : Fin 4 → Nat
  | 0 => 53139
  | 1 => 51930
  | 2 => 43112
  | 3 => 41194

def htKr : Fin 4 → Nat
  | 0 => 97866
  | 1 => 95639
  | 2 => 79398
  | 3 => 75867

def htKt : Fin 4 → Nat
  | 0 => 347141347667617
  | 1 => 355223263502976
  | 2 => 427879571203134
  | 3 => 447801720486224

def htVerifyChains : Fin 4 → Nat := htTargetSum

def htSignChains (l : Fin 4) : Nat := htL l * (htW l - 1) - htTargetSum l

theorem htL_values :
    htL 0 = 23 ∧ htL 1 = 22 ∧ htL 2 = 21 ∧ htL 3 = 20 := by decide

theorem htVerifyChains_values :
    htVerifyChains 0 = 360 ∧ htVerifyChains 1 = 403 ∧
      htVerifyChains 2 = 448 ∧ htVerifyChains 3 = 506 := by decide

theorem htL_le_23 (layer : Fin 4) : htL layer ≤ 23 := by
  fin_cases layer <;> decide

theorem htW_pos (layer : Fin 4) : 0 < htW layer := by
  fin_cases layer <;> decide

theorem htT_pos (layer : Fin 4) : 0 < htT layer := by
  fin_cases layer <;> decide

theorem htN_eq_pow (layer : Fin 4) : htN layer = 2 ^ htH layer := by
  fin_cases layer <;> decide

theorem htH_pos (layer : Fin 4) : 0 < htH layer := by
  fin_cases layer <;> decide

/-- Extract `i`-th base-`w` digit of `x`. -/
def baseWDigit (w x i : Nat) : Nat := (x / w ^ i) % w

/-- Reassemble `k` base-`w` digits into a natural `< w^k`. -/
def ofBaseW (w k : Nat) (f : Fin k → Nat) : Nat :=
  ∑ i : Fin k, f i * w ^ i.val

theorem ofBaseW_lt (w : Nat) (_hw : 0 < w) (k : Nat) (f : Fin k → Nat) (hf : ∀ i, f i < w) :
    ofBaseW w k f < w ^ k := by
  induction k with
  | zero => simp [ofBaseW]
  | succ k ih =>
    unfold ofBaseW
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have h2 : f (Fin.last k) + 1 ≤ w := hf (Fin.last k)
    calc (∑ i : Fin k, f i.castSucc * w ^ i.val) + f (Fin.last k) * w ^ k
        < w ^ k + f (Fin.last k) * w ^ k := Nat.add_lt_add_right h1 _
      _ = (f (Fin.last k) + 1) * w ^ k := by ring
      _ ≤ w * w ^ k := Nat.mul_le_mul_right _ h2
      _ = w ^ (k + 1) := by rw [pow_succ, mul_comm]

theorem baseWDigit_ofBaseW (w : Nat) (hw : 0 < w) (k : Nat) (f : Fin k → Nat)
    (hf : ∀ i, f i < w) (j : Fin k) :
    baseWDigit w (ofBaseW w k f) j.val = f j := by
  unfold baseWDigit ofBaseW
  have hsplit :
      (∑ i : Fin k, f i * w ^ i.val) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), f i * w ^ i.val) +
      f j * w ^ j.val +
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), f i * w ^ i.val) := by
    have hd1 : Disjoint (Finset.univ.filter (fun i : Fin k => i.val < j.val)) {j} := by
      simp [Finset.disjoint_singleton_right]
    have hd2 : Disjoint ((Finset.univ.filter (fun i : Fin k => i.val < j.val)) ∪ {j})
        (Finset.univ.filter (fun i : Fin k => j.val < i.val)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with hlt' | rfl <;> omega
    have hu : ((Finset.univ.filter (fun i : Fin k => i.val < j.val)) ∪ {j}) ∪
        (Finset.univ.filter (fun i : Fin k => j.val < i.val)) = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, iff_true]
      rcases lt_trichotomy x.val j.val with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Fin.ext h))
      · exact Or.inr h
    conv_lhs => rw [← hu]
    rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
  have hlow : (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), f i * w ^ i.val) < w ^ j.val := by
    have hbij : (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), f i * w ^ i.val) =
        ofBaseW w j.val (fun i => f ⟨i.val, by omega⟩) := by
      unfold ofBaseW
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin j.val => x.val) h)
      · intro i _; exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij]; exact ofBaseW_lt w hw j.val _ (fun i => hf _)
  have hhi : ∃ q, (∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), f i * w ^ i.val) =
      q * w ^ (j.val + 1) := by
    refine ⟨∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), f i * w ^ (i.val - (j.val + 1)), ?_⟩
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi => ?_
    have hij : j.val + 1 ≤ i.val := (Finset.mem_filter.mp hi).2
    rw [mul_assoc, ← pow_add]; congr 2; omega
  obtain ⟨q, hq⟩ := hhi
  rw [hsplit, hq]
  set lo := ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), f i * w ^ i.val
  have hpow : w ^ (j.val + 1) = w * w ^ j.val := by rw [pow_succ, mul_comm]
  rw [hpow, show lo + f j * w ^ j.val + q * (w * w ^ j.val) = lo + (f j + q * w) * w ^ j.val by ring]
  rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hw), Nat.div_eq_of_lt hlow, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf j)]

theorem ofBaseW_baseWDigit (w : Nat) (_hw : 0 < w) (k x : Nat) (hx : x < w ^ k) :
    ofBaseW w k (fun i => baseWDigit w x i.val) = x := by
  induction k generalizing x with
  | zero => simp only [pow_zero] at hx; simp [ofBaseW]; omega
  | succ k ih =>
    unfold ofBaseW baseWDigit
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ]
    have hdiv_lt : x / w < w ^ k := by
      rw [pow_succ, mul_comm] at hx
      exact Nat.div_lt_of_lt_mul hx
    have hsub : (∑ i : Fin k, ((x / w ^ (i.val + 1)) % w) * w ^ (i.val + 1)) =
        w * ofBaseW w k (fun i => baseWDigit w (x / w) i.val) := by
      unfold ofBaseW baseWDigit
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      ring
    rw [hsub, ih (x / w) hdiv_lt, add_comm, Nat.div_add_mod]

/-- WOTS+C incomparability: equal digit sums and pointwise `≤` imply pointwise equality. -/
theorem wots_incomparable {k : Nat} {d₁ d₂ : Fin k → Nat}
    (hsum : (∑ i : Fin k, d₁ i) = ∑ i : Fin k, d₂ i)
    (hle : ∀ i : Fin k, d₁ i ≤ d₂ i) :
    ∀ i : Fin k, d₁ i = d₂ i := by
  by_contra hne
  push Not at hne
  obtain ⟨j, hj⟩ := hne
  have hlt : d₁ j < d₂ j := Nat.lt_of_le_of_ne (hle j) hj
  have hsum_lt : (∑ i : Fin k, d₁ i) < ∑ i : Fin k, d₂ i :=
    Finset.sum_lt_sum (fun i _ => hle i) ⟨j, Finset.mem_univ j, hlt⟩
  omega

/-- Exact number of tuples in `(Fin w)^l` summing to `htTargetSum layer`. -/
def layerCount : Fin 4 → Nat
  | 0 => 3476997743876791322982856709293600
  | 1 => 3557986391829276153615551561580922
  | 2 => 4285732247033274192688400218270221
  | 3 => 4485230440021939728626101899935450

/-! ### Exact Inclusion–Exclusion Counting via Generating Polynomials -/

section InclExcl
open Polynomial

private noncomputable def polyUnitZ (w : Nat) : Polynomial ℤ :=
  ∑ i ∈ Finset.range w, X ^ i

private theorem polyUnitZ_mul_one_sub_X (w : Nat) :
    polyUnitZ w * (1 - X) = 1 - X ^ w := by
  unfold polyUnitZ
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    ring

private theorem polyUnitZ_pow_coeff (w k s : Nat) :
    ((polyUnitZ w) ^ k).coeff s =
      ((Finset.univ.filter (fun f : Fin k → Fin w => (∑ i : Fin k, (f i).val) = s)).card : ℤ) := by
  induction k generalizing s with
  | zero =>
    simp only [pow_zero, coeff_one]
    split_ifs with h
    · subst h; simp
    · simp [Ne.symm h]
  | succ k ih =>
    rw [pow_succ, coeff_mul]
    have hpoly : ∀ b, (polyUnitZ w).coeff b = if b < w then 1 else 0 := by
      intro b
      unfold polyUnitZ
      rw [finsetSum_coeff]
      simp only [coeff_X_pow]
      by_cases hb : b < w
      · rw [Finset.sum_eq_single b]
        · simp [hb]
        · intro i _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_range.mpr hb) h
      · rw [Finset.sum_eq_zero]
        · simp [hb]
        · intro i hi
          have : i < w := Finset.mem_range.mp hi
          simp [show b ≠ i by omega]
    simp only [hpoly, ih]
    have hcard :
        (Finset.univ.filter (fun f : Fin (k + 1) → Fin w => (∑ i : Fin (k + 1), (f i).val) = s)).card =
        ∑ x ∈ Finset.antidiagonal s,
          if x.2 < w then
            (Finset.univ.filter (fun f : Fin k → Fin w => (∑ i : Fin k, (f i).val) = x.1)).card
          else 0 := by
      have hbi :
          (Finset.univ.filter (fun f : Fin (k + 1) → Fin w => (∑ i : Fin (k + 1), (f i).val) = s)).card =
          ∑ d : Fin w,
            (Finset.univ.filter (fun f : Fin k → Fin w => (∑ i : Fin k, (f i).val) + d.val = s)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij
          (fun f _ => ⟨f (Fin.last k), fun i => f i.castSucc⟩)
          (fun f hf => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hf ⊢
            simpa [Fin.sum_univ_castSucc] using hf)
          (fun f₁ _ f₂ _ h => by
            have hlast : f₁ (Fin.last k) = f₂ (Fin.last k) := congrArg Sigma.fst h
            have hinit : (fun i : Fin k => f₁ i.castSucc) = (fun i : Fin k => f₂ i.castSucc) :=
              eq_of_heq (Sigma.mk.inj h).2
            funext i
            refine Fin.lastCases hlast (fun j => congrFun hinit j) i)
          (fun p hp => by
            refine ⟨Fin.snoc p.2 p.1, ?_, ?_⟩
            · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp ⊢
              simpa [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] using hp
            · refine Sigma.ext (by simp [Fin.snoc_last]) (heq_of_eq (funext fun i => by simp [Fin.snoc_castSucc])))
      rw [hbi]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
        if b < w then (Finset.univ.filter (fun f : Fin k → Fin w => (∑ i : Fin k, (f i).val) = a)).card else 0)]
      have h1 : (∑ d : Fin w, (Finset.univ.filter (fun f : Fin k → Fin w => (∑ i : Fin k, (f i).val) + d.val = s)).card) =
          ∑ b ∈ Finset.range (s + 1),
            if b < w then (Finset.univ.filter (fun f : Fin k → Fin w => (∑ i : Fin k, (f i).val) = s - b)).card else 0 := by
        rw [← Finset.sum_filter (p := fun b => b < w)]
        refine Finset.sum_bij_ne_zero (fun d _ _ => d.val) ?_ ?_ ?_ ?_
        · intro d _ hne
          have hle : d.val ≤ s := by
            by_contra hgt
            push Not at hgt
            apply hne
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro f _; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), d.isLt⟩
        · intro a _ _ b _ _ h; exact Fin.ext h
        · intro b hb hne
          have hb' := Finset.mem_filter.mp hb
          have hle : b ≤ s := by have := Finset.mem_range.mp hb'.1; omega
          refine ⟨⟨b, hb'.2⟩, Finset.mem_univ _, ?_, rfl⟩
          intro hz
          have heq : (Finset.univ.filter (fun f : Fin k → Fin w => (∑ i : Fin k, (f i).val) + b = s)) =
              Finset.univ.filter (fun f : Fin k → Fin w => (∑ i : Fin k, (f i).val) = s - b) := by
            ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [heq] at hz; exact hne hz
        · intro d _ hne
          have hle : d.val ≤ s := by
            by_contra hgt; push Not at hgt; apply hne
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro f _; omega
          congr 1; ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [h1]
      refine (Finset.sum_range_reflect (fun b =>
        if b < w then (Finset.univ.filter (fun f : Fin k → Fin w => (∑ i : Fin k, (f i).val) = s - b)).card else 0) (s + 1)).symm.trans ?_
      refine Finset.sum_congr rfl fun i hi => ?_
      have his : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : s + 1 - 1 - i = s - i := by omega
      have hsub2 : s - (s - i) = i := by omega
      simp only [hsub, hsub2]
    rw [hcard, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp

private noncomputable def invPoly (S k : Nat) : Polynomial ℤ :=
  ∑ t ∈ Finset.range (S + 1), C (Nat.choose (t + k) k : ℤ) * X ^ t

private theorem invPoly_coeff (S k t : Nat) :
    (invPoly S k).coeff t = if t ≤ S then (Nat.choose (t + k) k : ℤ) else 0 := by
  unfold invPoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases ht : t ≤ S
  · rw [Finset.sum_eq_single t]
    · simp [ht]
    · intro i _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [Finset.sum_eq_zero]
    · simp [ht]
    · intro i hi
      have : i ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp [show t ≠ i by omega]

private theorem mul_coeff_congr_right {S : Nat} {p q₁ q₂ : Polynomial ℤ} {t : Nat} (ht : t ≤ S)
    (hq : ∀ j ≤ S, q₁.coeff j = q₂.coeff j) :
    (p * q₁).coeff t = (p * q₂).coeff t := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx2 : x.2 ≤ S := by have := Finset.mem_antidiagonal.mp hx; omega
  rw [hq x.2 hx2]

private theorem one_sub_X_mul_coeff (p : Polynomial ℤ) (t : Nat) :
    ((1 - X) * p).coeff t = p.coeff t - (if t = 0 then 0 else p.coeff (t - 1)) := by
  have h1 : (1 - X) * p = p - X * p := by ring
  rw [h1, coeff_sub]
  cases t with
  | zero => simp
  | succ m => simp

private theorem one_sub_X_mul_invPoly_coeff (S k t : Nat) (ht : t ≤ S) :
    ((1 - X) * invPoly S (k + 1)).coeff t = (invPoly S k).coeff t := by
  rw [one_sub_X_mul_coeff]
  cases t with
  | zero => simp [invPoly_coeff]
  | succ m =>
    have hm : m ≤ S := by omega
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      invPoly_coeff, ht, hm]
    have hpas : Nat.choose (m + 1 + (k + 1)) (k + 1) =
        Nat.choose (m + (k + 1)) (k + 1) + Nat.choose (m + 1 + k) k := by
      have h1 : m + 1 + (k + 1) = (m + 1 + k) + 1 := by omega
      have h2 : m + (k + 1) = m + 1 + k := by omega
      rw [h1, h2, Nat.choose_succ_succ, add_comm]
    omega

private theorem one_sub_X_pow_mul_invPoly_coeff (S : Nat) :
    ∀ (k t : Nat), t ≤ S →
      (((1 - X) ^ (k + 1)) * invPoly S k).coeff t = if t = 0 then 1 else 0
  | 0, t, ht => by
    rw [pow_one, one_sub_X_mul_coeff]
    cases t with
    | zero => simp [invPoly_coeff]
    | succ m =>
      have hm : m ≤ S := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        invPoly_coeff, ht, hm, Nat.add_zero, Nat.choose_zero_right, sub_self]
  | k + 1, t, ht => by
    have hpow : (1 - X : Polynomial ℤ) ^ (k + 2) * invPoly S (k + 1) =
        (1 - X) ^ (k + 1) * ((1 - X) * invPoly S (k + 1)) := by ring
    rw [hpow, mul_coeff_congr_right ht (fun j hj => one_sub_X_mul_invPoly_coeff S k j hj)]
    exact one_sub_X_pow_mul_invPoly_coeff S k t ht

def inclExclCount (w k s : Nat) : Int :=
  ∑ j ∈ Finset.range (k + 1),
    if j * w ≤ s then
      (-1 : Int) ^ j * (Nat.choose k j : Int) * (Nat.choose (s - j * w + (k - 1)) (k - 1) : Int)
    else 0

theorem card_tuples_sum_eq_inclExcl (w k s : Nat) (hk : 1 ≤ k) :
    ((Finset.univ.filter (fun f : Fin k → Fin w => (∑ i : Fin k, (f i).val) = s)).card : Int) =
      inclExclCount w k s := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hid :
      (polyUnitZ w) ^ (k' + 1) * ((1 - X) ^ (k' + 1) * invPoly s k') =
      (1 - X ^ w) ^ (k' + 1) * invPoly s k' := by
    rw [← mul_assoc, ← mul_pow, polyUnitZ_mul_one_sub_X]
  have hcoeff := congrArg (fun p : Polynomial ℤ => p.coeff s) hid
  have hlhs :
      ((polyUnitZ w) ^ (k' + 1) * ((1 - X) ^ (k' + 1) * invPoly s k')).coeff s =
      ((polyUnitZ w) ^ (k' + 1)).coeff s := by
    rw [coeff_mul, Finset.sum_eq_single (s, 0)]
    · rw [one_sub_X_pow_mul_invPoly_coeff s k' 0 (Nat.zero_le s)]; simp
    · intro x hx hne
      have hxsum := Finset.mem_antidiagonal.mp hx
      have hx2 : x.2 ≠ 0 := by intro h0; apply hne; ext <;> [dsimp; exact h0]; omega
      rw [one_sub_X_pow_mul_invPoly_coeff s k' x.2 (by omega), if_neg hx2, mul_zero]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
  have hbin :
      (1 - (X : Polynomial ℤ) ^ w) ^ (k' + 1) =
      ∑ j ∈ Finset.range (k' + 2),
        C ((-1 : ℤ) ^ j * (Nat.choose (k' + 1) j : ℤ)) * X ^ (j * w) := by
    have hsub : (1 - (X : Polynomial ℤ) ^ w) = (-((X : Polynomial ℤ) ^ w)) + 1 := by ring
    rw [hsub, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← pow_mul, mul_comm w j]
    simp [mul_assoc, mul_comm]
  have hrhs :
      ((1 - X ^ w) ^ (k' + 1) * invPoly s k').coeff s = inclExclCount w (k' + 1) s := by
    rw [hbin, Finset.sum_mul, finsetSum_coeff]
    unfold inclExclCount
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    split_ifs with hle
    · rw [invPoly_coeff s k' (s - j * w), if_pos (Nat.sub_le s (j * w))]
      simp only [Nat.add_sub_cancel]
    · ring
  rw [← polyUnitZ_pow_coeff, ← hlhs, hcoeff, hrhs]

private def fastChoose (n k : Nat) : Nat := n.descFactorial k / k.factorial

private def inclExclFast (w k s : Nat) : Int :=
  ∑ j ∈ Finset.range (k + 1),
    if j * w ≤ s then
      (-1 : Int) ^ j * (fastChoose k j : Int) * (fastChoose (s - j * w + (k - 1)) (k - 1) : Int)
    else 0

private theorem inclExclCount_eq_fast (w k s : Nat) :
    inclExclCount w k s = inclExclFast w k s := by
  unfold inclExclCount inclExclFast fastChoose
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Nat.choose_eq_descFactorial_div_factorial]

theorem inclExclCount_eq_layerCount (layer : Fin 4) :
    inclExclCount (htW layer) (htL layer) (htTargetSum layer) = (layerCount layer : Int) := by
  rw [inclExclCount_eq_fast]
  fin_cases layer <;> decide

theorem card_tuples_sum_eq_layerCount (layer : Fin 4) :
    (Finset.univ.filter (fun f : Fin (htL layer) → Fin (htW layer) =>
      (∑ i : Fin (htL layer), (f i).val) = htTargetSum layer)).card = layerCount layer := by
  have hk : 1 ≤ htL layer := by fin_cases layer <;> decide
  have hz := card_tuples_sum_eq_inclExcl (htW layer) (htL layer) (htTargetSum layer) hk
  rw [inclExclCount_eq_layerCount layer] at hz
  exact Int.ofNat.inj hz

end InclExcl

theorem layerCount_pos (l : Fin 4) : 0 < layerCount l := by
  fin_cases l <;> decide

def lo128 (a : BitVec 256) : Nat := (a.extractLsb' 0 128).toNat

def wotsValidAns (l : Fin 4) (a : BitVec 256) : Bool :=
  decide (lo128 a < htKr l * layerCount l) &&
    decide ((a.extractLsb' 128 64).toNat < htKt l * htT l)

def wotsRank (l : Fin 4) (a : BitVec 256) : Fin (layerCount l) :=
  ⟨lo128 a % layerCount l, Nat.mod_lt _ (layerCount_pos l)⟩

def wotsPayload (l : Fin 4) (a : BitVec 256) : Nat :=
  (a.extractLsb' 128 64).toNat % htT l

def wotsAcceptAns (l : Fin 4) (a : BitVec 256) (target : Nat) : Bool :=
  wotsValidAns l a && decide (wotsPayload l a = target)

theorem wotsPayload_lt (l : Fin 4) (a : BitVec 256) : wotsPayload l a < htT l :=
  Nat.mod_lt _ (htT_pos l)

theorem wotsValidAns_iff (l : Fin 4) (a : BitVec 256) :
    wotsValidAns l a = true ↔ lo128 a < htKr l * layerCount l ∧
      (a.extractLsb' 128 64).toNat < htKt l * htT l := by
  unfold wotsValidAns
  rw [Bool.and_eq_true]
  exact and_congr ⟨of_decide_eq_true, decide_eq_true⟩ ⟨of_decide_eq_true, decide_eq_true⟩

theorem wotsAcceptAns_iff (l : Fin 4) (a : BitVec 256) (target : Nat) :
    wotsAcceptAns l a target = true ↔ wotsValidAns l a = true ∧ wotsPayload l a = target := by
  simp [wotsAcceptAns]

/-- Row `k` counts all length-`k` suffixes for each remaining sum. -/
private def waysRow (w bound : Nat) : Nat → Vector Nat (bound + 1)
  | 0 => Vector.ofFn fun s => if s.val = 0 then 1 else 0
  | k + 1 =>
    let prev := waysRow w bound k
    Vector.ofFn fun s => ∑ d ∈ Finset.range w,
      if h : d ≤ s.val then prev[s.val - d]'(by omega) else 0

private def ways (w bound k s : Nat) : Nat :=
  if h : s ≤ bound then (waysRow w bound k)[s]'(by omega) else 0

private theorem ways_zero (w bound s : Nat) (hs : s ≤ bound) :
    ways w bound 0 s = if s = 0 then 1 else 0 := by
  simp [ways, waysRow, hs]

private theorem ways_succ (w bound k s : Nat) (hs : s ≤ bound) :
    ways w bound (k + 1) s =
      ∑ d ∈ Finset.range w, if d ≤ s then ways w bound k (s - d) else 0 := by
  simp only [ways, hs, ↓reduceDIte, waysRow, Vector.getElem_ofFn]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hsub : s - d ≤ bound := (Nat.sub_le ..).trans hs
  simp only [hsub, ↓reduceDIte]
  split_ifs <;> rfl

private abbrev FixedSum (w k s : Nat) :=
  {ds : Fin k → Fin w // (∑ j, (ds j).val) = s}

private def fixedSumCons (w k s : Nat) :
    FixedSum w (k + 1) s ≃ Σ d : Fin w, {ds : Fin k → Fin w // d.val + (∑ j, (ds j).val) = s} where
  toFun x := ⟨x.val 0, fun j => x.val j.succ, by
    simpa only [Fin.sum_univ_succ] using x.property⟩
  invFun x := ⟨Fin.cons x.1 x.2.val, by
    simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] using x.2.property⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j <;> simp
  right_inv x := by
    rcases x with ⟨d, ⟨ds, hd⟩⟩
    simp only [Fin.cons_zero, Fin.cons_succ, Sigma.mk.injEq, true_and]
    exact heq_of_eq (Subtype.ext rfl)

private theorem ways_eq_card (w bound k s : Nat) (hs : s ≤ bound) :
    ways w bound k s = Fintype.card (FixedSum w k s) := by
  classical
  induction k generalizing s with
  | zero =>
    rw [ways_zero _ _ _ hs]
    split_ifs with h
    · subst s
      let e : FixedSum w 0 0 ≃ (Fin 0 → Fin w) :=
        Equiv.subtypeUnivEquiv (fun _ => Finset.sum_empty)
      rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_zero]
    · have hEmpty : IsEmpty (FixedSum w 0 s) := ⟨fun x => h (by simpa using x.property.symm)⟩
      letI := hEmpty
      exact Fintype.card_eq_zero.symm
  | succ k ih =>
    rw [ways_succ _ _ _ _ hs, Fintype.card_congr (fixedSumCons w k s), Fintype.card_sigma]
    rw [← Fin.sum_univ_eq_sum_range (fun d => if d ≤ s then ways w bound k (s - d) else 0)]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : d.val ≤ s
    · rw [if_pos hd, ih _ ((Nat.sub_le ..).trans hs)]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun f => by omega)
    · rw [if_neg hd]
      have hEmpty : IsEmpty {ds : Fin k → Fin w // d.val + (∑ j, (ds j).val) = s} :=
        ⟨fun x => hd (by have := x.property; omega)⟩
      letI := hEmpty
      exact Fintype.card_eq_zero.symm

private theorem ways_eq_layerCount (l : Fin 4) :
    ways (htW l) (htTargetSum l) (htL l) (htTargetSum l) = layerCount l := by
  let S := Finset.univ.filter (fun f : Fin (htL l) → Fin (htW l) =>
    (∑ i : Fin (htL l), (f i).val) = htTargetSum l)
  have he : FixedSum (htW l) (htL l) (htTargetSum l) ≃ S :=
    Equiv.subtypeEquivRight fun f => by simp [S]
  rw [ways_eq_card _ _ _ _ le_rfl, Fintype.card_congr he, Fintype.card_coe]
  exact card_tuples_sum_eq_layerCount l

private def bucket (counts : Nat → Nat) : Nat → Nat → Nat × Nat
  | 0, r => (0, r)
  | n + 1, r =>
    if r < counts 0 then (0, r)
    else
      let tail := bucket (fun d => counts (d + 1)) n (r - counts 0)
      (tail.1 + 1, tail.2)

private theorem bucket_spec (counts : Nat → Nat) (n r : Nat)
    (hr : r < ∑ d ∈ Finset.range n, counts d) :
    let b := bucket counts n r
    b.1 < n ∧ b.2 < counts b.1 ∧ r = (∑ d ∈ Finset.range b.1, counts d) + b.2 := by
  induction n generalizing counts r with
  | zero => simp at hr
  | succ n ih =>
    rw [bucket]
    rw [Finset.sum_range_succ'] at hr
    split
    · exact ⟨Nat.zero_lt_succ _, by assumption, by simp⟩
    · have hbound : r - counts 0 < ∑ d ∈ Finset.range n, counts (d + 1) := by omega
      obtain ⟨hd, hrem, he⟩ := ih _ _ hbound
      refine ⟨Nat.succ_lt_succ hd, hrem, ?_⟩
      dsimp only
      rw [Finset.sum_range_succ']
      omega

private def digitChoices {bound : Nat} (row : Vector Nat (bound + 1)) (s d : Nat) : Nat :=
  if h : d ≤ s ∧ s ≤ bound then row[s - d]'(by omega) else 0

private theorem digitChoices_eq (w bound k s d : Nat) (hs : s ≤ bound) :
    digitChoices (waysRow w bound k) s d = if d ≤ s then ways w bound k (s - d) else 0 := by
  simp only [digitChoices, ways, hs, (Nat.sub_le s d).trans hs, and_true, ↓reduceDIte]
  split_ifs <;> rfl

private def unrankDigits (w bound : Nat) : (k : Nat) → Nat → Nat → (Fin k → Nat)
  | 0, _, _ => Fin.elim0
  | k + 1, s, r =>
    let row := waysRow w bound k
    let b := bucket (digitChoices row s) w r
    Fin.cons b.1 (unrankDigits w bound k (s - b.1) b.2)

private theorem unrankDigits_step (w bound k s r : Nat) (hs : s ≤ bound)
    (hr : r < ways w bound (k + 1) s) :
    let count := digitChoices (waysRow w bound k) s
    let b := bucket count w r
    b.1 < w ∧ b.1 ≤ s ∧ b.2 < ways w bound k (s - b.1) ∧
      r = (∑ d ∈ Finset.range b.1, count d) + b.2 := by
  rw [ways_succ _ _ _ _ hs] at hr
  simp_rw [← digitChoices_eq w bound k s _ hs] at hr
  obtain ⟨hd, hrem, he⟩ := bucket_spec _ _ _ hr
  rw [digitChoices_eq w bound k s _ hs] at hrem
  split_ifs at hrem with h
  · exact ⟨hd, h, hrem, he⟩
  · omega

private theorem unrankDigits_valid (w bound k s r : Nat) (hs : s ≤ bound)
    (hr : r < ways w bound k s) :
    (∀ i, unrankDigits w bound k s r i < w) ∧
      (∑ i, unrankDigits w bound k s r i) = s := by
  induction k generalizing s r with
  | zero =>
    rw [ways_zero _ _ _ hs] at hr
    have hz : s = 0 := by split_ifs at hr <;> omega
    exact ⟨fun i => Fin.elim0 i, by simp [hz]⟩
  | succ k ih =>
    obtain ⟨hd, hs', hrem, _⟩ := unrankDigits_step w bound k s r hs hr
    obtain ⟨htail, hsum⟩ := ih _ _ ((Nat.sub_le ..).trans hs) hrem
    constructor
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa only [unrankDigits, Fin.cons_zero] using hd
      · intro j
        simpa only [unrankDigits, Fin.cons_succ] using htail j
    · rw [Fin.sum_univ_succ]
      simp only [unrankDigits, Fin.cons_zero, Fin.cons_succ]
      rw [hsum, Nat.add_sub_of_le hs']

private theorem unrankDigits_inj (w bound k s r t : Nat) (hs : s ≤ bound)
    (hr : r < ways w bound k s) (ht : t < ways w bound k s)
    (he : unrankDigits w bound k s r = unrankDigits w bound k s t) : r = t := by
  induction k generalizing s r t with
  | zero =>
    rw [ways_zero _ _ _ hs] at hr ht
    split_ifs at hr ht <;> omega
  | succ k ih =>
    obtain ⟨_, _, hr', hrEq⟩ := unrankDigits_step w bound k s r hs hr
    obtain ⟨_, _, ht', htEq⟩ := unrankDigits_step w bound k s t hs ht
    have hd := congrFun he 0
    simp only [unrankDigits, Fin.cons_zero] at hd
    try dsimp only at hr' ht' hrEq htEq
    rw [← hd] at ht' htEq
    have htail := funext fun j : Fin k => congrFun he j.succ
    simp only [unrankDigits, Fin.cons_succ] at htail
    rw [← hd] at htail
    have h := ih _ _ _ ((Nat.sub_le ..).trans hs) hr' ht' htail
    omega

def unrankWots (l : Fin 4) (r : Fin (layerCount l)) : Fin (htL l) → Nat :=
  unrankDigits (htW l) (htTargetSum l) (htL l) (htTargetSum l) r.val

theorem unrankWots_lt (l : Fin 4) (r : Fin (layerCount l)) (i : Fin (htL l)) :
    unrankWots l r i < htW l :=
  (unrankDigits_valid _ _ _ _ _ le_rfl (by rw [ways_eq_layerCount]; exact r.isLt)).1 i

theorem unrankWots_sum (l : Fin 4) (r : Fin (layerCount l)) :
    (∑ i, unrankWots l r i) = htTargetSum l :=
  (unrankDigits_valid _ _ _ _ _ le_rfl (by rw [ways_eq_layerCount]; exact r.isLt)).2

theorem unrankWots_injective (l : Fin 4) : Function.Injective (unrankWots l) := by
  intro r t he
  apply Fin.ext
  exact unrankDigits_inj _ _ _ _ _ _ le_rfl
    (by rw [ways_eq_layerCount]; exact r.isLt) (by rw [ways_eq_layerCount]; exact t.isLt) he

end ShrincsGolfCandidate.F139_2846.Digits
