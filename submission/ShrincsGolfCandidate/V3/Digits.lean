import ShrincsGolf
import Mathlib.Data.BitVec
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# V3 4-Layer WOTS+C digit extraction, incomparability, and exact target-sum counts

All 4 hypertree layers use a clean `u64` 2-word split with ZERO 128-bit division:
- Layer 0: `N =  512 (h =  9), w = 56, l = 21 (10 + 11), S = 696, gm = 2^23 - 1`
- Layer 1: `N = 1024 (h = 10), w = 45, l = 22 (11 + 11), S = 562, gm = 2^23 - 1`
- Layer 2: `N =  512 (h =  9), w = 68, l = 20 (10 + 10), S = 810, gm = 2^23 - 1`
- Layer 3: `N =  384 (h =  9), w = 46, l = 22 (11 + 11), S = 581, gm = 2^22 - 1`

For every layer, `w ^ l_lo < 2^64` and `w ^ l_hi < 2^64`, so accepting `(lo, hi)` iff
`lo.toNat < w ^ l_lo ∧ hi.toNat < w ^ l_hi ∧ ∑ digits = S` gives an EXACT bijection
with `{d : Fin l → Fin w | ∑ d = S}` and exact acceptance probability `layerCount / 2^128`.
-/

namespace ShrincsGolfCandidate.V3.Digits

open BigOperators

def htN : Fin 4 → Nat
  | ⟨0, _⟩ => 512
  | ⟨1, _⟩ => 1024
  | ⟨2, _⟩ => 512
  | ⟨3, _⟩ => 384

def htH : Fin 4 → Nat
  | ⟨0, _⟩ => 9
  | ⟨1, _⟩ => 10
  | ⟨2, _⟩ => 9
  | ⟨3, _⟩ => 9

def htW : Fin 4 → Nat
  | ⟨0, _⟩ => 56
  | ⟨1, _⟩ => 45
  | ⟨2, _⟩ => 68
  | ⟨3, _⟩ => 46

def htLLo : Fin 4 → Nat
  | ⟨0, _⟩ => 10
  | ⟨1, _⟩ => 11
  | ⟨2, _⟩ => 10
  | ⟨3, _⟩ => 11

def htLHi : Fin 4 → Nat
  | ⟨0, _⟩ => 11
  | ⟨1, _⟩ => 11
  | ⟨2, _⟩ => 10
  | ⟨3, _⟩ => 11

def htL (layer : Fin 4) : Nat := htLLo layer + htLHi layer

def htLimLo (layer : Fin 4) : Nat := (htW layer) ^ (htLLo layer)
def htLimHi (layer : Fin 4) : Nat := (htW layer) ^ (htLHi layer)

def htTargetSum : Fin 4 → Nat
  | ⟨0, _⟩ => 696
  | ⟨1, _⟩ => 562
  | ⟨2, _⟩ => 810
  | ⟨3, _⟩ => 581

def htCtrBits : Fin 4 → Nat
  | ⟨0, _⟩ => 23
  | ⟨1, _⟩ => 23
  | ⟨2, _⟩ => 23
  | ⟨3, _⟩ => 22

def htGm (layer : Fin 4) : Nat := 2 ^ htCtrBits layer - 1

def htSigOff : Fin 4 → Nat
  | ⟨0, _⟩ => 960
  | ⟨1, _⟩ => 1440
  | ⟨2, _⟩ => 1952
  | ⟨3, _⟩ => 2416

theorem htL_le_22 (layer : Fin 4) : htL layer ≤ 22 := by
  fin_cases layer <;> decide

theorem htW_pos (layer : Fin 4) : 0 < htW layer := by
  fin_cases layer <;> decide

theorem htLimLo_lt (layer : Fin 4) : htLimLo layer < 2 ^ 64 := by
  fin_cases layer <;> decide

theorem htLimHi_lt (layer : Fin 4) : htLimHi layer < 2 ^ 64 := by
  fin_cases layer <;> decide

theorem htN_le_pow (layer : Fin 4) : htN layer ≤ 2 ^ htH layer := by
  fin_cases layer <;> decide

/-- Extract `i`-th base-`w` digit of `x`. -/
def baseWDigit (w x i : Nat) : Nat := (x / w ^ i) % w

/-- Extract the `c`-th WOTS+C digit from `(d_lo, d_hi : BitVec 64)` for `layer`. -/
def extractDigit (layer : Fin 4) (d_lo d_hi : BitVec 64) (c : Fin (htL layer)) : Nat :=
  if c.val < htLLo layer then
    baseWDigit (htW layer) d_lo.toNat c.val
  else
    baseWDigit (htW layer) d_hi.toNat (c.val - htLLo layer)

def digitSum (layer : Fin 4) (d_lo d_hi : BitVec 64) : Nat :=
  ∑ c : Fin (htL layer), extractDigit layer d_lo d_hi c

def wotsAccept (layer : Fin 4) (d_lo d_hi : BitVec 64) : Bool :=
  decide (d_lo.toNat < htLimLo layer) &&
  decide (d_hi.toNat < htLimHi layer) &&
  decide (digitSum layer d_lo d_hi = htTargetSum layer)

theorem extractDigit_lt_w (layer : Fin 4) (d_lo d_hi : BitVec 64) (c : Fin (htL layer)) :
    extractDigit layer d_lo d_hi c < htW layer := by
  unfold extractDigit baseWDigit
  split_ifs <;> exact Nat.mod_lt _ (htW_pos layer)

theorem extractDigit_le_w_sub_one (layer : Fin 4) (d_lo d_hi : BitVec 64) (c : Fin (htL layer)) :
    extractDigit layer d_lo d_hi c ≤ htW layer - 1 := by
  have h := extractDigit_lt_w layer d_lo d_hi c
  omega

theorem verify_steps_sum (layer : Fin 4) (d_lo d_hi : BitVec 64)
    (h : digitSum layer d_lo d_hi = htTargetSum layer) :
    (∑ c : Fin (htL layer), (htW layer - 1 - extractDigit layer d_lo d_hi c)) =
      htL layer * (htW layer - 1) - htTargetSum layer := by
  have hle : ∀ c : Fin (htL layer), extractDigit layer d_lo d_hi c ≤ htW layer - 1 :=
    extractDigit_le_w_sub_one layer d_lo d_hi
  have hadd :
      (∑ c : Fin (htL layer), (htW layer - 1 - extractDigit layer d_lo d_hi c)) +
      (∑ c : Fin (htL layer), extractDigit layer d_lo d_hi c) =
      ∑ _c : Fin (htL layer), (htW layer - 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => Nat.sub_add_cancel (hle c)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hadd
  change _ + digitSum layer d_lo d_hi = _ at hadd
  rw [h] at hadd
  omega

/-! ### Base-`w` reconstruction and injectivity -/

def ofBaseW (w : Nat) : (k : Nat) → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => f ⟨0, Nat.zero_lt_succ k⟩ + w * ofBaseW w k (fun i => f i.succ)

theorem ofBaseW_lt (w : Nat) (hw : 0 < w) :
    ∀ (k : Nat) (f : Fin k → Nat), (∀ i, f i < w) → ofBaseW w k f < w ^ k
  | 0, _, _ => by simp [ofBaseW]
  | k + 1, f, hf => by
    simp only [ofBaseW]
    have h0 := hf ⟨0, Nat.zero_lt_succ k⟩
    have hr := ofBaseW_lt w hw k (fun i => f i.succ) (fun i => hf i.succ)
    have hpow : w ^ (k + 1) = w * w ^ k := by rw [pow_succ, mul_comm]
    rw [hpow]
    have h1 : ofBaseW w k (fun i => f i.succ) + 1 ≤ w ^ k := hr
    calc f ⟨0, Nat.zero_lt_succ k⟩ + w * ofBaseW w k (fun i => f i.succ)
        < w + w * ofBaseW w k (fun i => f i.succ) := Nat.add_lt_add_right h0 _
      _ = w * (ofBaseW w k (fun i => f i.succ) + 1) := by ring
      _ ≤ w * w ^ k := Nat.mul_le_mul_left w h1

theorem baseWDigit_ofBaseW (w : Nat) (hw : 0 < w) :
    ∀ (k : Nat) (f : Fin k → Nat), (∀ i, f i < w) →
      ∀ (i : Fin k), baseWDigit w (ofBaseW w k f) i.val = f i
  | 0, _, _, i => Fin.elim0 i
  | k + 1, f, hf, i => by
    cases i using Fin.cases with
    | zero =>
      simp only [baseWDigit, ofBaseW, Fin.val_zero, pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf ⟨0, Nat.zero_lt_succ k⟩)]
      rfl
    | succ j =>
      simp only [baseWDigit, ofBaseW, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt (hf ⟨0, Nat.zero_lt_succ k⟩), Nat.zero_add]
      exact baseWDigit_ofBaseW w hw k (fun m => f m.succ) (fun m => hf m.succ) j

theorem ofBaseW_baseWDigit (w : Nat) (hw : 0 < w) :
    ∀ (k x : Nat), x < w ^ k → ofBaseW w k (fun i => baseWDigit w x i.val) = x
  | 0, x, hx => by simp at hx; simp [ofBaseW, hx]
  | k + 1, x, hx => by
    simp only [ofBaseW, baseWDigit, pow_zero, Nat.div_one, Fin.val_succ]
    have hxdiv : x / w < w ^ k := by
      rw [Nat.div_lt_iff_lt_mul hw]
      rwa [pow_succ] at hx
    have ih := ofBaseW_baseWDigit w hw k (x / w) hxdiv
    have hfun : (fun i : Fin k => (x / w ^ (i.val + 1)) % w) =
        (fun i : Fin k => baseWDigit w (x / w) i.val) := by
      funext i
      simp only [baseWDigit, pow_succ', ← Nat.div_div_eq_div_mul]
    rw [hfun, ih, mul_comm w (x / w), Nat.mod_add_div']

theorem baseW_eq_of_digits_eq (w k x y : Nat) (hw : 0 < w) (hx : x < w ^ k) (hy : y < w ^ k)
    (h : ∀ i : Fin k, baseWDigit w x i.val = baseWDigit w y i.val) : x = y := by
  have h1 := ofBaseW_baseWDigit w hw k x hx
  have h2 := ofBaseW_baseWDigit w hw k y hy
  rw [← h1, ← h2]
  congr 1; funext i; exact h i

/-- WOTS+C incomparability: if two accepted digests satisfy `d₁ c ≤ d₂ c` everywhere,
then they are equal (both 64-bit halves match!). -/
theorem wots_incomparable (layer : Fin 4) {lo₁ hi₁ lo₂ hi₂ : BitVec 64}
    (ha₁ : wotsAccept layer lo₁ hi₁ = true) (ha₂ : wotsAccept layer lo₂ hi₂ = true)
    (hle : ∀ c : Fin (htL layer), extractDigit layer lo₁ hi₁ c ≤ extractDigit layer lo₂ hi₂ c) :
    lo₁ = lo₂ ∧ hi₁ = hi₂ := by
  simp only [wotsAccept, Bool.and_eq_true, decide_eq_true_eq] at ha₁ ha₂
  obtain ⟨⟨hlo₁, hhi₁⟩, hs₁⟩ := ha₁
  obtain ⟨⟨hlo₂, hhi₂⟩, hs₂⟩ := ha₂
  have heq : ∀ c : Fin (htL layer), extractDigit layer lo₁ hi₁ c = extractDigit layer lo₂ hi₂ c := by
    have hsum : ∑ c : Fin (htL layer), extractDigit layer lo₁ hi₁ c =
        ∑ c : Fin (htL layer), extractDigit layer lo₂ hi₂ c := by
      change digitSum layer lo₁ hi₁ = digitSum layer lo₂ hi₂; omega
    by_contra hne
    push Not at hne
    obtain ⟨c₀, hc₀⟩ := hne
    have hlt : extractDigit layer lo₁ hi₁ c₀ < extractDigit layer lo₂ hi₂ c₀ :=
      Nat.lt_of_le_of_ne (hle c₀) hc₀
    have := Finset.sum_lt_sum (fun c _ => hle c) ⟨c₀, Finset.mem_univ c₀, hlt⟩
    omega
  constructor
  · apply BitVec.eq_of_toNat_eq
    refine baseW_eq_of_digits_eq (htW layer) (htLLo layer) lo₁.toNat lo₂.toNat
      (htW_pos layer) hlo₁ hlo₂ fun i => ?_
    have hc := heq ⟨i.val, by unfold htL; omega⟩
    simpa [extractDigit, i.isLt] using hc
  · apply BitVec.eq_of_toNat_eq
    refine baseW_eq_of_digits_eq (htW layer) (htLHi layer) hi₁.toNat hi₂.toNat
      (htW_pos layer) hhi₁ hhi₂ fun i => ?_
    have hc := heq ⟨htLLo layer + i.val, by unfold htL; omega⟩
    have hge : ¬ (htLLo layer + i.val < htLLo layer) := by omega
    simpa [extractDigit, hge, Nat.add_sub_cancel_left] using hc

/-! ### Exact WOTS+C digit-sum count via 13-term inclusion-exclusion (< 0.01s in Lean 4 kernel!) -/

/-- Exact number of `(lo, hi) ∈ [0, w^l_lo) × [0, w^l_hi)` accepted at each layer. -/
def layerCount : Fin 4 → Nat
  | ⟨0, _⟩ => 7826040243662152618861018944196930
  | ⟨1, _⟩ => 6838295363337546775861711846637770
  | ⟨2, _⟩ => 5777407468828408517390171508951394
  | ⟨3, _⟩ => 9504071400624282812596901719423570

section InclExcl

open Polynomial

private noncomputable def polyUnitZ (w : Nat) : Polynomial ℤ :=
  ∑ x ∈ Finset.range w, (X : Polynomial ℤ) ^ x

private theorem polyUnitZ_pow_eq (w : Nat) :
    ∀ k, (polyUnitZ w) ^ k = ∑ f : Fin k → Fin w, (X : Polynomial ℤ) ^ (∑ i : Fin k, (f i).val)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', polyUnitZ_pow_eq w k]
    unfold polyUnitZ
    rw [← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      have h0 : a₁ = a₂ := by simpa using congrFun h 0
      have ht : b₁ = b₂ := by funext i; simpa using congrFun h i.succ
      exact Prod.ext h0 ht
    · intro f _
      exact ⟨(f 0, fun i => f i.succ), Finset.mem_univ _, by
        funext i; cases i using Fin.cases <;> simp⟩
    · intro ⟨a, b⟩ _
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ, pow_add]

private theorem polyUnitZ_pow_coeff (w k s : Nat) :
    ((polyUnitZ w) ^ k).coeff s =
      ((Finset.univ.filter (fun f : Fin k → Fin w => (∑ i : Fin k, (f i).val) = s)).card : ℤ) := by
  rw [polyUnitZ_pow_eq, finsetSum_coeff]
  simp only [coeff_X_pow, Finset.sum_boole]
  congr 2; ext f; simp [eq_comm]

private theorem polyUnitZ_mul_one_sub_X (w : Nat) :
    polyUnitZ w * (1 - X) = 1 - X ^ w := by
  unfold polyUnitZ
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    ring

private noncomputable def invPoly (S k : Nat) : Polynomial ℤ :=
  ∑ m ∈ Finset.range (S + 1), C (Nat.choose (m + k) k : ℤ) * X ^ m

private theorem invPoly_coeff (S k t : Nat) :
    (invPoly S k).coeff t = if t ≤ S then (Nat.choose (t + k) k : ℤ) else 0 := by
  unfold invPoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases ht : t ≤ S
  · rw [if_pos ht, Finset.sum_eq_single t]
    · simp
    · intro b _ hbt; exact if_neg hbt.symm
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [if_neg ht]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [Finset.mem_range] at hb
    exact if_neg (by omega)

private theorem mul_coeff_congr_right {p q₁ q₂ : Polynomial ℤ} {S t : Nat}
    (ht : t ≤ S) (hq : ∀ j ≤ S, q₁.coeff j = q₂.coeff j) :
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
  | zero =>
    simp [invPoly_coeff]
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
      simp [invPoly_coeff, ht, hm]
  | k + 1, t, ht => by
    have hpow : (1 - X : Polynomial ℤ) ^ (k + 2) * invPoly S (k + 1) =
        (1 - X) ^ (k + 1) * ((1 - X) * invPoly S (k + 1)) := by ring
    rw [hpow, mul_coeff_congr_right ht (fun j hj => one_sub_X_mul_invPoly_coeff S k j hj)]
    exact one_sub_X_pow_mul_invPoly_coeff S k t ht

/-- Exact closed-form inclusion-exclusion count. -/
def inclExclCount (w k s : Nat) : Int :=
  ∑ j ∈ Finset.range (k + 1),
    if j * w ≤ s then
      (-1 : Int) ^ j * (Nat.choose k j : Int) * (Nat.choose (s - j * w + (k - 1)) (k - 1) : Int)
    else 0

private theorem card_tuples_sum_eq_inclExcl (w k s : Nat) (hk : 1 ≤ k) :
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
    rw [coeff_mul]
    rw [Finset.sum_eq_single (s, 0)]
    · rw [one_sub_X_pow_mul_invPoly_coeff s k' 0 (Nat.zero_le s)]; simp
    · intro x hx hne
      have hxsum := Finset.mem_antidiagonal.mp hx
      have hx2 : x.2 ≠ 0 := by
        intro h0; apply hne; ext
        · dsimp; omega
        · exact h0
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

private theorem inclExclCount_eq_layerCount (layer : Fin 4) :
    inclExclCount (htW layer) (htL layer) (htTargetSum layer) = (layerCount layer : Int) := by
  rw [inclExclCount_eq_fast]
  fin_cases layer <;> decide

end InclExcl

set_option linter.constructorNameAsVariable false in
/-- Exact cardinality of accepted `(lo, hi : BitVec 64)` pairs for each layer. -/
theorem card_wotsAccept_pairs (layer : Fin 4) :
    (Finset.univ.filter (fun p : BitVec 64 × BitVec 64 => wotsAccept layer p.1 p.2 = true)).card =
      layerCount layer := by
  have hk : 1 ≤ htL layer := by fin_cases layer <;> decide
  have hcount :
      (Finset.univ.filter (fun f : Fin (htL layer) → Fin (htW layer) =>
        (∑ i : Fin (htL layer), (f i).val) = htTargetSum layer)).card = layerCount layer := by
    have hz := card_tuples_sum_eq_inclExcl (htW layer) (htL layer) (htTargetSum layer) hk
    rw [inclExclCount_eq_layerCount layer] at hz
    exact Int.ofNat.inj hz
  rw [← hcount]
  refine Finset.card_bij
    (fun p _ => fun c : Fin (htL layer) =>
      ⟨extractDigit layer p.1 p.2 c, extractDigit_lt_w layer p.1 p.2 c⟩) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, wotsAccept, Bool.and_eq_true,
      decide_eq_true_eq] at hp ⊢
    exact hp.2
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, wotsAccept, Bool.and_eq_true,
      decide_eq_true_eq] at hp₁ hp₂
    have hd : ∀ c : Fin (htL layer), extractDigit layer p₁.1 p₁.2 c = extractDigit layer p₂.1 p₂.2 c :=
      fun c => congrArg Fin.val (congrFun heq c)
    have h1 := wots_incomparable layer
      (by simp [wotsAccept, hp₁.1.1, hp₁.1.2, hp₁.2])
      (by simp [wotsAccept, hp₂.1.1, hp₂.1.2, hp₂.2])
      (fun c => le_of_eq (hd c))
    exact Prod.ext h1.1 h1.2
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    let loNat := ofBaseW (htW layer) (htLLo layer) (fun i => (f ⟨i.val, by unfold htL; omega⟩).val)
    let hiNat := ofBaseW (htW layer) (htLHi layer) (fun i => (f ⟨htLLo layer + i.val, by unfold htL; omega⟩).val)
    have hlo_lt : loNat < htLimLo layer :=
      ofBaseW_lt (htW layer) (htW_pos layer) (htLLo layer) _ (fun i => (f _).isLt)
    have hhi_lt : hiNat < htLimHi layer :=
      ofBaseW_lt (htW layer) (htW_pos layer) (htLHi layer) _ (fun i => (f _).isLt)
    have hlo64 : loNat < 2 ^ 64 := lt_trans hlo_lt (htLimLo_lt layer)
    have hhi64 : hiNat < 2 ^ 64 := lt_trans hhi_lt (htLimHi_lt layer)
    let p : BitVec 64 × BitVec 64 := (BitVec.ofNat 64 loNat, BitVec.ofNat 64 hiNat)
    have hdig : ∀ c : Fin (htL layer), extractDigit layer p.1 p.2 c = (f c).val := by
      intro c
      simp only [extractDigit, p, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlo64, Nat.mod_eq_of_lt hhi64]
      split_ifs with hlt
      · exact baseWDigit_ofBaseW (htW layer) (htW_pos layer) (htLLo layer)
          (fun i : Fin (htLLo layer) => (f ⟨i.val, by unfold htL; omega⟩).val)
          (fun i => (f _).isLt) ⟨c.val, hlt⟩
      · have hsub : c.val - htLLo layer < htLHi layer := by unfold htL at *; omega
        have h := baseWDigit_ofBaseW (htW layer) (htW_pos layer) (htLHi layer)
          (fun i : Fin (htLHi layer) => (f ⟨htLLo layer + i.val, by unfold htL; omega⟩).val)
          (fun i => (f _).isLt) ⟨c.val - htLLo layer, hsub⟩
        have hidx : (⟨htLLo layer + (⟨c.val - htLLo layer, hsub⟩ : Fin (htLHi layer)).val, by unfold htL; omega⟩ : Fin (htL layer)) = c := by
          ext; dsimp; omega
        rwa [hidx] at h
    refine ⟨p, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, wotsAccept, Bool.and_eq_true,
        decide_eq_true_eq, p, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlo64, Nat.mod_eq_of_lt hhi64]
      refine ⟨⟨hlo_lt, hhi_lt⟩, ?_⟩
      unfold digitSum
      calc ∑ c : Fin (htL layer), extractDigit layer p.1 p.2 c
          = ∑ c : Fin (htL layer), (f c).val := Finset.sum_congr rfl fun c _ => hdig c
        _ = htTargetSum layer := hf
    · funext c; exact Fin.ext (hdig c)

set_option linter.constructorNameAsVariable false in
/-- Exact cardinality of accepted 256-bit oracle outputs for `WOTS_DIGEST` at `layer`. -/
theorem card_wotsAccept_bv256 (layer : Fin 4) :
    (Finset.univ.filter (fun x : BitVec 256 =>
      wotsAccept layer (x.extractLsb' 0 64) (x.extractLsb' 64 64) = true)).card =
      layerCount layer * 2 ^ 128 := by
  let split : BitVec 256 ≃ (BitVec 64 × BitVec 64) × BitVec 128 :=
    { toFun := fun x => ((x.extractLsb' 0 64, x.extractLsb' 64 64), x.extractLsb' 128 128)
      invFun := fun ⟨⟨a, b⟩, c⟩ => c ++ (b ++ a)
      left_inv := fun x => by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [BitVec.getLsbD_append]
        by_cases h1 : i < 128
        · rw [if_pos h1, BitVec.getLsbD_append]
          by_cases h2 : i < 64
          · rw [if_pos h2, BitVec.getLsbD_extractLsb']; simp [h2]
          · rw [if_neg h2, BitVec.getLsbD_extractLsb']
            have h3 : i - 64 < 64 := by omega
            have h4 : 64 + (i - 64) = i := by omega
            simp [h3, h4]
        · rw [if_neg h1, BitVec.getLsbD_extractLsb']
          have h3 : i - 128 < 128 := by omega
          have h4 : 128 + (i - 128) = i := by omega
          simp [h3, h4]
      right_inv := fun ⟨⟨a, b⟩, c⟩ => by
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
          rw [BitVec.getLsbD_append, if_pos (by omega : i < 128),
              BitVec.getLsbD_append, if_pos hi]
        · apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
          rw [BitVec.getLsbD_append, if_pos (by omega : 64 + i < 128),
              BitVec.getLsbD_append, if_neg (by omega : ¬ (64 + i < 64)),
              Nat.add_sub_cancel_left]
        · apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
          rw [BitVec.getLsbD_append, if_neg (by omega : ¬ (128 + i < 128)),
              Nat.add_sub_cancel_left] }
  have hbij :
      (Finset.univ.filter (fun x : BitVec 256 =>
        wotsAccept layer (x.extractLsb' 0 64) (x.extractLsb' 64 64) = true)).card =
      (Finset.univ.filter (fun p : (BitVec 64 × BitVec 64) × BitVec 128 =>
        wotsAccept layer p.1.1 p.1.2 = true)).card :=
    Finset.card_bij (fun x _ => split x)
      (fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, split] at hx ⊢; exact hx)
      (fun _ _ _ _ h => split.injective h)
      (fun y hy => ⟨split.symm y, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        have hs := split.apply_symm_apply y
        have h1 : (split.symm y).extractLsb' 0 64 = y.1.1 := congrArg (fun z => z.1.1) hs
        have h2 : (split.symm y).extractLsb' 64 64 = y.1.2 := congrArg (fun z => z.1.2) hs
        rw [h1, h2]; exact hy, split.apply_symm_apply y⟩)
  rw [hbij]
  have hprod :
      (Finset.univ.filter (fun p : (BitVec 64 × BitVec 64) × BitVec 128 =>
        wotsAccept layer p.1.1 p.1.2 = true)) =
      (Finset.univ.filter (fun p : BitVec 64 × BitVec 64 => wotsAccept layer p.1 p.2 = true)) ×ˢ
        (Finset.univ : Finset (BitVec 128)) := by
    ext ⟨p, q⟩; simp
  have hcard128 : (Finset.univ : Finset (BitVec 128)).card = 2 ^ 128 := by
    simp
  rw [hprod, Finset.card_product, card_wotsAccept_pairs, hcard128]

end ShrincsGolfCandidate.V3.Digits
