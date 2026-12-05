import ShrincsGolf
import Mathlib.Data.BitVec
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# V3 4-Layer WOTS+C digit extraction, odd-count cap, incomparability, and exact counts

All 4 hypertree layers use a clean `u64` 2-word split with ZERO 128-bit division
and an odd-digit count cap matching our alternating 128/129-bit WOTS chains:
- Layer 0: `N =  512 (h =  9), w = 55, l = 21 (10 + 11), S = 676, maxOdd = 14, gm = 2^23 - 1`
- Layer 1: `N = 1024 (h = 10), w = 44, l = 22 (11 + 11), S = 537, maxOdd = 15, gm = 2^23 - 1`
- Layer 2: `N =  512 (h =  9), w = 67, l = 20 (10 + 10), S = 785, maxOdd = 13, gm = 2^23 - 1`
- Layer 3: `N =  384 (h =  9), w = 46, l = 22 (11 + 11), S = 591, maxOdd = 15, gm = 2^22 - 1`

Total WOTS high-bit budget = `14 + 15 + 13 + 15 = 57` bits (`+ 39` BGS bits = `96` bits = `12` bytes).
-/

namespace ShrincsGolfCandidate.V3.Digits

open BigOperators

def htN : Fin 4 → Nat
  | ⟨0, _⟩ => 512
  | ⟨1, _⟩ => 1024
  | ⟨2, _⟩ => 512
  | ⟨3, _⟩ => 419

def htH : Fin 4 → Nat
  | ⟨0, _⟩ => 9
  | ⟨1, _⟩ => 10
  | ⟨2, _⟩ => 9
  | ⟨3, _⟩ => 9

def htW : Fin 4 → Nat
  | ⟨0, _⟩ => 55
  | ⟨1, _⟩ => 43
  | ⟨2, _⟩ => 67
  | ⟨3, _⟩ => 43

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
  | ⟨0, _⟩ => 681
  | ⟨1, _⟩ => 507
  | ⟨2, _⟩ => 786
  | ⟨3, _⟩ => 507

def htMaxOdd : Fin 4 → Nat
  | ⟨0, _⟩ => 11
  | ⟨1, _⟩ => 11
  | ⟨2, _⟩ => 10
  | ⟨3, _⟩ => 11

def htCtrBits : Fin 4 → Nat
  | ⟨0, _⟩ => 25
  | ⟨1, _⟩ => 25
  | ⟨2, _⟩ => 25
  | ⟨3, _⟩ => 25

def htGm : Fin 4 → Nat
  | ⟨0, _⟩ => 16121855
  | ⟨1, _⟩ => 24182783
  | ⟨2, _⟩ => 18808831
  | ⟨3, _⟩ => 24182783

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

/-- Alternating 128/129-bit WOTS step width: odd steps are 129-bit wide, even steps are 128-bit narrow. -/
def wotsStepWide (st : Nat) : Bool := decide (st % 2 = 1)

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

def oddCount (layer : Fin 4) (d_lo d_hi : BitVec 64) : Nat :=
  ∑ c : Fin (htL layer), if extractDigit layer d_lo d_hi c % 2 = 1 then 1 else 0

def wotsAccept (layer : Fin 4) (d_lo d_hi : BitVec 64) : Bool :=
  decide (d_lo.toNat < htLimLo layer) &&
  decide (d_hi.toNat < htLimHi layer) &&
  decide (digitSum layer d_lo d_hi = htTargetSum layer) &&
  decide (oddCount layer d_lo d_hi ≤ htMaxOdd layer)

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
  obtain ⟨⟨⟨hlo₁, hhi₁⟩, hs₁⟩, _⟩ := ha₁
  obtain ⟨⟨⟨hlo₂, hhi₂⟩, hs₂⟩, _⟩ := ha₂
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

/-! ### Exact WOTS+C digit-sum + odd-count cardinality via bipartite inclusion-exclusion -/

/-- Exact number of `(lo, hi) ∈ [0, w^l_lo) × [0, w^l_hi)` accepted at each layer. -/
def layerCount : Fin 4 → Nat
  | ⟨0, _⟩ => 4464287495843238122372225177362818
  | ⟨1, _⟩ => 3106694373083590707236462714521418
  | ⟨2, _⟩ => 3773000185771790714822954308980340
  | ⟨3, _⟩ => 3106694373083590707236462714521418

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
      simp [invPoly_coeff, ht, hm]
  | k + 1, t, ht => by
    have hpow : (1 - X : Polynomial ℤ) ^ (k + 2) * invPoly S (k + 1) =
        (1 - X) ^ (k + 1) * ((1 - X) * invPoly S (k + 1)) := by ring
    rw [hpow, mul_coeff_congr_right ht (fun j hj => one_sub_X_mul_invPoly_coeff S k j hj)]
    exact one_sub_X_pow_mul_invPoly_coeff S k t ht

private def fastChoose (n k : Nat) : Nat := n.descFactorial k / k.factorial

private def inclExclBip (a b k m t : Nat) : Int :=
  ∑ j1 ∈ Finset.range (k + 1), ∑ j2 ∈ Finset.range (m + 1),
    if j1 * a + j2 * b ≤ t then
      (-1 : Int) ^ (j1 + j2) * (Nat.choose k j1 : Int) * (Nat.choose m j2 : Int) *
        (Nat.choose (t - (j1 * a + j2 * b) + (k + m - 1)) (k + m - 1) : Int)
    else 0

private def inclExclBipFast (a b k m t : Nat) : Int :=
  ∑ j1 ∈ Finset.range (k + 1), ∑ j2 ∈ Finset.range (m + 1),
    if j1 * a + j2 * b ≤ t then
      (-1 : Int) ^ (j1 + j2) * (fastChoose k j1 : Int) * (fastChoose m j2 : Int) *
        (fastChoose (t - (j1 * a + j2 * b) + (k + m - 1)) (k + m - 1) : Int)
    else 0

private theorem inclExclBip_eq_fast (a b k m t : Nat) :
    inclExclBip a b k m t = inclExclBipFast a b k m t := by
  unfold inclExclBip inclExclBipFast fastChoose
  refine Finset.sum_congr rfl fun j1 _ => Finset.sum_congr rfl fun j2 _ => ?_
  simp only [Nat.choose_eq_descFactorial_div_factorial]

private theorem poly_bip_coeff (a b k m t : Nat) :
    ((polyUnitZ a) ^ k * (polyUnitZ b) ^ m).coeff t =
      ((Finset.univ.filter (fun p : (Fin k → Fin a) × (Fin m → Fin b) =>
        (∑ i : Fin k, (p.1 i).val) + (∑ i : Fin m, (p.2 i).val) = t)).card : ℤ) := by
  rw [polyUnitZ_pow_eq, polyUnitZ_pow_eq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product', finsetSum_coeff]
  simp only [← pow_add, coeff_X_pow, Finset.sum_boole]
  congr 2; ext p; simp [eq_comm]

private theorem card_bip_sum_eq (a b k m t : Nat) (hkm : 1 ≤ k + m) :
    ((Finset.univ.filter (fun p : (Fin k → Fin a) × (Fin m → Fin b) =>
      (∑ i : Fin k, (p.1 i).val) + (∑ i : Fin m, (p.2 i).val) = t)).card : Int) =
      inclExclBip a b k m t := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k + m ≠ 0)
  have hid :
      ((polyUnitZ a) ^ k * (polyUnitZ b) ^ m) * ((1 - X) ^ (n + 1) * invPoly t n) =
      ((1 - X ^ a) ^ k * (1 - X ^ b) ^ m) * invPoly t n := by
    have hsplit : (1 - X : Polynomial ℤ) ^ (n + 1) = (1 - X) ^ k * (1 - X) ^ m := by
      rw [← pow_add, show n + 1 = k + m by omega]
    rw [hsplit]
    calc ((polyUnitZ a) ^ k * (polyUnitZ b) ^ m) * (((1 - X) ^ k * (1 - X) ^ m) * invPoly t n)
        = (((polyUnitZ a * (1 - X)) ^ k) * ((polyUnitZ b * (1 - X)) ^ m)) * invPoly t n := by
          rw [mul_pow, mul_pow]; ring
      _ = _ := by rw [polyUnitZ_mul_one_sub_X, polyUnitZ_mul_one_sub_X]
  have hcoeff := congrArg (fun p : Polynomial ℤ => p.coeff t) hid
  have hlhs :
      (((polyUnitZ a) ^ k * (polyUnitZ b) ^ m) * ((1 - X) ^ (n + 1) * invPoly t n)).coeff t =
      ((polyUnitZ a) ^ k * (polyUnitZ b) ^ m).coeff t := by
    rw [coeff_mul, Finset.sum_eq_single (t, 0)]
    · rw [one_sub_X_pow_mul_invPoly_coeff t n 0 (Nat.zero_le t)]; simp
    · intro x hx hne
      have hxsum := Finset.mem_antidiagonal.mp hx
      have hx2 : x.2 ≠ 0 := by
        intro h0; apply hne; ext
        · dsimp; omega
        · exact h0
      rw [one_sub_X_pow_mul_invPoly_coeff t n x.2 (by omega), if_neg hx2, mul_zero]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
  have hbin : ∀ (w r : Nat),
      (1 - (X : Polynomial ℤ) ^ w) ^ r =
      ∑ j ∈ Finset.range (r + 1),
        C ((-1 : ℤ) ^ j * (Nat.choose r j : ℤ)) * X ^ (j * w) := by
    intro w r
    have hsub : (1 - (X : Polynomial ℤ) ^ w) = (-((X : Polynomial ℤ) ^ w)) + 1 := by ring
    rw [hsub, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← pow_mul, mul_comm w j]
    simp [mul_assoc, mul_comm]
  have hrhs :
      (((1 - X ^ a) ^ k * (1 - X ^ b) ^ m) * invPoly t n).coeff t = inclExclBip a b k m t := by
    rw [hbin a k, hbin b m, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_mul, finsetSum_coeff]
    unfold inclExclBip
    refine Finset.sum_congr rfl fun j1 _ => ?_
    rw [Finset.sum_mul, finsetSum_coeff]
    refine Finset.sum_congr rfl fun j2 _ => ?_
    have hterm :
        (C ((-1 : ℤ) ^ j1 * (Nat.choose k j1 : ℤ)) * X ^ (j1 * a) *
         (C ((-1 : ℤ) ^ j2 * (Nat.choose m j2 : ℤ)) * X ^ (j2 * b))) * invPoly t n =
        C ((-1 : ℤ) ^ (j1 + j2) * (Nat.choose k j1 : ℤ) * (Nat.choose m j2 : ℤ)) *
          (X ^ (j1 * a + j2 * b) * invPoly t n) := by
      rw [pow_add, pow_add]; simp only [map_mul]; ring
    rw [hterm, coeff_C_mul, coeff_X_pow_mul']
    split_ifs with hle
    · rw [invPoly_coeff t n (t - (j1 * a + j2 * b)), if_pos (Nat.sub_le _ _)]
      have hn' : k + m - 1 = n := by omega
      rw [hn']
    · ring
  rw [← poly_bip_coeff, ← hlhs, hcoeff, hrhs]

private def oddCappedCount (w l s maxOdd : Nat) : Int :=
  ∑ k ∈ Finset.range (maxOdd + 1),
    if k ≤ s ∧ (s - k) % 2 = 0 ∧ k ≤ l then
      (Nat.choose l k : Int) * inclExclBip (w / 2) ((w + 1) / 2) k (l - k) ((s - k) / 2)
    else 0

private def oddCappedCountFast (w l s maxOdd : Nat) : Int :=
  ∑ k ∈ Finset.range (maxOdd + 1),
    if k ≤ s ∧ (s - k) % 2 = 0 ∧ k ≤ l then
      (fastChoose l k : Int) * inclExclBipFast (w / 2) ((w + 1) / 2) k (l - k) ((s - k) / 2)
    else 0

private theorem oddCappedCount_eq_fast (w l s maxOdd : Nat) :
    oddCappedCount w l s maxOdd = oddCappedCountFast w l s maxOdd := by
  unfold oddCappedCount oddCappedCountFast
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · rw [inclExclBip_eq_fast, fastChoose, Nat.choose_eq_descFactorial_div_factorial]
  · rfl

private theorem oddCappedCount_eq_layerCount (layer : Fin 4) :
    oddCappedCount (htW layer) (htL layer) (htTargetSum layer) (htMaxOdd layer) =
      (layerCount layer : Int) := by
  rw [oddCappedCount_eq_fast]
  fin_cases layer <;> decide

private theorem card_fixed_oddSet (w l s : Nat) (hl : 1 ≤ l) (A : Finset (Fin l)) :
    ((Finset.univ.filter (fun f : Fin l → Fin w =>
      (∑ i : Fin l, (f i).val) = s ∧
      Finset.univ.filter (fun i : Fin l => (f i).val % 2 = 1) = A)).card : Int) =
    if A.card ≤ s ∧ (s - A.card) % 2 = 0 then
      inclExclBip (w / 2) ((w + 1) / 2) A.card (l - A.card) ((s - A.card) / 2)
    else 0 := by
  have hAc : A.card ≤ l := by
    calc A.card ≤ (Finset.univ : Finset (Fin l)).card := Finset.card_le_univ A
      _ = l := Fintype.card_fin l
  have hCompCard : Aᶜ.card = l - A.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  split_ifs with hpar
  · rw [← card_bip_sum_eq (w / 2) ((w + 1) / 2) A.card (l - A.card) ((s - A.card) / 2) (by omega)]
    apply congrArg (Nat.cast (R := Int))
    let eA : Fin A.card ≃ {i : Fin l // i ∈ A} := (Fintype.equivFinOfCardEq (by simp)).symm
    let eC : Fin (l - A.card) ≃ {i : Fin l // i ∈ Aᶜ} :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    refine Finset.card_bij
      (fun f hf => (fun j => ⟨(f (eA j).1).val / 2, by
          have h1 := (f (eA j).1).isLt
          have hset := (Finset.mem_filter.mp hf).2.2
          have hmem : (eA j).1 ∈ Finset.univ.filter (fun i : Fin l => (f i).val % 2 = 1) := hset.symm ▸ (eA j).2
          have hodd := (Finset.mem_filter.mp hmem).2
          omega⟩,
        fun j => ⟨(f (eC j).1).val / 2, by have := (f (eC j).1).isLt; omega⟩)) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      obtain ⟨hsum, hset⟩ := hf
      have hodd : ∀ i : Fin l, (f i).val % 2 = 1 ↔ i ∈ A := by
        intro i; rw [← hset]; simp
      have hsplit : ∑ i : Fin l, (f i).val =
          (∑ i ∈ A, (f i).val) + (∑ i ∈ Aᶜ, (f i).val) := by
        rw [Finset.sum_add_sum_compl]
      have hA_sum : ∑ i ∈ A, (f i).val = 2 * (∑ j : Fin A.card, (f (eA j).1).val / 2) + A.card := by
        have h1 : ∑ i ∈ A, (f i).val = ∑ x : {i : Fin l // i ∈ A}, (f x.1).val := by
          rw [← Finset.sum_attach A (fun i => (f i).val)]; rfl
        rw [h1, ← eA.sum_comp]
        have h2 : ∀ j : Fin A.card, (f (eA j).1).val = 2 * ((f (eA j).1).val / 2) + 1 := by
          intro j; have := (hodd (eA j).1).mpr (eA j).2; omega
        rw [Finset.sum_congr rfl (fun j _ => h2 j), Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      have hC_sum : ∑ i ∈ Aᶜ, (f i).val = 2 * (∑ j : Fin (l - A.card), (f (eC j).1).val / 2) := by
        have h1 : ∑ i ∈ Aᶜ, (f i).val = ∑ x : {i : Fin l // i ∈ Aᶜ}, (f x.1).val := by
          rw [← Finset.sum_attach Aᶜ (fun i => (f i).val)]; rfl
        rw [h1, ← eC.sum_comp]
        have h2 : ∀ j : Fin (l - A.card), (f (eC j).1).val = 2 * ((f (eC j).1).val / 2) := by
          intro j
          have hnot : (eC j).1 ∉ A := Finset.mem_compl.mp (eC j).2
          have := mt (hodd (eC j).1).mp hnot
          omega
        rw [Finset.sum_congr rfl (fun j _ => h2 j), ← Finset.mul_sum]
      omega
    · intro f₁ hf₁ f₂ hf₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
      simp only [Prod.mk.injEq] at heq
      funext i
      apply Fin.ext
      by_cases hi : i ∈ A
      · have h1 : (f₁ i).val % 2 = 1 := by rw [← hf₁.2] at hi; exact (Finset.mem_filter.mp hi).2
        have h2 : (f₂ i).val % 2 = 1 := by rw [← hf₂.2] at hi; exact (Finset.mem_filter.mp hi).2
        have hq := congrArg Fin.val (congrFun heq.1 (eA.symm ⟨i, hi⟩))
        simp only [Equiv.apply_symm_apply] at hq
        omega
      · have h1 : (f₁ i).val % 2 ≠ 1 := by
          intro h; apply hi; rw [← hf₁.2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        have h2 : (f₂ i).val % 2 ≠ 1 := by
          intro h; apply hi; rw [← hf₂.2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        have hiC : i ∈ Aᶜ := Finset.mem_compl.mpr hi
        have hq := congrArg Fin.val (congrFun heq.2 (eC.symm ⟨i, hiC⟩))
        simp only [Equiv.apply_symm_apply] at hq
        omega
    · intro ⟨g, h⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      let f : Fin l → Fin w := fun i =>
        if hi : i ∈ A then ⟨2 * (g (eA.symm ⟨i, hi⟩)).val + 1, by
          have := (g (eA.symm ⟨i, hi⟩)).isLt; omega⟩
        else ⟨2 * (h (eC.symm ⟨i, Finset.mem_compl.mpr hi⟩)).val, by
          have := (h (eC.symm ⟨i, Finset.mem_compl.mpr hi⟩)).isLt; omega⟩
      refine ⟨f, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hset : Finset.univ.filter (fun i : Fin l => (f i).val % 2 = 1) = A := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
          by_cases hi : i ∈ A <;> simp [hi] <;> omega
        refine ⟨?_, hset⟩
        rw [← Finset.sum_add_sum_compl A (fun i => (f i).val)]
        have hA_sum : ∑ i ∈ A, (f i).val = 2 * (∑ j : Fin A.card, (g j).val) + A.card := by
          have h1 : ∑ i ∈ A, (f i).val = ∑ x : {i : Fin l // i ∈ A}, (f x.1).val := by
            rw [← Finset.sum_attach A (fun i => (f i).val)]; rfl
          rw [h1, ← eA.sum_comp]
          have h2 : ∀ j : Fin A.card, (f (eA j).1).val = 2 * (g j).val + 1 := by
            intro j; simp [f, (eA j).2]
          simp_rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul, mul_one]
        have hC_sum : ∑ i ∈ Aᶜ, (f i).val = 2 * (∑ j : Fin (l - A.card), (h j).val) := by
          have h1 : ∑ i ∈ Aᶜ, (f i).val = ∑ x : {i : Fin l // i ∈ Aᶜ}, (f x.1).val := by
            rw [← Finset.sum_attach Aᶜ (fun i => (f i).val)]; rfl
          rw [h1, ← eC.sum_comp]
          have h2 : ∀ j : Fin (l - A.card), (f (eC j).1).val = 2 * (h j).val := by
            intro j
            have hnot : (eC j).1 ∉ A := Finset.mem_compl.mp (eC j).2
            have heqC : (⟨(eC j).1, Finset.mem_compl.mpr hnot⟩ : {i : Fin l // i ∈ Aᶜ}) = eC j := rfl
            simp [f, hnot, heqC]
          simp_rw [h2, ← Finset.mul_sum]
        omega
      · ext j
        · simp [f, (eA j).2]; omega
        · have hnot : (eC j).1 ∉ A := Finset.mem_compl.mp (eC j).2
          have heqC : (⟨(eC j).1, Finset.mem_compl.mpr hnot⟩ : {i : Fin l // i ∈ Aᶜ}) = eC j := rfl
          simp [f, hnot, heqC]
  · have hempty : Finset.univ.filter (fun f : Fin l → Fin w =>
        (∑ i : Fin l, (f i).val) = s ∧
        Finset.univ.filter (fun i : Fin l => (f i).val % 2 = 1) = A) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro f _ ⟨hsum, hset⟩
      have hodd : ∀ i : Fin l, (f i).val % 2 = 1 ↔ i ∈ A := by
        intro i; rw [← hset]; simp
      have hsplit : ∑ i : Fin l, (f i).val =
          (∑ i ∈ A, (f i).val) + (∑ i ∈ Aᶜ, (f i).val) := by
        rw [Finset.sum_add_sum_compl]
      have hA_sum : ∑ i ∈ A, (f i).val = 2 * (∑ i ∈ A, (f i).val / 2) + A.card := by
        have h2 : ∀ i ∈ A, (f i).val = 2 * ((f i).val / 2) + 1 := by
          intro i hi; have := (hodd i).mpr hi; omega
        rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          smul_eq_mul, mul_one]
      have hC_sum : ∑ i ∈ Aᶜ, (f i).val = 2 * (∑ i ∈ Aᶜ, (f i).val / 2) := by
        have h2 : ∀ i ∈ Aᶜ, (f i).val = 2 * ((f i).val / 2) := by
          intro i hi; have := mt (hodd i).mp (Finset.mem_compl.mp hi); omega
        rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero]

private theorem card_tuples_sum_odd_eq (w l s maxOdd : Nat) (hl : 1 ≤ l) :
    ((Finset.univ.filter (fun f : Fin l → Fin w =>
      (∑ i : Fin l, (f i).val) = s ∧
      (∑ i : Fin l, if (f i).val % 2 = 1 then 1 else 0) ≤ maxOdd)).card : Int) =
      oddCappedCount w l s maxOdd := by
  let S := Finset.univ.filter (fun f : Fin l → Fin w =>
    (∑ i : Fin l, (f i).val) = s ∧
    (∑ i : Fin l, if (f i).val % 2 = 1 then 1 else 0) ≤ maxOdd)
  let oddSet (f : Fin l → Fin w) : Finset (Fin l) :=
    Finset.univ.filter (fun i : Fin l => (f i).val % 2 = 1)
  have hoddCard (f : Fin l → Fin w) :
      (∑ i : Fin l, if (f i).val % 2 = 1 then 1 else 0) = (oddSet f).card := by
    rw [Finset.card_filter]
  let sets := (Finset.univ : Finset (Finset (Fin l))).filter (fun A => A.card ≤ maxOdd)
  have hmaps : ∀ f ∈ S, oddSet f ∈ sets := by
    intro f hf
    simp only [S, sets, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    rw [← hoddCard]; exact hf.2
  have hpart := Finset.card_eq_sum_card_fiberwise hmaps
  have hfiber (A : Finset (Fin l)) (hA : A ∈ sets) :
      (S.filter (fun f => oddSet f = A)).card =
      (Finset.univ.filter (fun f : Fin l → Fin w =>
        (∑ i : Fin l, (f i).val) = s ∧ oddSet f = A)).card := by
    congr 1; ext f
    simp only [S, sets, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
    constructor
    · rintro ⟨⟨hs, _⟩, rfl⟩; exact ⟨hs, rfl⟩
    · rintro ⟨hs, rfl⟩; exact ⟨⟨hs, by rw [hoddCard]; exact hA⟩, rfl⟩
  have hstep1 : (S.card : Int) =
      ∑ A ∈ sets,
        if A.card ≤ s ∧ (s - A.card) % 2 = 0 then
          inclExclBip (w / 2) ((w + 1) / 2) A.card (l - A.card) ((s - A.card) / 2)
        else 0 := by
    rw [hpart, Nat.cast_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [hfiber A hA]
    exact card_fixed_oddSet w l s hl A
  rw [hstep1]
  have hsets : sets = (Finset.range (maxOdd + 1)).biUnion
      (fun k => Finset.powersetCard k (Finset.univ : Finset (Fin l))) := by
    ext A
    simp only [sets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro h; exact ⟨A.card, by omega, rfl⟩
    · rintro ⟨k, hk, hcard⟩; omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (maxOdd + 1)) : Set Nat)
      (fun k => Finset.powersetCard k (Finset.univ : Finset (Fin l))) := by
    intro k1 _ k2 _ hne
    change Disjoint (Finset.powersetCard k1 Finset.univ) (Finset.powersetCard k2 Finset.univ)
    rw [Finset.disjoint_left]
    intro A h1 h2
    have c1 := (Finset.mem_powersetCard.mp h1).2
    have c2 := (Finset.mem_powersetCard.mp h2).2
    exact hne (c1.symm.trans c2)
  rw [hsets, Finset.sum_biUnion hdisj]
  unfold oddCappedCount
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconst : ∀ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin l)),
      (if A.card ≤ s ∧ (s - A.card) % 2 = 0 then
        inclExclBip (w / 2) ((w + 1) / 2) A.card (l - A.card) ((s - A.card) / 2)
      else 0) =
      (if k ≤ s ∧ (s - k) % 2 = 0 then
        inclExclBip (w / 2) ((w + 1) / 2) k (l - k) ((s - k) / 2)
      else 0) := by
    intro A hA; rw [(Finset.mem_powersetCard.mp hA).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hkl : k ≤ l
  · simp only [hkl, and_true]; split_ifs <;> simp
  · have hch : Nat.choose l k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hch]; simp [hkl]

end InclExcl

set_option linter.constructorNameAsVariable false in
/-- Exact cardinality of accepted `(lo, hi : BitVec 64)` pairs for each layer. -/
theorem card_wotsAccept_pairs (layer : Fin 4) :
    (Finset.univ.filter (fun p : BitVec 64 × BitVec 64 => wotsAccept layer p.1 p.2 = true)).card =
      layerCount layer := by
  have hk : 1 ≤ htL layer := by fin_cases layer <;> decide
  have hcount :
      (Finset.univ.filter (fun f : Fin (htL layer) → Fin (htW layer) =>
        (∑ i : Fin (htL layer), (f i).val) = htTargetSum layer ∧
        (∑ i : Fin (htL layer), if (f i).val % 2 = 1 then 1 else 0) ≤ htMaxOdd layer)).card =
      layerCount layer := by
    have hz := card_tuples_sum_odd_eq (htW layer) (htL layer) (htTargetSum layer) (htMaxOdd layer) hk
    rw [oddCappedCount_eq_layerCount layer] at hz
    exact Int.ofNat.inj hz
  rw [← hcount]
  refine Finset.card_bij
    (fun p _ => fun c : Fin (htL layer) =>
      ⟨extractDigit layer p.1 p.2 c, extractDigit_lt_w layer p.1 p.2 c⟩) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, wotsAccept, Bool.and_eq_true,
      decide_eq_true_eq] at hp ⊢
    exact ⟨hp.1.2, hp.2⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have hd : ∀ c : Fin (htL layer), extractDigit layer p₁.1 p₁.2 c = extractDigit layer p₂.1 p₂.2 c :=
      fun c => congrArg Fin.val (congrFun heq c)
    have h1 := wots_incomparable layer hp₁ hp₂ (fun c => le_of_eq (hd c))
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
      refine ⟨⟨⟨hlo_lt, hhi_lt⟩, ?_⟩, ?_⟩
      · unfold digitSum
        calc ∑ c : Fin (htL layer), extractDigit layer p.1 p.2 c
            = ∑ c : Fin (htL layer), (f c).val := Finset.sum_congr rfl fun c _ => hdig c
          _ = htTargetSum layer := hf.1
      · unfold oddCount
        have hEq : ∑ c : Fin (htL layer), (if extractDigit layer p.1 p.2 c % 2 = 1 then 1 else 0) =
            ∑ c : Fin (htL layer), (if (f c).val % 2 = 1 then 1 else 0) :=
          Finset.sum_congr rfl fun c _ => by rw [hdig c]
        rw [hEq]; exact hf.2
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

theorem htLimLo_lt_63 (layer : Fin 4) : htLimLo layer < 2 ^ 63 := by
  fin_cases layer <;> decide

/-- Clear bit 63 of the low 64-bit word so the WOTS digest key lives in `2^63 × 2^64`. -/
def wotsLoMask (x : BitVec 64) : BitVec 64 :=
  (x.extractLsb' 0 63).setWidth 64

private theorem toNat_extract0 {w : Nat} (x : BitVec w) (n : Nat) :
    (x.extractLsb' 0 n).toNat = x.toNat % 2 ^ n := by
  simp [BitVec.extractLsb']

theorem wotsLoMask_toNat (x : BitVec 64) : (wotsLoMask x).toNat = x.toNat % 2 ^ 63 := by
  rw [wotsLoMask, BitVec.toNat_setWidth, toNat_extract0]
  exact Nat.mod_eq_of_lt ((Nat.mod_lt _ (by decide : 0 < 2 ^ 63)).trans (by decide : 2 ^ 63 < 2 ^ 64))

theorem wotsLoMask_lt (x : BitVec 64) : (wotsLoMask x).toNat < 2 ^ 63 := by
  rw [wotsLoMask_toNat]
  exact Nat.mod_lt _ (by decide)

/-- The 127-bit `(lo63, hi64)` WOTS digest key embedded in `BitVec 64 × BitVec 64`. -/
def wotsDigestKey (ans : BitVec 256) : BitVec 64 × BitVec 64 :=
  (wotsLoMask (ans.extractLsb' 0 64), ans.extractLsb' 64 64)

/-- 1.5x-boosted WOTS+C 256-bit oracle acceptance:
    `guard2 ≠ 3#2` (probability 3/4) on bits `[128..129]` and `wotsAccept` on `(lo63, hi64)` (2x boost).
    Total preimages per accepted digit tuple = `3 * 2^127` (`1.5 * 2^-128`). -/
def wotsAnswer (layer : Fin 4) (ans : BitVec 256) : Bool :=
  decide (ans.extractLsb' 128 2 ≠ 3#2) &&
  wotsAccept layer (wotsLoMask (ans.extractLsb' 0 64)) (ans.extractLsb' 64 64)

private def split256_wots :
    BitVec 256 ≃ (BitVec 63 × BitVec 1) × BitVec 64 × (BitVec 2 × BitVec 126) :=
  { toFun := fun x =>
      ((x.extractLsb' 0 63, x.extractLsb' 63 1),
       x.extractLsb' 64 64,
       (x.extractLsb' 128 2, x.extractLsb' 130 126))
    invFun := fun ⟨⟨a, b⟩, c, ⟨g, r⟩⟩ => (r ++ g) ++ (c ++ (b ++ a))
    left_inv := fun x => by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_append]
      by_cases h1 : i < 128
      · rw [if_pos h1, BitVec.getLsbD_append]
        by_cases h2 : i < 64
        · rw [if_pos h2, BitVec.getLsbD_append]
          by_cases h3 : i < 63
          · rw [if_pos h3, BitVec.getLsbD_extractLsb']; simp [h3]
          · rw [if_neg h3, BitVec.getLsbD_extractLsb']
            have h4 : i - 63 < 1 := by omega
            have h5 : 63 + (i - 63) = i := by omega
            simp [h4, h5]
        · rw [if_neg h2, BitVec.getLsbD_extractLsb']
          have h4 : i - 64 < 64 := by omega
          have h5 : 64 + (i - 64) = i := by omega
          simp [h4, h5]
      · rw [if_neg h1, BitVec.getLsbD_append]
        by_cases h2 : i - 128 < 2
        · rw [if_pos h2, BitVec.getLsbD_extractLsb']
          have h5 : 128 + (i - 128) = i := by omega
          simp [h2, h5]
        · rw [if_neg h2, BitVec.getLsbD_extractLsb']
          have h4 : i - 128 - 2 < 126 := by omega
          have h5 : 130 + (i - 128 - 2) = i := by omega
          simp [h4, h5]
    right_inv := fun ⟨⟨a, b⟩, c, ⟨g, r⟩⟩ => by
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_))
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
        rw [BitVec.getLsbD_append, if_pos (by omega : i < 128),
            BitVec.getLsbD_append, if_pos (by omega : i < 64),
            BitVec.getLsbD_append, if_pos hi]
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
        rw [BitVec.getLsbD_append, if_pos (by omega : 63 + i < 128),
            BitVec.getLsbD_append, if_pos (by omega : 63 + i < 64),
            BitVec.getLsbD_append, if_neg (by omega : ¬ (63 + i < 63)),
            Nat.add_sub_cancel_left]
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
        rw [BitVec.getLsbD_append, if_pos (by omega : 64 + i < 128),
            BitVec.getLsbD_append, if_neg (by omega : ¬ (64 + i < 64)),
            Nat.add_sub_cancel_left]
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
        rw [BitVec.getLsbD_append, if_neg (by omega : ¬ (128 + i < 128)),
            BitVec.getLsbD_append, if_pos (by omega : 128 + i - 128 < 2),
            Nat.add_sub_cancel_left]
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
        rw [BitVec.getLsbD_append, if_neg (by omega : ¬ (130 + i < 128)),
            BitVec.getLsbD_append, if_neg (by omega : ¬ (130 + i - 128 < 2)),
            show 130 + i - 128 - 2 = i by omega] }

private theorem wotsLoMask_extract64 (x : BitVec 256) :
    wotsLoMask (x.extractLsb' 0 64) = (x.extractLsb' 0 63).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [wotsLoMask_toNat, BitVec.toNat_setWidth, toNat_extract0, toNat_extract0]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 63 ∣ 2 ^ 64)]
  exact (Nat.mod_eq_of_lt ((Nat.mod_lt _ (by decide : 0 < 2 ^ 63)).trans (by decide : 2 ^ 63 < 2 ^ 64))).symm

set_option linter.constructorNameAsVariable false in
private theorem card_wotsAccept_pairs63 (layer : Fin 4) :
    (Finset.univ.filter (fun p : BitVec 63 × BitVec 64 =>
      wotsAccept layer (p.1.setWidth 64) p.2 = true)).card = layerCount layer := by
  rw [← card_wotsAccept_pairs layer]
  refine Finset.card_bij (fun p _ => (p.1.setWidth 64, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  · intro a _ b _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    refine Prod.ext ?_ h2
    apply BitVec.eq_of_toNat_eq
    have ht := congrArg BitVec.toNat h1
    simp only [BitVec.toNat_setWidth] at ht
    rwa [Nat.mod_eq_of_lt (a.1.isLt.trans (by decide : 2 ^ 63 < 2 ^ 64)),
         Nat.mod_eq_of_lt (b.1.isLt.trans (by decide : 2 ^ 63 < 2 ^ 64))] at ht
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hlt63 : q.1.toNat < 2 ^ 63 := by
      have ha : q.1.toNat < htLimLo layer := by
        simp only [wotsAccept, Bool.and_eq_true, decide_eq_true_eq] at hq
        exact hq.1.1.1
      exact ha.trans (htLimLo_lt_63 layer)
    have hze : (BitVec.ofNat 63 q.1.toNat).setWidth 64 = q.1 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt63,
          Nat.mod_eq_of_lt q.1.isLt]
    refine ⟨(BitVec.ofNat 63 q.1.toNat, q.2), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hze]
      exact hq
    · exact Prod.ext hze rfl

set_option linter.constructorNameAsVariable false in
/-- Exact cardinality of accepted 256-bit oracle outputs for `wotsAnswer` (`1.5x` boost). -/
theorem card_wotsAnswer (layer : Fin 4) :
    (Finset.univ.filter (fun x : BitVec 256 => wotsAnswer layer x = true)).card =
      layerCount layer * (3 * 2 ^ 127) := by
  let S := Finset.univ.filter (fun p : (BitVec 63 × BitVec 1) × BitVec 64 × (BitVec 2 × BitVec 126) =>
    p.2.2.1 ≠ 3#2 ∧ wotsAccept layer (p.1.1.setWidth 64) p.2.1 = true)
  have hbij : (Finset.univ.filter (fun x : BitVec 256 => wotsAnswer layer x = true)).card = S.card := by
    refine Finset.card_bij (fun x _ => split256_wots x) ?_ (fun _ _ _ _ h => split256_wots.injective h) ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, wotsAnswer, Bool.and_eq_true,
        decide_eq_true_eq, wotsLoMask_extract64] at hx
      simpa [S, split256_wots] using hx
    · intro y hy
      refine ⟨split256_wots.symm y, ?_, split256_wots.apply_symm_apply y⟩
      have hs := split256_wots.apply_symm_apply y
      have h1 : (split256_wots.symm y).extractLsb' 0 63 = y.1.1 := congrArg (fun z => z.1.1) hs
      have h2 : (split256_wots.symm y).extractLsb' 64 64 = y.2.1 := congrArg (fun z => z.2.1) hs
      have h3 : (split256_wots.symm y).extractLsb' 128 2 = y.2.2.1 := congrArg (fun z => z.2.2.1) hs
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, wotsAnswer, Bool.and_eq_true,
        decide_eq_true_eq, wotsLoMask_extract64, h1, h2, h3]
      exact hy
  rw [hbij]
  let e : ((BitVec 63 × BitVec 1) × BitVec 64 × (BitVec 2 × BitVec 126)) ≃
      (BitVec 63 × BitVec 64) × (BitVec 1 × BitVec 2 × BitVec 126) :=
    { toFun := fun ⟨⟨a, b⟩, c, ⟨g, r⟩⟩ => ((a, c), (b, g, r))
      invFun := fun ⟨⟨a, c⟩, ⟨b, g, r⟩⟩ => ((a, b), c, (g, r))
      left_inv := fun ⟨⟨_, _⟩, _, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ => rfl }
  have h2 : S.card =
      ((Finset.univ.filter (fun p : BitVec 63 × BitVec 64 => wotsAccept layer (p.1.setWidth 64) p.2 = true)) ×ˢ
       ((Finset.univ : Finset (BitVec 1)) ×ˢ
        ((Finset.univ.filter (fun g : BitVec 2 => g ≠ 3#2)) ×ˢ (Finset.univ : Finset (BitVec 126))))).card := by
    refine Finset.card_bij (fun y _ => e y) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · intro ⟨⟨a, b⟩, c, ⟨g, r⟩⟩ hy
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      simp [e, hy.1, hy.2]
    · intro ⟨⟨a, c⟩, ⟨b, g, r⟩⟩ hz
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact ⟨((a, b), c, (g, r)), by simp [S, hz.1, hz.2.1], rfl⟩
  rw [h2, Finset.card_product, Finset.card_product, Finset.card_product, card_wotsAccept_pairs63]
  have hg : (Finset.univ.filter (fun g : BitVec 2 => g ≠ 3#2)).card = 3 := by decide
  have hb : (Finset.univ : Finset (BitVec 1)).card = 2 := by simp
  have hr : (Finset.univ : Finset (BitVec 126)).card = 2 ^ 126 := by simp
  rw [hg, hb, hr]
  ring

set_option linter.constructorNameAsVariable false in
/-- Exact preimage count for any target `(lo, hi)` with `guard2 ≠ 3#2`: at most `3 * 2^127`
    (so probability ≤ `3 * 2^127 / 2^256 = 1.5 * 2^-128`). -/
theorem card_wotsDigestKey_hit_le (target : BitVec 64 × BitVec 64) :
    (Finset.univ.filter (fun x : BitVec 256 =>
      x.extractLsb' 128 2 ≠ 3#2 ∧ wotsDigestKey x = target)).card ≤ 3 * 2 ^ 127 := by
  by_cases hlt : target.1.toNat < 2 ^ 63
  · let t63 : BitVec 63 := BitVec.ofNat 63 target.1.toNat
    have htze : t63.setWidth 64 = target.1 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
          Nat.mod_eq_of_lt target.1.isLt]
    let T := (Finset.univ : Finset (BitVec 1)) ×ˢ
      ((Finset.univ.filter (fun g : BitVec 2 => g ≠ 3#2)) ×ˢ (Finset.univ : Finset (BitVec 126)))
    have hbij : (Finset.univ.filter (fun x : BitVec 256 =>
        x.extractLsb' 128 2 ≠ 3#2 ∧ wotsDigestKey x = target)).card = T.card := by
      refine Finset.card_bij
        (fun x _ => (x.extractLsb' 63 1, (x.extractLsb' 128 2, x.extractLsb' 130 126))) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp [T, hx.1]
      · intro x hx y hy heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, wotsDigestKey, wotsLoMask_extract64] at hx hy
        have h1 : x.extractLsb' 0 63 = y.extractLsb' 0 63 := by
          have hz : (x.extractLsb' 0 63).setWidth 64 = (y.extractLsb' 0 63).setWidth 64 :=
            (congrArg Prod.fst hx.2).trans (congrArg Prod.fst hy.2).symm
          apply BitVec.eq_of_toNat_eq
          have ht := congrArg BitVec.toNat hz
          simp only [BitVec.toNat_setWidth] at ht
          rwa [Nat.mod_eq_of_lt ((x.extractLsb' 0 63).isLt.trans (by decide : 2 ^ 63 < 2 ^ 64)),
               Nat.mod_eq_of_lt ((y.extractLsb' 0 63).isLt.trans (by decide : 2 ^ 63 < 2 ^ 64))] at ht
        have h2 : x.extractLsb' 64 64 = y.extractLsb' 64 64 :=
          (congrArg Prod.snd hx.2).trans (congrArg Prod.snd hy.2).symm
        apply split256_wots.injective
        refine Prod.ext (Prod.ext h1 (congrArg Prod.fst heq))
          (Prod.ext h2 (Prod.ext (congrArg (fun z => z.2.1) heq) (congrArg (fun z => z.2.2) heq)))
      · intro ⟨b, g, r⟩ hz
        simp only [T, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        let x := split256_wots.symm ((t63, b), target.2, (g, r))
        have hs := split256_wots.apply_symm_apply ((t63, b), target.2, (g, r))
        have hx1 : x.extractLsb' 0 63 = t63 := congrArg (fun z => z.1.1) hs
        have hx2 : x.extractLsb' 63 1 = b := congrArg (fun z => z.1.2) hs
        have hx3 : x.extractLsb' 64 64 = target.2 := congrArg (fun z => z.2.1) hs
        have hx4 : x.extractLsb' 128 2 = g := congrArg (fun z => z.2.2.1) hs
        have hx5 : x.extractLsb' 130 126 = r := congrArg (fun z => z.2.2.2) hs
        refine ⟨x, ?_, by simp [hx2, hx4, hx5]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, wotsDigestKey, wotsLoMask_extract64,
          hx1, hx3, hx4, htze, Prod.mk.eta]; exact hz
    rw [hbij]
    have hg : (Finset.univ.filter (fun g : BitVec 2 => g ≠ 3#2)).card = 3 := by decide
    have hb : (Finset.univ : Finset (BitVec 1)).card = 2 := by simp
    have hr : (Finset.univ : Finset (BitVec 126)).card = 2 ^ 126 := by simp
    simp only [T, Finset.card_product, hb, hg, hr]
    omega
  · have hemp : Finset.univ.filter (fun x : BitVec 256 =>
        x.extractLsb' 128 2 ≠ 3#2 ∧ wotsDigestKey x = target) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨_, heq⟩
      have h1 := congrArg (fun p => p.1.toNat) heq
      dsimp only [wotsDigestKey] at h1
      rw [← h1] at hlt
      exact hlt (wotsLoMask_lt _)
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

end ShrincsGolfCandidate.V3.Digits
