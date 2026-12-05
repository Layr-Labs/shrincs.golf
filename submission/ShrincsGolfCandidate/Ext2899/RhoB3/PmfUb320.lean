import Mathlib.Tactic
import ShrincsGolfCandidate.Fable.T1.NegAssoc
import ShrincsGolfCandidate.Fable.T1.PairDP

/-!
# RHO-B3 · `2^320`-scale load pmf dominance and the grid bridge (`PmfUb320.lean`)

Binomial expectations are `NegAssoc.avg p n f` (first-trial recursion, `ℝ`), the same object the
negative-association lemma `NegAssoc.avg2_le_mul` is stated for.

1. **Closed form.** `avg p n 1_{· = j} = pmfR p n j = C(n,j) p^j (1-p)^(n-j)` (`avg_ind_eq_pmfR`).
2. **Pmf dominance at scale `2^320`, any `inst ≥ 2`, any load `n`** (`pmfR_le_pmfUbN`): if
   `(1 - 1/inst)^n ≤ y / 2^320` then `pmfR (1/inst) n q ≤ ⌈y n^q / (q! (inst-1)^q)⌉ / 2^320` for every `q`.
   * base load `n = 2^40` (`binomPmf_inst_le_320`, the `2^320` generalisation of
     `BgsOccupancy.binomPmf_2pow40_le`; `pmfUb320` is Fable T1's `pmfUb` recipe);
   * r97 load `n = 2^40 + 2^e` (`pmfConvUb320_le`).  By Vandermonde,
     `Bin(2^40, p) ⊛ Bin(2^e, p) = Bin(2^40 + 2^e, p)`, so this is the convolved load "base + early"
     where the early part is `2^e` extra i.i.d. tape entries; it is never larger than the
     `Σ_k pmfUb(q-k)·(2^e/inst)^k/k!` convolution of `wel_mf.eval_tot_conv` (it keeps the `(1-p)^(2^e)` factor).
3. **Tail** (`avg_tail_le_tailUbN`): `Pr[Bin(n, 1/inst) ≥ t] ≤ C(n,t)/inst^t ≤ ⌈2^320 n^t/(t! inst^t)⌉ / 2^320`.
4. **Monotonicity** of `avg` in the load `n` (`avg_mono_n`) and in `p` (`avg_mono_p`) for non-decreasing `f`.
5. **Grid bridge** (`avg_le_gridCert`): for any `P : ℕ → ℝ` with `P 0 = 0`, `P ≤ 1`, `P` non-decreasing and
   `P g ≤ pn g / pairDen T g` on an ascending grid ending at `QM`, the binomial average of `P`
   is at most `(gridSumW wt pn T QM 0 L + tw · pairDen T QM) / (2^320 · pairDen T QM)`, i.e. each block
   `(lo, hi]` is charged `P(hi)` and loads `> QM` are charged `1`.  `gridSumW` has the exact shape of
   Fable T1's `gridSum` with the pmf weights `wt` and the numerator table `pn` as parameters.

Mathlib + Fable T1 (`NegAssoc`, `PairDP`) only; axiom footprint in `ExportCheck_rhob3.lean`.
-/

namespace ShrincsGolfCandidate.Ext2899.RhoB3

open ShrincsGolfCandidate.Fable.T1.NegAssoc
open ShrincsGolfCandidate.Fable.T1.PairDP (TK pairNum pairDen)

/-! ### 1. Linearity and monotonicity of `avg` -/

section avgLemmas

theorem avg_const' (p c : ℝ) (n : ℕ) : avg p n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [avg, ih]; ring

theorem avg_add' (p : ℝ) (n : ℕ) (f g : ℕ → ℝ) :
    avg p n (fun k => f k + g k) = avg p n f + avg p n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [avg, ih]; ring

theorem avg_mul_left' (p c : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    avg p n (fun k => c * f k) = c * avg p n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [avg, ih]; ring

variable {p : ℝ}

theorem avg_nonneg' (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) :
    0 ≤ avg p n f := by
  have h := avg_mono_fn hp0 hp1 n (fun _ => (0 : ℝ)) f hf
  rwa [avg_const'] at h

theorem avg_le_one' (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) {f : ℕ → ℝ} (hf : ∀ k, f k ≤ 1) :
    avg p n f ≤ 1 := by
  have h := avg_mono_fn hp0 hp1 n f (fun _ => (1 : ℝ)) hf
  rwa [avg_const'] at h

/-- One more trial can only increase the average of a non-decreasing function. -/
theorem avg_le_avg_succ (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) {f : ℕ → ℝ} (hf : Monotone f) :
    avg p n f ≤ avg p (n + 1) f := by
  have h := avg_le_avg_shift hp0 hp1 n hf
  simp only [avg]
  nlinarith [mul_le_mul_of_nonneg_left h hp0]

/-- **Monotonicity in the load.** -/
theorem avg_mono_n (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : ℕ → ℝ} (hf : Monotone f) {n n' : ℕ}
    (hn : n ≤ n') : avg p n f ≤ avg p n' f := by
  induction hn with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (avg_le_avg_succ hp0 hp1 _ hf)

/-- Last-trial form of the recursion. -/
theorem avg_succ_last (p : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    avg p (n + 1) f = avg p n (fun k => p * f (k + 1) + (1 - p) * f k) := by
  rw [avg_add', avg_mul_left', avg_mul_left']
  rfl

/-- **Monotonicity in the success probability** (for non-decreasing `f`). -/
theorem avg_mono_p {p p' : ℝ} (hp0 : 0 ≤ p) (hpp : p ≤ p') (hp1 : p' ≤ 1) :
    ∀ (n : ℕ) (f : ℕ → ℝ), Monotone f → avg p n f ≤ avg p' n f
  | 0, _, _ => le_rfl
  | n + 1, f, hf => by
      have hp1' : p ≤ 1 := hpp.trans hp1
      have hp0' : 0 ≤ p' := hp0.trans hpp
      rw [avg_succ_last, avg_succ_last]
      have hmono' : Monotone fun k => p' * f (k + 1) + (1 - p') * f k := by
        intro a b hab
        have h1 := hf (Nat.succ_le_succ hab)
        have h2 := hf hab
        nlinarith [mul_le_mul_of_nonneg_left h1 hp0', mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hp1)]
      calc avg p n (fun k => p * f (k + 1) + (1 - p) * f k)
          ≤ avg p n (fun k => p' * f (k + 1) + (1 - p') * f k) := by
            refine avg_mono_fn hp0 hp1' n _ _ fun k => ?_
            have h := hf (Nat.le_succ k)
            nlinarith [mul_le_mul_of_nonneg_left (sub_nonneg.mpr h) (sub_nonneg.mpr hpp)]
        _ ≤ avg p' n (fun k => p' * f (k + 1) + (1 - p') * f k) :=
            avg_mono_p hp0 hpp hp1 n _ hmono'

end avgLemmas

/-! ### 2. Closed form of the point masses -/

/-- `Pr[Bin(n, p) = j]`. -/
noncomputable def pmfR (p : ℝ) (n j : ℕ) : ℝ := (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)

theorem pmfR_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n j : ℕ) : 0 ≤ pmfR p n j := by
  unfold pmfR
  have : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

theorem avg_ind_eq_pmfR (p : ℝ) :
    ∀ (n j : ℕ), avg p n (fun k => if k = j then (1 : ℝ) else 0) = pmfR p n j
  | 0, j => by cases j <;> simp [avg, pmfR]
  | n + 1, 0 => by
      have hz : (fun k : ℕ => if k + 1 = 0 then (1 : ℝ) else 0) = fun _ => 0 := by
        funext k; simp
      simp only [avg]
      rw [hz, avg_const', mul_zero, zero_add, avg_ind_eq_pmfR p n 0]
      simp only [pmfR, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
      ring
  | n + 1, j + 1 => by
      simp only [avg, Nat.add_right_cancel_iff]
      rw [avg_ind_eq_pmfR p n j, avg_ind_eq_pmfR p n (j + 1)]
      simp only [pmfR, Nat.choose_succ_succ', Nat.cast_add]
      rcases lt_or_ge j n with h | h
      · have e1 : n - j = (n - (j + 1)) + 1 := by omega
        have e2 : n + 1 - (j + 1) = (n - (j + 1)) + 1 := by omega
        rw [e1, e2]
        ring
      · have e1 : n - j = 0 := by omega
        have e2 : n + 1 - (j + 1) = 0 := by omega
        have e3 : n.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have e4 : n - (j + 1) = 0 := by omega
        rw [e1, e2, e3, e4]
        simp only [Nat.cast_zero, pow_zero]
        ring

/-! ### 3. Rounding helper and the `(1 - 1/inst)^(2^k)` ladder at scale `2^320` -/

/-- Ceiling division (`PairDP.dcl` / `BgsOccupancy.divCeil`). -/
def dcl (a b : ℕ) : ℕ := (a + b - 1) / b

theorem le_dcl_mul (a b : ℕ) (hb : 0 < b) : a ≤ dcl a b * b := by
  unfold dcl
  have h := Nat.lt_div_mul_add (a := a + b - 1) hb
  generalize (a + b - 1) / b * b = y at h ⊢
  omega

theorem div_le_dcl (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ (dcl a b : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast le_dcl_mul a b hb

/-- `(a / b) / S ≤ ⌈a / b⌉ / S`. -/
theorem div_div_le_dcl (a b : ℕ) (hb : 0 < b) (S : ℝ) (hS : 0 < S) :
    (a : ℝ) / b / S ≤ (dcl a b : ℝ) / S :=
  div_le_div_of_nonneg_right (div_le_dcl a b hb) hS.le

/-- Scale of the pmf literals. -/
def S320 : ℕ := 2 ^ 320

theorem S320_pos : (0 : ℝ) < (S320 : ℝ) := by unfold S320; positivity

/-- Upper-rounded `(1 - 1/inst)^(2^k)` at scale `2^320` (Fable T1's `yPow`). -/
def yPow320 (inst : ℕ) : ℕ → ℕ
  | 0 => dcl ((inst - 1) * S320) inst
  | k + 1 => dcl (yPow320 inst k ^ 2) S320

theorem one_sub_inv_nonneg {inst : ℕ} (hinst : 1 ≤ inst) : 0 ≤ 1 - 1 / (inst : ℝ) := by
  have : (1 : ℝ) ≤ inst := by exact_mod_cast hinst
  rw [sub_nonneg, div_le_one (by linarith)]
  exact this

theorem cast_inst_sub_one {inst : ℕ} (hinst : 1 ≤ inst) : ((inst - 1 : ℕ) : ℝ) = (inst : ℝ) - 1 := by
  rw [Nat.cast_sub hinst, Nat.cast_one]

theorem yPow320_spec {inst : ℕ} (hinst : 1 ≤ inst) :
    ∀ k, (1 - 1 / (inst : ℝ)) ^ (2 ^ k) ≤ (yPow320 inst k : ℝ) / S320
  | 0 => by
      have hi : (0 : ℝ) < inst := by exact_mod_cast hinst
      have h := div_div_le_dcl ((inst - 1) * S320) inst hinst (S320 : ℝ) S320_pos
      simp only [yPow320, pow_zero, pow_one]
      refine le_trans (le_of_eq ?_) h
      have hS0 : (S320 : ℝ) ≠ 0 := S320_pos.ne'
      have hi0 : (inst : ℝ) ≠ 0 := hi.ne'
      rw [Nat.cast_mul, cast_inst_sub_one hinst]
      field_simp
      try ring
  | k + 1 => by
      have ih := yPow320_spec hinst k
      have h0 : 0 ≤ (1 - 1 / (inst : ℝ)) ^ (2 ^ k) := pow_nonneg (one_sub_inv_nonneg hinst) _
      have h2 := div_div_le_dcl (yPow320 inst k ^ 2) S320 (by unfold S320; positivity) (S320 : ℝ) S320_pos
      calc (1 - 1 / (inst : ℝ)) ^ (2 ^ (k + 1)) = ((1 - 1 / (inst : ℝ)) ^ (2 ^ k)) ^ 2 := by
            rw [← pow_mul, pow_succ]
        _ ≤ ((yPow320 inst k : ℝ) / S320) ^ 2 := pow_le_pow_left₀ h0 ih 2
        _ = ((yPow320 inst k ^ 2 : ℕ) : ℝ) / S320 / S320 := by push_cast; ring
        _ ≤ (yPow320 inst (k + 1) : ℝ) / S320 := h2

/-- Product of two scaled upper bounds. -/
theorem mul_le_dcl_scaled {A B : ℝ} {ya yb : ℕ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : A ≤ (ya : ℝ) / S320) (hB : B ≤ (yb : ℝ) / S320) :
    A * B ≤ (dcl (ya * yb) S320 : ℝ) / S320 := by
  have h2 := div_div_le_dcl (ya * yb) S320 (by unfold S320; positivity) (S320 : ℝ) S320_pos
  calc A * B ≤ ((ya : ℝ) / S320) * ((yb : ℝ) / S320) := mul_le_mul hA hB hB0 (hA0.trans hA)
    _ = ((ya * yb : ℕ) : ℝ) / S320 / S320 := by push_cast; ring
    _ ≤ _ := h2

/-! ### 4. Pmf dominance for an arbitrary load -/

/-- `⌈y · n^q / (q! (inst-1)^q)⌉`: `2^320`-scaled bound of `Pr[Bin(n, 1/inst) = q]` given
`(1 - 1/inst)^n ≤ y / 2^320`. -/
def pmfUbN (inst n y q : ℕ) : ℕ := dcl (y * n ^ q) (q.factorial * (inst - 1) ^ q)

/-- The key identity `p^q (1-p)^(n-q) (inst-1)^q = (1-p)^n` for `p = 1/inst`, `q ≤ n`. -/
theorem pow_pmf_identity {inst : ℕ} (hinst : 1 ≤ inst) {n q : ℕ} (hq : q ≤ n) :
    (1 / (inst : ℝ)) ^ q * (1 - 1 / (inst : ℝ)) ^ (n - q) * ((inst : ℝ) - 1) ^ q =
      (1 - 1 / (inst : ℝ)) ^ n := by
  have hi : (inst : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have e : 1 / (inst : ℝ) * ((inst : ℝ) - 1) = 1 - 1 / (inst : ℝ) := by
    field_simp
    try ring
  calc (1 / (inst : ℝ)) ^ q * (1 - 1 / (inst : ℝ)) ^ (n - q) * ((inst : ℝ) - 1) ^ q
      = (1 / (inst : ℝ) * ((inst : ℝ) - 1)) ^ q * (1 - 1 / (inst : ℝ)) ^ (n - q) := by
        rw [mul_pow]; ring
    _ = (1 - 1 / (inst : ℝ)) ^ q * (1 - 1 / (inst : ℝ)) ^ (n - q) := by rw [e]
    _ = (1 - 1 / (inst : ℝ)) ^ n := by rw [← pow_add, Nat.add_sub_cancel' hq]

/-- **Pmf dominance at scale `2^320`, any `inst ≥ 2`, any load `n`.** -/
theorem pmfR_le_pmfUbN {inst n y : ℕ} (hinst : 2 ≤ inst)
    (hy : (1 - 1 / (inst : ℝ)) ^ n ≤ (y : ℝ) / S320) (q : ℕ) :
    pmfR (1 / (inst : ℝ)) n q ≤ (pmfUbN inst n y q : ℝ) / S320 := by
  have hinst1 : 1 ≤ inst := by omega
  have hS := S320_pos
  have hpos : (0 : ℝ) < ((inst - 1 : ℕ) : ℝ) := by
    have : 1 ≤ inst - 1 := by omega
    exact_mod_cast this
  have hden : 0 < q.factorial * (inst - 1) ^ q :=
    Nat.mul_pos (Nat.factorial_pos q) (pow_pos (by omega) q)
  have hc0 : ((inst - 1 : ℕ) : ℝ) ≠ 0 := hpos.ne'
  have hS0 : (S320 : ℝ) ≠ 0 := hS.ne'
  have hrhs : 0 ≤ (pmfUbN inst n y q : ℝ) / S320 := by positivity
  rcases le_or_gt q n with hq | hq
  · have hid := pow_pmf_identity hinst1 hq
    rw [← cast_inst_sub_one hinst1] at hid
    have hpm : pmfR (1 / (inst : ℝ)) n q =
        (n.choose q : ℝ) * (1 - 1 / (inst : ℝ)) ^ n / ((inst - 1 : ℕ) : ℝ) ^ q := by
      unfold pmfR
      rw [← hid]
      field_simp
      try ring
    have hch : (n.choose q : ℝ) ≤ (n : ℝ) ^ q / q.factorial := Nat.choose_le_pow_div q n
    have h0 : 0 ≤ (1 - 1 / (inst : ℝ)) ^ n := pow_nonneg (one_sub_inv_nonneg hinst1) _
    have hyS : 0 ≤ (y : ℝ) / S320 := by positivity
    calc pmfR (1 / (inst : ℝ)) n q
        = (n.choose q : ℝ) * (1 - 1 / (inst : ℝ)) ^ n / ((inst - 1 : ℕ) : ℝ) ^ q := hpm
      _ ≤ ((n : ℝ) ^ q / q.factorial) * ((y : ℝ) / S320) / ((inst - 1 : ℕ) : ℝ) ^ q := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul hch hy h0 (by positivity)
      _ = ((y * n ^ q : ℕ) : ℝ) / ((q.factorial * (inst - 1) ^ q : ℕ) : ℝ) / S320 := by
          push_cast
          field_simp
          try ring
      _ ≤ (pmfUbN inst n y q : ℝ) / S320 := div_div_le_dcl _ _ hden _ hS
  · have h0 : n.choose q = 0 := Nat.choose_eq_zero_of_lt hq
    simp only [pmfR, h0, Nat.cast_zero, zero_mul]
    exact hrhs

/-- Fable T1's base-load pmf literal recipe (`pmfUb inst q`), here as `pmfUbN` at `n = 2^40`. -/
def pmfUb320 (inst q : ℕ) : ℕ := pmfUbN inst (2 ^ 40) (yPow320 inst 40) q

/-- **`binomPmf_inst_le_320`**: `Pr[Bin(2^40, 1/inst) = q] ≤ pmfUb320 inst q / 2^320`, every `q`, every `inst ≥ 2`
(generalises `BgsOccupancy.binomPmf_2pow40_le`, which is `2^-37` at scale `2^160`). -/
theorem binomPmf_inst_le_320 {inst : ℕ} (hinst : 2 ≤ inst) (q : ℕ) :
    pmfR (1 / (inst : ℝ)) (2 ^ 40) q ≤ (pmfUb320 inst q : ℝ) / S320 :=
  pmfR_le_pmfUbN hinst (yPow320_spec (by omega) 40) q

/-- Upper-rounded `(1 - 1/inst)^(2^40 + 2^e)` at scale `2^320`. -/
def yConv320 (inst e : ℕ) : ℕ := dcl (yPow320 inst 40 * yPow320 inst e) S320

theorem yConv320_spec {inst : ℕ} (hinst : 1 ≤ inst) (e : ℕ) :
    (1 - 1 / (inst : ℝ)) ^ (2 ^ 40 + 2 ^ e) ≤ (yConv320 inst e : ℝ) / S320 := by
  rw [pow_add]
  exact mul_le_dcl_scaled (pow_nonneg (one_sub_inv_nonneg hinst) _)
    (pow_nonneg (one_sub_inv_nonneg hinst) _) (yPow320_spec hinst 40) (yPow320_spec hinst e)

/-- r97 convolved-load pmf literal: `Bin(2^40, 1/inst) ⊛ Bin(2^e, 1/inst) = Bin(2^40 + 2^e, 1/inst)`. -/
def pmfConvUb320 (inst e q : ℕ) : ℕ := pmfUbN inst (2 ^ 40 + 2 ^ e) (yConv320 inst e) q

/-- **`pmfConvUb320` dominance**: `Pr[Bin(2^40 + 2^e, 1/inst) = q] ≤ pmfConvUb320 inst e q / 2^320`. -/
theorem pmfConvUb320_le {inst : ℕ} (hinst : 2 ≤ inst) (e q : ℕ) :
    pmfR (1 / (inst : ℝ)) (2 ^ 40 + 2 ^ e) q ≤ (pmfConvUb320 inst e q : ℝ) / S320 :=
  pmfR_le_pmfUbN hinst (yConv320_spec (by omega) e) q

/-! ### 5. Tail -/

theorem avg_tail_le_choose {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (n t : ℕ), avg p n (fun q => if t ≤ q then (1 : ℝ) else 0) ≤ (n.choose t : ℝ) * p ^ t
  | 0, t => by cases t <;> simp [avg]
  | n + 1, 0 => by simp [avg_const']
  | n + 1, t + 1 => by
      have hA := avg_tail_le_choose hp0 hp1 n t
      have hB := avg_tail_le_choose hp0 hp1 n (t + 1)
      simp only [avg, Nat.add_le_add_iff_right]
      have hC2 : 0 ≤ (n.choose (t + 1) : ℝ) * p ^ (t + 1) := by positivity
      have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      calc p * avg p n (fun q => if t ≤ q then (1 : ℝ) else 0) +
            (1 - p) * avg p n (fun q => if t + 1 ≤ q then (1 : ℝ) else 0)
          ≤ p * ((n.choose t : ℝ) * p ^ t) + (1 - p) * ((n.choose (t + 1) : ℝ) * p ^ (t + 1)) :=
            add_le_add (mul_le_mul_of_nonneg_left hA hp0) (mul_le_mul_of_nonneg_left hB h1p)
        _ ≤ p * ((n.choose t : ℝ) * p ^ t) + (n.choose (t + 1) : ℝ) * p ^ (t + 1) := by
            nlinarith [mul_nonneg hp0 hC2]
        _ = ((n + 1).choose (t + 1) : ℝ) * p ^ (t + 1) := by
            rw [Nat.choose_succ_succ', Nat.cast_add]; ring

/-- `⌈2^320 n^t / (t! inst^t)⌉`: `2^320`-scaled bound of `Pr[Bin(n, 1/inst) ≥ t]`. -/
def tailUbN (inst n t : ℕ) : ℕ := dcl (S320 * n ^ t) (t.factorial * inst ^ t)

theorem avg_tail_le_tailUbN {inst : ℕ} (hinst : 1 ≤ inst) (n t : ℕ) :
    avg (1 / (inst : ℝ)) n (fun q => if t ≤ q then (1 : ℝ) else 0) ≤ (tailUbN inst n t : ℝ) / S320 := by
  have hi : (0 : ℝ) < inst := by exact_mod_cast hinst
  have hp1 : 1 / (inst : ℝ) ≤ 1 := by rw [div_le_one hi]; exact_mod_cast hinst
  have h := avg_tail_le_choose (by positivity) hp1 n t
  have hch : (n.choose t : ℝ) ≤ (n : ℝ) ^ t / t.factorial := Nat.choose_le_pow_div t n
  have hden : 0 < t.factorial * inst ^ t := Nat.mul_pos (Nat.factorial_pos t) (pow_pos (by omega) t)
  have hi0 : (inst : ℝ) ≠ 0 := hi.ne'
  calc avg (1 / (inst : ℝ)) n (fun q => if t ≤ q then (1 : ℝ) else 0)
      ≤ (n.choose t : ℝ) * (1 / (inst : ℝ)) ^ t := h
    _ ≤ (n : ℝ) ^ t / t.factorial * (1 / (inst : ℝ)) ^ t :=
        mul_le_mul_of_nonneg_right hch (by positivity)
    _ = ((S320 * n ^ t : ℕ) : ℝ) / ((t.factorial * inst ^ t : ℕ) : ℝ) / S320 := by
        have hS : (S320 : ℝ) ≠ 0 := S320_pos.ne'
        push_cast
        rw [one_div_pow]
        field_simp
        try ring
    _ ≤ (tailUbN inst n t : ℝ) / S320 := div_div_le_dcl _ _ hden _ S320_pos

/-! ### 6. Block indicators and the grid bridge -/

/-- Indicator of `[q0, q0 + k)`. -/
noncomputable def blkI (k q0 q : ℕ) : ℝ := if q0 ≤ q ∧ q < q0 + k then 1 else 0

/-- `Σ_{i<k} wt (q + i)` (Fable T1's `sumPmf` with the weight as a parameter). -/
def bsum (wt : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, q => wt q + bsum wt k (q + 1)

theorem blkI_nonneg (k q0 q : ℕ) : 0 ≤ blkI k q0 q := by unfold blkI; split_ifs <;> norm_num

theorem blkI_succ (k q0 q : ℕ) :
    blkI (k + 1) q0 q = (if q = q0 then (1 : ℝ) else 0) + blkI k (q0 + 1) q := by
  unfold blkI
  split_ifs <;> first | (exfalso; omega) | norm_num

theorem avg_blkI_le {p : ℝ} {n : ℕ} {wt : ℕ → ℕ} {S : ℝ} (hS : 0 < S)
    (hwt : ∀ j, pmfR p n j ≤ (wt j : ℝ) / S) :
    ∀ k q0, avg p n (blkI k q0) ≤ (bsum wt k q0 : ℝ) / S
  | 0, q0 => by
      have h0 : blkI 0 q0 = fun _ => 0 := by
        funext q; unfold blkI; split_ifs <;> first | (exfalso; omega) | rfl
      rw [h0, avg_const']
      simp [bsum]
  | k + 1, q0 => by
      have hf : blkI (k + 1) q0 = fun q => (if q = q0 then (1 : ℝ) else 0) + blkI k (q0 + 1) q :=
        funext (blkI_succ k q0)
      rw [hf, avg_add', avg_ind_eq_pmfR]
      have ih := avg_blkI_le hS hwt k (q0 + 1)
      simp only [bsum, Nat.cast_add, add_div]
      exact add_le_add (hwt q0) ih

/-- Ascending-grid check (`Bool`, so `decide` proves it for a literal grid). -/
def ascB : ℕ → List ℕ → Bool
  | _, [] => true
  | prev, g :: t => decide (prev < g) && ascB g t

/-- Last point of a grid (or `prev` for the empty grid). -/
def endOf : ℕ → List ℕ → ℕ
  | prev, [] => prev
  | _, g :: t => endOf g t

/-- Indicator of `q > e` (a named function, so that rewriting `e` never changes a `Decidable` instance). -/
noncomputable def tailI (e q : ℕ) : ℝ := if e < q then 1 else 0

theorem tailI_nonneg (e q : ℕ) : 0 ≤ tailI e q := by unfold tailI; split_ifs <;> norm_num

/-- Block-charged step function: on `(prev, g]` it is `ub g`. -/
noncomputable def gridF (ub : ℕ → ℝ) : ℕ → List ℕ → ℕ → ℝ
  | _, [], _ => 0
  | prev, g :: t, q => ub g * blkI (g - prev) (prev + 1) q + gridF ub g t q

theorem gridF_nonneg {ub : ℕ → ℝ} (hub : ∀ g, 0 ≤ ub g) :
    ∀ (L : List ℕ) (prev q : ℕ), 0 ≤ gridF ub prev L q
  | [], _, _ => le_rfl
  | g :: t, prev, q => by
      simp only [gridF]
      exact add_nonneg (mul_nonneg (hub g) (blkI_nonneg _ _ _)) (gridF_nonneg hub t g q)

/-- Pointwise block charging: `P q ≤ gridF ub prev L q + 1_{q > endOf prev L}` for `q > prev`. -/
theorem le_gridF {P ub : ℕ → ℝ} (hPm : Monotone P) (hP1 : ∀ q, P q ≤ 1) (hub : ∀ g, 0 ≤ ub g) :
    ∀ (L : List ℕ) (prev : ℕ), ascB prev L = true → (∀ g ∈ L, P g ≤ ub g) →
      ∀ q, prev < q → P q ≤ gridF ub prev L q + tailI (endOf prev L) q
  | [], prev, _, _, q, hq => by simp [gridF, endOf, tailI, hq, hP1 q]
  | g :: t, prev, hasc, hPub, q, hq => by
      simp only [ascB, Bool.and_eq_true, decide_eq_true_eq] at hasc
      obtain ⟨hpg, hasc'⟩ := hasc
      have hrest : ∀ g' ∈ t, P g' ≤ ub g' := fun g' hg' => hPub g' (List.mem_cons.mpr (Or.inr hg'))
      have htail0 := tailI_nonneg (endOf g t) q
      simp only [gridF, endOf]
      rcases le_or_gt q g with hqg | hqg
      · have hb : blkI (g - prev) (prev + 1) q = 1 := by
          unfold blkI; rw [if_pos (by omega)]
        rw [hb]
        have h1 : P q ≤ ub g := (hPm hqg).trans (hPub g (by simp))
        have h2 := gridF_nonneg hub t g q
        linarith
      · have ih := le_gridF hPm hP1 hub t g hasc' hrest q hqg
        have h3 : 0 ≤ ub g * blkI (g - prev) (prev + 1) q := mul_nonneg (hub g) (blkI_nonneg _ _ _)
        linarith

/-- The real block sum `Σ_blocks (bsum wt / S) · ub g`. -/
noncomputable def gridR (wt : ℕ → ℕ) (ub : ℕ → ℝ) (S : ℝ) : ℕ → List ℕ → ℝ
  | _, [] => 0
  | prev, g :: t => ub g * ((bsum wt (g - prev) (prev + 1) : ℝ) / S) + gridR wt ub S g t

theorem avg_gridF_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} {wt : ℕ → ℕ} {S : ℝ} (hS : 0 < S)
    (hwt : ∀ j, pmfR p n j ≤ (wt j : ℝ) / S) {ub : ℕ → ℝ} (hub : ∀ g, 0 ≤ ub g) :
    ∀ (L : List ℕ) (prev : ℕ), avg p n (gridF ub prev L) ≤ gridR wt ub S prev L
  | [], prev => by
      have h0 : gridF ub prev [] = fun _ => 0 := by funext q; rfl
      rw [h0, avg_const']; exact le_rfl
  | g :: t, prev => by
      have h0 : gridF ub prev (g :: t) =
          fun q => ub g * blkI (g - prev) (prev + 1) q + gridF ub g t q := by funext q; rfl
      rw [h0, avg_add', avg_mul_left']
      simp only [gridR]
      exact add_le_add (mul_le_mul_of_nonneg_left (avg_blkI_le hS hwt _ _) (hub g))
        (avg_gridF_le hp0 hp1 hS hwt hub t g)

/-! ### 7. The integer certificate form (`gridSumW`, the shape of Fable T1's `gridSum`) -/

/-- `Σ_blocks bsum wt · pn g · 2^((u+48)(QM-g))` (numerator over `2^320 · pairDen T QM`).  `pn g` is the
pair-chain numerator at grid load `g` (a literal table, equal to `pairNum T g` on the grid). -/
def gridSumW (wt pn : ℕ → ℕ) (T : TK) (QM : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | prev, g :: t =>
      bsum wt (g - prev) (prev + 1) * pn g * 2 ^ ((T.u + 48) * (QM - g)) + gridSumW wt pn T QM g t

theorem pairDen_pos (T : TK) (q : ℕ) : 0 < pairDen T q := by
  unfold pairDen; positivity

/-- `pairDen T g · 2^((u+48)(QM-g)) = pairDen T QM` for `g ≤ QM`. -/
theorem pairDen_scale (T : TK) {g QM : ℕ} (h : g ≤ QM) :
    pairDen T g * 2 ^ ((T.u + 48) * (QM - g)) = pairDen T QM := by
  obtain ⟨d, rfl⟩ : ∃ d, QM = g + d := ⟨QM - g, by omega⟩
  rw [Nat.add_sub_cancel_left]
  unfold pairDen
  have h64 : ∀ m : ℕ, (64 : ℕ) ^ m = 2 ^ (6 * m) := fun m => by rw [pow_mul]; norm_num
  rw [h64, h64]
  ring

theorem gridR_eq {wt pn : ℕ → ℕ} {T : TK} {QM : ℕ} :
    ∀ (L : List ℕ) (prev : ℕ), (∀ g ∈ L, g ≤ QM) →
      gridR wt (fun g => (pn g : ℝ) / pairDen T g) (S320 : ℝ) prev L =
        (gridSumW wt pn T QM prev L : ℝ) / ((S320 : ℝ) * pairDen T QM)
  | [], _, _ => by simp [gridR, gridSumW]
  | g :: t, prev, hle => by
      have ih := gridR_eq (wt := wt) (pn := pn) (T := T) t g fun g' hg' => hle g' (List.mem_cons.mpr (Or.inr hg'))
      simp only [gridR, gridSumW, ih, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hsc := pairDen_scale T (hle g (by simp))
      have hpd : (pairDen T g : ℝ) ≠ 0 := by exact_mod_cast (pairDen_pos T g).ne'
      have hS : (S320 : ℝ) ≠ 0 := S320_pos.ne'
      rw [← hsc, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp
      try ring

private theorem avg_le_gridR_tail {inst n : ℕ} (hinst : 2 ≤ inst)
    (wt : ℕ → ℕ) (tw : ℕ)
    (L : List ℕ) (QM : ℕ) (hasc : ascB 0 L = true) (hend : endOf 0 L = QM)
    (hwt : ∀ j, pmfR (1 / (inst : ℝ)) n j ≤ (wt j : ℝ) / S320)
    (htail : avg (1 / (inst : ℝ)) n (fun q => if QM + 1 ≤ q then (1 : ℝ) else 0) ≤ (tw : ℝ) / S320)
    (P : ℕ → ℝ) (hP0 : P 0 = 0) (hP1 : ∀ q, P q ≤ 1) (hPm : Monotone P)
    (ub : ℕ → ℝ) (hub : ∀ g, 0 ≤ ub g) (hPub : ∀ g ∈ L, P g ≤ ub g) :
    avg (1 / (inst : ℝ)) n P ≤ gridR wt ub (S320 : ℝ) 0 L + (tw : ℝ) / S320 := by
  have hi : (0 : ℝ) < inst := by exact_mod_cast (show 0 < inst by omega)
  have hp0 : (0 : ℝ) ≤ 1 / (inst : ℝ) := by positivity
  have hp1 : 1 / (inst : ℝ) ≤ 1 := by
    rw [div_le_one hi]; exact_mod_cast (show 1 ≤ inst by omega)
  have hpt : ∀ q, P q ≤ gridF ub 0 L q + (if QM + 1 ≤ q then (1 : ℝ) else 0) := by
    intro q
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · rw [hP0]
      have := gridF_nonneg hub L 0 0
      have h2 : (0 : ℝ) ≤ if QM + 1 ≤ 0 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      linarith
    · have h := le_gridF hPm hP1 hub L 0 hasc hPub q hq
      rw [hend] at h
      have hiff : tailI QM q = if QM + 1 ≤ q then (1 : ℝ) else 0 := by
        unfold tailI
        split_ifs <;> first | rfl | (exfalso; omega)
      rwa [hiff] at h
  calc avg (1 / (inst : ℝ)) n P
      ≤ avg (1 / (inst : ℝ)) n (fun q => gridF ub 0 L q + (if QM + 1 ≤ q then (1 : ℝ) else 0)) :=
        avg_mono_fn hp0 hp1 n _ _ hpt
    _ = avg (1 / (inst : ℝ)) n (gridF ub 0 L) +
          avg (1 / (inst : ℝ)) n (fun q => if QM + 1 ≤ q then (1 : ℝ) else 0) := avg_add' _ _ _ _
    _ ≤ gridR wt ub (S320 : ℝ) 0 L + (tw : ℝ) / S320 :=
        add_le_add (avg_gridF_le hp0 hp1 S320_pos hwt hub L 0) htail

/-- Convert load-dependent denominators to a common denominator for the original pair evaluator. -/
theorem avg_le_gridCert (T : TK) {inst n : ℕ} (hinst : 2 ≤ inst) (wt pn : ℕ → ℕ) (tw : ℕ)
    (L : List ℕ) (QM : ℕ) (hasc : ascB 0 L = true) (hend : endOf 0 L = QM)
    (hLle : ∀ g ∈ L, g ≤ QM)
    (hwt : ∀ j, pmfR (1 / (inst : ℝ)) n j ≤ (wt j : ℝ) / S320)
    (htail : avg (1 / (inst : ℝ)) n (fun q => if QM + 1 ≤ q then (1 : ℝ) else 0) ≤ (tw : ℝ) / S320)
    (P : ℕ → ℝ) (hP0 : P 0 = 0) (hP1 : ∀ q, P q ≤ 1) (hPm : Monotone P)
    (hPub : ∀ g ∈ L, P g ≤ (pn g : ℝ) / pairDen T g) :
    avg (1 / (inst : ℝ)) n P ≤
      ((gridSumW wt pn T QM 0 L : ℝ) + (tw : ℝ) * pairDen T QM) / ((S320 : ℝ) * pairDen T QM) := by
  have hpd : (0 : ℝ) < pairDen T QM := by exact_mod_cast pairDen_pos T QM
  have h := avg_le_gridR_tail hinst wt tw L QM hasc hend hwt htail P hP0 hP1 hPm
    (fun g => (pn g : ℝ) / pairDen T g) (fun _ => by positivity) hPub
  rw [gridR_eq L 0 hLle] at h
  rwa [add_div, mul_div_mul_right _ _ hpd.ne']

/-- Block-weighted numerator for a table at a common fixed-point scale. -/
def fixedGridSum (wt pn : ℕ → ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | prev, g :: rest => bsum wt (g - prev) (prev + 1) * pn g + fixedGridSum wt pn g rest

private theorem gridR_eq_fixed {wt pn : ℕ → ℕ} (D : ℕ) :
    ∀ (L : List ℕ) (prev : ℕ),
      gridR wt (fun g => (pn g : ℝ) / D) (S320 : ℝ) prev L =
        (fixedGridSum wt pn prev L : ℝ) / ((S320 : ℝ) * D)
  | [], _ => by simp [gridR, fixedGridSum]
  | g :: rest, prev => by
    simp only [gridR, fixedGridSum, gridR_eq_fixed D rest g, Nat.cast_add, Nat.cast_mul,
      add_div, div_mul_div_comm]
    rw [mul_comm (D : ℝ), mul_comm (pn g : ℝ)]

/-- Average the pair-coverage bounds over an ascending load grid at a common scale. -/
theorem avg_le_fixedGridCert {inst n D : ℕ} (hinst : 2 ≤ inst) (hD : 0 < D)
    (wt pn : ℕ → ℕ) (tw : ℕ)
    (L : List ℕ) (QM : ℕ) (hasc : ascB 0 L = true) (hend : endOf 0 L = QM)
    (hwt : ∀ j, pmfR (1 / (inst : ℝ)) n j ≤ (wt j : ℝ) / S320)
    (htail : avg (1 / (inst : ℝ)) n (fun q => if QM + 1 ≤ q then (1 : ℝ) else 0) ≤ (tw : ℝ) / S320)
    (P : ℕ → ℝ) (hP0 : P 0 = 0) (hP1 : ∀ q, P q ≤ 1) (hPm : Monotone P)
    (hPub : ∀ g ∈ L, P g ≤ (pn g : ℝ) / D) :
    avg (1 / (inst : ℝ)) n P ≤
      ((fixedGridSum wt pn 0 L + tw * D : ℕ) : ℝ) / ((S320 : ℝ) * D) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have h := avg_le_gridR_tail hinst wt tw L QM hasc hend hwt htail P hP0 hP1 hPm
    (fun g => (pn g : ℝ) / D) (fun _ => by positivity) hPub
  rw [gridR_eq_fixed D L 0] at h
  rwa [Nat.cast_add, Nat.cast_mul, add_div, mul_div_mul_right _ _ hD'.ne']

private theorem crossMul_le_rho {D val inst rn rd mu : ℕ} (hD : 0 < D) (hrd : 0 < rd)
    (hcert : val * rd ≤ rn * inst * mu ^ 2 * D) :
    (val : ℝ) / ((S320 : ℝ) * D) ≤ ((rn : ℝ) / rd) * inst * ((mu : ℝ) / 2 ^ 160) ^ 2 := by
  have hS : (S320 : ℝ) = 2 ^ 160 * 2 ^ 160 := by unfold S320; push_cast; rw [← pow_add]
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hrd' : (0 : ℝ) < rd := by exact_mod_cast hrd
  have hc : (val : ℝ) * rd ≤ (rn : ℝ) * inst * (mu : ℝ) ^ 2 * D := by exact_mod_cast hcert
  rw [hS, div_le_iff₀ (by positivity)]
  have e : ((rn : ℝ) / rd) * inst * ((mu : ℝ) / 2 ^ 160) ^ 2 * (2 ^ 160 * 2 ^ 160 * D) =
      ((rn : ℝ) * inst * (mu : ℝ) ^ 2 * D) / rd := by
    field_simp
    try ring
  rwa [e, le_div_iff₀ hrd']

/-- Convert the cross-multiplied certificate to `ρ · inst · (μ̂ / 2^160)²`. -/
theorem gridCert_le_rho (T : TK) {inst : ℕ} (wt pn : ℕ → ℕ) (tw : ℕ) (L : List ℕ) (QM : ℕ)
    {rn rd mu : ℕ} (hrd : 0 < rd)
    (hcert : (gridSumW wt pn T QM 0 L + tw * pairDen T QM) * rd ≤ rn * inst * mu ^ 2 * pairDen T QM) :
    ((gridSumW wt pn T QM 0 L : ℝ) + (tw : ℝ) * pairDen T QM) / ((S320 : ℝ) * pairDen T QM) ≤
      ((rn : ℝ) / rd) * inst * ((mu : ℝ) / 2 ^ 160) ^ 2 := by
  simpa only [Nat.cast_add, Nat.cast_mul] using crossMul_le_rho (pairDen_pos T QM) hrd hcert

/-- Convert the fixed-point grid certificate and transport it to any smaller load
    and larger instance count. -/
theorem rho_of_fixedGridCert {inst n₀ D rn rd mu : ℕ} (hinst : 2 ≤ inst)
    (hD : 0 < D) (hrd : 0 < rd) (wt pn : ℕ → ℕ) (tw : ℕ)
    (L : List ℕ) (QM : ℕ) (hasc : ascB 0 L = true) (hend : endOf 0 L = QM)
    (hwt : ∀ j, pmfR (1 / (inst : ℝ)) n₀ j ≤ (wt j : ℝ) / S320)
    (htail : avg (1 / (inst : ℝ)) n₀ (fun q => if QM + 1 ≤ q then (1 : ℝ) else 0) ≤ (tw : ℝ) / S320)
    (hcert : (fixedGridSum wt pn 0 L + tw * D) * rd ≤ rn * inst * mu ^ 2 * D)
    (P : ℕ → ℝ) (hP0 : P 0 = 0) (hP1 : ∀ q, P q ≤ 1) (hPm : Monotone P)
    (hPub : ∀ g ∈ L, P g ≤ (pn g : ℝ) / D) {m n : ℕ} (hm : inst ≤ m) (hn : n ≤ n₀) :
    (1 / (m : ℝ)) * avg (1 / (m : ℝ)) n P ≤ ((rn : ℝ) / rd) * ((mu : ℝ) / 2 ^ 160) ^ 2 := by
  have hi : (0 : ℝ) < inst := by exact_mod_cast (show 0 < inst by omega)
  have hm' : (inst : ℝ) ≤ m := by exact_mod_cast hm
  have hp := one_div_le_one_div_of_le hi hm'
  have hpInst : 1 / (inst : ℝ) ≤ 1 := by
    rw [div_le_one hi]; exact_mod_cast (show 1 ≤ inst by omega)
  have hPnn : ∀ q, 0 ≤ P q := fun q => hP0 ▸ hPm (Nat.zero_le q)
  have havg : avg (1 / (m : ℝ)) n P ≤ avg (1 / (inst : ℝ)) n₀ P :=
    (avg_mono_p (by positivity) hp hpInst n P hPm).trans (avg_mono_n (by positivity) hpInst hPm hn)
  have hgrid := avg_le_fixedGridCert hinst hD wt pn tw L QM hasc hend hwt htail P hP0 hP1 hPm hPub
  have hcert' := crossMul_le_rho hD hrd hcert
  calc
    (1 / (m : ℝ)) * avg (1 / (m : ℝ)) n P ≤ (1 / (inst : ℝ)) * avg (1 / (m : ℝ)) n P :=
      mul_le_mul_of_nonneg_right hp (avg_nonneg' (by positivity) (hp.trans hpInst) n hPnn)
    _ ≤ (1 / (inst : ℝ)) * (((rn : ℝ) / rd) * inst * ((mu : ℝ) / 2 ^ 160) ^ 2) :=
      mul_le_mul_of_nonneg_left (havg.trans (hgrid.trans hcert')) (by positivity)
    _ = _ := by field_simp

end ShrincsGolfCandidate.Ext2899.RhoB3
