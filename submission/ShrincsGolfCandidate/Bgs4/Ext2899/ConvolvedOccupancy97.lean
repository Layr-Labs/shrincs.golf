import ShrincsGolfCandidate.Bgs4.Ext2899.AdaptivePoissonDom
import ShrincsGolfCandidate.Bgs4.Ext2899.ConvOccCsCheck
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsOccupancyBase_D180
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.BigOperators.Field

/-!
# EXT-2: occupancy under the sound convolved load, 97-bit counter-mode `R` (`ConvolvedOccupancy97.lean`)

RT3 Part B (`wave_e_redteam/REDTEAM_VERDICT.md` §RT3). The coverage tape of the target's instance carries
`L = L_base + L_early`: `L_base ~ Bin(2^40, 1/inst)` honest digests and `L_early` adaptive early hits.

1. **Tail-sum lemma** (`tail_sum_le`): for a fixed base count `b`, ANY law of the early count `Y` with
   `Pr[Y ≥ k] ≤ τ_k`, and any nondecreasing `C ≥ 0`,
   `E[C(b + Y)] = C(b) + Σ_k Pr[Y ≥ k]·ΔC_{b+k} ≤ C(b) + Σ_{k ≥ 1} τ_k·C(b + k)`.
2. **Convolved evaluator** (`evalTotConv`, pure `ℕ`, `2^160` fixed point, the exact mirror of
   `wel_mf.eval_tot_conv`): `p1` (binomial pmf bound of the base load), `p2(k) = ⌈2^160·(2^31/inst)^k/k!⌉`
   (`2^31 = 2·2^127/2^97`: `(2 − p)·Q/|G| ≤ 2^31` for `Q ≤ 2^127`), `pmfConvUb160(q) = ⌈Σ_k p1(q−k)·p2(k) / 2^160⌉`,
   the `Q_MAX = 100` head against the clamped `Vec12` coverage table, and the two tails.
3. **Soundness** (`conv_occ_le`): `E_b[C(b) + Σ_{k≥1} τ_k C(b + k)] ≤ evalTotConv / 2^160` whenever
   `τ_k ≤ (2^31/inst)^k / k!` and `C q ≤ Cs q / 2^160` (`q ≤ 100`), `C ≤ 1`.
4. **Certificates** (kernel `decide`):
   * D180 (`c8_np5352`, `u = 3`, `m_cut = 10`, `inst_cov = 111669149280` after `PR = 2^-30`):
     `evalTotConv = 395198418121460` (`2^-112.6092`), and with `T_GATE = 30883669`
     `E[cov] ≤ 0.200000000u ≤` the max-form allowance (`ρ = 9/4`) `= 0.200000000971u`.
   * it34 (bonus, `inst = 109924319232`): `evalTotConv = 159902543388440` (`2^-112.8158`), `T_GATE = 2019169222409`,
     `E[cov] ≤` allowance (`ρ = 15/4`) `≤ 0.7839u`.
5. **Composition with RT3-A** (`convolved_occupancy_D180`, `…_it34`): for every base count `b`, any early-hit law
   satisfying `AdaptiveEarlyHitBound` with `Q·q ≤ 2^31/inst` (`Qq_le_design`), and any coverage function with
   `C q ≤ Cs q / 2^160` (equivalently `≤ clampedC160 fu q / 2^160`, `ConvOccCsCheck`), the base-averaged expected
   coverage is at most `evalTotConv / 2^160`, hence `E[cov] ≤ allowance`.

The `Cs` tables are the `Vec12` evaluator applied to the one-sided local `f` tables `fuD180` / `fuIt34`
(`ConvOccVec12`); plugging in EXT-4's `BgsLocalCert_D180` means proving `f[j][v] ≤ fuD180 j v / 2^160` and the
`BgsOccupancy`-style Markov reduction `exactCover q ≤ D180.Occ.clampedC160 q / 2^160`.
The gate constants `g` (acceptance room) and `covscale` (`1/(1 − 4·2^-30)` for `PR`) are those of
`wel_mf.evaluate`; this file certifies the arithmetic, not their game-level meaning.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.ConvOcc

open Finset
open ShrincsGolfCandidate.Bgs4.Ext2899.AdaptivePoissonDom (AdaptiveEarlyHitBound)

noncomputable section

/-! ## 1. Binomial expectations (real-valued copy of the green `BgsOccupancy` §1) -/

/-- Exact expectation under `Bin(n, p)`. -/
def average (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | n + 1, f => (1 - p) * average p n f + p * average p n (fun r => f (r + 1))

theorem average_congr (p : ℝ) (n : ℕ) {f g : ℕ → ℝ} (h : ∀ r, f r = g r) :
    average p n f = average p n g := by
  congr 1; exact funext h

theorem average_const (p c : ℝ) (n : ℕ) : average p n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [average, ih]; ring

theorem average_add (p : ℝ) (n : ℕ) (f g : ℕ → ℝ) :
    average p n (fun r => f r + g r) = average p n f + average p n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [average, ih]; ring

theorem average_mul (p c : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    average p n (fun r => c * f r) = c * average p n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [average, ih]; ring

theorem average_mono {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ) {f g : ℕ → ℝ} (h : ∀ r, f r ≤ g r) :
    average p n f ≤ average p n g := by
  induction n generalizing f g with
  | zero => exact h 0
  | succ n ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (ih h) (sub_nonneg.mpr hp'))
      (mul_le_mul_of_nonneg_left (ih (fun r => h (r + 1))) hp)

/-- Binomial pmf `C(n, k)·p^k·(1 − p)^(n − k)`. -/
def binomPmf (p : ℝ) (n k : ℕ) : ℝ := (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)

theorem binomPmf_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n k : ℕ) : 0 ≤ binomPmf p n k := by
  unfold binomPmf
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp k)) (pow_nonneg (sub_nonneg.mpr hp') (n - k))

theorem average_eq_sum_binom (p : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    average p n f = ∑ k ∈ range (n + 1), binomPmf p n k * f k := by
  induction n generalizing f with
  | zero => simp [average, binomPmf]
  | succ n ih =>
    rw [average, ih f, ih (fun r => f (r + 1)), mul_sum, mul_sum]
    rw [sum_range_succ' (fun k => (1 - p) * (binomPmf p n k * f k)) n]
    rw [sum_range_succ (fun k => p * (binomPmf p n k * f (k + 1))) n]
    rw [sum_range_succ' (fun k => binomPmf p (n + 1) k * f k) (n + 1)]
    rw [sum_range_succ (fun k => binomPmf p (n + 1) (k + 1) * f (k + 1)) n]
    have h0 : (1 - p) * (binomPmf p n 0 * f 0) = binomPmf p (n + 1) 0 * f 0 := by
      simp only [binomPmf, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul,
        Nat.sub_zero, pow_succ]
      ring
    have hn : p * (binomPmf p n n * f (n + 1)) = binomPmf p (n + 1) (n + 1) * f (n + 1) := by
      simp only [binomPmf, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one, pow_succ]
      ring
    have hmid :
        (∑ k ∈ range n, (1 - p) * (binomPmf p n (k + 1) * f (k + 1))) +
        (∑ k ∈ range n, p * (binomPmf p n k * f (k + 1))) =
        ∑ k ∈ range n, binomPmf p (n + 1) (k + 1) * f (k + 1) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro k hk
      have hkn : k < n := mem_range.mp hk
      unfold binomPmf
      have hsub1 : n - k = (n - (k + 1)) + 1 := by omega
      have hsub2 : n + 1 - (k + 1) = n - k := by omega
      rw [Nat.choose_succ_succ n k, hsub2, hsub1, pow_succ, pow_succ]
      push_cast; ring
    linarith

/-- Falling factorial `r^{(j)}`. -/
def falling (r j : ℕ) : ℝ := (r.descFactorial j : ℝ)

theorem falling_zero_left (j : ℕ) : falling 0 (j + 1) = 0 := by simp [falling, Nat.descFactorial_succ]

theorem falling_step (r j : ℕ) : falling (r + 1) (j + 1) = falling r (j + 1) + (j + 1) * falling r j := by
  unfold falling
  by_cases h : j ≤ r
  · rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
    have hsub : ((r - j : ℕ) : ℝ) = (r : ℝ) - (j : ℝ) := Nat.cast_sub h
    push_cast; rw [hsub]; ring
  · have h1 : r.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    have h2 : r.descFactorial (j + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    have h3 : (r + 1).descFactorial (j + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [h1, h2, h3]; norm_num

theorem average_falling (p : ℝ) (n j : ℕ) : average p n (fun r => falling r j) = falling n j * p ^ j := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp [average, falling]
    | succ j => simp [average, falling_zero_left]
  | succ n ih =>
    cases j with
    | zero => simp [average_const, falling]
    | succ j =>
      rw [average, average_congr p n (fun r => falling_step r j), average_add, average_mul,
          ih (j + 1), ih j, falling_step n j, pow_succ]
      ring

theorem falling_le_pow (n j : ℕ) : falling n j ≤ (n : ℝ) ^ j := by
  unfold falling; exact_mod_cast n.descFactorial_le_pow j

/-- `Pr[Bin(n, p) > Q] ≤ (n·p)^(Q+1)/(Q+1)!`. -/
theorem average_tail_le {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n Q : ℕ) :
    average p n (fun r => if Q < r then (1 : ℝ) else 0) ≤ ((n : ℝ) * p) ^ (Q + 1) / ((Q + 1).factorial : ℝ) := by
  have hfacPos : (0 : ℝ) < ((Q + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (Q + 1)
  have hpt : ∀ r : ℕ, (if Q < r then (1 : ℝ) else 0) ≤ (((Q + 1).factorial : ℝ)⁻¹) * falling r (Q + 1) := by
    intro r
    by_cases hr : Q < r
    · rw [if_pos hr, inv_mul_eq_div, le_div_iff₀ hfacPos, one_mul]
      unfold falling
      have hch : 1 ≤ r.choose (Q + 1) := Nat.choose_pos (by omega)
      have hmul : (Q + 1).factorial ≤ r.descFactorial (Q + 1) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.le_mul_of_pos_right _ hch
      exact_mod_cast hmul
    · rw [if_neg hr]
      exact mul_nonneg (inv_nonneg.mpr hfacPos.le) (Nat.cast_nonneg _)
  have h1 := average_mono hp hp' n hpt
  rw [average_mul, average_falling, inv_mul_eq_div] at h1
  refine h1.trans ?_
  rw [mul_pow]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (falling_le_pow n (Q + 1)) (pow_nonneg hp _)) hfacPos.le

theorem sum_binomPmf {p : ℝ} (n : ℕ) : ∑ k ∈ range (n + 1), binomPmf p n k = 1 := by
  have := average_eq_sum_binom p n (fun _ => 1)
  rw [average_const] at this
  simpa using this.symm

/-! ## 2. Fixed-point helpers -/

theorem SCALE_pos : (0 : ℝ) < SCALE := by unfold SCALE; positivity

theorem divCeil_spec (a b : ℕ) (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ (divCeil a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have hnat : a ≤ divCeil a b * b := by
    unfold divCeil
    have hdiv := Nat.div_add_mod (a + b - 1) b
    have hmod := Nat.mod_lt (a + b - 1) hb
    rw [Nat.mul_comm] at hdiv
    omega
  exact_mod_cast hnat

/-- `(x / S)·(y / S) ≤ ⌈x·y / S⌉ / S`. -/
theorem mul_div_scale_le (x y : ℕ) :
    ((x : ℝ) / SCALE) * ((y : ℝ) / SCALE) ≤ (divCeil (x * y) SCALE : ℝ) / SCALE := by
  have h := divCeil_spec (x * y) SCALE (by unfold SCALE; positivity)
  have hS := SCALE_pos
  calc ((x : ℝ) / SCALE) * ((y : ℝ) / SCALE) = (((x * y : ℕ) : ℝ) / SCALE) / SCALE := by push_cast; ring
    _ ≤ (divCeil (x * y) SCALE : ℝ) / SCALE := div_le_div_of_nonneg_right h hS.le

/-! ## 3. The tail-sum lemma: any law of the early count, fixed base count -/

theorem tail_sum_le {Ξ : Type*} [Fintype Ξ] (π : Ξ → ℝ) (hπ : ∀ ξ, 0 ≤ π ξ) (hπ1 : ∑ ξ, π ξ = 1)
    (Y : Ξ → ℕ) (N : ℕ) (hY : ∀ ξ, Y ξ ≤ N) (τ : ℕ → ℝ) (hτ0 : ∀ k, 0 ≤ τ k)
    (hτ : ∀ k, ∑ ξ, π ξ * (if k + 1 ≤ Y ξ then (1 : ℝ) else 0) ≤ τ (k + 1))
    (C : ℕ → ℝ) (hC : Monotone C) (hC0 : ∀ q, 0 ≤ C q) (b : ℕ) :
    ∑ ξ, π ξ * C (b + Y ξ) ≤ C b + ∑ k ∈ range N, τ (k + 1) * C (b + (k + 1)) := by
  set Δ : ℕ → ℝ := fun k => C (b + (k + 1)) - C (b + k)
  have hΔ0 : ∀ k, 0 ≤ Δ k := fun k => sub_nonneg.mpr (hC (by omega))
  have hΔle : ∀ k, Δ k ≤ C (b + (k + 1)) := fun k => by simp only [Δ]; linarith [hC0 (b + k)]
  have htele : ∀ y, y ≤ N → C (b + y) = C b + ∑ k ∈ range N, (if k + 1 ≤ y then Δ k else 0) := by
    intro y hy
    have hfilt : ∑ k ∈ range N, (if k + 1 ≤ y then Δ k else 0) = ∑ k ∈ range y, Δ k := by
      rw [← sum_filter]
      congr 1
      ext k; simp only [mem_filter, mem_range]; omega
    rw [hfilt, sum_range_sub (fun k => C (b + k)) y]
    simp
  calc ∑ ξ, π ξ * C (b + Y ξ)
      = ∑ ξ, π ξ * (C b + ∑ k ∈ range N, (if k + 1 ≤ Y ξ then Δ k else 0)) :=
        sum_congr rfl fun ξ _ => by rw [htele (Y ξ) (hY ξ)]
    _ = C b * ∑ ξ, π ξ + ∑ k ∈ range N, Δ k * ∑ ξ, π ξ * (if k + 1 ≤ Y ξ then (1 : ℝ) else 0) := by
        simp_rw [mul_add, sum_add_distrib, mul_sum]
        rw [sum_comm (s := univ) (t := range N)]
        congr 1
        · exact sum_congr rfl fun ξ _ => by ring
        · refine sum_congr rfl fun k _ => sum_congr rfl fun ξ _ => ?_
          split_ifs <;> ring
    _ ≤ C b * 1 + ∑ k ∈ range N, Δ k * τ (k + 1) := by
        rw [hπ1]
        exact add_le_add le_rfl (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hτ k) (hΔ0 k))
    _ ≤ C b + ∑ k ∈ range N, τ (k + 1) * C (b + (k + 1)) := by
        rw [mul_one]
        exact add_le_add le_rfl (sum_le_sum fun k _ => by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hΔle k) (hτ0 _))

/-! ## 4. The convolved-load evaluator (pure `ℕ`) -/

/-- `Σ_{i < n} f i` by structural recursion (kernel friendly). -/
def natSum : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => natSum n f + f n

theorem natSum_cast (n : ℕ) (f : ℕ → ℕ) : (natSum n f : ℝ) = ∑ i ∈ range n, (f i : ℝ) := by
  induction n with
  | zero => simp [natSum]
  | succ n ih => rw [natSum, sum_range_succ]; push_cast; rw [ih]

/-- Honest signatures per key. -/
def LIFE : ℕ := 2 ^ 40

/-- `⌈((inst − 1)/inst)^(2^k) · 2^160⌉` by repeated squaring (upper bound). -/
def yPowI (inst : ℕ) : ℕ → ℕ
  | 0 => divCeil ((inst - 1) * SCALE) inst
  | k + 1 => let y := yPowI inst k; divCeil (y * y) SCALE

/-- Base load pmf bound: `Pr[Bin(2^40, 1/inst) = q] ≤ p1 q / 2^160`. -/
def p1 (inst q : ℕ) : ℕ := divCeil (yPowI inst 40 * 2 ^ (40 * q)) (q.factorial * (inst - 1) ^ q)

/-- Early-hit tail bound: `(2^31/inst)^k/k! ≤ p2 k / 2^160`. -/
def p2 (inst k : ℕ) : ℕ := divCeil (SCALE * 2 ^ (31 * k)) (k.factorial * inst ^ k)

/-- Base load tail bound: `Pr[Bin(2^40, 1/inst) ≥ t] ≤ TX t / 2^160`. -/
def TX (inst t : ℕ) : ℕ := divCeil (SCALE * 2 ^ (40 * t)) (t.factorial * inst ^ t)

/-- `pmfConvUb160 q = ⌈Σ_{k ≤ q} p1(q − k)·p2(k) / 2^160⌉`. -/
def pmfConvUb160 (inst q : ℕ) : ℕ := divCeil (natSum (q + 1) (fun k => p1 inst (q - k) * p2 inst k)) SCALE

/-- The `Q_MAX = 100` head `Σ_{q=1}^{100} ⌈pmfConvUb160 q · Cs q / 2^160⌉`. -/
def headConv (inst : ℕ) (Cs : ℕ → ℕ) : ℕ :=
  natSum 100 (fun i => divCeil (pmfConvUb160 inst (i + 1) * Cs (i + 1)) SCALE)

/-- `Σ_{k ≤ 100} ⌈p2(k)·TX(101 − k) / 2^160⌉` (base load past `Q_MAX`). -/
def tailX (inst : ℕ) : ℕ := natSum 101 (fun k => divCeil (p2 inst k * TX inst (101 - k)) SCALE)

/-- `2·p2(101)` (early load past `Q_MAX`). -/
def tailY (inst : ℕ) : ℕ := 2 * p2 inst 101

/-- `evalTotConv` (units of `2^-160`): exact mirror of `wel_mf.eval_tot_conv(…, 128, 97)`. -/
def evalTotConv (inst : ℕ) (Cs : ℕ → ℕ) : ℕ := headConv inst Cs + tailX inst + tailY inst

/-! ## 5. Analytic bounds for the base load and the early load -/

theorem yPowI_spec (inst : ℕ) (h1 : 1 ≤ inst) (k : ℕ) :
    (1 - (1 : ℝ) / inst) ^ (2 ^ k) ≤ (yPowI inst k : ℝ) / SCALE := by
  have hS := SCALE_pos
  have hinst : (0 : ℝ) < inst := by exact_mod_cast h1
  have hbase : 0 ≤ 1 - (1 : ℝ) / inst := by
    rw [sub_nonneg, div_le_one hinst]; exact_mod_cast h1
  induction k with
  | zero =>
    simp only [pow_zero, pow_one, yPowI]
    have hsub : (1 - (1 : ℝ) / inst) = ((inst - 1 : ℕ) : ℝ) / (inst : ℝ) := by
      rw [Nat.cast_sub h1, Nat.cast_one]; field_simp
    rw [hsub, le_div_iff₀ hS]
    have hce := divCeil_spec ((inst - 1) * SCALE) inst (by omega)
    push_cast at hce ⊢
    rw [div_mul_eq_mul_div]
    exact hce
  | succ k ih =>
    have hnn : (0 : ℝ) ≤ (1 - (1 : ℝ) / inst) ^ (2 ^ k) := pow_nonneg hbase _
    have hsq : (1 - (1 : ℝ) / inst) ^ (2 ^ (k + 1)) =
        ((1 - (1 : ℝ) / inst) ^ (2 ^ k)) * ((1 - (1 : ℝ) / inst) ^ (2 ^ k)) := by
      rw [pow_succ, mul_two, pow_add]
    rw [hsq]
    have h1' := mul_le_mul ih ih hnn (by positivity)
    refine h1'.trans ?_
    simp only [yPowI]
    exact mul_div_scale_le _ _

theorem binomPmf_le_p1 (inst : ℕ) (h2 : 2 ≤ inst) (q : ℕ) (hq : q ≤ LIFE) :
    binomPmf (1 / inst) LIFE q ≤ (p1 inst q : ℝ) / SCALE := by
  unfold binomPmf p1
  have hS := SCALE_pos
  have h1 : 1 ≤ inst := by omega
  have hinst : (0 : ℝ) < inst := by exact_mod_cast (show 0 < inst by omega)
  have hm1 : (0 : ℝ) < ((inst - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < inst - 1 by omega)
  have hfacPos : (0 : ℝ) < (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos q
  have hdxPos : (0 : ℝ) < ((inst - 1 : ℕ) : ℝ) ^ q := pow_pos hm1 q
  have hch : (Nat.choose LIFE q : ℝ) ≤ (2 ^ (40 * q) : ℝ) / (q.factorial : ℝ) := by
    rw [le_div_iff₀ hfacPos]
    have hnat : Nat.choose LIFE q * q.factorial ≤ 2 ^ (40 * q) := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      calc LIFE.descFactorial q ≤ LIFE ^ q := Nat.descFactorial_le_pow LIFE q
        _ = (2 ^ 40) ^ q := rfl
        _ = 2 ^ (40 * q) := by rw [← pow_mul]
    exact_mod_cast hnat
  have hsub : (1 - (1 : ℝ) / inst) = ((inst - 1 : ℕ) : ℝ) / (inst : ℝ) := by
    rw [Nat.cast_sub h1, Nat.cast_one]; field_simp
  have hcancel : ((1 : ℝ) / inst) ^ q * (1 - (1 : ℝ) / inst) ^ (LIFE - q) =
      (1 - (1 : ℝ) / inst) ^ LIFE / (((inst - 1 : ℕ) : ℝ) ^ q) := by
    rw [eq_div_iff hdxPos.ne', mul_right_comm]
    have hmul : ((1 : ℝ) / inst) ^ q * ((inst - 1 : ℕ) : ℝ) ^ q = (1 - (1 : ℝ) / inst) ^ q := by
      rw [hsub, ← mul_pow]; congr 1; field_simp
    rw [hmul, ← pow_add, show q + (LIFE - q) = LIFE by omega]
  have hy40 : (1 - (1 : ℝ) / inst) ^ LIFE ≤ (yPowI inst 40 : ℝ) / SCALE := yPowI_spec inst h1 40
  rw [mul_assoc, hcancel]
  have hbase0 : 0 ≤ 1 - (1 : ℝ) / inst := by rw [hsub]; positivity
  have hterm1 : (Nat.choose LIFE q : ℝ) * ((1 - (1 : ℝ) / inst) ^ LIFE / ((inst - 1 : ℕ) : ℝ) ^ q) ≤
      ((2 ^ (40 * q) : ℝ) / (q.factorial : ℝ)) * (((yPowI inst 40 : ℝ) / SCALE) / ((inst - 1 : ℕ) : ℝ) ^ q) := by
    apply mul_le_mul hch (div_le_div_of_nonneg_right hy40 hdxPos.le)
    · exact div_nonneg (pow_nonneg hbase0 _) hdxPos.le
    · positivity
  refine hterm1.trans ?_
  have hcomb : ((2 ^ (40 * q) : ℝ) / (q.factorial : ℝ)) * (((yPowI inst 40 : ℝ) / SCALE) / ((inst - 1 : ℕ) : ℝ) ^ q) =
      (((yPowI inst 40 * 2 ^ (40 * q) : ℕ) : ℝ) / ((q.factorial * (inst - 1) ^ q : ℕ) : ℝ)) / SCALE := by
    push_cast; ring
  rw [hcomb]
  exact div_le_div_of_nonneg_right
    (divCeil_spec _ _ (Nat.mul_pos (Nat.factorial_pos q) (Nat.pow_pos (by omega)))) hS.le

theorem tail_le_TX (inst : ℕ) (h1 : 1 ≤ inst) (t : ℕ) :
    average (1 / inst) LIFE (fun r => if t < r then (1 : ℝ) else 0) ≤ (TX inst (t + 1) : ℝ) / SCALE := by
  have hinst : (0 : ℝ) < inst := by exact_mod_cast h1
  have hp1 : (1 : ℝ) / inst ≤ 1 := by rw [div_le_one hinst]; exact_mod_cast h1
  refine (average_tail_le (by positivity) hp1 LIFE t).trans ?_
  have hS := SCALE_pos
  have hce := divCeil_spec (SCALE * 2 ^ (40 * (t + 1))) ((t + 1).factorial * inst ^ (t + 1))
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (by omega)))
  unfold TX
  rw [le_div_iff₀ hS]
  refine le_trans (le_of_eq ?_) hce
  unfold LIFE
  push_cast
  rw [pow_mul, mul_one_div, div_pow]
  field_simp
  norm_num

theorem p2_ge (inst : ℕ) (h1 : 1 ≤ inst) (k : ℕ) :
    ((2 : ℝ) ^ 31 / inst) ^ k / k.factorial ≤ (p2 inst k : ℝ) / SCALE := by
  have hS := SCALE_pos
  have hce := divCeil_spec (SCALE * 2 ^ (31 * k)) (k.factorial * inst ^ k)
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (by omega)))
  unfold p2
  rw [le_div_iff₀ hS]
  refine le_trans (le_of_eq ?_) hce
  have hinst : (inst : ℝ) ≠ 0 := by exact_mod_cast (show inst ≠ 0 by omega)
  push_cast
  rw [pow_mul, div_pow]
  field_simp

theorem p2_zero (inst : ℕ) : p2 inst 0 = SCALE := by
  simp [p2, divCeil]

/-- Geometric tail of `μ^k / k!` for `μ ≤ 1/2`. -/
theorem poisson_tail_le {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / 2) (m N : ℕ) :
    ∑ k ∈ Ico m N, μ ^ k / k.factorial ≤ 2 * (μ ^ m / m.factorial) := by
  have hstep : ∀ k, m ≤ k → μ ^ k / k.factorial ≤ (μ ^ m / m.factorial) * (1 / 2) ^ (k - m) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hmk ih =>
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
      have hfac : ((k + 1).factorial : ℝ) = (k + 1 : ℕ) * k.factorial := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hkf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
      calc μ ^ (k + 1) / ((k + 1).factorial : ℝ) = (μ ^ k / k.factorial) * (μ / (k + 1 : ℕ)) := by
            rw [hfac, pow_succ]; field_simp
        _ ≤ (μ ^ k / k.factorial) * (1 / 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_iff₀ (by linarith)]
            nlinarith
        _ ≤ ((μ ^ m / m.factorial) * (1 / 2) ^ (k - m)) * (1 / 2) :=
            mul_le_mul_of_nonneg_right ih (by norm_num)
        _ = (μ ^ m / m.factorial) * (1 / 2) ^ (k + 1 - m) := by
            rw [show k + 1 - m = (k - m) + 1 by omega, pow_succ]; ring
  have hA : 0 ≤ μ ^ m / m.factorial := by positivity
  calc ∑ k ∈ Ico m N, μ ^ k / k.factorial
      ≤ ∑ k ∈ Ico m N, (μ ^ m / m.factorial) * (1 / 2) ^ (k - m) :=
        sum_le_sum fun k hk => hstep k (mem_Ico.mp hk).1
    _ = (μ ^ m / m.factorial) * ∑ k ∈ range (N - m), (1 / 2 : ℝ) ^ k := by
        rw [← mul_sum]
        congr 1
        rw [sum_Ico_eq_sum_range]
        exact sum_congr rfl fun k _ => by congr 1; omega
    _ ≤ (μ ^ m / m.factorial) * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hA
        have := geom_sum_Ico_le_of_lt_one (m := 0) (n := N - m) (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        rw [← range_eq_Ico] at this
        refine this.trans (le_of_eq ?_)
        norm_num
    _ = 2 * (μ ^ m / m.factorial) := by ring

/-! ## 6. The convolved occupancy bound -/

theorem LIFE_ge : 101 ≤ LIFE + 1 := by unfold LIFE; norm_num

/-- Step 1: `E_b[C(b) + Σ_{k<N} τ_{k+1}·C(b+k+1)] = Σ_{k ≤ N} τ'_k·E_b[C(b + k)]`, `τ'_0 = 1`. -/
theorem step1_eq (π C τ : ℕ → ℝ) (M N : ℕ) :
    ∑ b ∈ range M, π b * (C b + ∑ k ∈ range N, τ (k + 1) * C (b + (k + 1))) =
      ∑ k ∈ range (N + 1), (if k = 0 then 1 else τ k) * ∑ b ∈ range M, π b * C (b + k) := by
  rw [sum_range_succ']
  have e0 : (if (0 : ℕ) = 0 then (1 : ℝ) else τ 0) * ∑ b ∈ range M, π b * C (b + 0) =
      ∑ b ∈ range M, π b * C b := by simp
  have e1 : ∀ k ∈ range N, (if k + 1 = 0 then (1 : ℝ) else τ (k + 1)) * ∑ b ∈ range M, π b * C (b + (k + 1)) =
      ∑ b ∈ range M, π b * (τ (k + 1) * C (b + (k + 1))) := by
    intro k _; rw [if_neg (Nat.succ_ne_zero k), mul_sum]; exact sum_congr rfl fun b _ => by ring
  rw [e0, sum_congr rfl e1, sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_add, mul_sum, add_comm]

/-- Step 2: `E_b[C(b + k)] ≤ Σ_{b ≤ 100 − k} p1(b)·Cs(b + k) / 2^320 + TX(101 − k) / 2^160` for `k ≤ 100`. -/
theorem F_le (inst : ℕ) (h2 : 2 ≤ inst) (Cs : ℕ → ℕ) (C : ℕ → ℝ) (hC1 : ∀ q, C q ≤ 1) (hCz : C 0 = 0)
    (hCub : ∀ q, 1 ≤ q → q ≤ 100 → C q ≤ (Cs q : ℝ) / SCALE) (k : ℕ) (hk : k ≤ 100) :
    ∑ b ∈ range (LIFE + 1), binomPmf (1 / inst) LIFE b * C (b + k) ≤
      ∑ b ∈ range (101 - k), ((p1 inst b : ℝ) / SCALE) * ((Cs (b + k) : ℝ) / SCALE) +
        (TX inst (101 - k) : ℝ) / SCALE := by
  have hS := SCALE_pos
  have h1 : 1 ≤ inst := by omega
  have hinst : (0 : ℝ) < inst := by exact_mod_cast (show 0 < inst by omega)
  have hpI : (1 : ℝ) / inst ≤ 1 := by rw [div_le_one hinst]; exact_mod_cast h1
  have hπ0 : ∀ b, 0 ≤ binomPmf (1 / inst) LIFE b := fun b => binomPmf_nonneg (by positivity) hpI LIFE b
  have hsplit : ∀ b, binomPmf (1 / inst) LIFE b * C (b + k) ≤
      (if b < 101 - k then binomPmf (1 / inst) LIFE b * ((Cs (b + k) : ℝ) / SCALE) else 0) +
        binomPmf (1 / inst) LIFE b * (if 100 - k < b then (1 : ℝ) else 0) := by
    intro b
    by_cases hb : b < 101 - k
    · have hnb : ¬ (100 - k < b) := by omega
      rw [if_pos hb, if_neg hnb, mul_zero, add_zero]
      refine mul_le_mul_of_nonneg_left ?_ (hπ0 b)
      by_cases hq : b + k = 0
      · rw [hq, hCz]; positivity
      · have hq1 : 1 ≤ b + k := by omega
        have hq2 : b + k ≤ 100 := by omega
        exact hCub _ hq1 hq2
    · have hnb : 100 - k < b := by omega
      rw [if_neg hb, if_pos hnb, zero_add, mul_one]
      calc binomPmf (1 / inst) LIFE b * C (b + k) ≤ binomPmf (1 / inst) LIFE b * 1 :=
            mul_le_mul_of_nonneg_left (hC1 _) (hπ0 b)
        _ = binomPmf (1 / inst) LIFE b := mul_one _
  have hA : ∑ b ∈ range (LIFE + 1),
      (if b < 101 - k then binomPmf (1 / inst) LIFE b * ((Cs (b + k) : ℝ) / SCALE) else 0) =
      ∑ b ∈ range (101 - k), binomPmf (1 / inst) LIFE b * ((Cs (b + k) : ℝ) / SCALE) := by
    rw [← sum_filter]
    have hset : (range (LIFE + 1)).filter (fun b => b < 101 - k) = range (101 - k) := by
      ext b
      simp only [mem_filter, mem_range]
      exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h ((Nat.sub_le 101 k).trans LIFE_ge), h⟩⟩
    rw [hset]
  have hB : ∑ b ∈ range (LIFE + 1), binomPmf (1 / inst) LIFE b * (if 100 - k < b then (1 : ℝ) else 0) =
      average (1 / inst) LIFE (fun r => if 100 - k < r then (1 : ℝ) else 0) :=
    (average_eq_sum_binom _ _ _).symm
  have hT : average (1 / inst) LIFE (fun r => if 100 - k < r then (1 : ℝ) else 0) ≤
      (TX inst (101 - k) : ℝ) / SCALE := by
    have := tail_le_TX inst h1 (100 - k)
    have e : 100 - k + 1 = 101 - k := by omega
    rwa [e] at this
  calc ∑ b ∈ range (LIFE + 1), binomPmf (1 / inst) LIFE b * C (b + k)
      ≤ ∑ b ∈ range (LIFE + 1),
          ((if b < 101 - k then binomPmf (1 / inst) LIFE b * ((Cs (b + k) : ℝ) / SCALE) else 0) +
            binomPmf (1 / inst) LIFE b * (if 100 - k < b then (1 : ℝ) else 0)) := sum_le_sum fun b _ => hsplit b
    _ = ∑ b ∈ range (101 - k), binomPmf (1 / inst) LIFE b * ((Cs (b + k) : ℝ) / SCALE) +
          average (1 / inst) LIFE (fun r => if 100 - k < r then (1 : ℝ) else 0) := by
        rw [sum_add_distrib, hA, hB]
    _ ≤ ∑ b ∈ range (101 - k), ((p1 inst b : ℝ) / SCALE) * ((Cs (b + k) : ℝ) / SCALE) +
          (TX inst (101 - k) : ℝ) / SCALE := by
        refine add_le_add (sum_le_sum fun b hb => mul_le_mul_of_nonneg_right ?_
          (div_nonneg (Nat.cast_nonneg _) hS.le)) hT
        have hb' : b ≤ LIFE :=
          Nat.lt_succ_iff.mp (lt_of_lt_of_le (mem_range.mp hb) ((Nat.sub_le 101 k).trans LIFE_ge))
        exact binomPmf_le_p1 inst h2 b hb'

/-- Step 3: the head double sum, by the diagonal flip `Σ_k Σ_{b ≤ 100−k} = Σ_{q ≤ 100} Σ_{k ≤ q}`. -/
theorem head_le (inst : ℕ) (Cs : ℕ → ℕ) (hCs0 : Cs 0 = 0) :
    ∑ k ∈ range 101, ((p2 inst k : ℝ) / SCALE) *
        ∑ b ∈ range (101 - k), ((p1 inst b : ℝ) / SCALE) * ((Cs (b + k) : ℝ) / SCALE) ≤
      (headConv inst Cs : ℝ) / SCALE := by
  have hS := SCALE_pos
  have hflip := sum_range_diag_flip 101 (fun k b =>
    ((p2 inst k : ℝ) / SCALE) * (((p1 inst b : ℝ) / SCALE) * ((Cs (b + k) : ℝ) / SCALE)))
  simp_rw [mul_sum]
  rw [← hflip]
  have hq : ∀ q ∈ range 101, ∑ k ∈ range (q + 1), ((p2 inst k : ℝ) / SCALE) *
      (((p1 inst (q - k) : ℝ) / SCALE) * ((Cs (q - k + k) : ℝ) / SCALE)) ≤
      (if q = 0 then 0 else (divCeil (pmfConvUb160 inst q * Cs q) SCALE : ℝ) / SCALE) := by
    intro q _
    have hCq : ∑ k ∈ range (q + 1), ((p2 inst k : ℝ) / SCALE) *
        (((p1 inst (q - k) : ℝ) / SCALE) * ((Cs (q - k + k) : ℝ) / SCALE)) =
        ∑ k ∈ range (q + 1), ((p2 inst k : ℝ) / SCALE) *
          (((p1 inst (q - k) : ℝ) / SCALE) * ((Cs q : ℝ) / SCALE)) := by
      refine sum_congr rfl fun k hk => ?_
      have : q - k + k = q := Nat.sub_add_cancel (by have := mem_range.mp hk; omega)
      rw [this]
    rw [hCq]
    by_cases hq0 : q = 0
    · subst hq0; simp [hCs0]
    rw [if_neg hq0]
    have hsum : ∑ k ∈ range (q + 1), ((p2 inst k : ℝ) / SCALE) * (((p1 inst (q - k) : ℝ) / SCALE) *
        ((Cs q : ℝ) / SCALE)) =
        (((natSum (q + 1) (fun k => p1 inst (q - k) * p2 inst k) : ℕ) : ℝ) / SCALE) / SCALE *
          ((Cs q : ℝ) / SCALE) := by
      rw [natSum_cast, sum_div, sum_div, sum_mul]
      refine sum_congr rfl fun k _ => ?_
      push_cast; ring
    rw [hsum]
    have hconv : (((natSum (q + 1) (fun k => p1 inst (q - k) * p2 inst k) : ℕ) : ℝ) / SCALE) / SCALE ≤
        (pmfConvUb160 inst q : ℝ) / SCALE :=
      div_le_div_of_nonneg_right (divCeil_spec _ _ (by unfold SCALE; positivity)) hS.le
    calc _ ≤ ((pmfConvUb160 inst q : ℝ) / SCALE) * ((Cs q : ℝ) / SCALE) :=
          mul_le_mul_of_nonneg_right hconv (by positivity)
      _ ≤ _ := mul_div_scale_le _ _
  refine (sum_le_sum hq).trans (le_of_eq ?_)
  rw [sum_range_succ', if_pos rfl, add_zero]
  unfold headConv
  rw [natSum_cast, sum_div]
  exact sum_congr rfl fun i _ => if_neg (Nat.succ_ne_zero i)

/-- **Soundness of `evalTotConv`.** For a base load `Bin(2^40, 1/inst)`, early-load tails
    `τ_k ≤ (2^31/inst)^k/k!` and a nondecreasing coverage function `0 ≤ C ≤ 1` with `C 0 = 0` and
    `C q ≤ Cs q / 2^160` for `1 ≤ q ≤ 100`:
    `E_b[C(b) + Σ_{k=1}^{N} τ_k·C(b + k)] ≤ evalTotConv inst Cs / 2^160` for every `N`. -/
theorem conv_occ_le (inst : ℕ) (h2 : 2 ≤ inst) (hμ : 4294967296 ≤ inst) (Cs : ℕ → ℕ) (hCs0 : Cs 0 = 0)
    (C : ℕ → ℝ) (hC0 : ∀ q, 0 ≤ C q) (hC1 : ∀ q, C q ≤ 1) (hCz : C 0 = 0)
    (hCub : ∀ q, 1 ≤ q → q ≤ 100 → C q ≤ (Cs q : ℝ) / SCALE)
    (τ : ℕ → ℝ) (hτ0 : ∀ k, 0 ≤ τ k) (hτ : ∀ k, τ k ≤ ((2 : ℝ) ^ 31 / inst) ^ k / k.factorial) (N : ℕ) :
    ∑ b ∈ range (LIFE + 1), binomPmf (1 / inst) LIFE b *
        (C b + ∑ k ∈ range N, τ (k + 1) * C (b + (k + 1))) ≤ (evalTotConv inst Cs : ℝ) / SCALE := by
  have hS := SCALE_pos
  have h1 : 1 ≤ inst := by omega
  have hinst : (0 : ℝ) < inst := by exact_mod_cast (show 0 < inst by omega)
  have hpI : (1 : ℝ) / inst ≤ 1 := by rw [div_le_one hinst]; exact_mod_cast h1
  have hπ0 : ∀ b, 0 ≤ binomPmf (1 / inst) LIFE b := fun b => binomPmf_nonneg (by positivity) hpI LIFE b
  have hμ0 : 0 ≤ (2 : ℝ) ^ 31 / inst := by positivity
  have hμh : (2 : ℝ) ^ 31 / inst ≤ 1 / 2 := by
    have h' : (4294967296 : ℝ) ≤ inst := by exact_mod_cast hμ
    rw [div_le_iff₀ hinst]
    norm_num
    linarith
  set F : ℕ → ℝ := fun k => ∑ b ∈ range (LIFE + 1), binomPmf (1 / inst) LIFE b * C (b + k) with hFdef
  have hF0 : ∀ k, 0 ≤ F k := fun k => sum_nonneg fun b _ => mul_nonneg (hπ0 b) (hC0 _)
  have hF1 : ∀ k, F k ≤ 1 := by
    intro k
    calc F k ≤ ∑ b ∈ range (LIFE + 1), binomPmf (1 / inst) LIFE b * 1 :=
          sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hC1 _) (hπ0 b)
      _ = 1 := by simp only [mul_one]; exact sum_binomPmf LIFE
  set τ' : ℕ → ℝ := fun k => if k = 0 then 1 else τ k with hτ'def
  have hτ'0 : ∀ k, 0 ≤ τ' k := fun k => by
    simp only [hτ'def]; split_ifs
    · norm_num
    · exact hτ0 k
  have hτ'p2 : ∀ k, τ' k ≤ (p2 inst k : ℝ) / SCALE := by
    intro k
    simp only [hτ'def]
    split_ifs with hk
    · subst hk; rw [p2_zero, div_self hS.ne']
    · exact (hτ k).trans (p2_ge inst h1 k)
  rw [step1_eq]
  -- split `k ≤ 100` / `k > 100`
  set G1 : ℕ → ℝ := fun k => ((p2 inst k : ℝ) / SCALE) *
    (∑ b ∈ range (101 - k), ((p1 inst b : ℝ) / SCALE) * ((Cs (b + k) : ℝ) / SCALE) +
      (TX inst (101 - k) : ℝ) / SCALE) with hG1
  have hG1nn : ∀ k, 0 ≤ G1 k := fun k => by
    simp only [hG1]
    exact mul_nonneg (by positivity) (add_nonneg (sum_nonneg fun b _ => by positivity) (by positivity))
  have hle : ∀ k ∈ range (N + 1), τ' k * F k ≤
      (if k < 101 then G1 k else 0) + (if 101 ≤ k then ((2 : ℝ) ^ 31 / inst) ^ k / k.factorial else 0) := by
    intro k _
    by_cases hk : k < 101
    · have hnk : ¬ (101 ≤ k) := by omega
      rw [if_pos hk, if_neg hnk, add_zero]
      exact mul_le_mul (hτ'p2 k) (F_le inst h2 Cs C hC1 hCz hCub k (by omega)) (hF0 k) (by positivity)
    · have hk' : 101 ≤ k := by omega
      rw [if_neg hk, if_pos hk', zero_add]
      have hk0 : k ≠ 0 := by omega
      calc τ' k * F k ≤ τ' k * 1 := mul_le_mul_of_nonneg_left (hF1 k) (hτ'0 k)
        _ = τ k := by simp only [hτ'def, if_neg hk0, mul_one]
        _ ≤ ((2 : ℝ) ^ 31 / inst) ^ k / k.factorial := hτ k
  refine (sum_le_sum hle).trans ?_
  rw [sum_add_distrib]
  have hpart1 : ∑ k ∈ range (N + 1), (if k < 101 then G1 k else 0) ≤ ∑ k ∈ range 101, G1 k := by
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => hG1nn k)
    simp only [mem_filter, mem_range] at hk
    exact mem_range.mpr hk.2
  have hpart2 : ∑ k ∈ range (N + 1), (if 101 ≤ k then ((2 : ℝ) ^ 31 / inst) ^ k / k.factorial else 0) =
      ∑ k ∈ Ico 101 (N + 1), ((2 : ℝ) ^ 31 / inst) ^ k / k.factorial := by
    rw [← sum_filter]
    congr 1
    ext k
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  have hG1sum : ∑ k ∈ range 101, G1 k = ∑ k ∈ range 101, ((p2 inst k : ℝ) / SCALE) *
        ∑ b ∈ range (101 - k), ((p1 inst b : ℝ) / SCALE) * ((Cs (b + k) : ℝ) / SCALE) +
      ∑ k ∈ range 101, ((p2 inst k : ℝ) / SCALE) * ((TX inst (101 - k) : ℝ) / SCALE) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun k _ => by simp only [hG1]; ring
  have htailX : ∑ k ∈ range 101, ((p2 inst k : ℝ) / SCALE) * ((TX inst (101 - k) : ℝ) / SCALE) ≤
      (tailX inst : ℝ) / SCALE := by
    unfold tailX
    rw [natSum_cast, sum_div]
    exact sum_le_sum fun k _ => mul_div_scale_le _ _
  have htailY : ∑ k ∈ Ico 101 (N + 1), ((2 : ℝ) ^ 31 / inst) ^ k / k.factorial ≤ (tailY inst : ℝ) / SCALE := by
    refine (poisson_tail_le hμ0 hμh 101 (N + 1)).trans ?_
    unfold tailY
    push_cast
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (p2_ge inst h1 101) (by norm_num)
  have htot : (evalTotConv inst Cs : ℝ) / SCALE =
      (headConv inst Cs : ℝ) / SCALE + (tailX inst : ℝ) / SCALE + (tailY inst : ℝ) / SCALE := by
    unfold evalTotConv; push_cast; ring
  rw [htot, hpart2]
  refine add_le_add (hpart1.trans ?_) htailY
  rw [hG1sum]
  exact add_le_add (head_le inst Cs hCs0) htailX

/-! ## 7. Concrete certificates: D180 (`2,899 B`) and it34 (`2,900 B`) -/

/-- D180 covered instance count after `PR = 2^-30`: `⌊512·512·1024·416·(1 − 4·2^-30)⌋`. -/
def instCovD180 : ℕ := 111669149280
/-- it34 instance count `512·512·1008·416` (no `PR`). -/
def instIt34 : ℕ := 109924319232

theorem instCovD180_eq : instCovD180 = (512 * 512 * 1024 * 416 * (2 ^ 30 - 4)) / 2 ^ 30 := by decide +kernel
theorem instIt34_eq : instIt34 = 512 * 512 * 1008 * 416 := by decide +kernel

theorem evalTotConv_D180 : evalTotConv instCovD180 CsD180 = 395198418121460 := by decide +kernel
theorem evalTotConv_It34 : evalTotConv instIt34 CsIt34 = 159902543388440 := by decide +kernel

/-- Gate and allowance constants of `wel_mf.evaluate` on `s180_c8u3_r97_rho9_4_n180.json` (first entry). -/
def TGATE_D180 : ℕ := D180.Occ.T_GATE
def gNumD180 : ℕ := D180.Occ.Q5 * D180.Occ.Q4 * D180.BGS_NK ^ 9 * D180.Occ.INST_FULL
def gDenD180 : ℕ := 2 ^ 207
def csNumD180 : ℕ := 268435456
def csDenD180 : ℕ := 268435455
/-- Max-form allowance (`ρ = 9/4`) in units of `u = 2^-129`: `≈ 0.200000000971`. -/
def allowNumD180 : ℕ := 2
def allowDenD180 : ℕ := 1

def TGATE_It34 : ℕ := 2019169222409
def gNumIt34 : ℕ := 15605096741622274942670145207873651
def gDenIt34 : ℕ := 2993155353253689176481146537402947624255349848014848
/-- Max-form allowance (`ρ = 15/4`) in units of `u`: `≈ 0.78385445442`. -/
def allowNumIt34 : ℕ := 2600577701800906477097682388689
def allowDenIt34 : ℕ := 3317679305284819136729652920320

/-- `T_GATE·g·evalTotConv·covscale·2^129 / 2^160 ≤ 200000000/10^8 ≤ allowance` (D180). -/
theorem occ_nat_cert_D180 :
    (TGATE_D180 * gNumD180 * 395198418121460 * csNumD180) * (10 ^ 8 * 2 ^ 129) ≤
      200000000 * (gDenD180 * SCALE * csDenD180) ∧ 200000000 * allowDenD180 ≤ allowNumD180 * 10 ^ 8 := by
  decide +kernel

/-- `T_GATE·g·evalTotConv·2^129 / 2^160 ≤ allowance ≤ 7839/10^4` (it34). -/
theorem occ_nat_cert_It34 :
    (TGATE_It34 * gNumIt34 * 159902543388440) * (allowDenIt34 * 2 ^ 129) ≤ allowNumIt34 * (gDenIt34 * SCALE) ∧
      allowNumIt34 * 10 ^ 4 ≤ 7839 * allowDenIt34 := by
  decide +kernel

/-! ## 8. RT3-B: the composed statements -/

/-- Shared composition: per base count `b`, an early-hit law satisfying `AdaptiveEarlyHitBound` with
    `Q·q ≤ 2^31/inst`; the base count is `Bin(2^40, 1/inst)`. -/
theorem convolved_occupancy (inst : ℕ) (h2 : 2 ≤ inst) (hμ : 4294967296 ≤ inst) (Cs : ℕ → ℕ) (hCs0 : Cs 0 = 0)
    {Ξ : Type*} [Fintype Ξ] (π : ℕ → Ξ → ℝ) (K : ℕ → Ξ → ℕ) (Q : ℕ) (q : ℝ)
    (hK : ∀ b, AdaptiveEarlyHitBound (π b) (K b) Q q) (hQq : (Q : ℝ) * q ≤ 2 ^ 31 / inst)
    (C : ℕ → ℝ) (hC : Monotone C) (hC0 : ∀ x, 0 ≤ C x) (hC1 : ∀ x, C x ≤ 1) (hCz : C 0 = 0)
    (hCub : ∀ x, 1 ≤ x → x ≤ 100 → C x ≤ (Cs x : ℝ) / SCALE) :
    ∑ b ∈ range (LIFE + 1), binomPmf (1 / inst) LIFE b * ∑ ξ, π b ξ * C (b + K b ξ) ≤
      (evalTotConv inst Cs : ℝ) / SCALE := by
  have hinst : (0 : ℝ) < inst := by exact_mod_cast (show 0 < inst by omega)
  have hpI : (1 : ℝ) / inst ≤ 1 := by rw [div_le_one hinst]; exact_mod_cast (show 1 ≤ inst by omega)
  set N : ℕ := (range (LIFE + 1)).sup fun b => univ.sup (K b)
  set τ : ℕ → ℝ := fun k => ((Q : ℝ) * q) ^ k / k.factorial
  have hq0 : 0 ≤ q := (hK 0).q_nonneg
  have hτ0 : ∀ k, 0 ≤ τ k := fun k => by positivity
  have hτ : ∀ k, τ k ≤ ((2 : ℝ) ^ 31 / inst) ^ k / k.factorial := fun k =>
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hQq k) (Nat.cast_nonneg _)
  refine le_trans ?_ (conv_occ_le inst h2 hμ Cs hCs0 C hC0 hC1 hCz hCub τ hτ0 hτ N)
  refine sum_le_sum fun b hb => mul_le_mul_of_nonneg_left ?_ (binomPmf_nonneg (by positivity) hpI LIFE b)
  refine tail_sum_le (π b) (hK b).prob_nonneg (hK b).prob_sum (K b) N (fun ξ => ?_) τ hτ0
    (fun k => (hK b).tail_le (k + 1)) C hC hC0 b
  exact (le_sup (f := K b) (mem_univ ξ)).trans (le_sup (f := fun b => univ.sup (K b)) hb)

/-- **RT3-B for `S = 2,899 B` (D180).** For every early-hit law family satisfying the RT3-A interface with
    `Q·q ≤ 2^31/inst_cov` and every coverage function bounded by the D180 clamped table, the base-averaged expected
    coverage of the convolved load is at most `evalTotConv = 395198418121460 / 2^160` (`2^-112.6092`). -/
theorem convolved_occupancy_D180 {Ξ : Type*} [Fintype Ξ] (π : ℕ → Ξ → ℝ) (K : ℕ → Ξ → ℕ) (Q : ℕ) (q : ℝ)
    (hK : ∀ b, AdaptiveEarlyHitBound (π b) (K b) Q q) (hQq : (Q : ℝ) * q ≤ 2 ^ 31 / instCovD180)
    (C : ℕ → ℝ) (hC : Monotone C) (hC0 : ∀ x, 0 ≤ C x) (hC1 : ∀ x, C x ≤ 1) (hCz : C 0 = 0)
    (hCub : ∀ x, 1 ≤ x → x ≤ 100 → C x ≤ (D180.Occ.clampedC160 x : ℝ) / SCALE) :
    ∑ b ∈ range (LIFE + 1), binomPmf (1 / instCovD180) LIFE b * ∑ ξ, π b ξ * C (b + K b ξ) ≤
      (395198418121460 : ℝ) / SCALE := by
  have h := convolved_occupancy instCovD180 (by decide +kernel) (by decide +kernel) CsD180 (by decide +kernel)
    π K Q q hK hQq C hC hC0 hC1 hCz (fun x h1 h2 => by rw [← clampedC160_D180_eq x h1 h2]; exact hCub x h1 h2)
  rwa [evalTotConv_D180, Nat.cast_ofNat] at h

/-- **E[cov] for D180**: `p_acc·E[C(L)]·covscale ≤ 0.200000000u ≤` the max-form allowance (`u = 2^-129`). -/
theorem cov_le_allow_D180 (E : ℝ) (hE : E ≤ (395198418121460 : ℝ) / SCALE) :
    (TGATE_D180 : ℝ) * ((gNumD180 : ℝ) / gDenD180) * E * ((csNumD180 : ℝ) / csDenD180) ≤
        (200000000 / 10 ^ 8 : ℝ) / 2 ^ 129 ∧
      (200000000 / 10 ^ 8 : ℝ) ≤ (allowNumD180 : ℝ) / allowDenD180 := by
  obtain ⟨c1, c2⟩ := occ_nat_cert_D180
  have hS := SCALE_pos
  have hgD : (0 : ℝ) < gDenD180 := by unfold gDenD180; norm_num
  have hcD : (0 : ℝ) < csDenD180 := by unfold csDenD180; norm_num
  have haD : (0 : ℝ) < allowDenD180 := by unfold allowDenD180; norm_num
  have hK : (0 : ℝ) ≤ (TGATE_D180 : ℝ) * ((gNumD180 : ℝ) / gDenD180) * ((csNumD180 : ℝ) / csDenD180) := by
    positivity
  have c1' : ((TGATE_D180 * gNumD180 * 395198418121460 * csNumD180 : ℕ) : ℝ) * ((10 ^ 8 * 2 ^ 129 : ℕ) : ℝ) ≤
      ((200000000 : ℕ) : ℝ) * ((gDenD180 * SCALE * csDenD180 : ℕ) : ℝ) := by exact_mod_cast c1
  push_cast at c1'
  constructor
  · calc (TGATE_D180 : ℝ) * ((gNumD180 : ℝ) / gDenD180) * E * ((csNumD180 : ℝ) / csDenD180)
        = ((TGATE_D180 : ℝ) * ((gNumD180 : ℝ) / gDenD180) * ((csNumD180 : ℝ) / csDenD180)) * E := by ring
      _ ≤ ((TGATE_D180 : ℝ) * ((gNumD180 : ℝ) / gDenD180) * ((csNumD180 : ℝ) / csDenD180)) *
            ((395198418121460 : ℝ) / SCALE) := mul_le_mul_of_nonneg_left hE hK
      _ = ((TGATE_D180 : ℝ) * gNumD180 * 395198418121460 * csNumD180) / (gDenD180 * SCALE * csDenD180) := by
          field_simp
      _ ≤ (200000000 : ℝ) / (10 ^ 8 * 2 ^ 129) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      _ = (200000000 / 10 ^ 8 : ℝ) / 2 ^ 129 := by rw [div_div]
  · have c2' : ((200000000 * allowDenD180 : ℕ) : ℝ) ≤ ((allowNumD180 * 10 ^ 8 : ℕ) : ℝ) := by exact_mod_cast c2
    push_cast at c2'
    rw [div_le_div_iff₀ (by positivity) haD]
    linarith

/-- **RT3-B bonus for `S = 2,900 B` (it34).** -/
theorem convolved_occupancy_It34 {Ξ : Type*} [Fintype Ξ] (π : ℕ → Ξ → ℝ) (K : ℕ → Ξ → ℕ) (Q : ℕ) (q : ℝ)
    (hK : ∀ b, AdaptiveEarlyHitBound (π b) (K b) Q q) (hQq : (Q : ℝ) * q ≤ 2 ^ 31 / instIt34)
    (C : ℕ → ℝ) (hC : Monotone C) (hC0 : ∀ x, 0 ≤ C x) (hC1 : ∀ x, C x ≤ 1) (hCz : C 0 = 0)
    (hCub : ∀ x, 1 ≤ x → x ≤ 100 → C x ≤ (clampedC160 fuIt34 x : ℝ) / SCALE) :
    ∑ b ∈ range (LIFE + 1), binomPmf (1 / instIt34) LIFE b * ∑ ξ, π b ξ * C (b + K b ξ) ≤
      (159902543388440 : ℝ) / SCALE := by
  have h := convolved_occupancy instIt34 (by decide +kernel) (by decide +kernel) CsIt34 (by decide +kernel)
    π K Q q hK hQq C hC hC0 hC1 hCz (fun x h1 h2 => by rw [← clampedC160_It34_eq x h1 h2]; exact hCub x h1 h2)
  rwa [evalTotConv_It34, Nat.cast_ofNat] at h

/-- **E[cov] for it34**: `p_acc·E[C(L)] ≤` the max-form allowance `≤ 0.7839u`. -/
theorem cov_le_allow_It34 (E : ℝ) (hE : E ≤ (159902543388440 : ℝ) / SCALE) :
    (TGATE_It34 : ℝ) * ((gNumIt34 : ℝ) / gDenIt34) * E ≤ ((allowNumIt34 : ℝ) / allowDenIt34) / 2 ^ 129 ∧
      (allowNumIt34 : ℝ) / allowDenIt34 ≤ 7839 / 10 ^ 4 := by
  obtain ⟨c1, c2⟩ := occ_nat_cert_It34
  have hS := SCALE_pos
  have hgD : (0 : ℝ) < gDenIt34 := by unfold gDenIt34; norm_num
  have haD : (0 : ℝ) < allowDenIt34 := by unfold allowDenIt34; norm_num
  have hK : (0 : ℝ) ≤ (TGATE_It34 : ℝ) * ((gNumIt34 : ℝ) / gDenIt34) := by positivity
  have c1' : ((TGATE_It34 * gNumIt34 * 159902543388440 : ℕ) : ℝ) * ((allowDenIt34 * 2 ^ 129 : ℕ) : ℝ) ≤
      ((allowNumIt34 : ℕ) : ℝ) * ((gDenIt34 * SCALE : ℕ) : ℝ) := by exact_mod_cast c1
  push_cast at c1'
  constructor
  · calc (TGATE_It34 : ℝ) * ((gNumIt34 : ℝ) / gDenIt34) * E
        ≤ (TGATE_It34 : ℝ) * ((gNumIt34 : ℝ) / gDenIt34) * ((159902543388440 : ℝ) / SCALE) :=
          mul_le_mul_of_nonneg_left hE hK
      _ = ((TGATE_It34 : ℝ) * gNumIt34 * 159902543388440) / (gDenIt34 * SCALE) := by field_simp
      _ ≤ (allowNumIt34 : ℝ) / (allowDenIt34 * 2 ^ 129) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      _ = ((allowNumIt34 : ℝ) / allowDenIt34) / 2 ^ 129 := by rw [div_div]
  · have c2' : ((allowNumIt34 * 10 ^ 4 : ℕ) : ℝ) ≤ ((7839 * allowDenIt34 : ℕ) : ℝ) := by exact_mod_cast c2
    push_cast at c2'
    rw [div_le_div_iff₀ haD (by positivity)]
    linarith

/-! ## 9. End to end: RT3-A (`AdaptivePoissonDom`) feeding RT3-B with no glue -/

open ShrincsGolfCandidate.Bgs4.Ext2899.AdaptivePoissonDom
  (GTree Ans νA P0 qb earlyHitsL adaptiveEarlyHitBound_game Qq_le_design)

/-- **RT3 for `S = 2,899 B`, end to end.** `R` ranges over a group of order `2^97` (counter mode with step `d`,
    trial cap `T`). An accepted digest's instance label is uniform over the `inst_cov = 111669149280` instances that
    survive path rejection (`PR = 2^-30`), independent of the acceptance pattern; `p` is the overall acceptance
    probability. For every base count `b` the adversary is an arbitrary adaptive game tree `t b` (it may depend on
    everything it saw of the base tape) making at most `Q ≤ 2^127` `H_msg` queries; `X` is the target's instance.
    Then the expected clamped coverage under `L = L_base + L_early(X)` is at most `evalTotConv = 2^-112.6092`. -/
theorem rt3_end_to_end_D180 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hG : Fintype.card G = 2 ^ 97) (d : G) (T : ℕ) {M : Type*} [Fintype M] [DecidableEq M] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (X : Fin instCovD180) (t : ℕ → GTree M G (Ans instCovD180)) {Q : ℕ}
    (hQ : Q ≤ 2 ^ 127) (hqb : ∀ b, qb (t b) ≤ Q)
    (C : ℕ → ℝ) (hC : Monotone C) (hC0 : ∀ x, 0 ≤ C x) (hC1 : ∀ x, C x ≤ 1) (hCz : C 0 = 0)
    (hCub : ∀ x, 1 ≤ x → x ≤ 100 → C x ≤ (D180.Occ.clampedC160 x : ℝ) / SCALE) :
    ∑ b ∈ range (LIFE + 1), binomPmf (1 / instCovD180) LIFE b *
        ∑ ξ, P0 (νA p instCovD180) ξ * C (b + earlyHitsL d T {X} (t b) ξ) ≤ (395198418121460 : ℝ) / SCALE := by
  have hn : 0 < instCovD180 := by decide +kernel
  have hL : ({X} : Finset (Fin instCovD180)).card = 1 := card_singleton X
  have hK := fun b => adaptiveEarlyHitBound_game d T {X} hn hp0 hp1 (t b) (hqb b)
  exact convolved_occupancy_D180 _ _ Q _ hK (Qq_le_design {X} hQ hp0 hn hG hL) C hC hC0 hC1 hCz hCub

end

end ShrincsGolfCandidate.Bgs4.Ext2899.ConvOcc
