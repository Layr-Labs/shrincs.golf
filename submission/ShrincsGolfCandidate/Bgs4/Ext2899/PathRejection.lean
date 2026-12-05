import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# EXT-4 `PathRejection`: path rejection `PR 2^-30` keeps completeness and soundness

Model (matches `wave_e_linear/wel.py` / `wave_e_redteam/wel_mf.py`, `pr = 30`):
the honest signer draws `H_msg` trials `ω ~ μ` (counter `< M_FTS`: `2^27` for `8L4` designs, `2^25` for
`9L5-2883`) and **accepts** a trial iff the digest is good (probability `p_acc`) **and** its hypertree
path passes (`d = 4` WOTS counter searches, each failing with probability `≤ 2^-30`, so a good digest's
path fails with probability `≤ δ = 4 / 2^30`). On reject it retries with the next counter.

1. **Retry law** (`retry_none`, `retry_some`, `retry_some_eq_of_eq`): `retry μ P k` (at most `k` trials) fails
   with probability exactly `q^k`, `q = μ{¬P}`, and outputs `ω` with probability `1_P(ω) · μ ω · Σ_{i<k} q^i`.
   So the output, given success, is `μ` conditioned on `P` (for uniform `μ`: uniform on `P`, every accepted
   outcome has the same probability). This is the conditioned / retried sampling equivalence: an adversary who
   sees the signatures sees i.i.d. draws of `μ | P`, whatever the retry count.
2. **Completeness** (`pr_completeness` for `2^27` trials and `pr_completeness_2883` for `2^25` trials):
   for `9L5-2883` (`BGS_R = 9`, `BGS_L = 5`, `BGS_N = 6804`, `BGS_NP = 2300`, `T_GATE = 15460000`, `BGS_Q5 = 286`,
   `BGS_Q4 = 659186`, `HT_INST = 112206020608`), `p_acc ≥ 1.50 · 2^-17 ≥ 1.49 · 2^-17` (`pacc150_D180_2883`,
   `pacc_D180_2883`) and with `δ ≤ 4 / 2^30` and `M_FTS = 2^25` trials, `2^256 · (1 - s)^(2^25) ≤ 2^-256 ≤ 2^-128`.
3. **Soundness** (`binAvg_mono_p`, `binAvg_inst_mono`): rejecting the bad paths leaves the accepted digests
   uniform on the surviving instances (retry law), `m ≥ inst_cov = ⌊inst (1 - δ)⌋` of them (`112206020190` for
   `9L5-2883`). The load at a surviving instance is `Bin(n, 1/m)`, and for every monotone coverage bound `f`,
   `E_{Bin(n, 1/m)} f ≤ E_{Bin(n, 1/inst_cov)} f`. So evaluating the occupancy certificate at `inst_cov`
   (what `BgsOccupancy*_*.lean` do) is sound under path rejection. The `1/(1-δ)` density bound
   (`cond_density_le`) covers the conditioning on the target side (`covscale` in the evaluators).

No `sorry`, no `admit`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.PathRejection

open scoped ENNReal BigOperators

/-! ### 1. Retry law -/

section Retry

variable {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (P : Ω → Prop) [DecidablePred P]

/-- At most `k` trials of `μ`; output the first trial satisfying `P`, or `none`. -/
noncomputable def retry : ℕ → PMF (Option Ω)
  | 0 => PMF.pure none
  | k + 1 => μ.bind fun ω => if P ω then PMF.pure (some ω) else retry k

/-- Rejection mass `q = μ{¬P}`. -/
noncomputable def rejMass : ℝ≥0∞ := ∑ ω, if P ω then 0 else μ ω

theorem retry_none (k : ℕ) : retry μ P k none = rejMass μ P ^ k := by
  induction k with
  | zero => simp [retry]
  | succ k ih =>
    rw [retry, PMF.bind_apply, tsum_fintype, pow_succ]
    have hterm : ∀ ω, μ ω * (if P ω then PMF.pure (some ω) else retry μ P k) none =
        (if P ω then 0 else μ ω) * rejMass μ P ^ k := by
      intro ω; by_cases h : P ω <;> simp [h, ih]
    rw [Finset.sum_congr rfl (fun ω _ => hterm ω), ← Finset.sum_mul, mul_comm]
    rfl

theorem retry_some (k : ℕ) (ω : Ω) :
    retry μ P k (some ω) = (if P ω then μ ω else 0) * ∑ i ∈ Finset.range k, rejMass μ P ^ i := by
  classical
  induction k with
  | zero => simp [retry]
  | succ k ih =>
    rw [retry, PMF.bind_apply, tsum_fintype]
    have hsplit : ∀ ω' : Ω, μ ω' * (if P ω' then PMF.pure (some ω') else retry μ P k) (some ω) =
        (if ω' = ω then (if P ω then μ ω else 0) else 0) +
          (if P ω' then 0 else μ ω') * retry μ P k (some ω) := by
      intro ω'
      by_cases hp : P ω' <;> by_cases he : ω' = ω
      · subst he; simp [hp]
      · have hne : (some ω : Option Ω) ≠ some ω' := fun h => he (Option.some_injective _ h).symm
        simp [hp, he, PMF.pure_apply, hne]
      · subst he; simp [hp]
      · simp [hp, he]
    rw [Finset.sum_congr rfl (fun ω' _ => hsplit ω'), Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← Finset.sum_mul, ih, show (∑ x, if P x then 0 else μ x) = rejMass μ P from rfl,
      Finset.sum_range_succ', pow_zero, mul_add, mul_one, add_comm]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; rw [pow_succ]; ring

/-- Conditioned-sampling equivalence: accepted outcomes of equal `μ`-weight are output with equal
    probability (for uniform `μ`: the output given success is uniform on `{P}`), for every trial budget. -/
theorem retry_some_eq_of_eq (k : ℕ) {ω₁ ω₂ : Ω} (h₁ : P ω₁) (h₂ : P ω₂) (hμ : μ ω₁ = μ ω₂) :
    retry μ P k (some ω₁) = retry μ P k (some ω₂) := by
  rw [retry_some, retry_some, if_pos h₁, if_pos h₂, hμ]

/-- Rejected outcomes are never output. -/
theorem retry_some_rejected (k : ℕ) {ω : Ω} (h : ¬ P ω) : retry μ P k (some ω) = 0 := by
  rw [retry_some, if_neg h, zero_mul]

end Retry

/-! ### 2. Completeness: `2^256 (1 - s)^(2^27) ≤ 2^-384` -/

/-- Finite-sum form: `s = Σ_d μ d · 1_good(d) · (1 - fail d)` with `fail d ≤ δ` gives `s ≥ p (1 - δ)`. -/
theorem trial_success_sum {D : Type*} [Fintype D] (μ good fail : D → ℝ) (δ : ℝ)
    (hμ : ∀ d, 0 ≤ μ d) (hg : ∀ d, 0 ≤ good d) (hf : ∀ d, fail d ≤ δ) :
    (∑ d, μ d * good d) * (1 - δ) ≤ ∑ d, μ d * good d * (1 - fail d) := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum; intro d _
  exact mul_le_mul_of_nonneg_left (by linarith [hf d]) (mul_nonneg (hμ d) (hg d))

theorem pr_completeness {s : ℝ} (hs0 : (1 / 2 ^ 17 : ℝ) * (1 - 4 / 2 ^ 30) ≤ s) (hs1 : s ≤ 1) :
    (2 : ℝ) ^ 256 * (1 - s) ^ (2 ^ 27) ≤ 1 / 2 ^ 384 := by
  have hsn : (1000 : ℝ) ≤ s * 2 ^ 27 := by
    have : (1000 : ℝ) ≤ (1 / 2 ^ 17 : ℝ) * (1 - 4 / 2 ^ 30) * 2 ^ 27 := by norm_num
    nlinarith
  have h1 : (1 - s) ^ (2 ^ 27) ≤ Real.exp (-s) ^ (2 ^ 27) :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-s)]) _
  have h2 : Real.exp (-s) ^ (2 ^ 27) = Real.exp (-(s * 2 ^ 27)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h3 : Real.exp (-(s * 2 ^ 27)) ≤ Real.exp (-1000) := Real.exp_le_exp.mpr (by linarith)
  have h4 : (2 : ℝ) ^ 1000 ≤ Real.exp 1000 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (2 : ℝ) ^ 1000 ≤ Real.exp 1 ^ 1000 := pow_le_pow_left₀ (by norm_num) he _
      _ = Real.exp 1000 := by rw [← Real.exp_nat_mul]; norm_num
  have h5 : Real.exp (-1000) ≤ 1 / 2 ^ 1000 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) h4
  calc (2 : ℝ) ^ 256 * (1 - s) ^ (2 ^ 27)
      ≤ 2 ^ 256 * (1 / 2 ^ 1000) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact h1.trans (h2.le.trans (h3.trans h5))
    _ = ((2 : ℝ) ^ 744)⁻¹ := by
        rw [show (1000 : ℕ) = 256 + 744 from rfl, pow_add, one_div, mul_inv, ← mul_assoc,
          mul_inv_cancel₀ (by positivity), one_mul]
    _ ≤ 1 / 2 ^ 384 := by
        rw [one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

theorem completeness_le_2pow128 : (1 / 2 ^ 384 : ℝ) ≤ 1 / 2 ^ 128 :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- `9L5-2883` completeness (`M_FTS = 2^25`, `p_acc ≥ 1.49 · 2^-17`, `δ ≤ 4 / 2^30`):
    `2^256 · (1 - s)^(2^25) ≤ 2^-256 ≤ 2^-128`. -/
theorem pr_completeness_2883 {s : ℝ}
    (hs0 : (149 / 100 : ℝ) / 2 ^ 17 * (1 - 4 / 2 ^ 30) ≤ s) (hs1 : s ≤ 1) :
    (2 : ℝ) ^ 256 * (1 - s) ^ (2 ^ 25) ≤ 1 / 2 ^ 256 := by
  have hsn : (381 : ℝ) ≤ s * 2 ^ 25 := by
    have : (381 : ℝ) ≤ (149 / 100 : ℝ) / 2 ^ 17 * (1 - 4 / 2 ^ 30) * 2 ^ 25 := by norm_num
    nlinarith
  have h1 : (1 - s) ^ (2 ^ 25) ≤ Real.exp (-s) ^ (2 ^ 25) :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-s)]) _
  have h2 : Real.exp (-s) ^ (2 ^ 25) = Real.exp (-(s * 2 ^ 25)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h3 : Real.exp (-(s * 2 ^ 25)) ≤ Real.exp (-381) := Real.exp_le_exp.mpr (by linarith)
  have hl2 := Real.log_two_lt_d9
  have h256eq : (2 : ℝ) ^ 256 = Real.exp (256 * Real.log 2) := by
    rw [show (256 : ℝ) * Real.log 2 = ((256 : ℕ) : ℝ) * Real.log 2 by norm_num,
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hinv256 : Real.exp (-(256 * Real.log 2)) = 1 / 2 ^ 256 := by
    rw [Real.exp_neg, ← h256eq, one_div]
  calc (2 : ℝ) ^ 256 * (1 - s) ^ (2 ^ 25)
      ≤ 2 ^ 256 * Real.exp (-381) :=
        mul_le_mul_of_nonneg_left (h1.trans (h2.le.trans h3)) (by positivity)
    _ = Real.exp (256 * Real.log 2 - 381) := by
        rw [h256eq, ← Real.exp_add, sub_eq_add_neg]
    _ ≤ Real.exp (-(256 * Real.log 2)) := by
        apply Real.exp_le_exp.mpr; norm_num at hl2; linarith
    _ = 1 / 2 ^ 256 := hinv256

theorem completeness_2883_le_2pow128 : (1 / 2 ^ 256 : ℝ) ≤ 1 / 2 ^ 128 :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- `p_acc` lower bounds for `bgs9l5-2883` (`9L5` Butterfly):
    `p_acc = T_GATE · (Q5 · N'^5) · (Q4 · N'^4) · inst / 2^205`
    (`T_GATE = 15460000`, `Q5 = 286`, `Q4 = 659186`, `N' = 2300`, `inst = 512·512·1024·418`). -/
theorem pacc_D180_2883 :
    2 ^ 205 ≤ 2 ^ 17 * (15460000 * (286 * 2300 ^ 5) * (659186 * 2300 ^ 4) * (512 * 512 * 1024 * 418)) := by
  decide +kernel

theorem pacc150_D180_2883 :
    150 * 2 ^ 205 ≤ 100 * 2 ^ 17 * (15460000 * (286 * 2300 ^ 5) * (659186 * 2300 ^ 4) * (512 * 512 * 1024 * 418)) := by
  decide +kernel

/-- Legacy `p_acc ≥ 2^-17` checks for the three EXT-4 `8L4` designs. -/
theorem pacc_D180_2904 :
    2 ^ (128 + 37 + 41) ≤ 2 ^ 17 * (31329704 * (22483 * 5352 ^ 4) ^ 2 * (512 * 512 * 1024 * 416)) := by
  decide +kernel

theorem pacc_D180_2899 :
    2 ^ (128 + 37 + 41) ≤ 2 ^ 17 * (30883669 * (22483 * 5352 ^ 4) ^ 2 * (512 * 512 * 1024 * 416)) := by
  decide +kernel

theorem pacc_U3_2909 :
    2 ^ (128 + 37 + 41) ≤ 2 ^ 17 * (30396364 * (11950 * 6268 ^ 4) ^ 2 * (512 * 512 * 1008 * 416)) := by
  decide +kernel

/-- The design-level completeness statement, from a `Nat` `p_acc` certificate of the form above. -/
theorem pr_completeness_of_pacc {num den : ℕ} (hden : 0 < den) (hcert : den ≤ 2 ^ 17 * num) (hle : num ≤ den)
    {δ s : ℝ} (_hδ0 : 0 ≤ δ) (hδ : δ ≤ 4 / 2 ^ 30) (hs : (num / den : ℝ) * (1 - δ) ≤ s) (hs1 : s ≤ 1) :
    (2 : ℝ) ^ 256 * (1 - s) ^ (2 ^ 27) ≤ 1 / 2 ^ 384 := by
  apply pr_completeness _ hs1
  have hp : (1 / 2 ^ 17 : ℝ) ≤ (num / den : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hden)]
    have : (den : ℝ) ≤ 2 ^ 17 * num := by exact_mod_cast hcert
    linarith
  have hp1 : (num / den : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hden)]; exact_mod_cast hle
  calc (1 / 2 ^ 17 : ℝ) * (1 - 4 / 2 ^ 30) ≤ (num / den : ℝ) * (1 - δ) := by
        apply mul_le_mul hp (by linarith) (by norm_num) (by positivity)
    _ ≤ s := hs

/-- The `9L5-2883` completeness statement (`2^25` trials), from a `Nat` `p_acc` certificate `1.49 · 2^-17`. -/
theorem pr_completeness_of_pacc_2883 {num den : ℕ} (hden : 0 < den)
    (hcert : 149 * den ≤ 100 * 2 ^ 17 * num) (hle : num ≤ den)
    {δ s : ℝ} (_hδ0 : 0 ≤ δ) (hδ : δ ≤ 4 / 2 ^ 30) (hs : (num / den : ℝ) * (1 - δ) ≤ s) (hs1 : s ≤ 1) :
    (2 : ℝ) ^ 256 * (1 - s) ^ (2 ^ 25) ≤ 1 / 2 ^ 256 := by
  apply pr_completeness_2883 _ hs1
  have hp : (149 / 100 : ℝ) / 2 ^ 17 ≤ (num / den : ℝ) := by
    have hden' : (0 : ℝ) < den := by exact_mod_cast hden
    have hc' : (149 : ℝ) * den ≤ 100 * 2 ^ 17 * num := by exact_mod_cast hcert
    rw [div_div, div_le_div_iff₀ (by positivity) hden']
    linarith
  have _ : (num / den : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hden)]; exact_mod_cast hle
  calc (149 / 100 : ℝ) / 2 ^ 17 * (1 - 4 / 2 ^ 30) ≤ (num / den : ℝ) * (1 - δ) := by
        apply mul_le_mul hp (by linarith) (by norm_num) (by positivity)
    _ ≤ s := hs

/-! ### 3. Soundness: binomial load dominance and the conditional density bound -/

/-- Exact `Bin(n, p)` expectation in `ℚ` (same recursion as `BgsOccupancy.average`). -/
def binAvg (p : ℚ) : ℕ → (ℕ → ℚ) → ℚ
  | 0, f => f 0
  | n + 1, f => (1 - p) * binAvg p n f + p * binAvg p n (fun r => f (r + 1))

theorem binAvg_add (p : ℚ) (n : ℕ) (f g : ℕ → ℚ) :
    binAvg p n (fun r => f r + g r) = binAvg p n f + binAvg p n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [binAvg, ih]; ring

theorem binAvg_smul (p c : ℚ) (n : ℕ) (f : ℕ → ℚ) :
    binAvg p n (fun r => c * f r) = c * binAvg p n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [binAvg, ih]; ring

theorem binAvg_mono {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ) {f g : ℕ → ℚ}
    (h : ∀ r, f r ≤ g r) : binAvg p n f ≤ binAvg p n g := by
  induction n generalizing f g with
  | zero => exact h 0
  | succ n ih =>
    simp only [binAvg]
    have h1 := ih h
    have h2 := ih (f := fun r => f (r + 1)) (g := fun r => g (r + 1)) (fun r => h (r + 1))
    nlinarith

/-- One more trial, folded into the integrand: `Bin(n+1, p) = Bin(n, p) + Bernoulli(p)`. -/
theorem binAvg_succ_fold (p : ℚ) (n : ℕ) (f : ℕ → ℚ) :
    binAvg p (n + 1) f = binAvg p n (fun r => (1 - p) * f r + p * f (r + 1)) := by
  rw [binAvg, binAvg_add, binAvg_smul, binAvg_smul]

/-- **Stochastic dominance**: for monotone `f`, `E_{Bin(n,p)} f ≤ E_{Bin(n,p')} f` when `p ≤ p'`. -/
theorem binAvg_mono_p {p p' : ℚ} (hp : 0 ≤ p) (hpp : p ≤ p') (hp' : p' ≤ 1) :
    ∀ (n : ℕ) (f : ℕ → ℚ), Monotone f → binAvg p n f ≤ binAvg p' n f := by
  intro n
  induction n with
  | zero => intro f _; exact le_rfl
  | succ n ih =>
    intro f hf
    rw [binAvg_succ_fold, binAvg_succ_fold]
    have hmon : Monotone fun r => (1 - p) * f r + p * f (r + 1) := by
      intro a b hab
      have h1 := hf hab
      have h2 := hf (Nat.succ_le_succ hab)
      nlinarith
    refine (ih _ hmon).trans (binAvg_mono (le_trans hp hpp) hp' n fun r => ?_)
    have := hf (Nat.le_succ r)
    nlinarith

/-- PR soundness for the load: at least `m0` surviving instances, each a uniform target, means the
    per-instance load `Bin(n, 1/m)` is dominated by `Bin(n, 1/m0)` for every monotone coverage bound. -/
theorem binAvg_inst_mono {m0 m : ℕ} (hm0 : 0 < m0) (hm : m0 ≤ m) (n : ℕ) (f : ℕ → ℚ) (hf : Monotone f) :
    binAvg (1 / m) n f ≤ binAvg (1 / m0) n f := by
  have hm0q : (0 : ℚ) < m0 := by exact_mod_cast hm0
  have hmq : (m0 : ℚ) ≤ m := by exact_mod_cast hm
  apply binAvg_mono_p (by positivity) _ _ n f hf
  · exact one_div_le_one_div_of_le hm0q hmq
  · rw [div_le_one hm0q]; exact_mod_cast hm0

/-- Conditioning a law on an event of mass `≥ 1 - δ` inflates every probability by at most `1/(1-δ)`. -/
theorem cond_density_le {w wA δ : ℚ} (hw : 0 ≤ w) (hδ : δ < 1) (hA : 1 - δ ≤ wA) :
    w / wA ≤ w / (1 - δ) :=
  div_le_div_of_nonneg_left hw (by linarith) hA

/-- The surviving instance count used by the occupancy certificates: `⌊inst (1 - 4/2^30)⌋`.
    For `9L5-2883` (`HT_INST = 512·512·1024·418 = 112206020608`), `inst_cov = 112206020190`. -/
theorem inst_cov_D180 : (112206020190 : ℚ) ≤ 112206020608 * (1 - 4 / 2 ^ 30) := by norm_num
theorem inst_cov_D180_floor : 112206020608 * (1 - 4 / 2 ^ 30 : ℚ) < 112206020191 := by norm_num
theorem inst_cov_D180_2883 : (112206020190 : ℚ) ≤ 112206020608 * (1 - 4 / 2 ^ 30) := inst_cov_D180
theorem inst_cov_D180_2883_floor : 112206020608 * (1 - 4 / 2 ^ 30 : ℚ) < 112206020191 := inst_cov_D180_floor
theorem inst_cov_U3 : (109924318822 : ℚ) ≤ 109924319232 * (1 - 4 / 2 ^ 30) := by norm_num
theorem inst_cov_U3_floor : 109924319232 * (1 - 4 / 2 ^ 30 : ℚ) < 109924318823 := by norm_num

end ShrincsGolfCandidate.Bgs4.Ext2899.PathRejection

#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.PathRejection.retry_none
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.PathRejection.retry_some
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.PathRejection.retry_some_eq_of_eq
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.PathRejection.pr_completeness
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.PathRejection.pr_completeness_2883
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.PathRejection.pr_completeness_of_pacc
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.PathRejection.pr_completeness_of_pacc_2883
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.PathRejection.pacc_D180_2883
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.PathRejection.pacc150_D180_2883
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.PathRejection.inst_cov_D180
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.PathRejection.binAvg_mono_p
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.PathRejection.binAvg_inst_mono
