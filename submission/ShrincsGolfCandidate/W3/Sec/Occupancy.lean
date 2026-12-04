import ShrincsGolfCandidate.W3.Sec.FtsCoverage
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Wave 3 Adaptive CPORS+FP Occupancy & Chain-Height Concentration (`B2`, `S = 3,939 B`)

Proves that for ANY `idxDist : ProbComp CporsIdx` with `[NeverFail idxDist]` (in particular,
the exact conditional distribution on `{idx | distinct idx ∧ octSize idx ≤ 92}`):
`expectedValue (sampleDigestTape idxDist N_LIFE) surplus ≤ Q_KG * (2 ^ 254)⁻¹`.

Proof architecture (clean-room, zero negative-association axioms, zero convolution DP):
1. **Poissonization (`N ~ Poi(2^40 + 2^21)`):** 1-line Chebyshev (`Var(N) = μ < 2^41 < (2^21)^2 / 2`)
   gives `Pr[N ≥ 2^40] ≥ 1/2`, and monotonicity of `surplusReal` in tape length gives
   `E_{2^40}[surplus] ≤ 2 * E_{Poi(μ)}[surplus]`.
2. **Exact Poisson thinning across `2^43` positions** via Pascal's identity + Cauchy product
   (`tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm`) by induction on `S : Finset Pos`.
3. **Head (`r = 1..23`) vs Tail (`r ≥ 24`) split:**
   - Head: `max 0 (H - T) ≤ (e * L)⁻¹ * exp(L * (H - T))` at `L = 215 / threshReal`, using
     1-line convexity for `r = 1..21` and 1-threshold Hoeffding (`z = 15/16`) for `r = 22, 23`.
   - Mid-tail (`r = 24..41`): exact `expected_bucketCover_le` (`≤ w0 r * (3/4)^9`).
   - Far-tail (`r ≥ 42`): `bucketCover ≤ 1` + geometric Poisson decay (`< 2^-295`).
-/

namespace ShrincsGolfCandidate.W3.Sec.Occupancy

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.W3.Sec.Advance
open ShrincsGolfCandidate.W3.Sec.FtsCoverage
open scoped ENNReal BigOperators
set_option linter.constructorNameAsVariable false

/-! ### 1. Pre-Sampled Digest Tape & Bounded Real Expectation -/

/-- Sample one `(pos, idx, h)` row with uniform `pos : Pos`, `idx ← idxDist`, uniform `h : CporsH`. -/
def sampleDigestRow (idxDist : ProbComp CporsIdx) : ProbComp DigestRow := do
  let p ← ($ᵗ Pos : ProbComp Pos)
  let s ← idxDist
  let h ← ($ᵗ CporsH : ProbComp CporsH)
  pure (p, s, h)

/-- Sample `n` i.i.d. `(pos, idx, h)` rows. -/
def sampleDigestTape (idxDist : ProbComp CporsIdx) : Nat → ProbComp DigestTape
  | 0 => pure []
  | n + 1 => do
      let r ← sampleDigestRow idxDist
      let rest ← sampleDigestTape idxDist n
      pure (r :: rest)

theorem sampleDigestTape_length {idxDist : ProbComp CporsIdx} {n : Nat} {t : DigestTape}
    (ht : t ∈ support (sampleDigestTape idxDist n)) : t.length = n := by
  induction n generalizing t with
  | zero => simpa [sampleDigestTape] using ht
  | succ n ih =>
      rw [sampleDigestTape, mem_support_bind_iff] at ht
      obtain ⟨r, _, ht⟩ := ht
      rw [mem_support_bind_iff] at ht
      obtain ⟨rest, hr, ht⟩ := ht
      simp only [mem_support_pure_iff] at ht
      subst t
      simp [ih hr]

/-- Real-valued expectation of a bounded nonnegative function on a `ProbComp`. -/
noncomputable def expReal {α : Type} (p : ProbComp α) (g : α → ℝ) : ℝ :=
  (expectedValue p (fun a => ENNReal.ofReal (g a))).toReal

private theorem expectedValue_ne_top_of_bound {α : Type} (p : ProbComp α) {g : α → ℝ} {B : ℝ}
    (hB : ∀ a, g a ≤ B) :
    expectedValue p (fun a => ENNReal.ofReal (g a)) ≠ ⊤ := by
  have hle : expectedValue p (fun a => ENNReal.ofReal (g a)) ≤ ENNReal.ofReal B :=
    expectedValue_le_of_support (fun a _ => ENNReal.ofReal_le_ofReal (hB a))
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

theorem expReal_nonneg {α : Type} (p : ProbComp α) (g : α → ℝ) : 0 ≤ expReal p g :=
  ENNReal.toReal_nonneg

theorem expReal_mono {α : Type} (p : ProbComp α) {g₁ g₂ : α → ℝ} {B : ℝ}
    (h12 : ∀ a, g₁ a ≤ g₂ a) (hB : ∀ a, g₂ a ≤ B) :
    expReal p g₁ ≤ expReal p g₂ := by
  unfold expReal
  exact ENNReal.toReal_mono (expectedValue_ne_top_of_bound p hB)
    (expectedValue_mono p fun a => ENNReal.ofReal_le_ofReal (h12 a))

theorem expReal_const {α : Type} (p : ProbComp α) [NeverFail p] {c : ℝ} (hc : 0 ≤ c) :
    expReal p (fun _ => c) = c := by
  unfold expReal
  rw [expectedValue_const probFailure_eq_zero, ENNReal.toReal_ofReal hc]

theorem expReal_le_const {α : Type} (p : ProbComp α) [NeverFail p] {g : α → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ a, g a ≤ B) :
    expReal p g ≤ B := by
  calc expReal p g ≤ expReal p (fun _ => B) := expReal_mono p hB (fun _ => le_rfl)
    _ = B := expReal_const p hB0

theorem expReal_add {α : Type} (p : ProbComp α) {g₁ g₂ : α → ℝ} {B₁ B₂ : ℝ}
    (hnn1 : ∀ a, 0 ≤ g₁ a) (hnn2 : ∀ a, 0 ≤ g₂ a)
    (hB1 : ∀ a, g₁ a ≤ B₁) (hB2 : ∀ a, g₂ a ≤ B₂) :
    expReal p (fun a => g₁ a + g₂ a) = expReal p g₁ + expReal p g₂ := by
  unfold expReal
  have hfun : (fun a => ENNReal.ofReal (g₁ a + g₂ a)) =
      (fun a => ENNReal.ofReal (g₁ a) + ENNReal.ofReal (g₂ a)) := by
    funext a; exact ENNReal.ofReal_add (hnn1 a) (hnn2 a)
  rw [hfun, expectedValue_add,
    ENNReal.toReal_add (expectedValue_ne_top_of_bound p hB1) (expectedValue_ne_top_of_bound p hB2)]

theorem expReal_const_mul {α : Type} (p : ProbComp α) {c : ℝ} (hc : 0 ≤ c) {g : α → ℝ}
    (_hnn : ∀ a, 0 ≤ g a) :
    expReal p (fun a => c * g a) = c * expReal p g := by
  unfold expReal
  have hfun : (fun a => ENNReal.ofReal (c * g a)) =
      (fun a => ENNReal.ofReal (g a) * ENNReal.ofReal c) := by
    funext a; rw [ENNReal.ofReal_mul hc, mul_comm]
  rw [hfun, expectedValue_mul_const, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, mul_comm]

theorem expReal_sum {α ι : Type} [DecidableEq ι] (p : ProbComp α) (s : Finset ι) (g : ι → α → ℝ) {B : ℝ}
    (hnn : ∀ i ∈ s, ∀ a, 0 ≤ g i a) (hB : ∀ i ∈ s, ∀ a, g i a ≤ B) :
    expReal p (fun a => ∑ i ∈ s, g i a) = ∑ i ∈ s, expReal p (g i) := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, expReal, ENNReal.ofReal_zero]
      have h0 : expectedValue p (fun _ => (0 : ENNReal)) = 0 := by
        unfold expectedValue; simp
      simp [h0]
  | @insert i s hi ih =>
      have hfun : (fun a => ∑ j ∈ insert i s, g j a) =
          (fun a => g i a + ∑ j ∈ s, g j a) := by
        funext a; exact Finset.sum_insert hi
      rw [hfun, Finset.sum_insert hi,
        expReal_add p (hnn i (Finset.mem_insert_self i s))
          (fun a => Finset.sum_nonneg fun j hj => hnn j (Finset.mem_insert_of_mem hj) a)
          (hB i (Finset.mem_insert_self i s))
          (fun a => (Finset.sum_le_sum fun j hj => hB j (Finset.mem_insert_of_mem hj) a).trans_eq
            (by simp : ∑ _j ∈ s, B = (s.card : ℝ) * B)),
        ih (fun j hj => hnn j (Finset.mem_insert_of_mem hj))
           (fun j hj => hB j (Finset.mem_insert_of_mem hj))]

theorem expReal_bind {α β : Type} (p : ProbComp α) (q : α → ProbComp β) {g : β → ℝ} {B : ℝ}
    (hB : ∀ b, g b ≤ B) :
    expReal (p >>= q) g = expReal p (fun a => expReal (q a) g) := by
  unfold expReal
  rw [expectedValue_bind]
  congr 1; congr 1; funext a
  rw [ENNReal.ofReal_toReal (expectedValue_ne_top_of_bound (q a) hB)]

theorem expReal_pure {α : Type} (a : α) {g : α → ℝ} (hnn : 0 ≤ g a) :
    expReal (pure a : ProbComp α) g = g a := by
  unfold expReal
  rw [expectedValue_pure, ENNReal.toReal_ofReal hnn]

theorem expReal_uniformSample {α : Type} [Fintype α] [Nonempty α] [DecidableEq α] [SampleableType α] {g : α → ℝ}
    (hnn : ∀ a, 0 ≤ g a) :
    expReal ($ᵗ α : ProbComp α) g = (∑ a : α, g a) / (Fintype.card α : ℝ) := by
  unfold expReal
  change (∑' a : α, Pr[= a | ($ᵗ α : ProbComp α)] * ENNReal.ofReal (g a)).toReal = _
  rw [tsum_fintype]
  have hterm : ∀ a : α, Pr[= a | ($ᵗ α : ProbComp α)] * ENNReal.ofReal (g a) =
      ENNReal.ofReal (g a / (Fintype.card α : ℝ)) := by
    intro a
    rw [probOutput_uniformSample, ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos (α := α)),
      div_eq_mul_inv, mul_comm, ENNReal.ofReal_natCast]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => div_nonneg (hnn a) (by positivity)),
    ← Finset.sum_div, ENNReal.toReal_ofReal (div_nonneg (Finset.sum_nonneg fun a _ => hnn a) (by positivity))]

/-! ### 2. Boundedness & Monotonicity of `surplusReal` -/

private theorem card_bitvec_nat (n : Nat) : Fintype.card (BitVec n) = 2 ^ n := by simp

private theorem card_pos_nat : Fintype.card Pos = 2 ^ 43 := card_bitvec_nat 43

private theorem card_pos_real : (Fintype.card Pos : ℝ) = (2 : ℝ) ^ 43 := by
  rw [card_pos_nat, Nat.cast_pow, Nat.cast_ofNat]

theorem densityReal_le_one (t : DigestTape) : densityReal t ≤ 1 := by
  unfold densityReal
  have hsum : ∑ p : Pos, bucketCover (rowsAt t p) ≤ (2 : ℝ) ^ 43 := by
    calc ∑ p : Pos, bucketCover (rowsAt t p)
        ≤ ∑ _p : Pos, (1 : ℝ) := Finset.sum_le_sum fun p _ => bucketCover_le_one _
      _ = (Fintype.card Pos : ℝ) := by simp
      _ = (2 : ℝ) ^ 43 := card_pos_real
  calc (POW_THRESH : ℝ) / (2 : ℝ) ^ 16 / (2 : ℝ) ^ 43 * ∑ p : Pos, bucketCover (rowsAt t p)
      ≤ (POW_THRESH : ℝ) / (2 : ℝ) ^ 16 / (2 : ℝ) ^ 43 * (2 : ℝ) ^ 43 :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (POW_THRESH : ℝ) / (2 : ℝ) ^ 16 := by ring
    _ ≤ 1 := by unfold POW_THRESH; norm_num

theorem surplusReal_le_one (t : DigestTape) : surplusReal t ≤ 1 := by
  unfold surplusReal threshReal
  apply max_le (by norm_num)
  linarith [densityReal_le_one t, show (0 : ℝ) ≤ ((2 : ℝ) ^ 127)⁻¹ - ((2 : ℝ) ^ 132)⁻¹ by norm_num]

/-- Expected surplus is monotone non-decreasing in the tape length `n`. -/
theorem expReal_surplus_mono_len (idxDist : ProbComp CporsIdx) [NeverFail idxDist]
    {n m : Nat} (hnm : n ≤ m) :
    expReal (sampleDigestTape idxDist n) surplusReal ≤
      expReal (sampleDigestTape idxDist m) surplusReal := by
  induction hnm with
  | refl => exact le_rfl
  | @step k _ ih =>
      refine ih.trans ?_
      change expReal (sampleDigestTape idxDist k) surplusReal ≤
        expReal (sampleDigestRow idxDist >>= fun r =>
          sampleDigestTape idxDist k >>= fun rest => pure (r :: rest)) surplusReal
      rw [expReal_bind _ _ surplusReal_le_one]
      have hinner : ∀ r : DigestRow,
          expReal (sampleDigestTape idxDist k) surplusReal ≤
            expReal (sampleDigestTape idxDist k >>= fun rest => pure (r :: rest)) surplusReal := by
        intro r
        rw [expReal_bind _ _ surplusReal_le_one]
        apply expReal_mono _ _ (fun _ => by rw [expReal_pure _ (surplusReal_nonneg _)]; exact surplusReal_le_one _)
        intro rest
        rw [expReal_pure _ (surplusReal_nonneg _)]
        exact surplusReal_mono fun x hx => List.mem_cons_of_mem r hx
      have hconst : expReal (sampleDigestTape idxDist k) surplusReal =
          expReal (sampleDigestRow idxDist) (fun _ => expReal (sampleDigestTape idxDist k) surplusReal) :=
        (expReal_const _ (expReal_nonneg _ _)).symm
      rw [hconst]
      exact expReal_mono _ hinner (fun _ => expReal_le_const _ (by norm_num) surplusReal_le_one)

/-! ### 3. Poisson Weights, Chebyshev `Pr[Poi(μ) ≥ 2^40] ≥ 1/2`, and Poissonization -/

/-- Poisson probability mass `e^(-μ) * μ^n / n!`. -/
noncomputable def poiWeight (μ : ℝ) (n : Nat) : ℝ :=
  Real.exp (-μ) * μ ^ n / (Nat.factorial n : ℝ)

theorem poiWeight_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (n : Nat) : 0 ≤ poiWeight μ n := by
  unfold poiWeight; positivity

theorem hasSum_poiWeight (μ : ℝ) : HasSum (poiWeight μ) 1 := by
  have hexp : HasSum (fun n : Nat => μ ^ n / (Nat.factorial n : ℝ)) (Real.exp μ) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp μ
  have hmul := hexp.mul_left (Real.exp (-μ))
  have h1 : Real.exp (-μ) * Real.exp μ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [h1] at hmul
  have hfun : (fun n : Nat => Real.exp (-μ) * (μ ^ n / (Nat.factorial n : ℝ))) = poiWeight μ := by
    funext n; unfold poiWeight; ring
  rwa [hfun] at hmul

theorem summable_poiWeight (μ : ℝ) : Summable (poiWeight μ) :=
  (hasSum_poiWeight μ).summable

theorem summable_poiWeight_mul_bound {μ : ℝ} (hμ : 0 ≤ μ) {f : Nat → ℝ} {B : ℝ}
    (hf0 : ∀ n, 0 ≤ f n) (hfB : ∀ n, f n ≤ B) :
    Summable (fun n => poiWeight μ n * f n) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (poiWeight_nonneg hμ n) (hf0 n))
    (fun n => mul_le_mul_of_nonneg_left (hfB n) (poiWeight_nonneg hμ n))
    ((summable_poiWeight μ).mul_right B)

private theorem hasSum_poiWeight_mul_n (μ : ℝ) :
    HasSum (fun n : Nat => poiWeight μ n * (n : ℝ)) μ := by
  have h1 : HasSum (fun k : Nat => poiWeight μ k * μ) μ := by
    simpa using (hasSum_poiWeight μ).mul_right μ
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
  have hfun : (fun k : Nat => poiWeight μ k * μ) = (fun k : Nat => poiWeight μ (k + 1) * ((k + 1 : Nat) : ℝ)) := by
    funext k
    unfold poiWeight
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne]
  rwa [← hfun]

private theorem hasSum_poiWeight_mul_n_pred (μ : ℝ) :
    HasSum (fun n : Nat => poiWeight μ n * ((n : ℝ) * ((n : ℝ) - 1))) (μ ^ 2) := by
  have h1 : HasSum (fun k : Nat => poiWeight μ k * μ ^ 2) (μ ^ 2) := by
    simpa using (hasSum_poiWeight μ).mul_right (μ ^ 2)
  rw [← hasSum_nat_add_iff' 2]
  have hzero : ∑ i ∈ Finset.range 2, poiWeight μ i * ((i : ℝ) * ((i : ℝ) - 1)) = 0 := by
    simp [Finset.sum_range_succ]
  rw [hzero, sub_zero]
  have hfun : (fun k : Nat => poiWeight μ k * μ ^ 2) =
      (fun k : Nat => poiWeight μ (k + 2) * (((k + 2 : Nat) : ℝ) * (((k + 2 : Nat) : ℝ) - 1))) := by
    funext k
    unfold poiWeight
    rw [show k + 2 = (k + 1) + 1 by rfl, pow_succ, pow_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have hne1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hne2 : ((k : ℝ) + 1 + 1) ≠ 0 := by positivity
    field_simp [hne1, hne2]
    ring
  rwa [← hfun]

private theorem hasSum_poiWeight_var (μ : ℝ) :
    HasSum (fun n : Nat => poiWeight μ n * ((n : ℝ) - μ) ^ 2) μ := by
  have h0 := (hasSum_poiWeight μ).mul_right (μ ^ 2)
  have h1 := hasSum_poiWeight_mul_n μ
  have h1m := h1.mul_right (1 - 2 * μ)
  have h2 := hasSum_poiWeight_mul_n_pred μ
  have hcomb := (h2.add h1m).add h0
  have hval : μ ^ 2 + μ * (1 - 2 * μ) + 1 * μ ^ 2 = μ := by ring
  rw [hval] at hcomb
  have hfun : (fun n : Nat => poiWeight μ n * ((n : ℝ) * ((n : ℝ) - 1)) +
      poiWeight μ n * (n : ℝ) * (1 - 2 * μ) + poiWeight μ n * μ ^ 2) =
      (fun n : Nat => poiWeight μ n * ((n : ℝ) - μ) ^ 2) := by
    funext n; ring
  rwa [← hfun]

/-- Total Poisson rate `μ_tot = 2^40 + 2^21`. -/
noncomputable def muTot : ℝ := (2 : ℝ) ^ 40 + (2 : ℝ) ^ 21

/-- Per-position Poisson rate `λ = μ_tot / 2^43 = 1/8 + 2^-22`. -/
noncomputable def lamPos : ℝ := muTot / (2 : ℝ) ^ 43

/-- Chebyshev lower bound: `Pr[Poi(2^40 + 2^21) ≥ 2^40] ≥ 1/2`. -/
theorem poi_ge_life_ge_half :
    (1 / 2 : ℝ) ≤ ∑' n : Nat, if N_LIFE ≤ n then poiWeight muTot n else 0 := by
  have hmu_nn : 0 ≤ muTot := by unfold muTot; positivity
  have htail_lt : ∑ n ∈ Finset.range N_LIFE, poiWeight muTot n ≤ 1 / 2 := by
    have hvar := hasSum_poiWeight_var muTot
    have hfin : ∑ n ∈ Finset.range N_LIFE, poiWeight muTot n * ((n : ℝ) - muTot) ^ 2 ≤ muTot :=
      sum_le_hasSum (Finset.range N_LIFE)
        (fun n _ => mul_nonneg (poiWeight_nonneg hmu_nn n) (sq_nonneg _)) hvar
    have hlb : ((2 : ℝ) ^ 42) * ∑ n ∈ Finset.range N_LIFE, poiWeight muTot n ≤
        ∑ n ∈ Finset.range N_LIFE, poiWeight muTot n * ((n : ℝ) - muTot) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n hn
      rw [Finset.mem_range] at hn
      have hn_lt : (n : ℝ) < (2 : ℝ) ^ 40 := by exact_mod_cast hn
      have hdiff : (2 : ℝ) ^ 21 ≤ muTot - (n : ℝ) := by unfold muTot; linarith
      have hsq : (2 : ℝ) ^ 42 ≤ ((n : ℝ) - muTot) ^ 2 := by
        have : ((2 : ℝ) ^ 21) ^ 2 ≤ (muTot - (n : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hdiff 2
        calc (2 : ℝ) ^ 42 = ((2 : ℝ) ^ 21) ^ 2 := by ring
          _ ≤ (muTot - (n : ℝ)) ^ 2 := this
          _ = ((n : ℝ) - muTot) ^ 2 := by ring
      calc (2 : ℝ) ^ 42 * poiWeight muTot n
          = poiWeight muTot n * (2 : ℝ) ^ 42 := mul_comm _ _
        _ ≤ poiWeight muTot n * ((n : ℝ) - muTot) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (poiWeight_nonneg hmu_nn n)
    have hdiv : ∑ n ∈ Finset.range N_LIFE, poiWeight muTot n ≤ muTot / (2 : ℝ) ^ 42 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    refine hdiv.trans ?_
    unfold muTot; norm_num
  have hsplit : ∑' n : Nat, poiWeight muTot n =
      (∑ n ∈ Finset.range N_LIFE, poiWeight muTot n) +
      (∑' n : Nat, if N_LIFE ≤ n then poiWeight muTot n else 0) := by
    have hsum1 : Summable (fun n : Nat => if n < N_LIFE then poiWeight muTot n else 0) :=
      summable_of_ne_finset_zero (s := Finset.range N_LIFE) fun n hn => by
        rw [Finset.mem_range, not_lt] at hn; exact if_neg (not_lt.mpr hn)
    have hsum2 : Summable (fun n : Nat => if N_LIFE ≤ n then poiWeight muTot n else 0) :=
      Summable.of_nonneg_of_le (fun n => by split_ifs; exact poiWeight_nonneg hmu_nn n; exact le_rfl)
        (fun n => by split_ifs; exact le_rfl; exact poiWeight_nonneg hmu_nn n)
        (summable_poiWeight muTot)
    have hadd : (fun n : Nat => poiWeight muTot n) =
        (fun n : Nat => (if n < N_LIFE then poiWeight muTot n else 0) +
          (if N_LIFE ≤ n then poiWeight muTot n else 0)) := by
      funext n; by_cases h : n < N_LIFE
      · simp [h, not_le.mpr h]
      · simp [h, le_of_not_gt h]
    conv_lhs => rw [hadd]
    rw [Summable.tsum_add hsum1 hsum2]
    refine congrArg (· + ∑' n : Nat, if N_LIFE ≤ n then poiWeight muTot n else 0) ?_
    rw [tsum_eq_sum (s := Finset.range N_LIFE) (fun n hn => by
      rw [Finset.mem_range, not_lt] at hn; exact if_neg (not_lt.mpr hn))]
    exact Finset.sum_congr rfl fun n hn => if_pos (Finset.mem_range.mp hn)
  rw [(hasSum_poiWeight muTot).tsum_eq] at hsplit
  calc (1 / 2 : ℝ) = 1 - 1 / 2 := by norm_num
    _ ≤ 1 - ∑ n ∈ Finset.range N_LIFE, poiWeight muTot n := sub_le_sub_left htail_lt 1
    _ = ∑' n : Nat, if N_LIFE ≤ n then poiWeight muTot n else 0 := by linarith

/-- **Poissonization domination:** `E_{2^40}[surplus] ≤ 2 * E_{Poi(2^40 + 2^21)}[surplus]`. -/
theorem expReal_surplus_le_two_mul_poi (idxDist : ProbComp CporsIdx) [NeverFail idxDist] :
    expReal (sampleDigestTape idxDist N_LIFE) surplusReal ≤
      2 * ∑' n : Nat, poiWeight muTot n * expReal (sampleDigestTape idxDist n) surplusReal := by
  have hmu_nn : 0 ≤ muTot := by unfold muTot; positivity
  set E0 := expReal (sampleDigestTape idxDist N_LIFE) surplusReal
  have hE0_nn : 0 ≤ E0 := expReal_nonneg _ _
  have hsum_ge : Summable (fun n : Nat => if N_LIFE ≤ n then poiWeight muTot n else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs; exact poiWeight_nonneg hmu_nn n; exact le_rfl)
      (fun n => by split_ifs; exact le_rfl; exact poiWeight_nonneg hmu_nn n)
      (summable_poiWeight muTot)
  have hsum_rhs : Summable (fun n : Nat => poiWeight muTot n * expReal (sampleDigestTape idxDist n) surplusReal) :=
    summable_poiWeight_mul_bound hmu_nn (fun _ => expReal_nonneg _ _)
      (fun _ => expReal_le_const _ (by norm_num) surplusReal_le_one)
  have hle : E0 * (∑' n : Nat, if N_LIFE ≤ n then poiWeight muTot n else 0) ≤
      ∑' n : Nat, poiWeight muTot n * expReal (sampleDigestTape idxDist n) surplusReal := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n => ?_) (hsum_ge.mul_left E0) hsum_rhs
    split_ifs with hn
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (expReal_surplus_mono_len idxDist hn) (poiWeight_nonneg hmu_nn n)
    · rw [mul_zero]
      exact mul_nonneg (poiWeight_nonneg hmu_nn n) (expReal_nonneg _ _)
  have hhalf := mul_le_mul_of_nonneg_left poi_ge_life_ge_half hE0_nn
  have h1 : E0 * (1 / 2 : ℝ) ≤ ∑' n : Nat, poiWeight muTot n * expReal (sampleDigestTape idxDist n) surplusReal :=
    hhalf.trans hle
  calc E0 = 2 * (E0 * (1 / 2 : ℝ)) := by ring
    _ ≤ 2 * ∑' n : Nat, poiWeight muTot n * expReal (sampleDigestTape idxDist n) surplusReal :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)

/-! ### 4. Exact Poisson Thinning into `2^43` Independent Buckets (Pascal + Cauchy) -/

/-- Expectation over `r` i.i.d. `(idx ← idxDist, h ← $ᵗ CporsH)` rows at a single position. -/
noncomputable def E_rows (idxDist : ProbComp CporsIdx) :
    Nat → (List (CporsIdx × CporsH) → ℝ) → ℝ
  | 0, g => g []
  | r + 1, g =>
      expReal idxDist fun s =>
        (∑ h : CporsH, E_rows idxDist r (fun l => g ((s, h) :: l))) / (2 : ℝ) ^ 9

/-- Expectation over `r` i.i.d. draws of `ss : Fin r → CporsIdx` from `idxDist`. -/
noncomputable def E_ss (idxDist : ProbComp CporsIdx) :
    ∀ r : Nat, ((Fin r → CporsIdx) → ℝ) → ℝ
  | 0, F => F Fin.elim0
  | r + 1, F => expReal idxDist fun s => E_ss idxDist r (fun ss => F (Fin.cons s ss))

theorem E_ss_nonneg (idxDist : ProbComp CporsIdx) :
    ∀ (r : Nat) (F : (Fin r → CporsIdx) → ℝ), (∀ ss, 0 ≤ F ss) → 0 ≤ E_ss idxDist r F
  | 0, _, hF => hF Fin.elim0
  | _ + 1, _, _ => expReal_nonneg _ _

theorem E_ss_le_const (idxDist : ProbComp CporsIdx) [NeverFail idxDist] :
    ∀ (r : Nat) (F : (Fin r → CporsIdx) → ℝ) {B : ℝ}, 0 ≤ B → (∀ ss, F ss ≤ B) → E_ss idxDist r F ≤ B
  | 0, _, _, _, hB => hB Fin.elim0
  | r + 1, _, _, hB0, hB =>
      expReal_le_const idxDist hB0 fun s => E_ss_le_const idxDist r _ hB0 fun ss => hB (Fin.cons s ss)

theorem E_ss_sum (idxDist : ProbComp CporsIdx) [NeverFail idxDist] :
    ∀ (r : Nat) {ι : Type} [DecidableEq ι] (s : Finset ι) (F : ι → (Fin r → CporsIdx) → ℝ) {B : ℝ},
      (∀ i ∈ s, ∀ ss, 0 ≤ F i ss) → (∀ i ∈ s, ∀ ss, F i ss ≤ B) →
      E_ss idxDist r (fun ss => ∑ i ∈ s, F i ss) = ∑ i ∈ s, E_ss idxDist r (F i)
  | 0, _, _, _, _, _, _, _ => rfl
  | r + 1, ι, _, s, F, B, hnn, hB => by
      have hstep : ∀ x : CporsIdx,
          E_ss idxDist r (fun ss => ∑ i ∈ s, F i (Fin.cons x ss)) =
            ∑ i ∈ s, E_ss idxDist r (fun ss => F i (Fin.cons x ss)) :=
        fun x => E_ss_sum idxDist r s (fun i ss => F i (Fin.cons x ss))
          (fun i hi ss => hnn i hi (Fin.cons x ss))
          (fun i hi ss => hB i hi (Fin.cons x ss))
      simp only [E_ss]
      simp_rw [hstep]
      have hB0 : ∀ i ∈ s, ∀ x : CporsIdx, E_ss idxDist r (fun ss => F i (Fin.cons x ss)) ≤ max 0 B :=
        fun i hi x => E_ss_le_const idxDist r _ (le_max_left _ _)
          fun ss => (hB i hi (Fin.cons x ss)).trans (le_max_right _ _)
      exact expReal_sum idxDist s (fun i x => E_ss idxDist r (fun ss => F i (Fin.cons x ss)))
        (fun i hi x => E_ss_nonneg idxDist r _ fun ss => hnn i hi (Fin.cons x ss)) hB0

theorem E_ss_div_const (idxDist : ProbComp CporsIdx) [NeverFail idxDist] :
    ∀ (r : Nat) (F : (Fin r → CporsIdx) → ℝ) {c : ℝ},
      0 < c → (∀ ss, 0 ≤ F ss) →
      E_ss idxDist r (fun ss => F ss / c) = E_ss idxDist r F / c
  | 0, _, _, _, _ => rfl
  | r + 1, F, c, hc, hnn => by
      simp only [E_ss]
      have h1 : ∀ s, E_ss idxDist r (fun ss => F (Fin.cons s ss) / c) =
          c⁻¹ * E_ss idxDist r (fun ss => F (Fin.cons s ss)) := by
        intro s
        rw [E_ss_div_const idxDist r _ hc (fun ss => hnn (Fin.cons s ss)), div_eq_inv_mul]
      simp_rw [h1]
      rw [expReal_const_mul idxDist (by positivity)
        (fun s => E_ss_nonneg idxDist r _ fun ss => hnn (Fin.cons s ss)), div_eq_inv_mul]

/-- **Fubini for `E_rows`:** `E_rows idxDist r g` averages first over `hs : Fin r → CporsH` uniformly
and then over `ss : Fin r → CporsIdx` via `E_ss`. -/
theorem E_rows_eq_E_ss_avg (idxDist : ProbComp CporsIdx) [NeverFail idxDist] :
    ∀ (r : Nat) (g : List (CporsIdx × CporsH) → ℝ) {B : ℝ},
      (∀ l, 0 ≤ g l) → (∀ l, g l ≤ B) →
      E_rows idxDist r g =
        E_ss idxDist r (fun ss =>
          (∑ hs : Fin r → CporsH, g (List.ofFn fun i => (ss i, hs i))) / (2 : ℝ) ^ (9 * r))
  | 0, g, _, _, _ => by
      simp [E_rows, E_ss, List.ofFn_zero]
  | r + 1, g, B, hnn, hB => by
      simp only [E_rows, E_ss]
      congr 1; funext s
      have hih : ∀ h : CporsH,
          E_rows idxDist r (fun l => g ((s, h) :: l)) =
            E_ss idxDist r (fun ss =>
              (∑ hs : Fin r → CporsH, g ((s, h) :: List.ofFn fun i => (ss i, hs i))) / (2 : ℝ) ^ (9 * r)) :=
        fun h => E_rows_eq_E_ss_avg idxDist r (fun l => g ((s, h) :: l)) (fun l => hnn _) (fun l => hB _)
      simp_rw [hih]
      have hB_avg : ∀ h : CporsH, ∀ ss : Fin r → CporsIdx,
          (∑ hs : Fin r → CporsH, g ((s, h) :: List.ofFn fun i => (ss i, hs i))) / (2 : ℝ) ^ (9 * r) ≤
            max 0 B := by
        intro h ss
        rw [div_le_iff₀ (by positivity)]
        calc ∑ hs : Fin r → CporsH, g ((s, h) :: List.ofFn fun i => (ss i, hs i))
            ≤ ∑ _hs : Fin r → CporsH, max 0 B :=
              Finset.sum_le_sum fun hs _ => (hB _).trans (le_max_right _ _)
          _ = max 0 B * (2 : ℝ) ^ (9 * r) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_pi,
                Fintype.card_bool, Finset.prod_const, Finset.prod_const, Finset.card_fin,
                Finset.card_fin, nsmul_eq_mul, mul_comm]
              rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
      rw [← E_ss_sum idxDist r Finset.univ
        (fun h ss => (∑ hs : Fin r → CporsH, g ((s, h) :: List.ofFn fun i => (ss i, hs i))) / (2 : ℝ) ^ (9 * r))
        (fun h _ ss => div_nonneg (Finset.sum_nonneg fun _ _ => hnn _) (by positivity))
        (fun h _ ss => hB_avg h ss),
        ← E_ss_div_const idxDist r _ (by positivity)
          (fun ss => Finset.sum_nonneg fun _ _ => div_nonneg (Finset.sum_nonneg fun _ _ => hnn _) (by positivity))]
      congr 1; funext ss
      rw [← Finset.sum_div, div_div, ← pow_add, show 9 * r + 9 = 9 * (r + 1) by omega]
      congr 1
      let eqv : (CporsH × (Fin r → CporsH)) ≃ (Fin (r + 1) → CporsH) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun hs => (hs 0, fun i => hs i.succ)
          left_inv := fun ⟨h, hs⟩ => by ext <;> simp
          right_inv := fun hs => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
      rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro h _
      apply Finset.sum_congr rfl; intro hs _
      congr 1
      rw [List.ofFn_succ]
      rfl

/-- If the uniform average over `hs` is `≤ B` for every fixed `ss`, then `E_rows idxDist r g ≤ B`. -/
theorem E_rows_le_of_avg_le (idxDist : ProbComp CporsIdx) [NeverFail idxDist]
    {r : Nat} {g : List (CporsIdx × CporsH) → ℝ} {B C : ℝ}
    (hB0 : 0 ≤ B) (hnn : ∀ l, 0 ≤ g l) (hC : ∀ l, g l ≤ C)
    (havg : ∀ ss : Fin r → CporsIdx,
      (∑ hs : Fin r → CporsH, g (List.ofFn fun i => (ss i, hs i))) / (2 : ℝ) ^ (9 * r) ≤ B) :
    E_rows idxDist r g ≤ B := by
  rw [E_rows_eq_E_ss_avg idxDist r g hnn hC]
  exact E_ss_le_const idxDist r _ hB0 havg

theorem E_rows_nonneg (idxDist : ProbComp CporsIdx) :
    ∀ (r : Nat) (g : List (CporsIdx × CporsH) → ℝ), (∀ l, 0 ≤ g l) → 0 ≤ E_rows idxDist r g
  | 0, _, hnn => hnn []
  | _ + 1, _, _ => expReal_nonneg _ _

theorem E_rows_le_const (idxDist : ProbComp CporsIdx) [NeverFail idxDist] :
    ∀ (r : Nat) (g : List (CporsIdx × CporsH) → ℝ) {B : ℝ},
      0 ≤ B → (∀ l, g l ≤ B) → E_rows idxDist r g ≤ B
  | 0, _, _, _, hB => hB []
  | r + 1, g, B, hB0, hB => by
      simp only [E_rows]
      refine expReal_le_const idxDist hB0 fun s => ?_
      rw [div_le_iff₀ (by positivity)]
      calc ∑ h : CporsH, E_rows idxDist r (fun l => g ((s, h) :: l))
          ≤ ∑ _h : CporsH, B := Finset.sum_le_sum fun h _ => E_rows_le_const idxDist r _ hB0 fun l => hB _
        _ = B * (2 : ℝ) ^ 9 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
              Finset.prod_const, Finset.card_fin, nsmul_eq_mul, mul_comm]; norm_num

/-- Expectation over `n` i.i.d. draws whose position is uniform on a finite subset `S ⊆ Pos`. -/
noncomputable def evalRow (idxDist : ProbComp CporsIdx) (p : Pos) (F : DigestRow → ℝ) : ℝ :=
  expReal idxDist fun s => (∑ h : CporsH, F (p, s, h)) / (2 : ℝ) ^ 9

theorem evalRow_nonneg (idxDist : ProbComp CporsIdx) (p : Pos) (F : DigestRow → ℝ) :
    0 ≤ evalRow idxDist p F := expReal_nonneg _ _

theorem evalRow_le_const (idxDist : ProbComp CporsIdx) [NeverFail idxDist] (p : Pos)
    {F : DigestRow → ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ r, F r ≤ B) :
    evalRow idxDist p F ≤ B := by
  unfold evalRow
  refine expReal_le_const idxDist hB0 fun s => ?_
  rw [div_le_iff₀ (by positivity)]
  calc ∑ h : CporsH, F (p, s, h) ≤ ∑ _h : CporsH, B := Finset.sum_le_sum fun _ _ => hB _
    _ = B * (2 : ℝ) ^ 9 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
          Finset.prod_const, Finset.card_fin, nsmul_eq_mul, mul_comm]; norm_num

theorem evalRow_const_mul (idxDist : ProbComp CporsIdx) (p : Pos) {c : ℝ} (hc : 0 ≤ c)
    {F : DigestRow → ℝ} (hnn : ∀ r, 0 ≤ F r) :
    evalRow idxDist p (fun r => c * F r) = c * evalRow idxDist p F := by
  unfold evalRow
  have h1 : ∀ s, (∑ h : CporsH, c * F (p, s, h)) / (2 : ℝ) ^ 9 =
      c * ((∑ h : CporsH, F (p, s, h)) / (2 : ℝ) ^ 9) := by
    intro s; rw [← Finset.mul_sum, mul_div_assoc]
  simp_rw [h1]
  exact expReal_const_mul idxDist hc fun s => div_nonneg (Finset.sum_nonneg fun _ _ => hnn _) (by positivity)

theorem evalRow_sum (idxDist : ProbComp CporsIdx) (p : Pos) {ι : Type} [DecidableEq ι] (s : Finset ι)
    (F : ι → DigestRow → ℝ) {B : ℝ}
    (hnn : ∀ i ∈ s, ∀ r, 0 ≤ F i r) (hB : ∀ i ∈ s, ∀ r, F i r ≤ B) :
    evalRow idxDist p (fun r => ∑ i ∈ s, F i r) = ∑ i ∈ s, evalRow idxDist p (F i) := by
  unfold evalRow
  have h1 : ∀ x : CporsIdx, (∑ h : CporsH, ∑ i ∈ s, F i (p, x, h)) / (2 : ℝ) ^ 9 =
      ∑ i ∈ s, ((∑ h : CporsH, F i (p, x, h)) / (2 : ℝ) ^ 9) := by
    intro x; rw [Finset.sum_comm, Finset.sum_div]
  simp_rw [h1]
  have hB' : ∀ i ∈ s, ∀ x : CporsIdx, (∑ h : CporsH, F i (p, x, h)) / (2 : ℝ) ^ 9 ≤ max 0 B := by
    intro i hi x
    rw [div_le_iff₀ (by positivity)]
    calc ∑ h : CporsH, F i (p, x, h) ≤ ∑ _h : CporsH, max 0 B :=
          Finset.sum_le_sum fun _ _ => (hB i hi _).trans (le_max_right _ _)
      _ = max 0 B * (2 : ℝ) ^ 9 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
            Finset.prod_const, Finset.card_fin, nsmul_eq_mul, mul_comm]; norm_num
  exact expReal_sum idxDist s (fun i x => (∑ h : CporsH, F i (p, x, h)) / (2 : ℝ) ^ 9)
    (fun i hi x => div_nonneg (Finset.sum_nonneg fun _ _ => hnn i hi _) (by positivity)) hB'

noncomputable def E_sub (idxDist : ProbComp CporsIdx) (S : Finset Pos) :
    Nat → (DigestTape → ℝ) → ℝ
  | 0, F => F []
  | n + 1, F =>
      if S.card = 0 then 0
      else (∑ p ∈ S, evalRow idxDist p fun r => E_sub idxDist S n (fun t => F (r :: t))) / (S.card : ℝ)

theorem E_sub_nonneg (idxDist : ProbComp CporsIdx) (S : Finset Pos) :
    ∀ (n : Nat) (F : DigestTape → ℝ), (∀ t, 0 ≤ F t) → 0 ≤ E_sub idxDist S n F
  | 0, F, hnn => hnn []
  | n + 1, F, _ => by
      simp only [E_sub]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (Finset.sum_nonneg fun p _ => evalRow_nonneg idxDist p _) (by positivity)

theorem E_sub_le_const (idxDist : ProbComp CporsIdx) [NeverFail idxDist] (S : Finset Pos) :
    ∀ (n : Nat) (F : DigestTape → ℝ) {B : ℝ}, 0 ≤ B → (∀ t, F t ≤ B) → E_sub idxDist S n F ≤ B
  | 0, F, _, _, hB => hB []
  | n + 1, F, B, hB0, hB => by
      simp only [E_sub]
      split_ifs with h0
      · exact hB0
      · have hpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
        rw [div_le_iff₀ hpos]
        calc ∑ p ∈ S, evalRow idxDist p (fun r => E_sub idxDist S n (fun t => F (r :: t)))
            ≤ ∑ _p ∈ S, B := Finset.sum_le_sum fun p _ =>
              evalRow_le_const idxDist p hB0 fun r => E_sub_le_const idxDist S n _ hB0 fun t => hB _
          _ = B * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem E_sub_const_mul (idxDist : ProbComp CporsIdx) (S : Finset Pos) :
    ∀ (n : Nat) {c : ℝ}, 0 ≤ c → ∀ {F : DigestTape → ℝ}, (∀ t, 0 ≤ F t) →
      E_sub idxDist S n (fun t => c * F t) = c * E_sub idxDist S n F
  | 0, _, _, _, _ => rfl
  | n + 1, c, hc, F, hnn => by
      simp only [E_sub]
      split_ifs
      · ring
      · have h1 : ∀ p ∈ S,
            evalRow idxDist p (fun r => E_sub idxDist S n (fun t => c * F (r :: t))) =
              c * evalRow idxDist p (fun r => E_sub idxDist S n (fun t => F (r :: t))) := by
          intro p _
          have h2 : ∀ r, E_sub idxDist S n (fun t => c * F (r :: t)) =
              c * E_sub idxDist S n (fun t => F (r :: t)) :=
            fun r => E_sub_const_mul idxDist S n hc fun t => hnn (r :: t)
          simp_rw [h2]
          exact evalRow_const_mul idxDist p hc fun r => E_sub_nonneg idxDist S n _ fun t => hnn (r :: t)
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, mul_div_assoc]

theorem E_sub_sum (idxDist : ProbComp CporsIdx) [NeverFail idxDist] (S : Finset Pos) :
    ∀ (n : Nat) {ι : Type} [DecidableEq ι] (s : Finset ι) (F : ι → DigestTape → ℝ) {B : ℝ},
      (∀ i ∈ s, ∀ t, 0 ≤ F i t) → (∀ i ∈ s, ∀ t, F i t ≤ B) →
      E_sub idxDist S n (fun t => ∑ i ∈ s, F i t) = ∑ i ∈ s, E_sub idxDist S n (F i)
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, ι, _, s, F, B, hnn, hB => by
      simp only [E_sub]
      split_ifs
      · simp
      · have hstep : ∀ p ∈ S,
            evalRow idxDist p (fun r => E_sub idxDist S n (fun t => ∑ i ∈ s, F i (r :: t))) =
              ∑ i ∈ s, evalRow idxDist p (fun r => E_sub idxDist S n (fun t => F i (r :: t))) := by
          intro p _
          have h1 : ∀ r, E_sub idxDist S n (fun t => ∑ i ∈ s, F i (r :: t)) =
              ∑ i ∈ s, E_sub idxDist S n (fun t => F i (r :: t)) :=
            fun r => E_sub_sum idxDist S n s (fun i t => F i (r :: t))
              (fun i hi t => hnn i hi (r :: t)) (fun i hi t => hB i hi (r :: t))
          simp_rw [h1]
          exact evalRow_sum idxDist p s (fun i r => E_sub idxDist S n (fun t => F i (r :: t)))
            (fun i hi r => E_sub_nonneg idxDist S n _ fun t => hnn i hi (r :: t))
            (fun i hi r => E_sub_le_const idxDist S n _ (le_max_left 0 B)
              fun t => (hB i hi (r :: t)).trans (le_max_right 0 B))
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm, Finset.sum_div]

theorem E_sub_univ_eq (idxDist : ProbComp CporsIdx) [NeverFail idxDist] :
    ∀ (n : Nat) (F : DigestTape → ℝ) {B : ℝ},
      (∀ t, 0 ≤ F t) → (∀ t, F t ≤ B) →
      E_sub idxDist Finset.univ n F = expReal (sampleDigestTape idxDist n) F
  | 0, F, _, hnn, _ => by
      simp only [E_sub, sampleDigestTape]
      exact (expReal_pure [] (hnn [])).symm
  | n + 1, F, B, hnn, hB => by
      have hcard : (Finset.univ : Finset Pos).card ≠ 0 := by rw [Finset.card_univ, card_pos_nat]; positivity
      simp only [E_sub, hcard, ↓reduceIte, sampleDigestTape]
      rw [expReal_bind _ _ hB]
      have hrow : expReal (sampleDigestRow idxDist) (fun r => expReal (sampleDigestTape idxDist n >>= fun rest => pure (r :: rest)) F) =
          (∑ p : Pos, evalRow idxDist p fun r => expReal (sampleDigestTape idxDist n) (fun t => F (r :: t))) /
            (Fintype.card Pos : ℝ) := by
        unfold sampleDigestRow evalRow
        rw [expReal_bind _ _ (fun r => expReal_le_const _ (le_max_left 0 B) fun t => (hB t).trans (le_max_right 0 B)),
          expReal_uniformSample (fun _ => expReal_nonneg _ _)]
        refine congrArg (· / (Fintype.card Pos : ℝ)) (Finset.sum_congr rfl fun p _ => ?_)
        rw [expReal_bind _ _ (fun r => expReal_le_const _ (le_max_left 0 B) fun t => (hB t).trans (le_max_right 0 B))]
        refine congrArg (expReal idxDist) (funext fun s => ?_)
        rw [expReal_bind _ _ (fun r => expReal_le_const _ (le_max_left 0 B) fun t => (hB t).trans (le_max_right 0 B)),
          expReal_uniformSample (fun _ => expReal_nonneg _ _)]
        have hch : (Fintype.card CporsH : ℝ) = (2 : ℝ) ^ 9 := by
          simp [CporsH]; norm_num
        rw [hch]
        refine congrArg (· / (2 : ℝ) ^ 9) (Finset.sum_congr rfl fun h _ => ?_)
        rw [expReal_pure (p, s, h) (expReal_nonneg _ _), expReal_bind _ _ hB]
        exact congrArg (expReal (sampleDigestTape idxDist n)) (funext fun t => expReal_pure _ (hnn _))
      rw [hrow, Finset.card_univ]
      refine congrArg (· / (Fintype.card Pos : ℝ)) (Finset.sum_congr rfl fun p _ => ?_)
      refine congrArg (evalRow idxDist p) (funext fun r => ?_)
      exact E_sub_univ_eq idxDist n (fun t => F (r :: t)) (fun t => hnn _) (fun t => hB _)

/-- **Pascal's-triangle binomial splitting of `E_sub` on `insert q S` (`q ∉ S`):**
Splits `n` draws in `insert q S` into `r` draws at `q` and `n - r` draws in `S`. -/
theorem E_sub_insert_split (idxDist : ProbComp CporsIdx) [NeverFail idxDist]
    (q : Pos) (S : Finset Pos) (hq : q ∉ S) :
    ∀ (n : Nat) (g : List (CporsIdx × CporsH) → ℝ) (G : DigestTape → ℝ) {Bg BG : ℝ},
      (∀ l, 0 ≤ g l) → (∀ l, g l ≤ Bg) → (∀ t, 0 ≤ G t) → (∀ t, G t ≤ BG) →
      E_sub idxDist (insert q S) n (fun t => g (rowsAt t q) * G (t.filter fun r => decide (r.1 ∈ S))) =
        ∑ r ∈ Finset.range (n + 1),
          (Nat.choose n r : ℝ) * (1 / ((S.card + 1 : Nat) : ℝ)) ^ r *
            ((S.card : ℝ) / ((S.card + 1 : Nat) : ℝ)) ^ (n - r) *
          E_rows idxDist r g * E_sub idxDist S (n - r) G
  | 0, g, G, _, _, _, _, _, _ => by
      simp [E_sub, E_rows, rowsAt]
  | n + 1, g, G, Bg, BG, hgnn, hgB, hGnn, hGB => by
      set k := S.card
      have hk1_card : (insert q S).card = k + 1 := Finset.card_insert_of_notMem hq
      have hBg0 : 0 ≤ max 0 Bg := le_max_left _ _
      have hBG0 : 0 ≤ max 0 BG := le_max_left _ _
      rw [E_sub]
      simp only [hk1_card, Nat.add_one_ne_zero, ↓reduceIte]
      rw [Finset.sum_insert hq]
      -- Term 1: p = q
      have hq_term :
          evalRow idxDist q (fun r =>
            E_sub idxDist (insert q S) n (fun t =>
              g (rowsAt (r :: t) q) * G ((r :: t).filter fun u => decide (u.1 ∈ S)))) =
          ∑ r ∈ Finset.range (n + 1),
            (Nat.choose n r : ℝ) * (1 / ((k + 1 : Nat) : ℝ)) ^ r *
              ((k : ℝ) / ((k + 1 : Nat) : ℝ)) ^ (n - r) *
            E_rows idxDist (r + 1) g * E_sub idxDist S (n - r) G := by
        have hstep : ∀ s : CporsIdx, ∀ h : CporsH,
            E_sub idxDist (insert q S) n (fun t =>
              g (rowsAt ((q, s, h) :: t) q) * G (((q, s, h) :: t).filter fun u => decide (u.1 ∈ S))) =
            ∑ r ∈ Finset.range (n + 1),
              (Nat.choose n r : ℝ) * (1 / ((k + 1 : Nat) : ℝ)) ^ r *
                ((k : ℝ) / ((k + 1 : Nat) : ℝ)) ^ (n - r) *
              E_rows idxDist r (fun l => g ((s, h) :: l)) * E_sub idxDist S (n - r) G := by
          intro s h
          have heq : (fun t : DigestTape =>
              g (rowsAt ((q, s, h) :: t) q) * G (((q, s, h) :: t).filter fun u => decide (u.1 ∈ S))) =
              (fun t : DigestTape =>
                g ((s, h) :: rowsAt t q) * G (t.filter fun u => decide (u.1 ∈ S))) := by
            funext t; simp [rowsAt, hq]
          rw [heq]
          exact E_sub_insert_split idxDist q S hq n (fun l => g ((s, h) :: l)) G
            (fun _ => hgnn _) (fun _ => hgB _) hGnn hGB
        unfold evalRow
        have hpush : ∀ s : CporsIdx,
            (∑ h : CporsH, E_sub idxDist (insert q S) n (fun t =>
              g (rowsAt ((q, s, h) :: t) q) * G (((q, s, h) :: t).filter fun u => decide (u.1 ∈ S)))) / (2 : ℝ) ^ 9 =
            ∑ r ∈ Finset.range (n + 1),
              ((Nat.choose n r : ℝ) * (1 / ((k + 1 : Nat) : ℝ)) ^ r *
                ((k : ℝ) / ((k + 1 : Nat) : ℝ)) ^ (n - r) * E_sub idxDist S (n - r) G) *
              ((∑ h : CporsH, E_rows idxDist r (fun l => g ((s, h) :: l))) / (2 : ℝ) ^ 9) := by
          intro s
          simp_rw [hstep s]
          rw [Finset.sum_comm, Finset.sum_div]
          apply Finset.sum_congr rfl; intro r _
          rw [← Finset.sum_mul, ← Finset.mul_sum, mul_div_assoc]
          ring
        simp_rw [hpush]
        rw [expReal_sum idxDist (Finset.range (n + 1))
          (fun r s => ((Nat.choose n r : ℝ) * (1 / ((k + 1 : Nat) : ℝ)) ^ r *
              ((k : ℝ) / ((k + 1 : Nat) : ℝ)) ^ (n - r) * E_sub idxDist S (n - r) G) *
            ((∑ h : CporsH, E_rows idxDist r (fun l => g ((s, h) :: l))) / (2 : ℝ) ^ 9))
          (B := (Nat.choose n (n / 2) : ℝ) * max 0 BG * max 0 Bg)
          (fun r _ s => mul_nonneg
            (mul_nonneg (by positivity) (E_sub_nonneg idxDist S _ G hGnn))
            (div_nonneg (Finset.sum_nonneg fun _ _ => E_rows_nonneg idxDist r _ fun _ => hgnn _) (by positivity)))
          (fun r _ s => by
            have hc1 : (Nat.choose n r : ℝ) ≤ (Nat.choose n (n / 2) : ℝ) := by
              exact_mod_cast Nat.choose_le_middle r n
            have hc2 : (1 / ((k + 1 : Nat) : ℝ)) ^ r ≤ 1 := pow_le_one₀ (by positivity) (by
              rw [div_le_one (by positivity)]; exact_mod_cast Nat.le_add_left 1 k)
            have hc3 : ((k : ℝ) / ((k + 1 : Nat) : ℝ)) ^ (n - r) ≤ 1 := pow_le_one₀ (by positivity) (by
              rw [div_le_one (by positivity)]; exact_mod_cast Nat.le_succ k)
            have hc4 : E_sub idxDist S (n - r) G ≤ max 0 BG :=
              E_sub_le_const idxDist S (n - r) G hBG0 fun t => (hGB t).trans (le_max_right _ _)
            have hc5 : (∑ h : CporsH, E_rows idxDist r (fun l => g ((s, h) :: l))) / (2 : ℝ) ^ 9 ≤ max 0 Bg := by
              rw [div_le_iff₀ (by positivity)]
              calc ∑ h : CporsH, E_rows idxDist r (fun l => g ((s, h) :: l))
                  ≤ ∑ _h : CporsH, max 0 Bg := Finset.sum_le_sum fun _ _ =>
                      E_rows_le_const idxDist r _ hBg0 fun _ => (hgB _).trans (le_max_right _ _)
                _ = max 0 Bg * (2 : ℝ) ^ 9 := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
                      Finset.prod_const, Finset.card_fin, nsmul_eq_mul, mul_comm]; norm_num
            have hc4nn : 0 ≤ E_sub idxDist S (n - r) G := E_sub_nonneg idxDist S (n - r) G hGnn
            have hleft : (Nat.choose n r : ℝ) * (1 / ((k + 1 : Nat) : ℝ)) ^ r *
                ((k : ℝ) / ((k + 1 : Nat) : ℝ)) ^ (n - r) * E_sub idxDist S (n - r) G ≤
                (Nat.choose n (n / 2) : ℝ) * max 0 BG := by
              calc (Nat.choose n r : ℝ) * (1 / ((k + 1 : Nat) : ℝ)) ^ r *
                    ((k : ℝ) / ((k + 1 : Nat) : ℝ)) ^ (n - r) * E_sub idxDist S (n - r) G
                  ≤ (Nat.choose n (n / 2) : ℝ) * 1 * 1 * max 0 BG := by
                    gcongr
                _ = (Nat.choose n (n / 2) : ℝ) * max 0 BG := by ring
            exact mul_le_mul hleft hc5
              (div_nonneg (Finset.sum_nonneg fun _ _ => E_rows_nonneg idxDist r _ fun _ => hgnn _) (by positivity))
              (by positivity))]
        apply Finset.sum_congr rfl; intro r _
        rw [expReal_const_mul idxDist
          (mul_nonneg (by positivity) (E_sub_nonneg idxDist S _ G hGnn))
          (fun s => div_nonneg (Finset.sum_nonneg fun _ _ => E_rows_nonneg idxDist r _ fun _ => hgnn _) (by positivity))]
        simp only [E_rows]
        ring
      -- Term 2: sum over p ∈ S
      have hS_term :
          ∑ p ∈ S, evalRow idxDist p (fun r =>
            E_sub idxDist (insert q S) n (fun t =>
              g (rowsAt (r :: t) q) * G ((r :: t).filter fun u => decide (u.1 ∈ S)))) =
          ∑ r ∈ Finset.range (n + 1),
            (Nat.choose n r : ℝ) * (1 / ((k + 1 : Nat) : ℝ)) ^ r *
              ((k : ℝ) / ((k + 1 : Nat) : ℝ)) ^ (n - r) *
            E_rows idxDist r g * ((k : ℝ) * E_sub idxDist S (n - r + 1) G) := by
        by_cases hk0 : k = 0
        · have hSe : S = ∅ := Finset.card_eq_zero.mp hk0
          subst hSe; simp [k]
        · have hper_p : ∀ p ∈ S,
              evalRow idxDist p (fun r =>
                E_sub idxDist (insert q S) n (fun t =>
                  g (rowsAt (r :: t) q) * G ((r :: t).filter fun u => decide (u.1 ∈ S)))) =
              ∑ r ∈ Finset.range (n + 1),
                ((Nat.choose n r : ℝ) * (1 / ((k + 1 : Nat) : ℝ)) ^ r *
                  ((k : ℝ) / ((k + 1 : Nat) : ℝ)) ^ (n - r) * E_rows idxDist r g) *
                evalRow idxDist p (fun row => E_sub idxDist S (n - r) (fun t => G (row :: t))) := by
            intro p hp
            have hpq : p ≠ q := fun h => hq (h ▸ hp)
            have hstep : ∀ row : DigestRow, row.1 = p →
                E_sub idxDist (insert q S) n (fun t =>
                  g (rowsAt (row :: t) q) * G ((row :: t).filter fun u => decide (u.1 ∈ S))) =
                ∑ r ∈ Finset.range (n + 1),
                  ((Nat.choose n r : ℝ) * (1 / ((k + 1 : Nat) : ℝ)) ^ r *
                    ((k : ℝ) / ((k + 1 : Nat) : ℝ)) ^ (n - r) * E_rows idxDist r g) *
                  E_sub idxDist S (n - r) (fun t => G (row :: t)) := by
              intro row hrow1
              have heq : (fun t : DigestTape =>
                  g (rowsAt (row :: t) q) * G ((row :: t).filter fun u => decide (u.1 ∈ S))) =
                  (fun t : DigestTape =>
                    g (rowsAt t q) * G (row :: (t.filter fun u => decide (u.1 ∈ S)))) := by
                funext t; simp [rowsAt, hrow1, hpq, hp]
              rw [heq]
              exact E_sub_insert_split idxDist q S hq n g (fun t => G (row :: t))
                hgnn hgB (fun _ => hGnn _) (fun _ => hGB _)
            have hrew : evalRow idxDist p (fun row =>
                E_sub idxDist (insert q S) n (fun t =>
                  g (rowsAt (row :: t) q) * G ((row :: t).filter fun u => decide (u.1 ∈ S)))) =
                evalRow idxDist p (fun row => ∑ r ∈ Finset.range (n + 1),
                  ((Nat.choose n r : ℝ) * (1 / ((k + 1 : Nat) : ℝ)) ^ r *
                    ((k : ℝ) / ((k + 1 : Nat) : ℝ)) ^ (n - r) * E_rows idxDist r g) *
                  E_sub idxDist S (n - r) (fun t => G (row :: t))) := by
              unfold evalRow; congr 1; funext s; congr 1; apply Finset.sum_congr rfl; intro h _
              exact hstep (p, s, h) rfl
            rw [hrew, evalRow_sum idxDist p (Finset.range (n + 1))
              (fun r row => ((Nat.choose n r : ℝ) * (1 / ((k + 1 : Nat) : ℝ)) ^ r *
                  ((k : ℝ) / ((k + 1 : Nat) : ℝ)) ^ (n - r) * E_rows idxDist r g) *
                E_sub idxDist S (n - r) (fun t => G (row :: t)))
              (B := (Nat.choose n (n / 2) : ℝ) * max 0 Bg * max 0 BG)
              (fun r _ row => mul_nonneg
                (mul_nonneg (by positivity) (E_rows_nonneg idxDist r g hgnn))
                (E_sub_nonneg idxDist S _ _ fun _ => hGnn _))
              (fun r _ row => by
                have hc1 : (Nat.choose n r : ℝ) ≤ (Nat.choose n (n / 2) : ℝ) := by
                  exact_mod_cast Nat.choose_le_middle r n
                have hc2 : (1 / ((k + 1 : Nat) : ℝ)) ^ r ≤ 1 := pow_le_one₀ (by positivity) (by
                  rw [div_le_one (by positivity)]; exact_mod_cast Nat.le_add_left 1 k)
                have hc3 : ((k : ℝ) / ((k + 1 : Nat) : ℝ)) ^ (n - r) ≤ 1 := pow_le_one₀ (by positivity) (by
                  rw [div_le_one (by positivity)]; exact_mod_cast Nat.le_succ k)
                have hc4 : E_rows idxDist r g ≤ max 0 Bg :=
                  E_rows_le_const idxDist r g hBg0 fun l => (hgB l).trans (le_max_right _ _)
                have hc4nn : 0 ≤ E_rows idxDist r g := E_rows_nonneg idxDist r g hgnn
                have hc5nn : 0 ≤ E_sub idxDist S (n - r) (fun t => G (row :: t)) :=
                  E_sub_nonneg idxDist S (n - r) _ fun _ => hGnn _
                have hc5 : E_sub idxDist S (n - r) (fun t => G (row :: t)) ≤ max 0 BG :=
                  E_sub_le_const idxDist S (n - r) _ hBG0 fun t => (hGB _).trans (le_max_right _ _)
                calc (Nat.choose n r : ℝ) * (1 / ((k + 1 : Nat) : ℝ)) ^ r *
                      ((k : ℝ) / ((k + 1 : Nat) : ℝ)) ^ (n - r) * E_rows idxDist r g *
                      E_sub idxDist S (n - r) (fun t => G (row :: t))
                    ≤ (Nat.choose n (n / 2) : ℝ) * 1 * 1 * max 0 Bg * max 0 BG := by gcongr
                  _ = (Nat.choose n (n / 2) : ℝ) * max 0 Bg * max 0 BG := by ring)]
            apply Finset.sum_congr rfl; intro r _
            exact evalRow_const_mul idxDist p
              (mul_nonneg (by positivity) (E_rows_nonneg idxDist r g hgnn))
              (fun row => E_sub_nonneg idxDist S _ _ fun _ => hGnn _)
          rw [Finset.sum_congr rfl hper_p, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro r _
          rw [← Finset.mul_sum]
          have hsub_step : (k : ℝ) * E_sub idxDist S (n - r + 1) G =
              ∑ p ∈ S, evalRow idxDist p (fun row => E_sub idxDist S (n - r) (fun t => G (row :: t))) := by
            have hSc : S.card ≠ 0 := hk0
            simp only [E_sub, hSc, ↓reduceIte]
            have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
            exact mul_div_cancel₀ _ hk_ne
          rw [hsub_step]
      -- Combine Term 1 + Term 2 via Pascal's identity!
      rw [hq_term, hS_term, add_div, Finset.sum_div, Finset.sum_div]
      -- Shift index in first sum: r ∈ 0..n becomes r' = r + 1 ∈ 1..n+1
      let F : Nat → ℝ := fun r =>
        (Nat.choose (n + 1) r : ℝ) * (1 / ((k + 1 : Nat) : ℝ)) ^ r *
          ((k : ℝ) / ((k + 1 : Nat) : ℝ)) ^ (n + 1 - r) *
        E_rows idxDist r g * E_sub idxDist S (n + 1 - r) G
      change _ = ∑ r ∈ Finset.range (n + 2), F r
      -- Split range (n + 2) into r = 0, r ∈ 1..n, r = n + 1!
      have hT1 : (∑ r ∈ Finset.range (n + 1),
            (Nat.choose n r : ℝ) * (1 / ((k + 1 : Nat) : ℝ)) ^ r *
              ((k : ℝ) / ((k + 1 : Nat) : ℝ)) ^ (n - r) *
            E_rows idxDist (r + 1) g * E_sub idxDist S (n - r) G / ((k + 1 : Nat) : ℝ)) =
          (∑ r ∈ Finset.range n,
            (Nat.choose n r : ℝ) * (1 / ((k + 1 : Nat) : ℝ)) ^ (r + 1) *
              ((k : ℝ) / ((k + 1 : Nat) : ℝ)) ^ (n - r) *
            E_rows idxDist (r + 1) g * E_sub idxDist S (n - r) G) + F (n + 1) := by
        rw [Finset.sum_range_succ]
        congr 1
        · apply Finset.sum_congr rfl; intro r _; rw [pow_succ]; ring
        · simp only [F, Nat.choose_self, Nat.sub_self, pow_zero, pow_succ]; ring
      have hT2 : (∑ r ∈ Finset.range (n + 1),
            (Nat.choose n r : ℝ) * (1 / ((k + 1 : Nat) : ℝ)) ^ r *
              ((k : ℝ) / ((k + 1 : Nat) : ℝ)) ^ (n - r) *
            E_rows idxDist r g * ((k : ℝ) * E_sub idxDist S (n - r + 1) G) / ((k + 1 : Nat) : ℝ)) =
          F 0 + ∑ r ∈ Finset.range n,
            (Nat.choose n (r + 1) : ℝ) * (1 / ((k + 1 : Nat) : ℝ)) ^ (r + 1) *
              ((k : ℝ) / ((k + 1 : Nat) : ℝ)) ^ (n - r) *
            E_rows idxDist (r + 1) g * E_sub idxDist S (n - r) G := by
        rw [Finset.sum_range_succ']
        rw [add_comm]
        congr 1
        · simp only [F, Nat.choose_zero_right, Nat.sub_zero, pow_zero, pow_succ]; ring
        · apply Finset.sum_congr rfl; intro r hr
          have hlt : r < n := Finset.mem_range.mp hr
          have hsub : n - (r + 1) + 1 = n - r := by omega
          rw [hsub]
          have hpow : ((k : ℝ) / ((k + 1 : Nat) : ℝ)) ^ (n - (r + 1)) * (k : ℝ) / ((k + 1 : Nat) : ℝ) =
              ((k : ℝ) / ((k + 1 : Nat) : ℝ)) ^ (n - r) := by
            rw [show n - r = (n - (r + 1)) + 1 by omega, pow_succ]; ring
          calc (Nat.choose n (r + 1) : ℝ) * (1 / ((k + 1 : Nat) : ℝ)) ^ (r + 1) *
                ((k : ℝ) / ((k + 1 : Nat) : ℝ)) ^ (n - (r + 1)) *
                E_rows idxDist (r + 1) g * ((k : ℝ) * E_sub idxDist S (n - r) G) / ((k + 1 : Nat) : ℝ)
              = (Nat.choose n (r + 1) : ℝ) * (1 / ((k + 1 : Nat) : ℝ)) ^ (r + 1) *
                (((k : ℝ) / ((k + 1 : Nat) : ℝ)) ^ (n - (r + 1)) * (k : ℝ) / ((k + 1 : Nat) : ℝ)) *
                E_rows idxDist (r + 1) g * E_sub idxDist S (n - r) G := by ring
            _ = _ := by rw [hpow]
      have hRHS : ∑ r ∈ Finset.range (n + 2), F r =
          F 0 + (∑ r ∈ Finset.range n, F (r + 1)) + F (n + 1) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ', add_comm (∑ _ ∈ _, _) (F 0)]
      rw [hT1, hT2, hRHS]
      have hmid : (∑ r ∈ Finset.range n,
            (Nat.choose n r : ℝ) * (1 / ((k + 1 : Nat) : ℝ)) ^ (r + 1) *
              ((k : ℝ) / ((k + 1 : Nat) : ℝ)) ^ (n - r) *
            E_rows idxDist (r + 1) g * E_sub idxDist S (n - r) G) +
          (∑ r ∈ Finset.range n,
            (Nat.choose n (r + 1) : ℝ) * (1 / ((k + 1 : Nat) : ℝ)) ^ (r + 1) *
              ((k : ℝ) / ((k + 1 : Nat) : ℝ)) ^ (n - r) *
            E_rows idxDist (r + 1) g * E_sub idxDist S (n - r) G) =
          ∑ r ∈ Finset.range n, F (r + 1) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro r _
        simp only [F, Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub]
        ring
      rw [← hmid]; ring

/-- **Poisson thinning step (`insert q S`, `q ∉ S`):** Cauchy product turns the binomial split
into an EXACT product of two independent Poisson expectations! -/
theorem poi_insert_prod (idxDist : ProbComp CporsIdx) [NeverFail idxDist]
    {lam : ℝ} (hlam : 0 ≤ lam) (q : Pos) (S : Finset Pos) (hq : q ∉ S)
    (g : List (CporsIdx × CporsH) → ℝ) (G : DigestTape → ℝ) {Bg BG : ℝ}
    (hgnn : ∀ l, 0 ≤ g l) (hgB : ∀ l, g l ≤ Bg)
    (hGnn : ∀ t, 0 ≤ G t) (hGB : ∀ t, G t ≤ BG) :
    (∑' n : Nat, poiWeight (((insert q S).card : ℝ) * lam) n *
        E_sub idxDist (insert q S) n (fun t => g (rowsAt t q) * G (t.filter fun r => decide (r.1 ∈ S)))) =
      (∑' r : Nat, poiWeight lam r * E_rows idxDist r g) *
      (∑' m : Nat, poiWeight ((S.card : ℝ) * lam) m * E_sub idxDist S m G) := by
  set k := S.card
  have hk1 : ((insert q S).card : ℝ) = ((k + 1 : Nat) : ℝ) := by
    rw [Finset.card_insert_of_notMem hq]
  have hBg0 : 0 ≤ max 0 Bg := le_max_left _ _
  have hBG0 : 0 ≤ max 0 BG := le_max_left _ _
  have hs1 : Summable (fun r => ‖poiWeight lam r * E_rows idxDist r g‖) := by
    have heq : (fun r => ‖poiWeight lam r * E_rows idxDist r g‖) =
        (fun r => poiWeight lam r * E_rows idxDist r g) := by
      funext r; exact Real.norm_of_nonneg (mul_nonneg (poiWeight_nonneg hlam r) (E_rows_nonneg idxDist r g hgnn))
    rw [heq]
    exact summable_poiWeight_mul_bound hlam (fun r => E_rows_nonneg idxDist r g hgnn)
      (fun r => E_rows_le_const idxDist r g hBg0 fun l => (hgB l).trans (le_max_right _ _))
  have hs2 : Summable (fun m => ‖poiWeight ((k : ℝ) * lam) m * E_sub idxDist S m G‖) := by
    have hkl : 0 ≤ (k : ℝ) * lam := by positivity
    have heq : (fun m => ‖poiWeight ((k : ℝ) * lam) m * E_sub idxDist S m G‖) =
        (fun m => poiWeight ((k : ℝ) * lam) m * E_sub idxDist S m G) := by
      funext m; exact Real.norm_of_nonneg (mul_nonneg (poiWeight_nonneg hkl m) (E_sub_nonneg idxDist S m G hGnn))
    rw [heq]
    exact summable_poiWeight_mul_bound hkl (fun m => E_sub_nonneg idxDist S m G hGnn)
      (fun m => E_sub_le_const idxDist S m G hBG0 fun t => (hGB t).trans (le_max_right _ _))
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hs1 hs2]
  congr 1; funext n
  rw [hk1, E_sub_insert_split idxDist q S hq n g G hgnn hgB hGnn hGB, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro r hr
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  -- Check exact algebra:
  -- poiWeight ((k+1)*lam) n * C(n, r) * (1/(k+1))^r * (k/(k+1))^(n-r) = poiWeight lam r * poiWeight (k*lam) (n-r)
  have hwt : poiWeight (((k + 1 : Nat) : ℝ) * lam) n *
      ((Nat.choose n r : ℝ) * (1 / ((k + 1 : Nat) : ℝ)) ^ r *
        ((k : ℝ) / ((k + 1 : Nat) : ℝ)) ^ (n - r)) =
      poiWeight lam r * poiWeight ((k : ℝ) * lam) (n - r) := by
    unfold poiWeight
    have hchoose : (Nat.choose n r : ℝ) * (Nat.factorial r : ℝ) * (Nat.factorial (n - r) : ℝ) =
        (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrn
    have hexp : Real.exp (-(((k + 1 : Nat) : ℝ) * lam)) =
        Real.exp (-lam) * Real.exp (-((k : ℝ) * lam)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hpow : (((k + 1 : Nat) : ℝ) * lam) ^ n =
        (((k + 1 : Nat) : ℝ) ^ r * ((k + 1 : Nat) : ℝ) ^ (n - r)) * (lam ^ r * lam ^ (n - r)) := by
      rw [mul_pow, ← pow_add, ← pow_add, Nat.add_sub_of_le hrn]
    have hpow2 : ((k : ℝ) * lam) ^ (n - r) = (k : ℝ) ^ (n - r) * lam ^ (n - r) := mul_pow _ _ _
    have hk1_pos : ((k + 1 : Nat) : ℝ) ≠ 0 := by positivity
    have hfr : (Nat.factorial r : ℝ) ≠ 0 := by positivity
    have hfnr : (Nat.factorial (n - r) : ℝ) ≠ 0 := by positivity
    have hfn : (Nat.factorial n : ℝ) ≠ 0 := by positivity
    rw [hexp, hpow, hpow2, div_pow, div_pow, one_pow]
    have hch_div : (Nat.choose n r : ℝ) / (Nat.factorial n : ℝ) =
        1 / ((Nat.factorial r : ℝ) * (Nat.factorial (n - r) : ℝ)) := by
      rw [div_eq_div_iff hfn (mul_ne_zero hfr hfnr)]
      linarith
    calc Real.exp (-lam) * Real.exp (-((k : ℝ) * lam)) *
          (((k + 1 : Nat) : ℝ) ^ r * ((k + 1 : Nat) : ℝ) ^ (n - r) * (lam ^ r * lam ^ (n - r))) /
          (Nat.factorial n : ℝ) *
          ((Nat.choose n r : ℝ) * (1 / ((k + 1 : Nat) : ℝ) ^ r) *
            ((k : ℝ) ^ (n - r) / ((k + 1 : Nat) : ℝ) ^ (n - r)))
        = Real.exp (-lam) * Real.exp (-((k : ℝ) * lam)) *
          (lam ^ r * ((k : ℝ) ^ (n - r) * lam ^ (n - r))) *
          ((Nat.choose n r : ℝ) / (Nat.factorial n : ℝ)) *
          ((((k + 1 : Nat) : ℝ) ^ r / ((k + 1 : Nat) : ℝ) ^ r) *
            (((k + 1 : Nat) : ℝ) ^ (n - r) / ((k + 1 : Nat) : ℝ) ^ (n - r))) := by ring
      _ = Real.exp (-lam) * Real.exp (-((k : ℝ) * lam)) *
          (lam ^ r * ((k : ℝ) ^ (n - r) * lam ^ (n - r))) *
          (1 / ((Nat.factorial r : ℝ) * (Nat.factorial (n - r) : ℝ))) * (1 * 1) := by
            rw [hch_div, div_self (pow_ne_zero _ hk1_pos), div_self (pow_ne_zero _ hk1_pos)]
      _ = Real.exp (-lam) * lam ^ r / (Nat.factorial r : ℝ) *
          (Real.exp (-((k : ℝ) * lam)) * ((k : ℝ) ^ (n - r) * lam ^ (n - r)) /
            (Nat.factorial (n - r) : ℝ)) := by ring
  calc poiWeight (((k + 1 : Nat) : ℝ) * lam) n *
        ((Nat.choose n r : ℝ) * (1 / ((k + 1 : Nat) : ℝ)) ^ r *
          ((k : ℝ) / ((k + 1 : Nat) : ℝ)) ^ (n - r) *
          E_rows idxDist r g * E_sub idxDist S (n - r) G)
      = (poiWeight (((k + 1 : Nat) : ℝ) * lam) n *
          ((Nat.choose n r : ℝ) * (1 / ((k + 1 : Nat) : ℝ)) ^ r *
            ((k : ℝ) / ((k + 1 : Nat) : ℝ)) ^ (n - r))) *
        E_rows idxDist r g * E_sub idxDist S (n - r) G := by ring
    _ = poiWeight lam r * poiWeight ((k : ℝ) * lam) (n - r) *
        E_rows idxDist r g * E_sub idxDist S (n - r) G := by rw [hwt]
    _ = poiWeight lam r * E_rows idxDist r g *
        (poiWeight ((k : ℝ) * lam) (n - r) * E_sub idxDist S (n - r) G) := by ring

/-- **Full Poisson thinning for products across `S : Finset Pos`:**
`E_{Poi(|S|*λ)}[∏_{p ∈ S} g (rowsAt t p)] = (E_{Poi(λ)}[g])^{|S|}`. -/
theorem poi_prod_eq_pow (idxDist : ProbComp CporsIdx) [NeverFail idxDist]
    {lam : ℝ} (hlam : 0 ≤ lam) (g : List (CporsIdx × CporsH) → ℝ) {B : ℝ}
    (_hg0 : g [] = 1) (hgnn : ∀ l, 0 ≤ g l) (hgB : ∀ l, g l ≤ B) (_hB1 : 1 ≤ B) :
    ∀ S : Finset Pos,
      (∑' n : Nat, poiWeight ((S.card : ℝ) * lam) n *
        E_sub idxDist S n (fun t => ∏ p ∈ S, g (rowsAt t p))) =
      (∑' r : Nat, poiWeight lam r * E_rows idxDist r g) ^ S.card := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.card_empty, Nat.cast_zero, zero_mul, Finset.prod_empty, pow_zero]
      have hterm : ∀ n : Nat, poiWeight 0 n * E_sub idxDist ∅ n (fun _ => 1) = if n = 0 then 1 else 0 := by
        intro n; cases n with
        | zero => simp [poiWeight, E_sub]
        | succ n => simp [poiWeight, E_sub]
      simp_rw [hterm, tsum_ite_eq]
  | @insert q S hq ih =>
      have hB_pow : ∀ t : DigestTape, ∏ p ∈ S, g (rowsAt t p) ≤ B ^ S.card := by
        intro t
        calc ∏ p ∈ S, g (rowsAt t p) ≤ ∏ _p ∈ S, B :=
              Finset.prod_le_prod (fun _ _ => hgnn _) (fun _ _ => hgB _)
          _ = B ^ S.card := by simp
      have hprod_eq : (fun t : DigestTape => ∏ p ∈ insert q S, g (rowsAt t p)) =
          (fun t : DigestTape => g (rowsAt t q) *
            ∏ p ∈ S, g (rowsAt (t.filter fun r => decide (r.1 ∈ S)) p)) := by
        funext t
        rw [Finset.prod_insert hq]
        congr 1
        apply Finset.prod_congr rfl; intro p hp
        congr 1
        simp only [rowsAt, List.filter_filter]
        congr 1; apply List.filter_congr; intro r _
        by_cases hrp : r.1 = p
        · simp [hrp, hp]
        · simp [hrp]
      rw [hprod_eq, poi_insert_prod idxDist hlam q S hq g (fun t => ∏ p ∈ S, g (rowsAt t p))
        hgnn hgB (fun _ => Finset.prod_nonneg fun _ _ => hgnn _) hB_pow,
        ih, Finset.card_insert_of_notMem hq, pow_succ']

/-- **Poisson thinning for a single position's marginal expectation:**
`E_{Poi(2^43 * λ)}[g (rowsAt t q)] = E_{Poi(λ)}[g]`. -/
theorem poi_single_pos (idxDist : ProbComp CporsIdx) [NeverFail idxDist]
    {lam : ℝ} (hlam : 0 ≤ lam) (q : Pos)
    (g : List (CporsIdx × CporsH) → ℝ) {B : ℝ}
    (hgnn : ∀ l, 0 ≤ g l) (hgB : ∀ l, g l ≤ B) :
    (∑' n : Nat, poiWeight ((Fintype.card Pos : ℝ) * lam) n *
        E_sub idxDist Finset.univ n (fun t => g (rowsAt t q))) =
      ∑' r : Nat, poiWeight lam r * E_rows idxDist r g := by
  let S : Finset Pos := Finset.univ.erase q
  have hq : q ∉ S := Finset.notMem_erase q Finset.univ
  have hins : insert q S = Finset.univ := Finset.insert_erase (Finset.mem_univ q)
  have hcardS : S.card = 2 ^ 43 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ, card_pos_nat]
  have hE1 : ∀ m : Nat, E_sub idxDist S m (fun _ => (1 : ℝ)) = 1 := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
        have hne : S.card ≠ 0 := by omega
        simp only [E_sub, hne, ↓reduceIte, ih]
        have h1 : ∀ p ∈ S, evalRow idxDist p (fun _ => (1 : ℝ)) = 1 := by
          intro p _; unfold evalRow
          have hsum1 : (fun _ : CporsIdx => (∑ _h : CporsH, (1 : ℝ)) / (2 : ℝ) ^ 9) = fun _ => 1 := by
            funext _; rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
              Finset.prod_const, Finset.card_fin, nsmul_eq_mul, mul_one]; norm_num
          rw [hsum1]; exact expReal_const idxDist (by norm_num)
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
          div_self (by exact_mod_cast hne)]
  have hG1 : (∑' m : Nat, poiWeight ((S.card : ℝ) * lam) m * E_sub idxDist S m (fun _ => 1)) = 1 := by
    simp_rw [hE1, mul_one]
    exact (hasSum_poiWeight _).tsum_eq
  have hfun : (fun t : DigestTape => g (rowsAt t q)) =
      (fun t : DigestTape => g (rowsAt t q) * (fun _ => (1 : ℝ)) (t.filter fun r => decide (r.1 ∈ S))) := by
    funext t; ring
  rw [← Finset.card_univ, ← hins, hfun,
    poi_insert_prod idxDist hlam q S hq g (fun _ => 1) hgnn hgB (fun _ => by norm_num) (fun _ => le_rfl),
    hG1, mul_one]

/-! ### 5. Elementary Real Exponential & Convexity Helpers -/

private theorem max_zero_le_exp_sub_one (u : ℝ) : max 0 u ≤ Real.exp (u - 1) := by
  apply max_le (le_of_lt (Real.exp_pos _))
  linarith [Real.add_one_le_exp (u - 1)]

/-- Convexity of `exp x - 1` on `[0, M]`: for `0 ≤ x ≤ M` and `0 < M`,
`exp x - 1 ≤ (x / M) * (exp M - 1)`. -/
private theorem exp_sub_one_le_of_le {x M : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) (hM : 0 < M) :
    Real.exp x - 1 ≤ (x / M) * (Real.exp M - 1) := by
  have ha : 0 ≤ 1 - x / M := by
    rw [sub_nonneg, div_le_one hM]; exact hxM
  have hb : 0 ≤ x / M := div_nonneg hx0 (le_of_lt hM)
  have hab : (1 - x / M) + (x / M) = 1 := by ring
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ M) ha hb hab
  have harg : (1 - x / M) • (0 : ℝ) + (x / M) • M = x := by
    simp only [smul_eq_mul]; field_simp [ne_of_gt hM]; ring
  rw [harg, smul_eq_mul, smul_eq_mul, Real.exp_zero, mul_one] at hconv
  linarith

/-- For `0 ≤ x < 1`, `exp x - 1 ≤ x / (1 - x)` (from `1 - x ≤ exp (-x)`). -/
private theorem exp_sub_one_le_div {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.exp x - 1 ≤ x / (1 - x) := by
  have hpos : 0 < 1 - x := sub_pos.mpr hx1
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : Real.exp x ≤ (1 - x)⁻¹ := by
    have hinv := inv_anti₀ hpos h1
    rwa [Real.exp_neg, inv_inv] at hinv
  have h3 : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [ne_of_gt hpos]; ring
  linarith

private theorem exp_le_eUb_pow {x : ℝ} {k : Nat} (hxk : x ≤ (k : ℝ)) :
    Real.exp x ≤ ((27183 / 10000 : ℝ)) ^ k := by
  have he : Real.exp 1 ≤ (27183 / 10000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  calc Real.exp x ≤ Real.exp (k : ℝ) := Real.exp_le_exp.mpr hxk
    _ = Real.exp ((k : ℝ) * 1) := by rw [mul_one]
    _ = (Real.exp 1) ^ k := Real.exp_nat_mul 1 k
    _ ≤ ((27183 / 10000 : ℝ)) ^ k := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) he k

private theorem exp_neg_le_eLb_inv_pow (k : Nat) :
    Real.exp (-(k : ℝ)) ≤ ((27182 / 10000 : ℝ))⁻¹ ^ k := by
  have he : (27182 / 10000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [Real.exp_neg, show (k : ℝ) = (k : ℝ) * 1 by ring, Real.exp_nat_mul, ← inv_pow]
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) he) k

private theorem exp_neg_lamPos_le : Real.exp (-lamPos) ≤ (32 / 33 : ℝ) ^ 4 := by
  have hlam : (1 / 8 : ℝ) ≤ lamPos := by unfold lamPos muTot; norm_num
  have h1 : (33 / 32 : ℝ) ≤ Real.exp (lamPos / 4) := by
    have := Real.add_one_le_exp (lamPos / 4)
    linarith
  have h4 : ((33 / 32 : ℝ)) ^ 4 ≤ Real.exp lamPos := by
    calc ((33 / 32 : ℝ)) ^ 4 ≤ (Real.exp (lamPos / 4)) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
      _ = Real.exp (4 * (lamPos / 4)) := by rw [← Real.exp_nat_mul]; norm_num
      _ = Real.exp lamPos := by ring_nf
  rw [Real.exp_neg]
  calc (Real.exp lamPos)⁻¹ ≤ (((33 / 32 : ℝ)) ^ 4)⁻¹ := inv_anti₀ (by positivity) h4
    _ = (32 / 33 : ℝ) ^ 4 := by norm_num

/-! ### 6. Per-Bin MGF & Tail Bounds (`r = 1..23`, `r = 24..41`, `r ≥ 42`) -/

/-- Scaling factor `pPow * 2^-43 = 37500 / 2^59`. -/
noncomputable def cPow : ℝ := (POW_THRESH : ℝ) / (2 : ℝ) ^ 16 / (2 : ℝ) ^ 43

/-- Tilting parameter `L = 215 / threshReal`. -/
noncomputable def tiltL : ℝ := 215 / threshReal

private theorem tiltL_pos : 0 < tiltL := by
  unfold tiltL threshReal; norm_num

private theorem tiltL_mul_thresh : tiltL * threshReal = 215 := by
  unfold tiltL
  have hne : threshReal ≠ 0 := by unfold threshReal; norm_num
  exact div_mul_cancel₀ 215 hne

private theorem cPow_pos : 0 < cPow := by unfold cPow POW_THRESH; positivity

private theorem cPow_nonneg : 0 ≤ cPow := le_of_lt cPow_pos

/-- `m0 r = L * cPow * w0 r`. -/
noncomputable def m0 (r : Nat) : ℝ := tiltL * cPow * w0 r

private theorem w0_eq_prod9 {r : Nat} (hr : 1 ≤ r) :
    w0 r = ((9 * r : ℝ) * (9 * r - 1) * (9 * r - 2) * (9 * r - 3) * (9 * r - 4) *
            (9 * r - 5) * (9 * r - 6) * (9 * r - 7) * (9 * r - 8)) / ((2 : ℝ) ^ 17) ^ 9 := by
  unfold w0
  rw [div_mul_eq_mul_div]
  congr 1
  have hnat : Nat.factorial 9 * Nat.choose (9 * r) 9 = Nat.descFactorial (9 * r) 9 :=
    (Nat.descFactorial_eq_factorial_mul_choose (9 * r) 9).symm
  have hdesc : Nat.descFactorial (9 * r) 9 =
      (9 * r) * (9 * r - 1) * (9 * r - 2) * (9 * r - 3) * (9 * r - 4) *
      (9 * r - 5) * (9 * r - 6) * (9 * r - 7) * (9 * r - 8) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
    ring
  have hcast : ((Nat.factorial 9 * Nat.choose (9 * r) 9 : Nat) : ℝ) =
      (Nat.factorial 9 : ℝ) * (Nat.choose (9 * r) 9 : ℝ) := by push_cast; rfl
  rw [← hcast, hnat, hdesc]
  have h8 : 8 ≤ 9 * r := by omega
  push_cast [Nat.cast_sub (by omega : 1 ≤ 9 * r), Nat.cast_sub (by omega : 2 ≤ 9 * r),
    Nat.cast_sub (by omega : 3 ≤ 9 * r), Nat.cast_sub (by omega : 4 ≤ 9 * r),
    Nat.cast_sub (by omega : 5 ≤ 9 * r), Nat.cast_sub (by omega : 6 ≤ 9 * r),
    Nat.cast_sub (by omega : 7 ≤ 9 * r), Nat.cast_sub h8]
  ring

private theorem m0_pos {r : Nat} (hr : 1 ≤ r) : 0 < m0 r := by
  unfold m0 w0 cPow tiltL threshReal POW_THRESH
  have hch : 0 < Nat.choose (9 * r) 9 := Nat.choose_pos (by omega)
  have hchR : (0 : ℝ) < (Nat.choose (9 * r) 9 : ℝ) := by exact_mod_cast hch
  positivity

/-- Head bucket function `exp(L * cPow * bucketCover rows)` for `rows.length ≤ 23`, else `1`. -/
noncomputable def headFactor (rows : List (CporsIdx × CporsH)) : ℝ :=
  if rows.length ≤ 23 then Real.exp (tiltL * cPow * bucketCover rows) else 1

private theorem headFactor_empty : headFactor [] = 1 := by
  simp only [headFactor, List.length_nil, Nat.zero_le, ↓reduceIte]
  have h0 : bucketCover [] = 0 := by
    have hle := bucketCover_le_w0 []
    have hnn := bucketCover_nonneg []
    have hw0 : w0 0 = 0 := by unfold w0; simp
    rw [List.length_nil, hw0] at hle
    linarith
  rw [h0, mul_zero, Real.exp_zero]

private theorem headFactor_nonneg (rows : List (CporsIdx × CporsH)) : 0 ≤ headFactor rows := by
  unfold headFactor; split_ifs
  · exact le_of_lt (Real.exp_pos _)
  · norm_num

private theorem headFactor_sub_one_nonneg (rows : List (CporsIdx × CporsH)) :
    0 ≤ headFactor rows - 1 := by
  unfold headFactor; split_ifs
  · exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (mul_nonneg (le_of_lt tiltL_pos) cPow_nonneg) (bucketCover_nonneg rows)))
  · norm_num

private theorem headFactor_le_cap (rows : List (CporsIdx × CporsH)) :
    headFactor rows ≤ Real.exp (tiltL * cPow) := by
  unfold headFactor; split_ifs
  · apply Real.exp_le_exp.mpr
    calc tiltL * cPow * bucketCover rows ≤ tiltL * cPow * 1 :=
          mul_le_mul_of_nonneg_left (bucketCover_le_one rows) (mul_nonneg (le_of_lt tiltL_pos) (by unfold cPow; positivity))
      _ = tiltL * cPow := mul_one _
  · exact Real.one_le_exp (mul_nonneg (le_of_lt tiltL_pos) (by unfold cPow; positivity))

/-- Per-`r` convexity MGF bound for `1 ≤ r ≤ 23`:
`E_rows r (fun l => exp(L * cPow * bucketCover l) - 1) ≤ (3/4)^9 * (exp(m0 r) - 1)`. -/
private theorem E_rows_expm1_conv (idxDist : ProbComp CporsIdx) [NeverFail idxDist]
    {r : Nat} (hr : 1 ≤ r) (hr23 : r ≤ 23) :
    E_rows idxDist r (fun l => headFactor l - 1) ≤ (3 / 4 : ℝ) ^ 9 * (Real.exp (m0 r) - 1) := by
  apply E_rows_le_of_avg_le idxDist (B := (3 / 4 : ℝ) ^ 9 * (Real.exp (m0 r) - 1))
    (C := Real.exp (tiltL * cPow))
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_exp (le_of_lt (m0_pos hr))))
  · intro l
    unfold headFactor; split_ifs
    · exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (mul_nonneg (le_of_lt tiltL_pos) (by unfold cPow; positivity)) (bucketCover_nonneg l)))
    · norm_num
  · intro l; linarith [headFactor_le_cap l]
  · intro ss
    have hm0p := m0_pos hr
    have hpt : ∀ hs : Fin r → CporsH,
        headFactor (List.ofFn fun i => (ss i, hs i)) - 1 ≤
          (bucketCover (List.ofFn fun i => (ss i, hs i)) / w0 r) * (Real.exp (m0 r) - 1) := by
      intro hs
      have hlen : (List.ofFn fun i : Fin r => (ss i, hs i)).length = r := List.length_ofFn
      simp only [headFactor, hlen, hr23, ↓reduceIte]
      have hbc_le : bucketCover (List.ofFn fun i => (ss i, hs i)) ≤ w0 r := by
        simpa [hlen] using bucketCover_le_w0 (List.ofFn fun i => (ss i, hs i))
      have hconv := exp_sub_one_le_of_le
        (mul_nonneg (mul_nonneg (le_of_lt tiltL_pos) (by unfold cPow; positivity)) (bucketCover_nonneg _))
        (mul_le_mul_of_nonneg_left hbc_le (mul_nonneg (le_of_lt tiltL_pos) (by unfold cPow; positivity)))
        hm0p
      refine hconv.trans_eq ?_
      congr 1
      have hlc : tiltL * cPow ≠ 0 := ne_of_gt (mul_pos tiltL_pos cPow_pos)
      exact mul_div_mul_left (bucketCover (List.ofFn fun i => (ss i, hs i))) (w0 r) hlc
    calc (∑ hs : Fin r → CporsH, (headFactor (List.ofFn fun i => (ss i, hs i)) - 1)) / (2 : ℝ) ^ (9 * r)
        ≤ (∑ hs : Fin r → CporsH,
            (bucketCover (List.ofFn fun i => (ss i, hs i)) / w0 r) * (Real.exp (m0 r) - 1)) / (2 : ℝ) ^ (9 * r) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun hs _ => hpt hs) (by positivity)
      _ = ((∑ hs : Fin r → CporsH, bucketCover (List.ofFn fun i => (ss i, hs i))) / (2 : ℝ) ^ (9 * r)) /
            w0 r * (Real.exp (m0 r) - 1) := by
          rw [← Finset.sum_mul, ← Finset.sum_div]; ring
      _ ≤ (w0 r * (3 / 4 : ℝ) ^ 9) / w0 r * (Real.exp (m0 r) - 1) := by
          have hw0p : 0 < w0 r := by
            have := m0_pos hr; unfold m0 at this
            exact pos_of_mul_pos_right this (mul_nonneg (le_of_lt tiltL_pos) (by unfold cPow; positivity))
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (expected_bucketCover_le ss) (le_of_lt hw0p))
            (sub_nonneg.mpr (Real.one_le_exp (le_of_lt hm0p)))
      _ = (3 / 4 : ℝ) ^ 9 * (Real.exp (m0 r) - 1) := by
          have hw0ne : w0 r ≠ 0 := by
            have := m0_pos hr; unfold m0 at this
            exact ne_of_gt (pos_of_mul_pos_right this (mul_nonneg (le_of_lt tiltL_pos) (by unfold cPow; positivity)))
          field_simp [hw0ne]

/-- Per-`r` 1-threshold Hoeffding MGF bound at `z = 15/16` for `r = 22, 23`. -/
private theorem E_rows_expm1_hoeff (idxDist : ProbComp CporsIdx) [NeverFail idxDist]
    {r : Nat} (hr : 1 ≤ r) (hr23 : r ≤ 23) :
    let A : ℝ := (15 / 16 : ℝ) ^ 9
    E_rows idxDist r (fun l => headFactor l - 1) ≤
      ((3 / 4 : ℝ) ^ 9 / A) * Real.exp (m0 r * A) +
      Real.exp (m0 r - 8 * (9 * r : ℝ) * (15 / 16 - 3 / 4 : ℝ) ^ 2) := by
  intro A
  have hA : 0 < A := by unfold A; positivity
  apply E_rows_le_of_avg_le idxDist
    (C := Real.exp (tiltL * cPow))
  · positivity
  · intro l
    unfold headFactor; split_ifs
    · exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (mul_nonneg (le_of_lt tiltL_pos) (by unfold cPow; positivity)) (bucketCover_nonneg l)))
    · norm_num
  · intro l; linarith [headFactor_le_cap l]
  · intro ss
    have hm0p := m0_pos hr
    let bad : Finset (Fin r → CporsH) := Finset.univ.filter fun hs =>
      (15 / 16 : ℝ) * (9 * r : ℝ) ≤ ∑ i : Fin r, ∑ j : Fin 9, if hs i j then (1 / 2 : ℝ) else 1
    let good : Finset (Fin r → CporsH) := Finset.univ.filter fun hs =>
      ¬ ((15 / 16 : ℝ) * (9 * r : ℝ) ≤ ∑ i : Fin r, ∑ j : Fin 9, if hs i j then (1 / 2 : ℝ) else 1)
    have hsplit : ∑ hs : Fin r → CporsH, (headFactor (List.ofFn fun i => (ss i, hs i)) - 1) =
        (∑ hs ∈ good, (headFactor (List.ofFn fun i => (ss i, hs i)) - 1)) +
        (∑ hs ∈ bad, (headFactor (List.ofFn fun i => (ss i, hs i)) - 1)) := by
      rw [add_comm]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
    rw [hsplit, add_div]
    apply add_le_add
    · -- Good set: sumWeight < (15/16) * 9r -> bucketCover ≤ w0 r * A -> convexity on [0, m0 r * A]!
      have hpt_good : ∀ hs ∈ good,
          headFactor (List.ofFn fun i => (ss i, hs i)) - 1 ≤
            (bucketCover (List.ofFn fun i => (ss i, hs i)) / (w0 r * A)) * Real.exp (m0 r * A) := by
        intro hs hhs
        simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hhs
        have hlen : (List.ofFn fun i : Fin r => (ss i, hs i)).length = r := List.length_ofFn
        simp only [headFactor, hlen, hr23, ↓reduceIte]
        have hsw_eq : sumWeight (List.ofFn fun i : Fin r => (ss i, hs i)) =
            ∑ i : Fin r, ∑ j : Fin 9, if hs i j then (1 / 2 : ℝ) else 1 := by
          unfold sumWeight
          rw [List.map_ofFn, List.sum_ofFn]
          rfl
        have hmac := bucketCover_le_maclaurin (rows := List.ofFn fun i : Fin r => (ss i, hs i)) (by omega)
        rw [hlen, hsw_eq] at hmac
        have hdiv_lt : (∑ i : Fin r, ∑ j : Fin 9, if hs i j then (1 / 2 : ℝ) else 1) / (9 * r : ℝ) ≤ 15 / 16 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        have hbc_le : bucketCover (List.ofFn fun i => (ss i, hs i)) ≤ w0 r * A := by
          refine hmac.trans ?_
          apply mul_le_mul_of_nonneg_left _ (w0_nonneg r)
          exact pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (by positivity)) hdiv_lt 9
        have hconv := exp_sub_one_le_of_le
          (mul_nonneg (mul_nonneg (le_of_lt tiltL_pos) cPow_nonneg) (bucketCover_nonneg _))
          (by
            calc tiltL * cPow * bucketCover (List.ofFn fun i => (ss i, hs i))
                ≤ tiltL * cPow * (w0 r * A) := mul_le_mul_of_nonneg_left hbc_le (mul_nonneg (le_of_lt tiltL_pos) cPow_nonneg)
              _ = m0 r * A := by unfold m0; ring)
          (mul_pos hm0p hA)
        have hexp_le : Real.exp (m0 r * A) - 1 ≤ Real.exp (m0 r * A) := by linarith
        have hratio : tiltL * cPow * bucketCover (List.ofFn fun i => (ss i, hs i)) / (m0 r * A) =
            bucketCover (List.ofFn fun i => (ss i, hs i)) / (w0 r * A) := by
          unfold m0
          have hlc : tiltL * cPow ≠ 0 := ne_of_gt (mul_pos tiltL_pos cPow_pos)
          rw [mul_assoc (tiltL * cPow) (w0 r) A]
          exact mul_div_mul_left _ _ hlc
        rw [hratio] at hconv
        have hwa_nn : 0 ≤ w0 r * A := mul_nonneg (w0_nonneg r) (le_of_lt hA)
        exact hconv.trans (mul_le_mul_of_nonneg_left hexp_le (div_nonneg (bucketCover_nonneg _) hwa_nn))
      have hw0p : 0 < w0 r := by
        unfold m0 at hm0p
        exact pos_of_mul_pos_right hm0p (mul_nonneg (le_of_lt tiltL_pos) (by unfold cPow; positivity))
      have hwa_nn : 0 ≤ w0 r * A := mul_nonneg (w0_nonneg r) (le_of_lt hA)
      have h2r_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (9 * r) := by positivity
      calc (∑ hs ∈ good, (headFactor (List.ofFn fun i => (ss i, hs i)) - 1)) / (2 : ℝ) ^ (9 * r)
          ≤ (∑ hs ∈ good, (bucketCover (List.ofFn fun i => (ss i, hs i)) / (w0 r * A)) * Real.exp (m0 r * A)) / (2 : ℝ) ^ (9 * r) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hpt_good) h2r_nn
        _ ≤ (∑ hs : Fin r → CporsH, (bucketCover (List.ofFn fun i => (ss i, hs i)) / (w0 r * A)) * Real.exp (m0 r * A)) / (2 : ℝ) ^ (9 * r) :=
            div_le_div_of_nonneg_right
              (Finset.sum_le_univ_sum_of_nonneg fun _ => mul_nonneg (div_nonneg (bucketCover_nonneg _) hwa_nn) (le_of_lt (Real.exp_pos _)))
              h2r_nn
        _ = ((∑ hs : Fin r → CporsH, bucketCover (List.ofFn fun i => (ss i, hs i))) / (2 : ℝ) ^ (9 * r)) / (w0 r * A) * Real.exp (m0 r * A) := by
            rw [← Finset.sum_mul, ← Finset.sum_div]; ring
        _ ≤ (w0 r * (3 / 4 : ℝ) ^ 9) / (w0 r * A) * Real.exp (m0 r * A) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (expected_bucketCover_le ss) (by positivity)) (le_of_lt (Real.exp_pos _))
        _ = ((3 / 4 : ℝ) ^ 9 / A) * Real.exp (m0 r * A) := by
            have hw0ne : w0 r ≠ 0 := ne_of_gt hw0p
            field_simp [hw0ne]
    · -- Bad set: bound headFactor - 1 ≤ exp(m0 r) and use hoeffding_sumWeight!
      have hpt_bad : ∀ hs ∈ bad, headFactor (List.ofFn fun i => (ss i, hs i)) - 1 ≤ Real.exp (m0 r) := by
        intro hs _
        have hlen : (List.ofFn fun i : Fin r => (ss i, hs i)).length = r := List.length_ofFn
        simp only [headFactor, hlen, hr23, ↓reduceIte]
        have hbc_le : bucketCover (List.ofFn fun i => (ss i, hs i)) ≤ w0 r := by
          simpa [hlen] using bucketCover_le_w0 (List.ofFn fun i => (ss i, hs i))
        have he : Real.exp (tiltL * cPow * bucketCover (List.ofFn fun i => (ss i, hs i))) ≤ Real.exp (m0 r) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hbc_le (mul_nonneg (le_of_lt tiltL_pos) (by unfold cPow; positivity)))
        linarith
      calc (∑ hs ∈ bad, (headFactor (List.ofFn fun i => (ss i, hs i)) - 1)) / (2 : ℝ) ^ (9 * r)
          ≤ (∑ _hs ∈ bad, Real.exp (m0 r)) / (2 : ℝ) ^ (9 * r) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hpt_bad) (by positivity)
        _ = ((bad.card : ℝ) / (2 : ℝ) ^ (9 * r)) * Real.exp (m0 r) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_div_right_comm]
        _ ≤ Real.exp (-8 * (9 * r : ℝ) * (15 / 16 - 3 / 4 : ℝ) ^ 2) * Real.exp (m0 r) :=
            mul_le_mul_of_nonneg_right (hoeffding_sumWeight hr (by norm_num)) (le_of_lt (Real.exp_pos _))
        _ = Real.exp (m0 r - 8 * (9 * r : ℝ) * (15 / 16 - 3 / 4 : ℝ) ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring

/-! ### 7. Exact Numerical Verification (Kernel `norm_num` on Rational Ceilings) -/

private theorem head_term_bound_small (idxDist : ProbComp CporsIdx) [NeverFail idxDist]
    {r : Nat} (hr : 1 ≤ r) (hr23 : r ≤ 23) (hm0 : m0 r < 1 / 2) {C : ℝ}
    (hC : (2 : ℝ) ^ 43 * ((32 / 33 : ℝ) ^ 4 * lamPos ^ r / (Nat.factorial r : ℝ)) *
        ((3 / 4 : ℝ) ^ 9 * (m0 r / (1 - m0 r))) ≤ C) :
    (2 : ℝ) ^ 43 * (poiWeight lamPos r * E_rows idxDist r (fun l => headFactor l - 1)) ≤ C := by
  have hpr : poiWeight lamPos r ≤ (32 / 33 : ℝ) ^ 4 * lamPos ^ r / (Nat.factorial r : ℝ) := by
    unfold poiWeight
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right exp_neg_lamPos_le (by unfold lamPos muTot; positivity)) (by positivity)
  have hE : E_rows idxDist r (fun l => headFactor l - 1) ≤ (3 / 4 : ℝ) ^ 9 * (m0 r / (1 - m0 r)) :=
    (E_rows_expm1_conv idxDist hr hr23).trans
      (mul_le_mul_of_nonneg_left (exp_sub_one_le_div (le_of_lt (m0_pos hr)) (by linarith)) (by positivity))
  have hEnn : 0 ≤ E_rows idxDist r (fun l => headFactor l - 1) :=
    E_rows_nonneg idxDist r _ fun l => by
      unfold headFactor; split_ifs
      · exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (mul_nonneg (le_of_lt tiltL_pos) (by unfold cPow; positivity)) (bucketCover_nonneg l)))
      · norm_num
  have hmul : poiWeight lamPos r * E_rows idxDist r (fun l => headFactor l - 1) ≤
      ((32 / 33 : ℝ) ^ 4 * lamPos ^ r / (Nat.factorial r : ℝ)) * ((3 / 4 : ℝ) ^ 9 * (m0 r / (1 - m0 r))) :=
    mul_le_mul hpr hE hEnn (by unfold lamPos muTot; positivity)
  exact (mul_le_mul_of_nonneg_left hmul (by positivity)).trans (by linarith)

private theorem head_term_bound_med (idxDist : ProbComp CporsIdx) [NeverFail idxDist]
    {r : Nat} (hr : 1 ≤ r) (hr23 : r ≤ 23) {k : Nat} (hm0 : m0 r ≤ (k : ℝ)) {C : ℝ}
    (hC : (2 : ℝ) ^ 43 * ((32 / 33 : ℝ) ^ 4 * lamPos ^ r / (Nat.factorial r : ℝ)) *
        ((3 / 4 : ℝ) ^ 9 * (27183 / 10000 : ℝ) ^ k) ≤ C) :
    (2 : ℝ) ^ 43 * (poiWeight lamPos r * E_rows idxDist r (fun l => headFactor l - 1)) ≤ C := by
  have hpr : poiWeight lamPos r ≤ (32 / 33 : ℝ) ^ 4 * lamPos ^ r / (Nat.factorial r : ℝ) := by
    unfold poiWeight
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right exp_neg_lamPos_le (by unfold lamPos muTot; positivity)) (by positivity)
  have hE : E_rows idxDist r (fun l => headFactor l - 1) ≤ (3 / 4 : ℝ) ^ 9 * (27183 / 10000 : ℝ) ^ k :=
    (E_rows_expm1_conv idxDist hr hr23).trans
      (mul_le_mul_of_nonneg_left (by linarith [exp_le_eUb_pow hm0]) (by positivity))
  have hEnn : 0 ≤ E_rows idxDist r (fun l => headFactor l - 1) :=
    E_rows_nonneg idxDist r _ fun l => by
      unfold headFactor; split_ifs
      · exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (mul_nonneg (le_of_lt tiltL_pos) (by unfold cPow; positivity)) (bucketCover_nonneg l)))
      · norm_num
  have hmul : poiWeight lamPos r * E_rows idxDist r (fun l => headFactor l - 1) ≤
      ((32 / 33 : ℝ) ^ 4 * lamPos ^ r / (Nat.factorial r : ℝ)) * ((3 / 4 : ℝ) ^ 9 * (27183 / 10000 : ℝ) ^ k) :=
    mul_le_mul hpr hE hEnn (by unfold lamPos muTot; positivity)
  exact (mul_le_mul_of_nonneg_left hmul (by positivity)).trans (by linarith)

private theorem head_term_bound_hoeff (idxDist : ProbComp CporsIdx) [NeverFail idxDist]
    {r : Nat} (hr : 1 ≤ r) (hr23 : r ≤ 23) {k1 k2 : Nat}
    (hk1 : m0 r * (15 / 16 : ℝ) ^ 9 ≤ (k1 : ℝ))
    (hk2 : m0 r - 8 * (9 * r : ℝ) * (15 / 16 - 3 / 4 : ℝ) ^ 2 ≤ (k2 : ℝ)) {C : ℝ}
    (hC : (2 : ℝ) ^ 43 * ((32 / 33 : ℝ) ^ 4 * lamPos ^ r / (Nat.factorial r : ℝ)) *
        (((3 / 4 : ℝ) ^ 9 / (15 / 16 : ℝ) ^ 9) * (27183 / 10000 : ℝ) ^ k1 +
          (27183 / 10000 : ℝ) ^ k2) ≤ C) :
    (2 : ℝ) ^ 43 * (poiWeight lamPos r * E_rows idxDist r (fun l => headFactor l - 1)) ≤ C := by
  have hpr : poiWeight lamPos r ≤ (32 / 33 : ℝ) ^ 4 * lamPos ^ r / (Nat.factorial r : ℝ) := by
    unfold poiWeight
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right exp_neg_lamPos_le (by unfold lamPos muTot; positivity)) (by positivity)
  have hE : E_rows idxDist r (fun l => headFactor l - 1) ≤
      ((3 / 4 : ℝ) ^ 9 / (15 / 16 : ℝ) ^ 9) * (27183 / 10000 : ℝ) ^ k1 + (27183 / 10000 : ℝ) ^ k2 :=
    (E_rows_expm1_hoeff idxDist hr hr23).trans
      (add_le_add (mul_le_mul_of_nonneg_left (exp_le_eUb_pow hk1) (by positivity)) (exp_le_eUb_pow hk2))
  have hEnn : 0 ≤ E_rows idxDist r (fun l => headFactor l - 1) :=
    E_rows_nonneg idxDist r _ fun l => by
      unfold headFactor; split_ifs
      · exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (mul_nonneg (le_of_lt tiltL_pos) (by unfold cPow; positivity)) (bucketCover_nonneg l)))
      · norm_num
  have hmul : poiWeight lamPos r * E_rows idxDist r (fun l => headFactor l - 1) ≤
      ((32 / 33 : ℝ) ^ 4 * lamPos ^ r / (Nat.factorial r : ℝ)) *
        (((3 / 4 : ℝ) ^ 9 / (15 / 16 : ℝ) ^ 9) * (27183 / 10000 : ℝ) ^ k1 + (27183 / 10000 : ℝ) ^ k2) :=
    mul_le_mul hpr hE hEnn (by unfold lamPos muTot; positivity)
  exact (mul_le_mul_of_nonneg_left hmul (by positivity)).trans (by linarith)

/-- Exact head MGF exponent sum bound:
`2^43 * ∑_{r=1}^{23} poiWeight lamPos r * E_rows r (headFactor - 1) ≤ 144`. -/
private theorem head_mgf_sum_le_144 (idxDist : ProbComp CporsIdx) [NeverFail idxDist] :
    (2 : ℝ) ^ 43 * (∑ r ∈ Finset.Icc 1 23, poiWeight lamPos r * E_rows idxDist r (fun l => headFactor l - 1)) ≤
      144 := by
  rw [Finset.mul_sum]
  have hIcc : Finset.Icc 1 23 =
      {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23} := by
    decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true]
  -- Helper tactic block: each term bounded cleanly by norm_num!
  have h1  := head_term_bound_small idxDist (r := 1)  (by omega) (by omega) (by unfold m0 tiltL threshReal cPow POW_THRESH; rw [w0_eq_prod9 (by omega)]; norm_num) (C := 6 / 1000)      (by unfold m0 tiltL threshReal cPow POW_THRESH lamPos muTot; rw [w0_eq_prod9 (by omega)]; norm_num [Nat.factorial])
  have h2  := head_term_bound_small idxDist (r := 2)  (by omega) (by omega) (by unfold m0 tiltL threshReal cPow POW_THRESH; rw [w0_eq_prod9 (by omega)]; norm_num) (C := 17317 / 1000)  (by unfold m0 tiltL threshReal cPow POW_THRESH lamPos muTot; rw [w0_eq_prod9 (by omega)]; norm_num [Nat.factorial])
  have h3  := head_term_bound_small idxDist (r := 3)  (by omega) (by omega) (by unfold m0 tiltL threshReal cPow POW_THRESH; rw [w0_eq_prod9 (by omega)]; norm_num) (C := 69554 / 1000)  (by unfold m0 tiltL threshReal cPow POW_THRESH lamPos muTot; rw [w0_eq_prod9 (by omega)]; norm_num [Nat.factorial])
  have h4  := head_term_bound_small idxDist (r := 4)  (by omega) (by omega) (by unfold m0 tiltL threshReal cPow POW_THRESH; rw [w0_eq_prod9 (by omega)]; norm_num) (C := 43660 / 1000)  (by unfold m0 tiltL threshReal cPow POW_THRESH lamPos muTot; rw [w0_eq_prod9 (by omega)]; norm_num [Nat.factorial])
  have h5  := head_term_bound_small idxDist (r := 5)  (by omega) (by omega) (by unfold m0 tiltL threshReal cPow POW_THRESH; rw [w0_eq_prod9 (by omega)]; norm_num) (C := 10275 / 1000)  (by unfold m0 tiltL threshReal cPow POW_THRESH lamPos muTot; rw [w0_eq_prod9 (by omega)]; norm_num [Nat.factorial])
  have h6  := head_term_bound_small idxDist (r := 6)  (by omega) (by omega) (by unfold m0 tiltL threshReal cPow POW_THRESH; rw [w0_eq_prod9 (by omega)]; norm_num) (C := 1286 / 1000)   (by unfold m0 tiltL threshReal cPow POW_THRESH lamPos muTot; rw [w0_eq_prod9 (by omega)]; norm_num [Nat.factorial])
  have h7  := head_term_bound_small idxDist (r := 7)  (by omega) (by omega) (by unfold m0 tiltL threshReal cPow POW_THRESH; rw [w0_eq_prod9 (by omega)]; norm_num) (C := 103 / 1000)    (by unfold m0 tiltL threshReal cPow POW_THRESH lamPos muTot; rw [w0_eq_prod9 (by omega)]; norm_num [Nat.factorial])
  have h8  := head_term_bound_small idxDist (r := 8)  (by omega) (by omega) (by unfold m0 tiltL threshReal cPow POW_THRESH; rw [w0_eq_prod9 (by omega)]; norm_num) (C := 6 / 1000)      (by unfold m0 tiltL threshReal cPow POW_THRESH lamPos muTot; rw [w0_eq_prod9 (by omega)]; norm_num [Nat.factorial])
  have h9  := head_term_bound_small idxDist (r := 9)  (by omega) (by omega) (by unfold m0 tiltL threshReal cPow POW_THRESH; rw [w0_eq_prod9 (by omega)]; norm_num) (C := 1 / 1000)      (by unfold m0 tiltL threshReal cPow POW_THRESH lamPos muTot; rw [w0_eq_prod9 (by omega)]; norm_num [Nat.factorial])
  have h10 := head_term_bound_small idxDist (r := 10) (by omega) (by omega) (by unfold m0 tiltL threshReal cPow POW_THRESH; rw [w0_eq_prod9 (by omega)]; norm_num) (C := 1 / 1000)      (by unfold m0 tiltL threshReal cPow POW_THRESH lamPos muTot; rw [w0_eq_prod9 (by omega)]; norm_num [Nat.factorial])
  have h11 := head_term_bound_small idxDist (r := 11) (by omega) (by omega) (by unfold m0 tiltL threshReal cPow POW_THRESH; rw [w0_eq_prod9 (by omega)]; norm_num) (C := 1 / 1000)      (by unfold m0 tiltL threshReal cPow POW_THRESH lamPos muTot; rw [w0_eq_prod9 (by omega)]; norm_num [Nat.factorial])
  have h12 := head_term_bound_small idxDist (r := 12) (by omega) (by omega) (by unfold m0 tiltL threshReal cPow POW_THRESH; rw [w0_eq_prod9 (by omega)]; norm_num) (C := 1 / 1000)      (by unfold m0 tiltL threshReal cPow POW_THRESH lamPos muTot; rw [w0_eq_prod9 (by omega)]; norm_num [Nat.factorial])
  have h13 := head_term_bound_med   idxDist (r := 13) (by omega) (by omega) (k := 1)  (by unfold m0 tiltL threshReal cPow POW_THRESH; rw [w0_eq_prod9 (by omega)]; norm_num) (C := 1 / 1000) (by unfold lamPos muTot; norm_num [Nat.factorial])
  have h14 := head_term_bound_med   idxDist (r := 14) (by omega) (by omega) (k := 2)  (by unfold m0 tiltL threshReal cPow POW_THRESH; rw [w0_eq_prod9 (by omega)]; norm_num) (C := 1 / 1000) (by unfold lamPos muTot; norm_num [Nat.factorial])
  have h15 := head_term_bound_med   idxDist (r := 15) (by omega) (by omega) (k := 3)  (by unfold m0 tiltL threshReal cPow POW_THRESH; rw [w0_eq_prod9 (by omega)]; norm_num) (C := 1 / 1000) (by unfold lamPos muTot; norm_num [Nat.factorial])
  have h16 := head_term_bound_med   idxDist (r := 16) (by omega) (by omega) (k := 5)  (by unfold m0 tiltL threshReal cPow POW_THRESH; rw [w0_eq_prod9 (by omega)]; norm_num) (C := 1 / 1000) (by unfold lamPos muTot; norm_num [Nat.factorial])
  have h17 := head_term_bound_med   idxDist (r := 17) (by omega) (by omega) (k := 8)  (by unfold m0 tiltL threshReal cPow POW_THRESH; rw [w0_eq_prod9 (by omega)]; norm_num) (C := 1 / 1000) (by unfold lamPos muTot; norm_num [Nat.factorial])
  have h18 := head_term_bound_med   idxDist (r := 18) (by omega) (by omega) (k := 14) (by unfold m0 tiltL threshReal cPow POW_THRESH; rw [w0_eq_prod9 (by omega)]; norm_num) (C := 1 / 1000) (by unfold lamPos muTot; norm_num [Nat.factorial])
  have h19 := head_term_bound_med   idxDist (r := 19) (by omega) (by omega) (k := 22) (by unfold m0 tiltL threshReal cPow POW_THRESH; rw [w0_eq_prod9 (by omega)]; norm_num) (C := 1 / 1000) (by unfold lamPos muTot; norm_num [Nat.factorial])
  have h20 := head_term_bound_med   idxDist (r := 20) (by omega) (by omega) (k := 35) (by unfold m0 tiltL threshReal cPow POW_THRESH; rw [w0_eq_prod9 (by omega)]; norm_num) (C := 1 / 1000) (by unfold lamPos muTot; norm_num [Nat.factorial])
  have h21 := head_term_bound_med   idxDist (r := 21) (by omega) (by omega) (k := 55) (by unfold m0 tiltL threshReal cPow POW_THRESH; rw [w0_eq_prod9 (by omega)]; norm_num) (C := 1 / 1000) (by unfold lamPos muTot; norm_num [Nat.factorial])
  have h22 := head_term_bound_hoeff idxDist (r := 22) (by omega) (by omega) (k1 := 47) (k2 := 28)
    (by unfold m0 tiltL threshReal cPow POW_THRESH; rw [w0_eq_prod9 (by omega)]; norm_num)
    (by unfold m0 tiltL threshReal cPow POW_THRESH; rw [w0_eq_prod9 (by omega)]; norm_num)
    (C := 1 / 1000) (by unfold lamPos muTot; norm_num [Nat.factorial])
  have h23 := head_term_bound_hoeff idxDist (r := 23) (by omega) (by omega) (k1 := 71) (k2 := 68)
    (by unfold m0 tiltL threshReal cPow POW_THRESH; rw [w0_eq_prod9 (by omega)]; norm_num)
    (by unfold m0 tiltL threshReal cPow POW_THRESH; rw [w0_eq_prod9 (by omega)]; norm_num)
    (C := 642 / 1000) (by unfold lamPos muTot; norm_num [Nat.factorial])
  linarith

/-- Mid-tail per-`r` helper (`24 ≤ r ≤ 41`). -/
private theorem mid_tail_term_le (idxDist : ProbComp CporsIdx) [NeverFail idxDist]
    {r : Nat} {C : ℝ}
    (hC : (2 : ℝ) ^ 43 * ((32 / 33 : ℝ) ^ 4 * lamPos ^ r / (Nat.factorial r : ℝ)) *
        (cPow * (w0 r * (3 / 4 : ℝ) ^ 9)) ≤ C / (2 : ℝ) ^ 255) :
    (2 : ℝ) ^ 43 * (poiWeight lamPos r * E_rows idxDist r (fun l => cPow * bucketCover l)) ≤
      C / (2 : ℝ) ^ 255 := by
  have hpr : poiWeight lamPos r ≤ (32 / 33 : ℝ) ^ 4 * lamPos ^ r / (Nat.factorial r : ℝ) := by
    unfold poiWeight
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right exp_neg_lamPos_le (by unfold lamPos muTot; positivity)) (by positivity)
  have hE : E_rows idxDist r (fun l => cPow * bucketCover l) ≤ cPow * (w0 r * (3 / 4 : ℝ) ^ 9) := by
    apply E_rows_le_of_avg_le idxDist (C := cPow)
    · exact mul_nonneg cPow_nonneg (mul_nonneg (w0_nonneg r) (by positivity))
    · intro l; unfold cPow; exact mul_nonneg (by positivity) (bucketCover_nonneg l)
    · intro l
      calc cPow * bucketCover l ≤ cPow * 1 := mul_le_mul_of_nonneg_left (bucketCover_le_one l) (by unfold cPow; positivity)
        _ = cPow := mul_one _
    · intro ss
      rw [← Finset.mul_sum, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (expected_bucketCover_le ss) (by unfold cPow; positivity)
  have hEnn : 0 ≤ E_rows idxDist r (fun l => cPow * bucketCover l) :=
    E_rows_nonneg idxDist r _ fun l => mul_nonneg (by unfold cPow; positivity) (bucketCover_nonneg l)
  have hmul := mul_le_mul hpr hE hEnn (by unfold lamPos muTot; positivity)
  exact (mul_le_mul_of_nonneg_left hmul (by positivity)).trans (by linarith)

/-- Mid-tail sum (`r = 24..41`) is at most `57265 / 2^255`. -/
private theorem mid_tail_sum_le (idxDist : ProbComp CporsIdx) [NeverFail idxDist] :
    (2 : ℝ) ^ 43 * (∑ r ∈ Finset.Icc 24 41, poiWeight lamPos r * E_rows idxDist r (fun l => cPow * bucketCover l)) ≤
      57265 / (2 : ℝ) ^ 255 := by
  rw [Finset.mul_sum]
  have hIcc : Finset.Icc 24 41 =
      {24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true]
  have h24 := mid_tail_term_le idxDist (r := 24) (C := 56833) (by unfold cPow POW_THRESH lamPos muTot; rw [w0_eq_prod9 (by omega)]; norm_num [Nat.factorial])
  have h25 := mid_tail_term_le idxDist (r := 25) (C := 414)   (by unfold cPow POW_THRESH lamPos muTot; rw [w0_eq_prod9 (by omega)]; norm_num [Nat.factorial])
  have h26 := mid_tail_term_le idxDist (r := 26) (C := 3)     (by unfold cPow POW_THRESH lamPos muTot; rw [w0_eq_prod9 (by omega)]; norm_num [Nat.factorial])
  have h27 := mid_tail_term_le idxDist (r := 27) (C := 1)     (by unfold cPow POW_THRESH lamPos muTot; rw [w0_eq_prod9 (by omega)]; norm_num [Nat.factorial])
  have h28 := mid_tail_term_le idxDist (r := 28) (C := 1)     (by unfold cPow POW_THRESH lamPos muTot; rw [w0_eq_prod9 (by omega)]; norm_num [Nat.factorial])
  have h29 := mid_tail_term_le idxDist (r := 29) (C := 1)     (by unfold cPow POW_THRESH lamPos muTot; rw [w0_eq_prod9 (by omega)]; norm_num [Nat.factorial])
  have h30 := mid_tail_term_le idxDist (r := 30) (C := 1)     (by unfold cPow POW_THRESH lamPos muTot; rw [w0_eq_prod9 (by omega)]; norm_num [Nat.factorial])
  have h31 := mid_tail_term_le idxDist (r := 31) (C := 1)     (by unfold cPow POW_THRESH lamPos muTot; rw [w0_eq_prod9 (by omega)]; norm_num [Nat.factorial])
  have h32 := mid_tail_term_le idxDist (r := 32) (C := 1)     (by unfold cPow POW_THRESH lamPos muTot; rw [w0_eq_prod9 (by omega)]; norm_num [Nat.factorial])
  have h33 := mid_tail_term_le idxDist (r := 33) (C := 1)     (by unfold cPow POW_THRESH lamPos muTot; rw [w0_eq_prod9 (by omega)]; norm_num [Nat.factorial])
  have h34 := mid_tail_term_le idxDist (r := 34) (C := 1)     (by unfold cPow POW_THRESH lamPos muTot; rw [w0_eq_prod9 (by omega)]; norm_num [Nat.factorial])
  have h35 := mid_tail_term_le idxDist (r := 35) (C := 1)     (by unfold cPow POW_THRESH lamPos muTot; rw [w0_eq_prod9 (by omega)]; norm_num [Nat.factorial])
  have h36 := mid_tail_term_le idxDist (r := 36) (C := 1)     (by unfold cPow POW_THRESH lamPos muTot; rw [w0_eq_prod9 (by omega)]; norm_num [Nat.factorial])
  have h37 := mid_tail_term_le idxDist (r := 37) (C := 1)     (by unfold cPow POW_THRESH lamPos muTot; rw [w0_eq_prod9 (by omega)]; norm_num [Nat.factorial])
  have h38 := mid_tail_term_le idxDist (r := 38) (C := 1)     (by unfold cPow POW_THRESH lamPos muTot; rw [w0_eq_prod9 (by omega)]; norm_num [Nat.factorial])
  have h39 := mid_tail_term_le idxDist (r := 39) (C := 1)     (by unfold cPow POW_THRESH lamPos muTot; rw [w0_eq_prod9 (by omega)]; norm_num [Nat.factorial])
  have h40 := mid_tail_term_le idxDist (r := 40) (C := 1)     (by unfold cPow POW_THRESH lamPos muTot; rw [w0_eq_prod9 (by omega)]; norm_num [Nat.factorial])
  have h41 := mid_tail_term_le idxDist (r := 41) (C := 1)     (by unfold cPow POW_THRESH lamPos muTot; rw [w0_eq_prod9 (by omega)]; norm_num [Nat.factorial])
  linarith

/-- Far-tail (`r ≥ 42`): using `bucketCover ≤ 1` and geometric decay `lamPos / 43 ≤ 1/2`,
`2^43 * ∑'_{r ≥ 42} poiWeight lamPos r * E_rows r (cPow * bucketCover) ≤ 1 / 2^255`. -/
private theorem far_tail_sum_le (idxDist : ProbComp CporsIdx) [NeverFail idxDist] :
    (2 : ℝ) ^ 43 * (∑' r : Nat, if 42 ≤ r then poiWeight lamPos r * E_rows idxDist r (fun l => cPow * bucketCover l) else 0) ≤
      1 / (2 : ℝ) ^ 255 := by
  have hlam : 0 ≤ lamPos := by unfold lamPos muTot; positivity
  have hlam_lt : lamPos ≤ 1 / 2 := by unfold lamPos muTot; norm_num
  have hterm_le : ∀ r : Nat,
      (if 42 ≤ r then poiWeight lamPos r * E_rows idxDist r (fun l => cPow * bucketCover l) else 0) ≤
      cPow * (if 42 ≤ r then (lamPos ^ 42 / (Nat.factorial 42 : ℝ)) * (1 / 2 : ℝ) ^ (r - 42) else 0) := by
    intro r
    split_ifs with hr
    · have hE : E_rows idxDist r (fun l => cPow * bucketCover l) ≤ cPow :=
        E_rows_le_const idxDist r _ (by unfold cPow; positivity) fun l => by
          calc cPow * bucketCover l ≤ cPow * 1 := mul_le_mul_of_nonneg_left (bucketCover_le_one l) (by unfold cPow; positivity)
            _ = cPow := mul_one _
      have hpr : poiWeight lamPos r ≤ (lamPos ^ 42 / (Nat.factorial 42 : ℝ)) * (1 / 2 : ℝ) ^ (r - 42) := by
        unfold poiWeight
        have he1 : Real.exp (-lamPos) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hfact : Nat.factorial 42 ≤ Nat.factorial r := Nat.factorial_le hr
        have hfactR : (Nat.factorial 42 : ℝ) ≤ (Nat.factorial r : ℝ) := by exact_mod_cast hfact
        have hpow : lamPos ^ r = lamPos ^ 42 * lamPos ^ (r - 42) := by
          rw [← pow_add, Nat.add_sub_of_le hr]
        calc Real.exp (-lamPos) * lamPos ^ r / (Nat.factorial r : ℝ)
            ≤ 1 * lamPos ^ r / (Nat.factorial r : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he1 (by positivity)) (by positivity)
          _ = lamPos ^ 42 * lamPos ^ (r - 42) / (Nat.factorial r : ℝ) := by rw [one_mul, hpow]
          _ ≤ lamPos ^ 42 * (1 / 2 : ℝ) ^ (r - 42) / (Nat.factorial 42 : ℝ) := by
              calc lamPos ^ 42 * lamPos ^ (r - 42) / (Nat.factorial r : ℝ)
                  ≤ lamPos ^ 42 * lamPos ^ (r - 42) / (Nat.factorial 42 : ℝ) :=
                    div_le_div_of_nonneg_left (by positivity) (by positivity) hfactR
                _ ≤ lamPos ^ 42 * (1 / 2 : ℝ) ^ (r - 42) / (Nat.factorial 42 : ℝ) :=
                    div_le_div_of_nonneg_right
                      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlam hlam_lt _) (by positivity)) (by positivity)
          _ = (lamPos ^ 42 / (Nat.factorial 42 : ℝ)) * (1 / 2 : ℝ) ^ (r - 42) := by ring
      calc poiWeight lamPos r * E_rows idxDist r (fun l => cPow * bucketCover l)
          ≤ ((lamPos ^ 42 / (Nat.factorial 42 : ℝ)) * (1 / 2 : ℝ) ^ (r - 42)) * cPow :=
            mul_le_mul hpr hE (E_rows_nonneg idxDist r _ fun _ => mul_nonneg (by unfold cPow; positivity) (bucketCover_nonneg _)) (by positivity)
        _ = cPow * ((lamPos ^ 42 / (Nat.factorial 42 : ℝ)) * (1 / 2 : ℝ) ^ (r - 42)) := by ring
    · simp
  have hgeom : HasSum (fun k : Nat => (1 / 2 : ℝ) ^ k) 2 := by
    have := hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    norm_num at this; exact this
  have hsum_rhs : HasSum (fun r : Nat => cPow * (if 42 ≤ r then (lamPos ^ 42 / (Nat.factorial 42 : ℝ)) * (1 / 2 : ℝ) ^ (r - 42) else 0))
      (cPow * ((lamPos ^ 42 / (Nat.factorial 42 : ℝ)) * 2)) := by
    rw [← hasSum_nat_add_iff' 42]
    have hfin0 : ∑ i ∈ Finset.range 42,
        cPow * (if 42 ≤ i then (lamPos ^ 42 / (Nat.factorial 42 : ℝ)) * (1 / 2 : ℝ) ^ (i - 42) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro i hi; rw [Finset.mem_range] at hi; simp [not_le.mpr hi]
    rw [hfin0, sub_zero]
    have hshift : (fun k : Nat => cPow * (if 42 ≤ k + 42 then (lamPos ^ 42 / (Nat.factorial 42 : ℝ)) * (1 / 2 : ℝ) ^ (k + 42 - 42) else 0)) =
        (fun k : Nat => (cPow * (lamPos ^ 42 / (Nat.factorial 42 : ℝ))) * (1 / 2 : ℝ) ^ k) := by
      funext k; simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]; ring
    rw [hshift]
    have hmul := hgeom.mul_left (cPow * (lamPos ^ 42 / (Nat.factorial 42 : ℝ)))
    simpa only [mul_assoc] using hmul
  have hsum_lhs : Summable (fun r : Nat => if 42 ≤ r then poiWeight lamPos r * E_rows idxDist r (fun l => cPow * bucketCover l) else 0) :=
    Summable.of_nonneg_of_le (fun r => by split_ifs; exact mul_nonneg (poiWeight_nonneg hlam r) (E_rows_nonneg idxDist r _ fun _ => mul_nonneg (by unfold cPow; positivity) (bucketCover_nonneg _)); exact le_rfl)
      hterm_le hsum_rhs.summable
  have hle : ∑' r : Nat, (if 42 ≤ r then poiWeight lamPos r * E_rows idxDist r (fun l => cPow * bucketCover l) else 0) ≤
      cPow * ((lamPos ^ 42 / (Nat.factorial 42 : ℝ)) * 2) := by
    rw [← hsum_rhs.tsum_eq]
    exact Summable.tsum_le_tsum hterm_le hsum_lhs hsum_rhs.summable
  refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans ?_
  unfold cPow POW_THRESH lamPos muTot
  norm_num [Nat.factorial]

/-! ### 8. Master Adaptive Concentration Theorem (`expected_surplus_le`) -/

/-- **Wave 3 Master Adaptive Occupancy & Chain-Height Concentration Theorem (`B2`, `S = 3,939 B`).**
For ANY `idxDist : ProbComp CporsIdx` (`[NeverFail idxDist]`),
`E_{t ~ sampleDigestTape idxDist (2^40)}[surplus t] ≤ Q_KG * 2^-254`. -/
theorem expected_surplus_le (idxDist : ProbComp CporsIdx) [NeverFail idxDist] :
    expectedValue (sampleDigestTape idxDist N_LIFE) surplus ≤
      (Q_KG : ENNReal) * ((2 : ENNReal) ^ 254)⁻¹ := by
  -- Convert ENNReal goal to ℝ goal: expReal (sampleDigestTape idxDist N_LIFE) surplusReal ≤ Q_KG / 2^254
  have hgoal_real : expReal (sampleDigestTape idxDist N_LIFE) surplusReal ≤ (Q_KG : ℝ) / (2 : ℝ) ^ 254 := by
    refine (expReal_surplus_le_two_mul_poi idxDist).trans ?_
    have hpoi_le : ∑' n : Nat, poiWeight muTot n * expReal (sampleDigestTape idxDist n) surplusReal ≤
        (Q_KG : ℝ) / (2 : ℝ) ^ 255 := by
      have hlam : 0 ≤ lamPos := by unfold lamPos muTot; positivity
      have hmu_eq : muTot = (Fintype.card Pos : ℝ) * lamPos := by
        unfold lamPos; rw [card_pos_real]; field_simp
      -- Pointwise upper bound on surplusReal t = headBound t + tailDensity t:
      let headProd : DigestTape → ℝ := fun t => ∏ p : Pos, headFactor (rowsAt t p)
      let tailBucket : Pos → DigestTape → ℝ := fun p t =>
        if 24 ≤ (rowsAt t p).length then cPow * bucketCover (rowsAt t p) else 0
      let tailSum : DigestTape → ℝ := fun t => ∑ p : Pos, tailBucket p t
      let headCoeff : ℝ := (Real.exp (-216)) / tiltL
      have hcoeff_pos : 0 < headCoeff := div_pos (Real.exp_pos _) tiltL_pos
      have hpt_surplus : ∀ t : DigestTape, surplusReal t ≤ headCoeff * headProd t + tailSum t := by
        intro t
        let headDensity : ℝ := ∑ p : Pos, if (rowsAt t p).length ≤ 23 then cPow * bucketCover (rowsAt t p) else 0
        have hdens : densityReal t = headDensity + tailSum t := by
          change cPow * ∑ p : Pos, bucketCover (rowsAt t p) = headDensity + tailSum t
          rw [Finset.mul_sum]
          have hadd : ∀ p : Pos, cPow * bucketCover (rowsAt t p) =
              (if (rowsAt t p).length ≤ 23 then cPow * bucketCover (rowsAt t p) else 0) + tailBucket p t := by
            intro p; unfold tailBucket
            by_cases h : (rowsAt t p).length ≤ 23
            · simp [h, show ¬ (24 ≤ (rowsAt t p).length) by omega]
            · simp [h, show 24 ≤ (rowsAt t p).length by omega]
          unfold headDensity tailSum
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun p _ => hadd p
        have htail_nn : 0 ≤ tailSum t :=
          Finset.sum_nonneg fun p _ => by
            unfold tailBucket; split_ifs
            · exact mul_nonneg (by unfold cPow; positivity) (bucketCover_nonneg _)
            · exact le_rfl
        have hmax_split : surplusReal t ≤ max 0 (headDensity - threshReal) + tailSum t := by
          unfold surplusReal
          rw [hdens]
          apply max_le
          · linarith [le_max_left (0 : ℝ) (headDensity - threshReal)]
          · linarith [le_max_right (0 : ℝ) (headDensity - threshReal)]
        refine hmax_split.trans (add_le_add ?_ le_rfl)
        have hmax_exp : max 0 (headDensity - threshReal) ≤
            (Real.exp (tiltL * (headDensity - threshReal) - 1)) / tiltL := by
          rw [le_div_iff₀ tiltL_pos]
          have h1 : max 0 (headDensity - threshReal) * tiltL = max 0 (tiltL * (headDensity - threshReal)) := by
            rw [mul_comm, mul_max_of_nonneg _ _ (le_of_lt tiltL_pos), mul_zero]
          rw [h1]
          exact max_zero_le_exp_sub_one (tiltL * (headDensity - threshReal))
        refine hmax_exp.trans_eq ?_
        have hprod_eq : Real.exp (tiltL * headDensity) = headProd t := by
          unfold headDensity headProd
          rw [Finset.mul_sum, Real.exp_sum]
          apply Finset.prod_congr rfl; intro p _
          unfold headFactor; split_ifs
          · ring_nf
          · rw [mul_zero, Real.exp_zero]
        have hexp_split : Real.exp (tiltL * (headDensity - threshReal) - 1) =
            Real.exp (-216) * Real.exp (tiltL * headDensity) := by
          rw [← Real.exp_add]; congr 1
          have := tiltL_mul_thresh
          linarith
        rw [hexp_split, hprod_eq]
        unfold headCoeff; ring
      -- Take E_sub univ n and Poisson sum!
      have hheadProd_cap : ∀ t : DigestTape, headProd t ≤ (Real.exp (tiltL * cPow)) ^ (Fintype.card Pos) := by
        intro t
        calc ∏ p : Pos, headFactor (rowsAt t p)
            ≤ ∏ _p : Pos, Real.exp (tiltL * cPow) :=
              Finset.prod_le_prod (fun _ _ => headFactor_nonneg _) (fun _ _ => headFactor_le_cap _)
          _ = (Real.exp (tiltL * cPow)) ^ Fintype.card Pos := by simp
      have htailSum_cap : ∀ t : DigestTape, tailSum t ≤ 1 := by
        intro t
        have hle : tailSum t ≤ densityReal t := by
          change ∑ p : Pos, tailBucket p t ≤ cPow * ∑ p : Pos, bucketCover (rowsAt t p)
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum; intro p _
          unfold tailBucket; split_ifs
          · exact le_rfl
          · exact mul_nonneg cPow_nonneg (bucketCover_nonneg _)
        exact hle.trans (densityReal_le_one t)
      have hE_split : ∀ n : Nat,
          expReal (sampleDigestTape idxDist n) surplusReal ≤
            headCoeff * E_sub idxDist Finset.univ n headProd +
            E_sub idxDist Finset.univ n tailSum := by
        intro n
        rw [← E_sub_univ_eq idxDist n surplusReal surplusReal_nonneg surplusReal_le_one]
        have hle1 : expReal (sampleDigestTape idxDist n) surplusReal ≤
            expReal (sampleDigestTape idxDist n) (fun t => headCoeff * headProd t + tailSum t) :=
          expReal_mono _ hpt_surplus fun t => add_le_add
            (mul_le_mul_of_nonneg_left (hheadProd_cap t) (le_of_lt hcoeff_pos)) (htailSum_cap t)
        rw [E_sub_univ_eq idxDist n surplusReal surplusReal_nonneg surplusReal_le_one]
        refine hle1.trans_eq ?_
        rw [expReal_add _ (fun t => mul_nonneg (le_of_lt hcoeff_pos) (Finset.prod_nonneg fun _ _ => headFactor_nonneg _))
          (fun t => Finset.sum_nonneg fun p _ => by unfold tailBucket; split_ifs; exact mul_nonneg (by unfold cPow; positivity) (bucketCover_nonneg _); exact le_rfl)
          (fun t => mul_le_mul_of_nonneg_left (hheadProd_cap t) (le_of_lt hcoeff_pos)) htailSum_cap,
          expReal_const_mul _ (le_of_lt hcoeff_pos) (fun t => Finset.prod_nonneg fun _ _ => headFactor_nonneg _),
          ← E_sub_univ_eq idxDist n headProd (fun _ => Finset.prod_nonneg fun _ _ => headFactor_nonneg _) hheadProd_cap,
          ← E_sub_univ_eq idxDist n tailSum (fun t => Finset.sum_nonneg fun p _ => by unfold tailBucket; split_ifs; exact mul_nonneg (by unfold cPow; positivity) (bucketCover_nonneg _); exact le_rfl) htailSum_cap]
      -- Sum over n with poiWeight muTot n:
      have hmu_nn : 0 ≤ muTot := by unfold muTot; positivity
      have hs_lhs : Summable (fun n => poiWeight muTot n * expReal (sampleDigestTape idxDist n) surplusReal) :=
        summable_poiWeight_mul_bound hmu_nn (fun _ => expReal_nonneg _ _)
          (fun _ => expReal_le_const _ (by norm_num) surplusReal_le_one)
      have hs_hd : Summable (fun n => poiWeight muTot n * (headCoeff * E_sub idxDist Finset.univ n headProd)) :=
        summable_poiWeight_mul_bound hmu_nn
          (fun n => mul_nonneg (le_of_lt hcoeff_pos) (E_sub_nonneg idxDist Finset.univ n headProd fun _ => Finset.prod_nonneg fun _ _ => headFactor_nonneg _))
          (fun n => mul_le_mul_of_nonneg_left (E_sub_le_const idxDist Finset.univ n headProd (by positivity) hheadProd_cap) (le_of_lt hcoeff_pos))
      have hs_tl : Summable (fun n => poiWeight muTot n * E_sub idxDist Finset.univ n tailSum) :=
        summable_poiWeight_mul_bound hmu_nn
          (fun n => E_sub_nonneg idxDist Finset.univ n tailSum fun t => Finset.sum_nonneg fun p _ => by unfold tailBucket; split_ifs; exact mul_nonneg (by unfold cPow; positivity) (bucketCover_nonneg _); exact le_rfl)
          (fun n => E_sub_le_const idxDist Finset.univ n tailSum (by norm_num) htailSum_cap)
      have hsum_split : ∑' n : Nat, poiWeight muTot n * expReal (sampleDigestTape idxDist n) surplusReal ≤
          headCoeff * (∑' n : Nat, poiWeight muTot n * E_sub idxDist Finset.univ n headProd) +
          (∑' n : Nat, poiWeight muTot n * E_sub idxDist Finset.univ n tailSum) := by
        calc ∑' n : Nat, poiWeight muTot n * expReal (sampleDigestTape idxDist n) surplusReal
            ≤ ∑' n : Nat, (poiWeight muTot n * (headCoeff * E_sub idxDist Finset.univ n headProd) +
                poiWeight muTot n * E_sub idxDist Finset.univ n tailSum) := by
              refine Summable.tsum_le_tsum (fun n => ?_) hs_lhs (hs_hd.add hs_tl)
              rw [← mul_add]
              exact mul_le_mul_of_nonneg_left (hE_split n) (poiWeight_nonneg hmu_nn n)
          _ = (∑' n : Nat, poiWeight muTot n * (headCoeff * E_sub idxDist Finset.univ n headProd)) +
              (∑' n : Nat, poiWeight muTot n * E_sub idxDist Finset.univ n tailSum) :=
              Summable.tsum_add hs_hd hs_tl
          _ = headCoeff * (∑' n : Nat, poiWeight muTot n * E_sub idxDist Finset.univ n headProd) +
              (∑' n : Nat, poiWeight muTot n * E_sub idxDist Finset.univ n tailSum) := by
              congr 1; rw [← tsum_mul_left]; congr 1; funext n; ring
      -- Bound Part A: headCoeff * E_Poi[headProd] ≤ 82671 / 2^255!
      have hPartA : headCoeff * (∑' n : Nat, poiWeight muTot n * E_sub idxDist Finset.univ n headProd) ≤
          82671 / (2 : ℝ) ^ 255 := by
        have hthin := poi_prod_eq_pow idxDist hlam headFactor headFactor_empty headFactor_nonneg
          headFactor_le_cap (Real.one_le_exp (mul_nonneg (le_of_lt tiltL_pos) (by unfold cPow; positivity)))
          Finset.univ
        rw [Finset.card_univ] at hthin
        rw [hmu_eq, hthin]
        -- Rewrite ∑' r, poiWeight lamPos r * E_rows r headFactor = 1 + ∑ r ∈ Icc 1 23, poiWeight lamPos r * E_rows r (headFactor - 1)
        have h1_plus : (∑' r : Nat, poiWeight lamPos r * E_rows idxDist r headFactor) =
            1 + ∑ r ∈ Finset.Icc 1 23, poiWeight lamPos r * E_rows idxDist r (fun l => headFactor l - 1) := by
          have hdecomp : ∀ r : Nat, E_rows idxDist r headFactor =
              1 + E_rows idxDist r (fun l => headFactor l - 1) := by
            intro r
            have hE_add1 : ∀ (k : Nat) (f : List (CporsIdx × CporsH) → ℝ) {B : ℝ},
                (∀ l, 0 ≤ f l) → (∀ l, f l ≤ B) →
                E_rows idxDist k (fun l => 1 + f l) = 1 + E_rows idxDist k f := by
              intro k; induction k with
              | zero => intro _ _ _ _; rfl
              | succ k ih =>
                  intro f B hfn hfB
                  simp only [E_rows]
                  have hstep : ∀ s : CporsIdx,
                      (∑ h : CporsH, E_rows idxDist k (fun l => 1 + f ((s, h) :: l))) / (2 : ℝ) ^ 9 =
                      1 + (∑ h : CporsH, E_rows idxDist k (fun l => f ((s, h) :: l))) / (2 : ℝ) ^ 9 := by
                    intro s
                    have h1 : ∀ h : CporsH, E_rows idxDist k (fun l => 1 + f ((s, h) :: l)) =
                        1 + E_rows idxDist k (fun l => f ((s, h) :: l)) :=
                      fun h => ih _ (fun _ => hfn _) (fun _ => hfB _)
                    simp_rw [h1, Finset.sum_add_distrib, add_div]
                    congr 1
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
                      Finset.prod_const, Finset.card_fin, nsmul_eq_mul, mul_one]; norm_num
                  simp_rw [hstep]
                  rw [expReal_add idxDist (fun _ => by norm_num)
                    (fun _ => div_nonneg (Finset.sum_nonneg fun _ _ => E_rows_nonneg idxDist k _ fun _ => hfn _) (by positivity))
                    (fun _ => le_rfl)
                    (fun s => by
                      rw [div_le_iff₀ (by positivity)]
                      calc ∑ h : CporsH, E_rows idxDist k (fun l => f ((s, h) :: l))
                          ≤ ∑ _h : CporsH, max 0 B := Finset.sum_le_sum fun _ _ =>
                              E_rows_le_const idxDist k _ (le_max_left _ _) fun _ => (hfB _).trans (le_max_right _ _)
                        _ = max 0 B * (2 : ℝ) ^ 9 := by
                            rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
                              Finset.prod_const, Finset.card_fin, nsmul_eq_mul, mul_comm]; norm_num),
                    expReal_const idxDist (by norm_num)]
            have hfun : headFactor = fun l => 1 + (headFactor l - 1) := by funext l; ring
            conv_lhs => rw [hfun]
            exact hE_add1 r (fun l => headFactor l - 1) (B := Real.exp (tiltL * cPow))
              headFactor_sub_one_nonneg (fun l => by linarith [headFactor_le_cap l])
          simp_rw [hdecomp, mul_add, mul_one]
          have hs_e : Summable (fun r => poiWeight lamPos r * E_rows idxDist r (fun l => headFactor l - 1)) :=
            summable_poiWeight_mul_bound hlam
              (fun r => E_rows_nonneg idxDist r _ fun l => by
                unfold headFactor; split_ifs
                · exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (mul_nonneg (le_of_lt tiltL_pos) (by unfold cPow; positivity)) (bucketCover_nonneg l)))
                · norm_num)
              (fun r => E_rows_le_const idxDist r _ (le_of_lt (Real.exp_pos _)) fun l => by linarith [headFactor_le_cap l])
          rw [Summable.tsum_add (summable_poiWeight lamPos) hs_e, (hasSum_poiWeight lamPos).tsum_eq]
          congr 1
          rw [tsum_eq_sum (s := Finset.Icc 1 23)]
          intro r hr
          rw [Finset.mem_Icc] at hr
          have h0 : E_rows idxDist r (fun l => headFactor l - 1) = 0 := by
            rcases Nat.eq_zero_or_pos r with rfl | hrpos
            · simp [E_rows, headFactor_empty]
            · have hr24 : 24 ≤ r := by omega
              rw [E_rows_eq_E_ss_avg idxDist r (fun l => headFactor l - 1) (B := Real.exp (tiltL * cPow))
                headFactor_sub_one_nonneg (fun l => by linarith [headFactor_le_cap l])]
              have hzero_ss : ∀ ss : Fin r → CporsIdx,
                  (∑ hs : Fin r → CporsH, (headFactor (List.ofFn fun i => (ss i, hs i)) - 1)) / (2 : ℝ) ^ (9 * r) = 0 := by
                intro ss
                have hzero_hs : ∀ hs : Fin r → CporsH, headFactor (List.ofFn fun i => (ss i, hs i)) - 1 = 0 := by
                  intro hs
                  have hlen : (List.ofFn fun i : Fin r => (ss i, hs i)).length = r := List.length_ofFn
                  simp [headFactor, hlen, show ¬ (r ≤ 23) by omega]
                simp [hzero_hs]
              simp_rw [hzero_ss]
              exact le_antisymm (E_ss_le_const idxDist r _ le_rfl fun _ => le_rfl)
                (E_ss_nonneg idxDist r _ fun _ => le_rfl)
          rw [h0, mul_zero]
        rw [h1_plus]
        set S_hd := ∑ r ∈ Finset.Icc 1 23, poiWeight lamPos r * E_rows idxDist r (fun l => headFactor l - 1)
        have hS_nn : 0 ≤ S_hd := Finset.sum_nonneg fun r _ =>
          mul_nonneg (poiWeight_nonneg hlam r) (E_rows_nonneg idxDist r _ fun l => by
            unfold headFactor; split_ifs
            · exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (mul_nonneg (le_of_lt tiltL_pos) (by unfold cPow; positivity)) (bucketCover_nonneg l)))
            · norm_num)
        have h1_le_exp : (1 + S_hd) ^ Fintype.card Pos ≤ Real.exp (144 : ℝ) := by
          have hcard : Fintype.card Pos = 2 ^ 43 := card_pos_nat
          calc (1 + S_hd) ^ Fintype.card Pos
              ≤ (Real.exp S_hd) ^ Fintype.card Pos :=
                pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp S_hd]) _
            _ = Real.exp ((Fintype.card Pos : ℝ) * S_hd) := by rw [← Real.exp_nat_mul]
            _ = Real.exp ((2 : ℝ) ^ 43 * S_hd) := by rw [hcard]; norm_num
            _ ≤ Real.exp 144 := Real.exp_le_exp.mpr (head_mgf_sum_le_144 idxDist)
        calc headCoeff * (1 + S_hd) ^ Fintype.card Pos
            ≤ headCoeff * Real.exp 144 := mul_le_mul_of_nonneg_left h1_le_exp (le_of_lt hcoeff_pos)
          _ = Real.exp (-(72 : Nat)) / tiltL := by
              unfold headCoeff; rw [div_mul_eq_mul_div, ← Real.exp_add]; norm_num
          _ ≤ ((27182 / 10000 : ℝ))⁻¹ ^ 72 / tiltL :=
              div_le_div_of_nonneg_right (exp_neg_le_eLb_inv_pow 72) (le_of_lt tiltL_pos)
          _ ≤ 82671 / (2 : ℝ) ^ 255 := by unfold tiltL threshReal; norm_num
      -- Bound Part B: E_Poi[tailSum] ≤ (57265 + 1) / 2^255!
      have hPartB : ∑' n : Nat, poiWeight muTot n * E_sub idxDist Finset.univ n tailSum ≤
          (57265 + 1) / (2 : ℝ) ^ 255 := by
        have hE_sum : ∀ n : Nat, E_sub idxDist Finset.univ n tailSum =
            ∑ p : Pos, E_sub idxDist Finset.univ n (tailBucket p) := by
          intro n
          exact E_sub_sum idxDist Finset.univ n Finset.univ tailBucket (B := cPow)
            (fun p _ t => by unfold tailBucket; split_ifs; exact mul_nonneg cPow_nonneg (bucketCover_nonneg _); exact le_rfl)
            (fun p _ t => by
              unfold tailBucket; split_ifs
              · exact (mul_le_mul_of_nonneg_left (bucketCover_le_one _) cPow_nonneg).trans_eq (mul_one _)
              · exact cPow_nonneg)
        simp_rw [hE_sum, Finset.mul_sum]
        have hs_p : ∀ p : Pos, Summable (fun n => poiWeight muTot n * E_sub idxDist Finset.univ n (tailBucket p)) :=
          fun p => summable_poiWeight_mul_bound hmu_nn
            (fun n => E_sub_nonneg idxDist Finset.univ n _ fun t => by unfold tailBucket; split_ifs; exact mul_nonneg cPow_nonneg (bucketCover_nonneg _); exact le_rfl)
            (fun n => E_sub_le_const idxDist Finset.univ n _ cPow_nonneg fun t => by
              unfold tailBucket; split_ifs
              · exact (mul_le_mul_of_nonneg_left (bucketCover_le_one _) cPow_nonneg).trans_eq (mul_one _)
              · exact cPow_nonneg)
        rw [Summable.tsum_finsetSum (fun p _ => hs_p p)]
        let gTail : List (CporsIdx × CporsH) → ℝ := fun l => if 24 ≤ l.length then cPow * bucketCover l else 0
        have hper_p : ∀ p : Pos,
            (∑' n : Nat, poiWeight muTot n * E_sub idxDist Finset.univ n (tailBucket p)) =
            ∑' r : Nat, poiWeight lamPos r * E_rows idxDist r gTail := by
          intro p
          rw [hmu_eq]
          exact poi_single_pos idxDist hlam p gTail
            (fun l => by unfold gTail; split_ifs; exact mul_nonneg (by unfold cPow; positivity) (bucketCover_nonneg l); exact le_rfl)
            (fun l => by unfold gTail; split_ifs; calc cPow * bucketCover l ≤ cPow * 1 := mul_le_mul_of_nonneg_left (bucketCover_le_one l) (by unfold cPow; positivity)
                                                      _ = cPow := mul_one _; unfold cPow; positivity)
        simp_rw [hper_p, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcard : (Fintype.card Pos : ℝ) = (2 : ℝ) ^ 43 := card_pos_real
        rw [hcard]
        -- Evaluate E_rows idxDist r gTail = if 24 ≤ r then E_rows idxDist r (cPow * bucketCover) else 0
        have hgTail_eq : ∀ r : Nat, E_rows idxDist r gTail =
            if 24 ≤ r then E_rows idxDist r (fun l => cPow * bucketCover l) else 0 := by
          intro r
          rw [E_rows_eq_E_ss_avg idxDist r gTail
            (fun l => by unfold gTail; split_ifs; exact mul_nonneg (by unfold cPow; positivity) (bucketCover_nonneg l); exact le_rfl)
            (fun l => by unfold gTail; split_ifs; calc cPow * bucketCover l ≤ cPow * 1 := mul_le_mul_of_nonneg_left (bucketCover_le_one l) (by unfold cPow; positivity)
                                                      _ = cPow := mul_one _; unfold cPow; positivity)]
          split_ifs with hr
          · rw [E_rows_eq_E_ss_avg idxDist r (fun l => cPow * bucketCover l)
              (fun l => mul_nonneg (by unfold cPow; positivity) (bucketCover_nonneg l))
              (fun l => by calc cPow * bucketCover l ≤ cPow * 1 := mul_le_mul_of_nonneg_left (bucketCover_le_one l) (by unfold cPow; positivity)
                                _ = cPow := mul_one _)]
            congr 1; funext ss; congr 1; apply Finset.sum_congr rfl; intro hs _
            have hlen : (List.ofFn fun i : Fin r => (ss i, hs i)).length = r := List.length_ofFn
            simp [gTail, hlen, hr]
          · have h0 : ∀ ss : Fin r → CporsIdx,
                (∑ hs : Fin r → CporsH, gTail (List.ofFn fun i => (ss i, hs i))) / (2 : ℝ) ^ (9 * r) = 0 := by
              intro ss
              have h0' : ∀ hs : Fin r → CporsH, gTail (List.ofFn fun i => (ss i, hs i)) = 0 := by
                intro hs
                have hlen : (List.ofFn fun i : Fin r => (ss i, hs i)).length = r := List.length_ofFn
                simp [gTail, hlen, hr]
              simp [h0']
            simp_rw [h0]
            exact le_antisymm (E_ss_le_const idxDist r _ le_rfl fun _ => le_rfl) (E_ss_nonneg idxDist r _ fun _ => le_rfl)
        simp_rw [hgTail_eq]
        -- Split r ∈ 24..41 and r ≥ 42:
        have hs_mid : Summable (fun r : Nat => if r ∈ Finset.Icc 24 41 then poiWeight lamPos r * E_rows idxDist r (fun l => cPow * bucketCover l) else 0) :=
          summable_of_ne_finset_zero (s := Finset.Icc 24 41) fun r hr => if_neg hr
        have hs_far : Summable (fun r : Nat => if 42 ≤ r then poiWeight lamPos r * E_rows idxDist r (fun l => cPow * bucketCover l) else 0) :=
          Summable.of_nonneg_of_le
            (fun r => by split_ifs; exact mul_nonneg (poiWeight_nonneg hlam r) (E_rows_nonneg idxDist r _ fun _ => mul_nonneg (by unfold cPow; positivity) (bucketCover_nonneg _)); exact le_rfl)
            (fun r => by split_ifs; exact mul_le_mul_of_nonneg_left (E_rows_le_const idxDist r _ (by unfold cPow; positivity) fun l => by calc cPow * bucketCover l ≤ cPow * 1 := mul_le_mul_of_nonneg_left (bucketCover_le_one l) (by unfold cPow; positivity)
                                                                                                                                          _ = cPow := mul_one _) (poiWeight_nonneg hlam r); exact mul_nonneg (poiWeight_nonneg hlam r) (by unfold cPow; positivity))
            ((summable_poiWeight lamPos).mul_right cPow)
        have hsplit_r : (fun r : Nat => poiWeight lamPos r * (if 24 ≤ r then E_rows idxDist r (fun l => cPow * bucketCover l) else 0)) =
            (fun r : Nat =>
              (if r ∈ Finset.Icc 24 41 then poiWeight lamPos r * E_rows idxDist r (fun l => cPow * bucketCover l) else 0) +
              (if 42 ≤ r then poiWeight lamPos r * E_rows idxDist r (fun l => cPow * bucketCover l) else 0)) := by
          funext r
          by_cases h24 : 24 ≤ r
          · by_cases h42 : 42 ≤ r
            · simp [h24, h42, show r ∉ Finset.Icc 24 41 by simp; omega]
            · simp [h24, h42, show r ∈ Finset.Icc 24 41 by simp; omega]
          · simp [h24, show ¬ (42 ≤ r) by omega, show r ∉ Finset.Icc 24 41 by simp; omega]
        rw [hsplit_r, Summable.tsum_add hs_mid hs_far, mul_add]
        have hmid_eq : ∑' r : Nat, (if r ∈ Finset.Icc 24 41 then poiWeight lamPos r * E_rows idxDist r (fun l => cPow * bucketCover l) else 0) =
            ∑ r ∈ Finset.Icc 24 41, poiWeight lamPos r * E_rows idxDist r (fun l => cPow * bucketCover l) := by
          rw [tsum_eq_sum (s := Finset.Icc 24 41) (fun r hr => if_neg hr)]
          exact Finset.sum_congr rfl fun r hr => if_pos hr
        rw [hmid_eq]
        have h1 := mid_tail_sum_le idxDist
        have h2 := far_tail_sum_le idxDist
        linarith
      -- Final arithmetic: 82671 + 57265 + 1 = 139937 ≤ 325631 = Q_KG!
      calc ∑' n : Nat, poiWeight muTot n * expReal (sampleDigestTape idxDist n) surplusReal
          ≤ 82671 / (2 : ℝ) ^ 255 + (57265 + 1) / (2 : ℝ) ^ 255 :=
            hsum_split.trans (add_le_add hPartA hPartB)
        _ ≤ (Q_KG : ℝ) / (2 : ℝ) ^ 255 := by unfold Q_KG; norm_num
    calc 2 * ∑' n : Nat, poiWeight muTot n * expReal (sampleDigestTape idxDist n) surplusReal
        ≤ 2 * ((Q_KG : ℝ) / (2 : ℝ) ^ 255) := mul_le_mul_of_nonneg_left hpoi_le (by norm_num)
      _ = (Q_KG : ℝ) / (2 : ℝ) ^ 254 := by ring
  -- Lift from ℝ back to ENNReal:
  have hne : expectedValue (sampleDigestTape idxDist N_LIFE) surplus ≠ ⊤ :=
    expectedValue_ne_top_of_bound (sampleDigestTape idxDist N_LIFE) surplusReal_le_one
  rw [← ENNReal.ofReal_toReal hne]
  have hrhs : (Q_KG : ENNReal) * ((2 : ENNReal) ^ 254)⁻¹ = ENNReal.ofReal ((Q_KG : ℝ) / (2 : ℝ) ^ 254) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, div_eq_mul_inv]
  rw [hrhs]
  exact ENNReal.ofReal_le_ofReal hgoal_real

/-- Large-budget triviality: when `Q > 2^127`, `1 ≤ Q / 2^127`. -/
theorem large_budget {Q : Nat} (hQ : 2 ^ 127 < Q) :
    (1 : ENNReal) ≤ (Q : ENNReal) / (2 : ENNReal) ^ 127 := by
  have hle : (2 : ENNReal) ^ 127 ≤ (Q : ENNReal) := by exact_mod_cast le_of_lt hQ
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)), one_mul]
  exact hle

end ShrincsGolfCandidate.W3.Sec.Occupancy

#print axioms ShrincsGolfCandidate.W3.Sec.Occupancy.expected_surplus_le
#print axioms ShrincsGolfCandidate.W3.Sec.Occupancy.large_budget
