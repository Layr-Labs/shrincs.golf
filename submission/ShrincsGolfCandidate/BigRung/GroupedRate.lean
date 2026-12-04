import ShrincsGolfCandidate.BigRung.Skeleton.SecurityPlan

namespace ShrincsGolfCandidate.BigRung.GroupedRate

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung.Skeleton

noncomputable def sharp (Q : ℕ) : ℝ≥0∞ :=
  ((Q-1 : ℕ) : ℝ≥0∞) * ((1 + classSlack + (1-priceSlack)) * unit)

theorem long_sharp (E : BlindExperiment) (F : BlindFacts E) (a : Adversary sizes)
    (Q : ℕ) (hQ : 1 ≤ Q) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | ShrincsSecurityGame.experiment Skeleton.Spec.program a] ≤ sharp Q := by
  unfold sharp
  refine (F.winning a Q hQ).trans ?_
  have step : ∀ t, Pr[E.bad t | E.law a Q t] ≤
      ((Q - 1 : ℕ) : ℝ≥0∞) * ((1 + classSlack + E.price t) * unit) := by
    intro t
    refine (F.charged a Q t).trans ?_
    apply expectedValue_le_of_support
    intro z hz
    refine (probes_rate_le _ _).trans ?_
    gcongr
    exact Nat.le_sub_one_of_lt (F.reserved a Q t z hQ hz)
  refine (expectedValue_mono _ step).trans ?_
  have hlin : (fun t => ((Q - 1 : ℕ) : ℝ≥0∞) * ((1 + classSlack + E.price t) * unit)) =
      fun t => E.price t * (((Q - 1 : ℕ) : ℝ≥0∞) * unit) +
        ((Q - 1 : ℕ) : ℝ≥0∞) * ((1 + classSlack) * unit) := by
    funext t
    ring
  rw [hlin, expectedValue_add, expectedValue_mul_const]
  calc expectedValue E.tape E.price * (((Q - 1 : ℕ) : ℝ≥0∞) * unit) +
        expectedValue E.tape (fun _ => ((Q - 1 : ℕ) : ℝ≥0∞) * ((1 + classSlack) * unit))
      ≤ (1 - priceSlack) * (((Q - 1 : ℕ) : ℝ≥0∞) * unit) +
          ((Q - 1 : ℕ) : ℝ≥0∞) * ((1 + classSlack) * unit) :=
        add_le_add (mul_le_mul' F.mean_price le_rfl) (expectedValue_le_of_le _ fun _ => le_rfl)
    _ = ((Q - 1 : ℕ) : ℝ≥0∞) * ((1 + classSlack + (1 - priceSlack)) * unit) := by ring

/-- The floor comes from the keygen prefix on every winning run. -/
theorem overhead (Q : ℕ) (hQ : 300000 ≤ Q) :
    sharp (Q+2185) ≤ (Q : ℝ≥0∞) / 2^SECURITY_BITS := by
  have hnat : 2033 * (Q+2185-1) ≤ 2048*Q := by omega
  have hreal : (2033 : ℝ) * ((Q+2185-1 : ℕ) : ℝ) ≤ 2048*(Q : ℝ) := by exact_mod_cast hnat
  have hrate : (1 + classSlack + (1-priceSlack)) * unit ≤ (2033 : ℝ≥0∞) / 1024 / 2^128 := by
    unfold classSlack priceSlack unit
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_sub_of_le (by norm_num) (by finiteness)]
    norm_num [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_div]
  calc sharp (Q+2185) ≤ ((Q+2185-1 : ℕ) : ℝ≥0∞) * ((2033 : ℝ≥0∞) /1024/2^128) :=
      mul_le_mul' le_rfl hrate
    _ ≤ (Q : ℝ≥0∞) / 2^SECURITY_BITS := by
      apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
      simp only [ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_natCast,
        ENNReal.toReal_ofNat, SECURITY_BITS]
      norm_num at *
      linarith

end ShrincsGolfCandidate.BigRung.GroupedRate
