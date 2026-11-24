import ShrincsGolfCandidate.ShrincsSecurityOccupancyExcess
import ShrincsGolfCandidate.ShrincsSecurityOccupancyBins

/-! Uniform geometric bound for all high occupancies beyond the finite cut. -/
namespace ShrincsGolfCandidate.ShrincsSecurityOccupancyTail
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsSecurityDigestUniform ShrincsSecurityDigestCoverage ShrincsSecurityOccupancyTape ShrincsSecurityOccupancyJoint ShrincsSecurityOccupancyExcess ShrincsSecurityOccupancyBins
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 11000
set_option linter.constructorNameAsVariable false

noncomputable def tail (j : Nat) : ℝ := (j:ℝ)^10 * mu j

private theorem step (j : Nat) (hj : 23 ≤ j) : tail (j+1) ≤ tail j / 2 := by
  have h1 : ((j+1:ℕ):ℝ)^10 ≤ 2 * (j:ℝ)^10 := by
    have frac : (j:ℝ)+1 ≤ (24/23 : ℝ)*j := by
      have hr : (23:ℝ) ≤ j := by exact_mod_cast hj
      linarith
    have hp := pow_le_pow_left₀ (by positivity) frac 10
    rw [mul_pow] at hp
    rw [Nat.cast_add_one]
    exact hp.trans (mul_le_mul_of_nonneg_right (by norm_num : (24/23:ℝ)^10 ≤ 2) (by positivity))
  have h2 : mu (j+1) ≤ mu j/32 := by
    rw [mu,mu,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,pow_succ]
    have hf : (0:ℝ) < j.factorial := by positivity
    have hc : (1:ℝ) ≤ j+1 := by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
    have hcast : (0:ℝ) < j+1 := by positivity
    calc
      _ = (H * (1/32:ℝ)^j / j.factorial / 32) / (j+1) := by field_simp
      _ ≤ _ := div_le_self (by positivity) hc
  have hm : 0 ≤ mu j := by unfold mu; positivity
  have hn : 0 ≤ mu (j+1) := by unfold mu; positivity
  exact (mul_le_mul h1 h2 hn (by positivity)).trans (by unfold tail; nlinarith [mul_nonneg (show 0≤(j:ℝ)^10 by positivity) hm])

private theorem by_index (r : Nat) : tail (23+r) ≤ tail 23 * (1/2 : ℝ)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,←mul_assoc]
    exact (step (23+r) (by omega)).trans (by linarith)

private theorem tail_const : tail 23 ≤ H / 2^143 := by norm_num [tail,mu,Nat.factorial]

theorem per_level (n r : Nat) (hn : n ≤ 2^40) :
    (weight (22+r) : ENNReal) * expectedValue (sample n) (fun h => ((bins (23+r) h).card : ENNReal)) ≤
      asE (H/2^143 * (1/2:ℝ)^r) := by
  have h := moment n (23+r) 1 hn
  simp only [Nat.choose_one_right,pow_one,Nat.factorial_one,Nat.cast_one,div_one] at h
  refine (mul_le_mul' le_rfl h).trans ?_
  rw [← ENNReal.ofReal_natCast (weight _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ tail (23+r) := by
      unfold tail
      apply mul_le_mul_of_nonneg_right _ (by unfold mu; positivity)
      exact_mod_cast (Nat.sub_le ((22+r+1)^10) ((22+r)^10)).trans_eq (by rw [show 22+r+1=23+r by omega])
    _ ≤ tail 23 * (1/2:ℝ)^r := by_index r
    _ ≤ _ := mul_le_mul_of_nonneg_right tail_const (by positivity)

end ShrincsGolfCandidate.ShrincsSecurityOccupancyTail
#print axioms ShrincsGolfCandidate.ShrincsSecurityOccupancyTail.per_level
