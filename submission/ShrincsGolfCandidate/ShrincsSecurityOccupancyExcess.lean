import ShrincsGolfCandidate.ShrincsSecurityOccupancyJoint
import Mathlib.Data.Nat.Choose.Bounds

/-! Bound the excess number of occupied bins by a higher binomial moment. -/
namespace ShrincsGolfCandidate.ShrincsSecurityOccupancyExcess
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsSecurityDigestUniform ShrincsSecurityDigestCoverage ShrincsSecurityOccupancyTape ShrincsSecurityOccupancyJoint
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false

/-- Positive parts are bounded via increments of Pascal's identity. -/
theorem excess_mul (b t k : Nat) : (b-t) * t.choose k ≤ b.choose (k+1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    by_cases ht : t ≤ b
    · rw [Nat.succ_sub ht,Nat.succ_mul,Nat.choose_succ_succ]
      exact (Nat.add_le_add ih (Nat.choose_le_choose k ht)).trans_eq (Nat.add_comm _ _)
    · rw [Nat.sub_eq_zero_of_le (by omega),Nat.zero_mul]; exact Nat.zero_le _

abbrev asE (r : ℝ) := ENNReal.ofReal r
abbrev H : ℝ := 2^45
abbrev lifetime : ℝ := 2^40
noncomputable def mu (j : Nat) : ℝ := H * (1/32 : ℝ)^j / j.factorial

private theorem raw_moment (n j k : Nat) (hn : n ≤ 2^40) :
    (((2^45 : Nat).choose k : ℝ)) * (n.choose j : ℝ)^k * (H⁻¹)^(k*j) ≤ (mu j)^k / k.factorial := by
  have hH : H > 0 := by norm_num
  have hn' : (n : ℝ) ≤ lifetime := by unfold lifetime; exact_mod_cast hn
  have h1 : ((2^45 : Nat).choose k : ℝ) ≤ H^k / k.factorial := by
    have he : ((2^45 : Nat) : ℝ) = H := by
      unfold H
      exact_mod_cast (rfl : (2^45 : ℕ) = 2^45)
    exact he ▸ (Nat.choose_le_pow_div (α:=ℝ) k (2^45))
  have h2 : (n.choose j : ℝ) ≤ lifetime^j / j.factorial := (Nat.choose_le_pow_div j n).trans (by gcongr)
  calc
    _ ≤ (H^k / k.factorial) * (lifetime^j / j.factorial)^k * (H⁻¹)^(k*j) := by gcongr
    _ = (H * (lifetime/H)^j / j.factorial)^k / k.factorial := by
      rw [Nat.mul_comm k j,pow_mul]; simp only [div_eq_mul_inv,mul_pow]; ring
    _ = _ := by rw [show lifetime / H = (1/32:ℝ) by norm_num]; rfl

/-- The factorial moment generating our simultaneous tail estimate retains
both combinatorial divisors, one for rows and one for marked positions. -/
theorem moment (n j k : Nat) (hn : n ≤ 2^40) :
    expectedValue (sample n) (fun h => ((bins j h).card.choose k : ENNReal)) ≤
      asE ((mu j)^k / k.factorial) := by
  refine (factorial_moment n j k).trans ?_
  have conv := ENNReal.ofReal_le_ofReal (raw_moment n j k hn)
  simp only [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ ((2^45 : Nat).choose k : ℝ)*(n.choose j : ℝ)^k),
    ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ ((2^45 : Nat).choose k : ℝ)),
    ENNReal.ofReal_pow (by positivity : (0:ℝ) ≤ (n.choose j : ℝ)),
    ENNReal.ofReal_pow (by positivity : (0:ℝ) ≤ H⁻¹),ENNReal.ofReal_inv_of_pos (by norm_num : 0 < H),
    ENNReal.ofReal_natCast] at conv
  simpa only [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat] using conv

theorem excess (n j t k : Nat) (hn : n ≤ 2^40) (hk : k ≤ t) :
    expectedValue (sample n) (fun h => ((bins j h).card - t : Nat)) ≤
      asE ((mu j)^(k+1) / (k+1).factorial / t.choose k) := by
  have ht : 0 < t.choose k := Nat.choose_pos hk
  have hp : (t.choose k : ENNReal) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ht)
  have hfin : (t.choose k : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hx : expectedValue (sample n) (fun h => ((bins j h).card - t : Nat)) * (t.choose k : ENNReal) ≤
      asE ((mu j)^(k+1)/(k+1).factorial) := by
    rw [← expectedValue_mul_const]
    exact (expectedValue_mono _ (fun h => by exact_mod_cast excess_mul (bins j h).card t k)).trans (moment n j (k+1) hn)
  calc
    _ = (expectedValue (sample n) (fun h => ((bins j h).card - t : Nat)) * t.choose k) * (t.choose k : ENNReal)⁻¹ := by
      rw [mul_assoc,ENNReal.mul_inv_cancel hp hfin,mul_one]
    _ ≤ asE ((mu j)^(k+1)/(k+1).factorial) * (t.choose k : ENNReal)⁻¹ := mul_le_mul' hx le_rfl
    _ = _ := by rw [asE,asE,ENNReal.ofReal_div_of_pos (by exact_mod_cast ht : (0:ℝ) < t.choose k),ENNReal.ofReal_natCast]; rfl

theorem excess_scaled (n j t k : Nat) (hn : n ≤ 2^40) (hk : k ≤ t) :
    expectedValue (sample n) (fun h => ((bins j h).card - t : Nat)) ≤
      asE ((mu j)^(k+1) / ((k+1 : ℝ) * (t+1-k : Nat)^k)) := by
  refine (excess n j t k hn hk).trans (ENNReal.ofReal_le_ofReal ?_)
  have hpos : (0:ℝ) < (t.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hfactor : (0:ℝ) < ((k+1).factorial : ℝ) := by positivity
  have hpow : (0:ℝ) < ((t+1-k : Nat) : ℝ)^k := by
    exact pow_pos (by exact_mod_cast (show 0<t+1-k by omega)) _
  have hden : (k+1:ℝ) * ((t+1-k : Nat) : ℝ)^k ≤ ((k+1).factorial : ℝ) * t.choose k := by
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast (t.pow_sub_le_descFactorial k).trans_eq (Nat.descFactorial_eq_factorial_mul_choose _ _)
  rw [div_div]
  exact div_le_div_of_nonneg_left (by unfold mu; positivity) (mul_pos (by positivity) hpow) hden

end ShrincsGolfCandidate.ShrincsSecurityOccupancyExcess
#print axioms ShrincsGolfCandidate.ShrincsSecurityOccupancyExcess.excess
