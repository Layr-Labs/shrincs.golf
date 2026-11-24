import ShrincsGolfCandidate.ShrincsSecurityOccupancyExcess
import ShrincsGolfCandidate.ShrincsSecurityOccupancyBins

/-! Concrete concentration thresholds for the ten FORS trees. -/
namespace ShrincsGolfCandidate.ShrincsSecurityOccupancyRates
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsSecurityDigestUniform ShrincsSecurityDigestCoverage ShrincsSecurityOccupancyTape ShrincsSecurityOccupancyJoint ShrincsSecurityOccupancyExcess ShrincsSecurityOccupancyBins
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option linter.constructorNameAsVariable false

def cap : Nat → Nat
  | 0 => 0
  | 1 => 2^40
  | 2 => 51539608152
  | 3 => 536871512
  | 4 => 4194904
  | 5 => 26815
  | 6 => 188
  | 7 => 22
  | 8 => 9
  | 9 => 6
  | 10 => 4
  | 11 => 3
  | 12 | 13 | 14 => 2
  | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 => 1
  | _ => 0

theorem caps_total : ∑ i ∈ Finset.range 22, weight i * cap (i+1) ≤ 4*2^45 := by
  decide +kernel

private theorem first (n : Nat) (hn : n ≤ 2^40) :
    expectedValue (sample n) (fun h => ((bins 1 h).card - cap 1 : Nat)) = 0 := by
  apply le_antisymm _ zero_le
  apply expectedValue_le_of_support
  intro h hs
  have hcard := (first_bin h).trans ((tape_length hs).le.trans hn)
  simp only [show cap 1 = 2^40 by rfl, Nat.sub_eq_zero_of_le hcard, Nat.cast_zero,le_refl]

private theorem large (n j : Nat) (hn : n ≤ 2^40) (hlo : 2 ≤ j) (hhi : j ≤ 5) :
    expectedValue (sample n) (fun h => ((bins j h).card - cap j : Nat)) ≤
      asE ((mu j)^180 / (180 * ((cap j)+1-179 : Nat)^179)) := by
  have hh := excess_scaled n j (cap j) 179 hn (by interval_cases j <;> decide)
  norm_num only [Nat.cast_ofNat,Nat.reduceAdd] at hh
  convert hh using 2 <;> norm_num

private theorem medium (n j : Nat) (hn : n ≤ 2^40) :
    expectedValue (sample n) (fun h => ((bins j h).card - cap j : Nat)) ≤
      asE ((mu j)^(cap j+1) / (cap j+1).factorial) := by
  simpa only [Nat.choose_self,Nat.cast_one,div_one] using excess n j (cap j) (cap j) hn le_rfl

/-- The finite cutoff and numerical estimates use closed arithmetic verified by
Lean. No independence between the transcript's query count and the tape occurs. -/
theorem finite_rate (n i : Nat) (hn : n ≤ 2^40) (hi : i < 22) :
    (weight i : ENNReal) * expectedValue (sample n) (fun h => ((bins (i+1) h).card - cap (i+1) : Nat)) ≤
      asE (H / 2^139) := by
  have weight_nn : (0:ℝ) ≤ (weight i : ℝ) := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos i with rfl | pos
  · rw [first n hn,mul_zero]; exact zero_le
  by_cases small : i < 5
  · refine (mul_le_mul' le_rfl (large n (i+1) hn (by omega) (by omega))).trans ?_
    rw [← ENNReal.ofReal_natCast (weight i),← ENNReal.ofReal_mul weight_nn]
    apply ENNReal.ofReal_le_ofReal
    interval_cases i <;> norm_num [weight,cap,mu,Nat.factorial]
  · refine (mul_le_mul' le_rfl (medium n (i+1) hn)).trans ?_
    rw [← ENNReal.ofReal_natCast (weight i),← ENNReal.ofReal_mul weight_nn]
    apply ENNReal.ofReal_le_ofReal
    interval_cases i <;> norm_num [weight,cap,mu,Nat.factorial]

end ShrincsGolfCandidate.ShrincsSecurityOccupancyRates
#print axioms ShrincsGolfCandidate.ShrincsSecurityOccupancyRates.finite_rate
