import ShrincsGolfCandidate.ShrincsSecurityOccupancyRates
import ShrincsGolfCandidate.ShrincsSecurityOccupancyTail
import ShrincsGolfCandidate.ShrincsSecurityProgrammedCoverage

/-! Unusually concentrated signing tapes have small expected excess, even
when the adversary chooses the number of digest queries after seeing the tape. -/
namespace ShrincsGolfCandidate.ShrincsSecurityOccupancyConcentration
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsSecurityDigestUniform ShrincsSecurityDigestCoverage ShrincsSecurityOccupancyTape ShrincsSecurityOccupancyJoint ShrincsSecurityOccupancyExcess ShrincsSecurityOccupancyBins ShrincsSecurityOccupancyRates ShrincsSecurityOccupancyTail
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option linter.constructorNameAsVariable false

def clipped (h : History) : Nat := (∑ p : Position, (atPosition h p).length^10) - 4*2^45

private theorem small_sum (n : Nat) (hn : n ≤ 2^40) :
    ∑ i ∈ Finset.range 22, (weight i:ENNReal) * expectedValue (sample n) (fun h => ((bins (i+1) h).card-cap (i+1) : Nat)) ≤ asE (22*H/2^139) := by
  refine (Finset.sum_le_sum (g:= fun _ => asE (H/2^139)) (fun i hi => finite_rate n i hn (Finset.mem_range.mp hi))).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast 22,← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

private theorem large_sum (n : Nat) (hn : n ≤ 2^40) :
    ∑ r ∈ Finset.range n, (weight (22+r):ENNReal) * expectedValue (sample n) (fun h => ((bins (23+r) h).card:ENNReal)) ≤ asE (2*H/2^143) := by
  refine (Finset.sum_le_sum (fun r _ => per_level n r hn)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [←Finset.mul_sum]
  have hh := sum_geometric_two_le n
  have hnn : (0:ℝ) ≤ H/2^143 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hh hnn]

private theorem clip_levels (B : Nat → Nat) (n : Nat) :
    (∑ i ∈ Finset.range (22+n), weight i*B (i+1)) - 4*2^45 ≤
      (∑ i ∈ Finset.range 22, weight i*(B (i+1)-cap (i+1))) +
      ∑ r ∈ Finset.range n, weight (22+r)*B (23+r) := by
  rw [Finset.sum_range_add,tsub_le_iff_left]
  have he : ∑ i ∈ Finset.range 22, weight i*B (i+1) ≤
      (∑ i ∈ Finset.range 22, weight i*cap (i+1)) + (∑ i ∈ Finset.range 22, weight i*(B (i+1)-cap (i+1))) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rw [←Nat.mul_add]; exact Nat.mul_le_mul_left _ le_add_tsub
  have eqtail (r : Nat) : 22+r+1 = 23+r := by omega
  simp only [eqtail]
  have hcap := caps_total
  omega

theorem clipped_le {n : Nat} (h : History) (hl : h.length ≤ n) :
    clipped h ≤ (∑ i ∈ Finset.range 22, weight i * ((bins (i+1) h).card-cap (i+1))) +
      ∑ r ∈ Finset.range n, weight (22+r) * (bins (23+r) h).card := by
  have bound : h.length ≤ 22+n := hl.trans (Nat.le_add_left n 22)
  have hh := decompose (22+n) h bound
  have reduced := clip_levels (fun j => (bins j h).card) n
  exact (congrArg (fun z : Nat => z - 4*2^45) hh).le.trans reduced

theorem expected_excess (n : Nat) (hn : n ≤ 2^40) :
    expectedValue (sample n) (fun h => (clipped h : ENNReal)) ≤ asE (H/2^133) := by
  calc
    _ ≤ expectedValue (sample n) (fun h => ((∑ i ∈ Finset.range 22, weight i * ((bins (i+1) h).card-cap (i+1))) +
        ∑ r ∈ Finset.range n, weight (22+r) * (bins (23+r) h).card : Nat)) := by
      apply expectedValue_mono_of_support
      intro h hs
      exact_mod_cast clipped_le h (tape_length hs).le
    _ ≤ asE (22*H/2^139) + asE (2*H/2^143) := by
      simp only [Nat.cast_add,Nat.cast_sum,Nat.cast_mul,expectedValue_add,expectedValue_finsetSum,mul_comm (weight _ : ENNReal),expectedValue_mul_const]
      simpa only [mul_comm (weight _ : ENNReal) _] using add_le_add (small_sum n hn) (large_sum n hn)
    _ ≤ _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; apply ENNReal.ofReal_le_ofReal; norm_num

end ShrincsGolfCandidate.ShrincsSecurityOccupancyConcentration
#print axioms ShrincsGolfCandidate.ShrincsSecurityOccupancyConcentration.expected_excess
