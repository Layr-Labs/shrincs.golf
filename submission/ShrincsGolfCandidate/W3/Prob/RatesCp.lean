import ShrincsGolfCandidate.W3.Prob.Rates
import ShrincsGolfCandidate.W3.Prob.OctCount

/-!
# Wave 3 CPORS Acceptance Rate Bounds (`cpAccept`)

Derives the probability bounds required by `W3.Prob.Cutoff` and `W3.Prob.Budget` from the exact
combinatorial count `card_cpAccept` in `W3.Prob.OctCount`:
* `goodProb_cpAccept_ge : (1 / 205400 : ℝ≥0) ≤ goodProb cpAccept`
* `badProb_cpAccept_le_nnreal : badProb cpAccept ≤ (1 - 1 / 205400 : ℝ≥0)`
* `badProb_cpAccept_le_ofReal : badProb cpAccept ≤ ENNReal.ofReal (1 - 1 / 205400)`
-/

namespace ShrincsGolfCandidate.W3.Prob
open OracleComp OracleSpec ShrincsGolf OracleComp.EvalDist ShrincsGolfCandidate.W3.Spec
open scoped ENNReal NNReal

private theorem cp_rate_le_one : ((1 : ℝ≥0) / 205400 : ℝ≥0) ≤ 1 := by
  rw [← NNReal.coe_le_coe]; push_cast; norm_num

/-- **Wave 3 CPORS acceptance probability lower bound:** `p_acc ≥ 1 / 205,400`
(exact value `37500 · 9! · N / 2^169 ≈ 1 / 203,402.9`). -/
theorem goodProb_cpAccept_ge :
    (((1 : ℝ≥0) / 205400 : ℝ≥0) : ℝ≥0∞) ≤ goodProb cpAccept := by
  unfold goodProb
  rw [probEvent_uniformSample]
  have hcard : Fintype.card (BitVec 256) = 2 ^ 256 := by simp
  rw [card_cpAccept, hcard]
  have hfac : Nat.factorial 9 = 362880 := by decide
  rw [hfac]
  have hnum : 1 * 2 ^ 169 ≤
      37500 * (362880 * 270345589169258030387987297963474944) * 205400 := by norm_num
  have hnum' : (1 : ℝ≥0∞) * 2 ^ (169 : ℕ) ≤
      (37500 * (362880 * 270345589169258030387987297963474944) : ℝ≥0∞) * 205400 := by
    exact_mod_cast hnum
  have h256 : (2 : ℝ≥0∞) ^ (256 : ℕ) = 2 ^ (169 : ℕ) * 2 ^ (87 : ℕ) := by rw [← pow_add]
  have h87 : (2 : ℝ≥0∞) ^ (78 : ℕ) * 37500 * 2 ^ (9 : ℕ) *
      (362880 * 270345589169258030387987297963474944) =
      (37500 * (362880 * 270345589169258030387987297963474944)) * 2 ^ (87 : ℕ) := by
    have hpow : (2 : ℝ≥0∞) ^ (78 : ℕ) * 2 ^ (9 : ℕ) = 2 ^ (87 : ℕ) := by rw [← pow_add]
    calc (2 : ℝ≥0∞) ^ (78 : ℕ) * 37500 * 2 ^ (9 : ℕ) *
            (362880 * 270345589169258030387987297963474944)
        = (37500 * (362880 * 270345589169258030387987297963474944)) *
            ((2 : ℝ≥0∞) ^ (78 : ℕ) * 2 ^ (9 : ℕ)) := by ring
      _ = _ := by rw [hpow]
  rw [ENNReal.coe_div (by norm_num)]
  simp only [ENNReal.coe_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [h87, h256, ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num)]
  rw [ENNReal.div_le_iff (by norm_num) (by norm_num),
    mul_comm, ← mul_div_assoc,
    ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  simpa [mul_comm] using hnum'

theorem badProb_cpAccept_le_nnreal :
    badProb cpAccept ≤ ((1 - (1 : ℝ≥0) / 205400 : ℝ≥0) : ℝ≥0∞) :=
  badProb_le_of_goodProb_ge cp_rate_le_one goodProb_cpAccept_ge

theorem badProb_cpAccept_le_ofReal :
    badProb cpAccept ≤ ENNReal.ofReal (1 - 1 / 205400) := by
  have h := badProb_le_ofReal_of_nnreal cp_rate_le_one badProb_cpAccept_le_nnreal
  simpa using h

end ShrincsGolfCandidate.W3.Prob
