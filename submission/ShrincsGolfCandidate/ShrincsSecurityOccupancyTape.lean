import ShrincsGolfCandidate.ShrincsSecurityDigestCoverage
import ShrincsGolfCandidate.ShrincsForsOccupancy
import VCVio.EvalDist.Expectation

/-! Actual probability laws for independent candidate H_msg replies. These
statements allow adaptive searches after sampling the entire tape. -/
namespace ShrincsGolfCandidate.ShrincsSecurityOccupancyTape
open LegacyGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsSecurityDigestUniform ShrincsSecurityDigestCoverage
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option linter.constructorNameAsVariable false

def sample : Nat → ProbComp History
  | 0 => pure []
  | n+1 => do
    let row ← $ᵗ Fields
    let rest ← sample n
    return row :: rest

private abbrev pRat : ℚ := 1/2^45
private noncomputable def asProb (x : ℚ) := ENNReal.ofReal (x : ℝ)

private theorem position_match (p : Position) :
    Pr[fun row : Fields => row.1 = p | $ᵗ Fields] = asProb pRat := by
  trans Pr[(· = p) | Prod.fst <$> ($ᵗ Fields)]
  · simpa only [Function.comp_def] using (probEvent_map ($ᵗ Fields) Prod.fst (· = p)).symm
  rw [probEvent_eq_eq_probOutput,
    probOutput_def, evalSPMF_map_fst_uniformSample_prod]
  change Pr[= p | $ᵗ Position] = _
  norm_num [probOutput_uniformSample, Position, asProb, pRat]
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

private theorem position_miss (p : Position) :
    Pr[fun row : Fields => row.1 ≠ p | $ᵗ Fields] = asProb (1-pRat) := by
  have h := probEvent_compl ($ᵗ Fields) (fun row => row.1 = p)
  rw [position_match, probFailure_eq_zero, tsub_zero] at h
  apply (ENNReal.add_right_inj (a := asProb pRat) (ENNReal.ofReal_ne_top : asProb pRat ≠ ⊤)).mp
  rw [h]
  unfold asProb
  rw [← ENNReal.ofReal_add (by norm_num [pRat]) (by norm_num [pRat])]
  norm_num [pRat]

private theorem choose {α : Type} (mx : ProbComp α) (P : α → Prop) [DecidablePred P]
    (yes no : ENNReal) : expectedValue mx (fun x => if P x then yes else no) =
      Pr[fun x => ¬ P x | mx] * no + Pr[P | mx] * yes := by
  have e (x : α) : (if P x then yes else no) = (if ¬P x then 1 else 0) * no + (if P x then 1 else 0) * yes := by
    by_cases h : P x <;> simp [h]
  rw [show (fun x => if P x then yes else no) = _ from funext e,
    expectedValue_add, expectedValue_mul_const, expectedValue_mul_const,
    expectedValue_ite_one, expectedValue_ite_one]

private theorem average_nonneg (n : Nat) (f : Nat → ℚ) (hf : ∀ r, 0 ≤ f r) :
    0 ≤ ShrincsForsOccupancy.average pRat n f := by
  rw [← ShrincsForsOccupancy.average_const pRat 0 n]
  exact ShrincsForsOccupancy.average_mono (by norm_num) (by norm_num) n hf

/-- Connect the repository's rational Bernoulli recurrence to the measured
number of signatures at a fixed address on an independent candidate tape. -/
theorem occupancy_average (n : Nat) (p : Position) (f : Nat → ℚ) (hf : ∀ r, 0 ≤ f r) :
    expectedValue (sample n) (fun h => asProb (f (atPosition h p).length)) =
      asProb (ShrincsForsOccupancy.average pRat n f) := by
  induction n generalizing f with
  | zero => simp [sample, atPosition, ShrincsForsOccupancy.average]
  | succ n ih =>
    rw [sample, expectedValue_bind]
    have hc (row : Fields) : expectedValue (do let rest ← sample n; return row :: rest)
        (fun hist => asProb (f (atPosition hist p).length)) =
        if row.1 = p then asProb (ShrincsForsOccupancy.average pRat n (fun r => f (r+1)))
        else asProb (ShrincsForsOccupancy.average pRat n f) := by
      rw [expectedValue_bind]
      simp only [expectedValue_pure]
      by_cases h : row.1 = p
      · simp only [if_pos h]
        simpa [atPosition, h] using ih (fun r => f (r+1)) (fun r => hf (r+1))
      · simp only [if_neg h]
        simpa [atPosition, h] using ih f hf
    simp only [hc, choose, position_match, position_miss, ShrincsForsOccupancy.average]
    have hn := average_nonneg n f hf
    have hs := average_nonneg n (fun r => f (r+1)) (fun r => hf (r+1))
    simp only [asProb, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_one]
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num [pRat]), ENNReal.ofReal_mul (by norm_num [pRat])]

theorem tenth_moment_lt (n : Nat) (hn : n ≤ 2^40) (p : Position) :
    expectedValue (sample n) (fun h => ((atPosition h p).length : ENNReal)^8) ≤ ((4 : ENNReal))⁻¹ := by
  have h := occupancy_average n p (fun r => (r : ℚ)^8) (fun r => by positivity)
  have atNat (r : Nat) : asProb ((r : ℚ)^8) = (r : ENNReal)^8 := by
    simp only [asProb, Rat.cast_pow, Rat.cast_natCast, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  simp only [atNat] at h
  rw [h]
  unfold asProb
  have hq : ENNReal.ofReal ((1 / 4 : ℚ) : ℝ) = ((4 : ENNReal))⁻¹ := by
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  apply (ENNReal.ofReal_le_ofReal _).trans_eq hq
  exact_mod_cast (ShrincsForsOccupancy.average_tenth_power_le (p := pRat) (by norm_num) n).trans <|
    (ShrincsForsOccupancy.momentPolynomial_mono (by positivity) (show (n : ℚ) * pRat ≤ 1/32 by
       have he : (n : ℚ) ≤ 2^40 := by exact_mod_cast hn
       dsimp [pRat]; linarith)).trans ShrincsForsOccupancy.candidate_moment_lt_quarter.le

/-- Full-lifetime density bound on the candidate digest's actual coverage event
for an independently sampled signing tape, using all occupancies and all eight leaves. -/
theorem expected_density_le (n : Nat) (hn : n ≤ 2^40) :
    expectedValue (sample n) (fun h => (∑ p : Position, ((atPosition h p).length : ENNReal)^8) / 2^173) ≤ (2 : ENNReal)⁻¹^130 := by
  simp only [div_eq_mul_inv, expectedValue_mul_const, expectedValue_finsetSum]
  calc
    _ ≤ (∑ _ : Position, ((4 : ENNReal))⁻¹) * ((2 : ENNReal)^173)⁻¹ := by
      apply mul_le_mul' _ le_rfl
      apply Finset.sum_le_sum
      intro p hp
      exact tenth_moment_lt n hn p
    _ = _ := by
      have cardinal : (∑ _ : Position, ((4 : ENNReal))⁻¹) = 2^45 * ((2 : ENNReal)^2)⁻¹ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hc : (Fintype.card Position : ENNReal) = 2^45 := by norm_num [Position]
        rw [hc]
        norm_num
      rw [cardinal, mul_assoc, ← ENNReal.mul_inv (by simp) (by simp),
        show (2 : ENNReal)^2 * 2^173 = 2^45 * 2^130 by rw [← pow_add, ← pow_add],
        ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp),
        one_mul, ENNReal.inv_pow]

/-- Adaptive searches may use the entire presampled history and all 256 bits
of every reply. Count every hash call, even cached replies and ineligible requests. -/
theorem adaptive_coverage_le {α : Type} (n : Nat) (hn : n ≤ 2^40)
    (eligible : Query → Bool) (program : History → OracleComp World α) (Q : Nat) :
    Pr[fun result => result.2.hit = true ∧ result.2.calls ≤ Q |
      ((sample n) >>= fun h => (simulateQ (ShrincsOracleEvent.monitored
        (fun q a => eligible q && @decide (covered h (parse a)) (Classical.propDecidable _))) (program h)).run ⟨∅, false, 0⟩)] ≤
        (Q : ENNReal) / 2^130 := by
  classical
  apply le_trans (ShrincsOracleEvent.sampled_rule_budget (sample n) _ program
    (fun h => (∑ p : Position, ((atPosition h p).length : ENNReal)^8) / 2^173) ?_ Q)
  · simpa only [div_eq_mul_inv, ENNReal.inv_pow] using mul_le_mul' (le_rfl : (Q : ENNReal) ≤ Q) (expected_density_le n hn)
  · intro h q
    apply le_trans _ (digest_probability_le h)
    apply probEvent_mono
    intro a ha hit
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hit
    exact hit.2

end ShrincsGolfCandidate.ShrincsSecurityOccupancyTape
#print axioms ShrincsGolfCandidate.ShrincsSecurityOccupancyTape.tenth_moment_lt
#print axioms ShrincsGolfCandidate.ShrincsSecurityOccupancyTape.adaptive_coverage_le
