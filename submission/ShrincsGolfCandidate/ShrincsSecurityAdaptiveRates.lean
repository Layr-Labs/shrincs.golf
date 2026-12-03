import ShrincsGolfCandidate.ShrincsSecurityOccupancyConcentration
import ShrincsGolfCandidate.ShrincsSecurityDomainRates
import ShrincsGolfCandidate.ShrincsSecurityProgrammedCoverage

/-! Conditional rate accounting over the actual signing tape, allowing
adaptive domain selection. One reserved honest call covers the excess tail. -/
namespace ShrincsGolfCandidate.ShrincsSecurityAdaptiveRates
open LegacyGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsSecurityDomainRates
open ShrincsSecurityDigestCoverage ShrincsSecurityOccupancyConcentration ShrincsSecurityOccupancyExcess
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1024
set_option linter.constructorNameAsVariable false

noncomputable def surplus (h : History) : ENNReal := (clipped h : ENNReal) / 2^173
noncomputable def rate (h : History) (q : Query) : ENNReal := keyRate q + advanceRate q +
    (if tag q = 3 then ShrincsSecurityProgrammedCoverage.density h else 0) + bindingRate q

private theorem four : ((2^45:Nat):ENNReal)/2^173 = ((2:ENNReal)^128)⁻¹ := by
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num

private theorem twice : ((2:ENNReal)^128)⁻¹ + ((2:ENNReal)^128)⁻¹ = ((2:ENNReal)^127)⁻¹ := by
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

theorem density (h : History) : ShrincsSecurityProgrammedCoverage.density h ≤ ((2:ENNReal)^128)⁻¹ + surplus h := by
  let total := ∑ p : ShrincsSecurityDigestUniform.Position, (atPosition h p).length^8
  have hpos : total ≤ 2^45 + clipped h := le_add_tsub
  have num : (total : ENNReal) ≤ ((2^45:Nat):ENNReal) + (clipped h : ENNReal) := by exact_mod_cast hpos
  rw [ShrincsSecurityProgrammedCoverage.density, surplus,←four]
  have hc : (total:ENNReal) = ∑ p : ShrincsSecurityDigestUniform.Position, ((atPosition h p).length:ENNReal)^8 := by
    simp only [total,Nat.cast_sum,Nat.cast_pow]
  rw [←hc,←ENNReal.add_div]
  exact mul_le_mul' num le_rfl

theorem per_call (h : History) (q : Query) : rate h q ≤ ((2:ENNReal)^127)⁻¹ + surplus h := by
  by_cases ht : tag q = 3
  · have other : ¬(tag q = 1 ∨ tag q = 2) := by omega
    have target : tag q ≠ 0 := by omega
    simp only [rate,keyRate,advanceRate,bindingRate,ht,if_true,other,if_false,target,zero_add,add_zero,
      show ¬((3:Nat) = 1 ∨ (3:Nat) = 2) by decide,show (3:Nat) ≠ 0 by decide]
    exact (add_le_add le_rfl (density h)).trans_eq ((add_assoc _ _ _).symm.trans (congrArg (·+surplus h) twice))
  · have hh := one_call q
    simp only [rate,ht,if_false,add_zero,reuseRate] at hh ⊢
    exact hh.trans le_self_add

private theorem trace_bound (h : History) (qs : List Query) :
    (qs.map (rate h)).sum ≤ (qs.length:ENNReal) * (((2:ENNReal)^127)⁻¹ + surplus h) := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add_one,add_mul,one_mul]
    exact (add_le_add (per_call h q) ih).trans_eq (add_comm _ _)

theorem mean_surplus (n : Nat) (hn : n ≤ 2^40) :
    expectedValue (ShrincsSecurityOccupancyTape.sample n) surplus ≤ ((2:ENNReal)^261)⁻¹ := by
  change expectedValue _ (fun h => (clipped h : ENNReal) * ((2:ENNReal)^173)⁻¹) ≤ _
  rw [expectedValue_mul_const]
  refine (mul_le_mul' (expected_excess n hn) le_rfl).trans_eq ?_
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [asE,H]

/-- The law of paid queries may depend on the complete tape. Excluding one
honest query from these bad-event probes is sufficient for the game's full Q. -/
theorem transcript (n Q : Nat) (hn : n ≤ 2^40) (hQ : 0 < Q) (hmax : Q ≤ 2^127)
    (queries : History → ProbComp (List Query))
    (len : ∀ h qs, qs ∈ support (queries h) → qs.length < Q) :
    expectedValue (ShrincsSecurityOccupancyTape.sample n) (fun h =>
      expectedValue (queries h) (fun qs => (qs.map (rate h)).sum)) ≤ (Q:ENNReal) * ((2:ENNReal)^127)⁻¹ := by
  have inner (h : History) : expectedValue (queries h) (fun qs => (qs.map (rate h)).sum) ≤
      ((Q-1:Nat):ENNReal) * ((2:ENNReal)^127)⁻¹ + surplus h * (Q:ENNReal) := by
    apply expectedValue_le_of_support
    intro qs hs
    have bound := len h qs hs
    refine (trace_bound h qs).trans ?_
    rw [mul_add,mul_comm (surplus h)]
    apply add_le_add <;> apply mul_le_mul' _ le_rfl <;> exact_mod_cast (by omega : _)
  refine (expectedValue_mono _ inner).trans ?_
  rw [expectedValue_add,expectedValue_const probFailure_eq_zero,expectedValue_mul_const]
  have pay : ((2:ENNReal)^261)⁻¹ * (Q:ENNReal) ≤ ((2:ENNReal)^127)⁻¹ := by
    have hc : (Q:ENNReal) ≤ 2^127 := by exact_mod_cast hmax
    refine (mul_le_mul' le_rfl hc).trans ?_
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_pow]
  have total : ((Q-1:Nat):ENNReal)+1 = (Q:ENNReal) := by exact_mod_cast (show Q-1+1=Q by omega)
  refine (add_le_add le_rfl ((mul_le_mul' (mean_surplus n hn) le_rfl).trans pay)).trans_eq ?_
  conv_rhs => rw [←total,add_mul,one_mul]

end ShrincsGolfCandidate.ShrincsSecurityAdaptiveRates
#print axioms ShrincsGolfCandidate.ShrincsSecurityAdaptiveRates.transcript
