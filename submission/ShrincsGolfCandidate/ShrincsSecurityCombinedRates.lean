import ShrincsGolfCandidate.ShrincsSecurityPublicBudget
import ShrincsGolfCandidate.ShrincsSecurityAdaptiveRates
import ShrincsGolfCandidate.ShrincsSecurityProgramTrace

/-! Apply the concentrated adaptive allocation proof to the exact law of
public probes in the cut, presampled candidate game. -/
namespace ShrincsGolfCandidate.ShrincsSecurityCombinedRates
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsPrivateCoupling
open ShrincsSecurityDigestGame ShrincsSecurityPublicTrace ShrincsSecurityAdaptiveRates ShrincsSecurityOccupancyConcentration
open ShrincsSecurityDigestCoverage
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1024
set_option linter.constructorNameAsVariable false

private theorem reserve (Q : Nat) (hp : 0<Q) (hm : Q ≤ 2^127) :
    ((Q-1:Nat):ENNReal) * ((2:ENNReal)^127)⁻¹ + ((2:ENNReal)^263)⁻¹ * Q ≤ (Q:ENNReal)*((2:ENNReal)^127)⁻¹ := by
  have hcast : (Q:ENNReal) ≤ 2^127 := by exact_mod_cast hm
  have lower : ((2:ENNReal)^263)⁻¹*2^127 ≤ ((2:ENNReal)^127)⁻¹ := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_pow]
  have total : ((Q-1:Nat):ENNReal)+1 = (Q:ENNReal) := by exact_mod_cast (show Q-1+1=Q by omega)
  refine (add_le_add le_rfl ((mul_le_mul' le_rfl hcast).trans lower)).trans_eq ?_
  conv_rhs => rw [←total,add_mul,one_mul]

private theorem path (h : History) (qs : List Query) (Q : Nat) (hlen : qs.length < Q) :
    (qs.map (rate h)).sum ≤ ((Q-1:Nat):ENNReal)*((2:ENNReal)^127)⁻¹ + surplus h * (Q:ENNReal) := by
  have trace : (qs.map (rate h)).sum ≤ (qs.length:ENNReal) * (((2:ENNReal)^127)⁻¹ + surplus h) := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add_one,add_mul,one_mul]
      exact (add_le_add (per_call h q) (ih (by simp only [List.length_cons] at hlen; omega)) ).trans_eq (add_comm _ _)
  refine trace.trans ?_
  rw [mul_add,mul_comm (surplus h)]
  apply add_le_add <;> apply mul_le_mul' _ le_rfl <;> exact_mod_cast (by omega : _)

/-- A trace may depend on both halves of every row of the sampled tape. -/
theorem tape {α : Type} (n Q : Nat) (hn : n ≤ 2^40) (hp : 0<Q) (hm : Q ≤ 2^127)
    (law : List ShrincsSecurityLifetimeTape.Row → ProbComp α) (probes : α → List Query)
    (hlen : ∀ t r, r ∈ support (law t) → (probes r).length < Q) :
    expectedValue (ShrincsSecurityLifetimeTape.sample n) (fun t => expectedValue (law t)
      (fun r => ((probes r).map (rate (ShrincsSecurityProgrammedCoverage.history t))).sum)) ≤ (Q:ENNReal)*((2:ENNReal)^127)⁻¹ := by
  let hist := ShrincsSecurityProgrammedCoverage.history
  have ex : expectedValue (ShrincsSecurityLifetimeTape.sample n) (fun t => surplus (hist t)) ≤ ((2:ENNReal)^263)⁻¹ := by
    rw [←expectedValue_map]
    have law := ShrincsSecurityLifetimeTape.fields n
    change 𝒮[hist <$> ShrincsSecurityLifetimeTape.sample n] = _ at law
    rw [expectedValue_congr (mx:=hist <$> ShrincsSecurityLifetimeTape.sample n) (my:=ShrincsSecurityOccupancyTape.sample n)
      (fun t => by rw [probOutput_def,probOutput_def,law])]
    exact mean_surplus n hn
  refine le_trans (expectedValue_mono _ (h:=fun t => ((Q-1:Nat):ENNReal)*((2:ENNReal)^127)⁻¹ + surplus (hist t)*Q) ?_) ?_
  · intro t
    apply expectedValue_le_of_support
    intro r hr
    exact path (hist t) (probes r) Q (hlen t r hr)
  · rw [expectedValue_add,expectedValue_const probFailure_eq_zero,expectedValue_mul_const]
    exact (add_le_add le_rfl (mul_le_mul' ex le_rfl)).trans (reserve Q hp hm)

/-- Counts public queries on the realized cut trace, including the final verifier. -/
theorem candidate (a : Adversary ShrincsPrivateGame.sizes) (n Q : Nat) (hn : n ≤ 2^40) (hp : 0<Q) (hm : Q ≤ 2^127) :
    expectedValue (ShrincsSecurityLifetimeTape.sample n) (fun t => expectedValue
      ((simulateQ (withTrace ShrincsSecurityProgrammedCoverage.advance) (ShrincsQueryCutoff.cut ShrincsSecurityDigestBudget.charge (game a) Q)).run ((∅,t),[]))
      (fun r => (r.2.2.map (rate (ShrincsSecurityProgrammedCoverage.history t))).sum)) ≤ (Q:ENNReal)*((2:ENNReal)^127)⁻¹ :=
  tape n Q hn hp hm (fun t => (simulateQ (withTrace ShrincsSecurityProgrammedCoverage.advance)
    (ShrincsQueryCutoff.cut ShrincsSecurityDigestBudget.charge (game a) Q)).run ((∅,t),[]))
    (fun r => r.2.2) (fun t => ShrincsSecurityPublicBudget.candidate _ a Q hp (∅,t))

end ShrincsGolfCandidate.ShrincsSecurityCombinedRates
#print axioms ShrincsGolfCandidate.ShrincsSecurityCombinedRates.candidate
