import ShrincsGolfCandidate.W3.Sec.FtsCoverage
import ShrincsGolfCandidate.W3.Sec.Occupancy
import ShrincsGolfCandidate.W3.Sec.WotsC
import ShrincsGolfCandidate.W3.Sec.Advance
import ShrincsGolfCandidate.W3.Sec.BlindCore

/-!
# Wave 3 (`B2`) Domain Rates and Master Adaptive Security Combination

Classifies every `HashSpec` query into one of 5 security-rate domains:
- `skKeyed` (`qR`, `qPrf2Wots`, `qPrf2Cp`): `keyRate = 2^-256`
- `hmsg` (`qHmsg`): `advanceRate = 2^-132`, `coverageRate t = FtsCoverage.density t`
- `digestC` (`qDigestC`): `bindingRate = 2 * 2^-128 = 2^-127`
- `circuit` (`qChain`, `qWotsPk`, `qXmssNode`, `qCpChain`, `qCpNode`): `bindingRate = 2^-127`
- `other`: `0`

Key Wave 3 improvement over Wave 2:
Because keygen unconditionally spends `Q_KG = 325,631` hash queries, every run with
`calls ≤ Q` has either `Q < Q_KG` (0 win probability) or `Q_KG ≤ Q` and at most
`Q - Q_KG` public adversary probes. The `Q_KG`-query cushion absorbs
`E_t[surplus t] ≤ Q_KG * 2^-254` over any `idxDist : ProbComp CporsIdx` with `[NeverFail idxDist]`.
-/

namespace ShrincsGolfCandidate.W3.Sec.Events

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.W3.Sec.FtsCoverage
open ShrincsGolfCandidate.W3.Sec.Occupancy
open ShrincsGolfCandidate.W3.Sec.Advance
open ShrincsGolfCandidate.W3.Sec.BlindCore
open scoped ENNReal

/-- Security-rate classification of a hash query. -/
inductive DomainTag where
  | skKeyed   -- `qR`, `qPrf2Wots`, `qPrf2Cp` (contains 256-bit `sk`)
  | hmsg      -- `qHmsg` (PoW + CPORS+FP coverage + 132-bit `R` advance)
  | digestC   -- `qDigestC` (WOTS+C hidden child-root guess + exact-digit hit)
  | circuit   -- `qChain`, `qWotsPk`, `qXmssNode`, `qCpChain`, `qCpNode`
  | other     -- unframed / malformed
  deriving DecidableEq, Repr

noncomputable def keyRate : DomainTag → ENNReal
  | .skKeyed => ((2 : ENNReal) ^ 256)⁻¹
  | _ => 0

noncomputable def advanceRate : DomainTag → ENNReal
  | .hmsg => advanceFee
  | _ => 0

noncomputable def coverageRate (t : DigestTape) : DomainTag → ENNReal
  | .hmsg => FtsCoverage.density t
  | _ => 0

/-- Number of `2^-128` blind-oracle units allowed per query (`2` for `digestC` and `circuit`, `0` otherwise). -/
def bindingUnits : DomainTag → Nat
  | .digestC => 2
  | .circuit => 2
  | _ => 0

noncomputable def bindingRate (d : DomainTag) : ENNReal :=
  (bindingUnits d : ENNReal) * risk128

noncomputable def totalRate (t : DigestTape) (d : DomainTag) : ENNReal :=
  keyRate d + advanceRate d + coverageRate t d + bindingRate d

theorem two_mul_risk128 : (2 : ENNReal) * risk128 = ((2 : ENNReal) ^ 127)⁻¹ := by
  unfold risk128
  rw [show (128 : Nat) = 1 + 127 by rfl, pow_add, pow_one,
    ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]

private theorem keyRate_le_127 : ((2 : ENNReal) ^ 256)⁻¹ ≤ ((2 : ENNReal) ^ 127)⁻¹ := by
  rw [ENNReal.inv_le_inv]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Pointwise per-query rate bound: every domain is bounded by `2^-127 + surplus t`. -/
theorem totalRate_le (t : DigestTape) (d : DomainTag) :
    totalRate t d ≤ ((2 : ENNReal) ^ 127)⁻¹ + FtsCoverage.surplus t := by
  cases d with
  | skKeyed =>
      simp only [totalRate, keyRate, advanceRate, coverageRate, bindingRate, bindingUnits,
        Nat.cast_zero, zero_mul, add_zero]
      exact keyRate_le_127.trans le_self_add
  | hmsg =>
      simp only [totalRate, keyRate, advanceRate, coverageRate, bindingRate, bindingUnits,
        Nat.cast_zero, zero_mul, zero_add, add_zero]
      rw [add_comm]
      exact FtsCoverage.density_add_advance_le t
  | digestC =>
      simp only [totalRate, keyRate, advanceRate, coverageRate, bindingRate, bindingUnits,
        Nat.cast_ofNat, zero_add]
      rw [two_mul_risk128]
      exact le_self_add
  | circuit =>
      simp only [totalRate, keyRate, advanceRate, coverageRate, bindingRate, bindingUnits,
        Nat.cast_ofNat, zero_add]
      rw [two_mul_risk128]
      exact le_self_add
  | other =>
      simp only [totalRate, keyRate, advanceRate, coverageRate, bindingRate, bindingUnits,
        Nat.cast_zero, zero_mul, add_zero]
      exact zero_le

private theorem list_sum_map_add {α : Type} (xs : List α) (f g : α → ENNReal) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ac_rfl

/-- **Combined adaptive fee bound over all 4 security rates (with `Q_KG` keygen cushion).**
Allows `law t` and `probes z` to depend arbitrarily on the entire signing tape `t`
(`Pos × CporsIdx × CporsH`), requiring only that every probe trace has length `≤ Q - Q_KG`. -/
theorem combined_fee_bound {Output : Type} (idxDist : ProbComp CporsIdx) [NeverFail idxDist]
    (Q : Nat) (hQ : Q_KG ≤ Q) (hmax : Q ≤ 2 ^ 127)
    (law : DigestTape → ProbComp Output) (probes : Output → List DomainTag)
    (hlen : ∀ t z, z ∈ support (law t) → (probes z).length + Q_KG ≤ Q) :
    expectedValue (sampleDigestTape idxDist N_LIFE) (fun t => expectedValue (law t) (fun z => ((probes z).map keyRate).sum)) +
    expectedValue (sampleDigestTape idxDist N_LIFE) (fun t => expectedValue (law t) (fun z => ((probes z).map advanceRate).sum)) +
    expectedValue (sampleDigestTape idxDist N_LIFE) (fun t => expectedValue (law t) (fun z => ((probes z).map (coverageRate t)).sum)) +
    expectedValue (sampleDigestTape idxDist N_LIFE) (fun t => expectedValue (law t) (fun z => ((probes z).map bindingRate).sum))
    ≤ (Q : ENNReal) / (2 : ENNReal) ^ 127 := by
  have hcombine :
      expectedValue (sampleDigestTape idxDist N_LIFE) (fun t => expectedValue (law t) (fun z => ((probes z).map keyRate).sum)) +
      expectedValue (sampleDigestTape idxDist N_LIFE) (fun t => expectedValue (law t) (fun z => ((probes z).map advanceRate).sum)) +
      expectedValue (sampleDigestTape idxDist N_LIFE) (fun t => expectedValue (law t) (fun z => ((probes z).map (coverageRate t)).sum)) +
      expectedValue (sampleDigestTape idxDist N_LIFE) (fun t => expectedValue (law t) (fun z => ((probes z).map bindingRate).sum)) =
      expectedValue (sampleDigestTape idxDist N_LIFE) (fun t => expectedValue (law t) (fun z => ((probes z).map (totalRate t)).sum)) := by
    simp only [← expectedValue_add, ← list_sum_map_add]
    rfl
  rw [hcombine]
  have htrace (t : DigestTape) (qs : List DomainTag) :
      (qs.map (totalRate t)).sum ≤
        (qs.length : ENNReal) * (((2 : ENNReal) ^ 127)⁻¹ + FtsCoverage.surplus t) := by
    induction qs with
    | nil => simp
    | cons d ds ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add_one, add_mul, one_mul]
        exact (add_le_add (totalRate_le t d) ih).trans_eq (add_comm _ _)
  have hinner (t : DigestTape) :
      expectedValue (law t) (fun z => ((probes z).map (totalRate t)).sum) ≤
        ((Q - Q_KG : Nat) : ENNReal) * ((2 : ENNReal) ^ 127)⁻¹ +
          FtsCoverage.surplus t * (Q : ENNReal) := by
    apply expectedValue_le_of_support
    intro z hz
    have hlt := hlen t z hz
    refine (htrace t (probes z)).trans ?_
    rw [mul_add, mul_comm ((probes z).length : ENNReal) (FtsCoverage.surplus t)]
    apply add_le_add
    · exact mul_le_mul' (by exact_mod_cast (show (probes z).length ≤ Q - Q_KG by omega)) le_rfl
    · exact mul_le_mul' le_rfl (by exact_mod_cast (show (probes z).length ≤ Q by omega))
  refine (expectedValue_mono _ hinner).trans ?_
  rw [expectedValue_add, expectedValue_const probFailure_eq_zero, expectedValue_mul_const]
  have hpay : ((Q_KG : ENNReal) * ((2 : ENNReal) ^ 254)⁻¹) * (Q : ENNReal) ≤
      (Q_KG : ENNReal) * ((2 : ENNReal) ^ 127)⁻¹ := by
    have hQc : (Q : ENNReal) ≤ (2 : ENNReal) ^ 127 := by exact_mod_cast hmax
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ((mul_le_mul' le_rfl hQc).trans ?_)
    rw [show (254 : Nat) = 127 + 127 by rfl, pow_add,
      ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness)), mul_assoc,
      ENNReal.inv_mul_cancel (by positivity) (by finiteness), mul_one]
  have htot : ((Q - Q_KG : Nat) : ENNReal) + (Q_KG : ENNReal) = (Q : ENNReal) := by
    exact_mod_cast (show Q - Q_KG + Q_KG = Q by omega)
  refine (add_le_add le_rfl ((mul_le_mul' (Occupancy.expected_surplus_le idxDist) le_rfl).trans hpay)).trans_eq ?_
  rw [div_eq_mul_inv]
  conv_rhs => rw [← htot, add_mul]

/-- **Master adaptive security bound** for arbitrary `Q : Nat`:
- `Q < Q_KG`: `0` win probability (`hzero`),
- `Q_KG ≤ Q ≤ 2^127`: 4-event union bound + `combined_fee_bound` with `Q_KG` cushion,
- `Q > 2^127`: `Pr ≤ 1 ≤ Q / 2^127` (`Occupancy.large_budget`). -/
theorem master_security_bound {Output : Type} (idxDist : ProbComp CporsIdx) [NeverFail idxDist]
    (experiment : ProbComp (Bool × Nat)) (Q : Nat)
    (hzero : Q < Q_KG → Pr[fun (won, calls) => won = true ∧ calls ≤ Q | experiment] = 0)
    (hsmall : Q_KG ≤ Q → Q ≤ 2 ^ 127 →
      ∃ (law : DigestTape → ProbComp Output) (probes : Output → List DomainTag)
        (keyHit advance : Output → Prop) (cov : DigestTape → Output → Prop) (bind : Output → Prop),
        (∀ t z, z ∈ support (law t) → (probes z).length + Q_KG ≤ Q) ∧
        Pr[fun (won, calls) => won = true ∧ calls ≤ Q | experiment] ≤
          expectedValue (sampleDigestTape idxDist N_LIFE) (fun t => Pr[keyHit | law t]) +
          expectedValue (sampleDigestTape idxDist N_LIFE) (fun t => Pr[advance | law t]) +
          expectedValue (sampleDigestTape idxDist N_LIFE) (fun t => Pr[cov t | law t]) +
          expectedValue (sampleDigestTape idxDist N_LIFE) (fun t => Pr[bind | law t]) ∧
        expectedValue (sampleDigestTape idxDist N_LIFE) (fun t => Pr[keyHit | law t]) ≤
          expectedValue (sampleDigestTape idxDist N_LIFE) (fun t => expectedValue (law t) (fun z => ((probes z).map keyRate).sum)) ∧
        expectedValue (sampleDigestTape idxDist N_LIFE) (fun t => Pr[advance | law t]) ≤
          expectedValue (sampleDigestTape idxDist N_LIFE) (fun t => expectedValue (law t) (fun z => ((probes z).map advanceRate).sum)) ∧
        expectedValue (sampleDigestTape idxDist N_LIFE) (fun t => Pr[cov t | law t]) ≤
          expectedValue (sampleDigestTape idxDist N_LIFE) (fun t => expectedValue (law t) (fun z => ((probes z).map (coverageRate t)).sum)) ∧
        expectedValue (sampleDigestTape idxDist N_LIFE) (fun t => Pr[bind | law t]) ≤
          expectedValue (sampleDigestTape idxDist N_LIFE) (fun t => expectedValue (law t) (fun z => ((probes z).map bindingRate).sum))) :
    Pr[fun (won, calls) => won = true ∧ calls ≤ Q | experiment] ≤
      (Q : ENNReal) / (2 : ENNReal) ^ SECURITY_BITS := by
  change _ ≤ (Q : ENNReal) / (2 : ENNReal) ^ 127
  by_cases hlt : Q < Q_KG
  · rw [hzero hlt]; exact zero_le
  · by_cases hmax : Q ≤ 2 ^ 127
    · obtain ⟨law, probes, keyHit, advance, cov, bind, hlen, hwin, hk, ha, hc, hb⟩ :=
        hsmall (by omega) hmax
      exact hwin.trans ((add_le_add (add_le_add (add_le_add hk ha) hc) hb).trans
        (combined_fee_bound idxDist Q (by omega) hmax law probes hlen))
    · exact probEvent_le_one.trans (Occupancy.large_budget (by omega))

end ShrincsGolfCandidate.W3.Sec.Events

#print axioms ShrincsGolfCandidate.W3.Sec.Events.totalRate_le
#print axioms ShrincsGolfCandidate.W3.Sec.Events.combined_fee_bound
#print axioms ShrincsGolfCandidate.W3.Sec.Events.master_security_bound
