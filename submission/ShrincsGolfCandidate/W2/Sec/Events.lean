import ShrincsGolfCandidate.W2.Sec.FtsCoverage
import ShrincsGolfCandidate.W2.Sec.WotsC
import ShrincsGolfCandidate.W2.Sec.Advance
import ShrincsGolfCandidate.W2.Sec.BlindCore

/-!
# Wave 2 Domain Rates and Master Adaptive Security Combination

Classifies every `HashSpec` query into one of 5 security-rate domains:
- `skKeyed` (`tag_R`, `tag_PRF2`): `keyRate = 2^-256`
- `hmsg` (`tag_hmsg`): `advanceRate = 2^-134`, `coverageRate t = density (t.map Prod.fst)`
- `digestC` (`tag_digestC`): `bindingRate = 2 * 2^-128 = 2^-127`
  (`1` hidden child-root guess + `1` exact-digit target hit)
- `circuit` (`tag_chain`, `tag_leaf`, `tag_node`, `tag_wotsPk`, `tag_forsRoot`):
  `bindingRate = 2 * 2^-128 = 2^-127` (`1` hidden-input guess + `1` low128 target hit)
- `other`: `0`

Proves:
1. `totalRate_le`: pointwise `totalRate t d ≤ 2^-127 + surplus (t.map Prod.fst)`.
2. `combined_fee_bound`: for any tape-dependent adaptive distribution with `< Q` paid probes
   (`1 ≤ Q ≤ 2^127`), the sum of all 4 expected fees over `sampleDigestTape (2^40)` is `≤ Q / 2^127`.
3. `master_security_bound`: handles both `1 ≤ Q ≤ 2^127` and `Q > 2^127` (`large_budget`),
   reducing `Pr[won ∧ calls ≤ Q] ≤ Q / 2^127` directly to the 4 per-event fee inequalities.
-/

namespace ShrincsGolfCandidate.W2.Sec.Events

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.W2.Sec.Occupancy
open ShrincsGolfCandidate.W2.Sec.FtsCoverage
open ShrincsGolfCandidate.W2.Sec.Advance
open ShrincsGolfCandidate.W2.Sec.BlindCore
open scoped ENNReal

/-- Security-rate classification of a hash query. -/
inductive DomainTag where
  | skKeyed   -- `tag_R`, `tag_PRF2` (contains 256-bit `sk`)
  | hmsg      -- `tag_hmsg` (PoW + FORS coverage + 17B `R` advance)
  | digestC   -- `tag_digestC` (WOTS+C hidden child-root guess + exact-digit hit)
  | circuit   -- `tag_chain`, `tag_leaf`, `tag_node`, `tag_wotsPk`, `tag_forsRoot`
  | other     -- unframed / malformed
  deriving DecidableEq, Repr

noncomputable def keyRate : DomainTag → ENNReal
  | .skKeyed => ((2 : ENNReal) ^ 256)⁻¹
  | _ => 0

noncomputable def advanceRate : DomainTag → ENNReal
  | .hmsg => advanceFee
  | _ => 0

noncomputable def coverageRate (t : DigestTape) : DomainTag → ENNReal
  | .hmsg => Occupancy.density (t.map Prod.fst)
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

/-- Pointwise per-query rate bound: every domain is bounded by `2^-127 + surplus (t.map Prod.fst)`. -/
theorem totalRate_le (t : DigestTape) (d : DomainTag) :
    totalRate t d ≤ ((2 : ENNReal) ^ 127)⁻¹ + Occupancy.surplus (t.map Prod.fst) := by
  cases d with
  | skKeyed =>
      simp only [totalRate, keyRate, advanceRate, coverageRate, bindingRate, bindingUnits,
        Nat.cast_zero, zero_mul, add_zero]
      exact keyRate_le_127.trans le_self_add
  | hmsg =>
      simp only [totalRate, keyRate, advanceRate, coverageRate, bindingRate, bindingUnits,
        Nat.cast_zero, zero_mul, zero_add, add_zero]
      rw [add_comm]
      exact Occupancy.density_add_advance_le (t.map Prod.fst)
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

/-- Expected surplus averaged over `sampleDigestTape (2^40)` is at most `2^-254`. -/
theorem expected_digestTape_surplus_le :
    expectedValue (sampleDigestTape N_LIFE) (fun t => Occupancy.surplus (t.map Prod.fst)) ≤
      ((2 : ENNReal) ^ 254)⁻¹ := by
  have hmap : expectedValue (sampleDigestTape N_LIFE) (fun t => Occupancy.surplus (t.map Prod.fst)) =
      expectedValue ((List.map Prod.fst) <$> sampleDigestTape N_LIFE) Occupancy.surplus := by
    rw [expectedValue_map]
  rw [hmap]
  have heq : expectedValue ((List.map Prod.fst) <$> sampleDigestTape N_LIFE) Occupancy.surplus =
      expectedValue (sampleTape N_LIFE) Occupancy.surplus :=
    expectedValue_congr (evalSPMF_ext_iff.mp (sampleDigestTape_map_fst N_LIFE)) Occupancy.surplus
  rw [heq]
  exact Occupancy.expected_surplus_le

/-- **Combined adaptive fee bound over all 4 security rates.**
Allows `law t` and `probes z` to depend arbitrarily on the entire signing tape `t`
(both positions and FORS indices!), requiring only that every probe trace has length `< Q`
(at least 1 honest keygen query excluded). -/
theorem combined_fee_bound {Output : Type} (Q : Nat) (hQ : 1 ≤ Q) (hmax : Q ≤ 2 ^ 127)
    (law : DigestTape → ProbComp Output) (probes : Output → List DomainTag)
    (hlen : ∀ t z, z ∈ support (law t) → (probes z).length < Q) :
    expectedValue (sampleDigestTape N_LIFE) (fun t => expectedValue (law t) (fun z => ((probes z).map keyRate).sum)) +
    expectedValue (sampleDigestTape N_LIFE) (fun t => expectedValue (law t) (fun z => ((probes z).map advanceRate).sum)) +
    expectedValue (sampleDigestTape N_LIFE) (fun t => expectedValue (law t) (fun z => ((probes z).map (coverageRate t)).sum)) +
    expectedValue (sampleDigestTape N_LIFE) (fun t => expectedValue (law t) (fun z => ((probes z).map bindingRate).sum))
    ≤ (Q : ENNReal) / (2 : ENNReal) ^ 127 := by
  have hcombine :
      expectedValue (sampleDigestTape N_LIFE) (fun t => expectedValue (law t) (fun z => ((probes z).map keyRate).sum)) +
      expectedValue (sampleDigestTape N_LIFE) (fun t => expectedValue (law t) (fun z => ((probes z).map advanceRate).sum)) +
      expectedValue (sampleDigestTape N_LIFE) (fun t => expectedValue (law t) (fun z => ((probes z).map (coverageRate t)).sum)) +
      expectedValue (sampleDigestTape N_LIFE) (fun t => expectedValue (law t) (fun z => ((probes z).map bindingRate).sum)) =
      expectedValue (sampleDigestTape N_LIFE) (fun t => expectedValue (law t) (fun z => ((probes z).map (totalRate t)).sum)) := by
    simp only [← expectedValue_add, ← list_sum_map_add]
    rfl
  rw [hcombine]
  have htrace (t : DigestTape) (qs : List DomainTag) :
      (qs.map (totalRate t)).sum ≤
        (qs.length : ENNReal) * (((2 : ENNReal) ^ 127)⁻¹ + Occupancy.surplus (t.map Prod.fst)) := by
    induction qs with
    | nil => simp
    | cons d ds ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add_one, add_mul, one_mul]
        exact (add_le_add (totalRate_le t d) ih).trans_eq (add_comm _ _)
  have hinner (t : DigestTape) :
      expectedValue (law t) (fun z => ((probes z).map (totalRate t)).sum) ≤
        ((Q - 1 : Nat) : ENNReal) * ((2 : ENNReal) ^ 127)⁻¹ +
          Occupancy.surplus (t.map Prod.fst) * (Q : ENNReal) := by
    apply expectedValue_le_of_support
    intro z hz
    have hlt := hlen t z hz
    refine (htrace t (probes z)).trans ?_
    rw [mul_add, mul_comm ((probes z).length : ENNReal) (Occupancy.surplus (t.map Prod.fst))]
    apply add_le_add
    · exact mul_le_mul' (by exact_mod_cast (show (probes z).length ≤ Q - 1 by omega)) le_rfl
    · exact mul_le_mul' le_rfl (by exact_mod_cast (show (probes z).length ≤ Q by omega))
  refine (expectedValue_mono _ hinner).trans ?_
  rw [expectedValue_add, expectedValue_const probFailure_eq_zero, expectedValue_mul_const]
  have hpay : ((2 : ENNReal) ^ 254)⁻¹ * (Q : ENNReal) ≤ ((2 : ENNReal) ^ 127)⁻¹ := by
    have hQc : (Q : ENNReal) ≤ (2 : ENNReal) ^ 127 := by exact_mod_cast hmax
    refine (mul_le_mul' le_rfl hQc).trans ?_
    rw [show (254 : Nat) = 127 + 127 by rfl, pow_add,
      ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness)), mul_assoc,
      ENNReal.inv_mul_cancel (by positivity) (by finiteness), mul_one]
  have htot : ((Q - 1 : Nat) : ENNReal) + 1 = (Q : ENNReal) := by
    exact_mod_cast (show Q - 1 + 1 = Q by omega)
  refine (add_le_add le_rfl ((mul_le_mul' expected_digestTape_surplus_le le_rfl).trans hpay)).trans_eq ?_
  rw [div_eq_mul_inv]
  conv_rhs => rw [← htot, add_mul, one_mul]

/-- **Master adaptive security bound** for arbitrary `Q ≥ 1` (splits `Q ≤ 2^127` vs `Q > 2^127`). -/
theorem master_security_bound {Output : Type}
    (experiment : ProbComp (Bool × Nat)) (Q : Nat) (hQ : 1 ≤ Q)
    (hsmall : Q ≤ 2 ^ 127 →
      ∃ (law : DigestTape → ProbComp Output) (probes : Output → List DomainTag)
        (keyHit advance : Output → Prop) (cov : DigestTape → Output → Prop) (bind : Output → Prop),
        (∀ t z, z ∈ support (law t) → (probes z).length < Q) ∧
        Pr[fun (won, calls) => won = true ∧ calls ≤ Q | experiment] ≤
          expectedValue (sampleDigestTape N_LIFE) (fun t => Pr[keyHit | law t]) +
          expectedValue (sampleDigestTape N_LIFE) (fun t => Pr[advance | law t]) +
          expectedValue (sampleDigestTape N_LIFE) (fun t => Pr[cov t | law t]) +
          expectedValue (sampleDigestTape N_LIFE) (fun t => Pr[bind | law t]) ∧
        expectedValue (sampleDigestTape N_LIFE) (fun t => Pr[keyHit | law t]) ≤
          expectedValue (sampleDigestTape N_LIFE) (fun t => expectedValue (law t) (fun z => ((probes z).map keyRate).sum)) ∧
        expectedValue (sampleDigestTape N_LIFE) (fun t => Pr[advance | law t]) ≤
          expectedValue (sampleDigestTape N_LIFE) (fun t => expectedValue (law t) (fun z => ((probes z).map advanceRate).sum)) ∧
        expectedValue (sampleDigestTape N_LIFE) (fun t => Pr[cov t | law t]) ≤
          expectedValue (sampleDigestTape N_LIFE) (fun t => expectedValue (law t) (fun z => ((probes z).map (coverageRate t)).sum)) ∧
        expectedValue (sampleDigestTape N_LIFE) (fun t => Pr[bind | law t]) ≤
          expectedValue (sampleDigestTape N_LIFE) (fun t => expectedValue (law t) (fun z => ((probes z).map bindingRate).sum))) :
    Pr[fun (won, calls) => won = true ∧ calls ≤ Q | experiment] ≤
      (Q : ENNReal) / (2 : ENNReal) ^ SECURITY_BITS := by
  change _ ≤ (Q : ENNReal) / (2 : ENNReal) ^ 127
  by_cases hmax : Q ≤ 2 ^ 127
  · obtain ⟨law, probes, keyHit, advance, cov, bind, hlen, hwin, hk, ha, hc, hb⟩ := hsmall hmax
    exact hwin.trans ((add_le_add (add_le_add (add_le_add hk ha) hc) hb).trans
      (combined_fee_bound Q hQ hmax law probes hlen))
  · exact probEvent_le_one.trans (Occupancy.large_budget (by omega))

end ShrincsGolfCandidate.W2.Sec.Events

#print axioms ShrincsGolfCandidate.W2.Sec.Events.totalRate_le
#print axioms ShrincsGolfCandidate.W2.Sec.Events.combined_fee_bound
#print axioms ShrincsGolfCandidate.W2.Sec.Events.master_security_bound
