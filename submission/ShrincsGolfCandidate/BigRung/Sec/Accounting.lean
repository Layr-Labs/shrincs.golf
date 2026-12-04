/-
GAME-F stream (final assembly), the accounting of `BlindFacts.charged` (`big/HOPS.md` H7, section 3).

The four flags of the blind experiment are bounded by four different streams, each at a FINE rate that
vanishes outside its own classes:

* (B5) `keyHit`: `PrivateEncoding.keyRate` (OSEED, FSEED, RAND: `2^-256`), GAME-B (H2);
* (B1), (B2) at sites: `CircuitScheme.siteCallRate` (the nine site classes), GAME-B (H6, H7);
* (B3) layer-digest match: `odigRate` below (ODIG: `2^-128`), GAME-B (H6, ODIG row);
* (B4a), (B4b): `DigestRates.digestRate W` (MDIG: `2^-128 + W 2^-128`), GAME-T.

Charging each of them at the skeleton's `callRate` would double-charge (one probe would pay its class rate
once per stream). This file proves that the four fine rates add up to `callRate W` exactly
(`fineRate_eq_callRate`), and the union bound in the shape of `BlindFacts.charged`
(`charged_of_parts`), for any law, any probe list and flags whose fine bounds are charged to SUB-LISTS of the
probe list (a component may log only the probes it sees: `charged_of_parts_sublist`).
-/
import ShrincsGolfCandidate.BigRung.Sec.CircuitScheme
import ShrincsGolfCandidate.BigRung.Sec.DigestRates

namespace ShrincsGolfCandidate.BigRung.Sec.Accounting

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Skeleton (classRate callRate)

/-- The rate of event (B3), the layer-digest match: `2^-128` on ODIG, nothing elsewhere. -/
noncomputable def odigRate (q : Query) : ℝ≥0∞ :=
  if classOf q = some .odig then ((2 : ℝ≥0∞) ^ 128)⁻¹ else 0

/-- The rate of the blind handler's silent flag (B1), (B2), (B3): sites and layer digests. -/
noncomputable def ghostRate (q : Query) : ℝ≥0∞ := CircuitScheme.siteCallRate q + odigRate q

/-- **The four fine rates are the class rate.** -/
theorem fineRate_eq_callRate (W : ℝ≥0∞) (q : Query) :
    PrivateEncoding.keyRate q + ghostRate q + DigestRates.digestRate W q = callRate W q := by
  unfold ghostRate odigRate CircuitScheme.siteCallRate PrivateEncoding.keyRate DigestRates.digestRate
    AdvanceLedger.advanceRate DigestRates.coverRate callRate
  cases h : classOf q with
  | none => simp
  | some c =>
    cases c <;> simp [Option.elim, Sites.siteRate, PrivateEncoding.classKeyRate, classRate,
      Skeleton.unit] <;> ring

/-- A sum over a sub-list is at most the sum over the list (non-negative terms). -/
theorem sum_sublist_le {f : Query → ℝ≥0∞} {l l' : List Query} (h : l.Sublist l') :
    (l.map f).sum ≤ (l'.map f).sum := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; exact ih.trans le_add_self
  | cons_cons a _ ih => simp only [List.map_cons, List.sum_cons]; exact add_le_add le_rfl ih

/-- The three fine sums over one list are the `callRate` sum. -/
theorem fine_sums_eq (W : ℝ≥0∞) (l : List Query) :
    (l.map PrivateEncoding.keyRate).sum + (l.map ghostRate).sum + (l.map (DigestRates.digestRate W)).sum =
      (l.map (callRate W)).sum := by
  induction l with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons, ← fineRate_eq_callRate W q, ← ih]
    ring

/-- **`BlindFacts.charged` from its three parts.** If (B5) is charged at `keyRate` over `kp z`, the silent flag
at `ghostRate` over `gp z`, the two digest events at `digestRate W` over `dp z`, and each of the three lists is
a sub-list of the probes, then `key ∨ ghost ∨ digest` is charged at `callRate W` over the probes. -/
theorem charged_of_parts_le {Out : Type} (law : ProbComp Out) (probes kp gp dp : Out → List Query)
    (W : ℝ≥0∞) (key ghost dig : Out → Prop)
    (hk : Pr[key | law] ≤ expectedValue law fun z => ((kp z).map PrivateEncoding.keyRate).sum)
    (hg : Pr[ghost | law] ≤ expectedValue law fun z => ((gp z).map ghostRate).sum)
    (hd : Pr[dig | law] ≤ expectedValue law fun z => ((dp z).map (DigestRates.digestRate W)).sum)
    (hks : ∀ z ∈ support law,
      ((kp z).map PrivateEncoding.keyRate).sum ≤ ((probes z).map PrivateEncoding.keyRate).sum)
    (hgs : ∀ z ∈ support law, ((gp z).map ghostRate).sum ≤ ((probes z).map ghostRate).sum)
    (hds : ∀ z ∈ support law, ((dp z).map (DigestRates.digestRate W)).sum ≤
      ((probes z).map (DigestRates.digestRate W)).sum) :
    Pr[fun z => key z ∨ ghost z ∨ dig z | law] ≤
      expectedValue law fun z => ((probes z).map (callRate W)).sum := by
  calc Pr[fun z => key z ∨ ghost z ∨ dig z | law]
      ≤ Pr[key | law] + Pr[fun z => ghost z ∨ dig z | law] := probEvent_or_le _ _ _
    _ ≤ Pr[key | law] + (Pr[ghost | law] + Pr[dig | law]) :=
        add_le_add le_rfl (probEvent_or_le _ _ _)
    _ ≤ expectedValue law (fun z => ((kp z).map PrivateEncoding.keyRate).sum) +
          (expectedValue law (fun z => ((gp z).map ghostRate).sum) +
            expectedValue law (fun z => ((dp z).map (DigestRates.digestRate W)).sum)) :=
        add_le_add hk (add_le_add hg hd)
    _ ≤ expectedValue law (fun z => ((probes z).map PrivateEncoding.keyRate).sum) +
          (expectedValue law (fun z => ((probes z).map ghostRate).sum) +
            expectedValue law (fun z => ((probes z).map (DigestRates.digestRate W)).sum)) := by
        refine add_le_add (expectedValue_mono_of_support hks)
          (add_le_add (expectedValue_mono_of_support hgs) (expectedValue_mono_of_support hds))
    _ = expectedValue law fun z => ((probes z).map (callRate W)).sum := by
        rw [← expectedValue_add, ← expectedValue_add]
        congr 1
        funext z
        rw [← fine_sums_eq W (probes z)]
        ring

/-- The same with each part charged over a sub-list of the probes. -/
theorem charged_of_parts_sublist {Out : Type} (law : ProbComp Out) (probes kp gp dp : Out → List Query)
    (W : ℝ≥0∞) (key ghost dig : Out → Prop)
    (hk : Pr[key | law] ≤ expectedValue law fun z => ((kp z).map PrivateEncoding.keyRate).sum)
    (hg : Pr[ghost | law] ≤ expectedValue law fun z => ((gp z).map ghostRate).sum)
    (hd : Pr[dig | law] ≤ expectedValue law fun z => ((dp z).map (DigestRates.digestRate W)).sum)
    (hks : ∀ z, (kp z).Sublist (probes z)) (hgs : ∀ z, (gp z).Sublist (probes z))
    (hds : ∀ z, (dp z).Sublist (probes z)) :
    Pr[fun z => key z ∨ ghost z ∨ dig z | law] ≤
      expectedValue law fun z => ((probes z).map (callRate W)).sum :=
  charged_of_parts_le law probes kp gp dp W key ghost dig hk hg hd
    (fun z _ => sum_sublist_le (hks z)) (fun z _ => sum_sublist_le (hgs z))
    (fun z _ => sum_sublist_le (hds z))

/-- The same with every part charged to the whole probe list. -/
theorem charged_of_parts {Out : Type} (law : ProbComp Out) (probes : Out → List Query)
    (W : ℝ≥0∞) (key ghost dig : Out → Prop)
    (hk : Pr[key | law] ≤ expectedValue law fun z => ((probes z).map PrivateEncoding.keyRate).sum)
    (hg : Pr[ghost | law] ≤ expectedValue law fun z => ((probes z).map ghostRate).sum)
    (hd : Pr[dig | law] ≤ expectedValue law fun z => ((probes z).map (DigestRates.digestRate W)).sum) :
    Pr[fun z => key z ∨ ghost z ∨ dig z | law] ≤
      expectedValue law fun z => ((probes z).map (callRate W)).sum :=
  charged_of_parts_sublist law probes probes probes probes W key ghost dig hk hg hd
    (fun _ => List.Sublist.refl _) (fun _ => List.Sublist.refl _) (fun _ => List.Sublist.refl _)

end ShrincsGolfCandidate.BigRung.Sec.Accounting

#print axioms ShrincsGolfCandidate.BigRung.Sec.Accounting.fineRate_eq_callRate
#print axioms ShrincsGolfCandidate.BigRung.Sec.Accounting.charged_of_parts_le
#print axioms ShrincsGolfCandidate.BigRung.Sec.Accounting.charged_of_parts_sublist
#print axioms ShrincsGolfCandidate.BigRung.Sec.Accounting.charged_of_parts
