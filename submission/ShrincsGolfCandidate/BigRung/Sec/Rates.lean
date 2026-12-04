/-
GAME stream, hop H7 (`big/HOPS.md`): the rates proved so far are rows of the skeleton's rate table.

After the integration (`l1/b-int`) the skeleton's `CallClass` / `classOf` are SPEC-A's constants, so the
per-class rates of `Sec/Sites` (the nine site classes) and of `Sec/PrivateEncoding` (the three secret-key
classes) can be compared with `Skeleton.classRate` / `Skeleton.callRate` directly:

* `siteRate_le_callRate`, `keyRate_le_callRate`: each is at most the class's row, whatever the price `W`;
* `sites_charged_callRate`: the silent flag of the blind game on the scheme's sites (a guess of a hidden slot
  value, a pair guess at a hidden tuple, a second preimage at an addressed site) is charged call by call at
  `callRate W`: the part of `BlindFacts.charged` that concerns the classes OSTEP, FSTEP, FGSTEP, FGRP, OPK, FPK,
  ONODE, FNODE, FROOT, in the fresh-sampling semantics of `Sec/BlindSites`.

NOT in this file: the layer-digest class (ODIG), the message-digest class (MDIG: advance and coverage), the
key class inside the game (only the comparison of the rate is here), and `BlindFacts.charged` itself.
-/
import ShrincsGolfCandidate.BigRung.Sec.SitesLaws
import ShrincsGolfCandidate.BigRung.Sec.PrivateRate
import ShrincsGolfCandidate.BigRung.Skeleton.SecurityPlan

namespace ShrincsGolfCandidate.BigRung.Sec.Rates

open ShrincsGolf ENNReal OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Skeleton (classRate callRate)

/-- The site part of a class's rate is at most the class's row of the rate table, for every price `W`. -/
theorem siteRate_le_classRate (W : ℝ≥0∞) (c : CallClass) : Sites.siteRate c ≤ classRate W c := by
  cases c
  case fgrp => simp only [Sites.siteRate, classRate]; exact (add_comm _ _).le
  case opk => simp only [Sites.siteRate, classRate]; exact (add_comm _ _).le
  case fpk => simp only [Sites.siteRate, classRate]; exact (add_comm _ _).le
  all_goals simp only [Sites.siteRate, classRate, le_refl, zero_le]

/-- The key-guess rate of a class is at most the class's row of the rate table, for every price `W`. -/
theorem classKeyRate_le_classRate (W : ℝ≥0∞) (c : CallClass) :
    PrivateEncoding.classKeyRate c ≤ classRate W c := by
  cases c <;> simp only [PrivateEncoding.classKeyRate, classRate, le_refl, zero_le]

/-- The site rate of a call is at most its `callRate`. -/
theorem siteRate_le_callRate (W : ℝ≥0∞) (q : Query) :
    (classOf q).elim 0 Sites.siteRate ≤ callRate W q := by
  unfold callRate
  cases classOf q with
  | none => exact le_rfl
  | some c => exact siteRate_le_classRate W c

/-- The key-guess rate of a call is at most its `callRate`. -/
theorem keyRate_le_callRate (W : ℝ≥0∞) (q : Query) : PrivateEncoding.keyRate q ≤ callRate W q := by
  unfold PrivateEncoding.keyRate callRate
  cases classOf q with
  | none => exact le_rfl
  | some c => exact classKeyRate_le_classRate W c

/-- **The site classes of `BlindFacts.charged`.** In the blind game on the scheme's sites (any disclosure
family `slots`, any adversary with coins, hash calls, disclosures and node reads), the silent flag is charged
call by call at the skeleton's `callRate W`, for every price `W`. -/
theorem sites_charged_callRate {Disc : Type} (slots : Disc → Finset Sites.sites.Site) (W : ℝ≥0∞)
    {α : Type} (a : OracleComp (BlindSites.AdvSpec Sites.sites Disc) α) :
    Pr[fun z => z.2.2 = true | BlindSites.law Sites.sites slots a] ≤
      expectedValue (BlindSites.law Sites.sites slots a)
        (fun z => (z.1.2.probes.map (callRate W)).sum) := by
  refine (Sites.charged_by_class slots a).trans ?_
  apply expectedValue_mono
  intro z
  exact List.sum_le_sum fun q _ => siteRate_le_callRate W q

end ShrincsGolfCandidate.BigRung.Sec.Rates

#print axioms ShrincsGolfCandidate.BigRung.Sec.Rates.siteRate_le_callRate
#print axioms ShrincsGolfCandidate.BigRung.Sec.Rates.keyRate_le_callRate
#print axioms ShrincsGolfCandidate.BigRung.Sec.Rates.sites_charged_callRate
