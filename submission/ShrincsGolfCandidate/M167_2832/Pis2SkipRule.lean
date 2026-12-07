import ShrincsGolfCandidate.M167_2832.Pis2Complete

/-!
# PIS-2 skip rule on recorded targets (`Pis2SkipRule.lean`, VAST3 WP3)

SKIP SEMANTICS = B (capped continue, `SKIP_K = 6`): the recorded target `wotsTarget` is the capped
planted search `firstSomeSkip`, which only returns skip-valid codewords (at most 3 disclosed starts).
This discharges P2's hypothesis `Pis2.SkipRuleW` for the site bill D1 and the PIS closure.
-/

namespace ShrincsGolfCandidate.M167_2832.Pis2

open ShrincsGolfCandidate.M167_2832.SecProjO2

/-- **Skip rule on recorded targets** (PIS-2, B): every recorded target codeword discloses at most 3
chain starts. -/
theorem skipRuleW_holds : SkipRuleW := fun _ _ _ _ h => wotsTarget_seedDigits_le h

end ShrincsGolfCandidate.M167_2832.Pis2
