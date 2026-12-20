-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.RedSignSent
import ShrincsGolfCandidate.S2795.RedOverLaw
import ShrincsGolfCandidate.S2795.RedBillSite

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.S2795.Security (cE)
open scoped ENNReal

def tabWords (t : HTab) : CWords := fun w => searchRaw w.l.val (t.raw w)

section
variable (sk : SecretKey) (t : HTab) (base : Hash)

theorem leafWord_planted : leafWord (planted sk t base) t.vals = tabWords t := by
  funext w
  have e := eval_search_planted sk t base w
  rw [eval_searchSkipM] at e; exact e

theorem starts_planted : Starts (planted sk t base) (skSeedOf sk) t.vals := ⟨planted_treeStarts sk t base, planted_guardStarts sk t base⟩

theorem saltOf_planted (m : Message) : saltOf (planted sk t base) sk m = rOfAns (t (.msg m)) := by unfold saltOf; rw [planted_msg]

noncomputable def plantRun (m : Message) : Option (Nat × GoodDigest × (Fin 4 → Nat × List Nat)) := signedAt (planted sk t base) t.vals sk m

theorem eval_sign_planted (m : Message) : evalWithAnswerFn (planted sk t base) (signIdeal sk m) =
    (plantRun sk t base m).map fun y => encodeSig (sigVals t.vals (rAt (rOfAns (t (.msg m))) y.1) y.2.1 y.2.2) := by
  rw [eval_signIdeal_run (planted_site sk t base) sk m (starts_planted sk t base), saltOf_planted]
  unfold plantRun signedAt; rw [saltOf_planted]

end

section
variable {sd : List GoodDigest} {sw : Words} {t t' : HTab}

theorem Seen.labels {w0 w : Plant} (h : Seen sd sw w0 w) (u : Label) (hu : Disclosed sd sw u) : labelNode w.vals u = labelNode w0.vals u := by
  rcases u with (g | c) | s
  · exact congrArg seedNode (h.gs g hu)
  · exact congrArg feNode (h.fe c hu)
  · exact congrArg (siteRed s) (h.av s hu)

end

end ShrincsGolfCandidate.S2795.Red
