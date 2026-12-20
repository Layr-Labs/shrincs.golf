-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.RedSignSent
import ShrincsGolfCandidate.S2795.RedOverLaw
import ShrincsGolfCandidate.S2795.RedBillSite

/-!
# The signer in the planted game (`RedSignPlant.lean`)

On the planted hash every leaf opens the word `tabWords t` of its counter table. These words do not depend on the circuit, so they do not depend
on any secret that is still hidden. `sign_planted_congr`: two planted games with the same salts and counter tables, whose circuits agree on
everything disclosed, sign the same digest with the same signature. `query_price_signer` is `query_price` for the signer's words.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.S2795.Security (cE)
open scoped ENNReal

/-- Counters and words of all leaves, from the counter tables alone. -/
def tabWords (t : HTab) : CWords := fun w => searchRaw w.l.val (t.raw w)

section
variable (sk : SecretKey) (t : HTab) (base : Hash)

/-- **Every leaf opens the word of its counter table.** -/
theorem leafWord_planted : leafWord (planted sk t base) t.vals = tabWords t := by
  funext w
  have e := eval_search_planted sk t base w
  rw [eval_searchSkipM] at e; exact e

theorem starts_planted : Starts (planted sk t base) (skSeedOf sk) t.vals := ⟨planted_treeStarts sk t base, planted_guardStarts sk t base⟩

end

/-! ### Nothing hidden matters -/

section
variable {sd : List GoodDigest} {sw : Words} {t t' : HTab}

/-- Secrets that agree on everything seen have the same disclosed values. -/
theorem Seen.labels {w0 w : Plant} (h : Seen sd sw w0 w) (u : Label) (hu : Disclosed sd sw u) : labelNode w.vals u = labelNode w0.vals u := by
  rcases u with (g | c) | s
  · exact congrArg seedNode (h.gs g hu)
  · exact congrArg feNode (h.fe c hu)
  · exact congrArg (siteRed s) (h.av s hu)

end

end ShrincsGolfCandidate.S2795.Red
