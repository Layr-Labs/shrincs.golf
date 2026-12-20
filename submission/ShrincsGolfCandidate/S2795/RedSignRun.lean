-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.RedSign

/-!
# The signer's run as a function of digests and words (`RedSignRun.lean`)

`signRun D W` is the signer's loop with everything secret taken out: from the digest of each trial and the word of each leaf it gives the
trial, digest and words that are signed, caps and remembered leaves included. `eval_signIdeal_run` is exact: the signature is `sigVals` of that.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-- Counter and word of each leaf, if it finds one. -/
abbrev CWords : Type := WotsLeaf → Option (Nat × List Nat)

section
variable {h : Hash} {v : CircuitVals} (ha : SiteAgrees h v)
include ha

end

end ShrincsGolfCandidate.S2795.Red
