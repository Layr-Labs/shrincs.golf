-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.RedSignSent
import ShrincsGolfCandidate.S2795.RedHtMain

/-!
# The signer in the form of the hypertree extraction (`RedSignHt.lean`)

`signer_ht`: for every list of requests, with the opened words `sw` and the counters `sc`, every signature is `encodeSig (honestSig v sw sc r g)`.
`ctrs_lt` is the hypothesis `hsc` of `verify_extract`, `ctrs_first` the hypothesis of `IsWotsStrike.later`.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

end ShrincsGolfCandidate.S2795.Red
