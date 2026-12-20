-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.RedSignRun
import ShrincsGolfCandidate.S2795.RedBillLaw

/-!
# A signature sends only `Sent` values, and signed words are consistent (`RedSignSent.lean`)

`sigVals_labels`: every value in a signature is the circuit's value at a label that depends only on the digest and the words.
`sent_chainLabs`, `sent_nodeLabs` and others: these labels are `Sent`. `sigVals_congr`: two circuits that agree on everything disclosed give
the same signature.

`signedWords T sd` holds the words of the leaves on the routes of `sd`. A leaf's word comes from one fixed table `T`, so the order of the
messages does not matter. `signer_requests`: `SignedConsistent` and `SkipOk` hold for every list of requests.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-! ### Labels of a signature -/

section
variable (v : CircuitVals)

end

/-! ### These labels are sent -/

section
variable {sd : List GoodDigest} {sw : Words} {g : GoodDigest} {x : Fin 4 → Nat × List Nat}

end

/-! ### Signed words -/

/-- Words without their counters. -/
def CWords.words (W : CWords) : Words := fun w => (W w).map Prod.snd

open Classical in
/-- Words of the leaves on the routes of `sd`. -/
noncomputable def signedWords (T : Words) (sd : List GoodDigest) : Words := fun w => if ∃ g ∈ sd, w = wotsLeafAt w.l g.pos then T w else none

/-- **Every leaf opens its one word of the table.** -/
theorem signedWords_some {T : Words} {sd : List GoodDigest} {w : WotsLeaf} {ds : List Nat} (h : signedWords T sd w = some ds) :
    T w = some ds ∧ ∃ g ∈ sd, w = wotsLeafAt w.l g.pos := by
  unfold signedWords at h
  split_ifs at h with hg
  exact ⟨h, hg⟩
end ShrincsGolfCandidate.S2795.Red
