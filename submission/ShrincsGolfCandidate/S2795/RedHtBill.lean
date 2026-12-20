-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.RedHtMain
import ShrincsGolfCandidate.S2795.RedBillRep

/-!
# The site bill pays for every strike (`RedHtBill.lean`)

`strike_billed`: a strike contains a call that is not honest and is bad (`queryBad`, priced by `query_price`), also for any earlier state of the
signer; or it is a pair of calls at a doubled node that completes `RepWin`, which the potential `repPot` pays (`repCost`, also in `query_price`).
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832

variable {h : Hash} {v : CircuitVals} {sd : List GoodDigest} {sw : Words} {sc : Ctrs} {Q : Query → Prop}

/-- Calls that anybody can repeat from the signatures: sites with disclosed inputs, the second calls of doubled nodes on the honest first
answer, and the counter calls of the signed leaves. -/
inductive HonestCall (v : CircuitVals) (sd : List GoodDigest) (sw : Words) (sc : Ctrs) : Query → Prop
  | site (s : Site) (hd : ∀ u ∈ parents s, Disclosed sd sw u) : HonestCall v sd sw sc (canonicalQuery v s)
  | rep (s : Site) (i : Nat) (hi : i < siteExtra s) (hd : ∀ u ∈ parents s, Disclosed sd sw u) : HonestCall v sd sw sc (siteRepQuery s i (callAns v s i))
  | wots (w : WotsLeaf) (hs : (sw w).isSome) : HonestCall v sd sw sc (signedCall v sc w)

/-- The signer's search stops at the first counter with its word, so a strike on the honest pair uses a later counter. -/
theorem IsWotsStrike.later {w : WotsLeaf} {ctr : Nat} (a : IsWotsStrike h v sw sc Q w ctr (msgPair v w))
    (hfirst : ∀ c < sc w, decodeHWotsTarget w.l.val (auth0CarryOf v w) (h (wotsQuery w c (msgPair v w).1 (msgPair v w).2)) ≠ sw w) : sc w < ctr := by
  obtain ⟨ds, e, hd⟩ := a.hit
  rcases Nat.lt_trichotomy ctr (sc w) with hl | hl | hl
  · exact absurd (hd.trans e.symm) (hfirst ctr hl)
  · exact absurd (by rw [hl]; rfl) a.other
  · exact hl

end ShrincsGolfCandidate.S2795.Red
