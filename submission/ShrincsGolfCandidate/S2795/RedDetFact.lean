-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.RedSignSent
import ShrincsGolfCandidate.S2795.RedBillRep

/-!
# What a forgery needs, in the words of the detached game (`RedDetFact.lean`)

`ExtractFact` is `forge_extract` and `strike_billed` together, for the bookkeeping of the detached game. It is proved in `RedDetWin.lean` and used in
`RedDetMain.lean`. This file imports neither the planted hash (`RedOver`) nor the hypertree extraction (`RedHt`).
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.S2795.Security (covL)

/-- Signed message, salt, digest. -/
abbrev Signed : Type := Message × RVal × GoodDigest
abbrev digests (sigs : List Signed) : List GoodDigest := sigs.map fun x => x.2.2

/-- All four leaves on the route of `p` find a word. -/
def AliveAt (W : CWords) (p : HTPos) : Prop := ∀ l, (W (wotsLeafAt l p)).isSome

/-- The signature for salt `r` and digest `g`, read from the circuit and from the words of the leaves. -/
def sigOf (v : CircuitVals) (W : CWords) (r : RVal) (g : GoodDigest) : Sig :=
  encodeSig (sigVals v r g fun l => (W (wotsLeafAt l g.pos)).getD (0, []))

/-- Calls whose answers the signatures `sd`, `sw` give away: sites with disclosed inputs, second calls on the honest first answer, and the
counters that the signer tried at a signed leaf. -/
inductive OpenCall (v : CircuitVals) (W : CWords) (sd : List GoodDigest) (sw : Words) : Query → Prop
  | site (s : Site) (hd : MidDisclosed sd sw s) : OpenCall v W sd sw (canonicalQuery v s)
  | rep (s : Site) (i : Nat) (hi : i < siteExtra s) (hd : MidDisclosed sd sw s) : OpenCall v W sd sw (siteRepQuery s i (callAns v s i))
  | wots (f : WotsLeaf) (c : Nat) (x : Nat × List Nat) (hs : (sw f).isSome) (hx : W f = some x) (hc : c ≤ x.1) :
      OpenCall v W sd sw (wotsQuery f c (msgPair v f).1 (msgPair v f).2)

end ShrincsGolfCandidate.S2795.Red
