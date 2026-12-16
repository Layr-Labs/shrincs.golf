-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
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

/-- **A verifying pair that the signer did not send** gives a bad check, a win at a doubled node, or a covered digest from a salt and message that
no signature used. `checks` holds the calls of the verifier that are not open. -/
def ExtractFact : Prop := ∀ (h : Hash) (w : Plant) (sigs : List Signed) (checks : List Check) (msg : Message) (sig : Sig),
  let W : CWords := leafWord h w.vals
  let V := verifyIdeal (pkRootOf (w.av topRootSite)) msg sig
  let sd := digests sigs
  (∀ x ∈ sigs, AliveAt W x.2.2.pos ∧ decodeHMsgTarget (l3CarryOf w.vals) (h (wireHMsg x.2.1 x.1)) = some x.2.2) →
  (∀ ch ∈ checks, ch.2.2.2 = h ch.2.2.1 ∧ (∀ g ∈ ch.1, g ∈ sd) ∧ ch.2.1 = signedWords W.words ch.1) →
  evalWithAnswerFn h V = true →
  (∀ x ∈ sigs, (x.1, sigOf w.vals W x.2.1 x.2.2) ≠ (msg, sig)) →
  (∀ q ∈ asked h V, OpenCall w.vals W sd (signedWords W.words sd) q ∨ queryTag q = TAG_H_MSG ∨ ∃ ch ∈ checks, ch.2.2.1 = q) →
  (∃ ch ∈ checks, queryBad W.words ch.1 ch.2.1 ch.2.2.1 ch.2.2.2 w) ∨ (∃ s, RepWin w.vals (repFirstOf checks) (repMidOf checks) s) ∨
    ∃ r g, wireHMsg r msg ∈ asked h V ∧ decodeHMsgTarget (l3CarryOf w.vals) (h (wireHMsg r msg)) = some g ∧ covL sd g ∧ AliveAt W g.pos ∧
      ∀ x ∈ sigs, ¬ (x.1 = msg ∧ x.2.1 = r)

end ShrincsGolfCandidate.S2795.Red
