import ShrincsGolfCandidate.Match.RedPlantOver2
import ShrincsGolfCandidate.Match.RedRepDef
import ShrincsGolfCandidate.Match.RedPkEDisc
import ShrincsGolfCandidate.Match.CovClose
import ShrincsGolfCandidate.S2795.RedBillGen

/-! # `BillLaw.lean`, part 2 (`RedBillLaw2.lean`) -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

open ShrincsGolfCandidate.S2769.Security (cE HalfBad RootBad)

open ShrincsGolfCandidate.S2795 (Choice.digit)

open ShrincsGolfCandidate.S2795.Red (EdgeSent prfMsgFrame)

open scoped ENNReal

/-- **Secrets given the shown values.** -/
noncomputable def rem (sd : List GoodDigest) (sw : Words) (w0 : Plant) : ProbComp Plant := S2795.Red.Gen.unif (Seen sd sw w0) ⟨w0, Seen.refl w0⟩

variable {sd : List GoodDigest} {sw : Words} {w0 : Plant}

/-- D1. The tree below a leaf is published exactly when the leaf has signed. -/
theorem pub_sub (hc : SignedConsistent sd sw) (w : WotsLeaf) : Pub sd sw w.sub ↔ (sw w).isSome :=
  @ShrincsGolfCandidate.S2769.Red.PkE.pub_sub sd sw hc w

/-- D2. In an unpublished tree every value below a nonce node is hidden. -/
theorem low_hidden (hc : SignedConsistent sd sw) {t : STree} (ht : ¬ Pub sd sw t) {k i : Nat} {u : Label × Label} (hu : t.inputs k i = some u) :
    ¬ Disclosed sd sw u.1 ∧ ¬ Disclosed sd sw u.2 :=
  @ShrincsGolfCandidate.S2769.Red.PkE.low_hidden sd sw hc t ht k i u hu

/-- D2. One of the two is disclosed without the other only at a round-0 owner, after `HalfBad`. -/
theorem low_half (hc : SignedConsistent sd sw) {t : STree} {k i : Nat} {u : Label × Label} (hu : t.inputs k i = some u)
    (h : ¬ (Disclosed sd sw u.1 ↔ Disclosed sd sw u.2)) : HalfBad sd :=
  @ShrincsGolfCandidate.S2769.Red.PkE.low_half sd sw hc t k i u hu h

/-- What a call costs, in the state `sd`, `sw`. -/
noncomputable def price (raw : CtrTab) (sd : List GoodDigest) (sw : Words) (w0 : Plant) (q : Query) : ℝ≥0∞ :=
  Pr[fun x : BitVec 256 × Plant => queryBad (wordsOf x.2.sr raw).words sd sw q x.1 x.2 | S2795.Red.Gen.call (BitVec 256) (rem sd sw w0)]

/-- Bad checks, plus the potential of the doubled leaves (`0` when no layer is doubled). -/
noncomputable def pot (raw : CtrTab) (sd : List GoodDigest) (sw : Words) (w0 : Plant) (checks : List Check) : ℝ≥0∞ :=
  (checks.map fun ch => Pr[fun w => ch.bad (wordsOf w.sr raw).words w | rem sd sw w0]).sum + expectedValue (rem sd sw w0) fun w => repPot w checks

end ShrincsGolfCandidate.S2769.Red
