import ShrincsGolfCandidate.Match.RedPlantOver4
import ShrincsGolfCandidate.Match.RedPkEPot
import ShrincsGolfCandidate.Match.CovClose
import ShrincsGolfCandidate.S2795.RedBillGen

/-! # `BillLaw.lean`, part 4 (`RedBillLaw4.lean`) -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

open ShrincsGolfCandidate.S2769.Security (cE HalfBad RootBad)

open ShrincsGolfCandidate.S2795 (Choice.digit)

open ShrincsGolfCandidate.S2795.Red (EdgeSent prfMsgFrame)

open scoped ENNReal

variable {sd : List GoodDigest} {sw : Words} {w0 : Plant}

/-- B6. A call adds its price, a signature adds nothing, and the potential bounds the wins. -/
theorem pot_query (raw : CtrTab) (hk : SkipOk sw) (hc : SignedConsistent sd sw) (checks : List Check) (q : Query) :
    expectedValue ($ᵗ BitVec 256) (fun y => pot raw sd sw w0 ((sd, sw, q, y) :: checks)) ≤ pot raw sd sw w0 checks + (cE + cE * surcharge sd) :=
  PkE.pot_query raw hk hc checks q

theorem pot_reveal (raw : CtrTab) {sd' : List GoodDigest} {sw' : Words} (hm : ∀ u, Disclosed sd sw u → Disclosed sd' sw' u)
    (hp : ∀ t, Pub sd sw t → Pub sd' sw' t) (checks : List Check) :
    expectedValue (rem sd sw w0) (fun w => pot raw sd' sw' w checks) = pot raw sd sw w0 checks :=
  PkE.pot_reveal raw hm hp checks

theorem bad_le_pot (raw : CtrTab) (checks : List Check) (hn : (checks.map fun ch => ch.2.2.1).Nodup) :
    Pr[fun w => (∃ ch ∈ checks, ch.bad (wordsOf w.sr raw).words w) ∨ RepHit w checks | rem sd sw w0] ≤ pot raw sd sw w0 checks :=
  PkE.bad_le_pot raw checks hn

end ShrincsGolfCandidate.S2769.Red
