import ShrincsGolfCandidate.Match.RedBillDet5
import ShrincsGolfCandidate.Match.RedPkJRun
import ShrincsGolfCandidate.S2795.RedHtMain

/-! # `BillDet.lean`, part 6 (`RedBillDet6.lean`) -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

open ShrincsGolfCandidate.S2769.Security (cE covL keyCost FailLaw IsKey alive Q_MIN ofQ)

open ShrincsGolfCandidate.S2795 (Choice.digit)

open ShrincsGolfCandidate.S2795.Wire (wireHMsg)

open ShrincsGolfCandidate.S2795.Red (hMsgFrame ctrN BIAS finSampler)

open ShrincsGolfCandidate.S2795.Transfer

open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm Adv)

open scoped ENNReal

section

open Classical

end

section

variable {w : Plant} {pa : PrfTab} (hpa : pa ∈ support (prfGiven w)) (pm : MsgTab) (raw : CtrTab) (base : Hash) {sd : List GoodDigest} {sw : Words} {q : Query}

include hpa

end

section

open Classical

end

/-- G2. **Every recorded call is paid once, when it is made.** -/
theorem struck_le (adv : Adversary Sizes69) (Q : Nat) : Pr[fun x => Struck x.1 x.2.1 x.2.2 | detExp Q adv] ≤
    expectedValue (detExp Q adv) fun x => (x.2.2.checks.map fun ch => cE + cE * surcharge ch.1).sum :=
  PkJ.struck_le adv Q

end ShrincsGolfCandidate.S2769.Red
