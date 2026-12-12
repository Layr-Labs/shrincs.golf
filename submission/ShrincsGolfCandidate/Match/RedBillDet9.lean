import ShrincsGolfCandidate.Match.RedBillDet7
import ShrincsGolfCandidate.Match.RedPkJReal
import ShrincsGolfCandidate.S2795.RedHtMain

/-! # `BillDet.lean`, part 9 (`RedBillDet9.lean`) -/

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

/-- G1. **The real game against the detached game.** -/
theorem real_le_det (adv : Adversary Sizes69) (Q : Nat) : Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
    BIAS * (Pr[fun x => ((Struck x.1 x.2.1 x.2.2 ∨ J8.RootHit x.1 x.2.2.checks) ∨ SynHit x.1 x.2.2.checks) ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] + ofQ (33 / 10 / 2 ^ 130)) + ofQ (1 / 2 ^ 128) :=
  PkJ.real_le_det adv Q

end ShrincsGolfCandidate.S2769.Red
