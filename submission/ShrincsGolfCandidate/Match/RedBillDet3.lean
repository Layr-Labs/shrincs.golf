import ShrincsGolfCandidate.Match.RedBillLaw3
import ShrincsGolfCandidate.Match.RedPkI
import ShrincsGolfCandidate.Match.RedPkK
import ShrincsGolfCandidate.S2795.RedHtMain

/-! # `BillDet.lean`, part 3 (`RedBillDet3.lean`) -/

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

/-- F2. **Search failure**, from `SearchCaps` on the streams of a uniform table. -/
theorem trees_fail : Pr[fun w : Plant => ¬ TreesOk w.sr | $ᵗ Plant] ≤ ofQ (33 / 10 / 2 ^ 130) :=
  PkI.trees_fail

/-- H2. No forgery is cheaper than keygen. -/
theorem security_below_keygen (adv : Adversary Sizes69) (Q : Nat) (hQ : Q < Q_MIN) : Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] = 0 :=
  PkK.security_below_keygen adv Q hQ

end ShrincsGolfCandidate.S2769.Red
