import ShrincsGolfCandidate.Match.SaltCore
import ShrincsGolfCandidate.Match.RedBillLaw4
import ShrincsGolfCandidate.Match.UnsentBind
import ShrincsGolfCandidate.Match.RedPkGSig
import ShrincsGolfCandidate.S2795.RedHtMain

/-! # `BillDet.lean`, part 5 (`RedBillDet5.lean`) -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769.SaltCore

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

open ShrincsGolfCandidate.S2769.Security (cE covL keyCost FailLaw IsKey alive Q_MIN ofQ)

open ShrincsGolfCandidate.S2795 (Choice.digit)

open ShrincsGolfCandidate.S2795.Wire (wireHMsg)

open ShrincsGolfCandidate.S2795.Red (ctrN BIAS finSampler)

open ShrincsGolfCandidate.S2795.Transfer

open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm Adv)

open scoped ENNReal

section

open Classical

end

section

variable {w : Plant} {pa : PrfTab} (hpa : pa ∈ support (prfGiven w)) (pm : MsgTab) (raw : CtrTab) (base : Hash) {sd : List GoodDigest} {sw : Words} {q : Query}

include hpa

/-- E1. **Open calls**: the detached answer is the planted one. -/
theorem open_ans {a : BitVec 256} (h : openAns w raw sd sw q = some a) : planted w.key (w.tab pa pm raw) base q = a :=
  PkG.open_ans hpa pm raw base h

/-- E1. **Closed calls**: the planted hash answers like the random oracle, or the call is bad for every answer. -/
theorem closed_ans (hc : SignedConsistent sd sw) (h : openAns w raw sd sw q = none) (T : Words) :
    planted w.key (w.tab pa pm raw) base q = base q ∨ ∀ y, queryBad T sd sw q y w :=
  PkG.closed_ans hpa pm raw base hc h T

end

/-- E3. Open answers and signatures depend on shown values only. -/
theorem openAns_seen {sd : List GoodDigest} {sw : Words} {a b : Plant} (hc : SignedConsistent sd sw) (h : Seen sd sw a b) (raw : CtrTab) (q : Query) :
    openAns b raw sd sw q = openAns a raw sd sw q :=
  PkG.openAns_seen hc h raw q

theorem sigOf_seen {sd : List GoodDigest} (raw : CtrTab) {a b : Plant} (h : Seen sd (signedWords (wordsOf a.sr raw).words sd) a b) {g : GoodDigest} (hg : g ∈ sd)
    (hW : AliveAt (wordsOf a.sr raw) g.pos) (r : MRVal) : sigOf b (wordsOf b.sr raw) r g = sigOf a (wordsOf a.sr raw) r g :=
  PkG.sigOf_seen raw h hg hW r

section

open Classical

end

/-- E3. The forger knows which leaves are alive, and the words of the signed ones. Failures change neither. -/
theorem words_seen {sd : List GoodDigest} {sw : Words} (raw : CtrTab) {a b : Plant} (h : Seen sd sw a b) (f : WotsLeaf) :
    (wordsOf b.sr raw f).isSome = (wordsOf a.sr raw f).isSome ∧ ((sw f).isSome → SignedConsistent sd sw → wordsOf b.sr raw f = wordsOf a.sr raw f) :=
  PkG.words_seen raw h f

/-- X1. **A verifying pair that the signer did not send** gives a bad check or a covered new digest. From the whole-signature binding (`Bind*.lean`), whose
honest values are read from `w`: chains and leaves from `w.vals`, nodes, nonces and signed pairs from `chosen`. Open calls cannot strike (`chosen_alone`). -/
theorem extract {w : Plant} {raw : CtrTab} {pa : PrfTab} (hpa : pa ∈ support (prfGiven w)) (pm : MsgTab) (base : Hash) (hT : TreesOk w.sr) (sigs : List Signed)
    (checks : List Check) (msg : Message) (sig : Sig) :
    let h := planted w.key (w.tab pa pm raw) base
    let sd := digests sigs
    let sw := signedWords (wordsOf w.sr raw).words sd
    let V := verifyIdeal w.pk msg sig
    (∀ x ∈ sigs, AliveAt (wordsOf w.sr raw) x.2.2.pos ∧ decodeHMsgTarget (l3CarryOf w.sr) (h (wireHMsg (widen x.2.1) x.1)) = some x.2.2) →
    (∀ ch ∈ checks, ch.2.2.2 = h ch.2.2.1 ∧ (∀ g ∈ ch.1, g ∈ sd) ∧ ch.2.1 = signedWords (wordsOf w.sr raw).words ch.1) →
    evalWithAnswerFn h V = true → (∀ x ∈ sigs, (x.1, sigOf w (wordsOf w.sr raw) x.2.1 x.2.2) ≠ (msg, sig)) →
    (∀ q ∈ S2795.Red.asked h V, (openAns w raw sd sw q).isSome ∨ (hMsgFrameM q).isSome ∨ ∃ ch ∈ checks, ch.2.2.1 = q) →
    ((((∃ ch ∈ checks, ch.bad (wordsOf w.sr raw).words w) ∨ RepHit w checks) ∨ J8.RootHit w checks) ∨ SynHit w checks) ∨ ∃ r g, wireHMsg (widen r) msg ∈ S2795.Red.asked h V ∧
      decodeHMsgTarget (l3CarryOf w.sr) (h (wireHMsg (widen r) msg)) = some g ∧ covL sd g ∧ AliveAt (wordsOf w.sr raw) g.pos ∧ ∀ x ∈ sigs, ¬ (x.1 = msg ∧ x.2.1 = r) := by
  exact UBind.extract pm base (fun _ _ _ _ => open_ans hpa pm raw base) hT sigs checks msg sig

end ShrincsGolfCandidate.S2769.Red
