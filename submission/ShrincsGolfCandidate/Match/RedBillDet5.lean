-- Modified 2026-12-18 by Kasimir to track the paired program and signer history.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.RedBillLaw4
import ShrincsGolfCandidate.Match.RedPkGSig
import ShrincsGolfCandidate.Match.SaltCore
set_option debug.skipKernelTC true

/-! The detached reply and signature laws. The binding theorem uses the
proved opening equality to transport its result to a supported PRF table. -/
namespace ShrincsGolfCandidate.S2769.Red
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769.SaltCore
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Wire (wireHMsg)

section
variable {w : Plant} {pa : PrfTab} (hpa : pa ∈ support (prfGiven w)) (pm : MsgTab) (raw : CtrTab) (base : Hash) {sd : List PairedVerify.Item} {sw : Words} {q : Query}

include hpa

/-- E1. **Open calls**: the detached answer is the planted one. -/
theorem open_ans {a : BitVec 256} (h : openAns w raw sd sw q = some a) : planted w.key (w.tab pa pm raw) base q = a :=
  PkG.open_ans hpa pm raw base h

end

/-- E3. Open answers and signatures depend on shown values only. -/
theorem openAns_seen {sd : List PairedVerify.Item} {sw : Words} {a b : Plant} (hc : SignedConsistent sd sw) (h : Seen sd sw a b) (raw : CtrTab) (q : Query) :
    openAns b raw sd sw q = openAns a raw sd sw q :=
  PkG.openAns_seen hc h raw q

theorem sigOf_seen {sd : List PairedVerify.Item} (raw : CtrTab) {a b : Plant} (h : Seen sd (signedWords (wordsOf a.vals a.sr raw).words sd) a b) {g : PairedVerify.Item} (hg : g ∈ sd)
    (hW : AliveAt (wordsOf a.vals a.sr raw) g.pos) (r : MRVal) : sigOf b (wordsOf b.vals b.sr raw) r g = sigOf a (wordsOf a.vals a.sr raw) r g :=
  PkG.sigOf_seen raw h hg hW r

/-- E3. The forger knows which leaves are alive, and the words of the signed ones. Failures change neither. -/
theorem words_seen {sd : List PairedVerify.Item} {sw : Words} (raw : CtrTab) {a b : Plant} (h : Seen sd sw a b) (f : WotsLeaf) :
    (wordsOf b.vals b.sr raw f).isSome = (wordsOf a.vals a.sr raw f).isSome ∧ ((sw f).isSome → SignedConsistent sd sw → wordsOf b.vals b.sr raw f = wordsOf a.vals a.sr raw f) :=
  PkG.words_seen raw h f

abbrev Extraction (w : Plant) (raw : CtrTab) (pa : PrfTab) (pm : MsgTab) (base : Hash)
    (sigs : List Signed) (checks : List Check) (msg : Message) (sig : Sig) : Prop :=
    let h := planted w.key (w.tab pa pm raw) base
    let sd := digests sigs
    let sw := signedWords (wordsOf w.vals w.sr raw).words sd
    let V := PairedVerify.verifyIdeal w.pk msg sig
    (∀ x ∈ sigs, AliveAt (wordsOf w.vals w.sr raw) x.2.2.pos ∧ PairedVerify.target (l3CarryOf w.vals w.sr) (h (wireHMsg (widen x.2.1) x.1)) = some x.2.2) →
    (∀ ch ∈ checks, ch.2.2.2 = h ch.2.2.1 ∧ (∀ g ∈ ch.1, g ∈ sd) ∧ ch.2.1 = signedWords (wordsOf w.vals w.sr raw).words ch.1) →
    evalWithAnswerFn h V = true → (∀ x ∈ sigs, (x.1, sigOf w (wordsOf w.vals w.sr raw) x.2.1 x.2.2) ≠ (msg, sig)) →
    (∀ q ∈ S2795.Red.asked h V, (openAns w raw sd sw q).isSome ∨ (hMsgFrameM q).isSome ∨ ∃ ch ∈ checks, ch.2.2.1 = q) →
    (((∃ ch ∈ checks, ch.bad (wordsOf w.vals w.sr raw).words w) ∨ J8.RootHit w checks) ∨ SynHit w checks) ∨ ∃ r : MRVal, ∃ g, r.toNat < SALT_P ∧ wireHMsg (widen r) msg ∈ S2795.Red.asked h V ∧
      PairedVerify.target (l3CarryOf w.vals w.sr) (h (wireHMsg (widen r) msg)) = some g ∧ CodeW.View.Route.covered g.pos.U (Bind2.signedAt sd g.pos) g.c ∧ AliveAt (wordsOf w.vals w.sr raw) g.pos ∧ ∀ x ∈ sigs, ¬ (x.1 = msg ∧ x.2.1 = r)

def BindingLaw : Prop :=
  ∀ {w : Plant} {raw : CtrTab} {pa : PrfTab} (pm : MsgTab) (base : Hash),
    (∀ sd sw q a, openAns w raw sd sw q = some a → planted w.key (w.tab pa pm raw) base q = a) →
    TreesOk w.vals w.sr → ∀ sigs checks msg sig, Extraction w raw pa pm base sigs checks msg sig

section
variable (binding : BindingLaw)
include binding

theorem extract {w : Plant} {raw : CtrTab} {pa : PrfTab} (hpa : pa ∈ support (prfGiven w))
    (pm : MsgTab) (base : Hash) (hT : TreesOk w.vals w.sr) (sigs : List Signed)
    (checks : List Check) (msg : Message) (sig : Sig) :
    Extraction w raw pa pm base sigs checks msg sig :=
  binding pm base (fun _ _ _ _ => open_ans hpa pm raw base) hT sigs checks msg sig

end
end ShrincsGolfCandidate.S2769.Red
