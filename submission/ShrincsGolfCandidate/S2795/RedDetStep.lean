import ShrincsGolfCandidate.S2795.RedDetRun
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Red
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.S2795.Budgets (Sizes95 idealProgram)
open scoped ENNReal
attribute [local irreducible] signIdeal
structure DetInv (h base : Hash) (w : Plant) (raw : CtrTab) (log : Log) (st : DetSt) : Prop where
  sigs : ∀ x ∈ st.sigs, (AliveAt (wordsOf raw) x.2.2.pos ∧ decodeHMsgTarget (l3CarryOf w.vals) (h (wireHMsg x.2.1 x.1)) = some x.2.2) ∧
    log.Contains x.1 (sigOf w.vals (wordsOf raw) x.2.1 x.2.2)
  checks : ∀ ch ∈ st.checks, ch.2.2.2 = base ch.2.2.1 ∧ ch.2.2.2 = h ch.2.2.1 ∧ (∀ g ∈ ch.1, g ∈ st.sd) ∧ ch.2.1 = signedWords (wordsOf raw).words ch.1
def Known (h : Hash) (w : Plant) (raw : CtrTab) (st : DetSt) (q : Query) : Prop :=
  OpenCall w.vals (wordsOf raw) st.sd (st.sw raw) q ∨ (∃ r m, q = wireHMsg r m ∧ (r, m, h q) ∈ st.msgs) ∨ hMsgFrame q = none ∧ ∃ ch ∈ st.checks, ch.2.2.1 = q
structure More (st st' : DetSt) : Prop where
  sigs : st'.sigs = st.sigs
  msgs : ∀ e ∈ st.msgs, e ∈ st'.msgs
  checks : ∀ ch ∈ st.checks, ch ∈ st'.checks
theorem More.refl (st : DetSt) : More st st := ⟨rfl, fun _ h => h, fun _ h => h⟩
theorem More.trans {a b c : DetSt} (h : More a b) (h' : More b c) : More a c :=
  ⟨h'.sigs.trans h.sigs, fun e he => h'.msgs e (h.msgs e he), fun e he => h'.checks e (h.checks e he)⟩
section
variable {w : Plant} {pa : PrfTab} {pm : MsgTab} {raw : CtrTab} (hpa : pa ∈ support (prfGiven w)) {base : Hash}
include hpa
end
end ShrincsGolfCandidate.S2795.Red
