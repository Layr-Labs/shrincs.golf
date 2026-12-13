import ShrincsGolfCandidate.Match.RedBillLaw2
import ShrincsGolfCandidate.Match.RedPkKBill
import ShrincsGolfCandidate.S2795.RedHtMain

/-! # `BillDet.lean`, part 2 (`RedBillDet2.lean`) -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

open ShrincsGolfCandidate.S2769.Security (cE covL keyCost FailLaw IsKey alive Q_KEYGEN ofQ)

open ShrincsGolfCandidate.S2795 (Choice.digit)

open ShrincsGolfCandidate.S2795.Wire (wireHMsg)

open ShrincsGolfCandidate.S2795.Red (hMsgFrame ctrN BIAS finSampler)

open ShrincsGolfCandidate.S2795.Transfer

open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm Adv)

open scoped ENNReal

section

open Classical

/-- The answer to `q`, if the signatures `sd`, `sw` give it away. -/
noncomputable def openAns (w : Plant) (raw : CtrTab) (sd : List GoodDigest) (sw : Words) (q : Query) : Option (BitVec 256) :=
  match frame q with
  | some (s, xs) => if xs = (parents s).map (labelNode w.vals) ∧ InOpen sd sw s then some (w.firstAns s) else none
  | none => match nodeFrame q with
    | some c => if h : (Pub sd sw c.t ∧ LowOpen sd sw c.t c.k c.i) ∧ ∃ j, (callsOf w.vals (w.sr c.t) c.t)[j]? = some q then
        some (stream (w.sr c.t) h.2.choose) else none
    | none => match rootFrame q with
      | some p => if p = rootPair w.sr then some w.rt.first else none
      | none => match wotsFrame q with
        | some (f, _, _, _) =>
          if h : (sw f).isSome ∧ ∃ j, (callsOf w.vals (w.sr f.sub) f.sub)[j]? = some q then some (shiftAns f.l (auth0CarryOf w.vals f) (stream (w.sr f.sub) h.2.choose)) else none
        | none => match leafFrame q with
          | some (m, x) => if x = w.mid m ∧ InOpen sd sw m.site then some (w.av m.site) else none
          | none => match rootRepFrame q with
            | some (j, x) => if x = w.rt.input j then some (w.rt.rep j) else none
            | none => none

end

section

variable {w : Plant} {pa : PrfTab} (hpa : pa ∈ support (prfGiven w)) (pm : MsgTab) (raw : CtrTab) (base : Hash) {sd : List GoodDigest} {sw : Words} {q : Query}

include hpa

end

section

open Classical

end

noncomputable def detCall (w : Plant) (raw : CtrTab) (st : DetSt) (q : Query) : OracleComp World (BitVec 256 × DetSt) :=
  match openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q with
  | some a => pure (a, st)
  | none => (liftM (World.query (.inr q)) : OracleComp World (BitVec 256)) >>= fun y => pure (y, st.record (wordsOf w.sr raw) q y)

/-- The run of a forger with `rem` calls and `srem` signatures left. -/
noncomputable def detRun (w : Plant) (pm : MsgTab) (raw : CtrTab) {α : Type} : OracleComp (World + SigningSpec Sizes69) α →
    Nat → Nat → DetSt → OracleComp World (DetOut α) :=
  OracleComp.construct (fun a rem srem st => pure (some (a, rem, srem), st)) fun q _ next rem srem st =>
    match q, next with
    | .inl (.inl coin), next => (liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x => next x rem srem st
    | .inl (.inr q), next => match rem with
      | 0 => pure (none, st)
      | rem + 1 => detCall w raw st q >>= fun p => next p.1 rem srem p.2
    | .inr m, next => match rem, srem with
      | rem + 1, srem + 1 => detSign w pm raw st m >>= fun p => next p.1 rem srem p.2
      | _, _ => pure (none, st)

noncomputable def detGame (w : Plant) (pm : MsgTab) (raw : CtrTab) (Q : Nat) (adv : Adversary Sizes69) : OracleComp World DetSt :=
  Prod.snd <$> detRun w pm raw (withVerify adv w.pk) Q LIFETIME ⟨[], [], []⟩

noncomputable def detExp (Q : Nat) (adv : Adversary Sizes69) : ProbComp (Plant × CtrTab × DetSt) := do
  let w ← $ᵗ Plant
  let pm ← $ᵗ MsgTab
  let raw ← $ᵗ CtrTab
  let st ← (simulateQ shared (detGame w pm raw Q adv)).run' ∅
  return (w, raw, st)

/-- H1. `CovClose.bill_le` with the larger loss. It costs `1.6e-5` of the `2.8e-3` that the sheet leaves. -/
theorem bill_wide (hW : KeyW.Security.WinBill94) {Env : Type} (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat)) (P : Env → Prm ShrincsGolfCandidate.S2769.Security.Salt GoodDigest)
    (A : Env → Adv ShrincsGolfCandidate.S2769.Security.Salt Message GoodDigest) (hF : FailLaw σ fails) (hP : ∀ e, IsKey (alive (fails e)) (P e)) {Q : Nat} (h1 : Q_KEYGEN ≤ Q) (h2 : Q ≤ 2 ^ 127) :
    (1 + ofQ (1 / 2 ^ 80)) * expectedValue σ (fun e => keyCost (P e) (A e) Q) + ofQ LOSS ≤ (Q : ℝ≥0∞) / 2 ^ 127 :=
  @ShrincsGolfCandidate.S2769.Security.bill_wide hW Env σ fails P A hF hP Q h1 h2

end ShrincsGolfCandidate.S2769.Red
