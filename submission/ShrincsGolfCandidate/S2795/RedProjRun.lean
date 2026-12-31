import ShrincsGolfCandidate.S2795.RedProjKey
import ShrincsGolfCandidate.S2795.RedDetDef
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Security
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm Adv Core advSeen isHonestSig emptyCore)
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Eager ShrincsGolfCandidate.S2795.Red
open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.S2795.Budgets (Sizes95)
open ShrincsGolfCandidate.S2795.Cost (detBadH)
open scoped ENNReal
namespace Proj
abbrev FSpec : OracleSpec ((ℕ ⊕ Query) ⊕ Message) := World + SigningSpec Sizes95
abbrev Tape : Type := ℕ × ℕ → ℕ
def coinOf (tp : Tape) (i n : ℕ) : Fin (n + 1) := ⟨tp (i, n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
noncomputable abbrev dK (w : Plant) (raw : CtrTab) : BitVec 256 → Option GoodDigest := decKey (l3CarryOf w.vals) (wordsOf raw)
section
variable (w : Plant) (pm : MsgTab) (raw : CtrTab)
noncomputable def callV (H : Hash) (st : DetSt) (q : Query) : BitVec 256 × DetSt :=
  match openAns w.vals raw st.sd (st.sw raw) q with
  | some a => (a, st)
  | none => (H q, st.record raw q (H q))
noncomputable def signV (H : Hash) (st : DetSt) (m : Message) : Option Sig × DetSt :=
  signDone w raw st m ((firstV (fun i => dK w raw (H (wireHMsg (rAt (rOfAns (pm m)) i) m))) M_FTS 0).map fun y => (rAt (rOfAns (pm m)) y.1, y.2))
noncomputable def runV (H : Hash) (tp : Tape) {α : Type} : OracleComp FSpec α → ℕ → ℕ → ℕ → DetSt → DetSt :=
  OracleComp.construct (fun _ _ _ _ st => st) fun q _ next i rem srem st =>
    match q, next with
    | .inl (.inl n), next => next (coinOf tp i n) (i + 1) rem srem st
    | .inl (.inr q), next => match rem with
      | 0 => st
      | rem + 1 => next (callV w raw H st q).1 i rem srem (callV w raw H st q).2
    | .inr m, next => match rem, srem with
      | rem + 1, srem + 1 => next (signV w pm raw H st m).1 i rem srem (signV w pm raw H st m).2
      | _, _ => st
noncomputable def player (g : Hash) (fib : FibTab) (tp : Tape) {α : Type} : OracleComp FSpec α → ℕ → DetSt → Adv Salt Message GoodDigest :=
  OracleComp.construct (fun _ _ _ => .done) fun q _ next i st =>
    match q, next with
    | .inl (.inl n), next => next (coinOf tp i n) (i + 1) st
    | .inl (.inr q), next => match hMsgFrame q with
      | some (r, m) => .hq (ofR r) m fun o => next (fib ((r, m), o)) i (st.record raw q (fib ((r, m), o)))
      | none => .other (next (callV w raw g st q).1 i (callV w raw g st q).2)
    | .inr m, next => .sign m fun o => next (signDone w raw st m (o.map fun y => (toR y.1, y.2))).1 i (signDone w raw st m (o.map fun y => (toR y.1, y.2))).2
end
structure J (w : Plant) (pm : MsgTab) (raw : CtrTab) (T : DigTab) (st : DetSt) (c : Core Salt Message GoodDigest) : Prop where
  tinv : TInv (decPrm (dK w raw)) (r0Of pm) T c
  msgs : ∀ r m y, (r, m, y) ∈ st.msgs → dK w raw y = T (ofR r, m) ∧ ∀ g, T (ofR r, m) = some g → (ofR r, m, g) ∈ advSeen c ∨ IsSignedAt c m (ofR r)
  signed : ∀ m x, IsSignedAt c m x → ∃ g, (m, toR x, g) ∈ st.sigs
  sigs : ∀ x ∈ st.sigs, x.2.2 ∈ c.sd
section
variable {w : Plant} {pm : MsgTab} {raw : CtrTab} {T : DigTab}
theorem J.sd {st : DetSt} {c : Core Salt Message GoodDigest} (j : J w pm raw T st c) : ∀ y ∈ st.sd, y ∈ c.sd := fun x hx => by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx; exact j.sigs s hs
end
end Proj
end ShrincsGolfCandidate.S2795.Security
