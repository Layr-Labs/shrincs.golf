import ShrincsGolfCandidate.Match.PkRoot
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

noncomputable def guardFrame : Query → Option GuardRead :=
  S2795.Red.decodeBy (fun _ => True) GuardRead.q

theorem guardFrame_q (a : GuardRead) : guardFrame a.q = some a :=
  S2795.Red.decodeBy_eq (fun _ _ _ _ e => GuardRead.q_inj e) trivial

noncomputable def openRead (w : Plant) (t : STree) (q : Query) (visible : Prop) : Option (BitVec 256) :=
  if visible then w.readAt t q else none

/-- A folded leaf is tested if the search read its canonical address.
The tape includes fixed reads, unlike the list of memo keys. -/
def Examined (w : Plant) : Site → Prop
  | s@(.htLeaf l tr ..) =>
    canonicalQuery w.vals s ∈ (treeRun w.vals (w.sr (.ht l tr)) (.ht l tr)).tape
  | _ => True

/-- Only unexamined, canonical folded leaves receive a fresh cell. -/
noncomputable def unused (w : Plant) (q : Query) : Option Site :=
  match frame q with
  | some (s,xs) =>
    if xs = (parents s).map (labelNode w.vals) ∧ ¬ Examined w s then some s else none
  | none => none

noncomputable def refresh (w : Plant) (base : Hash) (q : Query) : BitVec 256 :=
  ((unused w q).map w.av).getD (base q)

/-- Physical first reads, with evaluated incident pairs and selected
guard predecessors masked until the signing history discloses them. -/
noncomputable def openAns (w : Plant) (_raw : CtrTab) (sd : List GoodDigest) (sw : Words) (q : Query) : Option (BitVec 256) :=
  match frame q with
  | some (s, xs) => if xs = (parents s).map (labelNode w.vals) ∧ InOpen sd sw s ∧ Examined w s then some (w.av s) else none
  | none => match nodeFrame q with
    | some c => openRead w c.t q (¬ EarlyNode sd sw c w)
    | none => match rootFrame q with
      | some p => if p = rootPair w.vals w.sr then some w.rt.first else none
      | none => match wotsFrame q with
        | some (f, _, _, _) =>
          (openRead w f.sub q (sw f).isSome).map (shiftAns f.l (parentCarry w.vals w.sr f))
        | none => match rootRepFrame q with
          | some (j, x) => if x = w.rt.input j then some (w.rt.rep j) else none
          | none => match guardFrame q with
            | some a => openRead w (.fts a.pos) q (¬ a.hidden sd w)
            | none => none

theorem openRoot (w : Plant) (raw : CtrTab) (sd : List GoodDigest) (sw : Words) (a b : Node) :
    (openAns w raw sd sw (rootQuery a b)).isSome → (a,b) = rootPair w.vals w.sr := by
  have hn : nodeFrame (rootQuery a b) = none :=
    S2795.Red.decodeBy_none fun _ hc => J8.node_ne_root hc a b
  have hr : rootFrame (rootQuery a b) = some (a,b) := J8.rootFrame_rootQuery (a,b)
  simp only [openAns,J8.frame_root,hn,hr]
  split
  · exact fun _ => ‹_›
  · intro h; cases h

theorem openRep_eq (w : Plant) (raw : CtrTab) (sd : List GoodDigest) (sw : Words)
    (j : Fin 2) (x : BitVec 256) :
    openAns w raw sd sw (rootRepQuery j x) =
      if x = w.rt.input j then some (w.rt.rep j) else none := by
  have hr := J8.rootRepFrame_query j x
  obtain ⟨hf,hn,hp,hw,-⟩ := J8.rootRep_apart hr
  simp only [openAns,hf,hn,hp,hw,hr]

theorem openRep (w : Plant) (raw : CtrTab) (sd : List GoodDigest) (sw : Words)
    (j : Fin 2) (x : BitVec 256) :
    (openAns w raw sd sw (rootRepQuery j x)).isSome → x = w.rt.input j := by
  rw [openRep_eq]
  split
  · exact fun _ => ‹_›
  · intro h; cases h

end

noncomputable def detCall (w : Plant) (raw : CtrTab) (st : DetSt) (q : Query) : OracleComp World (BitVec 256 × DetSt) :=
  match openAns w raw st.sd (st.sw (wordsOf w.vals w.sr raw)) q with
  | some a => pure (a, st)
  | none => (liftM (World.query (.inr q)) : OracleComp World (BitVec 256)) >>= fun y => pure (y, st.record (wordsOf w.vals w.sr raw) q y)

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
