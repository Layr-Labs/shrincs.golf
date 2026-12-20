-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.RedOverLaw
import ShrincsGolfCandidate.S2795.Budgets
import ShrincsGolfCandidate.S2795.RedDetFact


namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.S2795.Security (covL)
open ShrincsGolfCandidate.S2795.Transfer (shared experiment)
open ShrincsGolfCandidate.S2795.Budgets (Sizes95 idealProgram)
open scoped ENNReal


def rawOf (raw : CtrTab) (f : WotsLeaf) (c : Nat) : BitVec 256 := raw f (ctrN c)
def wordsOf (raw : CtrTab) : CWords := fun f => searchRaw f.l.val (rawOf raw f)

structure DetSt where
  sigs : List Signed
  msgs : List (RVal × Message × BitVec 256)
  checks : List Check

abbrev DetSt.sd (st : DetSt) : List GoodDigest := digests st.sigs
noncomputable abbrev DetSt.sw (raw : CtrTab) (st : DetSt) : Words := signedWords (wordsOf raw).words st.sd

section
open Classical

noncomputable def openAns (v : CircuitVals) (raw : CtrTab) (sd : List GoodDigest) (sw : Words) (q : Query) : Option (BitVec 256) :=
  match frame q with
  | some (s, xs) => if xs = (parents s).map (labelNode v) ∧ MidDisclosed sd sw s then some (callAns v s 0) else none
  | none => match repFrame q with
    | some (s, i, x) => if x = callAns v s i ∧ MidDisclosed sd sw s then some (callAns v s (i + 1)) else none
    | none => match wotsFrame q with
      | some (f, c, lt, rt) => if (sw f).isSome ∧ (lt, rt) = msgPair v f ∧ Reads f.l.val (rawOf raw f) c then
          some (shiftAns f.l (auth0CarryOf v f) (rawOf raw f c)) else none
      | none => none

noncomputable def DetSt.record (raw : CtrTab) (st : DetSt) (q : Query) (y : BitVec 256) : DetSt :=
  match hMsgFrame q with
  | some (r, m) => { st with msgs := (r, m, y) :: st.msgs }
  | none => if ∃ ch ∈ st.checks, ch.2.2.1 = q then st else { st with checks := (st.sd, st.sw raw, q, y) :: st.checks }

noncomputable def DetSt.addSig (st : DetSt) (x : Signed) : DetSt := if x ∈ st.sigs then st else { st with sigs := x :: st.sigs }

noncomputable def findM (t3 : Nat → Nat) (W : CWords) (r0 : RVal) (m : Message) : Nat → Nat → OracleComp World (Option (RVal × GoodDigest))
  | 0, _ => pure none
  | fuel + 1, i => do
    let a ← (liftM (World.query (.inr (wireHMsg (rAt r0 i) m))) : OracleComp World (BitVec 256))
    match decodeHMsgTarget t3 a with
    | none => findM t3 W r0 m fuel (i + 1)
    | some g => if AliveAt W g.pos then pure (some (rAt r0 i, g)) else findM t3 W r0 m fuel (i + 1)
end


noncomputable def detCall (w : Plant) (raw : CtrTab) (st : DetSt) (q : Query) : OracleComp World (BitVec 256 × DetSt) :=
  match openAns w.vals raw st.sd (st.sw raw) q with
  | some a => pure (a, st)
  | none => (liftM (World.query (.inr q)) : OracleComp World (BitVec 256)) >>= fun y => pure (y, st.record raw q y)

noncomputable def signDone (w : Plant) (raw : CtrTab) (st : DetSt) (m : Message) : Option (RVal × GoodDigest) → Option Sig × DetSt
  | none => (none, st)
  | some (r, g) => (some (sigOf w.vals (wordsOf raw) r g), st.addSig (m, r, g))

noncomputable def detSign (w : Plant) (pm : MsgTab) (raw : CtrTab) (st : DetSt) (m : Message) : OracleComp World (Option Sig × DetSt) :=
  findM (l3CarryOf w.vals) (wordsOf raw) (rOfAns (pm m)) m M_FTS 0 >>= fun o => pure (signDone w raw st m o)

abbrev DetOut (α : Type) : Type := Option (α × Nat × Nat) × DetSt

noncomputable def detRun (w : Plant) (pm : MsgTab) (raw : CtrTab) {α : Type} : OracleComp (World + SigningSpec Sizes95) α →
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

noncomputable def asForger {α : Type} : OracleComp HashSpec α → OracleComp (World + SigningSpec Sizes95) α :=
  OracleComp.construct pure fun q _ next => (liftM ((World + SigningSpec Sizes95).query (.inl (.inr q))) : OracleComp (World + SigningSpec Sizes95) _) >>= next

noncomputable def verifyAfter (pk : PublicKey) : Option (Forgery Sizes95) → OracleComp (World + SigningSpec Sizes95) Unit
  | none => pure ()
  | some f => asForger (verifyIdeal pk f.message f.signature) >>= fun _ => pure ()
noncomputable def withVerify (adv : Adversary Sizes95) (pk : PublicKey) : OracleComp (World + SigningSpec Sizes95) Unit := adv pk >>= verifyAfter pk

noncomputable def detGame (w : Plant) (pm : MsgTab) (raw : CtrTab) (Q : Nat) (adv : Adversary Sizes95) : OracleComp World DetSt :=
  Prod.snd <$> detRun w pm raw (withVerify adv (pkRootOf (w.av topRootSite))) Q LIFETIME ⟨[], [], []⟩


def CheckBad (w : Plant) (raw : CtrTab) (st : DetSt) : Prop := ∃ ch ∈ st.checks, queryBad (wordsOf raw).words ch.1 ch.2.1 ch.2.2.1 ch.2.2.2 w

def Struck (w : Plant) (raw : CtrTab) (st : DetSt) : Prop :=
  CheckBad w raw st ∨ ∃ s, RepWin w.vals (repFirstOf st.checks) (repMidOf st.checks) s

def HWin (w : Plant) (raw : CtrTab) (st : DetSt) : Prop :=
  ∃ e ∈ st.msgs, ∃ g, decodeHMsgTarget (l3CarryOf w.vals) e.2.2 = some g ∧ AliveAt (wordsOf raw) g.pos ∧ covL st.sd g ∧
    ∀ x ∈ st.sigs, ¬ (x.1 = e.2.1 ∧ x.2.1 = e.1)

def DetWin (w : Plant) (raw : CtrTab) (st : DetSt) : Prop := Struck w raw st ∨ HWin w raw st

noncomputable def detExp (Q : Nat) (adv : Adversary Sizes95) : ProbComp (Plant × CtrTab × DetSt) := do
  let w ← $ᵗ Plant
  let pm ← $ᵗ MsgTab
  let raw ← $ᵗ CtrTab
  let st ← (simulateQ shared (detGame w pm raw Q adv)).run' ∅
  return (w, raw, st)

def SignerCap (ε : ℝ≥0∞) : Prop := ∀ sk, Pr[= false | withRandomOracle (Budgets.signsAll sk)] ≤ ε

def RealLeDet (ε : ℝ≥0∞) : Prop := ∀ (adv : Adversary Sizes95) (Q : Nat),
  Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤ BIAS * Pr[fun x => DetWin x.1 x.2.1 x.2.2 | detExp Q adv] + ε


section
variable (w : Plant) (pm : MsgTab) (raw : CtrTab) {α β : Type} (rem srem : Nat) (st : DetSt)

theorem detRun_pure (a : α) : detRun w pm raw (pure a) rem srem st = pure (some (a, rem, srem), st) := rfl
theorem detRun_coin (c : unifSpec.Domain) (k : unifSpec.Range c → OracleComp (World + SigningSpec Sizes95) α) :
    detRun w pm raw ((liftM ((World + SigningSpec Sizes95).query (.inl (.inl c))) : OracleComp (World + SigningSpec Sizes95) _) >>= k) rem srem st =
      (liftM (World.query (.inl c)) : OracleComp World _) >>= fun x => detRun w pm raw (k x) rem srem st := rfl
theorem detRun_hash_zero (q : Query) (k : BitVec 256 → OracleComp (World + SigningSpec Sizes95) α) :
    detRun w pm raw ((liftM ((World + SigningSpec Sizes95).query (.inl (.inr q))) : OracleComp (World + SigningSpec Sizes95) _) >>= k) 0 srem st =
      pure (none, st) := rfl
theorem detRun_hash (q : Query) (k : BitVec 256 → OracleComp (World + SigningSpec Sizes95) α) :
    detRun w pm raw ((liftM ((World + SigningSpec Sizes95).query (.inl (.inr q))) : OracleComp (World + SigningSpec Sizes95) _) >>= k) (rem + 1) srem st =
      detCall w raw st q >>= fun p => detRun w pm raw (k p.1) rem srem p.2 := rfl
theorem detRun_sign (m : Message) (k : Option Sig → OracleComp (World + SigningSpec Sizes95) α) :
    detRun w pm raw ((liftM ((World + SigningSpec Sizes95).query (.inr m)) : OracleComp (World + SigningSpec Sizes95) _) >>= k) (rem + 1) (srem + 1) st =
      detSign w pm raw st m >>= fun p => detRun w pm raw (k p.1) rem srem p.2 := rfl
theorem detRun_sign_stop (m : Message) (k : Option Sig → OracleComp (World + SigningSpec Sizes95) α) (h : rem = 0 ∨ srem = 0) :
    detRun w pm raw ((liftM ((World + SigningSpec Sizes95).query (.inr m)) : OracleComp (World + SigningSpec Sizes95) _) >>= k) rem srem st =
      pure (none, st) := by
  rcases h with rfl | rfl
  · rfl
  · cases rem <;> rfl
end

end ShrincsGolfCandidate.S2795.Red
