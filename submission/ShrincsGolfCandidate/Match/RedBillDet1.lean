import ShrincsGolfCandidate.Match.RedBillLaw1
import ShrincsGolfCandidate.S2795.RedHtMain

/-! # `BillDet.lean`, part 1 (`RedBillDet1.lean`) -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

open ShrincsGolfCandidate.S2769.Security (cE covL keyCost FailLaw IsKey alive Q_MIN ofQ)

open ShrincsGolfCandidate.S2795 (Choice.digit)

open ShrincsGolfCandidate.S2795.Wire (wireHMsg wireHMsg_inj)

open ShrincsGolfCandidate.S2795.Red (decodeBy decodeBy_eq ctrN BIAS finSampler)

open ShrincsGolfCandidate.S2795.Transfer

open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm Adv)

open scoped ENNReal

abbrev Sizes69 : Sizes := { signature := S_BYTES }

def idealProgram : (p : Program) → Input Sizes69 p → OracleComp HashSpec (Option (Output Sizes69 p))
  | .keygen, sk => some <$> keygenIdeal sk
  | .sign, (sk, msg) => signIdeal sk msg
  | .verify, (msg, pk, sig) => (fun ok => if ok then some () else none) <$> verifyIdeal pk msg sig

def AliveAt (W : CWords) (p : HTPos) : Prop := ∀ l, (W (wotsLeafAt l p)).isSome

open Classical in
noncomputable def signedWords (T : Words) (sd : List GoodDigest) : Words := fun w => if ∃ g ∈ sd, w = wotsLeafAt w.l g.pos then T w else none

/-- The search succeeds in the top tree. A failure in any other tree only kills the leaf above (`wordsOf`). -/
def TreesOk (sr : SrchTab) : Prop := (pairOf (sr topTree) topTree).isSome

/-- Part of the top sibling that the message digest carries. -/
noncomputable def l3CarryOf (sr : SrchTab) (lf3 : Nat) : Nat := (authTopStrip (topSib ⟨(pairOf (sr topTree) topTree).getD default⟩ lf3)).2

def guardVal (v : CircuitVals) (pos : PosN) (ow x st : Nat) : Node :=
  if h : ow < 512 ∧ x < 4 ∧ st ≤ 19 then labelNode v (guardLabel pos ⟨ow, h.1⟩ ⟨x, h.2.1⟩ st h.2.2) else 0

/-- Chain value of level `d`, round `r`, that the signature of `g` sends. -/
def edgeOut (v : CircuitVals) (g : GoodDigest) (r d : Nat) : Node :=
  let i := g.ch.leaf r / 2 ^ (roundL r - 1 - d) ^^^ 1
  if h : r < 15 ∧ g.owner r < nOwners (posU (posFin g.pos).val) r ∧ d < roundL r ∧ i < 2 ^ (d + 1) then
    labelNode v (edgeLabel (posFin g.pos) ⟨r, h.1⟩ ⟨g.owner r, h.2.1⟩ ⟨d, h.2.2.1⟩ ⟨i, h.2.2.2⟩ (cap r d - (g.ch.digits r).getD d 0) (Nat.sub_le _ _)) else 0

noncomputable def ftsOut (w : Plant) (g : GoodDigest) : FtsOut :=
  let t : STree := .fts (posFin g.pos)
  let p := (pairA (w.sr t) t).getD default
  let o := openPair p (route g.pos.uLog (g.owner 0))
  ⟨nodesOf p, guardVal w.vals (posFin g.pos) (g.owner 14) (g.ch.leaf 14) (19 - (g.ch.digits 14).getD 2 0),
    (List.range 15).flatMap fun r => (List.range (roundL r)).map (edgeOut w.vals g r), o.1, o.2⟩

noncomputable def layerOut (w : Plant) (f : WotsLeaf) (x : Nat × List Nat) : LayerOut :=
  let t : STree := .ht f.l f.tree
  let p := (pairA (w.sr t) t).getD default
  let path := authPath f.l.val f.leaf.val p
  ⟨x.1, path.2, (List.finRange (htL f.l.val)).map fun c => labelNode w.vals (chainLabel f.l f.tree f.leaf c (htW f.l.val - 1 - x.2.getD c.val 0) (Nat.sub_le _ _)),
    path.1, if f.l.val = 3 then (0, 0) else nodesOf p⟩

/-- **The signature for salt `r` and digest `g`.** -/
noncomputable def sigOf (w : Plant) (W : CWords) (r : RVal) (g : GoodDigest) : Sig :=
  encodeSig (mkSig r g.pos (ftsOut w g) fun l => if h : l < 4 then layerOut w (wotsLeafAt ⟨l, h⟩ g.pos) ((W (wotsLeafAt ⟨l, h⟩ g.pos)).getD (0, []))
    else ⟨0, 0, [], [], 0⟩)

section

open Classical

end

section

end

abbrev Signed : Type := Message × RVal × GoodDigest

abbrev digests (sigs : List Signed) : List GoodDigest := sigs.map fun x => x.2.2

structure DetSt where
  sigs : List Signed
  msgs : List (RVal × Message × BitVec 256)
  checks : List Check

abbrev DetSt.sd (st : DetSt) : List GoodDigest := digests st.sigs

noncomputable abbrev DetSt.sw (W : CWords) (st : DetSt) : Words := signedWords W.words st.sd

theorem wireHMsg96_inj {r1 r2 : RVal} {m1 m2 : Message} (e : wireHMsg96 r1 m1 = wireHMsg96 r2 m2) : r1 = r2 ∧ m1 = m2 := by
  obtain ⟨h1, h2⟩ := wireHMsg_inj e
  refine ⟨BitVec.eq_of_toNat_eq ?_, h2⟩
  have := congrArg BitVec.toNat h1
  have hlt : 2 ^ R_BITS < 2 ^ 97 := Nat.pow_lt_pow_right (by decide) (by decide)
  simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (r1.isLt.trans hlt), Nat.mod_eq_of_lt (r2.isLt.trans hlt)] at this
  exact this

noncomputable def hMsgFrame96 : Query → Option (RVal × Message) :=
  decodeBy (fun _ => True) fun a : RVal × Message => wireHMsg96 a.1 a.2

theorem hMsgFrame96_wireHMsg96 (r : RVal) (m : Message) : hMsgFrame96 (wireHMsg96 r m) = some (r, m) :=
  decodeBy_eq (P := fun _ => True) (f := fun a : RVal × Message => wireHMsg96 a.1 a.2) (a := (r, m))
    (fun _ _ _ _ h => let ⟨h1, h2⟩ := wireHMsg96_inj h; Prod.ext h1 h2) trivial

section

open Classical

noncomputable def DetSt.record (W : CWords) (st : DetSt) (q : Query) (y : BitVec 256) : DetSt :=
  match hMsgFrame96 q with
  | some (r, m) => { st with msgs := (r, m, y) :: st.msgs }
  | none => if ∃ ch ∈ st.checks, ch.2.2.1 = q then st else { st with checks := (st.sd, st.sw W, q, y) :: st.checks }

noncomputable def DetSt.addSig (st : DetSt) (x : Signed) : DetSt := if x ∈ st.sigs then st else { st with sigs := x :: st.sigs }

/-- Salt and digest of the first good trial. -/
noncomputable def findM (t3 : Nat → Nat) (W : CWords) (r0 : RVal) (m : Message) : Nat → Nat → OracleComp World (Option (RVal × GoodDigest))
  | 0, _ => pure none
  | fuel + 1, i => do
    let a ← (liftM (World.query (.inr (wireHMsg96 (rAt r0 i) m))) : OracleComp World (BitVec 256))
    match decodeHMsgTarget t3 a with
    | none => findM t3 W r0 m fuel (i + 1)
    | some g => if AliveAt W g.pos then pure (some (rAt r0 i, g)) else findM t3 W r0 m fuel (i + 1)

end

noncomputable def signDone (w : Plant) (raw : CtrTab) (st : DetSt) (m : Message) : Option (RVal × GoodDigest) → Option Sig × DetSt
  | none => (none, st)
  | some (r, g) => (some (sigOf w (wordsOf w.sr raw) r g), st.addSig (m, r, g))

noncomputable def detSign (w : Plant) (pm : MsgTab) (raw : CtrTab) (st : DetSt) (m : Message) : OracleComp World (Option Sig × DetSt) :=
  findM (l3CarryOf w.sr) (wordsOf w.sr raw) (rOfAns (pm m)) m M_FTS 0 >>= fun o => pure (signDone w raw st m o)

abbrev DetOut (α : Type) : Type := Option (α × Nat × Nat) × DetSt

noncomputable def asForger {α : Type} : OracleComp HashSpec α → OracleComp (World + SigningSpec Sizes69) α :=
  OracleComp.construct pure fun q _ next => (liftM ((World + SigningSpec Sizes69).query (.inl (.inr q))) : OracleComp (World + SigningSpec Sizes69) _) >>= next

/-- The forger, then the verifier on its output. -/
noncomputable def withVerify (adv : Adversary Sizes69) (pk : PublicKey) : OracleComp (World + SigningSpec Sizes69) Unit := adv pk >>= fun
  | none => pure ()
  | some f => asForger (verifyIdeal pk f.message f.signature) >>= fun _ => pure ()

/-- Some call was bad when it was made. -/
def Struck (w : Plant) (raw : CtrTab) (st : DetSt) : Prop := ∃ ch ∈ st.checks, ch.bad (wordsOf w.sr raw).words w

/-- A covered digest from a salt and message that no signature used. -/
def HWin (w : Plant) (raw : CtrTab) (st : DetSt) : Prop :=
  ∃ e ∈ st.msgs, ∃ g, decodeHMsgTarget (l3CarryOf w.sr) e.2.2 = some g ∧ AliveAt (wordsOf w.sr raw) g.pos ∧ covL st.sd g ∧ ∀ x ∈ st.sigs, ¬ (x.1 = e.2.1 ∧ x.2.1 = e.1)

/-- Sign every message under the same oracle. -/
noncomputable def signsAll (sk : SecretKey) : OracleComp HashSpec Bool :=
  (Finset.univ : Finset Message).toList.foldrM (fun msg ok => (fun s => s.isSome && ok) <$> signIdeal sk msg) true

abbrev LOSS : ℚ := 1 / 2 ^ 127

set_option exponentiation.threshold 1000 in
theorem loss_le : (1 + ofQ (1 / 2 ^ 80)) * (ofQ (1 / 2 ^ 366) + ofQ (33 / 10 / 2 ^ 130)) + ofQ (1 / 2 ^ 128) ≤ ofQ LOSS := by
  have e1 : (1 : ℝ≥0∞) = ofQ 1 := by simp [ofQ]
  rw [e1, ← Security.ofQ_add (by norm_num) (by positivity), ← Security.ofQ_add (by positivity) (by positivity), ← Security.ofQ_mul (by positivity),
    ← Security.ofQ_add (by positivity) (by positivity)]
  exact Security.ofQ_mono (by norm_num [LOSS])

end ShrincsGolfCandidate.S2769.Red
