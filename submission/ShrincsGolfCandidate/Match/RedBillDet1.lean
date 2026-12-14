import ShrincsGolfCandidate.Match.ProgramDefs
import ShrincsGolfCandidate.Match.SaltCore
import ShrincsGolfCandidate.Match.RedBillLaw1
import ShrincsGolfCandidate.Match.RedPkERep
import ShrincsGolfCandidate.S2795.RedHtMain

/-! # `BillDet.lean`, part 1 (`RedBillDet1.lean`) -/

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

def AliveAt (W : CWords) (p : HTPos) : Prop := ∀ l, (W (wotsLeafAt l p)).isSome

open Classical in
noncomputable def signedWords (T : Words) (sd : List GoodDigest) : Words := fun w => if ∃ g ∈ sd, w = wotsLeafAt w.l g.pos then T w else none

/-- The search succeeds in the top tree. A failure in any other tree only kills the leaf above (`wordsOf`). -/
def TreesOk (v : CircuitVals) (sr : SrchTab) : Prop := (pairOf v (sr topTree) topTree).isSome

/-- Part of the top sibling that the message digest carries. -/
noncomputable def l3CarryOf (v : CircuitVals) (sr : SrchTab) (lf3 : Nat) : Nat := (authTopStrip (topSib ⟨(pairOf v (sr topTree) topTree).getD default, []⟩ lf3)).2

def guardVal (v : CircuitVals) (pos : PosN) (ow x st : Nat) : Node :=
  if h : ow < 512 ∧ x < 4 ∧ st ≤ 19 then labelNode v (guardLabel pos ⟨ow, h.1⟩ ⟨x, h.2.1⟩ st h.2.2) else 0

/-- Chain value of level `d`, round `r`, that the signature of `g` sends. -/
def staticEdge (v : CircuitVals) (g : GoodDigest) (r d : Nat) : Node :=
  let i := g.ch.leaf r / 2 ^ (roundL r - 1 - d) ^^^ 1
  if h : r < 15 ∧ g.owner r < nOwners (posU (posFin g.pos).val) r ∧ d < roundL r ∧ i < 2 ^ (d + 1) then
    labelNode v (edgeLabel (posFin g.pos) ⟨r, h.1⟩ ⟨g.owner r, h.2.1⟩ ⟨d, h.2.2.1⟩ ⟨i, h.2.2.2⟩ (cap r d - (g.ch.digits r).getD d 0) (Nat.sub_le _ _)) else 0

/-- The first two siblings are saved during the search. Use the
selected chain at the step specified by this signature's digit. -/
noncomputable def edgeOut (w : Plant) (g : GoodDigest) (r d : Nat) : Node :=
  if r = 0 ∧ d < 2 then
    let i := g.ch.leaf 0 / 2 ^ (roundL 0 - 1 - d) ^^^ 1
    let st := cap 0 d - (g.ch.digits 0).getD d 0
    (w.guardAt (posFin g.pos) (g.owner 0) d i st).getD 0
  else staticEdge w.vals g r d

noncomputable def ftsOut (w : Plant) (g : GoodDigest) : FtsOut :=
  let t : STree := .fts (posFin g.pos)
  let nd := fun j i => ((w.selected t (j+2) i).map VT.val).getD 0
  let top := (nd (g.pos.uLog - 1) 0, nd (g.pos.uLog - 1) 1)
  let path := (List.range g.pos.uLog).map fun j => nd j (g.owner 0 / 2^j ^^^ 1)
  let nonce := ((w.input t 0 (4 * g.owner 0 + g.ch.leaf 0 / 4)).map Prod.fst).getD 0
  ⟨top, guardVal w.vals (posFin g.pos) (g.owner 14) (g.ch.leaf 14) (19 - (g.ch.digits 14).getD 2 0),
    (List.range 15).flatMap fun r => (List.range (roundL r)).map (edgeOut w g r), path, nonce⟩

private theorem sib_index_lt (x d : Nat) (hx : x < 16) (hd : d < 2) :
    (x / 2 ^ (roundL 0 - 1 - d) ^^^ 1) < 2 ^ (d+1) := by
  rw [pow_succ, Nat.mul_comm]
  apply S2795.Red.xor_one_lt
  interval_cases d
  · change x / 8 < 2 * 1; omega
  · change x / 4 < 2 * 2; omega

theorem Seen.staticEdge_eq {sd : List GoodDigest} {sw : Words} {a b : Plant}
    (h : Seen sd sw a b) {g : GoodDigest} (hg : g ∈ sd) (r d : Nat) :
    staticEdge b.vals g r d = staticEdge a.vals g r d := by
  have hh : g.ch ∈ hist sd (posFin g.pos).val := ⟨g.pos,rfl,hg⟩
  have ho : ∀ r, owner (posU (posFin g.pos).val) g.ch r = g.owner r :=
    fun r => congrArg (fun U => CodeW.owner U g.ch r) (PkE.posU_nat g.pos)
  unfold staticEdge
  dsimp only
  split
  · exact h.label (.sent (.edge _ _ _ _ _ _ _ ⟨g.ch,hh,ho r,by
      dsimp only; rw [show roundL r - (d+1) = roundL r - 1 - d by omega], rfl⟩))
  · rfl

private theorem guard_owner_lt (g : GoodDigest) : g.owner 0 < posU (posFin g.pos).val := by
  change g.owner 0 < posU g.pos.nat
  rw [PkE.posU_nat]
  exact owner_lt_nOwners (U := g.pos.U) (by unfold HTPos.U; positivity) g.ch 0 (by decide)

private theorem guard_known {sd : List GoodDigest} {g : GoodDigest} (hg : g ∈ sd) (d : Nat) :
    EdgeK (posU (posFin g.pos).val) (hist sd (posFin g.pos).val) 0 (g.owner 0) d
      (g.ch.leaf 0 / 2 ^ (roundL 0 - 1 - d) ^^^ 1) (cap 0 d - (g.ch.digits 0).getD d 0) := by
  refine .inl ⟨g.ch,⟨g.pos,rfl,hg⟩,congrArg (fun U => CodeW.owner U g.ch 0)
    (PkE.posU_nat g.pos),.inr ⟨?_,le_rfl⟩⟩
  rw [show roundL 0 - (d+1) = roundL 0 - 1 - d by omega]

theorem Seen.edgeOut_eq {sd : List GoodDigest} {sw : Words} {a b : Plant}
    (h : Seen sd sw a b) {g : GoodDigest} (hg : g ∈ sd) (r d : Nat) :
    edgeOut b g r d = edgeOut a g r d := by
  unfold edgeOut
  split
  · rename_i hr
    have hh : g.ch ∈ hist sd (posFin g.pos).val := ⟨g.pos,rfl,hg⟩
    have hi := sib_index_lt _ _ (choice_leaf_lt g.ch (by decide : 0 < 15)) hr.2
    have e := (h.fts (posFin g.pos) ⟨_,hh⟩).2.2 _ _ _ _ (guard_owner_lt g)
      hr.2 hi (Nat.sub_le _ _) (guard_known hg d)
    dsimp only
    rw [e]
  · exact h.staticEdge_eq hg r d

theorem Seen.ftsOut_eq {sd : List GoodDigest} {sw : Words} {a b : Plant}
    (h : Seen sd sw a b) {g : GoodDigest} (hg : g ∈ sd) : ftsOut b g = ftsOut a g := by
  have hh : g.ch ∈ hist sd (posFin g.pos).val := ⟨g.pos,rfl,hg⟩
  have hv := h.fts (posFin g.pos) ⟨_,hh⟩
  have eg : guardVal b.vals (posFin g.pos) (g.owner 14) (g.ch.leaf 14) (19 - (g.ch.digits 14).getD 2 0) =
      guardVal a.vals (posFin g.pos) (g.owner 14) (g.ch.leaf 14) (19 - (g.ch.digits 14).getD 2 0) := by
    unfold guardVal
    split
    · exact h.label (.sent (.guard _ _ _ _ _ ⟨g.ch,hh,congrArg (fun U => CodeW.owner U g.ch 14)
        (PkE.posU_nat g.pos),rfl,rfl⟩))
    · rfl
  have ev : ∀ j i, (b.selected (.fts (posFin g.pos)) (j+2) i).map VT.val =
      (a.selected (.fts (posFin g.pos)) (j+2) i).map VT.val :=
    fun _ _ => hv.1 _ _ (by omega)
  simp only [ftsOut, ev, eg, hv.2.1, funext fun r => funext (h.edgeOut_eq hg r)]

noncomputable def layerOut (w : Plant) (f : WotsLeaf) (x : Nat × List Nat) : LayerOut :=
  let t : STree := .ht f.l f.tree
  let p := (pairA w.vals (w.sr t) t).getD default
  let path := authPath f.l.val f.leaf.val p
  ⟨x.1, path.2, (List.finRange (htL f.l.val)).map fun c => labelNode w.vals (chainLabel f.l f.tree f.leaf c (htW f.l.val - 1 - x.2.getD c.val 0) (Nat.sub_le _ _)),
    path.1, if f.l.val = 3 then (0, 0) else nodesOf p⟩

/-- **The signature for salt `r` and digest `g`.** -/
noncomputable def sigOf (w : Plant) (W : CWords) (r : MRVal) (g : GoodDigest) : Sig :=
  encodeSig (mkSig r g.pos (ftsOut w g) fun l => if h : l < 4 then layerOut w (wotsLeafAt ⟨l, h⟩ g.pos) ((W (wotsLeafAt ⟨l, h⟩ g.pos)).getD (0, []))
    else ⟨0, 0, [], [], 0⟩)

abbrev Signed : Type := Message × MRVal × GoodDigest

abbrev digests (sigs : List Signed) : List GoodDigest := sigs.map fun x => x.2.2

structure DetSt where
  sigs : List Signed
  msgs : List (MRVal × Message × BitVec 256)
  checks : List Check

abbrev DetSt.sd (st : DetSt) : List GoodDigest := digests st.sigs

noncomputable abbrev DetSt.sw (W : CWords) (st : DetSt) : Words := signedWords W.words st.sd

section

open Classical

noncomputable def DetSt.record (W : CWords) (st : DetSt) (q : Query) (y : BitVec 256) : DetSt :=
  match hMsgFrameM q with
  | some (r, m) => { st with msgs := (r, m, y) :: st.msgs }
  | none => if ∃ ch ∈ st.checks, ch.2.2.1 = q then st else { st with checks := (st.sd, st.sw W, q, y) :: st.checks }

noncomputable def DetSt.addSig (st : DetSt) (x : Signed) : DetSt := if x ∈ st.sigs then st else { st with sigs := x :: st.sigs }

/-- Salt and digest of the first good trial. -/
noncomputable def findM (t3 : Nat → Nat) (W : CWords) (r0 : MRVal) (m : Message) : Nat → Nat → OracleComp World (Option (MRVal × GoodDigest))
  | 0, _ => pure none
  | fuel + 1, i => do
    let a ← (liftM (World.query (.inr (wireHMsg (widen (rAtM r0 i)) m))) : OracleComp World (BitVec 256))
    match decodeHMsgTarget t3 a with
    | none => findM t3 W r0 m fuel (i + 1)
    | some g => if AliveAt W g.pos then pure (some (rAtM r0 i, g)) else findM t3 W r0 m fuel (i + 1)

end

noncomputable def signDone (w : Plant) (raw : CtrTab) (st : DetSt) (m : Message) : Option (MRVal × GoodDigest) → Option Sig × DetSt
  | none => (none, st)
  | some (r, g) => (some (sigOf w (wordsOf w.vals w.sr raw) r g), st.addSig (m, r, g))

noncomputable def detSign (w : Plant) (pm : MsgTab) (raw : CtrTab) (st : DetSt) (m : Message) : OracleComp World (Option Sig × DetSt) :=
  findM (l3CarryOf w.vals w.sr) (wordsOf w.vals w.sr raw) (rOfAnsM (pm m)) m M_FTS 0 >>= fun o => pure (signDone w raw st m o)

abbrev DetOut (α : Type) : Type := Option (α × Nat × Nat) × DetSt

noncomputable def asForger {α : Type} : OracleComp HashSpec α → OracleComp (World + SigningSpec Sizes69) α :=
  OracleComp.construct pure fun q _ next => (liftM ((World + SigningSpec Sizes69).query (.inl (.inr q))) : OracleComp (World + SigningSpec Sizes69) _) >>= next

/-- The forger, then the verifier on its output. -/
noncomputable def withVerify (adv : Adversary Sizes69) (pk : PublicKey) : OracleComp (World + SigningSpec Sizes69) Unit := adv pk >>= fun
  | none => pure ()
  | some f => asForger (verifyIdeal pk f.message f.signature) >>= fun _ => pure ()

/-- Some call was bad when it was made. -/
def Struck (w : Plant) (raw : CtrTab) (st : DetSt) : Prop := ∃ ch ∈ st.checks, ch.bad (wordsOf w.vals w.sr raw).words w

/-- A covered digest from a salt and message that no signature used. -/
def HWin (w : Plant) (raw : CtrTab) (st : DetSt) : Prop :=
  ∃ e ∈ st.msgs, ∃ g, decodeHMsgTarget (l3CarryOf w.vals w.sr) e.2.2 = some g ∧ AliveAt (wordsOf w.vals w.sr raw) g.pos ∧ covL st.sd g ∧ ∀ x ∈ st.sigs, ¬ (x.1 = e.2.1 ∧ x.2.1 = e.1)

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
