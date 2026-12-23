-- Modified 2026-12-18 by Kasimir to track the paired program and signer history.
-- Modified 2026-12-18 by Kasimir to use paired digest selections and owner-dependent digits.
-- Modified 2026-12-18 by Kasimir for the paired first-layer row and cover test.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.ProgramDefs
import ShrincsGolfCandidate.Match.SaltCore
import ShrincsGolfCandidate.Match.RedBillLaw1
import ShrincsGolfCandidate.Match.RedPkERep
import ShrincsGolfCandidate.S2795.RedHtMain
set_option debug.skipKernelTC true

/-! # `BillDet.lean`, part 1 (`RedBillDet1.lean`) -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769.SaltCore

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

open ShrincsGolfCandidate.S2795 (Choice.digit)

open ShrincsGolfCandidate.S2795.Wire (wireHMsg)

open ShrincsGolfCandidate.S2795.Red (ctrN BIAS finSampler)

open ShrincsGolfCandidate.S2795.Transfer

open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm Adv)

open scoped ENNReal

def AliveAt (W : CWords) (p : HTPos) : Prop := ∀ l, (W (wotsLeafAt l p)).isSome

open Classical in
noncomputable def signedWords (T : Words) (sd : List PairedVerify.Item) : Words := fun w => if ∃ g ∈ sd, w = wotsLeafAt w.l g.pos then T w else none

/-- The search succeeds in the top tree. A failure in any other tree only kills the leaf above (`wordsOf`). -/
def TreesOk (v : CircuitVals) (sr : SrchTab) : Prop := (pairOf v (sr topTree) topTree).isSome

/-- Part of the top sibling that the message digest carries. -/
noncomputable def l3CarryOf (v : CircuitVals) (sr : SrchTab) (lf3 : Nat) : Nat := (authTopStrip (topSib ⟨(pairOf v (sr topTree) topTree).getD default, []⟩ lf3)).2

def guardVal (v : CircuitVals) (pos : PosN) (ow x st : Nat) : Node :=
  if h : ow < 512 ∧ x < 4 ∧ st ≤ 17 then labelNode v (guardLabel pos ⟨ow, h.1⟩ ⟨x, h.2.1⟩ st h.2.2) else 0

/-- Chain value of level `d`, round `r`, that the signature of `g` sends. -/
def staticEdge (v : CircuitVals) (g : PairedVerify.Item) (r d : Nat) : Node :=
  let i := g.c.leaf r / 2 ^ (roundL r - 1 - d) ^^^ 1
  if h : r < 15 ∧ g.owner r < nOwners (posU (posFin g.pos).val) r ∧ d < roundL r ∧ i < 2 ^ (d + 1) then
    labelNode v (edgeLabel (posFin g.pos) ⟨r, h.1⟩ ⟨g.owner r, h.2.1⟩ ⟨d, h.2.2.1⟩ ⟨i, h.2.2.2⟩ (CodeW.capAt (posU (posFin g.pos).val) (g.owner r) r d - g.c.digitAt (posU (posFin g.pos).val) r d) (Nat.sub_le _ _)) else 0

/-- The first three siblings are saved during the search. Use the
selected chain at the step specified by this signature's digit. -/
noncomputable def edgeOut (w : Plant) (g : PairedVerify.Item) (r d : Nat) : Node :=
  if r = 0 ∧ d < 3 then
    let i := g.c.leaf 0 / 2 ^ (roundL 0 - 1 - d) ^^^ 1
    let st := cap 0 d - (g.c.digitsAt g.pos.U 0).getD d 0
    (w.guardAt (posFin g.pos) (g.owner 0) d i st).getD 0
  else staticEdge w.vals g r d

noncomputable def ftsOut (w : Plant) (g : PairedVerify.Item) : FtsOut :=
  let t : STree := .fts (posFin g.pos)
  let nd := fun j i => ((w.selected t (j+3) i).map VT.val).getD 0
  let top := (nd (g.pos.uLog - 1) 0, nd (g.pos.uLog - 1) 1)
  let path := (List.range g.pos.uLog).map fun j => nd j (g.owner 0 / 2^j ^^^ 1)
  let nonce := ((w.input t 0 (8 * g.owner 0 + g.c.leaf 0 / 2)).map Prod.fst).getD 0
  ⟨top, guardVal w.vals (posFin g.pos) (g.owner 14) (g.c.leaf 14) (17 - (g.c.digitsAt g.pos.U 14).getD 2 0),
    (List.range 15).flatMap fun r => (List.range (roundL r)).map (edgeOut w g r), path, nonce⟩

private theorem sib_index_lt (x d : Nat) (hx : x < 16) (hd : d < 3) :
    (x / 2 ^ (roundL 0 - 1 - d) ^^^ 1) < 2 ^ (d+1) := by
  rw [pow_succ, Nat.mul_comm]
  apply S2795.Red.xor_one_lt
  interval_cases d
  · change x / 8 < 2 * 1; omega
  · change x / 4 < 2 * 2; omega
  · change x / 2 < 2 * 4; omega

theorem Seen.staticEdge_eq {sd : List PairedVerify.Item} {sw : Words} {a b : Plant}
    (h : Seen sd sw a b) {g : PairedVerify.Item} (hg : g ∈ sd) (r d : Nat) :
    staticEdge b.vals g r d = staticEdge a.vals g r d := by
  have hh : g.c ∈ hist sd (posFin g.pos).val := ⟨g.pos,rfl,hg⟩
  have ho : ∀ r, CodeW.View.owner (posU (posFin g.pos).val) g.c r = g.owner r :=
    fun r => congrArg (fun U => CodeW.owner U g.ch r) (PkE.posU_nat g.pos)
  unfold staticEdge
  dsimp only
  split
  · exact h.label (.sent (.edge _ _ _ _ _ _ _ ⟨g.c,hh,ho r,by
      dsimp only; rw [show roundL r - (d+1) = roundL r - 1 - d by omega], rfl⟩))
  · rfl

private theorem guard_owner_lt (g : PairedVerify.Item) : g.owner 0 < posU (posFin g.pos).val := by
  change g.owner 0 < posU g.pos.nat
  rw [PkE.posU_nat]
  exact owner_lt_nOwners (U := g.pos.U) (by unfold HTPos.U; positivity) g.ch 0 (by decide)

private theorem guard_known {sd : List PairedVerify.Item} {g : PairedVerify.Item} (hg : g ∈ sd) (d : Nat) :
    CodeW.View.EdgeK (posU (posFin g.pos).val) (hist sd (posFin g.pos).val) 0 (g.owner 0) d
      (g.c.leaf 0 / 2 ^ (roundL 0 - 1 - d) ^^^ 1) (cap 0 d - (g.c.digitsAt g.pos.U 0).getD d 0) := by
  refine .inl ⟨g.c,⟨g.pos,rfl,hg⟩,congrArg (fun U => CodeW.owner U g.ch 0)
    (PkE.posU_nat g.pos),.inr ⟨?_,?_⟩⟩
  · rw [show roundL 0 - (d+1) = roundL 0 - 1 - d by omega]
  · change CodeW.capAt (posU g.pos.nat) (g.owner 0) 0 d - g.c.digitAt (posU g.pos.nat) 0 d ≤ _
    rw [PkE.posU_nat]
    exact le_rfl

theorem Seen.edgeOut_eq {sd : List PairedVerify.Item} {sw : Words} {a b : Plant}
    (h : Seen sd sw a b) {g : PairedVerify.Item} (hg : g ∈ sd) (r d : Nat) :
    edgeOut b g r d = edgeOut a g r d := by
  unfold edgeOut
  split
  · rename_i hr
    have hh : g.c ∈ hist sd (posFin g.pos).val := ⟨g.pos,rfl,hg⟩
    have hi := sib_index_lt (g.c.leaf 0) _ (choice_leaf_lt g.ch (by decide : 0 < 15)) hr.2
    have e := (h.fts (posFin g.pos) ⟨_,hh⟩).2.2 _ _ _ _ (guard_owner_lt g)
      hr.2 hi (Nat.sub_le _ _) (guard_known hg d)
    dsimp only
    rw [e]
  · exact h.staticEdge_eq hg r d

theorem Seen.ftsOut_eq {sd : List PairedVerify.Item} {sw : Words} {a b : Plant}
    (h : Seen sd sw a b) {g : PairedVerify.Item} (hg : g ∈ sd) : ftsOut b g = ftsOut a g := by
  have hh : g.c ∈ hist sd (posFin g.pos).val := ⟨g.pos,rfl,hg⟩
  have hv := h.fts (posFin g.pos) ⟨_,hh⟩
  have eg : guardVal b.vals (posFin g.pos) (g.owner 14) (g.c.leaf 14) (17 - (g.c.digitsAt g.pos.U 14).getD 2 0) =
      guardVal a.vals (posFin g.pos) (g.owner 14) (g.c.leaf 14) (17 - (g.c.digitsAt g.pos.U 14).getD 2 0) := by
    unfold guardVal
    split
    · exact h.label (.sent (.guard _ _ _ _ _ ⟨g.c,hh,congrArg (fun U => CodeW.owner U g.ch 14)
        (PkE.posU_nat g.pos),rfl,rfl⟩))
    · rfl
  have ev : ∀ j i, (b.selected (.fts (posFin g.pos)) (j+3) i).map VT.val =
      (a.selected (.fts (posFin g.pos)) (j+3) i).map VT.val :=
    fun _ _ => hv.1 _ _ (by omega)
  simp only [ftsOut, ev, eg, hv.2.1, funext fun r => funext (h.edgeOut_eq hg r)]

noncomputable def layerOut (w : Plant) (f : WotsLeaf) (x : Nat × List Nat) : LayerOut :=
  let t : STree := .ht f.l f.tree
  let p := (pairA w.vals (w.sr t) t).getD default
  let path := authPath f.l.val f.leaf.val p
  ⟨x.1, path.2, (List.finRange (htL f.l.val)).map fun c => labelNode w.vals (chainLabel f.l f.tree f.leaf c (PairedVerify.NewRow.width f.l.val c.val - 1 - x.2.getD c.val 0) (Nat.sub_le _ _)),
    path.1, if f.l.val = 3 then (0, 0) else nodesOf p⟩

/-- **The signature for salt `r` and digest `g`.** -/
noncomputable def sigOf (w : Plant) (W : CWords) (r : MRVal) (g : PairedVerify.Item) : Sig :=
  encodeSig (mkSig r g.pos (ftsOut w g) fun l => if h : l < 4 then layerOut w (wotsLeafAt ⟨l, h⟩ g.pos) ((W (wotsLeafAt ⟨l, h⟩ g.pos)).getD (0, []))
    else ⟨0, 0, [], [], 0⟩)

/-- Every word in the signed table was actually decoded, including zero digits.
The bound on how many starts are exposed is a separate probabilistic event. -/
theorem signedWords_consistent {v : CircuitVals} {sr : SrchTab} {raw : CtrTab}
    {sd : List PairedVerify.Item} (hs : ∀ g ∈ sd, AliveAt (wordsOf v sr raw) g.pos) :
    SignedConsistent sd (signedWords (wordsOf v sr raw).words sd) where
  ofDigest g hg l := by
    rw [signedWords, if_pos ⟨g,hg,rfl⟩, CWords.words, Option.isSome_map]
    exact hs g hg l
  toDigest w hw := by
    unfold signedWords at hw
    split at hw
    · assumption
    · cases hw
  valid w ds hw := by
    unfold signedWords at hw
    split at hw
    · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hw
      obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨p,_,hp⟩ := Option.bind_eq_some_iff.mp hd
      rw [Bind2.decodeU_eq] at hp
      split at hp
      · rename_i u c e
        split_ifs at hp
        exact Option.some.inj hp ▸ (PairedVerify.decode_spec w.l.isLt e).1
      · cases hp
    · cases hw

theorem Seen.layerOut_eq {sd : List PairedVerify.Item} {sw : Words} {a b : Plant}
    (h : Seen sd sw a b) {f : WotsLeaf} {x : Nat × List Nat}
    (hx : sw f = some x.2) : layerOut b f x = layerOut a f x := by
  have hp : Pub sd sw (.ht f.l f.tree) := .inr ⟨f.leaf, by change (sw f).isSome; rw [hx]; rfl⟩
  have he : ∀ c : Fin (htL f.l.val),
      labelNode b.vals (chainLabel f.l f.tree f.leaf c (PairedVerify.NewRow.width f.l c - 1 - x.2.getD c 0) (Nat.sub_le _ _)) =
      labelNode a.vals (chainLabel f.l f.tree f.leaf c (PairedVerify.NewRow.width f.l c - 1 - x.2.getD c 0) (Nat.sub_le _ _)) :=
    fun c => h.label (.sent (.chain f c _ _ ⟨x.2,hx,rfl⟩))
  unfold layerOut
  dsimp only
  rw [h.htPair _ _ hp,funext he]

/-- At a signed digest, agreement on the four selected words and the
public view suffices for equality of the complete encoded byte string. -/
theorem Seen.sigOf_eq {sd : List PairedVerify.Item} {a b : Plant} {W W' : CWords}
    (h : Seen sd (signedWords W.words sd) a b) {g : PairedVerify.Item} (hg : g ∈ sd)
    (live : AliveAt W g.pos) (same : ∀ l, W' (wotsLeafAt l g.pos) = W (wotsLeafAt l g.pos))
    (r : MRVal) : sigOf b W' r g = sigOf a W r g := by
  unfold sigOf
  rw [h.ftsOut_eq hg]
  apply congrArg encodeSig
  apply congrArg (mkSig r g.pos (ftsOut a g))
  funext l
  split
  · rename_i hl
    rw [same]
    apply h.layerOut_eq
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (live ⟨l,hl⟩)
    rw [signedWords,if_pos ⟨g,hg,rfl⟩,CWords.words,hx]
    rfl
  · rfl

abbrev Signed : Type := Message × MRVal × PairedVerify.Item

abbrev digests (sigs : List Signed) : List PairedVerify.Item := sigs.map fun x => x.2.2

structure DetSt where
  sigs : List Signed
  msgs : List (MRVal × Message × BitVec 256)
  checks : List Check

abbrev DetSt.sd (st : DetSt) : List PairedVerify.Item := digests st.sigs

noncomputable abbrev DetSt.sw (W : CWords) (st : DetSt) : Words := signedWords W.words st.sd

section

open Classical

noncomputable def DetSt.record (W : CWords) (st : DetSt) (q : Query) (y : BitVec 256) : DetSt :=
  match hMsgFrameM q with
  | some (r, m) => { st with msgs := (r, m, y) :: st.msgs }
  | none => if ∃ ch ∈ st.checks, ch.2.2.1 = q then st else { st with checks := (st.sd, st.sw W, q, y) :: st.checks }

noncomputable def DetSt.addSig (st : DetSt) (x : Signed) : DetSt := if x ∈ st.sigs then st else { st with sigs := x :: st.sigs }

/-- Salt and digest of the first live trial on the private stride.
The additive reference game remains separate for relabeling. -/
noncomputable def findM (t3 : Nat → Nat) (W : CWords) (r0 : SaltSeed) (m : Message) : Nat → Nat → OracleComp World (Option (MRVal × PairedVerify.Item))
  | 0, _ => pure none
  | fuel + 1, i => do
    let a ← (liftM (World.query (.inr (wireHMsg (widen (saltAt r0 i)) m))) : OracleComp World (BitVec 256))
    match PairedVerify.target t3 a with
    | none => findM t3 W r0 m fuel (i + 1)
    | some g => if AliveAt W g.pos then pure (some (saltAt r0 i, g)) else findM t3 W r0 m fuel (i + 1)

end

noncomputable def signDone (w : Plant) (raw : CtrTab) (st : DetSt) (m : Message) : Option (MRVal × PairedVerify.Item) → Option Sig × DetSt
  | none => (none, st)
  | some (r, g) => (some (sigOf w (wordsOf w.vals w.sr raw) r g), st.addSig (m, r, g))

noncomputable def detSign (w : Plant) (pm : MsgTab) (raw : CtrTab) (st : DetSt) (m : Message) : OracleComp World (Option Sig × DetSt) :=
  findM (l3CarryOf w.vals w.sr) (wordsOf w.vals w.sr raw) (saltSeed (pm m)) m M_FTS 0 >>= fun o => pure (signDone w raw st m o)

abbrev DetOut (α : Type) : Type := Option (α × Nat × Nat) × DetSt

noncomputable def asForger {α : Type} : OracleComp HashSpec α → OracleComp (World + SigningSpec Sizes69) α :=
  OracleComp.construct pure fun q _ next => (liftM ((World + SigningSpec Sizes69).query (.inl (.inr q))) : OracleComp (World + SigningSpec Sizes69) _) >>= next

/-- The forger, then the verifier on its output. -/
noncomputable def withVerify (adv : Adversary Sizes69) (pk : PublicKey) : OracleComp (World + SigningSpec Sizes69) Unit := adv pk >>= fun
  | none => pure ()
  | some f => asForger (PairedVerify.verifyIdeal pk f.message f.signature) >>= fun _ => pure ()

/-- Some call was bad when it was made. -/
def Struck (w : Plant) (raw : CtrTab) (st : DetSt) : Prop := ∃ ch ∈ st.checks, ch.bad (wordsOf w.vals w.sr raw).words w

/-- A covered digest from a canonical salt and message that no signature used. -/
def HWin (w : Plant) (raw : CtrTab) (st : DetSt) : Prop :=
  ∃ e ∈ st.msgs, e.1.toNat < SALT_P ∧ ∃ g, PairedVerify.target (l3CarryOf w.vals w.sr) e.2.2 = some g ∧ AliveAt (wordsOf w.vals w.sr raw) g.pos ∧ CodeW.View.Route.covered g.pos.U (Bind2.signedAt st.sd g.pos) g.c ∧ ∀ x ∈ st.sigs, ¬ (x.1 = e.2.1 ∧ x.2.1 = e.1)

/-- Sign every message under the same oracle. -/
noncomputable def signsAll (sk : SecretKey) : OracleComp HashSpec Bool :=
  (Finset.univ : Finset Message).toList.foldrM (fun msg ok => (fun s => s.isSome && ok) <$> PairedVerify.NewRow.signEncoded encodeSig sk msg) true

abbrev LOSS : ℚ := 1 / 2 ^ 127

private noncomputable abbrev ofQ (x : ℚ) : ℝ≥0∞ := ENNReal.ofReal (x : ℝ)

set_option exponentiation.threshold 1000 in
theorem loss_le : (1 + ofQ (1 / 2 ^ 80)) * (ofQ (1 / 2 ^ 366) + ofQ (33 / 10 / 2 ^ 130)) + ofQ (1 / 2 ^ 128) ≤ ofQ LOSS := by
  have e1 : (1 : ℝ≥0∞) = ofQ 1 := by simp [ofQ]
  rw [e1]
  unfold ofQ
  rw [← ENNReal.ofReal_add (by norm_num) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  norm_num [LOSS]

end ShrincsGolfCandidate.S2769.Red
