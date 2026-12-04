import ShrincsGolfCandidate.Bgs4.WidthPublic
import ShrincsGolfCandidate.Bgs4.WidthFlagsClean
import ShrincsGolfCandidate.Bgs4.WidthEval
import ShrincsGolfCandidate.Bgs4.WidthBudget.ProjectedComplete

namespace ShrincsGolfCandidate.Bgs4.WidthSigner
open ShrincsGolf OracleComp OracleSpec Wire Scheme Codebook Security.Circuit
open WidthBudget (signLayers rawPlan)
open WidthPublic (signPlan)
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
set_option exponentiation.threshold 30000

abbrev Words := Fin D_LAYERS → WotsDigits
abbrev Counters := Fin D_LAYERS → Nat

def suffix (cw : Words) : Nat → List Bool
  | 0 => []
  | n+1 =>
    let l : Fin D_LAYERS := ⟨D_LAYERS-(n+1),by unfold D_LAYERS;omega⟩
    WidthFlags.ht l.val (cw l) ++ suffix cw n

def Digests (h : Hash) (v : CircuitVals) (pos : Fin (2^H_TOTAL)) (cs : Counters) (cw : Words) : Prop :=
  ∀ l : Fin D_LAYERS,
    let w := wotsLeafOfPos l pos
    evalWithAnswerFn h (searchLoop (fun c => wireHWots l.val w.tree.val w.leaf.val c (v.nv (honestMsgSite w)))
      (WidthBook.decode l.val) (htMaxCtr l.val) 0) = some (cs l,cw l)

theorem valid {h v pos cs cw} (hd : Digests h v pos cs cw) (l : Fin D_LAYERS) :
    WidthBook.valid l.val (cw l) :=
  ((WidthBook.some_iff _ _ _).mp ((evalWithAnswerFn_searchLoop_some _ _ _ _ _ _ _ (hd l)).2.2)).2

def At (v : CircuitVals) (pos : Fin (2^H_TOTAL)) (idx rp : Nat) (root : Node) : Prop :=
  ∀ i : Fin D_LAYERS, i.val=idx →
    rp=pos.val/2^htBitOffset i.val ∧ root=v.nv (honestMsgSite (wotsLeafOfPos i pos))

theorem layers (h : Hash) (sk : BitVec 128) (v : CircuitVals)
    (hag : AgreesOnCircuit (WidthProjected.hash h) sk v)
    (pos : Fin (2^H_TOTAL)) (cs : Counters) (cw : Words) (hd : Digests h v pos cs cw) :
    ∀ rem rp root acc fs, rem≤D_LAYERS → At v pos (D_LAYERS-rem) rp root →
      evalWithAnswerFn h (signLayers signPlan sk rem rp root (acc,fs)) =
        (evalWithAnswerFn h (signLayers rawPlan sk rem rp root acc)).map (fun a => (a,fs++suffix cw rem)) := by
  intro rem
  induction rem with
  | zero => intros; simp [signLayers,suffix]
  | succ n ih =>
    intro rp root acc fs hr hAt
    let l : Fin D_LAYERS := ⟨D_LAYERS-(n+1),by unfold D_LAYERS;omega⟩
    let w := wotsLeafOfPos l pos
    obtain ⟨ep,er⟩ := hAt l rfl
    have et : rp/2^htHeight l.val = w.tree.val := ep ▸ ht_remPos_div l.val pos.val
    have ef : rp%2^htHeight l.val = w.leaf.val := ep ▸ ht_remPos_mod l.val pos.val
    let res := evalWithAnswerFn h (rawPlan.tree sk l.val w.tree.val w.leaf.val (cw l))
    have eroot : res.1 = v.nv (htTreeLabel l w.tree (htHeight l.val) 0 le_rfl (by simp)) := by
      change (evalWithAnswerFn h (WidthProjected.run (treehashM sk l.val w.tree.val (some w.leaf.val) (some (htVf (cw l))) (htHeight l.val) 0))).1=_
      rw [WidthAction.eval_run]
      exact (eval_treehashM_ht_honest hag l w.tree (some w.leaf.val) (some (htVf (cw l)))
        (htVf_validSaveV (valid hd l).1) _ le_rfl 0 (by simp)).1
    have hnext : At v pos (D_LAYERS-n) w.tree.val res.1 := by
      intro i ei
      have ei' : i.val=l.val+1 := by dsimp only [l];omega
      have hlt : l.val<3 := by have := i.isLt; unfold D_LAYERS at this;omega
      refine ⟨?_,?_⟩
      · change htTree l.val pos.val = pos.val / 2 ^ htBitOffset i.val
        rw [ei'];exact ht_remPos_next _ hlt _
      · have ieq : i = ⟨l.val+1,by unfold D_LAYERS;omega⟩ := Fin.ext ei'
        rw [ieq,honestMsgSite_wotsLeafOfPos_succ _ hlt,eroot]
        exact congrArg v.nv (htTreeLabel_top l w.tree)
    have search : evalWithAnswerFn h (searchLoop (fun c => wireHWots l.val (rp/2^htHeight l.val)
        (rp%2^htHeight l.val) c root) (WidthBook.decode l.val) (htMaxCtr l.val) 0) = some (cs l,cw l) := by
      rw [et,ef,er];exact hd l
    simp only [signLayers,evalWithAnswerFn_bind,show signPlan.decode = WidthBook.decode from rfl,
      show rawPlan.decode = WidthBook.decode from rfl]
    rw [search]
    simp only [evalWithAnswerFn_bind]
    rw [et,ef]
    simpa only [signPlan, suffix, List.append_assoc] using
      (ih w.tree.val res.1 (rawPlan.add acc l.val (cs l) (cw l) res.2.2 res.2.1)
        (fs++WidthFlags.ht l.val (cw l)) (by omega) hnext)


def salt (h : Hash) (sk : SecretKey) (msg : Message) := (h (wirePrfMsg (skPrfOf sk) msg)).extractLsb' 0 128

def MessageDigest (h : Hash) (sk : SecretKey) (msg : Message) (f : Nat) (gd : GoodDigest) : Prop :=
  evalWithAnswerFn h (searchLoop (fun c => wireHMsg c (salt h sk msg) msg) decodeHMsg M_FTS 0) = some (f,gd)

def position (gd : GoodDigest) : Fin (2^H_TOTAL) := ⟨gd.pos.toNat,gd.pos.isLt⟩

private theorem finish (r : BitVec 128) (f : Nat) (gd : GoodDigest) (m : List Bool)
    (o : Option WidthBudget.Store) :
    ((o.map (fun a => (a,m))) >>= signPlan.finish r f gd) =
      ((o >>= rawPlan.finish r f gd) >>= WidthWire.pack m) := by
  cases o <;> rfl

theorem emit (h : Hash) (sk : SecretKey) (msg : Message) (v : CircuitVals)
    (hag : AgreesOnCircuit (WidthProjected.hash h) (skSeedOf sk) v)
    (f : Nat) (gd : GoodDigest) (cs : Counters) (cw : Words)
    (hm : MessageDigest h sk msg f gd) (hd : Digests h v (position gd) cs cw)
    (long : WidthWire.Long) (hs : evalWithAnswerFn h (WidthProjected.sign (sk,msg))=some long) :
    evalWithAnswerFn h (WidthPublic.sign (sk,msg)) = WidthWire.pack (WidthFlags.mask gd cw) long := by
  rw [WidthBudget.projected_sign_eq] at hs
  let seed := skSeedOf sk
  let root := v.nv (forestRootSite (position gd))
  let acc : WidthBudget.Store := (canonicalBgsFtsNodes v gd,[])
  have fraw : evalWithAnswerFn h (rawPlan.forest seed gd) = (root,acc) := by
    simp only [rawPlan,evalWithAnswerFn_bind,WidthAction.eval_run,evalWithAnswerFn_pure]
    have b := eval_bgsSignFtsM_honest hag gd
    change evalWithAnswerFn (WidthAction.hash WidthProjected.wots h) (bgsSignFtsM seed gd) = _ at b
    rw [b];rfl
  have fpub : evalWithAnswerFn h (signPlan.forest seed gd) = (root,acc,WidthFlags.forest gd) := by
    simp only [signPlan,evalWithAnswerFn_bind,fraw];rfl
  have hat : At v (position gd) (D_LAYERS-D_LAYERS) gd.pos.toNat root := by
    intro i ei
    have ie : i=⟨0,by decide⟩ := Fin.ext (by simpa only [Nat.sub_self] using ei)
    rw [ie,honestMsgSite_wotsLeafOfPos_zero]
    exact ⟨by simp [htBitOffset,position],rfl⟩
  have loop := layers h seed v hag (position gd) cs cw hd D_LAYERS gd.pos.toNat root acc (WidthFlags.forest gd) le_rfl hat
  have em : WidthFlags.forest gd++suffix cw D_LAYERS=WidthFlags.mask gd cw := rfl
  rw [em] at loop
  unfold MessageDigest salt at hm
  simp only [WidthPublic.sign,WidthBudget.sign,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,hm] at hs ⊢
  change (match evalWithAnswerFn h (rawPlan.forest seed gd) with
    | (rr,aa) => _) = some long at hs
  change (match evalWithAnswerFn h (signPlan.forest seed gd) with
    | (rr,aa) => _) = _
  rw [fraw] at hs
  rw [fpub]
  simp only [evalWithAnswerFn_pure] at hs ⊢
  rw [loop,finish,hs] <;> rfl

#print axioms layers
#print axioms emit
end ShrincsGolfCandidate.Bgs4.WidthSigner
