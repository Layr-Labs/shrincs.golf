import ShrincsGolfCandidate.Bgs4.WidthSegments
import ShrincsGolfCandidate.Bgs4.WidthLongPath

namespace ShrincsGolfCandidate.Bgs4.WidthPublic
open ShrincsGolf OracleComp OracleSpec Wire Codebook Scheme Security.Circuit
local instance : NeZero D_LAYERS := ⟨by decide⟩

abbrev posOf (gd : GoodDigest) : Fin (2^H_TOTAL) := ⟨gd.pos.toNat,gd.pos.isLt⟩
def beforeRoot (v : CircuitVals) (pos : Fin (2^H_TOTAL)) (l : Fin D_LAYERS) : Node :=
  v.nv (honestMsgSite (wotsLeafOfPos l pos))
def afterRoot (v : CircuitVals) (pos : Fin (2^H_TOTAL)) (l : Fin D_LAYERS) : Node :=
  let w := wotsLeafOfPos l pos
  v.nv (htTreeLabel l w.tree (htHeight l.val) 0 le_rfl (by simp))

theorem forest_correct {h : Hash} {seed : BitVec 128} {v : CircuitVals} (hag : AgreesOnCircuit h seed v)
    (gd : GoodDigest) (cw : Fin D_LAYERS → WotsDigits) :
    evalWithAnswerFn h (bgsVerifyFtsM gd (canonicalSigNodes v gd cw)) = beforeRoot v (posOf gd) 0 := by
  have spec := evalWithAnswerFn_bgsSignFtsM_spec h seed gd
  rw [eval_bgsSignFtsM_honest hag gd] at spec
  have len := spec.2.1
  change _ = v.nv (honestMsgSite (wotsLeafOfPos ⟨0, by decide⟩ (posOf gd)))
  rw [honestMsgSite_wotsLeafOfPos_zero]
  apply spec.2.2
  intro k hk
  change (canonicalBgsFtsNodes v gd ++ _).getD k.val 0 = _
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left (len.symm ▸ hk)]

private theorem equivalent_chains (v : CircuitVals) (l : Fin D_LAYERS) (tr lf) (cw : WotsDigits) :
    htSavedChainsOfFn v l tr lf (htVf cw) = htSavedChains v l tr lf cw := by
  unfold htSavedChainsOfFn htSavedChains
  apply List.map_congr_left
  intro i _
  simp only [htVf,lt_of_lt_of_le i.isLt (htL_le_23 l.val),↓reduceDIte]

theorem tree_correct {h : Hash} {seed : BitVec 128} {v : CircuitVals} (hag : AgreesOnCircuit h seed v)
    (gd : GoodDigest) (cws : Fin D_LAYERS → WotsDigits) (l : Fin D_LAYERS)
    (hv : wotsValid l.val (cws l)) :
    let w := wotsLeafOfPos l (posOf gd)
    evalWithAnswerFn h (verifyTreeM l.val w.tree.val w.leaf.val (htHeight l.val) (htVf (cws l))
      (sliceNodes (canonicalSigNodes v gd cws) (htSigBase l.val) (htL l.val))
      (sliceNodes (canonicalSigNodes v gd cws) (htSigBase l.val + htL l.val) (htHeight l.val))) =
      afterRoot v (posOf gd) l := by
  let w := wotsLeafOfPos l (posOf gd)
  let vf := htVf (cws l)
  let height := htHeight l.val
  have hvf := htVf_validSaveV hv
  have hz : w.leaf.val/2^height = 0 := Nat.div_eq_of_lt w.leaf.isLt
  have yy := eval_treehashM_ht_honest hag l w.tree (some w.leaf.val) (some vf) hvf height le_rfl 0 (by simp [height])
  have zz := evalWithAnswerFn_treehashM_spec h seed l.val w.tree.val (some w.leaf.val) (some vf) hvf height 0
  have ya := yy.2 w.leaf vf rfl rfl hz
  have za := (zz.2 w.leaf.val vf rfl rfl hz).2.2
  rw [ya.1,ya.2] at za
  dsimp only [vf] at za
  have ht := equivalent_chains v l w.tree w.leaf (cws l)
  rw [ht] at za
  obtain ⟨ce,ae⟩ := canonical_ht_slice h seed v hag gd cws l
  dsimp only
  rw [ce,ae]
  exact za.trans yy.1

theorem after_next (v : CircuitVals) (pos : Fin (2^H_TOTAL)) (n : Nat) (hn : n<3) :
    afterRoot v pos ⟨n,by unfold D_LAYERS;omega⟩ = beforeRoot v pos ⟨n+1,by unfold D_LAYERS;omega⟩ := by
  have nn : htTreeLabel (⟨n,by unfold D_LAYERS;omega⟩ : Fin D_LAYERS)
      (wotsLeafOfPos ⟨n,by unfold D_LAYERS;omega⟩ pos).tree (htHeight n) 0 le_rfl (by simp) = _ :=
    htTreeLabel_top _ _
  exact congrArg v.nv (nn.trans (honestMsgSite_wotsLeafOfPos_succ n hn pos).symm)

theorem after_top (v : CircuitVals) (pos : Fin (2^H_TOTAL)) : afterRoot v pos 3 = v.nv topRootSite := by
  have he : (wotsLeafOfPos (3 : Fin D_LAYERS) pos).tree = ⟨0,by positivity⟩ :=
    Fin.ext (htTree_three_eq_zero pos.isLt)
  simp only [afterRoot,he]
  rfl

end ShrincsGolfCandidate.Bgs4.WidthPublic
