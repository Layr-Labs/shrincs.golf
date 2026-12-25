-- Modified 2026-12-18 by Kasimir for paired history and actual rank decisions.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.RedPkD
import ShrincsGolfCandidate.Match.Bind2
import ShrincsGolfCandidate.Match.RedPkFMenu
import ShrincsGolfCandidate.Match.RedBillDet5
import ShrincsGolfCandidate.Match.J8GuessR1
import ShrincsGolfCandidate.Match.PkRootWeight
import ShrincsGolfCandidate.Match.SaltCore
import ShrincsGolfCandidate.Match.BudCode
set_option debug.skipKernelTC true

/-! Binding the decoded signature to the selected trees. In an HT tree
the nonce is attached to a leaf, including a shallow leaf at height one.
The F tree has three more levels below the owner. -/

namespace ShrincsGolfCandidate.S2769.Red.UBind
open ShrincsGolf OracleComp OracleSpec
open S2769.SaltCore S2769.Scheme S2769.PkH
open S2769.Bind (SWords SCtrs lvls leafIdx_top)
open S2769.Bind2 (Vals Strike signedAt EOk TopOk honestLayer honestFts honestSig carryOf lvls_len own_lt verify_extract tree_three)
open S2769.Red.PkE (posU_nat hist_nat nat_inj disclosed_edge disclosed_edgeEnd disclosed_guard disclosed_chain htLeaf_nat below_zero below_succ edgeEnd_eq htL_pos disclosed_iff discK_end)
open S2769.PairedVerify (row)
open S2769.Bind2 (pairedRow row_fin)
open S54F (Row)
open S2795 (TAG_H_MSG TAG_CIRCUIT TAG_H_WOTS TAG_PRF)
open S2795.Wire (wireHMsg queryTag queryTag_wireCircuit queryTag_wireHWots queryTag_wirePrf wireCircuit_inj)
open S2795.Red (cap_pos roundL_pos prfMsgFrame queryTag_of_prfMsgFrame decodeBy decodeBy_spec decodeBy_eq ReadsFrom searchV searchV_some)

section
variable {l : Fin 4} {q : VT × VT}

/-- Follow any existing address down from a fitted HT pair. A height
zero address exists only in the deep part of the tree. -/
theorem ht_sub (fit : FitsPair (htShape l.val) q) :
    ∀ d k i, k + (d+1) = htHeight l.val → i < 2^(d+1) → (k = 0 → i < htDeep l.val) →
      ∃ x, subAt (htHeight l.val) q k i = some x ∧
        Fits (shape l.val (htDeep l.val) k (d+1) i) x
  | 0,k,i,e,hi,_ => by
    have hh := (PkG.ht_sizes l).2.2.1
    rw [htShape, ← e, shape, if_neg (by omega)] at fit
    rw [sub_top q e]
    interval_cases i
    · exact ⟨_,rfl,fit.1⟩
    · exact ⟨_,rfl,fit.2⟩
  | d+1,k,i,e,hi,hl => by
    rw [pow_succ] at hi
    obtain ⟨x,hx,hf⟩ := ht_sub fit d (k+1) (i/2) (by omega) (by omega) (by omega)
    rw [shape,if_neg (by intro h; have := hl h.2.1; omega)] at hf
    rw [sub_step q (by omega),hx]
    cases x with
    | low => exact hf.elim
    | up v a b m =>
      by_cases h : i % 2 = 1
      · refine ⟨b,by simp [kid,Nat.testBit_zero,h],?_⟩
        exact (show 2*(i/2)+1 = i by omega) ▸ (show Fits (shape l.val (htDeep l.val) k (d+1+1) (2*(i/2)+1)) b from hf.2)
      · refine ⟨a,by simp [kid,Nat.testBit_zero,h],?_⟩
        exact (show 2*(i/2) = i by omega) ▸ (show Fits (shape l.val (htDeep l.val) k (d+1+1) (2*(i/2))) a from hf.1)

theorem ht_up (fit : FitsPair (htShape l.val) q) {k i : Nat} (hk : k+1 < htHeight l.val)
    (hi : i < 2^(htHeight l.val - (k+1))) (hd : k = 0 → 2*i < htDeep l.val) :
    ∃ v a b m, subAt (htHeight l.val) q (k+1) i = some (.up v a b m) := by
  obtain ⟨d,e⟩ : ∃ d, htHeight l.val - (k+1) = d+1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  rw [e] at hi
  obtain ⟨x,hx,hf⟩ := ht_sub fit d (k+1) i (by omega) hi (by omega)
  rw [shape, if_neg (by intro h; have := hd h.2.1; omega)] at hf
  cases x with
  | low => exact hf.elim
  | up v a b m => exact ⟨v,a,b,m,hx⟩

end
theorem never (y : BitVec 256) : merkleNodeOf y ≠ BitVec.allOnes 129 := fun h => by
  have h1 := congrArg BitVec.toNat h
  have h2 := (y.extractLsb' 0 120).isLt
  have h3 : (y.extractLsb' 128 64).toNat % HI_A < HI_A := Nat.mod_lt _ (by decide)
  have h4 : HI_A < 512 := by decide
  rw [merkleNodeOf, BitVec.toNat_ofNat, BitVec.toNat_allOnes, Nat.mod_eq_of_lt (by omega)] at h1
  omega

theorem ht_path {l lf : Nat} (hl : l < 4) (hf : lf < htN l)
    {q : VT × VT} (fit : FitsPair (htShape l) q) :
    authPath l lf q =
      ((List.range (lvls l lf + 2)).map fun j =>
        valAt (htHeight l) q (shallow l lf + j) (leafIdx l lf / 2^j ^^^ 1),
       nonAt (htHeight l) q (shallow l lf) (leafIdx l lf)) := by
  obtain ⟨hi,he⟩ := leafIdx_top l hl lf hf
  have hh : 1 < htHeight l := (PkG.ht_sizes ⟨l,hl⟩).2.2.1
  have eq : shallow l lf + (lvls l lf + 2) = htHeight l := by omega
  have hidx : leafIdx l lf < 2 ^ (lvls l lf + 2) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_succ'] at hi
    exact hi
  rw [authPath,leafRoute,show pathLen l lf = lvls l lf + 2 by unfold pathLen; omega]
  apply open_path eq
  intro j hj
  rw [show shallow l lf + 1 + j = shallow l lf + j + 1 by omega]
  apply ht_up (l := ⟨l,hl⟩) fit (by simp only; omega)
  · refine Nat.div_lt_of_lt_mul ?_
    dsimp only
    rw [← pow_add,show j + 1 + (htHeight l - (shallow l lf + j + 1)) = lvls l lf + 2 by omega]
    exact hidx
  · intro h
    obtain rfl : j = 0 := by omega
    unfold shallow at h
    split at h
    · omega
    · rename_i hn
      rw [leafIdx,if_neg hn]
      dsimp only
      omega

/-- Missing trees are assigned a value outside the Merkle image. -/
noncomputable def ndOf (w : Plant) (l : Fin 4) (tree : TreeN l.val) (k i : Nat) : Node :=
  let t := STree.ht l tree
  ((pairA w.vals (w.sr t) t).map fun q => valAt (htHeight l.val) q k i).getD (BitVec.allOnes 129)

noncomputable def edgeVal (w : Plant) (pos : PosN) (r o d i st : Nat) : Node :=
  if r = 0 ∧ d < 3 then
    if (pairA w.vals (w.sr (.fts pos)) (.fts pos)).isSome then
      (w.guardAt pos o d i st).getD 0
    else BitVec.allOnes 129
  else if h : r < 15 ∧ o < nOwners (posU pos.val) r ∧ d < roundL r ∧ i < 2^(d+1) ∧ st ≤ CodeW.capAt (posU pos.val) o r d then
    labelNode w.vals (edgeLabel pos ⟨r,h.1⟩ ⟨o,h.2.1⟩ ⟨d,h.2.2.1⟩ ⟨i,h.2.2.2.1⟩ st h.2.2.2.2)
  else 0

noncomputable def treeVal (w : Plant) (pos : PosN) (k i : Nat) : Node :=
  let t := STree.fts pos
  if (pairA w.vals (w.sr t) t).isSome then ((w.selected t (k+3) i).map VT.val).getD 0
  else BitVec.allOnes 129

noncomputable def hval (w : Plant) : Vals where
  cv l tree lf c st := if h : l < 4 ∧ tree < 2 ^ htTreeBits l ∧ lf < htN l ∧ c < htL l ∧ st ≤ PairedVerify.NewRow.width l c - 1 then
    labelNode w.vals (chainLabel ⟨l,h.1⟩ ⟨tree,h.2.1⟩ ⟨lf,h.2.2.1⟩ ⟨c,h.2.2.2.1⟩ st h.2.2.2.2) else 0
  nd l tree k i := if h : l < 4 ∧ tree < 2 ^ htTreeBits l then ndOf w ⟨l,h.1⟩ ⟨tree,h.2⟩ k i else 0
  nc l tree k i := if h : l < 4 ∧ tree < 2 ^ htTreeBits l then
    ((w.selected (.ht ⟨l,h.1⟩ ⟨tree,h.2⟩) k i).map nonceOf).getD 0 else 0
  ed pos r o d i st := if h : pos < 2^37 then edgeVal w ⟨pos,h⟩ r o d i st else 0
  gd pos o x st := if h : pos < 2^37 then guardVal w.vals ⟨pos,h⟩ o x st else 0
  tr pos k i := if h : pos < 2^37 then treeVal w ⟨pos,h⟩ k i else 0
  rn pos o x := if h : pos < 2^37 then
    ((w.input (.fts ⟨pos,h⟩) 0 (8*o+x)).map Prod.fst).getD 0 else 0
  pk := w.pk

def swOf (sw : Words) : SWords := fun l tree lf =>
  if h : l < 4 ∧ tree < 2 ^ htTreeBits l ∧ lf < htN l then sw ⟨⟨l, h.1⟩, ⟨tree, h.2.1⟩, ⟨lf, h.2.2⟩⟩ else none
def scOf (W : WotsLeaf → Option (Nat × List Nat)) : SCtrs := fun l tree lf =>
  if h : l < 4 ∧ tree < 2 ^ htTreeBits l ∧ lf < htN l then ((W ⟨⟨l, h.1⟩, ⟨tree, h.2.1⟩, ⟨lf, h.2.2⟩⟩).map Prod.fst).getD 0 else 0

section
variable (w : Plant) (p : HTPos) {l : Nat} (hl : l < 4)

include hl in
theorem route_ok : l < 4 ∧ htTree l p.nat < 2 ^ htTreeBits l ∧ p.leafAt l < htN l := ⟨hl, htTree_lt hl (HTPos.nat_lt p), Red.leafAt_lt p hl⟩
/-- Tree of layer `l` on the route of `p`. -/
abbrev tAt : STree := .ht ⟨l, hl⟩ ⟨htTree l p.nat, htTree_lt hl (HTPos.nat_lt p)⟩
theorem swOf_at (sw : Words) : swOf sw l (htTree l p.nat) (p.leafAt l) = sw (wotsLeafAt ⟨l, hl⟩ p) := dif_pos (route_ok p hl)
theorem scOf_at (W : WotsLeaf → Option (Nat × List Nat)) : scOf W l (htTree l p.nat) (p.leafAt l) = ((W (wotsLeafAt ⟨l, hl⟩ p)).map Prod.fst).getD 0 :=
  dif_pos (route_ok p hl)
theorem nd_at (k i : Nat) : (hval w).nd l (htTree l p.nat) k i = ndOf w ⟨l, hl⟩ ⟨htTree l p.nat, htTree_lt hl (HTPos.nat_lt p)⟩ k i :=
  dif_pos ⟨hl, htTree_lt hl (HTPos.nat_lt p)⟩
theorem nc_at (k i : Nat) : (hval w).nc l (htTree l p.nat) k i = ((w.selected (tAt p hl) k i).map nonceOf).getD 0 :=
  dif_pos ⟨hl, htTree_lt hl (HTPos.nat_lt p)⟩
theorem cv_at {c st : Nat} (hc : c < htL l) (hst : st ≤ PairedVerify.NewRow.width l c - 1) : (hval w).cv l (htTree l p.nat) (p.leafAt l) c st =
    labelNode w.vals (chainLabel ⟨l, hl⟩ ⟨htTree l p.nat, htTree_lt hl (HTPos.nat_lt p)⟩ ⟨p.leafAt l, Red.leafAt_lt p hl⟩ ⟨c, hc⟩ st hst) :=
  dif_pos ⟨hl, htTree_lt hl (HTPos.nat_lt p), Red.leafAt_lt p hl, hc, hst⟩

theorem ed_at (r o d i st : Nat) :
    (hval w).ed p.nat r o d i st = edgeVal w (posFin p) r o d i st := dif_pos (HTPos.nat_lt p)
theorem tr_at (k i : Nat) : (hval w).tr p.nat k i = treeVal w (posFin p) k i :=
  dif_pos (HTPos.nat_lt p)
theorem rn_at (o x : Nat) :
    (hval w).rn p.nat o x = ((w.input (.fts (posFin p)) 0 (8*o+x)).map Prod.fst).getD 0 :=
  dif_pos (HTPos.nat_lt p)

theorem gv_at {o x st : Nat} (ho : o < 512) (hx : x < 4) (hst : st ≤ 17) :
    (hval w).gv p.nat o x st = guardVal w.vals (posFin p) o x st := by
  unfold Vals.gv
  split
  · rename_i h; subst st
    have hn : o < nOwners (posU (posFin p).val) 14 := ho
    rw [ed_at,edgeVal,if_neg (by decide),dif_pos ⟨by decide,hn,by decide,hx,Nat.zero_le _⟩,
      guardVal,dif_pos ⟨ho,hx,hst⟩]
    rfl
  · exact dif_pos (HTPos.nat_lt p)
end

def Found (w : Plant) (t : STree) : Prop := (pairA w.vals (w.sr t) t).isSome
section
variable {w : Plant}
theorem top_found (hT : TreesOk w.vals w.sr) : Found w topTree := by
  rw [Found,pairA_none up_top]; exact hT
theorem word_found {raw : CtrTab} {f : WotsLeaf} (h : (wordsOf w.vals w.sr raw f).isSome) :
    Found w f.sub := by
  rw [Found,pairA_some (sub_up f)]
  rwa [wordsOf, Option.isSome_map,wordU_isSome] at h

theorem sub_zero' (p : HTPos) : (wotsLeafAt 0 p).sub = .fts (posFin p) := by
  refine (dif_pos rfl).trans ?_
  exact congrArg STree.fts (Fin.ext (below_zero p))
theorem sub_succ' (p : HTPos) {l : Nat} (hl : l + 1 < 4) : (wotsLeafAt ⟨l + 1, hl⟩ p).sub = tAt p (by omega : l < 4) := by
  refine (dif_neg (Nat.succ_ne_zero l)).trans ?_
  exact congrArg (STree.ht ⟨l, by omega⟩) (Fin.ext (below_succ p (by omega)))

theorem xor_lt {i n : Nat} (h : i < 2 ^ (n + 1)) : i ^^^ 1 < 2 ^ (n + 1) := by
  rw [pow_succ, Nat.mul_comm] at h ⊢; exact S2795.Red.xor_one_lt h
theorem mkSig_congr (r : MRVal) (p : HTPos) (f : FtsOut) {o o' : Nat → LayerOut} (h : ∀ l < 4, o l = o' l) : mkSig r p f o = mkSig r p f o' := by
  have hs : sentNodes f o = sentNodes f o' := by
    unfold sentNodes; rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  unfold mkSig
  rw [hs, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  congr 1
  · exact funext fun l => by rw [h l.val l.isLt]
  · exact funext fun t => by
      split_ifs with ht
      · rw [h t.val ht]
      · rfl
  · exact funext fun l => by rw [h l.val l.isLt]

theorem ht_open {l tree lf : Nat} (hl : l < 4) (ht : tree < 2 ^ htTreeBits l) (hlf : lf < htN l)
    {q : VT × VT} (e : pairA w.vals (w.sr (.ht ⟨l,hl⟩ ⟨tree,ht⟩)) (.ht ⟨l,hl⟩ ⟨tree,ht⟩) = some q) :
    authPath l lf q = ((List.range (lvls l lf + 2)).map fun j =>
      (hval w).nd l tree (shallow l lf + j) (leafIdx l lf / 2^j ^^^ 1),
      (hval w).nc l tree (shallow l lf) (leafIdx l lf)) := by
  have fit := fitsPair_good (PkF.pair_good w _ e)
  rw [ht_path hl hlf fit]
  apply Prod.ext
  · refine List.map_congr_left fun j hj => ?_
    dsimp only [hval,ndOf]
    rw [dif_pos ⟨hl,ht⟩]
    rw [e]; rfl
  · dsimp only [hval]
    rw [dif_pos ⟨hl,ht⟩]
    dsimp only [Plant.selected,chosenA]
    rw [e]; rfl

theorem ht_top {p : HTPos} {l : Nat} (hl : l < 4) {q : VT × VT}
    (e : pairA w.vals (w.sr (tAt p hl)) (tAt p hl) = some q) :
    nodesOf q = (hval w).msg p (l+1) := by
  have hh : htHeight l - 1 + 1 = htHeight l := by
    have : 1 < htHeight l := (PkG.ht_sizes ⟨l,hl⟩).2.2.1
    omega
  rw [Vals.msg, nd_at w p hl, nd_at w p hl]
  change pairA w.vals (w.sr (.ht _ _)) (.ht _ _) = some q at e
  dsimp only [ndOf]
  rw [e]
  simp only [Option.map_some,Option.getD_some,valAt,sub_top q hh]
  rfl

theorem layer_plant {raw : CtrTab} {sw : Words} (hT : TreesOk w.vals w.sr)
    (p : HTPos) {l : Nat} (hl : l < 4)
    (hs : sw (wotsLeafAt ⟨l,hl⟩ p) = (wordsOf w.vals w.sr raw (wotsLeafAt ⟨l,hl⟩ p)).map Prod.snd)
    (ha : AliveAt (wordsOf w.vals w.sr raw) p) :
    layerOut w (wotsLeafAt ⟨l,hl⟩ p) ((wordsOf w.vals w.sr raw (wotsLeafAt ⟨l,hl⟩ p)).getD (0,[])) =
      honestLayer (hval w) (swOf sw) (scOf (wordsOf w.vals w.sr raw)) p l := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (ha ⟨l, hl⟩)
  have hf : Found w (tAt p hl) := by
    by_cases h3 : l = 3
    · subst h3
      rw [show tAt p hl = topTree from congrArg (STree.ht 3) (Fin.ext (tree_three p))]
      exact top_found hT
    · have := word_found (ha ⟨l + 1, by omega⟩)
      rwa [sub_succ' p (by omega)] at this
  obtain ⟨q,e⟩ := Option.isSome_iff_exists.1 hf
  have hp := ht_open hl (htTree_lt hl (HTPos.nat_lt p)) (Red.leafAt_lt p hl) e
  have e1 : pairA w.vals (w.sr (.ht (wotsLeafAt ⟨l,hl⟩ p).l (wotsLeafAt ⟨l,hl⟩ p).tree))
      (.ht (wotsLeafAt ⟨l,hl⟩ p).l (wotsLeafAt ⟨l,hl⟩ p).tree) = some q := e
  unfold layerOut honestLayer
  dsimp only
  rw [hx, e1, scOf_at p hl, swOf_at p hl, hs, hx]
  simp only [Option.getD_some,Option.map_some,LayerOut.mk.injEq]
  refine ⟨trivial,congrArg Prod.snd hp,?_,?_,?_⟩
  · refine List.ext_getElem (by simp [wotsLeafAt]) fun c h1 h2 => ?_
    have hc : c < htL l := by simpa using h2
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
    exact (cv_at w p hl hc (Nat.sub_le _ _)).symm
  · refine (congrArg Prod.fst hp).trans ?_
    dsimp only
    rw [List.range_succ_eq_map,List.map_cons,List.map_map]
    simp only [Nat.add_zero,pow_zero,Nat.div_one,Vals.auth0]
    refine congrArg (List.cons _) (List.map_congr_left fun j hj => ?_)
    simp only [Function.comp_apply, Vals.sib,show shallow l (p.leafAt l) + j.succ = shallow l (p.leafAt l) + 1 + j by omega]
  · change (if l = 3 then _ else _) = _
    rw [ht_top hl e]

theorem fts_plant (g : PairedVerify.Item) (hf : Found w (.fts (posFin g.pos))) :
    ftsOut w g = honestFts (hval w) g := by
  have ho : ∀ r < 15, g.owner r < nOwners (posU g.pos.nat) r :=
    fun r hr => by rw [posU_nat]; exact own_lt g hr
  unfold Found at hf
  have tr : ∀ j i, (hval w).tr g.pos.nat j i =
      ((w.selected (.fts (posFin g.pos)) (j+3) i).map VT.val).getD 0 := by
    intro j i
    rw [tr_at,treeVal]
    exact if_pos hf
  unfold ftsOut honestFts
  simp only [FtsOut.mk.injEq,Vals.msg,tr,rn_at]
  refine ⟨trivial,?_,?_,trivial,rfl⟩
  · have h1 : g.owner 14 < 512 := lt_of_lt_of_le (ho 14 (by decide)) (nOwners_posU_le _ _)
    have h2 : g.ch.leaf 14 < 4 := CodeW.Mean.leaf_lt g.ch 14
    rw [gv_at w g.pos h1 h2 (Nat.sub_le _ _)]
    rfl
  · simp only [List.flatMap_def]
    refine congrArg List.flatten (List.map_congr_left fun r hr => List.map_congr_left fun d hd => ?_)
    have hr := List.mem_range.1 hr
    have hd := List.mem_range.1 hd
    have hi : g.ch.leaf r / 2 ^ (roundL r - 1 - d) ^^^ 1 < 2 ^ (d + 1) := by
      refine xor_lt (Nat.div_lt_of_lt_mul ?_)
      rw [← pow_add, show roundL r - 1 - d + (d + 1) = roundL r by omega]
      exact CodeW.Mean.leaf_lt g.ch r
    rw [ed_at,edgeVal,edgeOut,← posU_nat]
    by_cases h : r = 0 ∧ d < 3
    · rw [if_pos h,if_pos h,if_pos hf,h.1]; rfl
    · rw [if_neg h,if_neg h,dif_pos ⟨hr,ho r hr,hd,hi,Nat.sub_le _ _⟩]
      exact dif_pos ⟨hr,ho r hr,hd,hi⟩

theorem sig_plant {raw : CtrTab} {sw : Words} (hT : TreesOk w.vals w.sr) (r : MRVal) (g : PairedVerify.Item)
    (hs : ∀ l, sw (wotsLeafAt l g.pos) = (wordsOf w.vals w.sr raw (wotsLeafAt l g.pos)).map Prod.snd)
    (ha : AliveAt (wordsOf w.vals w.sr raw) g.pos) :
    sigOf w (wordsOf w.vals w.sr raw) r g =
      encodeSig (honestSig (hval w) (swOf sw) (scOf (wordsOf w.vals w.sr raw)) r g) := by
  unfold sigOf honestSig
  have hf := word_found (ha 0)
  rw [sub_zero'] at hf
  rw [fts_plant g hf]
  refine congrArg encodeSig (mkSig_congr _ _ _ fun l hl => ?_)
  rw [dif_pos hl,layer_plant hT g.pos hl (hs _) ha]
  interval_cases l <;> rfl

theorem carry_plant (hT : TreesOk w.vals w.sr) {lf3 : Nat} (h : lf3 < htN 3) :
    carryOf (hval w) lf3 = l3CarryOf w.vals w.sr lf3 := by
  obtain ⟨q,e⟩ := Option.isSome_iff_exists.1 (top_found hT)
  have hp := ht_open (l := 3) (tree := 0) (by decide) (by decide) h e
  unfold l3CarryOf carryOf
  rw [← pairA_none up_top,e,Option.getD_some,topSib]
  dsimp only
  rw [hp,List.range_succ,List.map_append,List.map_singleton,List.getLastD_concat,
    show shallow 3 lf3 + (lvls 3 lf3 + 1) = 8 by
      have hh := (leafIdx_top 3 (by decide) _ h).2
      change _ = 8 at hh
      omega]
  rfl

theorem digest_congr {f f' : Nat → Nat} (h : ∀ i < htN 3, f i = f' i) (a : BitVec 256) : PairedVerify.target f a = PairedVerify.target f' a := by
  unfold PairedVerify.target
  rcases PairedVerify.read a with _ | ⟨gd, c⟩
  · rfl
  · dsimp only; rw [h _ gd.pos.lf3.isLt]
end

theorem signed_some {T : Words} {sd : List PairedVerify.Item} {f : WotsLeaf} {ds : List Nat} (h : signedWords T sd f = some ds) : T f = some ds := by
  unfold signedWords at h; split_ifs at h; exact h
theorem signed_at {T : Words} {sd : List PairedVerify.Item} {g : PairedVerify.Item} (hg : g ∈ sd) (l : Fin 4) : signedWords T sd (wotsLeafAt l g.pos) = T (wotsLeafAt l g.pos) :=
  if_pos ⟨g, hg, rfl⟩

open S2769.Fold S2769.Scheme.Fold
open S2795.Wire
open S2795.Red (Within within_bind within_hQuery)

def Loss (w : Plant) (raw : CtrTab) (xs : List Check) : Prop :=
  ((∃ ch ∈ xs, ch.bad (wordsOf w.vals w.sr raw).words w) ∨ J8.RootHit w xs) ∨ SynHit w xs

/-- All verifier reads are open, message reads, or recorded with
their real answer. The signatures determine the last disclosure state. -/
structure Trace (h : Hash) (w : Plant) (raw : CtrTab) (sd : List PairedVerify.Item)
    (checks : List Check) (Q : Query → Prop) : Prop where
  answered : ∀ ch ∈ checks, ch.2.2.2 = h ch.2.2.1
  known : ∀ q, Q q →
    (openAns w raw sd (signedWords (wordsOf w.vals w.sr raw).words sd) q).isSome ∨
    (hMsgFrameM q).isSome ∨ ∃ ch ∈ checks, ch.2.2.1 = q

section
variable {w : Plant} {h : Hash} {raw : CtrTab} {checks : List Check} {sd : List PairedVerify.Item}
    {Q : Query → Prop}

theorem Trace.static (H : Trace h w raw sd checks Q)
    (s : Site) (xs : List Node) (hx : xs.length = (parents s).length)
    (hq : Q (siteQuery s xs)) (hit : s.output (h (siteQuery s xs)) w)
    (hv : s.virtual = false) (hs : s.inSearch = false) :
    Loss w raw checks ∨ (xs = (parents s).map (labelNode w.vals) ∧ InOpen sd (signedWords (wordsOf w.vals w.sr raw).words sd) s) := by
  have hf := PkG.frame_siteQuery s xs hx hv hs
  rcases H.known _ hq with ho | hm | ⟨ch,hch,e⟩
  · simp only [openAns,hf] at ho
    split at ho
    · rename_i ht; exact .inr ⟨ht.1,ht.2.1⟩
    · cases ho
  · obtain ⟨a,ha⟩ := Option.isSome_iff_exists.1 hm
    have := queryTag_of_hMsgFrameM ha
    rw [PkACD.queryTag_siteQuery] at this
    exact absurd this (by decide)
  · refine .inl (.inl (.inl ⟨ch,hch,?_⟩))
    unfold Check.bad queryBad
    rw [H.answered ch hch,e,hf]
    exact .inr hit

theorem Trace.source (H : Trace h w raw sd checks Q)
    (s a : Site) (xs : List Node) (hx : xs.length = (parents s).length)
    (hv : a.virtual = false) (hs : a.inSearch = false) (hp : parents a = parents s)
    (hn : ¬ (xs = (parents s).map (labelNode w.vals) ∧ InOpen sd (signedWords (wordsOf w.vals w.sr raw).words sd) s))
    (hq : Q (siteQuery a xs)) :
    ∃ ch ∈ checks, ch.2.2.1 = siteQuery a xs ∧ ch.2.2.2 = h (siteQuery a xs) := by
  rcases H.known _ hq with ho | hm | ⟨ch,hm,he⟩
  · simp only [openAns,PkG.frame_siteQuery a xs (by rw [hp,hx]) hv hs] at ho
    split at ho
    · rename_i hcanon
      exact (hn ⟨by rw [← hp]; exact hcanon.1, by rw [InOpen,← hp]; exact hcanon.2.1⟩).elim
    · cases ho
  · obtain ⟨b,hb⟩ := Option.isSome_iff_exists.1 hm
    have := queryTag_of_hMsgFrameM hb
    rw [PkACD.queryTag_siteQuery] at this
    exact absurd this (by decide)
  · exact ⟨ch,hm,he,by rw [H.answered ch hm,he]⟩

theorem Trace.merge (H : Trace h w raw sd checks Q) (p : HTPos) {r o x : Nat} (hr : r < 14)
    (ho : o < nOwners p.U r) (hx : x < 2 ^ roundL r) (tp : Node × Node)
    (hq : ∀ q ∈ mergeQueries (Bind2.mergeSite p hr ho hx) tp, Q q)
    (hit : mergeEval h (Bind2.mergeSite p hr ho hx) tp = labelNode w.vals (.inr (Bind2.mergeSite p hr ho hx))) :
    Loss w raw checks ∨
      ([tp.1,tp.2] = (parents (Bind2.mergeSite p hr ho hx)).map (labelNode w.vals) ∧
        InOpen sd (signedWords (wordsOf w.vals w.sr raw).words sd) (Bind2.mergeSite p hr ho hx)) := by
  let s := Bind2.mergeSite p hr ho hx
  have len : [tp.1,tp.2].length = (parents s).length := rfl
  change ∀ q ∈ mergeQueries s tp, Q q at hq
  change mergeEval h s tp = labelNode w.vals (.inr s) at hit
  rcases hs : s.sources with _ | ⟨a,b⟩
  · have hv := (readSites_depth (s := s) (a := s) (by simp [Site.readSites,hs])).1
    refine H.static s _ len (hq _ (by simp [mergeQueries,Site.readSites,hs])) ?_ hv rfl
    have e : siteRed s (h (siteQuery s [tp.1,tp.2])) = labelNode w.vals (.inr s) := by
      simpa only [mergeEval,siteValue,hs] using hit
    exact e
  · by_cases ho : [tp.1,tp.2] = (parents s).map (labelNode w.vals) ∧ InOpen sd (signedWords (wordsOf w.vals w.sr raw).words sd) s
    · exact .inr ho
    obtain ⟨va,vb,_,ha,hb,_⟩ := Site.sources_ok hs
    have hh : a.inSearch = false ∧ b.inSearch = false := by
      unfold Site.sources at hs
      split at hs
      · cases hs; exact ⟨rfl,rfl⟩
      · cases hs
    obtain ⟨ca,ma,qa,ea⟩ := H.source s a _ len va hh.1 ha ho
      (hq _ (by simp [mergeQueries,Site.readSites,hs]))
    obtain ⟨cb,mb,qb,eb⟩ := H.source s b _ len vb hh.2 hb ho
      (hq _ (by simp [mergeQueries,Site.readSites,hs]))
    refine .inl (.inr ⟨s,a,b,tp,hs,ca,ma,cb,mb,qa,qb,?_⟩)
    rw [ea,eb]
    simpa only [mergeEval,siteValue,hs] using hit

theorem root_at (hT : TreesOk w.vals w.sr) :
    rootPair w.vals w.sr = ((hval w).nd 3 0 8 0,(hval w).nd 3 0 8 1) := by
  obtain ⟨q,e⟩ := Option.isSome_iff_exists.1 (top_found hT)
  have he := (pairA_none (v := w.vals) (f := w.sr topTree) up_top).symm.trans e
  simp only [rootPair,topPair,he,Option.map_some,Option.getD_some]
  dsimp only [hval]
  simp only [dif_pos (show 3 < 4 ∧ 0 < 2 ^ htTreeBits 3 from ⟨by decide,by decide⟩)]
  change nodesOf q = (_, _)
  have eq : pairA w.vals (w.sr (.ht ⟨3,by decide⟩ ⟨0,by decide⟩)) (.ht ⟨3,by decide⟩ ⟨0,by decide⟩) = some q := e
  dsimp only [ndOf]
  rw [eq]
  simp only [Option.map_some,Option.getD_some,valAt,sub_top q (show 8+1 = htHeight 3 by decide)]
  rfl
end

section
variable {w : Plant} {h : Hash} {sd : List PairedVerify.Item} {sw : Words} {Q : Query → Prop}

theorem ed_static (w : Plant) (p : HTPos) {r o d i st : Nat}
    (hs : ¬ (r = 0 ∧ d < 3)) (hr : r < 15) (ho : o < nOwners (posU p.nat) r)
    (hd : d < roundL r) (hi : i < 2^(d+1)) (hst : st ≤ CodeW.capAt (posU p.nat) o r d) :
    (hval w).ed p.nat r o d i st =
      labelNode w.vals (edgeLabel (posFin p) ⟨r,hr⟩ ⟨o,ho⟩ ⟨d,hd⟩ ⟨i,hi⟩ st hst) := by
  rw [ed_at,edgeVal,if_neg hs,dif_pos ⟨hr,ho,hd,hi,hst⟩]

theorem eok_of (p : HTPos) {r o d i st : Nat} (hs : ¬ (r = 0 ∧ d < 3)) (hr : r < 15) (ho : o < nOwners (posU p.nat) r) (hd : d < roundL r) (hi : i < 2 ^ (d + 1)) (hst : st ≤ CodeW.capAt (posU p.nat) o r d)
    {x : Node} (e : x = labelNode w.vals (edgeLabel (posFin p) ⟨r, hr⟩ ⟨o, ho⟩ ⟨d, hd⟩ ⟨i, hi⟩ st hst))
    (k : Disclosed sd sw (edgeLabel (posFin p) ⟨r, hr⟩ ⟨o, ho⟩ ⟨d, hd⟩ ⟨i, hi⟩ st hst)) : EOk (hval w) sd p r o d i st x := by
  refine ⟨e.trans (ed_static w p hs hr ho hd hi hst).symm, ?_⟩
  have := (disclosed_edge ..).1 k
  change CodeW.View.EdgeK (posU p.nat) (hist sd p.nat) _ _ _ _ _ at this
  rwa [posU_nat, hist_nat] at this
theorem eok_end (p : HTPos) {r o d i : Nat} (hs : ¬ (r = 0 ∧ d < 3)) (hr : r < 15) (ho : o < nOwners (posU p.nat) r) (hd : d < roundL r) (hi : i < 2 ^ (d + 1))
    {x : Node} (e : x = labelNode w.vals (edgeEnd (posFin p) ⟨r, hr⟩ ⟨o, ho⟩ ⟨d, hd⟩ ⟨i, hi⟩))
    (k : Disclosed sd sw (edgeEnd (posFin p) ⟨r, hr⟩ ⟨o, ho⟩ ⟨d, hd⟩ ⟨i, hi⟩)) : EOk (hval w) sd p r o d i (CodeW.capAt (posU p.nat) o r d) x := by
  have q := edgeEnd_eq (posFin p) ⟨r, hr⟩ ⟨o, ho⟩ ⟨d, hd⟩ ⟨i, hi⟩
  exact eok_of p hs hr ho hd hi le_rfl (e.trans (congrArg _ q.symm)) (q ▸ k)

theorem ed_merge (p : HTPos) {r o x : Nat} (hr : r < 14) (ho : o < nOwners (posU p.nat) r) (hx : x < 2 ^ roundL r) :
    (hval w).ed p.nat r o (roundL r - 1) x 0 = labelNode w.vals (.inr (.bgsMerge (posFin p) ⟨r, hr⟩ ⟨o, ho⟩ ⟨x, hx⟩)) := by
  have h0 := roundL_pos r
  have e : roundL r - 1 + 1 = roundL r := by omega
  erw [ed_static w p (by rintro ⟨rfl,h⟩; exact absurd h (by decide)) (by omega) ho (by omega) (by rw [e]; exact hx) (Nat.zero_le _), edgeLabel.eq_def, dif_pos e, dif_neg (by dsimp only; omega)]
theorem ed_inner (p : HTPos) {r o d i : Nat} (hs : ¬ (r = 0 ∧ d < 3)) (hr : r < 15) (ho : o < nOwners (posU p.nat) r) (hd : d + 1 < roundL r) (hi : i < 2 ^ (d + 1)) :
    (hval w).ed p.nat r o d i 0 = labelNode w.vals (.inr (.bgsNode (posFin p) ⟨r, hr⟩ ⟨o, ho⟩ ⟨d + 1, hd⟩ ⟨i, hi⟩ (Nat.succ_ne_zero _))) := by
  erw [ed_static w p hs hr ho (by omega) hi (Nat.zero_le _), edgeLabel.eq_def, dif_neg (by dsimp only; omega)]

theorem mem_two {p : Label → Prop} {a b : Label} (h : ∀ u ∈ [a, b], p u) : p a ∧ p b := ⟨h a (by simp), h b (by simp)⟩

theorem table_at (w : Plant) (l : Fin 4) (p : HTPos) :
    Bind2.htTable (hval w) l p =
      PkACD.chainTable w.vals l (wotsLeafAt l p).tree (wotsLeafAt l p).leaf := by
  funext c j
  unfold Bind2.htTable PkACD.chainTable
  by_cases hc : c < htL l
  · rw [dif_pos hc]
    by_cases hj : j ≤ PairedVerify.NewRow.width l c - 1
    · rw [dif_pos hj]; exact cv_at w p l.isLt hc hj
    · rw [dif_neg hj]
      exact dif_neg (fun h => hj h.2.2.2.2)
  · rw [dif_neg hc]
    exact dif_neg (fun h => hc h.2.2.2.1)

/-- Local binding conclusions for selected physical reads. The
guard and inner cases here cover only the three privately searched levels. -/
structure Winners (h : Hash) (v : Vals) (sd : List PairedVerify.Item) (sw : SWords)
    (sc : SCtrs) (Q : Query → Prop) : Prop where
  leaf : ∀ (l : Nat) (p : HTPos) (n : Nat) (xs : List Node) (_hl : l < 4)
      (_hn : n < mNonce l) (_hlen : xs.length = 3)
      (_hq : Q (wireFoldLeaf l (htTree l p.nat) (p.leafAt l) n xs))
      (_hit : leafNodeOf l (h (wireFoldLeaf l (htTree l p.nat) (p.leafAt l) n xs)) =
        v.nd l (htTree l p.nat) (shallow l (p.leafAt l)) (leafIdx l (p.leafAt l))),
      n = v.nc l (htTree l p.nat) (shallow l (p.leafAt l)) (leafIdx l (p.leafAt l))
  low : ∀ (l : Nat) (p : HTPos) (a b : Node) (_hl : l < 4)
      (_hq : Q (wireHN l (htTree l p.nat) (leafIdx l (p.leafAt l) / 2) (shallow l (p.leafAt l)) 0 a b))
      (_hit : merkleNodeOf (h (wireHN l (htTree l p.nat) (leafIdx l (p.leafAt l) / 2) (shallow l (p.leafAt l)) 0 a b)) =
        v.nd l (htTree l p.nat) (shallow l (p.leafAt l) + 1) (leafIdx l (p.leafAt l) / 2)),
      (a = v.nd l (htTree l p.nat) (shallow l (p.leafAt l)) (2 * (leafIdx l (p.leafAt l) / 2)) ∧
        b = v.nd l (htTree l p.nat) (shallow l (p.leafAt l)) (2 * (leafIdx l (p.leafAt l) / 2) + 1))
  node : ∀ (l : Nat) (p : HTPos) (j k i : Nat) (a b : Node) (_hl : l < 4) (_hj : j < lvls l (p.leafAt l)) (_hk : k = shallow l (p.leafAt l) + 1 + j)
      (_hi : i = leafIdx l (p.leafAt l) / 2 ^ (j + 2)) (_hq : Q (wireHN l (htTree l p.nat) i k 0 a b))
      (_hit : merkleNodeOf (h (wireHN l (htTree l p.nat) i k 0 a b)) = v.nd l (htTree l p.nat) (k + 1) i),
      (a = v.nd l (htTree l p.nat) k (2 * i) ∧ b = v.nd l (htTree l p.nat) k (2 * i + 1))
  ctr : ∀ (l : Nat) (p : HTPos) (c : Nat) (m : Node × Node) (_hl : l < 4) (_hc : c < htMaxCtr l)
      (_hq : Q (wireHWots l (htTree l p.nat) (p.leafAt l) c m.1 m.2))
      (_hit : ∃ ds, sw l (htTree l p.nat) (p.leafAt l) = some ds ∧
        decodeU l (auth0Strip l (v.auth0 p l)).2 (h (wireHWots l (htTree l p.nat) (p.leafAt l) c m.1 m.2)) = some ds),
      c = sc l (htTree l p.nat) (p.leafAt l) ∧ m = v.msg p l
  edge : ∀ (p : HTPos) (r o d i st : Nat) (x : Node) (_hr : r < 15) (_ho : o < nOwners p.U r) (_hd : d < roundL r) (_hi : i < 2 ^ (d + 1)) (_hst : st < CodeW.capAt p.U o r d)
      (_privateLevel : r = 0 ∧ d < 3) (_hq : Q (wireBgsGuard p.nat r o d i st x)) (_hit : chainNodeOf (h (wireBgsGuard p.nat r o d i st x)) = v.ed p.nat r o d i (st + 1)),
      EOk v sd p r o d i st x
  inner : ∀ (p : HTPos) (r o d i n : Nat) (a b : Node) (_hr : r < 15) (_ho : o < nOwners p.U r)
      (_hd : d + 1 < roundL r) (_hi : i < 2 ^ (d + 1)) (_hn : n < mNonce 4)
      (_privateLevel : r = 0 ∧ d < 3) (_hq : Within h Q (ftsNodeM p.nat r o (d+1) i n a b))
      (_hit : evalWithAnswerFn h (ftsNodeM p.nat r o (d+1) i n a b) = v.ed p.nat r o d i 0),
      (EOk v sd p r o (d+1) (2*i) (CodeW.capAt p.U o r (d+1)) a ∧
        EOk v sd p r o (d+1) (2*i+1) (CodeW.capAt p.U o r (d+1)) b ∧
        (r = 0 → d+1 = 3 → n = v.rn p.nat o i))
  owner : ∀ (p : HTPos) (o : Nat) (t : Node × Node) (_ho : o < p.U)
      (_hq : Q (wireRootN p.nat o 0 t.1 t.2))
      (_hit : merkleNodeOf (h (wireRootN p.nat o 0 t.1 t.2)) = v.tr p.nat 0 o),
      TopOk v sd p 0 o t
  top : ∀ (p : HTPos) (k i : Nat) (a b : Node) (_hk : k + 1 < p.uLog) (_hi : i < 2 ^ (p.uLog - 1 - k)) (_hq : Q (wireBgsMerkle p.nat k i a b))
      (_hit : merkleNodeOf (h (wireBgsMerkle p.nat k i a b)) = v.tr p.nat (k + 1) i), (a = v.tr p.nat k (2 * i) ∧ b = v.tr p.nat k (2 * i + 1))
end

section
variable {w : Plant} {h : Hash} {raw : CtrTab} {checks : List Check} {sd : List PairedVerify.Item}
    {Q : Query → Prop}

theorem ht_hit {l : Nat} (hl : l < 4) (p : HTPos) {y : BitVec 256}
    (hit : leafNodeOf l y = (hval w).nd l (htTree l p.nat) (shallow l (p.leafAt l)) (leafIdx l (p.leafAt l))) :
    ∃ node, w.selected (tAt p hl) (shallow l (p.leafAt l)) (leafIdx l (p.leafAt l)) = some node ∧
      merkleNodeOf y = node.val := by
  rw [nd_at w p hl] at hit
  let lf := p.leafAt l
  let t := tAt p hl
  change merkleNodeOf y = ((pairA w.vals (w.sr t) t).map fun q =>
    valAt (htHeight l) q (shallow l lf) (leafIdx l lf)).getD (BitVec.allOnes 129) at hit
  cases e : pairA w.vals (w.sr t) t with
  | none => rw [e] at hit; exact (never y hit).elim
  | some q =>
    obtain ⟨hi,he⟩ := leafIdx_top l hl lf (Red.leafAt_lt p hl)
    have hh : 1 < htHeight l := (PkG.ht_sizes ⟨l,hl⟩).2.2.1
    rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_succ'] at hi
    have hl' : shallow l lf = 0 → leafIdx l lf < htDeep l := by
      unfold shallow leafIdx; split <;> omega
    obtain ⟨node,hnode,_⟩ := ht_sub (l := ⟨l,hl⟩) (fitsPair_good (PkF.pair_good w t e))
      (lvls l lf+1) (shallow l lf) (leafIdx l lf) (by dsimp only; omega) hi hl'
    refine ⟨node,?_,?_⟩
    · change (pairA w.vals (w.sr t) t).bind _ = some node
      rw [e]; exact hnode
    · simpa only [e,Option.map_some,Option.getD_some,valAt,hnode] using hit

open S2795.Scheme (evalWithAnswerFn_hQuery)

theorem Trace.no_strike (H : Trace h w raw sd checks Q) (hT : TreesOk w.vals w.sr)
    (wins : Winners h (hval w) sd (swOf (signedWords (wordsOf w.vals w.sr raw).words sd))
      (scOf (wordsOf w.vals w.sr raw)) Q)
    (hs : Strike h (hval w) sd (swOf (signedWords (wordsOf w.vals w.sr raw).words sd))
      (scOf (wordsOf w.vals w.sr raw)) Q) : Loss w raw checks := by
  let sw := signedWords (wordsOf w.vals w.sr raw).words sd
  cases hs with
  | chain l p c st t x hc hst hq hit bad =>
    have hc' : c < htL l := by rw [(pairedRow l).shape.2.1] at hc; exact hc
    have hs : st < PairedVerify.NewRow.width l c - 1 := by rw [Bind2.row_top] at hst; exact hst
    obtain ⟨len,eq⟩ := Bind2.chain_query p hc hst t x
    rw [eq] at hq hit
    rw [← PkACD.parents_length] at len
    rcases H.static _ _ len hq (hit.trans (cv_at w p l.isLt hc' (st := st+1) hs)) rfl rfl with hb | ⟨e,o⟩
    · exact hb
    refine absurd ⟨?_,?_⟩ bad
    · rw [eq,e,table_at,← Bind2.row_fin]
      exact (PkACD.chain_step_query w.vals l (wotsLeafAt l p).tree (wotsLeafAt l p).leaf ⟨c,hc'⟩ st hs).symm
    · obtain ⟨ds,e1,e2⟩ := (disclosed_chain ..).1 (o _ List.mem_cons_self)
      exact ⟨ds,(swOf_at p l.isLt sw).trans e1,e2⟩
  | leaf l p n t hn hq hit bad =>
    have eq := Bind2.leaf_query l p ⟨n,hn⟩ t
    have hlen : ((pairedRow l).roots t).length = 3 := rfl
    have hn' := wins.leaf l p n _ l.isLt hn hlen (by
      rw [Row.finish,(Bind2.htAddr_spec l p).1,(Bind2.htAddr_spec l p).2] at hq
      exact hq) (by
      rw [Row.finish,(Bind2.htAddr_spec l p).1,(Bind2.htAddr_spec l p).2] at hit
      exact hit)
    rw [eq] at hq hit
    rcases H.static (.htLeaf l (wotsLeafAt l p).tree (wotsLeafAt l p).leaf ⟨n,hn⟩)
        _ (by simp [parents,hlen]) hq (ht_hit l.isLt p hit) rfl rfl with hb | ⟨e,o⟩
    · exact hb
    refine absurd ⟨hn',?_,?_⟩ bad
    · rw [e,table_at,← Bind2.row_fin,Row.roots]
      have ht := (foldShape l).1
      rw [PkACD.chain_end w.vals l (wotsLeafAt l p).tree (wotsLeafAt l p).leaf _ (by omega),PkACD.chain_end w.vals l (wotsLeafAt l p).tree (wotsLeafAt l p).leaf _ (by omega),
          PkACD.chain_end w.vals l (wotsLeafAt l p).tree (wotsLeafAt l p).leaf _ (by omega)]
      rfl
    · unfold Bind2.htWord
      rw [swOf_at p l.isLt]
      exact (discK_end ..).1 ((disclosed_iff _).1 (o _ (List.mem_map_of_mem (List.mem_finRange 0))))
  | low l p a b hl hq hit bad => exact absurd (wins.low l p a b hl hq hit) bad
  | node l p j k i a b hl hj hk hi hq hit bad =>
    exact absurd (wins.node l p j k i a b hl hj hk hi hq hit) bad
  | root p hq hit bad =>
    refine .inl (.inr (J8.rootHit_of_recorded_chain openAns openRoot openRep w raw checks sd sw
      h p H.answered (fun q hmem => H.known q (hq q hmem)) hit ?_))
    intro hp
    exact bad (Prod.ext_iff.1 (hp.trans (root_at hT)))
  | ctr l p c m hl hc hq other hit => exact absurd (wins.ctr l p c m hl hc hq hit) other
  | owner p o t ho hq hit bad => exact absurd (wins.owner p o t ho hq hit) bad
  | top p k i a b hk hi hq hit bad => exact absurd (wins.top p k i a b hk hi hq hit) bad
  | guard p o i st x ho hi hst hq hit bad =>
    rw [gv_at w p ho hi (st := st + 1) hst,guardVal,dif_pos ⟨ho,hi,hst⟩] at hit
    have hit' : siteRed (.bgsGuard (posFin p) ⟨o, ho⟩ ⟨i, hi⟩ ⟨st, hst⟩) (h (S2795.Wire.wireBgsGuard p.nat 14 o 2 i st x)) =
        labelNode w.vals (.inr (.bgsGuard (posFin p) ⟨o, ho⟩ ⟨i, hi⟩ ⟨st, hst⟩)) := by
      refine Eq.trans ?_ hit
      simp only [siteRed, ftsRed, true_and]
      split_ifs <;> rfl
    rcases H.static (.bgsGuard (posFin p) ⟨o, ho⟩ ⟨i, hi⟩ ⟨st, hst⟩) [x] rfl hq hit' rfl rfl with hb | ⟨e, k⟩
    · exact hb
    · refine absurd ⟨?_, ?_⟩ bad
      · rw [gv_at w p ho hi hst.le,guardVal,dif_pos ⟨ho,hi,hst.le⟩]; exact (List.cons.inj e).1
      · have := (disclosed_guard ..).1 (k _ (List.mem_singleton.2 rfl))
        change CodeW.View.GuardK (posU p.nat) (hist sd p.nat) _ _ _ at this
        rwa [posU_nat, hist_nat] at this
  | edge p r o d i st x hr ho hd hi hst hq hit bad =>
    by_cases priv : r = 0 ∧ d < 3
    · exact absurd (wins.edge p r o d i st x hr ho hd hi hst priv hq hit) bad
    rw [← posU_nat] at ho hst
    rw [ed_static w p priv hr ho hd hi (st := st + 1) hst] at hit
    rcases H.static (.bgsEdge (posFin p) ⟨r, hr⟩ ⟨o, ho⟩ ⟨d, hd⟩ ⟨i, hi⟩ ⟨st, hst⟩) [x] rfl hq hit rfl (by simp [Site.inSearch]; omega) with hb | ⟨e, k⟩
    · exact hb
    · exact absurd (eok_of p priv hr ho hd hi hst.le (List.cons.inj e).1 (k _ (List.mem_singleton.2 rfl))) bad
  | merge p r o x t hr ho hx hq hit bad =>
    have ho' : o < nOwners (posU p.nat) r := by rw [posU_nat]; exact ho
    rw [ed_merge p hr ho' hx] at hit
    rcases H.merge p hr ho hx t hq hit with hb | ⟨e, k⟩
    · exact hb
    · obtain ⟨e1, e2⟩ := List.cons.inj e
      obtain ⟨k1, k2⟩ := mem_two k
      unfold TopOk at bad
      rw [← posU_nat] at bad
      exact absurd ⟨eok_end p (by omega) (by omega) (Red.child_lt ho' hx) (roundL_pos _) (by decide) e1 k1,
        eok_end p (by omega) (by omega) (Red.child_lt ho' hx) (roundL_pos _) (by decide) (List.cons.inj e2).1 k2⟩ bad
  | inner p r o d i n a b hr ho hd hi hn hq hit bad =>
    by_cases priv : r = 0 ∧ d < 3
    · exact absurd (wins.inner p r o d i n a b hr ho hd hi hn priv hq hit) bad
    rw [← posU_nat] at ho
    have np : ¬ (r = 0 ∧ d+1 = 3) := by omega
    rw [ed_inner p priv hr ho hd hi,ftsNodeM,if_neg np,evalWithAnswerFn_bind,
      evalWithAnswerFn_hQuery,evalWithAnswerFn_pure] at hit
    rw [ftsNodeM,if_neg np,within_bind,within_hQuery] at hq
    have stc : (Site.bgsNode (posFin p) ⟨r,hr⟩ ⟨o,ho⟩ ⟨d+1,hd⟩ ⟨i,hi⟩ (Nat.succ_ne_zero _)).inSearch = false := by
      simp [Site.inSearch]; omega
    rcases H.static (.bgsNode (posFin p) ⟨r,hr⟩ ⟨o,ho⟩ ⟨d+1,hd⟩ ⟨i,hi⟩ (Nat.succ_ne_zero _))
      [a,b] rfl hq.1 hit rfl stc with hb | ⟨e,k⟩
    · exact hb
    obtain ⟨e1,e2⟩ := List.cons.inj e
    obtain ⟨k1,k2⟩ := mem_two k
    rw [← posU_nat] at bad
    exact absurd ⟨eok_end p (by omega) hr ho hd (by rw [pow_succ]; omega) e1 k1,
      eok_end p (by omega) hr ho hd (by rw [pow_succ]; omega) (List.cons.inj e2).1 k2,
      fun h1 h2 => (np ⟨h1,h2⟩).elim⟩ bad
end

/-- Selection of the examined reads in a clean verifier trace.
No independence or absence of collisions is assumed for static sites. -/
def WinnersLaw : Prop :=
  ∀ {w : Plant} {raw : CtrTab} {pa : PrfTab} (pm : MsgTab) (base : Hash),
    let h := planted w.key (w.tab pa pm raw) base
    let W := wordsOf w.vals w.sr raw
    (∀ sd sw q a, openAns w raw sd sw q = some a → h q = a) →
    TreesOk w.vals w.sr → ∀ (sd : List PairedVerify.Item) (checks : List Check) (Q : Query → Prop),
    (∀ g ∈ sd, AliveAt W g.pos) →
    (∀ ch ∈ checks, (∀ g ∈ ch.1, g ∈ sd) ∧ ch.2.1 = signedWords W.words ch.1) →
    Trace h w raw sd checks Q → ¬ Loss w raw checks →
    Winners h (hval w) sd (swOf (signedWords W.words sd)) (scOf W) Q

open S2795.Red (asked asked_bind asked_pure asked_hQuery)
open S2795.Scheme (evalWithAnswerFn_hQuery)
open S2769.Signer (Alone Fit entryLog finishAt)

/- Every examined entry in a successful execution belongs to the log
of a selected subtree. Matching the selected endpoint identifies the
input, even if the answer was read before, or in the batch phase. -/
namespace Log
open PkF (All Below)
variable {w : Plant} {t : STree} {c : Ctx} {q : Query}

def Shape : STree → Tr → Nat → Nat → Prop
  | .ht l _, .tip r, k, i => r = mNonce l.val ∧
      (k = 0 ∧ i < htDeep l.val ∨ k = 1 ∧ htDeep l.val ≤ 2*i) ∧
      leafAtIdx l.val k i < htN l.val
  | .ht l tr, .join .., k, i => k = htHeight l.val ∨ (STree.ht l tr).HasNode k i
  | .fts _, tr, k, i => PkF.FShape tr k i

theorem ht_shape (l : Fin 4) (tr : TreeN l.val) :
    ∀ k d i, k+d = htHeight l.val → i < 2^d → (k = 0 → i < htDeep l.val) →
      All (Shape (.ht l tr)) (shape l.val (htDeep l.val) k d i) k i
  | 0,d,i,e,hi,hl => by
    rw [shape,if_neg l.isLt.ne]
    exact ⟨rfl,.inl ⟨rfl,hl rfl⟩,(hl rfl).trans_le (PkG.ht_sizes l).2.1⟩
  | k+1,d,i,e,hi,_ => by
    obtain ⟨_,_,hh,hs,h2⟩ := PkG.ht_sizes l
    have hp : 2^(d+1) = 2*2^d := pow_succ' _ _
    rw [shape]
    split
    · rename_i h; obtain ⟨_,rfl,h⟩ := h
      rw [show d = htHeight l.val-1 by omega] at hi
      refine ⟨rfl,.inr ⟨rfl,h⟩,?_⟩
      simp only [leafAtIdx, Nat.succ_ne_zero,if_false]; omega
    · rename_i h
      have hz : k = 0 → 2*i < htDeep l.val := fun hk =>
        Nat.lt_of_not_ge (fun ge => h ⟨l.isLt.ne,hk,ge⟩)
      refine ⟨?_,ht_shape l tr k (d+1) _ (by omega) (by omega) hz,
        ht_shape l tr k (d+1) _ (by omega) (by omega) (by intro hk; have := hz hk; omega)⟩
      by_cases h : k+1 = htHeight l.val
      · exact .inl h
      · exact .inr ⟨by omega,by rw [show htHeight l.val - (k+1) = d by omega]; exact hi,by omega⟩

theorem layout (t : STree) : All (Shape t) t.shape t.height 0 := by
  cases t with
  | ht l tr =>
    exact ht_shape l tr _ 0 _ rfl (by decide) (fun _ => lt_of_lt_of_le (by decide) (PkG.ht_sizes l).1)
  | fts p =>
    have he : Shape (.fts p) = PkF.FShape := by funext x k i; cases x <;> rfl
    rw [he]; exact PkF.fshape _ _ _ _

def Bound (w : Plant) (d : NodeCall) : Prop :=
  ∃ x, w.selected d.t d.k d.i = some x ∧
    ((finishAt (w.searchHash d.t) (ctxOf w.vals d.t) d.k d.i d.q).1 = x.val →
      w.input d.t d.k d.i = some (d.n,d.a,d.b))

def Witness (w : Plant) (t : STree) (q : Query) : Prop :=
  (∃ d : NodeCall, d.t = t ∧ d.Ok ∧ Bound w d ∧
    q ∈ entryLog (w.searchHash t) (ctxOf w.vals t) d.k d.i d.q) ∨
  (∃ (l : Fin 4) (tr : TreeN l.val) (lf : Fin (htN l.val)) (n : Fin (mNonce l.val)) (x : VT),
    t = .ht l tr ∧ q = canonicalQuery w.vals (.htLeaf l tr lf n) ∧
    w.selected t (shallow l.val lf.val) (leafIdx l.val lf.val) = some x ∧
    (merkleNodeOf (w.searchHash t q) = x.val → n.val = nonceOf x))

theorem leaf {l : Fin 4} {tr : TreeN l.val} {r k i n : Nat} {x : VT}
    (hs : Shape (.ht l tr) (.tip r) k i) (hn : n < r)
    (hx : w.selected (.ht l tr) k i = some x)
    (hm : q ∈ entryLog (w.searchHash (.ht l tr)) (ctxOf w.vals (.ht l tr)) k i
      ((ctxOf w.vals (.ht l tr)).ask k i n 0 0))
    (hu : Signer.tv (w.searchHash (.ht l tr)) (ctxOf w.vals (.ht l tr)) k i n = x.val →
      n = nonceOf x) : Witness w (.ht l tr) q := by
  obtain ⟨rfl,h,hi⟩ := hs
  have ha : k = 0 ∨ k = 1 ∧ htDeep l.val ≤ 2*i := h.imp And.left id
  have he : shallow l.val (leafAtIdx l.val k i) = k ∧ leafIdx l.val (leafAtIdx l.val k i) = i := by
    rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> simp only [leafAtIdx,shallow,leafIdx,if_true,Nat.one_ne_zero,if_false] <;> split_ifs <;> omega
  let s := Site.htLeaf l tr ⟨_,hi⟩ ⟨_,hn⟩
  have ec : (ctxOf w.vals (.ht l tr)).ask k i n 0 0 = canonicalQuery w.vals s := by
    simp only [ctxOf,htCtx,if_pos ha]
    have eq : (leafVals w.vals l tr).getD (leafAtIdx l.val k i) [] =
        (parents s).map (labelNode w.vals) := by
      simp [leafVals,List.getD_eq_getElem?_getD,s,parents,hi]
    rw [eq]; rfl
  change q ∈ [_] ++ asked _ (pure _) at hm
  rw [asked_pure,List.append_nil,List.mem_singleton] at hm
  subst q
  exact .inr ⟨l,tr,⟨_,hi⟩,⟨_,hn⟩,x,rfl,ec,by dsimp only; rw [he.1,he.2]; exact hx,hu⟩

theorem branch {k i b n : Nat} {u v : Tr} (hs : Shape t (.join b n u v) k i)
    (hk : k < t.height) (hi : i < 2^(t.height-k)) :
    t.HasNode k i ∧ 0 < k ∧ (ctxOf w.vals t).ask k i = t.ask k i := by
  cases t with
  | fts => exact ⟨⟨hk,hi⟩,hs,rfl⟩
  | ht l tr =>
    have hn := hs.resolve_left (ne_of_lt hk)
    have h : ¬ (k = 0 ∨ k = 1 ∧ htDeep l.val ≤ 2*i) := by have := hn.2.2; omega
    exact ⟨hn,by omega,by simp only [ctxOf,htCtx,STree.ask,if_neg h]⟩

theorem entries (hb : Below w.vals t c) :
    ∀ {s k i L x}, k < t.height → i < 2^(t.height-k) → All (Shape t) s k i →
      w.selected t k i = some x → Fit (w.searchHash t) c s k i L →
      Alone (w.searchHash t) c s k i L x → q ∈ L.log (w.searchHash t) c k i → Witness w t q
  | .tip r,k,i,.tip ns,.low v j m,hk,hi,hs,hx,hf,ha,hm => by
    obtain ⟨n,hn,he⟩ := List.mem_flatMap.mp hm
    have hn' := hf.2.2 _ hn
    have hu := ha.2.2.2 _ hn
    rw [hb.ask k hk,hb.lv,entryLog,hb.finish] at he
    rw [Signer.tv,Signer.tipOut,hb.ask k hk,hb.lv,finishAt,hb.finish] at hu
    cases t with
    | ht l tr => exact leaf hs hn' hx he hu
    | fts p =>
      obtain ⟨rfl,rfl⟩ := hs
      change i < 2^(posULog p.val+3-0) at hi
      rw [Nat.sub_zero,pow_add,Nat.mul_comm] at hi
      let a : PkF.Tip := ⟨p,i,n,hi,hn'⟩
      refine .inl ⟨a.node w.vals,rfl,a.ok _,⟨_,hx,fun e => ?_⟩,he⟩
      have eq := hu e
      change w.input (.fts p) 0 i = some (n,(ownerTops w.vals p).getD i 0)
      rw [Plant.input,hx,Option.bind_some,SignU.low_inputs _ _ hi,eq]
  | .join b n u v,k,i,.join ps L R,.up x a a' m,hk,hi,hs,hx,hf,ha,hm => by
    obtain ⟨hnode,hk0,eq⟩ := branch (w := w) hs.1 hk hi
    have hj : 2*i+1 < 2^(t.height-(k-1)) := by
      rw [show t.height-(k-1) = t.height-k+1 by omega,pow_succ]; omega
    have kids : w.selected t (k-1) (2*i) = some a ∧ w.selected t (k-1) (2*i+1) = some a' := by
      obtain ⟨p,hp,e⟩ := Option.bind_eq_some_iff.mp hx
      rw [← Nat.sub_add_cancel hk0] at e
      obtain ⟨left,right⟩ := sub_child (p := p) (k := k-1) (i := i) (v := x) (m := m)
        (l := a) (r := a') (by omega) e
      simp only [Plant.selected,chosenA,hp,Option.bind_some,left,right,and_self]
    rw [Signer.Lt.log,List.mem_append,List.mem_append] at hm
    rcases hm with hm | hm | hm
    · obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp hm
      have hu := ha.2.2.2.1 p hp
      rw [hb.ask k hk,eq,entryLog,hb.finish] at he
      rw [Signer.jv,Signer.joinOut,hb.ask k hk,eq,finishAt,hb.finish] at hu
      refine .inl ⟨⟨t,k,i,0,p.1,p.2⟩,rfl,⟨hnode,STree.nCap_pos _,fun _ => rfl⟩,⟨_,hx,fun e => ?_⟩,he⟩
      have hh := hu e
      change w.input t k i = some (0,p)
      rw [Plant.input,hx,Option.bind_some,hh]; rfl
    · exact entries hb (s := u) (k := k-1) (i := 2*i) (by omega) (by omega) hs.2.1 kids.1 hf.2.2.2.1 ha.2.2.2.2.1 hm
    · exact entries hb (s := v) (k := k-1) (by omega) hj hs.2.2 kids.2 hf.2.2.2.2 ha.2.2.2.2.2 hm
  | .tip _,_,_,.join ..,_,_,_,_,_,hf,_,_ => hf.elim
  | .join ..,_,_,.tip _,_,_,_,_,_,hf,_,_ => hf.elim
  | .tip _,_,_,.tip _,.up ..,_,_,_,_,_,ha,_ => ha.elim
  | .join ..,_,_,.join ..,.low ..,_,_,_,_,_,ha,_ => ha.elim

end Log

namespace Log
open PkF (All Below)
variable {w : Plant} {t : STree} {q : Query} {p : VT × VT} {c : Ctx}

theorem menu (hp : pairA w.vals (w.sr t) t = some p)
    (hb : Below w.vals t c) (hs : All (Shape t) t.shape t.height 0)
    (hl : 0 < t.height)
    (ht : ∀ b n u v, t.shape = .join b n u v →
      ∃ L R, Fit (w.searchHash t) c u (t.height-1) 0 L ∧
        Fit (w.searchHash t) c v (t.height-1) 1 R ∧
        Alone (w.searchHash t) c u (t.height-1) 0 L p.1 ∧
        Alone (w.searchHash t) c v (t.height-1) 1 R p.2 ∧
        q ∈ PkF.Menu.below (w.searchHash t) c t.height L R) :
    Witness w t q := by
  have good := PkF.pair_good w t hp
  cases e : t.shape with
  | tip => rw [e] at good; exact good.elim
  | join b n u v =>
    obtain ⟨L,R,fl,fr,al,ar,hm⟩ := ht b n u v e
    rw [e] at hs
    have hh : t.height - (t.height - 1) = 1 := by omega
    rcases List.mem_append.mp hm with hm | hm
    · refine entries hb (by omega) (by rw [hh]; decide) hs.2.1 ?_ fl al hm
      rw [Plant.selected,chosenA,hp,Option.bind_some,sub_top p (by omega)]
      rfl
    · refine entries hb (by omega) (by rw [hh]; decide) hs.2.2 ?_ fr ar hm
      rw [Plant.selected,chosenA,hp,Option.bind_some,sub_top p (by omega)]
      rfl

theorem witness (hp : pairA w.vals (w.sr t) t = some p)
    (hm : q ∈ (treeRun w.vals (w.sr t) t).tape) (hq : queryTag q = TAG_CIRCUIT) :
    Witness w t q := by
  have hv := Memo.realizes (fixedLeaf w.vals) (stream (w.sr t)) (treeProg w.vals t)
  have he : evalWithAnswerFn (w.searchHash t) (treeProg w.vals t) = some p := hv.1.trans hp
  have hx : q ∈ asked (w.searchHash t) (treeProg w.vals t) := hv.2.symm ▸ hm
  have hh : 0 < t.height := by
    cases t with
    | ht l => exact Nat.lt_trans Nat.one_pos (PkG.ht_sizes l).2.2.1
    | fts => exact Nat.zero_lt_succ _
  rw [treeProg] at he hx
  cases hu : t.up with
  | none =>
    rw [hu] at he hx
    dsimp only [srchM] at he hx
    have plain : Signer.Plain (ctxOf w.vals t) := by
      cases t with
      | ht => exact fun _ _ _ => rfl
      | fts => rw [up_fts] at hu; cases hu
    refine menu hp (c := ctxOf w.vals t) ⟨⟨fun _ _ => rfl,rfl⟩,rfl⟩ (layout t) hh ?_
    intro b n u v e
    rw [e] at he hx
    obtain ⟨L,R,hqs,fl,fr,hg⟩ := Signer.search2_log (w.searchHash t) _ plain b n u v t.height
    obtain ⟨_,al,ar⟩ := hg p he
    exact ⟨L,R,fl,fr,al,ar,by rw [PkF.Menu.below,Signer.Lt.log_plain _ _ plain,
      Signer.Lt.log_plain _ _ plain]; exact hqs.mem_iff.mp hx⟩
  | some f =>
    rw [hu] at he hx
    obtain rfl := up_some hu
    dsimp only [realU] at he hx
    refine menu hp (PkF.below_up w.vals f) (layout _) hh ?_
    intro b n u v e
    rw [e] at he hx
    obtain ⟨L,R,fl,fr,al,ar,hm⟩ := PkF.Menu.full _ _ _ he
    refine ⟨L,R,fl,fr,al,ar,(hm q ?_).mp hx⟩
    intro a b eq
    rw [eq,Unsent4.ask_root,Unsent4.msg_tag] at hq
    exact absurd hq (by decide)

theorem read (hf : Found w t) (hm : q ∈ callsOf w.vals (w.sr t) t)
    (hq : queryTag q = TAG_CIRCUIT) :
    ∃ d : NodeCall, d.t = t ∧ d.Ok ∧ Bound w d ∧
      q ∈ entryLog (w.searchHash t) (ctxOf w.vals t) d.k d.i d.q := by
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp hf
  have ht := (PkF.HT.Trace.mem_tape (fixedLeaf w.vals) (stream (w.sr t))
    (treeProg w.vals t) [] hm).resolve_left List.not_mem_nil
  refine (witness hp ht hq).resolve_right ?_
  rintro ⟨l,tr,lf,n,x,rfl,rfl,_⟩
  have hn := Memo.callsOf_fresh hm
  let s := Site.htLeaf l tr lf n
  rw [fixedLeaf,canonicalQuery,PkG.frame_siteQuery s _ (List.length_map _) rfl rfl] at hn
  simp [s] at hn

theorem bound {d : NodeCall} (hd : d.Ok) (hf : Found w d.t)
    (hm : d.q ∈ callsOf w.vals (w.sr d.t) d.t) : Bound w d := by
  obtain ⟨c,he,hc,hb,hl⟩ := read hf hm (PkG.tag_node _)
  have eq : d.q = c.q := by
    rw [← he] at hl
    obtain ⟨t,k,i,n,a,b⟩ := c
    cases t with
    | ht =>
      rw [entryLog] at hl
      change d.q ∈ [_] ++ asked _ (pure _) at hl
      simpa only [asked_pure,List.append_nil,List.mem_singleton] using hl
    | fts p =>
      exact PkF.Menu.entry _ _ (v := w.vals) (p := p) ⟨⟨fun _ _ => rfl,rfl⟩,rfl⟩ hd hc.1.1 hc.1.2 hl
  rwa [PkACD.nodeCall_inj hd hc eq]

end Log

/-- The selected guard exists at each step of a successful F search. -/
theorem guard_present {w : Plant} {p : PosN} (hf : Found w (.fts p)) (o d i st : Nat)
    (ho : o < posU p.val) (hd : d < 3) (hi : i < 2^(d+1)) :
    ∃ x, w.guardAt p o d i st = some x := by
  obtain ⟨pair,hp⟩ := Option.isSome_iff_exists.mp hf
  have hc := fts_complete (u := posULog p.val) (by unfold posULog; omega)
    (fitsPair_good (PkF.pair_good w _ hp))
  rw [Plant.guardAt,Plant.start,Plant.input,Plant.selected,chosenA,hp,Option.bind_some,STree.height]
  interval_cases d
  · obtain ⟨a,b,c,m,e⟩ := hc.up (k := 2) (by omega) (by decide) (2^(0+1)*o+i)
    rw [Nat.sub_zero,e]; exact ⟨_,rfl⟩
  · obtain ⟨a,b,c,m,e⟩ := hc.up (k := 1) (by omega) (by decide) (2^(1+1)*o+i)
    rw [show 2-1=1 by decide,e]; exact ⟨_,rfl⟩
  · obtain ⟨a,n,m,e⟩ := hc.low (by omega) (2^(2+1)*o+i)
    rw [Nat.sub_self,e,Option.bind_some,SignU.low_inputs _ _ (by change 8*o+i < 8*posU p.val; change i < 8 at hi; omega)]
    exact ⟨_,rfl⟩

namespace Log

variable {w : Plant} {p : PosN} {q : Query}

noncomputable def along (w : Plant) (p : PosN) (o d i st : Nat) (x : Node) :=
  evalWithAnswerFn (w.searchHash (.fts p)) (ftsChainM p.val 0 o d i 0 st x)

theorem endpoint {k i : Nat} {x : VT} (hk : k < 3)
    (hi : i < 2^(posULog p.val+3-k)) (hx : w.selected (.fts p) k i = some x) :
    let d := 2-k
    let m := 2^(d+1)
    w.guardAt p (i/m) d (i%m) (cap 0 d) = some x.val ∧
    ∀ q, (finishAt (w.searchHash (.fts p)) (ctxOf w.vals (.fts p)) k i q).1 =
      along w p (i/m) d (i%m) (cap 0 d) (chainNodeOf (w.searchHash (.fts p) q)) := by
  interval_cases k
  · rw [Nat.sub_zero,pow_add,Nat.mul_comm] at hi
    constructor
    · exact PkF.end_eighth p (i/8) (i%8) (Nat.div_lt_of_lt_mul hi)
        (Nat.mod_lt i (by decide)) (by rw [show 8*(i/8)+i%8 = i by omega];exact hx)
    · exact fun _ => PkF.finish_zero _ _ _ _ _ _
  · rw [show posULog p.val+3-1 = posULog p.val+2 by omega,pow_add,Nat.mul_comm] at hi
    constructor
    · exact PkF.end_quarter p (i/4) (i%4) (Nat.div_lt_of_lt_mul hi)
        (Nat.mod_lt i (by decide)) (by rw [show 4*(i/4)+i%4 = i by omega];exact hx)
    · exact fun _ => PkF.finish_zero _ _ _ _ _ _
  · rw [show posULog p.val+3-2 = posULog p.val+1 by omega,pow_succ'] at hi
    constructor
    · exact PkF.end_half p (i/2) (i%2) (Nat.div_lt_of_lt_mul hi)
        (Nat.mod_lt i (by decide)) (by rw [show 2*(i/2)+i%2 = i by omega];exact hx)
    · exact fun _ => PkF.finish_zero _ _ _ _ _ _

theorem resolve {d : NodeCall} (hd : d.Ok) (hb : Bound w d)
    (hh : HitNode d (w.searchHash d.t d.q) w) :
    w.input d.t d.k d.i = some (d.n,d.a,d.b) := by
  obtain ⟨x,hx,hu⟩ := hb
  apply hu
  obtain ⟨t,k,i,n,a,b⟩ := d
  cases t with
  | ht =>
    obtain ⟨y,hy,he⟩ := hh
    obtain rfl := Option.some.inj (hy.symm.trans hx)
    exact he
  | fts p =>
    simp only [HitNode] at hh
    split at hh
    · rename_i hk
      obtain ⟨eg,ef⟩ := endpoint hk hd.1.2 hx
      rw [Plant.guardAt,show 2-(2-k) = k by omega,
        Nat.div_add_mod,hh,Option.map_some] at eg
      exact (ef _).trans (Option.some.inj eg)
    · rename_i hk
      obtain ⟨y,hy,he⟩ := hh
      obtain rfl := Option.some.inj (hy.symm.trans hx)
      match k with
      | 0 | 1 | 2 => omega
      | _+3 => exact he

end Log

structure Clean (h : Hash) (w : Plant) (raw : CtrTab) (sd : List PairedVerify.Item)
    (checks : List Check) (Q : Query → Prop) : Prop extends Trace h w raw sd checks Q where
  agree : ∀ ds ws q a, openAns w raw ds ws q = some a → h q = a
  safe : ¬ Loss w raw checks
  alive : ∀ g ∈ sd, AliveAt (wordsOf w.vals w.sr raw) g.pos
  prior : ∀ ch ∈ checks, (∀ g ∈ ch.1, g ∈ sd) ∧ ch.2.1 = signedWords (wordsOf w.vals w.sr raw).words ch.1

namespace Clean
variable {w : Plant} {h : Hash} {raw : CtrTab} {checks : List Check} {sd : List PairedVerify.Item}
    {Q : Query → Prop} (H : Clean h w raw sd checks Q)
local notation "W" => wordsOf w.vals w.sr raw
local notation "sw" => signedWords (CWords.words W) sd

include H

theorem forced {q : Query} (hq : Q q) (ht : queryTag q ≠ TAG_H_MSG)
    (hit : ∀ ds ws, queryBad (W).words ds ws q (h q) w) :
    openAns w raw sd sw q = some (h q) := by
  rcases H.known _ hq with ho | hm | ⟨ch,hc,e⟩
  · obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp ho
    exact ha.trans (congrArg some (H.agree _ _ _ _ ha).symm)
  · obtain ⟨_,e⟩ := Option.isSome_iff_exists.mp hm
    exact (ht (queryTag_of_hMsgFrameM e)).elim
  · refine (H.safe (.inl (.inl ⟨ch,hc,?_⟩))).elim
    rw [Check.bad,H.answered ch hc,e]
    exact hit _ _

omit H in
theorem memo_eq {t : STree} {q : Query} {v : Prop} {y : BitVec 256}
    (ho : openRead w t q v = some y) :
    q ∈ callsOf w.vals (w.sr t) t ∧ v ∧ w.searchHash t q = y := by
  simp only [openRead,Plant.readAt] at ho
  split_ifs at ho with hv hm
  refine ⟨hm,hv,?_⟩
  rw [Plant.searchHash,Memo.oracle,Memo.answer,Memo.callsOf_fresh hm]
  exact Option.some.inj ho

theorem node {d : NodeCall} (hd : d.Ok) (hq : Q d.q) (hit : HitNode d (h d.q) w) :
    w.input d.t d.k d.i = some (d.n,d.a,d.b) ∧
    ¬ EarlyNode sd sw d w ∧ d.q ∈ callsOf w.vals (w.sr d.t) d.t := by
  have ho := H.forced hq (by rw [PkG.tag_node];decide) fun ds ws => by
    simp only [queryBad,PkG.frame_node hd,PkG.nodeFrame_q hd]
    exact .inr hit
  simp only [openAns,PkG.frame_node hd,PkG.nodeFrame_q hd] at ho
  obtain ⟨hm,hn,eq⟩ := memo_eq ho
  have hf : Found w d.t := by
    obtain ⟨t,k,i,n,a,b⟩ := d
    have hs : ∃ x, w.selected t k i = some x := by
      cases t with
      | ht => exact ⟨_,hit.choose_spec.1⟩
      | fts =>
        simp only [HitNode] at hit
        split at hit
        · obtain ⟨_,he,_⟩ := Option.map_eq_some_iff.mp hit
          obtain ⟨x,hx,_⟩ := Option.bind_eq_some_iff.mp he
          exact ⟨x,hx⟩
        · exact ⟨_,hit.choose_spec.1⟩
    obtain ⟨x,hx⟩ := hs
    obtain ⟨p,hp,_⟩ := Option.bind_eq_some_iff.mp hx
    exact Option.isSome_iff_exists.mpr ⟨p,hp⟩
  exact ⟨Log.resolve hd (Log.bound hd hf hm) (by rwa [eq]),hn,hm⟩

end Clean

namespace Clean
variable {w : Plant} {h : Hash} {raw : CtrTab} {checks : List Check} {sd : List PairedVerify.Item}
    {Q : Query → Prop} (H : Clean h w raw sd checks Q)
local notation "W" => wordsOf w.vals w.sr raw
local notation "sw" => signedWords (CWords.words W) sd
include H

theorem ht (p : HTPos) {l k i : Nat} (hl : l < 4) (a b : Node)
    (hn : (tAt p hl).HasNode (k+1) i)
    (hq : Q (wireHN l (htTree l p.nat) i k 0 a b))
    (hit : merkleNodeOf (h (wireHN l (htTree l p.nat) i k 0 a b)) =
      (hval w).nd l (htTree l p.nat) (k+1) i) :
    a = (hval w).nd l (htTree l p.nat) k (2*i) ∧
    b = (hval w).nd l (htTree l p.nat) k (2*i+1) := by
  let t := tAt p hl
  let d : NodeCall := ⟨t,k+1,i,0,a,b⟩
  have hd : d.Ok := ⟨hn,STree.nCap_pos _,fun _ => rfl⟩
  have he : d.q = wireHN l (htTree l p.nat) i k 0 a b := PkACD.ht_ask hn _ _ _
  rw [← he] at hq hit
  rw [nd_at w p hl] at hit ⊢
  rw [nd_at w p hl]
  change merkleNodeOf (h d.q) = ((pairA w.vals (w.sr t) t).map fun x =>
    valAt (htHeight l) x (k+1) i).getD (BitVec.allOnes 129) at hit
  cases e : pairA w.vals (w.sr t) t with
  | none => rw [e] at hit; exact (never _ hit).elim
  | some pair =>
    obtain ⟨x,u,v,m,hx⟩ := ht_up (l := ⟨l,hl⟩) (fitsPair_good (PkF.pair_good w t e))
      (k := k) (i := i) hn.1 hn.2.1 (by have := hn.2.2; dsimp only at *; omega)
    have hs : w.selected t (k+1) i = some (.up x u v m) := by
      rw [Plant.selected,chosenA,e]; exact hx
    simp only [e,Option.map_some,Option.getD_some,valAt,hx] at hit
    have hu := (H.node hd hq ⟨_,hs,hit⟩).1
    change w.input t (k+1) i = some (0,a,b) at hu
    rw [Plant.input,hs,Option.bind_some] at hu
    obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp
      (show (u.val,v.val) = (a,b) from congrArg Prod.snd (Option.some.inj hu))
    obtain ⟨ha,hb⟩ := sub_child (p := pair) (k := k) (i := i)
      (v := x) (m := m) (l := u) (r := v) hn.1 hx
    unfold ndOf
    unfold t tAt at e
    simp only [e,Option.map_some,Option.getD_some,valAt,ha,hb,and_self]

omit H in
theorem route (p : HTPos) {l : Nat} (hl : l < 4) (j : Nat) (hj : j ≤ lvls l (p.leafAt l)) :
    (tAt p hl).HasNode (shallow l (p.leafAt l)+j+1) (leafIdx l (p.leafAt l)/2^(j+1)) := by
  let lf := p.leafAt l
  obtain ⟨hi,he⟩ := leafIdx_top l hl lf (Red.leafAt_lt p hl)
  have hh : 1 < htHeight l := (PkG.ht_sizes ⟨l,hl⟩).2.2.1
  change j ≤ lvls l lf at hj
  change (STree.ht ⟨l,hl⟩ _).HasNode (shallow l lf+j+1) (leafIdx l lf/2^(j+1))
  rw [STree.HasNode]
  dsimp only
  refine ⟨by omega,?_,?_⟩
  · rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_succ'] at hi
    rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add,
      show htHeight l - (shallow l lf+j+1) + (j+1) = lvls l lf+2 by omega]
    exact hi
  · by_cases hj : shallow l lf + j + 1 = 1
    · obtain rfl : j = 0 := by omega
      have := (PkG.ht_sizes ⟨l,hl⟩).2.2.2.2
      dsimp only at this
      right
      refine ⟨hj,?_⟩
      unfold shallow at hj
      unfold leafIdx
      split_ifs at * <;> norm_num <;> omega
    · left; omega

omit H in
theorem f_node {u : PosN} (hf : Found w (.fts u)) (k i : Nat) (hk : k < posULog u.val) :
    ∃ x, w.selected (.fts u) (k+3) i = some x := by
  obtain ⟨pair,hp⟩ := Option.isSome_iff_exists.mp hf
  have hc := fts_complete (u := posULog u.val) (by unfold posULog; omega)
    (fitsPair_good (PkF.pair_good w (.fts u) hp))
  obtain ⟨x,e,_⟩ := hc.node (posULog u.val-1-k) (k+3) i (by omega)
  refine ⟨x,?_⟩
  rw [Plant.selected,chosenA,hp,Option.bind_some,STree.height]
  exact e

omit H in
theorem above {p : HTPos} {k i : Nat} {y : BitVec 256} (hk : k < p.uLog)
    (hit : merkleNodeOf y = (hval w).tr p.nat k i) :
    Found w (.fts (posFin p)) ∧ ∃ x, w.selected (.fts (posFin p)) (k+3) i = some x ∧
      merkleNodeOf y = x.val := by
  rw [tr_at,treeVal] at hit
  split at hit
  swap
  · exact (never y hit).elim
  rename_i hf
  have ht : posULog (posFin p).val = p.uLog := SignU.posULog_nat _
  obtain ⟨x,hs⟩ := f_node (u := posFin p) (w := w) hf k i (by rwa [ht])
  rw [hs,Option.map_some,Option.getD_some] at hit
  exact ⟨hf,x,hs,hit⟩

theorem upper (p : HTPos) (k i : Nat) (a b : Node) (hk : k+1 < p.uLog)
    (hi : i < 2^(p.uLog-1-k)) (hq : Q (wireBgsMerkle p.nat k i a b))
    (hit : merkleNodeOf (h (wireBgsMerkle p.nat k i a b)) = (hval w).tr p.nat (k+1) i) :
    a = (hval w).tr p.nat k (2*i) ∧ b = (hval w).tr p.nat k (2*i+1) := by
  let t := STree.fts (posFin p)
  let c : NodeCall := ⟨t,k+4,i,0,a,b⟩
  have ht : posULog (posFin p).val = p.uLog := SignU.posULog_nat _
  have hh : k+4 < posULog (posFin p).val + 3 := by omega
  have hi' : i < 2^(posULog (posFin p).val+3-(k+4)) := by
    rwa [show posULog (posFin p).val+3-(k+4) = p.uLog-1-k by omega]
  have hc : c.Ok := ⟨⟨hh,hi'⟩,STree.nCap_pos _,fun _ => rfl⟩
  have he : c.q = wireBgsMerkle p.nat k i a b := rfl
  rw [← he] at hq hit
  obtain ⟨hf,x,hx,hy⟩ := above hk hit
  rw [show k+1+3 = k+4 by omega] at hx
  have heq : HitNode c (h c.q) w := by
    simp only [HitNode,c,t,if_neg (show ¬ k+4 < 3 by omega)]
    exact ⟨x,hx,hy⟩
  have hu := (H.node hc hq heq).1
  obtain ⟨l,r,hl,hr,ha,hb⟩ := PkF.children (k := k+3) hh hu
  unfold Found at hf
  dsimp only [c] at hl hr
  rw [tr_at,tr_at,treeVal,treeVal,if_pos hf,if_pos hf,hl,hr]
  exact ⟨ha,hb⟩

end Clean

theorem never_chain (y : BitVec 256) : chainNodeOf y ≠ BitVec.allOnes 129 := fun h => by
  have h1 := congrArg BitVec.toNat h
  have h2 := (y.extractLsb' 0 121).isLt
  have h3 : (y.extractLsb' 128 64).toNat % HI_A < HI_A := Nat.mod_lt _ (by decide)
  have h4 : HI_A < 256 := by decide
  rw [chainNodeOf, BitVec.toNat_ofNat, BitVec.toNat_allOnes, Nat.mod_eq_of_lt (by omega)] at h1
  omega

theorem private_hit {w : Plant} {p : HTPos} {o d i st : Nat} {y : BitVec 256}
    (ho : o < p.U) (hd : d < 3) (hi : i < 2^(d+1))
    (hit : chainNodeOf y = (hval w).ed p.nat 0 o d i st) :
    Found w (.fts (posFin p)) ∧ w.guardAt (posFin p) o d i st = some (chainNodeOf y) := by
  rw [ed_at,edgeVal,if_pos ⟨rfl,hd⟩] at hit
  split at hit
  swap
  · exact (never_chain y hit).elim
  rename_i hf
  obtain ⟨x,hx⟩ := guard_present (w := w) (p := posFin p) hf o d i st
    (by rwa [SignU.posU_nat]) hd hi
  rw [hx,Option.getD_some] at hit
  exact ⟨hf,hx.trans (congrArg some hit.symm)⟩

theorem private_ok {w : Plant} {p : HTPos} {o d i st : Nat} {sd : List PairedVerify.Item} {x : Node}
    (hf : Found w (.fts (posFin p))) (hd : d < 3)
    (hx : w.guardAt (posFin p) o d i st = some x)
    (hk : CodeW.View.EdgeK (posU (posFin p).val) (hist sd (posFin p).val) 0 o d i st) :
    EOk (hval w) sd p 0 o d i st x := by
  unfold Found at hf
  constructor
  · rw [ed_at,edgeVal,if_pos ⟨rfl,hd⟩,if_pos hf,hx]; rfl
  · change CodeW.View.EdgeK (posU p.nat) (hist sd p.nat) _ _ _ _ _ at hk
    rwa [posU_nat,hist_nat] at hk

theorem incident_ok {w : Plant} {p : HTPos} {o d i : Nat} {sd : List PairedVerify.Item} {a b : Node}
    (hf : Found w (.fts (posFin p))) (hd : d < 3)
    (h1 : w.guardAt (posFin p) o d i (cap 0 d) = some a)
    (h2 : w.guardAt (posFin p) o d (i+1) (cap 0 d) = some b)
    (hn : ¬ Incident sd (posFin p) o d i a b a b) :
    EOk (hval w) sd p 0 o d i (cap 0 d) a ∧ EOk (hval w) sd p 0 o d (i+1) (cap 0 d) b :=
  ⟨private_ok hf hd h1 (Classical.byContradiction fun h => hn (.inl ⟨h,rfl⟩)),
   private_ok hf hd h2 (Classical.byContradiction fun h => hn (.inr ⟨h,rfl⟩))⟩

namespace Clean
variable {w : Plant} {h : Hash} {raw : CtrTab} {checks : List Check} {sd : List PairedVerify.Item}
    {Q : Query → Prop} (H : Clean h w raw sd checks Q)
local notation "W" => wordsOf w.vals w.sr raw
local notation "sw" => signedWords (CWords.words W) sd
include H

theorem owner (p : HTPos) (o : Nat) (ab : Node × Node) (ho : o < p.U)
    (hq : Q (wireRootN p.nat o 0 ab.1 ab.2))
    (hit : merkleNodeOf (h (wireRootN p.nat o 0 ab.1 ab.2)) = (hval w).tr p.nat 0 o) :
    TopOk (hval w) sd p 0 o ab := by
  let z := posFin p
  let c : NodeCall := ⟨.fts z,3,o,0,ab.1,ab.2⟩
  have h0 : 0 < posULog z.val := by unfold posULog; omega
  have ho' : o < posU z.val := by rwa [SignU.posU_nat]
  have hc : c.Ok := ⟨⟨by change 3 < posULog z.val + 3; omega,
    by change o < 2^(posULog z.val+3-3); rwa [Nat.add_sub_cancel]⟩,STree.nCap_pos _,fun _ => rfl⟩
  obtain ⟨hf,x,hx,he⟩ := above (by unfold HTPos.uLog; omega) hit
  obtain ⟨hu,hn,hm⟩ := H.node (d := c) hc hq ⟨x,hx,he⟩
  have hs : w.input (.fts z) 3 o = some (0,ab.1,ab.2) := hu
  obtain ⟨l,r,hl,hr,ha,hb⟩ := PkF.children (k := 2) (by omega) hs
  have h1 := (PkF.end_half z o 0 ho' (by decide) hl).trans (congrArg some ha.symm)
  have h2 := (PkF.end_half z o 1 ho' (by decide) hr).trans (congrArg some hb.symm)
  exact incident_ok hf (by decide) h1 h2 fun h => hn ⟨hm,0,_,_,hs,h⟩

theorem half (p : HTPos) (o i : Nat) (a b : Node) (ho : o < p.U) (hi : i < 2)
    (hq : Q (wireBgsNode p.nat 0 o 1 i a b))
    (hit : chainNodeOf (h (wireBgsNode p.nat 0 o 1 i a b)) = (hval w).ed p.nat 0 o 0 i 0) :
    EOk (hval w) sd p 0 o 1 (2*i) (cap 0 1) a ∧ EOk (hval w) sd p 0 o 1 (2*i+1) (cap 0 1) b := by
  let z := posFin p
  let c : NodeCall := ⟨.fts z,2,2*o+i,0,a,b⟩
  have ho' : o < posU z.val := by rwa [SignU.posU_nat]
  have hi' : 2*o+i < 2^(posULog z.val+3-2) := by
    rw [show posULog z.val+3-2 = posULog z.val+1 by omega,pow_succ']
    change 2*o+i < 2 * posU z.val; omega
  have hc : c.Ok := ⟨⟨by change 2 < posULog z.val + 3; omega,hi'⟩,STree.nCap_pos _,fun _ => rfl⟩
  have div : (2*o+i)/2 = o := by omega
  have mod : (2*o+i)%2 = i := by omega
  have eq : c.q = wireBgsNode p.nat 0 o 1 i a b := by
    change wireBgsNode p.nat 0 ((2*o+i)/2) 1 ((2*o+i)%2) a b = _
    rw [div,mod]
  rw [← eq] at hq hit
  obtain ⟨hf,he⟩ := private_hit ho (by decide) hi hit
  have hhit : HitNode c (h c.q) w := by
    change Option.map id (w.start c.t 2 (2*o+i)) = _ at he
    rw [Option.map_id_fun] at he; exact he
  obtain ⟨hu,hn,hm⟩ := H.node hc hq hhit
  have hs : w.input (.fts z) 2 (2*o+i) = some (0,a,b) := hu
  obtain ⟨l,r,hl,hr,ha,hb⟩ := PkF.children (k := 1) (by omega) hs
  rw [show 2*(2*o+i) = 4*o+2*i by omega] at hl hr
  rw [Nat.add_assoc] at hr
  have h1 := (PkF.end_quarter z o (2*i) ho' (by omega) hl).trans (congrArg some ha.symm)
  have h2 := (PkF.end_quarter z o (2*i+1) ho' (by omega) hr).trans (congrArg some hb.symm)
  apply incident_ok hf (by decide) h1 h2
  intro hi
  apply hn
  refine ⟨hm,0,a,b,hs,?_⟩
  change Incident sd z ((2*o+i)/2) 1 (2*((2*o+i)%2)) a b a b
  rwa [div,mod]

theorem quarter (p : HTPos) (o i : Nat) (a b : Node) (ho : o < p.U) (hi : i < 4)
    (hq : Q (wireBgsNode p.nat 0 o 2 i a b))
    (hit : chainNodeOf (h (wireBgsNode p.nat 0 o 2 i a b)) = (hval w).ed p.nat 0 o 1 i 0) :
    EOk (hval w) sd p 0 o 2 (2*i) (cap 0 2) a ∧ EOk (hval w) sd p 0 o 2 (2*i+1) (cap 0 2) b := by
  let z := posFin p
  let c : NodeCall := ⟨.fts z,1,4*o+i,0,a,b⟩
  have ho' : o < posU z.val := by rwa [SignU.posU_nat]
  have hi' : 4*o+i < 2^(posULog z.val+3-1) := by
    rw [show posULog z.val+3-1 = posULog z.val+2 by omega,pow_add,Nat.mul_comm (2^posULog z.val)]
    change 4*o+i < 4 * posU z.val; omega
  have hc : c.Ok := ⟨⟨by change 1 < posULog z.val + 3; omega,hi'⟩,STree.nCap_pos _,fun _ => rfl⟩
  have div : (4*o+i)/4 = o := by omega
  have mod : (4*o+i)%4 = i := by omega
  have eq : c.q = wireBgsNode p.nat 0 o 2 i a b := by
    change wireBgsNode p.nat 0 ((4*o+i)/4) 2 ((4*o+i)%4) a b = _
    rw [div,mod]
  rw [← eq] at hq hit
  obtain ⟨hf,he⟩ := private_hit ho (by decide) hi hit
  have hhit : HitNode c (h c.q) w := by
    change Option.map id (w.start c.t 1 (4*o+i)) = _ at he
    rw [Option.map_id_fun] at he; exact he
  obtain ⟨hu,hn,hm⟩ := H.node hc hq hhit
  have hs : w.input (.fts z) 1 (4*o+i) = some (0,a,b) := hu
  obtain ⟨l,r,hl,hr,ha,hb⟩ := PkF.children (k := 0) (by omega) hs
  rw [show 2*(4*o+i) = 8*o+2*i by omega] at hl hr
  rw [Nat.add_assoc] at hr
  have h1 := (PkF.end_eighth z o (2*i) ho' (by omega) hl).trans (congrArg some ha.symm)
  have h2 := (PkF.end_eighth z o (2*i+1) ho' (by omega) hr).trans (congrArg some hb.symm)
  apply incident_ok hf (by decide) h1 h2
  intro hi
  apply hn
  refine ⟨hm,0,a,b,hs,?_⟩
  change Incident sd z ((4*o+i)/4) 2 (2*((4*o+i)%4)) a b a b
  rwa [div,mod]

omit H in
theorem eighth_label {X : Words} {p : HTPos} {o i : Nat} (ho : o < nOwners (posU (posFin p).val) 0) (hi : i < 2 ^ (3 + 1))
    {a : Node} {u : Label}
    (hu : u = edgeEnd (posFin p) 0 ⟨o,ho⟩ ⟨3,by decide⟩ ⟨i,hi⟩)
    (ha : Disclosed sd X u) (ea : a = labelNode w.vals u) :
    EOk (hval w) sd p 0 o 3 i (cap 0 3) a := by
  subst u
  exact @eok_end w sd X p 0 o 3 i (by decide) (by decide) ho (by decide) hi a ea ha

omit H in
theorem owner_lt (u j : Nat) (hj : j < 8*u) : j/8 < nOwners u 0 := Nat.div_lt_of_lt_mul hj

omit H in
theorem eighth_split (z : PosN) (j : Nat) (hj : j < 8*posU z.val)
    (ho : j/8 < nOwners (posU z.val) 0) (hi : 2*(j%8) < 16) (hi2 : 2*(j%8)+1 < 16) :
    STree.eighth z j hj =
      (edgeEnd z 0 ⟨j/8,ho⟩ ⟨3,by decide⟩ ⟨2*(j%8),hi⟩,
       edgeEnd z 0 ⟨j/8,ho⟩ ⟨3,by decide⟩ ⟨2*(j%8)+1,hi2⟩) := rfl

omit H in
theorem eighth_ends {X : Words} (p : HTPos) {j : Nat} (hj : j < 8*posU (posFin p).val)
    (a b : Node) (u : Label × Label)
    (eq : u = STree.eighth (posFin p) j hj)
    (ha : Disclosed sd X u.1) (hb : Disclosed sd X u.2)
    (ea : a = labelNode w.vals u.1) (eb : b = labelNode w.vals u.2) :
    EOk (hval w) sd p 0 (j/8) 3 (2*(j%8)) (cap 0 3) a ∧
    EOk (hval w) sd p 0 (j/8) 3 (2*(j%8)+1) (cap 0 3) b := by
  have ho : j/8 < nOwners (posU (posFin p).val) 0 := owner_lt _ _ hj
  have hi : 2 * (j%8) < 2 ^ (3 + 1) := by omega
  have hi2 : 2 * (j%8) + 1 < 2 ^ (3 + 1) := by omega
  have e := eq.trans (eighth_split _ _ hj ho hi hi2)
  exact ⟨@eighth_label w sd X p (j/8) _ ho hi a u.1 (congrArg Prod.fst e) ha ea,
    @eighth_label w sd X p (j/8) _ ho hi2 b u.2 (congrArg Prod.snd e) hb eb⟩

omit H in
theorem low_eq {z : PosN} {j n : Nat} {a b : Node} {u : Label × Label}
    (hi : j < 8*posU z.val) (hu : (STree.fts z).inputs 0 j = some u)
    (hh : w.input (.fts z) 0 j = some (n,a,b)) :
    a = labelNode w.vals u.1 ∧ b = labelNode w.vals u.2 := by
  obtain ⟨x,hx,ex⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨x,j,m,rfl,_⟩ := PkF.low w z _ hi hx
  rw [madeOf,hu,Option.map_some] at ex
  exact Prod.ext_iff.mp (congrArg Prod.snd (Option.some.inj ex)).symm

theorem eighth (p : HTPos) (o i n : Nat) (a b : Node) (ho : o < p.U) (hi : i < 8)
    (hn : n < mNonce 4) (hq : Q (wireEighthN p.nat o i n a b))
    (hit : chainNodeOf (h (wireEighthN p.nat o i n a b)) = (hval w).ed p.nat 0 o 2 i 0) :
    EOk (hval w) sd p 0 o 3 (2*i) (cap 0 3) a ∧ EOk (hval w) sd p 0 o 3 (2*i+1) (cap 0 3) b ∧
    n = (hval w).rn p.nat o i := by
  let z := posFin p
  let c : NodeCall := ⟨.fts z,0,8*o+i,n,a,b⟩
  have ho' : o < posU z.val := by rwa [SignU.posU_nat]
  have hi' : 8*o+i < 8 * posU z.val := by omega
  have hw : 8*o+i < 2^(posULog z.val+3-0) := by rw [Nat.sub_zero,pow_add,Nat.mul_comm (2^posULog z.val)]; exact hi'
  let u := STree.eighth z (8*o+i) hi'
  have hu : c.t.inputs c.k c.i = some u := dif_pos ⟨rfl,hi'⟩
  have hc : c.Ok := ⟨⟨Nat.zero_lt_succ _,hw⟩,hn,fun h => by rw [hu] at h; cases h⟩
  have eq : c.q = wireEighthN p.nat o i n a b := by
    change wireEighthN p.nat ((8*o+i)/8) ((8*o+i)%8) n a b = _
    rw [show (8*o+i)/8 = o by omega,show (8*o+i)%8 = i by omega]
  rw [← eq] at hq hit
  obtain ⟨hf,he⟩ := private_hit ho (by decide) hi hit
  have hhit : HitNode c (h c.q) w := by
    change Option.map id (w.start c.t 0 (8*o+i)) = _ at he
    rw [Option.map_id_fun] at he; exact he
  obtain ⟨hs,hne,hm⟩ := H.node hc hq hhit
  have hk : LowOpen sd sw c.t c.k c.i := by
    by_contra hb
    exact hne ⟨hm,fun h => hb h.2⟩
  obtain ⟨ha,hb⟩ := hk u hu
  have hh : w.input (.fts z) 0 (8*o+i) = some (n,a,b) := hs
  obtain ⟨ea,eb⟩ := low_eq hi' hu hh
  have eh := eighth_ends (w := w) (sd := sd) p hi' a b u rfl ha hb ea eb
  rw [show (8*o+i)/8 = o by omega,show (8*o+i)%8 = i by omega] at eh
  rw [rn_at,hh]
  exact ⟨eh.1,eh.2,rfl⟩

end Clean

namespace Log
variable {w : Plant} {p : PosN} {o d i : Nat} {g : GuardRead}

theorem next (w : Plant) (p : PosN) (o d i s : Nat) (x : Node) :
    along w p o d i (s+1) x = chainNodeOf (w.searchHash (.fts p)
      (wireBgsGuard p.val 0 o d i s (along w p o d i s x))) := by
  let h := w.searchHash (.fts p)
  suffices hh : ∀ (m y), evalWithAnswerFn h (ftsChainM p.val 0 o d i m (s+1) y) =
      chainNodeOf (h (wireBgsGuard p.val 0 o d i (m+s) (evalWithAnswerFn h
        (ftsChainM p.val 0 o d i m s y)))) by
    have he := hh 0 x
    rw [Nat.zero_add] at he
    exact he
  induction s with
  | zero => intro m y; rfl
  | succ s ih =>
    intro m y
    rw [ftsChainM,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,ih,ftsChainM,
      evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,show m+1+s = m+(s+1) by omega]

/-- Every evaluated guard address comes from a prefix of one logged
entry. Physical aliases keep the same predecessor and step. -/
theorem prefix_read (ho : o < posU p.val) (hd : d < 3) (hi : i < 2^(d+1)) (x : Node) :
    ∀ n k, k+n ≤ cap 0 d → g.q ∈ asked (w.searchHash (.fts p))
      (ftsChainM p.val 0 o d i k n (along w p o d i k x)) →
    ∃ (s : Nat) (hs : s < cap 0 d),
      g = ⟨p,⟨o,ho⟩,⟨d,hd⟩,⟨i,hi⟩,⟨s,hs⟩,along w p o d i s x⟩
  | 0,_,_,hm => by rw [ftsChainM,asked_pure] at hm; cases hm
  | n+1,k,hn,hm => by
    rw [ftsChainM,asked_bind,asked_hQuery,evalWithAnswerFn_hQuery,
      List.mem_append,List.mem_singleton] at hm
    rcases hm with he | hm
    · exact ⟨k,by omega, GuardRead.q_inj he⟩
    · apply prefix_read ho hd hi x n (k+1) (by omega)
      rw [next]
      exact hm

theorem suffix_eq {x y : Node} {s : Nat} (hs : s ≤ cap 0 d)
    (he : along w p o d i s x = along w p o d i s y) :
    along w p o d i (cap 0 d) x = along w p o d i (cap 0 d) y := by
  generalize cap 0 d = n at *
  induction n, hs using Nat.le_induction with
  | base => exact he
  | succ n _ ih => rw [next,next,ih]

def Predecessor (w : Plant) (g : GuardRead) : Prop :=
  let step := w.guardAt g.pos g.owner.val g.d.val g.i.val
  step (g.st.val+1) = some (chainNodeOf (w.searchHash (.fts g.pos) g.q)) →
    step g.st.val = some g.x

theorem prefix_match (ho : o < posU p.val) (hd : d < 3) (hi : i < 2^(d+1))
    (hf : Found w (.fts p)) (x : Node)
    (hu : w.guardAt p o d i (cap 0 d) = some (along w p o d i (cap 0 d) x) →
      w.start (.fts p) (2-d) (2^(d+1)*o+i) = some x)
    (hm : g.q ∈ asked (w.searchHash (.fts p)) (ftsChainM p.val 0 o d i 0 (cap 0 d) x)) :
    Predecessor w g := by
  obtain ⟨s,hs,rfl⟩ := prefix_read (w := w) ho hd hi x _ 0 (by omega) hm
  obtain ⟨a,ha⟩ := guard_present hf o d i 0 ho hd hi
  change Option.map id (w.start (.fts p) (2-d) (2^(d+1)*o+i)) = some a at ha
  rw [Option.map_id_fun] at ha
  simp only [id] at ha
  intro hit
  change w.guardAt p o d i (s+1) = some (chainNodeOf (w.searchHash (.fts p)
    (wireBgsGuard p.val 0 o d i s (along w p o d i s x)))) at hit
  rw [← next,Plant.guardAt,ha,Option.map_some] at hit
  have he := suffix_eq hs (show along w p o d i (s+1) a = along w p o d i (s+1) x
    from Option.some.inj hit)
  have hh := hu (by rw [Plant.guardAt,ha,Option.map_some]; exact congrArg some he)
  change w.guardAt p o d i s = _
  rw [Plant.guardAt,hh]; rfl

theorem logged_guard {k j n : Nat} {a b : Node}
    (hf : Found w (.fts p)) (hc : NodeCall.Ok ⟨.fts p,k,j,n,a,b⟩)
    (hb : Bound w ⟨.fts p,k,j,n,a,b⟩)
    (hm : g.q ∈ entryLog (w.searchHash (.fts p)) (ctxOf w.vals (.fts p)) k j
      ((STree.fts p).ask k j n a b)) : Predecessor w g := by
  let c : NodeCall := ⟨.fts p,k,j,n,a,b⟩
  rw [entryLog,List.mem_append,List.mem_singleton] at hm
  have hn : g.q ≠ c.q := by
    intro e
    have := PkG.nodeFrame_q hc
    rw [← show g.q = (NodeCall.mk (.fts p) k j n a b).q from e,(PkG.guard_apart g).1] at this
    cases this
  have hg := hm.resolve_left hn
  have hk : k < 3 := by
    match k with
    | 0 | 1 | 2 => decide
    | _+3 => exact False.elim (List.not_mem_nil hg)
  let d := 2-k
  let m := 2^(d+1)
  have hd : d < 3 := by unfold d; omega
  have hj : j < 2^(posULog p.val+3-k) := hc.1.2
  have ho : j/m < posU p.val := by
    rw [show posULog p.val+3-k = d+1+posULog p.val by unfold d; omega,pow_add] at hj
    exact Nat.div_lt_of_lt_mul hj
  let x := chainNodeOf (w.searchHash (.fts p) c.q)
  refine prefix_match ho hd (Nat.mod_lt j (show 0 < m by unfold m; positivity)) hf x ?_ ?_
  · intro he
    obtain ⟨v,hv,hu⟩ := hb
    obtain ⟨hend,fin⟩ := endpoint hk hj hv
    have hin := hu ((fin c.q).trans (Option.some.inj (he.symm.trans hend)))
    change w.input (.fts p) k j = some (n,a,b) at hin
    rw [show 2-d = k by unfold d; omega,Nat.div_add_mod,Plant.start,hin]; rfl
  · rw [← SignU.Save.save_tape _ _ _ _ _ 0 (Nat.zero_le _)]
    dsimp only [x,c,m,d,NodeCall.q]
    interval_cases k <;> exact hg

theorem predecessor (hf : Found w (.fts g.pos))
    (hm : g.q ∈ callsOf w.vals (w.sr (.fts g.pos)) (.fts g.pos)) : Predecessor w g := by
  obtain ⟨⟨t,k,i,n,a,b⟩,he,hc,hb,hl⟩ := read hf hm (PkG.tag_guard g)
  change t = _ at he
  subst t
  exact logged_guard (k := k) (j := i) (n := n) (a := a) (b := b) hf hc hb hl

end Log

namespace Clean
variable {w : Plant} {h : Hash} {raw : CtrTab} {checks : List Check} {sd : List PairedVerify.Item}
    {Q : Query → Prop} (H : Clean h w raw sd checks Q)
local notation "W" => wordsOf w.vals w.sr raw
local notation "sw" => signedWords (CWords.words W) sd
include H

theorem guard (g : GuardRead) (hf : Found w (.fts g.pos))
    (hq : Q g.q) (hit : w.guardAt g.pos g.owner.val g.d.val g.i.val (g.st.val+1) =
      some (chainNodeOf (h g.q))) :
    w.guardAt g.pos g.owner.val g.d.val g.i.val g.st.val = some g.x ∧
    CodeW.View.EdgeK (posU g.pos.val) (hist sd g.pos.val) 0 g.owner.val g.d.val g.i.val g.st.val := by
  obtain ⟨hn,hr,hw,he⟩ := PkG.guard_apart g
  rcases H.known _ hq with ho | hm | ⟨ch,hc,e⟩
  · obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp ho
    have eq := H.agree _ _ _ _ ha
    simp only [openAns,g.frame_none,hn,hr,hw,he,guardFrame_q] at ha
    obtain ⟨hm,hv,hg⟩ := memo_eq ha
    have hh := Log.predecessor hf hm (hit.trans (congrArg (fun x => some (chainNodeOf x))
      (eq.trans hg.symm)))
    exact ⟨hh,Classical.byContradiction fun hk => hv ⟨hk,hh⟩⟩
  · obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hm
    exact absurd ((PkG.tag_guard g).symm.trans (queryTag_of_hMsgFrameM ha)) (by decide)
  · have hn' : ¬ g.bad ch.1 (h g.q) w := by
      intro hb
      refine H.safe (.inl (.inl ⟨ch,hc,?_⟩))
      have hp := PkG.no_prf (q:=g.q) (by rw [PkG.tag_guard];decide)
      have hm := PkG.no_msg (q:=g.q) (by rw [PkG.tag_guard];decide)
      rw [Check.bad,H.answered ch hc,e]
      simp only [queryBad,g.frame_none,hn,hr,hw,hp,hm]
      exact ⟨g,rfl,hb⟩
    have hx : w.guardAt g.pos g.owner.val g.d.val g.i.val g.st.val = some g.x :=
      Classical.byContradiction fun hx => hn' (.inr ⟨hx,hit⟩)
    exact ⟨hx,CodeW.View.EdgeK.mono (PkE.hist_mono (H.prior ch hc).1 _)
      (Classical.byContradiction fun h => hn' (.inl ⟨h,hx⟩))⟩

end Clean

namespace Log
theorem inside {α : Type} {t : STree} (h : Hash) (p : OracleComp HashSpec α) :
    S2795.Budgets.OnlyQueries (Unsent4.Inside t) p → ∀ q ∈ asked h p, Unsent4.Inside t q := by
  induction p using OracleComp.inductionOn with
  | pure => exact fun _ _ h => nomatch h
  | query_bind q k ih =>
    intro hp a ha
    change Unsent4.Inside t q ∧ ∀ x, S2795.Budgets.OnlyQueries (Unsent4.Inside t) (k x) at hp
    change a ∈ q :: asked h (k (h q)) at ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hp.1
    · exact ih _ (hp.2 _) _ ha


/-- Only one examined message pair can pass the actual skip test.
The fill contains no message queries and the first pass returns. -/
theorem first_offer (v : CircuitVals) (f : WotsLeaf) (h : Hash) (A : Judge)
    (b : Nat) (l r : Tr) (x y : Node) (ok : A (h (msgQ f x y)) = true) :
    ∀ n j H p,
    let c := ctxU f (ctxOf v f.sub)
    let prog := tryM c A restU b l r f.sub.height n j H
    msgQ f x y ∈ asked h prog → evalWithAnswerFn h prog = some p → (x,y) = nodesOf p := by
  intro n
  induction n with
  | zero => intro j H p; simp [tryM,asked_pure]
  | succ n ih =>
    intro j H p
    dsimp only
    intro hm he
    rw [tryM,asked_bind,List.mem_append] at hm
    have h0 := Unsent4.height f.sub
    have hmem := hm.resolve_left fun hh =>
      absurd ((Unsent4.msg_tag f x y).symm.trans (Unsent4.tag (inside h _
        (BudU.only_fill (fun s => Unsent4.child v f l (f.sub.height-1) 0 s (by omega))
          (fun s => Unsent4.child v f r (f.sub.height-1) 1 s (by omega)) _ _) _ hh))) (by decide)
    rw [tryM,evalWithAnswerFn_bind] at he
    generalize evalWithAnswerFn _ (fillM _ _ _ _ _) = res at he hmem
    rcases res with ⟨_,_,_,_,_,_ | ⟨⟨a,z⟩,qs⟩⟩
    · cases he
    dsimp only at he hmem
    rw [evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,Unsent4.ask_root] at he
    rw [asked_bind,asked_hQuery,evalWithAnswerFn_hQuery,Unsent4.ask_root,
      List.mem_append,List.mem_singleton] at hmem
    rcases hmem with eq | hm
    · rw [← eq,if_pos ok,evalWithAnswerFn_pure] at he
      obtain rfl := Option.some.inj he
      exact Prod.ext_iff.mpr (Unsent4.msgQ_inj eq).2
    · split at he
      · rename_i hpass
        rw [if_pos hpass,asked_pure] at hm
        cases hm
      · rename_i hn
        rw [if_neg hn] at hm
        split at he
        · cases he
        · rename_i hs
          rw [if_neg hs] at hm
          exact ih _ _ _ hm he

theorem offered (w : Plant) (f : WotsLeaf) {x y : Node}
    (hm : msgQ f x y ∈ callsOf w.vals (w.sr f.sub) f.sub)
    (ha : judgeU (skipOK f.l.val) f.l.val 0 (w.searchHash f.sub (msgQ f x y)) = true)
    {p : VT × VT} (hp : pairA w.vals (w.sr f.sub) f.sub = some p) :
    (x,y) = nodesOf p := by
  let t := f.sub
  have ht := (PkF.HT.Trace.mem_tape (fixedLeaf w.vals) (stream (w.sr t))
    (treeProg w.vals t) [] hm).resolve_left List.not_mem_nil
  have hv := Memo.realizes (fixedLeaf w.vals) (stream (w.sr t)) (treeProg w.vals t)
  have he : evalWithAnswerFn (w.searchHash t) (treeProg w.vals t) = some p := hv.1.trans hp
  have hx : msgQ f x y ∈ asked (w.searchHash t) (treeProg w.vals t) := hv.2.symm ▸ ht
  unfold t at he hx
  rw [treeProg,sub_up] at he hx
  dsimp only [realU,fullU] at he hx
  generalize f.sub.shape = sh at he hx
  cases sh with
  | tip => cases he
  | join b n l r => exact first_offer w.vals f (w.searchHash f.sub) _ b l r x y ha n _ _ p hx he
end Log

theorem f_top {w : Plant} {pair : VT × VT} (u : PosN) (k : Nat)
    (hh : k+3+1 = posULog u.val+3)
    (hp : pairA w.vals (w.sr (.fts u)) (.fts u) = some pair) :
    nodesOf pair = (treeVal w u k 0, treeVal w u k 1) := by
  simp only [treeVal,Plant.selected,chosenA,hp,Option.bind_some,Option.isSome_some,if_true,
    STree.height,sub_top pair hh,Option.map_some,Option.getD_some]
  rfl

theorem msg_at {w : Plant} (p : HTPos) {l : Nat} (hl : l < 4)
    {pair : VT × VT}
    (hp : let t := (wotsLeafAt ⟨l,hl⟩ p).sub
          pairA w.vals (w.sr t) t = some pair) :
    nodesOf pair = (hval w).msg p l := by
  dsimp only at hp
  cases l with
  | succ l =>
    rw [sub_succ' p hl] at hp
    exact ht_top _ hp
  | zero =>
    rw [show (⟨0,hl⟩ : Fin 4) = 0 from rfl,sub_zero'] at hp

    have hu : 0 < p.uLog := by unfold HTPos.uLog; omega
    have hh : p.uLog-1+3+1 = posULog (posFin p).val+3 := by
      have : posULog (posFin p).val = p.uLog := SignU.posULog_nat _
      omega
    rw [Vals.msg,tr_at,tr_at]
    exact f_top _ _ hh hp

theorem parent_at {w : Plant} (p : HTPos) {l : Nat} (hl : l < 4) (hf : Found w (tAt p hl)) :
    parentCarry w.vals w.sr (wotsLeafAt ⟨l,hl⟩ p) =
      (auth0Strip l ((hval w).auth0 p l)).2 := by
  obtain ⟨pair,hp⟩ := Option.isSome_iff_exists.mp hf
  have he := ht_open hl (htTree_lt hl (HTPos.nat_lt p)) (Red.leafAt_lt p hl) hp
  change (auth0Strip l ((authPath l (p.leafAt l)
    ((pairA w.vals (w.sr (tAt p hl)) (tAt p hl)).getD default)).1.getD 0 0)).2 = _
  rw [hp,Option.getD_some,he,List.range_succ_eq_map,List.map_cons]
  simp only [List.getD_cons_zero,Nat.add_zero,pow_zero,Nat.div_one,Vals.auth0]

namespace Clean
variable {w : Plant} {h : Hash} {raw : CtrTab} {checks : List Check} {sd : List PairedVerify.Item}
    {Q : Query → Prop} (H : Clean h w raw sd checks Q)
local notation "W" => wordsOf w.vals w.sr raw
local notation "sw" => signedWords (CWords.words W) sd
include H

theorem signed_tree (hT : TreesOk w.vals w.sr) (f : WotsLeaf) (hf : (sw f).isSome) :
    Found w (.ht f.l f.tree) := by
  have hs : ∃ g ∈ sd, f = wotsLeafAt f.l g.pos := by
    unfold signedWords at hf
    split at hf
    · assumption
    · cases hf
  obtain ⟨g,hg,e⟩ := hs
  have ht := congrArg (fun x : WotsLeaf => STree.ht x.l x.tree) e
  rw [show STree.ht f.l f.tree = tAt g.pos f.l.isLt from ht]
  by_cases h3 : f.l.val = 3
  · have eq : f.l = 3 := Fin.ext h3
    have ht' : ∀ l : Fin 4, l = 3 → tAt g.pos l.isLt = topTree := by
      rintro l rfl
      exact congrArg (STree.ht 3) (Fin.ext (tree_three g.pos))
    rw [ht' _ eq]
    exact top_found hT
  · have hh := word_found (H.alive g hg ⟨f.l.val+1,by omega⟩)
    rwa [sub_succ' g.pos (by omega)] at hh

theorem msg (f : WotsLeaf) (m : Node × Node) (ds : List Nat)
    (hq : Q (msgQ f m.1 m.2)) (hs : sw f = some ds)
    (hit : decodeU f.l.val (parentCarry w.vals w.sr f) (h (msgQ f m.1 m.2)) = some ds) :
    ∃ pair, pairA w.vals (w.sr f.sub) f.sub = some pair ∧ m = nodesOf pair := by
  have hds := signed_some hs
  obtain ⟨v,hv,hd⟩ := Option.map_eq_some_iff.mp hds
  obtain ⟨pair,hpair⟩ := Option.isSome_iff_exists.mp (word_found (Option.isSome_iff_exists.mpr ⟨_,hv⟩))
  obtain ⟨ws,hws,rfl⟩ := Option.map_eq_some_iff.mp hv
  obtain rfl : ws = ds := hd
  have tag := Unsent4.msg_tag f m.1 m.2
  obtain ⟨hf,hn,hr⟩ := PkG.no_circuit (q:=msgQ f m.1 m.2) (by rw [tag];decide)
  have hp := PkG.no_prf (q:=msgQ f m.1 m.2) (by rw [tag];decide)
  have hmsg := PkG.no_msg (q:=msgQ f m.1 m.2) (by rw [tag];decide)
  have hw : wotsFrame (msgQ f m.1 m.2) = some (f,0,m.1,m.2) :=
    PkG.wotsFrame_wotsQuery _ (by decide) _ _
  have ho := H.forced hq (by rw [tag];decide) fun _ _ => by
    simp only [queryBad,hf,hn,hr,hp,hmsg,hw]
    exact .inr ⟨_,hds,hit⟩
  simp only [openAns,hf,hn,hr,hw] at ho
  obtain ⟨y,hy,eq⟩ := Option.map_eq_some_iff.mp ho
  obtain ⟨hm,_,he⟩ := memo_eq hy
  have shifted := encOffer_word w.vals w.sr f m.1 m.2 y
  rw [encOffer, if_pos (show ∃ x z, msgQ f m.1 m.2 = msgQ f x z from ⟨_,_,rfl⟩)] at shifted
  rw [← eq,shifted,← he] at hit
  refine ⟨pair,hpair,Log.offered w f hm ?_ hpair⟩
  change (judgeU (skipOK f.l.val) f.l.val 0).ok _ = true
  rw [(judgeU_word _ _ _ _).1,hit]
  exact wordU_spec hws

theorem counter (hT : TreesOk w.vals w.sr) (l : Nat) (p : HTPos) (c : Nat) (m : Node × Node)
    (hl : l < 4) (hc : c < htMaxCtr l)
    (hq : Q (wireHWots l (htTree l p.nat) (p.leafAt l) c m.1 m.2))
    (hit : ∃ ds, swOf sw l (htTree l p.nat) (p.leafAt l) = some ds ∧
      decodeU l (auth0Strip l ((hval w).auth0 p l)).2
        (h (wireHWots l (htTree l p.nat) (p.leafAt l) c m.1 m.2)) = some ds) :
    c = scOf W l (htTree l p.nat) (p.leafAt l) ∧ m = (hval w).msg p l := by
  change c < 1 at hc
  obtain rfl : c = 0 := by omega
  obtain ⟨ds,hs,hh⟩ := hit
  rw [swOf_at p hl] at hs
  let f := wotsLeafAt ⟨l,hl⟩ p
  have hf := H.signed_tree hT f (Option.isSome_iff_exists.mpr ⟨ds,hs⟩)
  rw [← parent_at p hl hf] at hh
  obtain ⟨pair,hp,eq⟩ := H.msg f m ds hq hs hh
  refine ⟨?_,eq.trans (msg_at p hl hp)⟩
  rw [scOf_at p hl,wordsOf]
  simp only [Option.map_map,Function.comp_def]
  cases wordU _ _ _ _ <;> rfl

end Clean

theorem Log.nonce {w : Plant} {l : Fin 4} {tr : TreeN l.val} {lf : Fin (htN l.val)}
    {n : Fin (mNonce l.val)} {x : VT}
    (hx : w.selected (.ht l tr) (shallow l.val lf.val) (leafIdx l.val lf.val) = some x)
    (hy : merkleNodeOf (w.av (.htLeaf l tr lf n)) = x.val)
    (hm : canonicalQuery w.vals (.htLeaf l tr lf n) ∈
      (treeRun w.vals (w.sr (.ht l tr)) (.ht l tr)).tape) : n.val = nonceOf x := by
  let s := Site.htLeaf l tr lf n
  have hf := PkG.frame_siteQuery s ((parents s).map (labelNode w.vals)) (List.length_map _) rfl rfl
  obtain ⟨pair,hp,_⟩ := Option.bind_eq_some_iff.mp hx
  rcases Log.witness hp hm (PkACD.queryTag_siteQuery _ _) with
    ⟨⟨t,k,i,m,a,b⟩,ht,hd,_,he⟩ | ⟨l',tr',lf',n',x',_,eq,hx',hu⟩
  · change t = _ at ht
    subst t
    rw [entryLog] at he
    change canonicalQuery w.vals s ∈ [_] ++ asked _ (pure _) at he
    rw [asked_pure,List.append_nil,List.mem_singleton] at he
    have hh := PkG.frame_node hd
    rw [← he] at hh
    exact absurd (hh.symm.trans hf) (by cases ·)
  · have hs := (siteQuery_inj (List.length_map _) (List.length_map _) eq).1
    cases hs
    obtain rfl := Option.some.inj (hx'.symm.trans hx)
    apply hu
    rw [Plant.searchHash,Memo.oracle,Memo.answer,fixedLeaf,canonicalQuery,hf]
    simp only [s,if_true,Option.getD_some]
    exact hy

section
variable {w : Plant} {h : Hash} {raw : CtrTab} {checks : List Check} {sd : List PairedVerify.Item}
    {Q : Query → Prop}

theorem Clean.leaf (H : Clean h w raw sd checks Q)
    (l : Nat) (p : HTPos) (n : Nat) (xs : List Node) (hl : l < 4)
    (hn : n < mNonce l) (hlen : xs.length = 3)
    (hq : Q (wireFoldLeaf l (htTree l p.nat) (p.leafAt l) n xs))
    (hit : leafNodeOf l (h (wireFoldLeaf l (htTree l p.nat) (p.leafAt l) n xs)) =
      (hval w).nd l (htTree l p.nat) (shallow l (p.leafAt l)) (leafIdx l (p.leafAt l))) :
    n = (hval w).nc l (htTree l p.nat) (shallow l (p.leafAt l)) (leafIdx l (p.leafAt l)) := by
  let f := wotsLeafAt ⟨l,hl⟩ p
  let s := Site.htLeaf f.l f.tree f.leaf ⟨n,hn⟩
  have hf := PkG.frame_siteQuery s xs (by rw [hlen]; rfl) rfl rfl
  change Q (siteQuery s xs) at hq
  obtain ⟨x,hx,he⟩ := ht_hit hl p hit
  change merkleNodeOf (h (siteQuery s xs)) = _ at he
  have ho := H.forced hq (by rw [PkACD.queryTag_siteQuery];decide) fun _ _ => by
    simp only [queryBad,hf]
    exact .inr ⟨x,hx,he⟩
  simp only [openAns,hf] at ho
  split at ho
  swap
  · cases ho
  rename_i hcanon
  rw [← Option.some.inj ho] at he
  have hm : Examined w s := hcanon.2.2
  rw [nc_at w p hl,hx,Option.map_some,Option.getD_some]
  exact Log.nonce (l := f.l) (tr := f.tree) (lf := f.leaf) (n := ⟨n,hn⟩) hx he hm

theorem Clean.winners (H : Clean h w raw sd checks Q) (hT : TreesOk w.vals w.sr) :
    Winners h (hval w) sd (swOf (signedWords (wordsOf w.vals w.sr raw).words sd))
      (scOf (wordsOf w.vals w.sr raw)) Q := by
  refine ⟨H.leaf,?_,?_,H.counter hT,?_,?_,H.owner,H.upper⟩
  · intro l p a b hl hq hit
    exact H.ht p hl a b (Clean.route p hl 0 (Nat.zero_le _)) hq hit
  · rintro l p j k i a b hl hj rfl rfl hq hit
    have hr := Clean.route p hl (j+1) hj
    rw [show shallow l (p.leafAt l) + (j+1) = shallow l (p.leafAt l) + 1 + j by omega] at hr
    exact H.ht p hl a b hr hq hit
  · rintro p r o d i st x hr hown hd hi hst ⟨rfl,hpriv⟩ hq hit
    have hu : o < p.U := hown
    obtain ⟨hf,he⟩ := private_hit hu hpriv hi hit
    let g : GuardRead := ⟨posFin p,⟨o,by rw [SignU.posU_nat];exact hown⟩,⟨d,hpriv⟩,⟨i,hi⟩,⟨st,hst⟩,x⟩
    obtain ⟨he,hk⟩ := H.guard g hf hq he
    exact private_ok hf hpriv he hk
  · rintro p r o d i n a b hr hown hd hi hn ⟨rfl,hpriv⟩ hq hit
    interval_cases d
    · rw [ftsNodeM,if_neg (by decide),within_bind,within_hQuery] at hq
      rw [ftsNodeM,if_neg (by decide),evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,
        evalWithAnswerFn_pure] at hit
      obtain ⟨ha,hb⟩ := H.half p o i a b hown hi hq.1 hit
      exact ⟨ha,hb,by intro _ h; cases h⟩
    · rw [ftsNodeM,if_neg (by decide),within_bind,within_hQuery] at hq
      rw [ftsNodeM,if_neg (by decide),evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,
        evalWithAnswerFn_pure] at hit
      obtain ⟨ha,hb⟩ := H.quarter p o i a b hown hi hq.1 hit
      exact ⟨ha,hb,by intro _ h; cases h⟩
    · rw [ftsNodeM,if_pos (by decide),within_bind,within_hQuery] at hq
      rw [ftsNodeM,if_pos (by decide),evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,
        evalWithAnswerFn_pure] at hit
      obtain ⟨ha,hb,he⟩ := H.eighth p o i n a b hown hi hn hq.1 hit
      exact ⟨ha,hb,fun _ _ => he⟩

end

theorem winners : WinnersLaw := by
  intro w raw pa pm base h W ho hT sd checks Q ha hc tr no
  have H : Clean h w raw sd checks Q := ⟨tr,ho,no,ha,hc⟩
  exact H.winners hT

section
variable (winners : WinnersLaw)
include winners

/-- An accepted fresh pair forces an output or guess strike, or a new
message digest covered by the signed choices at the same live position. -/
theorem extract : BindingLaw := by
  intro w raw pa pm base hO hT sigs checks msg sig
  unfold Extraction
  intro h sd sw V hsig hch hver hne hq
  have hcar : ∀ a, PairedVerify.target (carryOf (hval w)) a = PairedVerify.target (l3CarryOf w.vals w.sr) a :=
    digest_congr fun i hi => carry_plant hT hi
  have hok : ∀ l tree lf ds, swOf sw l tree lf = some ds → PairedVerify.WotsOK l ds := fun l tree lf ds e => by
    unfold swOf at e
    split_ifs at e with hl
    exact J8.R1.wordsOf_ok (v := w.vals) (sr := w.sr) (raw := raw)
      ⟨⟨l,hl.1⟩,⟨tree,hl.2.1⟩,⟨lf,hl.2.2⟩⟩ ds (signed_some (T := (wordsOf w.vals w.sr raw).words) (sd := sd) e)
  rcases verify_extract (h := h) (msg := msg) (sig := sig) (v := hval w) (sd := sd) (sw := swOf sw)
      (sc := scOf (wordsOf w.vals w.sr raw)) hok hver with hs | ⟨r,g,hr,hd,hcov,hal,hdec,hse⟩
  · left
    by_cases loss : Loss w raw checks
    · exact loss
    have alive : ∀ g ∈ sd, AliveAt (wordsOf w.vals w.sr raw) g.pos := by
      intro g hg
      obtain ⟨x,hx,rfl⟩ := List.mem_map.1 hg
      exact (hsig x hx).1
    have tr : Trace h w raw sd checks (· ∈ S2795.Red.asked h V) :=
      ⟨fun ch hc => (hch ch hc).1,hq⟩
    exact tr.no_strike hT
      (winners pm base hO hT sd checks _ alive (fun ch hc => (hch ch hc).2) tr loss) hs
  · rw [hcar] at hd
    have ha : AliveAt (wordsOf w.vals w.sr raw) g.pos := fun l => by
      have := hal l.val l.isLt
      rw [swOf_at g.pos l.isLt] at this
      obtain ⟨ds,e⟩ := Option.isSome_iff_exists.1 this
      obtain ⟨x,e1,_⟩ := Option.map_eq_some_iff.1 (signed_some e)
      rw [e1]; rfl
    have hcanonical : r.toNat < SALT_P := (Bind2.encode_decode hdec).1.2.2.2.2.2.2.2
    refine .inr ⟨r,g,hcanonical,hr,hd,hcov,ha,fun x hx => ?_⟩
    rintro ⟨rfl,rfl⟩
    obtain ⟨_,hd'⟩ := hsig x hx
    obtain rfl : x.2.2 = g := Option.some.inj (hd'.symm.trans hd)
    refine hne x hx (Prod.ext rfl ?_)
    exact (sig_plant hT x.2.1 x.2.2 (fun l => signed_at (List.mem_map.2 ⟨x,hx,rfl⟩) l) ha).trans hse.symm

end

theorem binding : BindingLaw := extract winners

end ShrincsGolfCandidate.S2769.Red.UBind
