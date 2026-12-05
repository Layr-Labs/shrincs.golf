import ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.CoverGT

/-!
# `S = 2,899 B` blind game, §2-pre: the true verification-run invariant and forgery localization
(`BlindGame2899/Localize.lean`)

EXT-13. EXT-8's `GoodVerificationRun` cannot hold with the true disclosure set (`CoverGT.not_goodRun_disclosed2899`):
its `bgsLeafDisclosed` field demands a prior at the *same* leaf for every disclosed leaf-guard label, but on the
bottom BGS layer a prior at the *sibling* leaf with depth-5 digit `cap 5` discloses the guard top.

* `GoodVerificationRun2899`: EXT-8's structure with `bgsLeafDisclosed` widened by exactly that alternative
  (`s + 1 = BGS_R`, `st = bgsCap BGS_L`, sibling leaf, `x5 = cap 5`). All other fields are EXT-8's verbatim.
* `GoodVerificationRun2899.toUniv`: every such run is an EXT-8 `GoodVerificationRun` over the augmented digest
  list `augDigests` (`sd` plus each digest's bottom-layer sibling copy) (so EXT-8's lower backward lemmas apply unchanged: `bgsVerifyLayerM_backward`,
  `bgsVerifyMerkleM_backward`, `verifyHtLoop_backward`; none of them reads `signedDigests`).
* `bgsVerifyLayersM_backward2899`, `bgsVerifyFtsM_backward2899`, `localize_forgery2899`: EXT-8's proofs, re-run
  with the widened field. The conclusion is the true coverage `bgsDigestCoveredGT`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.CarryCodebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-- EXT-8's `GoodVerificationRun` with the leaf-guard field widened by the bottom-layer guard-top route. -/
structure GoodVerificationRun2899 (h : Hash) (v : CircuitVals) (disclosed : Label → Prop)
    (signedWots : WotsLeaf → Option (Nat × WotsDigits))
    (signedDigests : List GoodDigest) : Prop where
  circuitBind : ∀ (q : Query) (s : Site) (xs : List Node),
    frame q = some (s, xs) →
    matchesSite v s (h q) →
    xs = (parents s).map (labelNode v) ∧ ∀ u ∈ parents s, disclosed u
  wotsBind : ∀ (w : WotsLeaf) (ctr : Nat) (lt rt : Node) (ctr0 : Nat) (cw0 : WotsDigits),
    signedWots w = some (ctr0, cw0) →
    decodeHWotsFor w.l.val (wotsCarryTarget v w) (h (wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt)) = some cw0 →
    ctr % 2 ^ 24 = ctr0 ∧ (lt, rt) = honestMsgPair v w
  signedWotsValid : ∀ (w : WotsLeaf) (ctr0 : Nat) (cw0 : WotsDigits),
    signedWots w = some (ctr0, cw0) → wotsValid w.l.val cw0
  bgsLeafDisclosed : ∀ (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner leaf : Fin BGS_T)
      (st : Nat) (hst : st ≤ bgsCap BGS_L),
    disclosed (bgsLeafLabel pos s owner leaf st hst) →
    ∃ gd ∈ signedDigests, gd.pos.toNat = pos.val ∧ openOwner gd s = owner ∧
      ((gd.leaves s = leaf ∧ bgsCap BGS_L - (layerCw gd s.val ⟨6, by decide⟩).val ≤ st) ∨
       (s.val + 1 = BGS_R ∧ st = bgsCap BGS_L ∧ siblingIdx (gd.leaves s).val = leaf.val ∧
        (layerCw gd s.val ⟨5, by decide⟩).val = bgsCap 5))
  bgsEdgeDisclosed : ∀ (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_T)
      (j : Fin BGS_L) (nodeIdx : Fin (2 ^ (j.val + 1))) (st : Nat) (hst : st ≤ bgsCap j.val),
    disclosed (bgsEdgeLabel pos s owner j nodeIdx st hst) →
    ∃ gd ∈ signedDigests, gd.pos.toNat = pos.val ∧ openOwner gd s = owner ∧
      ((gd.leaves s).val / 2 ^ (5 - j.val) = nodeIdx.val ∨
       (siblingIdx ((gd.leaves s).val / 2 ^ (5 - j.val)) = nodeIdx.val ∧
        bgsCap j.val - (layerCw gd s.val ⟨j.val, by have := j.isLt; unfold BGS_L at *; omega⟩).val ≤ st))
  htDisclosed : ∀ (w : WotsLeaf) (ci : Fin (htL w.l.val)) (st : Nat) (hst : st ≤ htW w.l.val - 1),
    disclosed (htChainLabel w.l w.tree w.leaf ci st hst) →
    ∃ ctr0 cw0, signedWots w = some (ctr0, cw0) ∧
      htW w.l.val - 1 - (cw0 ⟨ci.val, lt_of_lt_of_le ci.isLt (Codebook.htL_le_24 w.l.val)⟩).val ≤ st

/-- `gd` with its layer-`s` leaf replaced (used to witness the guard-top route in `augDigests`). -/
def withLeaf (gd : GoodDigest) (s : Fin BGS_R) (leaf : Fin BGS_T) : GoodDigest :=
  { gd with leaves := Function.update gd.leaves s leaf }

theorem withLeaf_leaves_self (gd : GoodDigest) (s : Fin BGS_R) (leaf : Fin BGS_T) :
    (withLeaf gd s leaf).leaves s = leaf := by
  simp [withLeaf]

/-- Moving layer `s`'s leaf does not move layer `s`'s owner tree (which is read from layer `s - 1`). -/
theorem openOwner_withLeaf (gd : GoodDigest) (s : Fin BGS_R) (leaf : Fin BGS_T) :
    openOwner (withLeaf gd s leaf) s = openOwner gd s := by
  unfold openOwner
  split_ifs with h0
  · rfl
  · have hne : (⟨s.val - 1, by omega⟩ : Fin BGS_R) ≠ s := by
      intro hc; have := congrArg Fin.val hc; dsimp only at this; omega
    simp only [withLeaf]
    rw [Function.update_of_ne hne]

/-- `gd` with its bottom-layer leaf moved to the sibling leaf. -/
def sibAug (gd : GoodDigest) : GoodDigest :=
  withLeaf gd ⟨7, by decide⟩ ⟨siblingIdx (gd.leaves ⟨7, by decide⟩).val, siblingIdx_lt_64 (gd.leaves ⟨7, by decide⟩).isLt⟩

/-- `sd` plus every digest's bottom-layer sibling copy: the digest list EXT-8's run is instantiated on. -/
def augDigests (sd : List GoodDigest) : List GoodDigest := sd ++ sd.map sibAug

theorem mem_augDigests_of_mem {sd : List GoodDigest} {gd : GoodDigest} (h : gd ∈ sd) : gd ∈ augDigests sd :=
  List.mem_append_left _ h

theorem sibAug_mem_augDigests {sd : List GoodDigest} {gd : GoodDigest} (h : gd ∈ sd) :
    sibAug gd ∈ augDigests sd :=
  List.mem_append_right _ (List.mem_map_of_mem h)

/-- A widened run is an EXT-8 run over `augDigests`. -/
theorem GoodVerificationRun2899.toUniv {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun2899 h v disclosed signedWots signedDigests) :
    GoodVerificationRun h v disclosed signedWots (augDigests signedDigests) where
  circuitBind := hrun.circuitBind
  wotsBind := hrun.wotsBind
  signedWotsValid := hrun.signedWotsValid
  bgsLeafDisclosed := by
    intro pos s owner leaf st hst hd
    obtain ⟨gd, hgd, hpos, hown, hcase⟩ := hrun.bgsLeafDisclosed pos s owner leaf st hst hd
    rcases hcase with ⟨hlf, hle⟩ | ⟨hs7, hst8, hsib, _⟩
    · exact ⟨gd, mem_augDigests_of_mem hgd, hpos, hown, hlf, hle⟩
    · have hsEq : s = ⟨7, by decide⟩ := Fin.ext (by show s.val = 7; unfold BGS_R at hs7; omega)
      subst hsEq
      have hleafEq : leaf = ⟨siblingIdx (gd.leaves ⟨7, by decide⟩).val,
          siblingIdx_lt_64 (gd.leaves ⟨7, by decide⟩).isLt⟩ := Fin.ext hsib.symm
      subst hleafEq
      refine ⟨sibAug gd, sibAug_mem_augDigests hgd, hpos, ?_, withLeaf_leaves_self _ _ _, ?_⟩
      · unfold sibAug; rw [openOwner_withLeaf]; exact hown
      · rw [hst8]; exact Nat.sub_le _ _
  bgsEdgeDisclosed := by
    intro pos s owner j nodeIdx st hst hd
    obtain ⟨gd, hgd, rest⟩ := hrun.bgsEdgeDisclosed pos s owner j nodeIdx st hst hd
    exact ⟨gd, mem_augDigests_of_mem hgd, rest⟩
  htDisclosed := hrun.htDisclosed

private theorem map_finRange_succ13 {α : Type} (n : Nat) (f : Fin (n + 1) → α) :
    (List.finRange (n + 1)).map f =
      (List.finRange n).map (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ++ [f ⟨n, Nat.lt_succ_self n⟩] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_finRange] at h1
    by_cases hi : i < n
    · rw [List.getElem_append_left (by simp [hi])]
      simp [List.getElem_map, List.getElem_finRange]
    · have hi' : i = n := by omega
      subst hi'
      rw [List.getElem_append_right (by simp)]
      simp

private theorem map_finRange_congr13 {α : Type} {n m : Nat} (hnm : n = m)
    (f : Fin n → α) (g : Fin m → α)
    (hfg : ∀ i (hn : i < n) (hm : i < m), f ⟨i, hn⟩ = g ⟨i, hm⟩) :
    (List.finRange n).map f = (List.finRange m).map g := by
  subst hnm
  apply List.map_congr_left
  intro i _; exact hfg i.val i.isLt i.isLt

theorem bgsVerifyLayersM_backward2899 {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun2899 h v disclosed signedWots signedDigests)
    (gd : GoodDigest) (nodes : Fin TOTAL_NODES → Node) :
    ∀ (rem : Nat) (_hrem : rem ≤ BGS_R) (childOpt : Option (BitVec 256)),
      (rem = BGS_R → childOpt = none) →
      (rem < BGS_R → ∃ cr, childOpt = some cr) →
      siteRed (bgsOwnerRootSite ⟨gd.pos.toNat, gd.pos.isLt⟩ ⟨0, by decide⟩
          ⟨gd.uIdx.val, lt_of_lt_of_le gd.uIdx.isLt (by decide)⟩)
        (evalWithAnswerFn h (bgsVerifyLayersM gd nodes rem childOpt)) =
        labelNode v (.inr (bgsOwnerRootSite ⟨gd.pos.toNat, gd.pos.isLt⟩ ⟨0, by decide⟩
          ⟨gd.uIdx.val, lt_of_lt_of_le gd.uIdx.isLt (by decide)⟩)) →
      (∀ (hlt : rem < BGS_R), ∃ cr, childOpt = some cr ∧
        siteRed (bgsOwnerRootSite ⟨gd.pos.toNat, gd.pos.isLt⟩ ⟨rem, hlt⟩ (bgsOpenOwner gd ⟨rem, hlt⟩)) cr =
          labelNode v (.inr (bgsOwnerRootSite ⟨gd.pos.toNat, gd.pos.isLt⟩ ⟨rem, hlt⟩
            (bgsOpenOwner gd ⟨rem, hlt⟩)))) ∧
      ∀ (s : Fin BGS_R), s.val < rem →
        bgsLayerCoveredGT signedDigests gd s ∧
        sliceNodes nodes (bgsLayerSigBase s.val) (BGS_L + 1) = canonicalBgsLayerNodes v gd s := by
  let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
  intro rem
  induction rem with
  | zero =>
    intro _ childOpt _ hsome heq
    obtain ⟨cr, hcr⟩ := hsome (by decide)
    subst hcr
    unfold bgsVerifyLayersM at heq
    simp only [evalWithAnswerFn_pure, Option.getD_some] at heq
    exact ⟨fun _ => ⟨cr, rfl, heq⟩, fun s hs => by omega⟩
  | succ rem ih =>
    intro hrem childOpt htop hsome heq
    have hsLt : rem < BGS_R := by unfold BGS_R at hrem ⊢; omega
    let s : Fin BGS_R := ⟨rem, hsLt⟩
    unfold bgsVerifyLayersM at heq
    simp only [hsLt, ↓reduceDIte, evalWithAnswerFn_bind] at heq
    have hopen : (if hs : rem = 0 then gd.uIdx.val
        else if hsLt' : rem - 1 < BGS_R then (gd.leaves ⟨rem - 1, hsLt'⟩).val
        else 0) = (bgsOpenOwner gd s).val := by
      simp only [bgsOpenOwner, openOwner, s]
      by_cases h0 : rem = 0
      · simp [h0]
      · have h1 : rem - 1 < BGS_R := by omega
        simp [h0, h1]
    set layerRoot := evalWithAnswerFn h (bgsVerifyLayerM gd.pos.toNat rem
      (if hs : rem = 0 then gd.uIdx.val else if hsLt' : rem - 1 < BGS_R then (gd.leaves ⟨rem - 1, hsLt'⟩).val else 0)
      (gd.leaves ⟨rem, hsLt⟩).val (layerCw gd rem) childOpt
      (sliceNodes nodes (bgsLayerSigBase rem) (BGS_L + 1)))
    have hih := ih (by omega) (some layerRoot) (fun hc => by unfold BGS_R at hc hrem; omega) (fun _ => ⟨layerRoot, rfl⟩) heq
    have hrootNext : siteRed (bgsOwnerRootSite pos s (bgsOpenOwner gd s))
        (evalWithAnswerFn h (bgsVerifyLayerM pos.val s.val (bgsOpenOwner gd s).val (gd.leaves s).val
          (layerCw gd s.val) childOpt (sliceNodes nodes (bgsLayerSigBase s.val) (BGS_L + 1)))) =
        labelNode v (.inr (bgsOwnerRootSite pos s (bgsOpenOwner gd s))) := by
      obtain ⟨cr, hcr, h2⟩ := hih.1 hsLt
      have hcr' : layerRoot = cr := Option.some.inj hcr
      rw [← hcr'] at h2
      rw [← hopen]
      exact h2
    have hlayer := bgsVerifyLayerM_backward hrun.toUniv pos s (bgsOpenOwner gd s) (gd.leaves s)
      (layerCw gd s.val) (layerCw_cap gd s.val) childOpt
      (fun hnot => htop (by dsimp only [s] at hnot; unfold BGS_R at hnot hrem ⊢; omega))
      (fun hlast => hsome (by dsimp only [s] at hlast; unfold BGS_R at hlast hrem ⊢; omega))
      (sliceNodes nodes (bgsLayerSigBase s.val) (BGS_L + 1))
      (by simp [sliceNodes])
      hrootNext
    obtain ⟨hchild, hslice, hleafDisc, hedgeDisc⟩ := hlayer
    have hcovS : bgsLayerCoveredGT signedDigests gd s := by
      refine ⟨?_, ?_⟩
      · obtain ⟨sd, hmem, hposEq, hownEq, hcase⟩ :=
          hrun.bgsLeafDisclosed pos s (bgsOpenOwner gd s) (gd.leaves s) _ (Nat.sub_le _ _) hleafDisc
        have hown' : openOwner sd s = openOwner gd s :=
          Fin.ext (by simpa [bgsOpenOwner] using congrArg Fin.val hownEq)
        have h1 : (layerCw gd s.val ⟨6, by decide⟩).val ≤ 8 := layerCw_cap gd s.val ⟨6, by decide⟩
        rcases hcase with ⟨hlfEq, hstLe⟩ | ⟨hs7, hst8, hsib, h5⟩
        · left
          refine ⟨sd, hmem, BitVec.eq_of_toNat_eq hposEq, hown', hlfEq, ?_⟩
          have h2 : (layerCw sd s.val ⟨6, by decide⟩).val ≤ 8 := layerCw_cap sd s.val ⟨6, by decide⟩
          change bgsCap BGS_L - (layerCw sd s.val ⟨6, by decide⟩).val ≤
              bgsCap BGS_L - (layerCw gd s.val ⟨6, by decide⟩).val at hstLe
          have hcap6 : bgsCap BGS_L = 8 := rfl
          omega
        · right
          have hcap6 : bgsCap BGS_L = 8 := rfl
          refine ⟨hs7, by omega, sd, hmem, BitVec.eq_of_toNat_eq hposEq, hown', hsib, h5⟩
      · intro j
        have hj7 : j.val < 7 := by have := j.isLt; unfold BGS_L at *; omega
        have hdiscJ := hedgeDisc j
        obtain ⟨sd, hmem, hposEq, hownEq, hdisj⟩ := hrun.bgsEdgeDisclosed pos s (bgsOpenOwner gd s) j _ _ (Nat.sub_le _ _) hdiscJ
        refine ⟨sd, hmem, BitVec.eq_of_toNat_eq hposEq, Fin.ext (by simpa [bgsOpenOwner] using congrArg Fin.val hownEq), ?_⟩
        rcases hdisj with hon | ⟨hsibEq, hstLe⟩
        · exact Or.inl (by simpa [BGS_L] using hon)
        · right
          have hdivEq : (sd.leaves s).val / 2 ^ (5 - j.val) = (gd.leaves s).val / 2 ^ (5 - j.val) :=
            siblingIdx_inj (by simpa [BGS_L] using hsibEq)
          refine ⟨hdivEq, ?_⟩
          have h1 := layerCw_cap gd s.val ⟨j.val, hj7⟩
          have h2 := layerCw_cap sd s.val ⟨j.val, hj7⟩
          dsimp only at h1 h2
          change bgsCap j.val - (layerCw sd s.val ⟨j.val, hj7⟩).val ≤
              bgsCap j.val - (layerCw gd s.val ⟨j.val, hj7⟩).val at hstLe
          omega
    refine ⟨?_, ?_⟩
    · intro hlt
      exact hchild hlt
    · intro s' hs'
      by_cases hseq : s'.val = rem
      · have hsEq : s' = s := Fin.ext hseq
        subst hsEq
        exact ⟨hcovS, hslice⟩
      · exact hih.2 s' (by omega)

theorem bgsVerifyFtsM_backward2899 {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun2899 h v disclosed signedWots signedDigests)
    (gd : GoodDigest) (nodes : Fin TOTAL_NODES → Node)
    (hfts : evalWithAnswerFn h (bgsVerifyFtsM gd nodes) = forestChildren v ⟨gd.pos.toNat, gd.pos.isLt⟩) :
    bgsDigestCoveredGT signedDigests gd ∧
    (∀ s : Fin BGS_R, sliceNodes nodes (bgsLayerSigBase s.val) (BGS_L + 1) = canonicalBgsLayerNodes v gd s) ∧
    sliceNodes nodes BGS_OTREE_SIG_BASE BGS_U = bgsMerkleAuthPath v ⟨gd.pos.toNat, gd.pos.isLt⟩ gd.uIdx := by
  let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
  unfold bgsVerifyFtsM at hfts
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure] at hfts
  obtain ⟨a0, a1, a2, hA⟩ : ∃ a0 a1 a2 : Node, sliceNodes nodes BGS_OTREE_SIG_BASE BGS_U = [a0, a1, a2] :=
    ⟨_, _, _, rfl⟩
  rw [hA] at hfts
  simp only [show BGS_U - 1 = 2 from rfl, List.take, List.getD_cons_succ, List.getD_cons_zero] at hfts
  set owner0Root := evalWithAnswerFn h (bgsVerifyLayersM gd nodes BGS_R none)
  set top := evalWithAnswerFn h (bgsVerifyMerkleM gd.pos.toNat 0 gd.uIdx.val [a0, a1] owner0Root)
  have hidx2 : gd.uIdx.val / 2 ^ 2 < 2 := by
    have := gd.uIdx.isLt; simp only [BGS_O] at this; omega
  have hfnM : ∀ (a b : Nat) (ha : a < 2 ^ (BGS_U - 2)) (hb : b < 2 ^ (BGS_U - 2)), a = b →
      labelNode v (.inr (bgsMerkleSite pos 2 a (by decide) ha)) = labelNode v (.inr (bgsMerkleSite pos 2 b (by decide) hb)) := by
    rintro a _ _ _ rfl; rfl
  have hts : merkleNodeOf top = labelNode v (.inr (bgsMerkleSite pos 2 (gd.uIdx.val / 2 ^ 2) (by decide)
        (by simpa [BGS_U] using hidx2))) ∧
      a2 = labelNode v (.inr (bgsMerkleSite pos 2 (siblingIdx (gd.uIdx.val / 2 ^ 2)) (by decide)
        (by have : siblingIdx (gd.uIdx.val / 2 ^ 2) < 2 := by unfold siblingIdx; split_ifs <;> omega
            simpa [BGS_U] using this))) := by
    unfold mergedChildren forestChildren at hfts
    have h01 : gd.uIdx.val / 2 ^ 2 = 0 ∨ gd.uIdx.val / 2 ^ 2 = 1 := by
      generalize gd.uIdx.val / 2 ^ 2 = q at hidx2 ⊢; omega
    rcases h01 with h0 | h1
    · simp only [show BGS_U - 1 = 2 from rfl, h0, Nat.zero_mod, ↓reduceIte, Prod.mk.injEq] at hfts
      refine ⟨hfts.1.trans (hfnM _ _ _ _ h0.symm), hfts.2.trans (hfnM _ _ _ _ ?_)⟩
      rw [h0]; rfl
    · simp only [show BGS_U - 1 = 2 from rfl, h1, Nat.one_mod, one_ne_zero, ↓reduceIte, Prod.mk.injEq] at hfts
      refine ⟨hfts.2.trans (hfnM _ _ _ _ h1.symm), hfts.1.trans (hfnM _ _ _ _ ?_)⟩
      rw [h1]; rfl
  have hm := bgsVerifyMerkleM_backward hrun.toUniv pos gd.uIdx [a0, a1] 0 rfl owner0Root
    (by simp only [pow_zero, Nat.div_one]; exact hts.1)
  have howner0 : siteRed (bgsOwnerRootSite pos ⟨0, by decide⟩ ⟨gd.uIdx.val, lt_of_lt_of_le gd.uIdx.isLt (by decide)⟩)
      (evalWithAnswerFn h (bgsVerifyLayersM gd nodes BGS_R none)) =
      labelNode v (.inr (bgsOwnerRootSite pos ⟨0, by decide⟩ ⟨gd.uIdx.val, lt_of_lt_of_le gd.uIdx.isLt (by decide)⟩)) := by
    rw [siteRed_bgsOwnerRootSite]
    simpa [pow_zero, Nat.div_one, bgsMerkleSite] using hm.1
  have hl := bgsVerifyLayersM_backward2899 hrun gd nodes BGS_R le_rfl none (fun _ => rfl) (fun h => by unfold BGS_R at h; omega) howner0
  refine ⟨fun s => (hl.2 s s.isLt).1, fun s => (hl.2 s s.isLt).2, ?_⟩
  rw [hA]
  unfold bgsMerkleAuthPath
  have hU := map_finRange_congr13 (show BGS_U = 2 + 1 from rfl)
    (fun h : Fin BGS_U => labelNode v (.inr (bgsMerkleSite pos h.val (siblingIdx (gd.uIdx.val / 2 ^ h.val))
      (le_of_lt h.isLt) (siblingIdx_div_pow_lt (by simpa [BGS_O, BGS_U] using gd.uIdx.isLt) h.isLt))))
    (fun h : Fin (2 + 1) => labelNode v (.inr (bgsMerkleSite pos h.val
      (siblingIdx (gd.uIdx.val / 2 ^ h.val)) (by have := h.isLt; have : BGS_U = 3 := rfl; omega)
      (siblingIdx_div_pow_lt (by simpa [BGS_O, BGS_U] using gd.uIdx.isLt)
        (by have := h.isLt; have : BGS_U = 3 := rfl; omega)))))
    (fun _ _ _ => rfl)
  refine Eq.trans ?_ hU.symm
  rw [map_finRange_succ13, show [a0, a1, a2] = [a0, a1] ++ [a2] from rfl, hts.2]
  congr 1
  rw [hm.2]
  apply map_finRange_congr13 (by simp)
  intro i _ _
  simp only [Nat.zero_add, pow_zero, Nat.div_one]

/-- **Forgery localization, true coverage (`2,889 B` generalized carry).** EXT-8's `localize_forgery`
    with the widened run; the BGS conclusion is `bgsDigestCoveredGT`. -/
theorem localize_forgery2899 {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun2899 h v disclosed signedWots signedDigests)
    {msg : Message} {sig : Bytes S_BYTES}
    (hver : evalWithAnswerFn h (verifyIdeal (msg, pkRootOf (v.av topRootSite), sig)) = some ()) :
    ∃ (p : ParsedSig) (gd : GoodDigest) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
      decodeSig sig = some p ∧
      decodeHMsgFor (l3Auth1ModV v) (h (wireHMsg p.r msg)) = some gd ∧
      bgsDigestCoveredGT signedDigests gd ∧
      (∀ l : Fin D_LAYERS, signedWots (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩) = some (ctrs l, cws l)) ∧
      p = carryCompress (canonicalParsedSig v gd cws p.r ctrs) ∧
      sig = encodeSig (carryCompress (canonicalParsedSig v gd cws p.r ctrs)) := by
  unfold verifyIdeal at hver
  dsimp only at hver
  cases hdec : decodeSig sig with
  | none => rw [hdec] at hver; simp at hver
  | some p =>
    rw [hdec] at hver
    dsimp only at hver
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hver
    cases hmsg : decodeHMsgCarry (h (wireHMsg p.r msg)) with
    | none => rw [hmsg] at hver; simp at hver
    | some gp =>
      rw [hmsg] at hver
      rcases gp with ⟨gd, payMsg⟩
      dsimp only at hver
      have hpayMsgLt : payMsg < Q_MSG := decodeHMsgCarry_payload_lt hmsg
      cases hsplM : spliceNode (p.merkle ⟨32, by decide⟩) Q_MSG payMsg with
      | none => rw [hsplM] at hver; simp at hver
      | some auth31 =>
        rw [hsplM] at hver
        dsimp only at hver
        let p' : ParsedSig := { p with merkle := Function.update p.merkle ⟨32, by decide⟩ auth31 }
        rw [evalWithAnswerFn_bind] at hver
        set frRoot := evalWithAnswerFn h (bgsVerifyFtsM gd (bgsNodesOf p')) with hfr_def
        rw [evalWithAnswerFn_bind] at hver
        cases hht : evalWithAnswerFn h (verifyHtLoop p' D_LAYERS gd.pos.toNat frRoot) with
        | none => rw [hht] at hver; simp at hver
        | some topRoot =>
          rw [hht] at hver
          dsimp only at hver
          split_ifs at hver with htop
          · let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
            have henc := decodeSig_encodable hdec
            have hctr24 : ∀ l : Fin D_LAYERS, p'.ctrsHt l < 2 ^ 24 := fun l =>
              lt_of_lt_of_le (henc.1 l) (le_trans (htMaxCtr_le l.val) (by decide))
            obtain ⟨hfrEq, hhtAll⟩ := verifyHtLoop_backward hrun.toUniv p' hctr24 pos gd.inRange frRoot topRoot hht htop
            obtain ⟨hcov, hbgsLayers, hbgsAuth⟩ := bgsVerifyFtsM_backward2899 hrun gd (bgsNodesOf p')
              (by rw [← hfr_def]; exact hfrEq)
            let ctrs : Fin D_LAYERS → Nat := fun l => Classical.choose (hhtAll l)
            let cws : Fin D_LAYERS → WotsDigits := fun l => Classical.choose (Classical.choose_spec (hhtAll l))
            have hlayerSpec : ∀ l : Fin D_LAYERS,
                let w := wotsLeafOfPos l pos
                signedWots w = some (ctrs l, cws l) ∧
                p'.ctrsHt l = ctrs l ∧
                reconstructWotsChains l.val (cws l) (htStep1Of p' l.val) (htOthersOf p' l.val) =
                  htSavedChains v l w.tree w.leaf (cws l) ∧
                (htAuthOf p' l.val).tail = (htAuthPath v l w.tree w.leaf (htHeight l.val) le_rfl).tail ∧
                p'.merkle ⟨htAuthBase l.val, htAuthBase_lt l.val l.isLt⟩ =
                  BitVec.ofNat 129 ((labelNode v (.inr (htAuth0Site w))).toNat / htCarryP l.val) :=
              fun l => Classical.choose_spec (Classical.choose_spec (hhtAll l))
            have hauth31Eq : auth31 = labelNode v (.inr (l3NodeSite ⟨siblingIdx ((gd.pos.toNat / 2 ^ 28) / 2), by
                have hlim := gd.inRange; unfold POS_LIMIT HT_INST at hlim
                have : (gd.pos.toNat / 2 ^ 28) / 2 < 208 := by omega
                unfold siblingIdx; split_ifs <;> omega⟩)) := by
              have h3tail := (hlayerSpec ⟨3, by decide⟩).2.2.2.1
              have h0 := congrArg (fun xs => xs.getD 0 0) h3tail
              have hL : (htAuthOf p' 3).tail.getD 0 0 = auth31 := by
                have hgt : (htAuthOf p' 3).tail.getD 0 0 = (htAuthOf p' 3).getD 1 0 := by
                  cases hl : htAuthOf p' 3 with
                  | nil => have := length_htAuthOf p' 3; rw [hl] at this; simp [htHeight] at this
                  | cons a rest => rfl
                rw [hgt, getD_htAuthOf p' (l := 3) (i := 1) (by decide) (by decide)]
                change Function.update p.merkle ⟨32, by decide⟩ auth31 ⟨32, by decide⟩ = auth31
                exact Function.update_self _ _ _
              have htr3 : (wotsLeafOfPos ⟨3, by decide⟩ pos).tree = ⟨0, Nat.pow_pos (by decide)⟩ :=
                Fin.ext (htTree_three_eq_zero pos.isLt)
              have hlf3 : (wotsLeafOfPos ⟨3, by decide⟩ pos).leaf.val = gd.pos.toNat / 2 ^ 28 := by
                change (gd.pos.toNat / 2 ^ 28) % 512 = gd.pos.toNat / 2 ^ 28
                have hlim := gd.inRange; unfold POS_LIMIT HT_INST at hlim
                exact Nat.mod_eq_of_lt (by omega)
              have hlf3_416 : (wotsLeafOfPos ⟨3, by decide⟩ pos).leaf.val < 416 := by
                rw [hlf3]; have hlim := gd.inRange; unfold POS_LIMIT HT_INST at hlim; omega
              rw [hL, htr3] at h0
              have h0' := htAuthPath_l3_one v (wotsLeafOfPos ⟨3, by decide⟩ pos).leaf hlf3_416
              have h0eq : auth31 = labelNode v (.inr (l3NodeSite ⟨siblingIdx ((wotsLeafOfPos ⟨3, by decide⟩ pos).leaf.val / 2), by
                  have : (wotsLeafOfPos ⟨3, by decide⟩ pos).leaf.val / 2 < 208 := by omega
                  unfold siblingIdx; split_ifs <;> omega⟩)) := h0.trans h0'
              simpa only [hlf3] using h0eq
            obtain ⟨_, _, hdivM, hmodM⟩ := spliceNode_eq_some_iff hpayMsgLt hsplM
            have hpayMsgEq : payMsg = l3Auth1ModV v (gd.pos.toNat / 2 ^ 28) := by
              have hlf3_416 : gd.pos.toNat / 2 ^ 28 < 416 := by
                have hlim := gd.inRange; unfold POS_LIMIT HT_INST at hlim; omega
              rw [← hmodM, hauth31Eq]
              unfold l3Auth1ModV; rw [dif_pos hlf3_416]
            have hdecMsgFor : decodeHMsgFor (l3Auth1ModV v) (h (wireHMsg p.r msg)) = some gd := by
              unfold decodeHMsgFor; rw [hmsg]; simp [hpayMsgEq]
            let a0 : Fin D_LAYERS → Node := fun l => labelNode v (.inr (htAuth0Site (wotsLeafOfPos l pos)))
            let mkFull : Fin MERKLE_SLOTS → Node := fun k =>
              if k.val = 3 then a0 ⟨0, by decide⟩
              else if k.val = 12 then a0 ⟨1, by decide⟩
              else if k.val = 21 then a0 ⟨2, by decide⟩
              else if k.val = 31 then a0 ⟨3, by decide⟩
              else p'.merkle k
            let pFull : ParsedSig := { p' with merkle := mkFull }
            have hbgsEqFull : bgsNodesOf pFull = bgsNodesOf p' := by
              funext k; unfold bgsNodesOf
              split_ifs with h1 h2
              · rfl
              · rfl
              · change mkFull ⟨k.val - 56, _⟩ = p'.merkle ⟨k.val - 56, _⟩
                have hklt : k.val - 56 < 3 := by omega
                have hne3 : k.val - 56 ≠ 3 := by omega
                have hne12 : k.val - 56 ≠ 12 := by omega
                have hne21 : k.val - 56 ≠ 21 := by omega
                have hne31 : k.val - 56 ≠ 31 := by omega
                change (if k.val - 56 = 3 then a0 ⟨0, by decide⟩
                  else if k.val - 56 = 12 then a0 ⟨1, by decide⟩
                  else if k.val - 56 = 21 then a0 ⟨2, by decide⟩
                  else if k.val - 56 = 31 then a0 ⟨3, by decide⟩
                  else p'.merkle ⟨k.val - 56, _⟩) = p'.merkle ⟨k.val - 56, _⟩
                rw [if_neg hne3, if_neg hne12, if_neg hne21, if_neg hne31]
              · rfl
            have hpieces : ∀ l : Fin D_LAYERS,
                [htStep1Of pFull l.val] = htStep1Piece v pos cws l ∧
                htOthersOf pFull l.val = htOthersPiece v pos cws l ∧
                htAuthOf pFull l.val = htAuthPiece v pos l := by
              intro l
              obtain ⟨_, _, hrec, hauthTail, _⟩ := hlayerSpec l
              have hlen : (htSavedChains v l (wotsLeafOfPos l pos).tree (wotsLeafOfPos l pos).leaf (cws l)).length =
                  htL l.val := by simp only [htSavedChains, List.length_map, List.length_finRange]
              have hsplit := reconstructWotsChains_split (v := cws l) hlen
              rw [← hsplit] at hrec
              have hlenRm : (removeAt (step1Idx l.val (cws l))
                  (htSavedChains v l (wotsLeafOfPos l pos).tree (wotsLeafOfPos l pos).leaf (cws l))).length =
                  htL l.val - 1 := by
                rw [length_removeAt (by rw [hlen]; exact step1Idx_lt _ _), hlen]
              obtain ⟨h1, h2⟩ := reconstructWotsChains_inj (length_htOthersOf p' l.val) hlenRm hrec
              refine ⟨by change [htStep1Of p' l.val] = _; rw [h1]; rfl, h2, ?_⟩
              apply List.ext_getElem (by rw [length_htAuthOf, length_htAuthPiece])
              intro i hi1 hi2
              rw [length_htAuthOf] at hi1
              have hget1 : (htAuthOf pFull l.val)[i] = (htAuthOf pFull l.val).getD i 0 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_htAuthOf]; exact hi1), Option.getD_some]
              have hget2 : (htAuthPiece v pos l)[i] = (htAuthPiece v pos l).getD i 0 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_htAuthPiece]; exact hi1), Option.getD_some]
              rw [hget1, hget2]
              have hblt : htAuthBase l.val + i < MERKLE_SLOTS := by
                fin_cases l <;> (simp only [htHeight, htAuthBase, MERKLE_SLOTS] at hi1 ⊢; omega)
              rw [getD_htAuthOf pFull hi1 hblt]
              cases i with
              | zero =>
                unfold htAuthPiece
                rw [htAuthPath_head v l (wotsLeafOfPos l pos).tree (wotsLeafOfPos l pos).leaf]
                change mkFull ⟨htAuthBase l.val + 0, hblt⟩ = a0 l
                fin_cases l <;> rfl
              | succ j =>
                have hne : htAuthBase l.val + (j + 1) ≠ 3 ∧ htAuthBase l.val + (j + 1) ≠ 12 ∧
                    htAuthBase l.val + (j + 1) ≠ 21 ∧ htAuthBase l.val + (j + 1) ≠ 31 := by
                  fin_cases l <;> (simp only [htHeight, htAuthBase] at hi1 ⊢; omega)
                have hmk : mkFull ⟨htAuthBase l.val + (j + 1), hblt⟩ = p'.merkle ⟨htAuthBase l.val + (j + 1), hblt⟩ := by
                  simp only [mkFull, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, ↓reduceIte]
                change mkFull ⟨htAuthBase l.val + (j + 1), hblt⟩ = _
                rw [hmk, ← getD_htAuthOf p' hi1 hblt]
                have htl1 : (htAuthOf p' l.val).getD (j + 1) 0 = (htAuthOf p' l.val).tail.getD j 0 := by
                  cases hl : htAuthOf p' l.val with
                  | nil => have := length_htAuthOf p' l.val; simp [hl] at this; omega
                  | cons a rest => rfl
                have htl2 : (htAuthPiece v pos l).getD (j + 1) 0 = (htAuthPiece v pos l).tail.getD j 0 := by
                  cases hl : htAuthPiece v pos l with
                  | nil => have := length_htAuthPiece v pos l; simp [hl] at this; omega
                  | cons a rest => rfl
                rw [htl1, htl2, hauthTail]
                rfl
            have hbgsAll : sliceNodes (bgsNodesOf pFull) 0 59 = canonicalBgsFtsNodes v gd := by
              rw [hbgsEqFull]; exact bgsSlices_eq_canonical v gd (bgsNodesOf p') hbgsLayers hbgsAuth
            have hpFullEq : pFull = canonicalParsedSig v gd cws p.r ctrs :=
              parsedSig_eq_canonical hbgsAll hpieces (fun l => (hlayerSpec l).2.1)
            have hpCarry : p = carryCompress pFull := by
              refine parsedSig_eq_carryCompress (p := p) (pFull := pFull) rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_
              · intro k h3 h12 h21 h31 h32
                change p.merkle k = mkFull k
                simp only [mkFull, h3, h12, h21, h31, ↓reduceIte]
                change p.merkle k = Function.update p.merkle ⟨32, by decide⟩ auth31 k
                rw [Function.update_of_ne (fun heq => h32 (congrArg Fin.val heq))]
              · have h0 := (hlayerSpec ⟨0, by decide⟩).2.2.2.2
                have hne : (⟨3, by decide⟩ : Fin MERKLE_SLOTS) ≠ ⟨32, by decide⟩ := by decide
                simpa [p', pFull, mkFull, htAuthBase, Function.update_of_ne hne, a0] using h0
              · have h1 := (hlayerSpec ⟨1, by decide⟩).2.2.2.2
                have hne : (⟨12, by decide⟩ : Fin MERKLE_SLOTS) ≠ ⟨32, by decide⟩ := by decide
                simpa [p', pFull, mkFull, htAuthBase, Function.update_of_ne hne, a0] using h1
              · have h2 := (hlayerSpec ⟨2, by decide⟩).2.2.2.2
                have hne : (⟨21, by decide⟩ : Fin MERKLE_SLOTS) ≠ ⟨32, by decide⟩ := by decide
                simpa [p', pFull, mkFull, htAuthBase, Function.update_of_ne hne, a0] using h2
              · have h3 := (hlayerSpec ⟨3, by decide⟩).2.2.2.2
                have hne : (⟨31, by decide⟩ : Fin MERKLE_SLOTS) ≠ ⟨32, by decide⟩ := by decide
                simpa [p', pFull, mkFull, htAuthBase, Function.update_of_ne hne, a0] using h3
              · apply BitVec.eq_of_toNat_eq
                have hmk32 : pFull.merkle ⟨32, by decide⟩ = auth31 := by
                  change mkFull ⟨32, by decide⟩ = auth31
                  simp [mkFull, p', Function.update_self]
                rw [hmk32, BitVec.toNat_ofNat, hdivM, Nat.mod_eq_of_lt (p.merkle ⟨32, by decide⟩).isLt]
            rw [hpFullEq] at hpCarry
            refine ⟨p, gd, ctrs, cws, rfl, hdecMsgFor, hcov, fun l => (hlayerSpec l).1, hpCarry, ?_⟩
            rw [← hpCarry]
            exact (encodeSig_of_decodeSig hdec).symm
          · simp at hver

end ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
