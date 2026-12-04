import ShrincsGolfCandidate.Bgs4.WidthBudget.Numeric
namespace ShrincsGolfCandidate.Bgs4.WidthBudget
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Wire Codebook Scheme Budgets
open scoped ENNReal
open private zSign one_le_zSign fts_mgf_step zSign_fixed_le
  notLayerGe notLayerGe_of_tag_ne notLayerGe_of_lt htLayerBlocks htLayerBlocks_eq
  htFixedBlocks htFixedBlocks_4 one_le_fts_factor htRemPosBound_le_pow37
  htMaxCtr_le_pow24 pow_htHeight_le onlyQueries_searchLoop_lt htRemPosBound_step
  from ShrincsGolfCandidate.Bgs4.Budgets

/-- The accumulator may hold width flags and transcript fields as required by the encoder.
The forest and tree callbacks perform the actual addressed circuit computations. -/
structure Plan (S A : Type) where
  decode : Nat → BitVec 256 → Option WotsDigits
  forest : BitVec 128 → GoodDigest → OracleComp HashSpec (Node × S)
  tree : BitVec 128 → Nat → Nat → Nat → WotsDigits → OracleComp HashSpec (Node × List Node × List Node)
  add : S → Nat → Nat → WotsDigits → List Node → List Node → S
  finish : BitVec 128 → Nat → GoodDigest → S → Option A

variable {S A : Type} (p : Plan S A)

def signLayers (skSeed : BitVec 128) :
    Nat → Nat → Node → S → OracleComp HashSpec (Option S)
  | 0, _, _, acc => pure (some acc)
  | rem+1, remPos, curRoot, acc => do
    let l := D_LAYERS-(rem+1)
    let leaf := remPos % 2^htHeight l
    let tree := remPos / 2^htHeight l
    let found ← searchLoop (fun c => wireHWots l tree leaf c curRoot) (p.decode l) (htMaxCtr l) 0
    match found with
    | none => pure none
    | some (ctr, digits) =>
      let (nextRoot, auth, chains) ← p.tree skSeed l tree leaf digits
      signLayers skSeed rem tree nextRoot (p.add acc l ctr digits chains auth)

def sign (input : SecretKey × Message) : OracleComp HashSpec (Option A) := do
  let (sk,msg) := input
  let a ← hQuery (wirePrfMsg (skPrfOf sk) msg)
  let r := a.extractLsb' 0 128
  let found ← searchLoop (fun c => wireHMsg c r msg) decodeHMsg M_FTS 0
  match found with
  | none => pure none
  | some (ctr, gd) =>
    let (root,acc) ← p.forest (skSeedOf sk) gd
    let state ← signLayers p (skSeedOf sk) D_LAYERS gd.pos.toNat root acc
    pure (state >>= p.finish r ctr gd)

structure CostLaws : Prop where
  loss : ∀ l, failMass (p.decode l) = miss l
  valid : ∀ l a v, p.decode l a = some v → wotsValid l v
  forestCost : ∀ H sk gd, compBlocks H (p.forest sk gd) ≤ BGS_GRAPH_BLOCKS
  forestTags : ∀ sk gd, OnlyQueries (fun q => queryTag q < 2) (p.forest sk gd)
  treeCost : ∀ H sk l tr lf digits, l<D_LAYERS → wotsValid l digits →
    compBlocks H (p.tree sk l tr lf digits) ≤ htLayerBlocks l
  treeTags : ∀ sk l tr lf digits, OnlyQueries (fun q => queryTag q < 2) (p.tree sk l tr lf digits)

variable (cost : CostLaws p)
include cost

theorem layers_moment (skSeed : BitVec 128) :
    ∀ rem remPos curRoot acc (c : RCache),
      rem ≤ D_LAYERS →
      remPos < htRemPosBound (D_LAYERS - rem) →
      (∀ l' tr lf ctr nd, D_LAYERS - rem ≤ l' → l' < 16 → tr < 2 ^ 64 → lf < 4096 →
        ctr < 2 ^ 24 → c (wireHWots l' tr lf ctr nd) = none) →
      V zSign (signLayers p skSeed rem remPos curRoot acc) c ≤
        zSign ^ htFixedBlocks rem * htFacProd rem := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ _; simp [signLayers, htFixedBlocks, htFacProd]
  | succ rem ih =>
    intro remPos curRoot acc c hrem hposB hfresh
    unfold signLayers
    set l := D_LAYERS - (rem + 1)
    set hl := htHeight l
    set leaf := remPos % 2 ^ hl
    set tree := remPos / 2 ^ hl
    have hlLt : l < D_LAYERS := by dsimp only [l]; unfold D_LAYERS at *; omega
    have hl16 : l < 16 := lt_trans hlLt (by unfold D_LAYERS; decide)
    have hremPos37 : remPos < 2 ^ 37 :=
      lt_of_lt_of_le hposB (htRemPosBound_le_pow37 l)
    have htree64 : tree < 2 ^ 64 :=
      lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hremPos37 (by norm_num))
    have hleaf4096 : leaf < 4096 := by
      have hm := Nat.mod_lt remPos (by positivity : 0 < 2 ^ hl)
      have h2 : 2 ^ hl ≤ 1024 := pow_htHeight_le l
      omega
    have hsrchV : V zSign (searchLoop (fun ctr => wireHWots l tree leaf ctr curRoot) (p.decode l)
        (htMaxCtr l) 0) c ≤ htFac l := by
      apply V_searchLoop zSign (htFac l) 1 one_le_zSign (one_le_htFac l)
        (fun ctr => wireHWots l tree leaf ctr curRoot) (p.decode l) (htMaxCtr l)
        (fun ctr _ => blocks_wireHWots l tree leaf ctr curRoot)
        (fun s1 s2 hs1 hs2 heq =>
          (wireHWots_inj hl16 hl16 htree64 htree64 hleaf4096 hleaf4096
            (lt_of_lt_of_le hs1 (htMaxCtr_le_pow24 l))
            (lt_of_lt_of_le hs2 (htMaxCtr_le_pow24 l)) heq).2.2.2.1)
        (by rw [cost.loss]; exact ht_mgf_step l) (htMaxCtr l) 0 (by omega) c
      intro s _ hs
      exact hfresh l tree leaf s curRoot le_rfl hl16 htree64 hleaf4096
        (lt_of_lt_of_le hs (htMaxCtr_le_pow24 l))
    have hsrchOnly : OnlyQueries (notLayerGe (l + 1))
        (searchLoop (fun ctr => wireHWots l tree leaf ctr curRoot) (p.decode l) (htMaxCtr l) 0) :=
      onlyQueries_searchLoop_lt _ (p.decode l) (htMaxCtr l)
        (fun ctr hctr => notLayerGe_of_lt (Nat.lt_succ_self l) hl16 htree64 hleaf4096
          (lt_of_lt_of_le hctr (htMaxCtr_le_pow24 l)))
        (htMaxCtr l) 0 (by omega)
    have hcont : ∀ x ∈ support (roRun
        (searchLoop (fun ctr => wireHWots l tree leaf ctr curRoot) (p.decode l) (htMaxCtr l) 0) c),
        V zSign (match x.1 with
          | none => pure none
          | some (ctrL, vHt) => do
              let (nextRoot, authL, chainsL) ←
                p.tree skSeed l tree leaf vHt
              signLayers p skSeed rem tree nextRoot (p.add acc l ctrL vHt chainsL authL)) x.2 ≤
          zSign ^ htFixedBlocks (rem + 1) * htFacProd rem := by
      intro x hx
      cases hx1 : x.1 with
      | none =>
        simp only [V_pure]
        exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_zSign) (one_le_htFacProd _)
      | some pWots =>
        rcases pWots with ⟨ctrL, vHt⟩
        dsimp only
        have hvalid : wotsValid l vHt := by
          obtain ⟨h, _, hh⟩ := (exists_agreesWithFn_evalWithAnswerFn_eq_iff_mem_support
            (searchLoop (fun ctr => wireHWots l tree leaf ctr curRoot) (p.decode l) (htMaxCtr l) 0)
            c x.1).mpr ⟨x.2, hx⟩
          rw [hx1] at hh
          exact cost.valid _ _ _ (evalWithAnswerFn_searchLoop_some h _ _ (htMaxCtr l) 0 ctrL vHt hh).2.2
        have hstepBlk : ∀ h : Hash,
            compBlocks h (p.tree skSeed l tree leaf vHt) ≤
              htLayerBlocks l := by
          intro h
          exact cost.treeCost h _ _ _ _ _ hlLt hvalid
        have hthV : V zSign (p.tree skSeed l tree leaf vHt) x.2 ≤
            zSign ^ htLayerBlocks l :=
          V_of_compBlocks_le zSign one_le_zSign _ _ hstepBlk x.2
        have hfresh1 : ∀ l' tr lf ctr nd, D_LAYERS - rem ≤ l' → l' < 16 → tr < 2 ^ 64 →
            lf < 4096 → ctr < 2 ^ 24 → x.2 (wireHWots l' tr lf ctr nd) = none := by
          intro l' tr lf ctr nd hge hl' htr' hlf' hc'
          have hge' : l + 1 ≤ l' := by dsimp only [l]; unfold D_LAYERS at *; omega
          refine roRun_preserves_fresh hsrchOnly ?_ c ?_ x hx
          · intro hnot; exact hnot l' tr lf ctr nd hge' hl' htr' hlf' hc' rfl
          · exact hfresh l' tr lf ctr nd (by omega) hl' htr' hlf' hc'
        have hthOnly : OnlyQueries (notLayerGe (l + 1))
            (p.tree skSeed l tree leaf vHt) :=
          onlyQueries_mono (fun q hq => notLayerGe_of_tag_ne (by unfold TAG_H_WOTS; omega))
            (cost.treeTags skSeed l tree leaf vHt)
        have htreeB : tree < htRemPosBound (D_LAYERS - rem) := by
          have hlSucc : D_LAYERS - rem = l + 1 := by dsimp only [l]; unfold D_LAYERS at *; omega
          rw [hlSucc]
          have hstep := htRemPosBound_step l hlLt
          exact Nat.div_lt_of_lt_mul (by rw [← hstep]; exact hposB)
        refine le_trans (V_bind_le zSign _ _ x.2 (zSign ^ htFixedBlocks rem * htFacProd rem) ?_) ?_
        · intro y hy
          rcases y with ⟨⟨nextRoot, authL, chainsL⟩, c2⟩
          refine ih tree nextRoot _ c2 (by omega) htreeB ?_
          intro l' tr lf ctr nd hge hl' htr' hlf' hc'
          have hge' : l + 1 ≤ l' := by dsimp only [l]; unfold D_LAYERS at *; omega
          refine roRun_preserves_fresh hthOnly ?_ x.2 ?_ _ hy
          · intro hnot; exact hnot l' tr lf ctr nd hge' hl' htr' hlf' hc' rfl
          · exact hfresh1 l' tr lf ctr nd hge hl' htr' hlf' hc'
        · calc V zSign (p.tree skSeed l tree leaf vHt) x.2 *
                (zSign ^ htFixedBlocks rem * htFacProd rem)
              ≤ zSign ^ htLayerBlocks l * (zSign ^ htFixedBlocks rem * htFacProd rem) :=
                mul_le_mul' hthV le_rfl
            _ = zSign ^ htFixedBlocks (rem + 1) * htFacProd rem := by
                simp only [htFixedBlocks, l, pow_add, mul_assoc]
    refine le_trans (V_bind_le zSign _ _ c _ hcont) ?_
    calc V zSign (searchLoop (fun ctr => wireHWots l tree leaf ctr curRoot) (p.decode l)
            (htMaxCtr l) 0) c * (zSign ^ htFixedBlocks (rem + 1) * htFacProd rem)
        ≤ htFac l * (zSign ^ htFixedBlocks (rem + 1) * htFacProd rem) :=
          mul_le_mul' hsrchV le_rfl
      _ = zSign ^ htFixedBlocks (rem + 1) * htFacProd (rem + 1) := by
          rw [show htFacProd (rem + 1) = htFac l * htFacProd rem from rfl]; ring

theorem sign_moment (sk : SecretKey) (msg : Message) :
    V zSign (sign p (sk, msg)) ∅ ≤ (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER := by
  unfold sign
  dsimp only
  have hprfV : V zSign (hQuery (wirePrfMsg (skPrfOf sk) msg)) ∅ ≤ zSign ^ 1 := by
    apply V_of_compBlocks_le zSign one_le_zSign _ 1
    intro h; rw [compBlocks_hQuery, blocks_wirePrfMsg]
  have hprfOnly : OnlyQueries (fun q => queryTag q = TAG_PRF_MSG)
      (hQuery (wirePrfMsg (skPrfOf sk) msg)) := by
    rw [onlyQueries_hQuery]; exact queryTag_wirePrfMsg _ _
  have hcont1 : ∀ x ∈ support (roRun (hQuery (wirePrfMsg (skPrfOf sk) msg)) ∅),
      V zSign (do
          let r := x.1.extractLsb' 0 128
          let found ← searchLoop (fun c => wireHMsg c r msg) decodeHMsg M_FTS 0
          match found with
          | none => pure none
          | some (ctrFts, gd) => do
              let (forestRoot, ftsSigNodes) ← p.forest (skSeedOf sk) gd
              let htRes ← signLayers p (skSeedOf sk) D_LAYERS gd.pos.toNat forestRoot ftsSigNodes
              pure (htRes >>= p.finish r ctrFts gd)) x.2 ≤
        ((71 : ENNReal) / 50) * (zSign ^ 3309115 * htFacProd D_LAYERS) := by
    intro x hx
    set r := x.1.extractLsb' 0 128
    have hfreshTag : ∀ q, queryTag q ≠ TAG_PRF_MSG → x.2 q = none := by
      intro q hne
      exact roRun_preserves_fresh hprfOnly hne ∅ rfl x hx
    have hftsV : V zSign (searchLoop (fun c => wireHMsg c r msg) decodeHMsg M_FTS 0) x.2 ≤
        (71 : ENNReal) / 50 := by
      apply V_searchLoop zSign (71 / 50) 1 one_le_zSign one_le_fts_factor
        (fun c => wireHMsg c r msg) decodeHMsg M_FTS
        (fun c _ => blocks_wireHMsg c r msg)
        (fun s1 s2 hs1 hs2 heq =>
          (wireHMsg_inj (lt_trans hs1 (by unfold M_FTS FTS_CTR_BITS; norm_num))
            (lt_trans hs2 (by unfold M_FTS FTS_CTR_BITS; norm_num)) heq).1)
        fts_mgf_step M_FTS 0 (by omega) x.2
      intro s _ _
      exact hfreshTag _ (by rw [queryTag_wireHMsg]; decide)
    have hftsOnly : OnlyQueries (fun q => queryTag q = TAG_H_MSG)
        (searchLoop (fun c => wireHMsg c r msg) decodeHMsg M_FTS 0) :=
      onlyQueries_searchLoop (fun c => wireHMsg c r msg) decodeHMsg
        (fun c => queryTag_wireHMsg c r msg) M_FTS 0
    refine le_trans (V_bind_le zSign _ _ x.2 (zSign ^ 3309115 * htFacProd D_LAYERS) ?_)
      (mul_le_mul' hftsV le_rfl)
    intro y hy
    cases hy1 : y.1 with
    | none =>
      simp only [V_pure]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_zSign) (one_le_htFacProd _)
    | some pFts =>
      rcases pFts with ⟨ctrFts, gd⟩
      dsimp only
      have hfresh2 : ∀ q, queryTag q = TAG_H_WOTS → y.2 q = none := by
        intro q hq
        exact roRun_preserves_fresh hftsOnly (by rw [hq]; decide) x.2
          (hfreshTag q (by rw [hq]; decide)) y hy
      have hbgsV : V zSign (p.forest (skSeedOf sk) gd) y.2 ≤ zSign ^ BGS_GRAPH_BLOCKS := by
        apply V_of_compBlocks_le zSign one_le_zSign _ BGS_GRAPH_BLOCKS
        intro h
        exact cost.forestCost h (skSeedOf sk) gd
      have hbgsOnly : OnlyQueries (fun q => queryTag q < 2) (p.forest (skSeedOf sk) gd) :=
        cost.forestTags (skSeedOf sk) gd
      refine le_trans (V_bind_le zSign _ _ y.2 (zSign ^ 2807804 * htFacProd D_LAYERS) ?_) ?_
      · intro w hw
        rcases w with ⟨⟨forestRoot, ftsSigNodes⟩, c3⟩
        have hfresh3 : ∀ q, queryTag q = TAG_H_WOTS → c3 q = none := by
          intro q hq
          exact roRun_preserves_fresh hbgsOnly (by rw [hq]; decide) y.2 (hfresh2 q hq) _ hw
        refine le_trans (V_bind_le zSign _ _ c3 1 (fun v _ => by simp)) ?_
        rw [mul_one]
        have hhtV := layers_moment p cost (skSeedOf sk) D_LAYERS gd.pos.toNat forestRoot ftsSigNodes
          c3 le_rfl (by simpa [htRemPosBound, D_LAYERS] using gd.pos.isLt)
          (fun l' tr lf ctr nd _ _ _ _ _ => hfresh3 _ (queryTag_wireHWots l' tr lf ctr nd))
        rw [htFixedBlocks_4] at hhtV
        exact hhtV
      · calc V zSign (p.forest (skSeedOf sk) gd) y.2 *
                (zSign ^ 2807804 * htFacProd D_LAYERS)
              ≤ zSign ^ BGS_GRAPH_BLOCKS * (zSign ^ 2807804 * htFacProd D_LAYERS) :=
                mul_le_mul' hbgsV le_rfl
            _ = zSign ^ 3309115 * htFacProd D_LAYERS := by
                have hsum : BGS_GRAPH_BLOCKS + 2807804 = 3309115 := by unfold BGS_GRAPH_BLOCKS; norm_num
                rw [← mul_assoc, ← pow_add, hsum]
  refine le_trans (V_bind_le zSign _ _ ∅ _ hcont1) ?_
  calc V zSign (hQuery (wirePrfMsg (skPrfOf sk) msg)) ∅ *
        (((71 : ENNReal) / 50) * (zSign ^ 3309115 * htFacProd D_LAYERS))
      ≤ zSign ^ 1 * (((71 : ENNReal) / 50) * (zSign ^ 3309115 * htFacProd D_LAYERS)) :=
        mul_le_mul' hprfV le_rfl
    _ = zSign ^ SIGN_FIXED_BLOCKS * ((71 / 50 : ENNReal) * htFacProd D_LAYERS) := by
        have hsum : 1 + 3309115 = SIGN_FIXED_BLOCKS := by unfold SIGN_FIXED_BLOCKS; norm_num
        rw [← hsum, pow_add]; ac_rfl
    _ ≤ ((2 : ENNReal) ^ 14 * (9 / 8 : ENNReal)) * ((71 / 50 : ENNReal) * htFacProd D_LAYERS) :=
        mul_le_mul' zSign_fixed_le le_rfl
    _ = (2 : ENNReal) ^ 14 * ((9 / 8 : ENNReal) * ((71 / 50 : ENNReal) * htFacProd D_LAYERS)) := by
        rw [mul_assoc]
    _ ≤ (2 : ENNReal) ^ 14 * (2 : ENNReal) ^ 2 := mul_le_mul' le_rfl mgf_factors_le
    _ = (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER := by
        rw [← pow_add]; rfl


end ShrincsGolfCandidate.Bgs4.WidthBudget
#print axioms ShrincsGolfCandidate.Bgs4.WidthBudget.sign_moment
