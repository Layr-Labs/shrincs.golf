import ShrincsGolfCandidate.Bgs4.CarryBudgetInfra

namespace ShrincsGolfCandidate.Bgs4.CarryBudgets

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4 Wire Codebook Scheme Budgets
open scoped BigOperators ENNReal

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536

/-- Only the cached top layer changes the per-trial tree cost. -/
def treeCost (l : Nat) : Nat := if l = 3 then 941 else htTreeCost l

theorem compBlocks_layer_le (h : Hash) (cache : TopCache.Table) (seed : BitVec 128)
    {l pos : Nat} (hl : l < D_LAYERS) (hp : pos < POS_LIMIT)
    (vf : Nat → Nat) (hv : validSaveV l (some vf)) :
    compBlocks h (CarryScheme.layerSignM cache seed l (htTree l pos) (htLeaf l pos) vf) ≤ treeCost l := by
  by_cases h3 : l = 3
  · subst l
    have ht : htTree 3 pos = 0 := by
      have := pos_lt_pow37 hp
      change pos / 2 ^ 37 = 0
      exact Nat.div_eq_of_lt this
    have hf : htLeaf 3 pos < 512 := Nat.mod_lt _ (by decide)
    simp only [CarryScheme.layerSignM, ht, hf, and_self, if_true, treeCost]
    exact CarryBudgetInfra.compBlocks_cachedLayerM_le h seed cache _ vf
  · simp only [CarryScheme.layerSignM, h3, false_and, if_false, treeCost]
    exact compBlocks_htLayerSignM_le h seed hl _ _ _ hv (htLeaf_lt_htN hl hp)

theorem failMass_strict (nodes : HMsgCarry.TopPair) :
    failMass (HMsgCarry.strict nodes) = failMass decodeHMsg := by
  classical
  rw [failMass_eq_card_subtype, failMass_eq_card_subtype]
  have hc : Fintype.card {a : BitVec 256 // HMsgCarry.strict nodes a = none} =
      Fintype.card {a : BitVec 256 // decodeHMsg a = none} := by
    apply Fintype.card_congr
    exact {
      toFun := fun a => ⟨HMsgCarry.twist nodes a.1, a.2⟩
      invFun := fun a => ⟨HMsgCarry.twist nodes a.1, by simpa [HMsgCarry.strict] using a.2⟩
      left_inv := fun a => Subtype.ext (HMsgCarry.twist_twist nodes a.1)
      right_inv := fun a => Subtype.ext (HMsgCarry.twist_twist nodes a.1) }
  rw [hc]

/-- Search-success MGF factors `S_l ≥ z·(1 - fm_l)/(1 - z·fm_l)` (rounded up; `htSf_step`). -/
noncomputable def htSf (l : Nat) : ENNReal :=
  if l < 2 then (1200251 : ENNReal) / 1000000 else (1198089 : ENNReal) / 1000000

/-- Exponential moment bound of the HT layers `D_LAYERS - rem .. 3` of one attempt; layers `≥ L0` are fresh, the
    others crude; `X` bounds the continuation after a path rejection. -/
noncomputable def HB (L0 : Nat) : Nat → ENNReal → ENNReal
  | 0, _ => 1
  | rem + 1, X =>
      zSign ^ htLeafBlocks (D_LAYERS - (rem + 1)) *
      (if L0 ≤ D_LAYERS - (rem + 1) then
        htSf (D_LAYERS - (rem + 1)) * (zSign ^ treeCost (D_LAYERS - (rem + 1)) * HB L0 rem X) +
          zSign ^ htMaxCtr (D_LAYERS - (rem + 1)) * resFailBound (D_LAYERS - (rem + 1)) * X
      else zSign ^ htMaxCtr (D_LAYERS - (rem + 1)) *
        (zSign ^ treeCost (D_LAYERS - (rem + 1)) * HB L0 rem X + X))

/-- **Attempt bound (HT part).** From a cache `c` grown from `c0` only by the attempt's own queries, with the searches
    of layers `≥ L0` on the path of `pos` fresh in `c0`, the HT layers and the continuation `k` (`≤ X` after a path
    rejection, `≤ 1` after success) have moment `≤ HB L0 rem X`. -/
theorem V_signHtLoopE_attempt (cache : TopCache.Table) (skSeed : BitVec 128) (pos : Nat) (hpos : pos < POS_LIMIT) (c0 : RCache) (L0 : Nat)
    (hSf : ∀ l, l < D_LAYERS →
      zSign * ((1 - failMass (decodeHWotsTarget l 0)) + failMass (decodeHWotsTarget l 0) * htSf l) ≤ htSf l)
    (hfr : ∀ l, L0 ≤ l → l < D_LAYERS → ∀ q, covL l pos q → c0 q = none)
    {γ : Type} (k : Sum Nat (List Node × List Node × List Node × List Nat) → OracleComp HashSpec γ) (X : ENNReal)
    (hkf : ∀ l c, l < D_LAYERS → Sub c0 pos (l + 1) c → V zSign (k (Sum.inl l)) c ≤ X)
    (hks : ∀ r c, V zSign (k (Sum.inr r)) c ≤ 1) :
    ∀ rem remPos cur s1s oths auths ctrs c, rem ≤ D_LAYERS →
      remPos = pos / 2 ^ htBitOffset (D_LAYERS - rem) → Sub c0 pos (D_LAYERS - rem) c →
      V zSign (CarryScheme.signHtLoopE cache skSeed rem remPos cur s1s oths auths ctrs >>= k) c ≤ HB L0 rem X := by
  intro rem
  induction rem with
  | zero =>
    intro remPos cur s1s oths auths ctrs c _ _ _
    simp only [CarryScheme.signHtLoopE, pure_bind, HB]
    exact hks _ _
  | succ rem ih =>
    intro remPos cur s1s oths auths ctrs c hrem hposR hsub
    have hl4 : D_LAYERS - (rem + 1) < D_LAYERS := by unfold D_LAYERS at *; omega
    have hlsucc : D_LAYERS - rem = D_LAYERS - (rem + 1) + 1 := by unfold D_LAYERS at *; omega
    have htree : remPos / 2 ^ htHeight (D_LAYERS - (rem + 1)) = htTree (D_LAYERS - (rem + 1)) pos := by
      rw [hposR]; unfold htTree; rw [pow_add, Nat.div_div_eq_div_mul]
    have hleaf : remPos % 2 ^ htHeight (D_LAYERS - (rem + 1)) = htLeaf (D_LAYERS - (rem + 1)) pos := by
      rw [hposR]; rfl
    have hnext : htTree (D_LAYERS - (rem + 1)) pos = pos / 2 ^ htBitOffset (D_LAYERS - rem) := by
      unfold htTree; rw [hlsucc, htBitOffset_succ hl4]
    have ih' := ih
    unfold CarryScheme.signHtLoopE
    simp only [HB]
    rw [bind_assoc, htree, hleaf]
    rw [hlsucc] at ih' hnext
    clear ih
    generalize hl : D_LAYERS - (rem + 1) = l at hl4 hlsucc htree hleaf hnext hsub ih' ⊢
    have hspaceLt : HT_CANDS * htWireRadix l < 2 ^ 24 := by
      rw [htWireRadix_eq l]; unfold HT_CANDS; norm_num
    have hcov : ∀ s, s < HT_CANDS * htWireRadix l →
        covL l pos (wireHWots l (htTree l pos) (htLeaf l pos) s cur.1 cur.2) :=
      fun s hs => ⟨s, cur.1, cur.2, lt_trans hs hspaceLt, rfl⟩
    have hl16 : l < 16 := lt_of_lt_of_le hl4 (by unfold D_LAYERS; decide)
    have hinj : ∀ s s', s < HT_CANDS * htWireRadix l → s' < HT_CANDS * htWireRadix l →
        wireHWots l (htTree l pos) (htLeaf l pos) s cur.1 cur.2 =
          wireHWots l (htTree l pos) (htLeaf l pos) s' cur.1 cur.2 → s = s' :=
      fun s s' hs hs' heq => (wireHWots_inj hl16 hl16 (htTree_lt (pos_lt_pow37 hpos))
        (htTree_lt (pos_lt_pow37 hpos)) (htLeaf_lt hl4) (htLeaf_lt hl4)
        (lt_trans hs hspaceLt) (lt_trans hs' hspaceLt) heq).2.2.2.1
    have hR : ∀ c' s u, s < HT_CANDS * htWireRadix l → Sub c0 pos (l + 1) c' →
        Sub c0 pos (l + 1) (c'.cacheQuery (wireHWots l (htTree l pos) (htLeaf l pos) s cur.1 cur.2) u) :=
      fun c' s u hs h => Sub_cache h (Or.inr ⟨l, Nat.lt_succ_self _, hcov s hs⟩) u
    refine le_trans (V_bind_le zSign _ _ c
      (if L0 ≤ l then htSf l * (zSign ^ treeCost l * HB L0 rem X) +
        zSign ^ htMaxCtr l * resFailBound l * X
      else zSign ^ htMaxCtr l * (zSign ^ treeCost l * HB L0 rem X + X)) fun sib hsib => ?_) ?_
    · have hsub_sib : Sub c0 pos l sib.2 :=
        Sub_run (onlyQueries_sibLeafM _ _ _ _) (fun q hq => Or.inl hq) hsub sib hsib
      have hsub1 : Sub c0 pos (l + 1) sib.2 := Sub_mono (Nat.le_succ _) hsub_sib
      set targetCarry := auth0Carry l (merkleNodeOf sib.1.1)
      have htc : targetCarry < htCarryT l := auth0Carry_lt l _
      rw [bind_assoc]
      -- the continuation after a hit: the layer tree, then the remaining layers
      have hgs : ∀ c' ctr v u, Sub c0 pos (l + 1) c' → decodeHWotsCarry l u = some (v, targetCarry) →
          V zSign ((CarryScheme.layerSignM cache skSeed l (htTree l pos) (htLeaf l pos) (htVf v) >>= fun x =>
            CarryScheme.signHtLoopE cache skSeed rem (htTree l pos) x.1 (s1s ++ [x.2.2.getD (step1Idx l v) 0])
              (oths ++ removeAt (step1Idx l v) x.2.2) (auths ++ htAuthStrip l x.2.1) (ctr :: ctrs)) >>= k) c' ≤
            zSign ^ treeCost l * HB L0 rem X := by
        intro c' ctr v u hc' hd
        rw [bind_assoc]
        have hsv : validSaveV l (some (htVf v)) := htVf_validSaveV (decodeHWotsCarry_valid hd)
        refine le_trans (V_bind_le zSign _ _ c' (HB L0 rem X) fun x hx => ?_) ?_
        · exact ih' _ _ _ _ _ _ _ (by omega) hnext
            (Sub_run (CarryBudgetInfra.onlyQueries_layerSignM _ _ _ _ _ _) (fun q hq => Or.inl hq) hc' x hx)
        · exact mul_le_mul' (V_of_compBlocks_le zSign one_le_zSign _ _
            (fun h => compBlocks_layer_le h cache skSeed hl4 hpos (htVf v) hsv) c') le_rfl
      have hgf : ∀ c', Sub c0 pos (l + 1) c' →
          V zSign ((pure (Sum.inl l) : OracleComp HashSpec _) >>= k) c' ≤ X := by
        intro c' hc'; rw [pure_bind]; exact hkf l c' hl4 hc'
      let gCont : Option (Nat × WotsDigits) → OracleComp HashSpec γ := fun o =>
        (match o with
        | none => pure (Sum.inl l)
        | some (ctr, v) =>
          CarryScheme.layerSignM cache skSeed l (htTree l pos) (htLeaf l pos) (htVf v) >>= fun x =>
            CarryScheme.signHtLoopE cache skSeed rem (htTree l pos) x.1 (s1s ++ [x.2.2.getD (step1Idx l v) 0])
              (oths ++ removeAt (step1Idx l v) x.2.2) (auths ++ htAuthStrip l x.2.1) (ctr :: ctrs)) >>= k
      split_ifs with hL0
      · -- fresh layer
        have hcont := V_resSearch_cont l targetCarry (htWireRadix l) HT_CANDS htc (by decide)
          zSign (htSf l) one_le_zSign _ (fun c _ => blocks_wireHWots _ _ _ _ _ _) hinj
          gCont (zSign ^ treeCost l * HB L0 rem X) X (Sub c0 pos (l + 1)) hR
          (fun c' ctr v u hc' hd => hgs c' ctr v u hc' hd)
          (fun c' hc' => hgf c' hc') (hSf l hl4)
          (htMaxCtr l) 0 0 (Nat.zero_le _) (by decide) sib.2 hsub1
          (fun r' j' hr' hj' _ => by
            have hs : r' + j' * htWireRadix l < HT_CANDS * htWireRadix l := by
              have : j' * htWireRadix l + htWireRadix l ≤ HT_CANDS * htWireRadix l := by
                rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj'
              omega
            refine hsub_sib _ (hfr l hL0 hl4 _ (hcov _ hs)) ?_
            rintro (htag | ⟨l', hl', hc'⟩)
            · rw [queryTag_wireHWots] at htag; unfold TAG_H_WOTS at htag; omega
            · exact covL_layer_ne hl4 hl' hpos (hcov _ hs) hc')
        refine hcont.trans (le_of_eq ?_)
        rw [Nat.sub_zero, resFailProb_zero, mul_pow, ← mul_add, resFailBound]
      · -- crude layer (possibly cached search)
        refine V_resSearch_crude l targetCarry (htWireRadix l) HT_CANDS (by decide) zSign one_le_zSign _
          (fun c _ => blocks_wireHWots _ _ _ _ _ _) gCont (zSign ^ treeCost l * HB L0 rem X + X) (Sub c0 pos (l + 1)) hR
          (fun c' ctr v u hc' hd => le_trans (hgs c' ctr v u hc' hd) le_self_add)
          (fun c' hc' => le_trans (hgf c' hc') le_add_self)
          (htMaxCtr l) 0 0 (Nat.zero_le _) (by decide) sib.2 hsub1
    · exact mul_le_mul' (V_of_compBlocks_le zSign one_le_zSign _ _
        (fun h => (compBlocks_sibLeafM h skSeed l _ _).le) c) le_rfl


theorem ev_strict_le (nodes : HMsgCarry.TopPair) (f : BitVec 256 → ENNReal) (A : ENNReal) (B : Nat → ENNReal)
    (hA : ∀ u, (HMsgCarry.strict nodes) u = none → f u ≤ A)
    (hB : ∀ u gd, (HMsgCarry.strict nodes) u = some gd → f u ≤ B gd.pos.toNat) :
    expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) f ≤
      failMass decodeHMsg * A + posWeight * ∑ pos ∈ Finset.range POS_LIMIT, B pos := by
  have hE : expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) f =
      ∑ u : BitVec 256, (2 ^ 256 : ENNReal)⁻¹ * f u := by
    rw [expectedValue_def, tsum_fintype]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [probOutput_uniformSample, card_bitVec_any, Nat.cast_pow, Nat.cast_ofNat]
  let G : BitVec 256 → ENNReal := fun u =>
    (if (HMsgCarry.strict nodes) u = none then A else 0) +
      ∑ gd : GoodDigest, (if (HMsgCarry.strict nodes) u = some gd then B gd.pos.toNat else 0)
  have hfG : ∀ u, f u ≤ G u := by
    intro u
    cases hd : (HMsgCarry.strict nodes) u with
    | none => simp only [G, hd, if_true, reduceCtorEq, if_false, Finset.sum_const_zero, add_zero]; exact hA u hd
    | some gd0 =>
      simp only [G, hd, reduceCtorEq, if_false, zero_add, Option.some.injEq, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      exact hB u gd0 hd
  have h1 : ∑ u : BitVec 256, (if (HMsgCarry.strict nodes) u = none then A else 0) =
      ((Finset.univ.filter fun u : BitVec 256 => (HMsgCarry.strict nodes) u = none).card : ENNReal) * A := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ u : BitVec 256, ∑ gd : GoodDigest, (if (HMsgCarry.strict nodes) u = some gd then B gd.pos.toNat else 0) =
      (HMSG_MULT : ENNReal) * ∑ gd : GoodDigest, B gd.pos.toNat := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun gd _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      HMsgCarry.card_strict_fiber nodes]
  have hsumG : ∑ u : BitVec 256, G u =
      ((Finset.univ.filter fun u : BitVec 256 => (HMsgCarry.strict nodes) u = none).card : ENNReal) * A +
        (HMSG_MULT : ENNReal) * ∑ gd : GoodDigest, B gd.pos.toNat := by
    simp only [G]
    rw [Finset.sum_add_distrib, h1, h2]
  rw [← failMass_strict nodes]
  rw [hE, ← Finset.mul_sum]
  calc (2 ^ 256 : ENNReal)⁻¹ * ∑ u : BitVec 256, f u
      ≤ (2 ^ 256 : ENNReal)⁻¹ * ∑ u : BitVec 256, G u :=
        mul_le_mul' le_rfl (Finset.sum_le_sum fun u _ => hfG u)
    _ = failMass (HMsgCarry.strict nodes) * A + posWeight * ∑ pos ∈ Finset.range POS_LIMIT, B pos := by
        have e1 : (2 ^ 256 : ENNReal)⁻¹ *
            (((Finset.univ.filter fun u : BitVec 256 => (HMsgCarry.strict nodes) u = none).card : ENNReal) * A) =
            failMass (HMsgCarry.strict nodes) * A := by
          rw [failMass, ENNReal.div_eq_inv_mul, mul_assoc]
        have e2 : (2 ^ 256 : ENNReal)⁻¹ * ((HMSG_MULT : ENNReal) *
            (((2 ^ 51 * BGS_NP ^ 8 : Nat) : ENNReal) * ∑ pos ∈ Finset.range POS_LIMIT, B pos)) =
            posWeight * ∑ pos ∈ Finset.range POS_LIMIT, B pos := by
          rw [posWeight, ENNReal.div_eq_inv_mul,
            show ((HMSG_MULT * (2 ^ 51 * BGS_NP ^ 8) : Nat) : ENNReal) =
              (HMSG_MULT : ENNReal) * ((2 ^ 51 * BGS_NP ^ 8 : Nat) : ENNReal) from Nat.cast_mul _ _,
            mul_assoc, mul_assoc]
        rw [hsumG, sum_goodDigest_pos, mul_add, e1, e2]

/-- **One attempt** (forest, then HT layers) at the in-range position of `gd`, from a cache in which the searches of
    the layers `≥ L0` on its path are fresh. -/
theorem V_attempt (cache : TopCache.Table) (skSeed : BitVec 128) (gd : GoodDigest) (c0 : RCache) (L0 : Nat)
    (hSf : ∀ l, l < D_LAYERS →
      zSign * ((1 - failMass (decodeHWotsTarget l 0)) + failMass (decodeHWotsTarget l 0) * htSf l) ≤ htSf l)
    (hfr : ∀ l, L0 ≤ l → l < D_LAYERS → ∀ q, covL l gd.pos.toNat q → c0 q = none)
    {γ : Type} (k : ((Node × Node) × List Node) → Sum Nat (List Node × List Node × List Node × List Nat) →
      OracleComp HashSpec γ) (X : ENNReal)
    (hkf : ∀ x l c, l < D_LAYERS → Sub c0 gd.pos.toNat (l + 1) c → V zSign (k x (Sum.inl l)) c ≤ X)
    (hks : ∀ x r c, V zSign (k x (Sum.inr r)) c ≤ 1) :
    V zSign (bgsSignFtsM skSeed gd >>= fun x =>
        CarryScheme.signHtLoopE cache skSeed D_LAYERS gd.pos.toNat x.1 [] [] [] [] >>= k x) c0 ≤
      zSign ^ BGS_SIGN_BLOCKS * HB L0 D_LAYERS X := by
  refine le_trans (V_bind_le zSign _ _ c0 (HB L0 D_LAYERS X) fun x hx => ?_) ?_
  · exact V_signHtLoopE_attempt cache skSeed gd.pos.toNat gd.inRange c0 L0 hSf hfr (k x.1) X
      (fun l c hl hs => hkf x.1 l c hl hs) (fun r c => hks x.1 r c) D_LAYERS _ _ _ _ _ _ x.2 le_rfl
      (by simp [htBitOffset])
      (Sub_run (onlyQueries_bgsSignFtsM skSeed gd) (fun q hq => Or.inl hq) (Sub_refl c0 _ _) x hx)
  · exact mul_le_mul' (V_of_compBlocks_le zSign one_le_zSign _ _
      (fun h => (compBlocks_bgsSignFtsM h skSeed gd).le) c0) le_rfl

/-- **One trial of the memoized loop**: the `H_msg` answer of trial `i` is fresh; the trial costs one block and then
    a rejected digest (`W j`), a skipped digest (`W j`), a fresh attempt (`zSign^F · HB 0 4 (W (j + 1))`) or a
    "danger" attempt (`zSign^F · HB 2 4 (W (j + 1))`). -/
theorem V_trial_step (cache : TopCache.Table) (skSeed : BitVec 128) (r0 : RVal) (msg : Message)
    (hSf : ∀ l, l < D_LAYERS →
      zSign * ((1 - failMass (decodeHWotsTarget l 0)) + failMass (decodeHWotsTarget l 0) * htSf l) ≤ htSf l)
    (t i j : Nat) (m : MemoPR) (c : RCache) (hinv : LoopInv r0 msg c m i j) (hi : i + (t + 1) ≤ M_FTS)
    (W : Nat → ENNReal) (hW1 : ∀ j', 1 ≤ W j') (k : Nat)
    (hW : ∀ c' m' j' k', LoopInv r0 msg c' m' (i + 1) j' →
      V zSign (CarryScheme.signTryLoopMemo cache skSeed r0 msg t (i + 1) m' k') c' ≤ W j') :
    V zSign (CarryScheme.signTryLoopMemo cache skSeed r0 msg (t + 1) i m k) c ≤
      zSign * (failMass decodeHMsg * W j + posWeight * ∑ pos ∈ Finset.range POS_LIMIT,
        ((if memoSkip m pos = true then W j else zSign ^ BGS_SIGN_BLOCKS * HB 0 D_LAYERS (W (j + 1))) +
          (if pos ∈ dangerSet c m then zSign ^ BGS_SIGN_BLOCKS * HB 2 D_LAYERS (W (j + 1)) else 0))) := by
  have hiM : i < M_FTS := by omega
  unfold CarryScheme.signTryLoopMemo
  rw [V_query, blocks_wireHMsg, pow_one, expectedValue_ro_fresh _ _ (hinv.hmsg i le_rfl hiM)]
  refine mul_le_mul' le_rfl (ev_strict_le (TopCache.halves cache) _ _ _ (fun u hd => ?_) (fun u gd hd => ?_))
  · simp only [hd]
    exact hW _ _ _ _ (loopInv_hmsg hinv hiM u)
  · simp only [hd]
    have hinv1 := loopInv_hmsg hinv hiM u
    have hposR : gd.pos.toNat < POS_LIMIT := gd.inRange
    by_cases hs : memoSkip m gd.pos.toNat = true
    · rw [if_pos hs, if_pos hs]
      exact le_trans (hW _ _ _ _ hinv1) le_self_add
    · rw [if_neg hs, if_neg hs]
      have hfreshC : ∀ l q, covL l gd.pos.toNat q →
          (c.cacheQuery (wireHMsg (rAt r0 i) msg) u) q = c q :=
        fun l q hq => QueryCache.cacheQuery_of_ne c u (covL_ne_wireHMsg hq _ _)
      have hfr2 : ∀ l, 2 ≤ l → l < D_LAYERS → ∀ q, covL l gd.pos.toNat q →
          (c.cacheQuery (wireHMsg (rAt r0 i) msg) u) q = none := by
        intro l hl2 hl4 q hq
        rw [hfreshC l q hq]
        by_contra hne
        exact hs (hinv.hskip _ hposR l hl2 hl4 q hq hne)
      have hk : ∀ L0, (∀ l, L0 ≤ l → l < D_LAYERS → ∀ q, covL l gd.pos.toNat q →
          (c.cacheQuery (wireHMsg (rAt r0 i) msg) u) q = none) →
          V zSign (do
            let (children, fts) ← bgsSignFtsM skSeed gd
            let htRes ← CarryScheme.signHtLoopE cache skSeed D_LAYERS gd.pos.toNat children [] [] [] []
            match htRes with
            | Sum.inl l =>
                if k = REJ_CAP then pure none
                else CarryScheme.signTryLoopMemo cache skSeed r0 msg t (i + 1) (memoAdd m l gd.pos.toNat) (k + 1)
            | Sum.inr res => pure (some (rAt r0 i, fts, res))) (c.cacheQuery (wireHMsg (rAt r0 i) msg) u) ≤
            zSign ^ BGS_SIGN_BLOCKS * HB L0 D_LAYERS (W (j + 1)) := by
        intro L0 hfr
        refine V_attempt cache skSeed gd _ L0 hSf hfr _ (W (j + 1)) (fun x l c' hl hsub => ?_) (fun x r c' => ?_)
        · dsimp only
          split_ifs
          · rw [V_pure]; exact hW1 _
          · exact hW _ _ _ _ (loopInv_fail hinv1 hposR hl hsub)
        · simp only [V_pure, le_refl]
      by_cases hd2 : gd.pos.toNat ∈ dangerSet c m
      · rw [if_pos hd2]
        refine le_trans (hk 2 hfr2) le_add_self
      · rw [if_neg hd2, add_zero]
        refine hk 0 fun l _ hl4 q hq => ?_
        by_cases hl2 : 2 ≤ l
        · exact hfr2 l hl2 hl4 q hq
        · rw [hfreshC l q hq]
          by_contra hne
          exact hd2 (mem_dangerSet.mpr ⟨hposR, by simpa using hs, l, by omega, q, hq, hne⟩)


end ShrincsGolfCandidate.Bgs4.CarryBudgets
