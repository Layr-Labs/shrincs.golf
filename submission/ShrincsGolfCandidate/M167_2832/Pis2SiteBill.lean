import ShrincsGolfCandidate.M167_2832.Pis2Complete

/-!
# PIS-2 (WP5): the site bill under polynomial starts (`Pis2SiteBill.lean`)

`detached_finalBadOSafe_le_PIS` is `SecProjO2.detached_finalBadOSafe_le` for the PIS planted
tables (`pisComplete F`): same constant `cMax` per first-time non-`H_msg` query.

Route (no change to any M167 file):
1. The PIS tables are the M167 tables followed by the completion `completeV F wotsRaw`, so the
   M167 factorization (`sampleFullSecrets_factor`, tower law of `revealStep` / `sampleRem`) is reused
   verbatim (`detachedWinStPIS_eq_factor`).
2. The lazy coupling `lazyFinal_couple` is replayed for any completion `g` that keeps the sites and
   every disclosed label (`GoodCompletion`); the lazy simulator itself is unchanged.
3. The potential argument is replayed with the per-query events evaluated at `g p.2`.
4. Per query, the completion matters only at a step-0 site of a non-pad leaf with an undisclosed
   start parent, charged `mS + m1 ≤ cMax` through `completeSv_uniform`; every other query has the
   M167 event and the M167 charge (`queryBadOSafe_prob_le`).
-/

namespace ShrincsGolfCandidate.M167_2832.Pis2

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Budgets (M167Sizes tableDraw extend idealProgram)
open ShrincsGolfCandidate.M167_2832.SecTransfer
open ShrincsGolfCandidate.M167_2832.SecCircuit hiding M_WOTS htSearchCap htSearchCap_le htSearchCap_M_WOTS M_WOTS_le_pow24
open ShrincsGolfCandidate.M167_2832.SecFrame
open ShrincsGolfCandidate.M167_2832.SecHonest
open ShrincsGolfCandidate.M167_2832.SecDisclosed
open ShrincsGolfCandidate.M167_2832.SecPatch
open ShrincsGolfCandidate.M167_2832.SecOverlay
open ShrincsGolfCandidate.M167_2832.SecSignSecrets
open ShrincsGolfCandidate.M167_2832.SecExtract (queriedOn)
open ShrincsGolfCandidate.M167_2832.SecDetached
open ShrincsGolfCandidate.M167_2832.SecProjO2
open ShrincsGolfCandidate.M167_2832.MaxFormClosure (cMax)
open scoped BigOperators ENNReal

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
set_option linter.constructorNameAsVariable false
set_option autoImplicit false

attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal footprint tableDraw extend
attribute [local irreducible] M_WOTS sampleVec firstSome overlaySearchAux patchAt
attribute [local irreducible] canonicalParsedSig encodeSig mkParsedSig fullOverlay

/-! ### 1. Completions that keep sites and disclosed labels -/

theorem vAgreeOn_trans {P : Label → Prop} {v₁ v₂ v₃ : CircuitVals}
    (h₁ : vAgreeOn P v₁ v₂) (h₂ : vAgreeOn P v₂ v₃) : vAgreeOn P v₁ v₃ :=
  ⟨fun s hs => (h₁.1 s hs).trans (h₂.1 s hs), fun s hs => (h₁.2 s hs).trans (h₂.2 s hs)⟩

/-- A completion keeps every site value and, whenever the signed-leaf table records targets only,
every disclosed label. -/
structure GoodCompletion (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (g : CircuitVals → CircuitVals) : Prop where
  av : ∀ v, (g v).av = v.av
  disc : ∀ (v : CircuitVals) (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits)),
    (∀ w p, sw w = some p → wotsTarget wotsRaw w = some p) → vAgreeOn (Disclosed sd sw) (g v) v

variable (F : PisFamily)

theorem goodCompletion_completeV (hskip : SkipRuleW) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) :
    GoodCompletion wotsRaw (completeV F wotsRaw) :=
  ⟨fun _ => rfl, fun v _ _ hsw => vAgreeOn_completeV F hskip wotsRaw v hsw⟩

/-! ### 2. Lazy coupling with a completion -/

theorem recordBadDet_reconstructDet_nonHMsg' {ls : LazySt} {q : Query} {y : BitVec 256}
    (hnot : q ∉ ls.seenCase2) (hnone : hMsgFrame q = none)
    (ω : FullSecrets M_FTS M_WOTS) :
    recordBadDet ω (reconstructDet ls ω.sk ω.v) q y =
      reconstructDet { ls with
        seenCase2 := q :: ls.seenCase2
        cache := ls.cache.cacheQuery q y
        checks := (ls.sd, ls.sw, q, y) :: ls.checks } ω.sk ω.v := by
  classical
  unfold recordBadDet reconstructDet
  rw [if_neg hnot]
  simp only [List.any_cons, List.filterMap_cons, badNowSafeStep, badNowStep, tag4Step]
  cases hfr : frame q with
  | some sxs =>
    rcases sxs with ⟨s, xs⟩
    dsimp only
    congr 1
    · rw [Bool.or_comm]
    · rw [Bool.or_comm]
  | none =>
    dsimp only
    by_cases h1 : queryTag q = TAG_PRF
    · simp only [eq_true h1, true_or, ↓reduceIte]
      congr 1 <;> rw [Bool.or_comm]
    · by_cases h2 : queryTag q = TAG_PRF_MSG
      · simp only [eq_false h1, eq_true h2, or_true, ↓reduceIte]
        congr 1 <;> rw [Bool.or_comm]
      · simp only [eq_false h1, eq_false h2, or_self, ↓reduceIte, hnone]
        cases hwf : wotsFrame q with
        | none => simp only [Bool.or_false, Bool.false_or, Bool.and_false]
        | some wf =>
          rcases wf with ⟨w, c, lt, rt⟩
          dsimp only
          congr 1 <;> rw [Bool.or_comm]

theorem recordBadDet_reconstructDet_hMsg' {ls : LazySt} {q : Query} {r : RVal} {m : Message}
    {y : BitVec 256} (hnot : q ∉ ls.seenCase2) (hh : hMsgFrame q = some (r, m))
    (ω : FullSecrets M_FTS M_WOTS) (hc : l3CarryOf ω.v = l3CarryOf ls.v) :
    recordBadDet ω (reconstructDet ls ω.sk ω.v) q y =
      reconstructDet { ls with seenCase2 := q :: ls.seenCase2, tag3 := (r, m, decodeHMsgTarget (l3CarryOf ls.v) y) :: ls.tag3 } ω.sk ω.v := by
  classical
  have htag : queryTag q = TAG_H_MSG := queryTag_of_hMsgFrame hh
  have hfr : frame q = none := frame_eq_none_of_queryTag_ne (by rw [htag]; decide)
  have h1 : queryTag q ≠ TAG_PRF := by rw [htag]; decide
  have h2 : queryTag q ≠ TAG_PRF_MSG := by rw [htag]; decide
  unfold recordBadDet reconstructDet
  dsimp only
  rw [if_neg hnot, hfr, if_neg h1, if_neg h2, hh, hc]

theorem lazyQuery_coupleG {D : Finset Query} {baseH : Hash} {prfMsg : Message → BitVec 256}
    {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256} {g : CircuitVals → CircuitVals}
    (hg : GoodCompletion wotsRaw g) {ls : LazySt} (hinv : LazyInv wotsRaw ls) (q : Query) :
    𝒮[sampleRem D ls.sd ls.sw ls.v >>= fun p =>
        (simulateQ shared (detachedQueryPure baseH ⟨p.1, g p.2, prfMsg, wotsRaw⟩
          (reconstructDet ls p.1 (g p.2)) q)).run ls.cache >>= fun res =>
          pure (res, p)] =
      𝒮[lazyQuery baseH wotsRaw ls q >>= fun res =>
        sampleRem D res.2.sd res.2.sw res.2.v >>= fun p =>
          pure (((res.1, reconstructDet res.2 p.1 (g p.2)), res.2.cache), p)] := by
  classical
  have hagr : ∀ p ∈ support (sampleRem D ls.sd ls.sw ls.v),
      vAgreeOn (Disclosed ls.sd ls.sw) (g p.2) ls.v := fun p hp =>
    vAgreeOn_trans (hg.disc p.2 ls.sd ls.sw hinv.hsw) (vAgreeOn_of_mem_support_sampleRem hp)
  have hall : ∀ p ∈ support (sampleRem D ls.sd ls.sw ls.v),
      allowedAns (⟨p.1, g p.2, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS)
        (reconstructDet ls p.1 (g p.2)) q = lazyAllowed wotsRaw ls q := fun p hp =>
    (allowedAns_congr_disclosed (ω₁ := ⟨p.1, g p.2, prfMsg, wotsRaw⟩) (ω₂ := ⟨0, ls.v, fun _ => 0, wotsRaw⟩)
      (st := reconstructDet ls p.1 (g p.2)) hinv.hcons rfl (hagr p hp) q).trans
      (allowedAns_reconstructDet_congr _ ls p.1 (g p.2) 0 ls.v q)
  unfold lazyQuery
  cases hla : lazyAllowed wotsRaw ls q with
  | some ans =>
    simp only [pure_bind]
    apply evalSPMF_bind_congr_support; intro p hp
    unfold detachedQueryPure
    rw [hall p hp, hla]
    simp [StateT.run_pure]
  | none =>
    cases hh : hMsgFrame q with
    | some rm =>
      rcases rm with ⟨r, m⟩
      dsimp only
      by_cases hmem : q ∈ ls.seenCase2
      · rw [if_pos hmem]; simp only [pure_bind]
        apply evalSPMF_bind_congr_support; intro p hp
        unfold detachedQueryPure
        rw [hall p hp, hla, if_pos (by simp [hh])]
        simp only [simulateQ_pure, StateT.run_pure, pure_bind]
        have : recordBadDet (⟨p.1, g p.2, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS)
            (reconstructDet ls p.1 (g p.2)) q (baseH q) = reconstructDet ls p.1 (g p.2) := by
          unfold recordBadDet; exact if_pos hmem
        rw [this]
      · rw [if_neg hmem]; simp only [pure_bind]
        apply evalSPMF_bind_congr_support; intro p hp
        unfold detachedQueryPure
        rw [hall p hp, hla, if_pos (by simp [hh])]
        simp only [simulateQ_pure, StateT.run_pure, pure_bind]
        rw [recordBadDet_reconstructDet_hMsg' hmem hh (⟨p.1, g p.2, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS)
          (l3CarryOf_congr_of_vAgreeOn (hagr p hp))]
    | none =>
      have hnotSome : ¬ (hMsgFrame q).isSome := by simp [hh]
      cases hc : ls.cache q with
      | some y =>
        have hmem : q ∈ ls.seenCase2 := by
          by_contra hnot
          have := (hinv.hcache q (by simp [hh])).mpr hnot
          rw [hc] at this; cases this
        simp only [pure_bind]
        apply evalSPMF_bind_congr_support; intro p hp
        unfold detachedQueryPure
        rw [hall p hp, hla, if_neg hnotSome]
        simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure]
        have hsh : (shared (.inr q)).run ls.cache = pure (y, ls.cache) := by
          change (HashSpec.randomOracle q).run ls.cache = _
          rw [randomOracle.run_eq, hc]
        rw [hsh]; simp only [pure_bind]
        have : recordBadDet (⟨p.1, g p.2, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS)
            (reconstructDet ls p.1 (g p.2)) q y = reconstructDet ls p.1 (g p.2) := by
          unfold recordBadDet; exact if_pos hmem
        rw [this]
      | none =>
        have hnot : q ∉ ls.seenCase2 := (hinv.hcache q (by simp [hh])).mp hc
        simp only [bind_assoc, pure_bind]
        rw [evalSPMF_bind_bind_swap]
        apply evalSPMF_bind_congr_support; intro p hp
        unfold detachedQueryPure
        rw [hall p hp, hla, if_neg hnotSome]
        simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure]
        have hsh : (shared (.inr q)).run ls.cache =
            ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => pure (y, ls.cache.cacheQuery q y) := by
          change (HashSpec.randomOracle q).run ls.cache = _
          rw [randomOracle.run_eq, hc]
        rw [hsh]; simp only [bind_assoc, pure_bind]
        apply evalSPMF_bind_congr' _; intro y
        rw [recordBadDet_reconstructDet_nonHMsg' hnot hh]

theorem hsw_updateSw4 {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256}
    {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hsw : ∀ w p, sw w = some p → wotsTarget wotsRaw w = some p)
    {pos : Fin (2 ^ H_TOTAL)} {ctrs : Fin D_LAYERS → Nat} {cws : Fin D_LAYERS → WotsDigits}
    (hwt : ∀ l : Fin D_LAYERS, wotsTarget wotsRaw (wotsLeafOfPos l pos) = some (ctrs l, cws l)) :
    ∀ w p, updateSw4 sw pos ctrs cws w = some p → wotsTarget wotsRaw w = some p := by
  intro w p hp
  by_cases hex : ∃ l : Fin D_LAYERS, w = wotsLeafOfPos l pos
  · rcases hex with ⟨l, rfl⟩
    have hl1 := updateSw4_apply_layer sw pos ctrs cws l
    have hpe := Option.some.inj (hp.symm.trans hl1)
    subst hpe; exact hwt l
  · push Not at hex
    exact hsw w p ((updateSw4_apply_of_ne sw pos ctrs cws hex).symm.trans hp)

theorem lazySignStep_coupleG {D : Finset Query} {baseH : Hash}
    {prfMsg : Message → BitVec 256} {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256}
    {g : CircuitVals → CircuitVals} (hg : GoodCompletion wotsRaw g)
    {ls : LazySt} (hinv : LazyInv wotsRaw ls) (msg : Message) :
    𝒮[sampleRem D ls.sd ls.sw ls.v >>= fun p =>
        pure ((signStepDetPure baseH ⟨p.1, g p.2, prfMsg, wotsRaw⟩
          (reconstructDet ls p.1 (g p.2)) msg, ls.cache), p)] =
      𝒮[lazySignStep D baseH prfMsg wotsRaw ls msg >>= fun res =>
        sampleRem D res.2.sd res.2.sw res.2.v >>= fun p =>
          pure (((res.1, reconstructDet res.2 p.1 (g p.2)), res.2.cache), p)] := by
  have hagr : ∀ p ∈ support (sampleRem D ls.sd ls.sw ls.v),
      vAgreeOn (Disclosed ls.sd ls.sw) (g p.2) ls.v := fun p hp =>
    vAgreeOn_trans (hg.disc p.2 ls.sd ls.sw hinv.hsw) (vAgreeOn_of_mem_support_sampleRem hp)
  have hpr1 : ∀ p ∈ support (sampleRem D ls.sd ls.sw ls.v),
      evalWithAnswerFn baseH (prSearch (⟨p.1, g p.2, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS) msg M_FTS 0) =
        evalWithAnswerFn baseH (prSearch (⟨0, ls.v, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS) msg M_FTS 0) :=
    fun p hp => (prSearch_congr (ω₁ := ⟨p.1, g p.2, prfMsg, wotsRaw⟩) (ω₂ := ⟨0, ls.v, prfMsg, wotsRaw⟩)
      (fun _ _ => rfl) rfl rfl (l3CarryOf_congr_of_vAgreeOn (hagr p hp)) msg M_FTS 0).1
  have hpr2 : ∀ p ∈ support (sampleRem D ls.sd ls.sw ls.v),
      queriedOn baseH (prSearch (⟨p.1, g p.2, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS) msg M_FTS 0) =
        queriedOn baseH (prSearch (⟨0, ls.v, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS) msg M_FTS 0) :=
    fun p hp => (prSearch_congr (ω₁ := ⟨p.1, g p.2, prfMsg, wotsRaw⟩) (ω₂ := ⟨0, ls.v, prfMsg, wotsRaw⟩)
      (fun _ _ => rfl) rfl rfl (l3CarryOf_congr_of_vAgreeOn (hagr p hp)) msg M_FTS 0).2
  have hstep : ∀ p ∈ support (sampleRem D ls.sd ls.sw ls.v),
      signStepDetPure baseH (⟨p.1, g p.2, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS)
          (reconstructDet ls p.1 (g p.2)) msg =
        let found := evalWithAnswerFn baseH (prSearch (⟨0, ls.v, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS) msg M_FTS 0)
        let htrace := queriedOn baseH (prSearch (⟨0, ls.v, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS) msg M_FTS 0)
        signFromFound (⟨p.1, g p.2, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS)
          { reconstructDet ls p.1 (g p.2) with honestH := htrace ++ (reconstructDet ls p.1 (g p.2)).honestH }
          msg found := by
    intro p hp; unfold signStepDetPure; simp only [hpr1 p hp, hpr2 p hp]
  refine (evalSPMF_bind_congr_support (sampleRem D ls.sd ls.sw ls.v) _ _ fun p hp => by
    rw [hstep p hp]).trans ?_
  unfold lazySignStep signFromFound
  simp only [plantedWots_eq_wotsTarget]
  cases hf : evalWithAnswerFn baseH (prSearch (⟨0, ls.v, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS) msg M_FTS 0) with
  | none =>
    simp only [pure_bind]; apply evalSPMF_bind_congr' _; intro p; rfl
  | some jgd =>
    rcases jgd with ⟨j, gd⟩; dsimp only
    set pos : Fin (2 ^ H_TOTAL) := htPosToFin gd.htPos with hpos
    cases h0 : wotsTarget wotsRaw (wotsLeafOfPos ⟨0, by decide⟩ pos) with
    | none => simp only [pure_bind]; apply evalSPMF_bind_congr' _; intro p; rfl
    | some p0 =>
      cases h1 : wotsTarget wotsRaw (wotsLeafOfPos ⟨1, by decide⟩ pos) with
      | none => simp only [pure_bind]; apply evalSPMF_bind_congr' _; intro p; rfl
      | some p1 =>
        cases h2 : wotsTarget wotsRaw (wotsLeafOfPos ⟨2, by decide⟩ pos) with
        | none => simp only [pure_bind]; apply evalSPMF_bind_congr' _; intro p; rfl
        | some p2 =>
          cases h3 : wotsTarget wotsRaw (wotsLeafOfPos ⟨3, by decide⟩ pos) with
          | none => simp only [pure_bind]; apply evalSPMF_bind_congr' _; intro p; rfl
          | some p3 =>
            rcases p0 with ⟨c0, cw0⟩; rcases p1 with ⟨c1, cw1⟩; rcases p2 with ⟨c2, cw2⟩; rcases p3 with ⟨c3, cw3⟩
            dsimp only
            have hwt : ∀ l : Fin D_LAYERS, wotsTarget wotsRaw (wotsLeafOfPos l pos) =
                some ((![c0, c1, c2, c3] l), (![cw0, cw1, cw2, cw3] l)) := by
              intro l; fin_cases l; exact h0; exact h1; exact h2; exact h3
            have hagree : ∀ l : Fin D_LAYERS, ∀ p, ls.sw (wotsLeafOfPos l pos) = some p →
                p = (![c0, c1, c2, c3] l, ![cw0, cw1, cw2, cw3] l) := fun l p hp =>
              Option.some.inj ((hinv.hsw _ p hp).symm.trans (hwt l))
            have hmono : ∀ u, Disclosed ls.sd ls.sw u →
                Disclosed (gd :: ls.sd) (updateSw4 ls.sw pos ![c0, c1, c2, c3] ![cw0, cw1, cw2, cw3]) u :=
              disclosed_mono (fun _ h => List.mem_cons_of_mem gd h) (fun _ _ h => updateSw4_mono_some hagree h)
            have hsw' := hsw_updateSw4 hinv.hsw (ctrs := ![c0, c1, c2, c3]) (cws := ![cw0, cw1, cw2, cw3]) hwt
            rw [← evalSPMF_bind_left (reveal_sampleRem_law D hmono ls.v)]
            simp only [bind_assoc, pure_bind]
            apply evalSPMF_bind_congr' _; intro v1
            apply evalSPMF_bind_congr_support; intro p hp
            have hv := vAgreeOn_trans (hg.disc p.2 _ _ hsw') (vAgreeOn_of_mem_support_sampleRem hp)
            have hsig : canonicalParsedSig (g p.2) gd ![cw0, cw1, cw2, cw3]
                (rAt (rOfAns (prfMsg msg)) j) ![c0, c1, c2, c3] =
              canonicalParsedSig v1 gd ![cw0, cw1, cw2, cw3]
                (rAt (rOfAns (prfMsg msg)) j) ![c0, c1, c2, c3] :=
              canonicalParsedSig_congr_disclosed gd _ _ _ List.mem_cons_self
                (fun l => updateSw4_apply_layer ls.sw pos _ _ l) hv
            rw [hsig]; rfl

theorem lazyRunHash_coupleG {α : Type} {D : Finset Query} {baseH : Hash}
    {prfMsg : Message → BitVec 256} {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256}
    {g : CircuitVals → CircuitVals} (hg : GoodCompletion wotsRaw g)
    (prog : OracleComp HashSpec α) :
    ∀ ls, LazyInv wotsRaw ls →
      𝒮[sampleRem D ls.sd ls.sw ls.v >>= fun p =>
          (simulateQ shared (detachedRunHashPure baseH ⟨p.1, g p.2, prfMsg, wotsRaw⟩ prog
            (reconstructDet ls p.1 (g p.2)))).run ls.cache >>= fun res => pure (res, p)] =
      𝒮[lazyRunHash baseH wotsRaw prog ls >>= fun res =>
          sampleRem D res.2.sd res.2.sw res.2.v >>= fun p =>
            pure (((res.1, reconstructDet res.2 p.1 (g p.2)), res.2.cache), p)] := by
  induction prog using OracleComp.inductionOn with
  | pure a =>
    intro ls _; simp [detachedRunHashPure, lazyRunHash, StateT.run_pure]
  | query_bind q k ih =>
    intro ls hinv
    simp only [detachedRunHashPure_query_bind, lazyRunHash_query_bind, simulateQ_bind, StateT.run_bind, bind_assoc]
    have hq := evalSPMF_bind_left (lazyQuery_coupleG (D := D) (baseH := baseH) (prfMsg := prfMsg) hg hinv q)
      (fun x => (simulateQ shared (detachedRunHashPure baseH ⟨x.2.1, g x.2.2, prfMsg, wotsRaw⟩
        (k x.1.1.1) x.1.1.2)).run x.1.2 >>= fun res => pure (res, x.2))
    simp only [bind_assoc, pure_bind] at hq
    rw [hq]
    apply evalSPMF_bind_congr_support; intro u hu
    exact ih u.1 u.2 (lazyQuery_preserves_inv hinv q hu).1

theorem lazyInteract_coupleG {α : Type} {D : Finset Query} {baseH : Hash}
    {prfMsg : Message → BitVec 256} {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256}
    {g : CircuitVals → CircuitVals} (hg : GoodCompletion wotsRaw g)
    (prog : OracleComp (World + SigningSpec M167Sizes) α) :
    ∀ rem srem ls, LazyInv wotsRaw ls →
      𝒮[sampleRem D ls.sd ls.sw ls.v >>= fun p =>
          (simulateQ shared (detachedInteractPure baseH ⟨p.1, g p.2, prfMsg, wotsRaw⟩ prog rem srem
            (reconstructDet ls p.1 (g p.2)))).run ls.cache >>= fun res => pure (res, p)] =
      𝒮[lazyInteract D baseH prfMsg wotsRaw prog rem srem ls >>= fun res =>
          sampleRem D res.2.sd res.2.sw res.2.v >>= fun p =>
            pure (((res.1, reconstructDet res.2 p.1 (g p.2)), res.2.cache), p)] := by
  induction prog using OracleComp.inductionOn with
  | pure a =>
    intro rem srem ls _; simp [detachedInteractPure, lazyInteract, StateT.run_pure]
  | query_bind q k ih =>
    intro rem srem ls hinv
    cases q with
    | inl qW =>
      cases qW with
      | inl coin =>
        change 𝒮[sampleRem D ls.sd ls.sw ls.v >>= fun p =>
            (query (spec := unifSpec) coin : ProbComp _) >>= fun x =>
            (simulateQ shared (detachedInteractPure baseH ⟨p.1, g p.2, prfMsg, wotsRaw⟩ (k x) rem srem
              (reconstructDet ls p.1 (g p.2)))).run ls.cache >>= fun res => pure (res, p)] =
          𝒮[(query (spec := unifSpec) coin : ProbComp _) >>= fun x =>
            lazyInteract D baseH prfMsg wotsRaw (k x) rem srem ls >>= fun res =>
            sampleRem D res.2.sd res.2.sw res.2.v >>= fun p =>
              pure (((res.1, reconstructDet res.2 p.1 (g p.2)), res.2.cache), p)]
        rw [evalSPMF_bind_bind_swap]
        apply evalSPMF_bind_congr' _; intro x
        exact ih x rem srem ls hinv
      | inr hq =>
        by_cases h0 : rem = 0
        · simp [detachedInteractPure, lazyInteract, h0, StateT.run_pure]
        · simp only [detachedInteractPure_hq, lazyInteract_hq, if_neg h0, simulateQ_bind, StateT.run_bind, bind_assoc]
          have hqc := evalSPMF_bind_left (lazyQuery_coupleG (D := D) (baseH := baseH) (prfMsg := prfMsg) hg hinv hq)
            (fun x => (simulateQ shared (detachedInteractPure baseH ⟨x.2.1, g x.2.2, prfMsg, wotsRaw⟩
              (k x.1.1.1) (rem - 1) srem x.1.1.2)).run x.1.2 >>= fun res => pure (res, x.2))
          simp only [bind_assoc, pure_bind] at hqc
          rw [hqc]
          apply evalSPMF_bind_congr_support; intro u hu
          exact ih u.1 (rem - 1) srem u.2 (lazyQuery_preserves_inv hinv hq hu).1
    | inr msg =>
      by_cases h0 : rem = 0 ∨ srem = 0
      · simp [detachedInteractPure, lazyInteract, h0, StateT.run_pure]
      · simp only [detachedInteractPure_msg, lazyInteract_msg, if_neg h0, bind_assoc]
        have hsc := evalSPMF_bind_left (lazySignStep_coupleG (D := D) (baseH := baseH) (prfMsg := prfMsg) hg hinv msg)
          (fun x => (simulateQ shared (detachedInteractPure baseH ⟨x.2.1, g x.2.2, prfMsg, wotsRaw⟩
            (k x.1.1.1) (rem - 1) (srem - 1) x.1.1.2)).run x.1.2 >>= fun res => pure (res, x.2))
        simp only [bind_assoc, pure_bind] at hsc
        rw [hsc]
        apply evalSPMF_bind_congr_support; intro u hu
        exact ih u.1 (rem - 1) (srem - 1) u.2 (lazySignStep_preserves_inv hinv msg hu).1

theorem lazyInteract_inv {α : Type} {D : Finset Query} {baseH : Hash}
    {prfMsg : Message → BitVec 256} {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256}
    (prog : OracleComp (World + SigningSpec M167Sizes) α) (rem srem : Nat) (ls : LazySt)
    (hi : LazyInv wotsRaw ls) (r : Option (α × Nat) × LazySt)
    (hr : r ∈ support (lazyInteract D baseH prfMsg wotsRaw prog rem srem ls)) : LazyInv wotsRaw r.2 :=
  (lazyInteract_mono_inv D baseH prfMsg wotsRaw prog rem srem ls hi r hr).1

theorem lazyFinal_coupleG (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    {g : CircuitVals → CircuitVals} (hg : GoodCompletion wotsRaw g)
    (Q : Nat) (adv : Adversary M167Sizes) (v0 : CircuitVals) :
    𝒮[sampleRem D [] (fun _ => none) v0 >>= fun p =>
        (simulateQ shared (detachedFinalPure baseH ⟨p.1, g p.2, prfMsg, wotsRaw⟩ Q adv)).run' ∅] =
      𝒮[lazyFinal D baseH prfMsg wotsRaw Q adv v0 >>= fun ls =>
        sampleRem D ls.sd ls.sw ls.v >>= fun p =>
          pure (reconstructDet ls p.1 (g p.2))] := by
  have hpk : ∀ p ∈ support (sampleRem D [] (fun _ => none) v0),
      (g p.2).av topRootSite = v0.av topRootSite := fun p hp => by
    rw [hg.av]
    exact (vAgreeOn_of_mem_support_sampleRem hp).2 topRootSite (disclosed_topRootSite [] (fun _ => none))
  have h1 : 𝒮[sampleRem D [] (fun _ => none) v0 >>= fun p =>
      (simulateQ shared (detachedFinalPure baseH ⟨p.1, g p.2, prfMsg, wotsRaw⟩ Q adv)).run' ∅] =
    𝒮[sampleRem D [] (fun _ => none) v0 >>= fun p =>
      let pk := pkRootOf (v0.av topRootSite)
      (simulateQ shared (detachedInteractPure baseH ⟨p.1, g p.2, prfMsg, wotsRaw⟩ (adv pk) Q (min Q LIFETIME)
        (reconstructDet (initLazySt v0) p.1 (g p.2)))).run ∅ >>= fun u =>
        match u.1.1 with
        | some (some forgery, remAfter) =>
            if u.1.2.log.Contains forgery.message forgery.signature then pure u.1.2
            else
              (simulateQ shared (detachedRunHashPure baseH ⟨p.1, g p.2, prfMsg, wotsRaw⟩
                (cut (fun _ => 1) (idealProgram .verify (forgery.message, pk, forgery.signature)) remAfter) u.1.2)).run u.2 >>=
              fun u2 => pure u2.1.2
        | _ => pure u.1.2] := by
    apply evalSPMF_bind_congr_support; intro p hp
    unfold detachedFinalPure
    rw [hpk p hp, StateT.run'_eq, simulateQ_bind, StateT.run_bind, map_bind]
    apply evalSPMF_bind_congr' _; intro u
    rcases u with ⟨⟨_ | ⟨_ | forgery, remAfter⟩, st1⟩, c1⟩
    · simp [StateT.run_pure]
    · simp [StateT.run_pure]
    · dsimp only
      split_ifs
      · simp [StateT.run_pure]
      · rw [simulateQ_bind, StateT.run_bind, map_bind]
        apply evalSPMF_bind_congr' _; intro u2
        simp [StateT.run_pure]
  rw [h1]
  have hint := evalSPMF_bind_left (lazyInteract_coupleG (D := D) (baseH := baseH)
    (prfMsg := prfMsg) hg (adv (pkRootOf (v0.av topRootSite))) Q (min Q LIFETIME) (initLazySt v0) (lazyInv_init wotsRaw v0))
    (fun x => match x.1.1.1 with
      | some (some forgery, remAfter) =>
          if x.1.1.2.log.Contains forgery.message forgery.signature then pure x.1.1.2
          else
            (simulateQ shared (detachedRunHashPure baseH ⟨x.2.1, g x.2.2, prfMsg, wotsRaw⟩
              (cut (fun _ => 1) (idealProgram .verify (forgery.message, pkRootOf (v0.av topRootSite), forgery.signature)) remAfter)
              x.1.1.2)).run x.1.2 >>= fun u2 => pure u2.1.2
      | _ => pure x.1.1.2)
  simp only [bind_assoc, pure_bind, initLazySt] at hint
  simp only [initLazySt] at hint ⊢
  rw [hint]
  unfold lazyFinal
  simp only [bind_assoc, pure_bind]
  apply evalSPMF_bind_congr_support; intro u hu
  have hinv1 : LazyInv wotsRaw u.2 := lazyInteract_inv _ _ _ _ (lazyInv_init wotsRaw v0) u hu
  rcases u with ⟨_ | ⟨_ | forgery, remAfter⟩, ls1⟩
  · rfl
  · rfl
  · dsimp only
    by_cases hc : ls1.log.Contains forgery.message forgery.signature
    · rw [if_pos hc]; simp only [pure_bind]
      apply evalSPMF_bind_congr' _; intro x
      rw [if_pos (show (reconstructDet ls1 x.1 (g x.2)).log.Contains forgery.message forgery.signature from hc)]
    · rw [if_neg hc]
      have hr := evalSPMF_bind_left (lazyRunHash_coupleG (D := D) (baseH := baseH) (prfMsg := prfMsg) hg
        (cut (fun _ => 1) (idealProgram .verify (forgery.message, pkRootOf (v0.av topRootSite), forgery.signature)) remAfter)
        ls1 hinv1) (fun x => pure x.1.1.2)
      simp only [bind_assoc, pure_bind] at hr ⊢
      refine Eq.trans ?_ hr
      apply evalSPMF_bind_congr' _; intro x
      rw [if_neg (show ¬ (reconstructDet ls1 x.1 (g x.2)).log.Contains forgery.message forgery.signature from hc)]

end ShrincsGolfCandidate.M167_2832.Pis2
