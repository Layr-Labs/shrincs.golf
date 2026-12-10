import ShrincsGolfCandidate.M167_2832.SecProjO2Couple

/-!
# `M167_2832` Non-`H_msg` Potential Supermartingale & Main Bound (`SecProjO2Main.lean`)

Zero dependency on `Bgs4.Scheme`. Proves **`detached_finalBadOSafe_le`**:
`Pr[fun st => finalBadOSafe st = true | detachedWinSt Q adv] ≤ cMax * E[otherCountO | detachedWinSt Q adv]`.
-/

namespace ShrincsGolfCandidate.M167_2832.SecProjO2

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
open ShrincsGolfCandidate.M167_2832.SecDetached
open ShrincsGolfCandidate.M167_2832.MaxFormClosure (cMax)
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel (fr fr_add fr_le_fr)
open scoped BigOperators ENNReal

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
set_option linter.constructorNameAsVariable false

attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal footprint tableDraw extend
attribute [local irreducible] M_WOTS sampleVec firstSome overlaySearchAux patchAt
attribute [local irreducible] plantedSig canonicalParsedSig encodeSig mkParsedSig fullOverlay
attribute [local irreducible] decodeHWots0 decodeHWotsTarget decodeHWotsCarry

/-! ### 1. Potential `pot` and expectation helpers -/

/-- `RepeatCore` parameters of site `s`: `siteExtra s` middle calls, target all answers with the node value of `s`,
honest chain `callAns v s`, charge `mA / (siteExtra s + 1)` per call. -/
noncomputable def repParams (v : CircuitVals) (s : Site) : RepeatCore.Params (BitVec 256) :=
  RepeatCore.params256 (siteExtra s) (Finset.univ.filter fun z => siteRed s z = siteRed s (v.av s))
    (fun r => callAns v s (siteExtra s - 1 - r)) (mA / ((siteExtra s + 1 : Nat) : ℝ≥0∞))

/-- Answers of the Case-2 first calls at `s`. -/
def firstSet (s : Site) (checks : List Check) : Finset (BitVec 256) :=
  ((repFirstOf checks).filterMap fun p => if p.1 = s then some p.2 else none).toFinset

/-- Potential of the repeated sites: one `RepeatCore.Params.Phi` per site. -/
noncomputable def repPot (v : CircuitVals) (checks : List Check) : ℝ≥0∞ :=
  ∑' s : Site, (repParams v s).Phi (firstSet s checks) (midOf v (repMidOf checks) s)

noncomputable def staticPot (D : Finset Query) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (ls : LazySt) : ℝ≥0∞ :=
  (ls.checks.map fun ch =>
    Pr[fun p : SecretKey × CircuitVals => queryBadOSafe wotsRaw ch.1 ch.2.1 ch.2.2.1 ch.2.2.2 p.1 p.2 |
      sampleRem D ls.sd ls.sw ls.v]).sum

/-- Static events of the checks, plus the mean repeat potential over the hidden secrets. -/
noncomputable def pot (D : Finset Query) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (ls : LazySt) : ℝ≥0∞ :=
  staticPot D wotsRaw ls +
    expectedValue (sampleRem D ls.sd ls.sw ls.v) (fun p => repPot p.2 ls.checks)

theorem expectedValue_bind_eq {α β : Type} (m : ProbComp α) (k : α → ProbComp β) (f : β → ℝ≥0∞) :
    expectedValue (m >>= k) f = expectedValue m (fun a => expectedValue (k a) f) := by
  unfold expectedValue
  simp_rw [probOutput_bind_eq_tsum, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun b => by ring

theorem expectedValue_of_evalSPMF_eq {α : Type} {m₁ m₂ : ProbComp α} (h : 𝒮[m₁] = 𝒮[m₂])
    (f : α → ℝ≥0∞) : expectedValue m₁ f = expectedValue m₂ f := by
  unfold expectedValue
  refine tsum_congr fun x => ?_
  have ho : Pr[= x | m₁] = Pr[= x | m₂] := by
    rw [← probOutput_evalSPMF, h, probOutput_evalSPMF]
  rw [ho]

theorem expectedValue_pure_eq {α : Type} (a : α) (f : α → ℝ≥0∞) :
    expectedValue (pure a : ProbComp α) f = f a := by
  unfold expectedValue
  rw [tsum_eq_single a (fun b hb => by simp [hb])]
  simp

theorem expectedValue_const_eq {α : Type} (m : ProbComp α) (hm : Pr[⊥ | m] = 0) (c : ℝ≥0∞) :
    expectedValue m (fun _ => c) = c := by
  unfold expectedValue
  rw [ENNReal.tsum_mul_right, tsum_probOutput_eq_sub, hm, tsub_zero, one_mul]

theorem expectedValue_const_mul' {α : Type} (m : ProbComp α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    expectedValue m (fun x => c * f x) = c * expectedValue m f := by
  unfold expectedValue; rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun x => by ring

theorem expectedValue_mono_support {α : Type} (m : ProbComp α) {f g : α → ℝ≥0∞}
    (h : ∀ x ∈ support m, f x ≤ g x) : expectedValue m f ≤ expectedValue m g := by
  unfold expectedValue
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ support m
  · exact mul_le_mul' le_rfl (h x hx)
  · have h0 : Pr[= x | m] = 0 := (probOutput_eq_zero_iff m x).mpr hx
    rw [h0, zero_mul, zero_mul]

theorem expectedValue_list_sum {α β : Type} (m : ProbComp α) (L : List β) (f : β → α → ℝ≥0∞) :
    expectedValue m (fun a => (L.map (fun b => f b a)).sum) =
      (L.map (fun b => expectedValue m (fun a => f b a))).sum := by
  induction L with
  | nil => simp [expectedValue]
  | cons b rest ih => simp only [List.map_cons, List.sum_cons]; rw [expectedValue_add, ih]

/-! #### The repeat potential -/

theorem mem_firstSet {s : Site} {checks : List Check} {y : BitVec 256} :
    y ∈ firstSet s checks ↔ (s, y) ∈ repFirstOf checks := by
  unfold firstSet
  rw [List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨⟨t, z⟩, hm, h⟩
    dsimp only at h
    split_ifs at h with ht
    · cases h; subst ht; exact hm
  · exact fun h => ⟨(s, y), h, if_pos rfl⟩

theorem repPot_nil (v : CircuitVals) : repPot v [] = 0 := by
  classical
  unfold repPot
  refine ENNReal.tsum_eq_zero.mpr fun s => ?_
  have h1 : firstSet s [] = ∅ := rfl
  have h2 : (repParams v s).keys (midOf v (repMidOf []) s) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr ?_
    rintro ⟨r, x⟩ - ⟨hp, hne⟩
    apply hp
    have hne' : x ≠ callAns v s (siteExtra s - 1 - r) := hne
    unfold midOf
    rw [if_neg hne']
    split_ifs <;> rfl
  simp [RepeatCore.Params.Phi, RepeatCore.Params.mainPot, RepeatCore.Params.ledger, h1, h2]

theorem one_le_repPot_of_repWin {v : CircuitVals} {checks : List Check} {s : Site}
    (h : RepWin v (repFirstOf checks) (repMidOf checks) s) : 1 ≤ repPot v checks := by
  classical
  obtain ⟨y, hy, z, he, hz⟩ := h
  refine le_trans (RepeatCore.Params.one_le_Phi_of_won ?_)
    (ENNReal.le_tsum (f := fun s => (repParams v s).Phi (firstSet s checks) (midOf v (repMidOf checks) s)) s)
  exact ⟨y, mem_firstSet.mpr hy, z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, he⟩

private theorem fr_two_pow_eq (j : Nat) : fr 1 (2 ^ j) = ((1 / 2 ^ j : NNReal) : ℝ≥0∞) := by
  unfold fr
  rw [Nat.cast_one, one_div, one_div, RepeatCore.cast_two_pow_inv]

private theorem mA_le_inv2_121 : mA ≤ ((1 / 2 ^ 121 : NNReal) : ℝ≥0∞) := by
  have h : mA ≤ fr 1 (2 ^ 121) := by
    unfold mA
    rw [fr_add (by norm_num [HI_M]) (by positivity)]
    exact fr_le_fr (by norm_num [HI_M]) (by positivity) (by norm_num [HI_M])
  exact h.trans (fr_two_pow_eq 121).le

private theorem card256_cast : (Fintype.card (BitVec 256) : ℝ≥0∞) = 2 ^ 256 := by
  rw [RepeatCore.cast_card256, ENNReal.coe_pow]; rfl

theorem repParams_ok (v : CircuitVals) (s : Site) : (repParams v s).Ok := by
  classical
  unfold repParams
  have hne : ((siteExtra s + 1 : Nat) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hmul : ((siteExtra s + 1 : Nat) : ℝ≥0∞) * (mA / ((siteExtra s + 1 : Nat) : ℝ≥0∞)) = mA :=
    ENNReal.mul_div_cancel hne (ENNReal.natCast_ne_top _)
  refine RepeatCore.params256_ok ?_ ?_ ?_
  · have := siteExtra_le s; unfold REP_MAX at this; omega
  · rw [hmul]
    have h := (probEvent_siteRed_le s (siteRed s (v.av s))).trans (siteRedBound_le_mA s)
    rw [probEvent_uniformSample, card256_cast, ENNReal.div_le_iff (by positivity) (by finiteness)] at h
    convert h
  · rw [hmul]; exact mA_le_inv2_121

theorem repParams_charge_le (v : CircuitVals) {s : Site} (h0 : siteExtra s ≠ 0) :
    (repParams v s).charge ≤ mRep := by
  refine (RepeatCore.params256_charge_le _ _ _ _).trans ?_
  unfold mRep
  refine add_le_add (ENNReal.div_le_div_left ?_ _) (fr_two_pow_eq 184).ge
  exact_mod_cast Nat.succ_le_succ (Nat.one_le_iff_ne_zero.mpr h0)

/-- If one fresh answer changes only the term of site `s`, by at most `c` on average, so does the sum. -/
private theorem avg_tsum_le (f : BitVec 256 → Site → ℝ≥0∞) (g : Site → ℝ≥0∞) (s : Site) (c : ℝ≥0∞)
    (hne : ∀ y t, t ≠ s → f y t = g t)
    (hs : expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun y => f y s) ≤ g s + c) :
    expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun y => ∑' t, f y t) ≤ (∑' t, g t) + c := by
  classical
  have hswap : expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun y => ∑' t, f y t) =
      ∑' t, expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun y => f y t) := by
    unfold expectedValue
    simp_rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_comm
  rw [hswap, ← tsum_ite_eq s (fun _ => c), ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun t => ?_
  by_cases ht : t = s
  · subst ht; rw [if_pos rfl]; exact hs
  · rw [if_neg ht, add_zero]
    simp_rw [hne _ t ht]
    exact (expectedValue_const_eq _ (probFailure_uniformSample (BitVec 256)) _).le

/-- **Drift of the repeat potential**, for every fixed choice of the secrets. -/
theorem repPot_step_le (v : CircuitVals) (checks : List Check) (sd : List GoodDigest)
    (sw : WotsLeaf → Option (Nat × WotsDigits)) (q : Query) (hfresh : ∀ ch ∈ checks, ch.2.2.1 ≠ q) :
    expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun y => repPot v ((sd, sw, q, y) :: checks)) ≤
      repPot v checks + repCost q := by
  classical
  have hconst : (∀ y, repFirstStep (sd, sw, q, y) = none) → (∀ y, repMidStep (sd, sw, q, y) = none) →
      expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun y => repPot v ((sd, sw, q, y) :: checks)) =
        repPot v checks := fun h1 h2 => by
    have : ∀ y, repPot v ((sd, sw, q, y) :: checks) = repPot v checks := fun y => by
      unfold repPot firstSet repFirstOf repMidOf
      rw [List.filterMap_cons_none (h1 y), List.filterMap_cons_none (h2 y)]
    simp_rw [this]
    exact expectedValue_const_eq _ (probFailure_uniformSample (BitVec 256)) _
  unfold repCost
  cases hfr : frame q with
  | some sxs =>
    rcases sxs with ⟨s, xs⟩
    have h2 : ∀ y, repMidStep (sd, sw, q, y) = none := fun y => by simp [repMidStep, hfr]
    dsimp only
    by_cases h0 : siteExtra s = 0
    · rw [if_pos h0, add_zero]
      exact (hconst (fun y => by simp [repFirstStep, hfr, h0]) h2).le
    · rw [if_neg h0]
      have h1 : ∀ y, repFirstOf ((sd, sw, q, y) :: checks) = (s, y) :: repFirstOf checks := fun y =>
        List.filterMap_cons_some (by simp [repFirstStep, hfr, h0])
      have h2' : ∀ y, repMidOf ((sd, sw, q, y) :: checks) = repMidOf checks := fun y =>
        List.filterMap_cons_none (h2 y)
      unfold repPot
      refine avg_tsum_le _ _ s mRep (fun y t ht => ?_) ?_
      · have : firstSet t ((sd, sw, q, y) :: checks) = firstSet t checks := by
          ext z; simp [mem_firstSet, h1, ht]
        rw [this, h2']
      · have hs : ∀ y, firstSet s ((sd, sw, q, y) :: checks) = insert y (firstSet s checks) := fun y => by
          ext z; simp [mem_firstSet, h1]
        simp_rw [hs, h2']
        rw [RepeatCore.expectedValue_uniform]
        exact (RepeatCore.Params.Phi_first (repParams_ok v s) _ _).trans
          (add_le_add le_rfl (repParams_charge_le v h0))
  | none =>
    have h1 : ∀ y, repFirstStep (sd, sw, q, y) = none := fun y => by simp [repFirstStep, hfr]
    dsimp only
    cases hrf : repFrame q with
    | none =>
      dsimp only
      rw [add_zero]
      exact (hconst h1 (fun y => by simp [repMidStep, hfr, hrf])).le
    | some sx =>
      rcases sx with ⟨s, i, x⟩
      dsimp only
      obtain ⟨hq, hi⟩ := siteRepQuery_of_repFrame hrf
      have h1' : ∀ t y, firstSet t ((sd, sw, q, y) :: checks) = firstSet t checks := fun t y => by
        unfold firstSet repFirstOf; rw [List.filterMap_cons_none (h1 y)]
      have h2 : ∀ y, repMidOf ((sd, sw, q, y) :: checks) = (s, i, x, y) :: repMidOf checks := fun y =>
        List.filterMap_cons_some (by simp [repMidStep, hfr, hrf])
      unfold repPot
      refine avg_tsum_le _ _ s mRep (fun y t ht => ?_) ?_
      · have : midOf v ((s, i, x, y) :: repMidOf checks) t = midOf v (repMidOf checks) t := by
          funext r z; unfold midOf; rw [repLookup_cons_ne ht]
        rw [h1', h2, this]
      · simp_rw [h1', h2]
        by_cases hx : x = callAns v s i
        · have : ∀ y, midOf v ((s, i, x, y) :: repMidOf checks) s = midOf v (repMidOf checks) s := fun y => by
            funext r z; unfold midOf
            split_ifs with hr hz
            · rfl
            · rw [repLookup_cons_self, if_neg]
              rintro ⟨he, rfl⟩; exact hz (he ▸ hx)
            · rfl
          simp_rw [this]
          rw [expectedValue_const_eq _ (probFailure_uniformSample (BitVec 256))]
          exact le_self_add
        · have hr : siteExtra s - 1 - i < siteExtra s := by omega
          have hri : siteExtra s - 1 - (siteExtra s - 1 - i) = i := by omega
          have hnone : midOf v (repMidOf checks) s (siteExtra s - 1 - i) x = none := by
            unfold midOf
            rw [if_pos hr, hri, if_neg hx]
            exact repLookup_repMidOf_eq_none fun ch hch he => hfresh ch hch (he.trans hq.symm)
          have hupd : ∀ y, midOf v ((s, i, x, y) :: repMidOf checks) s =
              RepeatCore.upd (midOf v (repMidOf checks) s) (siteExtra s - 1 - i) x y := fun y => by
            funext r z
            unfold RepeatCore.upd
            by_cases hrr : r = siteExtra s - 1 - i
            · subst hrr
              rw [Function.update_self]
              by_cases hz : z = x
              · subst hz
                rw [Function.update_self]; unfold midOf
                rw [if_pos hr, hri, if_neg hx, repLookup_cons_self, if_pos ⟨rfl, rfl⟩]
              · rw [Function.update_of_ne hz]; unfold midOf
                have hl : repLookup ((s, i, x, y) :: repMidOf checks) s (siteExtra s - 1 - (siteExtra s - 1 - i)) z =
                    repLookup (repMidOf checks) s (siteExtra s - 1 - (siteExtra s - 1 - i)) z := by
                  rw [repLookup_cons_self, if_neg fun h => hz h.2.symm]
                rw [hl]
            · rw [Function.update_of_ne hrr]; unfold midOf
              by_cases hr' : r < siteExtra s
              · have hl : repLookup ((s, i, x, y) :: repMidOf checks) s (siteExtra s - 1 - r) z =
                    repLookup (repMidOf checks) s (siteExtra s - 1 - r) z := by
                  rw [repLookup_cons_self, if_neg fun h => hrr (by have := h.1; omega)]
                rw [hl]
              · rw [if_neg hr', if_neg hr']
          simp_rw [hupd]
          rw [RepeatCore.expectedValue_uniform]
          exact (RepeatCore.Params.Phi_mid (repParams_ok v s) _ _ hr hnone).trans
            (add_le_add le_rfl (repParams_charge_le v (by omega)))

theorem expectedValue_swap {α β : Type} (m : ProbComp α) (n : ProbComp β) (f : α → β → ℝ≥0∞) :
    expectedValue m (fun a => expectedValue n (f a)) = expectedValue n (fun b => expectedValue m (fun a => f a b)) := by
  unfold expectedValue
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => by ring

theorem lazyRunHash_pure {α : Type} (baseH : Hash) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (a : α) (ls : LazySt) : lazyRunHash baseH wotsRaw (pure a) ls = pure (a, ls) := rfl

theorem lazyInteract_pure {α : Type} (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (a : α) (rem srem : Nat) (ls : LazySt) :
    lazyInteract D baseH prfMsg wotsRaw (pure a) rem srem ls = pure (some (a, rem), ls) := rfl

theorem lazyInteract_coin {α : Type} (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (coin : unifSpec.Domain) (k : (World + SigningSpec M167Sizes).Range (.inl (.inl coin)) →
      OracleComp (World + SigningSpec M167Sizes) α) (rem srem : Nat) (ls : LazySt) :
    lazyInteract D baseH prfMsg wotsRaw
      ((liftM (OracleSpec.query (spec := World + SigningSpec M167Sizes) (.inl (.inl coin)))) >>= k) rem srem ls =
      (query (spec := unifSpec) coin : ProbComp _) >>= fun x => lazyInteract D baseH prfMsg wotsRaw (k x) rem srem ls :=
  rfl

theorem probFailure_lazyQuery (baseH : Hash) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (ls : LazySt) (q : Query) : Pr[⊥ | lazyQuery baseH wotsRaw ls q] = 0 := by
  classical
  unfold lazyQuery
  repeat' split
  all_goals simp

theorem probFailure_lazySignStep (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (ls : LazySt) (msg : Message) : Pr[⊥ | lazySignStep D baseH prfMsg wotsRaw ls msg] = 0 := by
  unfold lazySignStep; dsimp only; repeat' split; all_goals simp

theorem probFailure_lazyRunHash {α : Type} (baseH : Hash) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (p : OracleComp HashSpec α) : ∀ ls, Pr[⊥ | lazyRunHash baseH wotsRaw p ls] = 0 := by
  induction p using OracleComp.inductionOn with
  | pure a => intro ls; rw [lazyRunHash_pure]; simp
  | query_bind q k ih => intro ls; rw [lazyRunHash_query_bind]; simp [ih]

theorem probFailure_lazyInteract {α : Type} (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (p : OracleComp (World + SigningSpec M167Sizes) α) :
    ∀ rem srem ls, Pr[⊥ | lazyInteract D baseH prfMsg wotsRaw p rem srem ls] = 0 := by
  induction p using OracleComp.inductionOn with
  | pure a => intro rem srem ls; rw [lazyInteract_pure]; simp
  | query_bind q k ih =>
    intro rem srem ls
    rcases q with (coin | hq) | msg
    · rw [lazyInteract_coin]; simp [ih]
    · rw [lazyInteract_hq]; split_ifs <;> simp [probFailure_lazyQuery, ih]
    · rw [lazyInteract_msg]; split_ifs <;> simp [probFailure_lazySignStep, ih]

theorem lazyRunHash_mono_inv {α : Type} (baseH : Hash) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (p : OracleComp HashSpec α) :
    ∀ ls, LazyInv wotsRaw ls → ∀ x ∈ support (lazyRunHash baseH wotsRaw p ls),
      LazyInv wotsRaw x.2 ∧ ls.checks.length ≤ x.2.checks.length := by
  induction p using OracleComp.inductionOn with
  | pure a => intro ls hi x hx; rw [lazyRunHash_pure, support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hi, le_rfl⟩
  | query_bind q k ih =>
    intro ls hi x hx
    rw [lazyRunHash_query_bind, mem_support_bind_iff] at hx
    rcases hx with ⟨v, hv, hxv⟩
    have hq := lazyQuery_preserves_inv hi q hv
    have h2 := ih v.1 v.2 hq.1 x hxv
    exact ⟨h2.1, hq.2.trans h2.2⟩

theorem lazyInteract_mono_inv {α : Type} (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (p : OracleComp (World + SigningSpec M167Sizes) α) :
    ∀ rem srem ls, LazyInv wotsRaw ls → ∀ x ∈ support (lazyInteract D baseH prfMsg wotsRaw p rem srem ls),
      LazyInv wotsRaw x.2 ∧ ls.checks.length ≤ x.2.checks.length := by
  induction p using OracleComp.inductionOn with
  | pure a => intro rem srem ls hi x hx; rw [lazyInteract_pure, support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hi, le_rfl⟩
  | query_bind q k ih =>
    intro rem srem ls hi x hx
    rcases q with (coin | hq) | msg
    · rw [lazyInteract_coin, mem_support_bind_iff] at hx; rcases hx with ⟨v, _, hxv⟩; exact ih v rem srem ls hi x hxv
    · rw [lazyInteract_hq] at hx
      split_ifs at hx
      · rw [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hi, le_rfl⟩
      · rw [mem_support_bind_iff] at hx; rcases hx with ⟨v, hv, hxv⟩
        have hq' := lazyQuery_preserves_inv hi hq hv
        have h2 := ih v.1 (rem - 1) srem v.2 hq'.1 x hxv
        exact ⟨h2.1, hq'.2.trans h2.2⟩
    · rw [lazyInteract_msg] at hx
      split_ifs at hx
      · rw [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hi, le_rfl⟩
      · rw [mem_support_bind_iff] at hx; rcases hx with ⟨v, hv, hxv⟩
        have hs' := lazySignStep_preserves_inv hi msg hv
        have h2 := ih v.1 (rem - 1) (srem - 1) v.2 hs'.1 x hxv
        exact ⟨h2.1, (le_of_eq hs'.2.symm).trans h2.2⟩

/-! ### 2. Supermartingale induction on `pot` and `detached_finalBadOSafe_le` -/

theorem probEvent_any_checks_le_pot (D : Finset Query) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (ls : LazySt) :
    Pr[fun p : SecretKey × CircuitVals =>
        ∃ ch ∈ ls.checks, queryBadOSafe wotsRaw ch.1 ch.2.1 ch.2.2.1 ch.2.2.2 p.1 p.2 |
      sampleRem D ls.sd ls.sw ls.v] ≤ staticPot D wotsRaw ls := by
  unfold staticPot
  induction ls.checks with
  | nil => simp
  | cons ch rest ih =>
    simp only [List.map_cons, List.sum_cons]
    refine le_trans ?_ ((probEvent_or_le _ _ _).trans (add_le_add le_rfl ih))
    refine probEvent_mono fun p _ h => ?_
    rcases h with ⟨ch', hmem, hq⟩
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact Or.inl hq
    · exact Or.inr ⟨ch', hrest, hq⟩

/-- The final event costs at most the potential. -/
theorem probEvent_bad_le_pot (D : Finset Query) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (ls : LazySt) :
    Pr[fun p : SecretKey × CircuitVals =>
        (∃ ch ∈ ls.checks, queryBadOSafe wotsRaw ch.1 ch.2.1 ch.2.2.1 ch.2.2.2 p.1 p.2) ∨
          ∃ s, RepWin p.2 (repFirstOf ls.checks) (repMidOf ls.checks) s |
      sampleRem D ls.sd ls.sw ls.v] ≤ pot D wotsRaw ls := by
  classical
  refine (probEvent_or_le _ _ _).trans (add_le_add (probEvent_any_checks_le_pot D wotsRaw ls) ?_)
  rw [probEvent_eq_tsum_ite]
  unfold expectedValue
  refine ENNReal.tsum_le_tsum fun p => ?_
  split_ifs with h
  · obtain ⟨s, hs⟩ := h
    exact le_mul_of_one_le_right' (one_le_repPot_of_repWin hs)
  · exact bot_le

theorem expectedValue_pot_revealStep (D : Finset Query)
    (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (ls : LazySt)
    {sd' : List GoodDigest} {sw' : WotsLeaf → Option (Nat × WotsDigits)}
    (hmono : ∀ u, Disclosed ls.sd ls.sw u → Disclosed sd' sw' u)
    (upd : CircuitVals → LazySt)
    (hupd : ∀ v1, (upd v1).sd = sd' ∧ (upd v1).sw = sw' ∧ (upd v1).v = v1 ∧ (upd v1).checks = ls.checks) :
    expectedValue (revealStep D ls.sd ls.sw sd' sw' ls.v) (fun v1 => pot D wotsRaw (upd v1)) =
      pot D wotsRaw ls := by
  have hlaw := reveal_sampleRem_law D hmono ls.v
  have h1 : ∀ v1, pot D wotsRaw (upd v1) =
      (ls.checks.map fun ch =>
        Pr[fun p : SecretKey × CircuitVals => queryBadOSafe wotsRaw ch.1 ch.2.1 ch.2.2.1 ch.2.2.2 p.1 p.2 |
          sampleRem D sd' sw' v1]).sum +
        expectedValue (sampleRem D sd' sw' v1) (fun p => repPot p.2 ls.checks) := by
    intro v1; unfold pot staticPot; obtain ⟨h1, h2, h3, h4⟩ := hupd v1; rw [h1, h2, h3, h4]
  simp_rw [h1]
  rw [expectedValue_add, expectedValue_list_sum, ← expectedValue_bind_eq, expectedValue_of_evalSPMF_eq hlaw]
  unfold pot staticPot; congr 2
  refine List.map_congr_left fun ch _ => ?_
  rw [← probEvent_of_evalSPMF_eq hlaw, probEvent_bind_eq_tsum]; rfl

theorem lazySignStep_pot_eq (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    {ls : LazySt} (hinv : LazyInv wotsRaw ls) (msg : Message) :
    expectedValue (lazySignStep D baseH prfMsg wotsRaw ls msg) (fun r => pot D wotsRaw r.2) =
      pot D wotsRaw ls := by
  unfold lazySignStep; dsimp only
  cases evalWithAnswerFn baseH (prSearch ⟨0, ls.v, prfMsg, wotsRaw⟩ msg M_FTS 0) with
  | none => rw [expectedValue_pure_eq]; rfl
  | some jgd =>
    rcases jgd with ⟨j, gd⟩; dsimp only
    let pos : Fin (2 ^ H_TOTAL) := htPosToFin gd.htPos
    cases h0 : wotsTarget wotsRaw (wotsLeafOfPos ⟨0, by decide⟩ pos) with
    | none => rw [expectedValue_pure_eq]; rfl
    | some p0 =>
      cases h1 : wotsTarget wotsRaw (wotsLeafOfPos ⟨1, by decide⟩ pos) with
      | none => rw [expectedValue_pure_eq]; rfl
      | some p1 =>
        cases h2 : wotsTarget wotsRaw (wotsLeafOfPos ⟨2, by decide⟩ pos) with
        | none => rw [expectedValue_pure_eq]; rfl
        | some p2 =>
          cases h3 : wotsTarget wotsRaw (wotsLeafOfPos ⟨3, by decide⟩ pos) with
          | none => rw [expectedValue_pure_eq]; rfl
          | some p3 =>
            rcases p0 with ⟨c0, cw0⟩; rcases p1 with ⟨c1, cw1⟩; rcases p2 with ⟨c2, cw2⟩; rcases p3 with ⟨c3, cw3⟩
            have hwt : ∀ l : Fin D_LAYERS, wotsTarget wotsRaw (wotsLeafOfPos l pos) =
                some ((![c0, c1, c2, c3] l), (![cw0, cw1, cw2, cw3] l)) := by
              intro l; fin_cases l; exact h0; exact h1; exact h2; exact h3
            have hagree : ∀ l : Fin D_LAYERS, ∀ p, ls.sw (wotsLeafOfPos l pos) = some p →
                p = (![c0, c1, c2, c3] l, ![cw0, cw1, cw2, cw3] l) := fun l p hp =>
              Option.some.inj ((hinv.hsw _ p hp).symm.trans (hwt l))
            have hmono : ∀ u, Disclosed ls.sd ls.sw u →
                Disclosed (gd :: ls.sd) (updateSw4 ls.sw pos ![c0, c1, c2, c3] ![cw0, cw1, cw2, cw3]) u :=
              disclosed_mono (fun _ h => List.mem_cons_of_mem gd h) (fun _ _ h => updateSw4_mono_some hagree h)
            rw [expectedValue_bind_eq]; simp_rw [expectedValue_pure_eq]
            exact expectedValue_pot_revealStep D wotsRaw ls hmono _ (fun _ => ⟨rfl, rfl, rfl, rfl⟩)

theorem lazyQuery_pot_le {D : Finset Query} (hSite : ∀ s : Site, s ∈ domSite D)
    (hSeed : ∀ s : Seed, s ∈ domSeed D) (baseH : Hash)
    (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) {ls : LazySt} (hinv : LazyInv wotsRaw ls)
    (q : Query) :
    expectedValue (lazyQuery baseH wotsRaw ls q) (fun r => pot D wotsRaw r.2) ≤
      pot D wotsRaw ls +
        cMax * expectedValue (lazyQuery baseH wotsRaw ls q)
          (fun r => ((r.2.checks.length - ls.checks.length : Nat) : ℝ≥0∞)) := by
  classical
  unfold lazyQuery
  cases lazyAllowed wotsRaw ls q with
  | some ans => rw [expectedValue_pure_eq, expectedValue_pure_eq]; simp
  | none =>
    cases hmf : hMsgFrame q with
    | some rm => split_ifs <;> (rw [expectedValue_pure_eq, expectedValue_pure_eq]; simp [pot, staticPot])
    | none =>
      cases hca : ls.cache q with
      | some y => rw [expectedValue_pure_eq, expectedValue_pure_eq]; simp
      | none =>
        rw [expectedValue_bind_eq, expectedValue_bind_eq]; simp_rw [expectedValue_pure_eq]
        have hlen : expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256))
            (fun _ => (((ls.checks.length + 1) - ls.checks.length : Nat) : ℝ≥0∞)) = 1 := by
          simp only [Nat.add_sub_cancel_left, Nat.cast_one]
          exact expectedValue_const_eq _ (probFailure_uniformSample (BitVec 256)) 1
        simp only [List.length_cons]
        rw [hlen, mul_one]
        have hpot : ∀ y : BitVec 256,
            pot D wotsRaw { ls with
              seenCase2 := q :: ls.seenCase2
              cache := ls.cache.cacheQuery q y
              checks := (ls.sd, ls.sw, q, y) :: ls.checks } =
            Pr[fun p : SecretKey × CircuitVals => queryBadOSafe wotsRaw ls.sd ls.sw q y p.1 p.2 |
              sampleRem D ls.sd ls.sw ls.v] + staticPot D wotsRaw ls +
              expectedValue (sampleRem D ls.sd ls.sw ls.v)
                (fun p => repPot p.2 ((ls.sd, ls.sw, q, y) :: ls.checks)) := fun y => by
          unfold pot staticPot; simp only [List.map_cons, List.sum_cons]
        simp_rw [hpot]
        rw [expectedValue_add, expectedValue_add, expectedValue_const_eq _ (probFailure_uniformSample (BitVec 256)),
          expectedValue_swap]
        have hnot : q ∉ ls.seenCase2 := (hinv.hcache q (by simp [hmf])).mp hca
        have hrep : expectedValue (sampleRem D ls.sd ls.sw ls.v) (fun p =>
              expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256))
                (fun y => repPot p.2 ((ls.sd, ls.sw, q, y) :: ls.checks))) ≤
            expectedValue (sampleRem D ls.sd ls.sw ls.v) (fun p => repPot p.2 ls.checks) + repCost q := by
          refine (expectedValue_mono_support _ fun p _ => repPot_step_le p.2 ls.checks ls.sd ls.sw q
            fun ch hch he => hnot (he ▸ hinv.hchk.1 ch hch)).trans ?_
          rw [expectedValue_add, expectedValue_const_eq _ (probFailure_sampleRem _ _ _ _)]
        have hq := queryBadOSafe_prob_le D hSite hSeed ls.sd ls.sw hinv.hcons ls.v wotsRaw q
        refine (add_le_add le_rfl hrep).trans ?_
        refine le_trans ?_ (add_le_add (le_refl (pot D wotsRaw ls)) hq)
        unfold pot
        rw [show ∀ a b c d : ℝ≥0∞, a + b + (c + d) = b + c + (a + d) from fun a b c d => by ring]
        refine add_le_add le_rfl (add_le_add ?_ le_rfl)
        rw [probEvent_bind_eq_tsum]; unfold expectedValue
        refine ENNReal.tsum_le_tsum fun y => mul_le_mul' le_rfl ?_
        beta_reduce
        rw [probEvent_bind_eq_tsum, probEvent_eq_tsum_ite (sampleRem D ls.sd ls.sw ls.v)]
        refine le_of_eq (tsum_congr fun p => ?_)
        by_cases hp : queryBadOSafe wotsRaw ls.sd ls.sw q y p.1 p.2 <;> simp [hp, probEvent_pure]

theorem lazyRunHash_pot_le {α : Type} {D : Finset Query} (hSite : ∀ s : Site, s ∈ domSite D)
    (hSeed : ∀ s : Seed, s ∈ domSeed D) (baseH : Hash)
    (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (prog : OracleComp HashSpec α) :
    ∀ ls, LazyInv wotsRaw ls →
      expectedValue (lazyRunHash baseH wotsRaw prog ls) (fun r => pot D wotsRaw r.2) ≤
        pot D wotsRaw ls +
          cMax * expectedValue (lazyRunHash baseH wotsRaw prog ls)
            (fun r => ((r.2.checks.length - ls.checks.length : Nat) : ℝ≥0∞)) := by
  induction prog using OracleComp.inductionOn with
  | pure a => intro ls _; simp [lazyRunHash, expectedValue_pure_eq]
  | query_bind q k ih =>
    intro ls hinv
    rw [lazyRunHash_query_bind, expectedValue_bind_eq, expectedValue_bind_eq]
    have hstep : expectedValue (lazyQuery baseH wotsRaw ls q)
        (fun u => expectedValue (lazyRunHash baseH wotsRaw (k u.1) u.2) (fun r => pot D wotsRaw r.2)) ≤
      expectedValue (lazyQuery baseH wotsRaw ls q)
        (fun u => pot D wotsRaw u.2 +
          cMax * expectedValue (lazyRunHash baseH wotsRaw (k u.1) u.2)
            (fun r => ((r.2.checks.length - u.2.checks.length : Nat) : ℝ≥0∞))) :=
      expectedValue_mono_support _ fun u hu => ih u.1 u.2 (lazyQuery_preserves_inv hinv q hu).1
    refine hstep.trans ?_
    rw [expectedValue_add, expectedValue_const_mul']
    calc expectedValue (lazyQuery baseH wotsRaw ls q) (fun u => pot D wotsRaw u.2) +
          cMax * expectedValue (lazyQuery baseH wotsRaw ls q)
            (fun u => expectedValue (lazyRunHash baseH wotsRaw (k u.1) u.2)
              (fun r => ((r.2.checks.length - u.2.checks.length : Nat) : ℝ≥0∞)))
        ≤ (pot D wotsRaw ls + cMax * expectedValue (lazyQuery baseH wotsRaw ls q)
            (fun u => ((u.2.checks.length - ls.checks.length : Nat) : ℝ≥0∞))) +
          cMax * expectedValue (lazyQuery baseH wotsRaw ls q)
            (fun u => expectedValue (lazyRunHash baseH wotsRaw (k u.1) u.2)
              (fun r => ((r.2.checks.length - u.2.checks.length : Nat) : ℝ≥0∞))) :=
          add_le_add (lazyQuery_pot_le hSite hSeed baseH wotsRaw hinv q) le_rfl
      _ = pot D wotsRaw ls + cMax *
          (expectedValue (lazyQuery baseH wotsRaw ls q)
            (fun u => ((u.2.checks.length - ls.checks.length : Nat) : ℝ≥0∞)) +
           expectedValue (lazyQuery baseH wotsRaw ls q)
            (fun u => expectedValue (lazyRunHash baseH wotsRaw (k u.1) u.2)
              (fun r => ((r.2.checks.length - u.2.checks.length : Nat) : ℝ≥0∞)))) := by ring
      _ ≤ pot D wotsRaw ls + cMax *
          expectedValue (lazyQuery baseH wotsRaw ls q)
            (fun u => expectedValue (lazyRunHash baseH wotsRaw (k u.1) u.2)
              (fun r => ((r.2.checks.length - ls.checks.length : Nat) : ℝ≥0∞))) := by
          rw [← expectedValue_add]
          refine add_le_add le_rfl (mul_le_mul' le_rfl (expectedValue_mono_support _ fun u hu => ?_))
          have hle1 : ls.checks.length ≤ u.2.checks.length := (lazyQuery_preserves_inv hinv q hu).2
          have hpf : Pr[⊥ | lazyRunHash baseH wotsRaw (k u.1) u.2] = 0 := probFailure_lazyRunHash _ _ _ _
          rw [← expectedValue_const_eq (lazyRunHash baseH wotsRaw (k u.1) u.2) hpf
              ((u.2.checks.length - ls.checks.length : Nat) : ℝ≥0∞), ← expectedValue_add]
          refine expectedValue_mono_support _ fun r hr => ?_
          have hle2 : u.2.checks.length ≤ r.2.checks.length :=
            (lazyRunHash_mono_inv baseH wotsRaw _ _ (lazyQuery_preserves_inv hinv q hu).1 r hr).2
          rw [← Nat.cast_add]; exact Nat.cast_le.mpr (by omega)

theorem lazyInteract_pot_le {α : Type} {D : Finset Query} (hSite : ∀ s : Site, s ∈ domSite D)
    (hSeed : ∀ s : Seed, s ∈ domSeed D) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (prog : OracleComp (World + SigningSpec M167Sizes) α) :
    ∀ rem srem ls, LazyInv wotsRaw ls →
      expectedValue (lazyInteract D baseH prfMsg wotsRaw prog rem srem ls) (fun r => pot D wotsRaw r.2) ≤
        pot D wotsRaw ls +
          cMax * expectedValue (lazyInteract D baseH prfMsg wotsRaw prog rem srem ls)
            (fun r => ((r.2.checks.length - ls.checks.length : Nat) : ℝ≥0∞)) := by
  have hpfI : ∀ {β : Type} (p : OracleComp (World + SigningSpec M167Sizes) β) rem srem st,
      Pr[⊥ | lazyInteract D baseH prfMsg wotsRaw p rem srem st] = 0 :=
    fun p => probFailure_lazyInteract D baseH prfMsg wotsRaw p
  have hmonoI : ∀ {β : Type} (p : OracleComp (World + SigningSpec M167Sizes) β) rem srem st,
      LazyInv wotsRaw st → ∀ x ∈ support (lazyInteract D baseH prfMsg wotsRaw p rem srem st),
        st.checks.length ≤ x.2.checks.length :=
    fun p rem srem st hst x hx => (lazyInteract_mono_inv D baseH prfMsg wotsRaw p rem srem st hst x hx).2
  induction prog using OracleComp.inductionOn with
  | pure a => intro rem srem ls _; rw [lazyInteract_pure, expectedValue_pure_eq, expectedValue_pure_eq]; simp
  | query_bind q k ih =>
    intro rem srem ls hinv
    cases q with
    | inl qW =>
      cases qW with
      | inl coin =>
        rw [lazyInteract_coin, expectedValue_bind_eq, expectedValue_bind_eq]
        refine (expectedValue_mono_support _ fun x _ => ih x rem srem ls hinv).trans ?_
        rw [expectedValue_add, expectedValue_const_eq _ (by simp), expectedValue_const_mul']
        exact le_rfl
      | inr hq =>
        by_cases h0 : rem = 0
        · rw [lazyInteract_hq, if_pos h0, expectedValue_pure_eq, expectedValue_pure_eq]; simp
        · rw [lazyInteract_hq, if_neg h0, expectedValue_bind_eq, expectedValue_bind_eq]
          refine (expectedValue_mono_support _ fun u hu => ih u.1 (rem - 1) srem u.2 (lazyQuery_preserves_inv hinv hq hu).1).trans ?_
          rw [expectedValue_add, expectedValue_const_mul']
          calc _ ≤ (pot D wotsRaw ls + cMax * expectedValue (lazyQuery baseH wotsRaw ls hq)
                  (fun u => ((u.2.checks.length - ls.checks.length : Nat) : ℝ≥0∞))) +
                cMax * expectedValue (lazyQuery baseH wotsRaw ls hq)
                  (fun u => expectedValue (lazyInteract D baseH prfMsg wotsRaw (k u.1) (rem - 1) srem u.2)
                    (fun r => ((r.2.checks.length - u.2.checks.length : Nat) : ℝ≥0∞))) :=
                add_le_add (lazyQuery_pot_le hSite hSeed baseH wotsRaw hinv hq) le_rfl
            _ = pot D wotsRaw ls + cMax *
                (expectedValue (lazyQuery baseH wotsRaw ls hq) (fun u => ((u.2.checks.length - ls.checks.length : Nat) : ℝ≥0∞)) +
                 expectedValue (lazyQuery baseH wotsRaw ls hq) (fun u => expectedValue (lazyInteract D baseH prfMsg wotsRaw (k u.1) (rem - 1) srem u.2)
                    (fun r => ((r.2.checks.length - u.2.checks.length : Nat) : ℝ≥0∞)))) := by ring
            _ ≤ _ := by
                rw [← expectedValue_add]
                refine add_le_add le_rfl (mul_le_mul' le_rfl (expectedValue_mono_support _ fun u hu => ?_))
                have hle1 := (lazyQuery_preserves_inv hinv hq hu).2
                rw [← expectedValue_const_eq (lazyInteract D baseH prfMsg wotsRaw (k u.1) (rem - 1) srem u.2)
                    (hpfI _ _ _ _) ((u.2.checks.length - ls.checks.length : Nat) : ℝ≥0∞), ← expectedValue_add]
                refine expectedValue_mono_support _ fun r hr => ?_
                have hle2 := hmonoI _ _ _ _ (lazyQuery_preserves_inv hinv hq hu).1 r hr
                rw [← Nat.cast_add]; exact Nat.cast_le.mpr (by omega)
    | inr msg =>
      by_cases h0 : rem = 0 ∨ srem = 0
      · rw [lazyInteract_msg, if_pos h0, expectedValue_pure_eq, expectedValue_pure_eq]; simp
      · rw [lazyInteract_msg, if_neg h0, expectedValue_bind_eq, expectedValue_bind_eq]
        refine (expectedValue_mono_support _ fun u hu => ih u.1 (rem - 1) (srem - 1) u.2 (lazySignStep_preserves_inv hinv msg hu).1).trans ?_
        rw [expectedValue_add, expectedValue_const_mul', lazySignStep_pot_eq D baseH prfMsg wotsRaw hinv msg]
        refine add_le_add le_rfl (mul_le_mul' le_rfl (expectedValue_mono_support _ fun u hu => ?_))
        have hlenEq := (lazySignStep_preserves_inv hinv msg hu).2
        simp_rw [hlenEq]; exact le_rfl

theorem lazyFinal_pot_le {D : Finset Query} (hSite : ∀ s : Site, s ∈ domSite D)
    (hSeed : ∀ s : Seed, s ∈ domSeed D) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (Q : Nat) (adv : Adversary M167Sizes) (v0 : CircuitVals) :
    expectedValue (lazyFinal D baseH prfMsg wotsRaw Q adv v0) (fun ls => pot D wotsRaw ls) ≤
      cMax * expectedValue (lazyFinal D baseH prfMsg wotsRaw Q adv v0) (fun ls => (ls.checks.length : ℝ≥0∞)) := by
  have hpfR : ∀ {β : Type} (p : OracleComp HashSpec β) (st : LazySt),
      Pr[⊥ | lazyRunHash baseH wotsRaw p st] = 0 := fun p st => probFailure_lazyRunHash baseH wotsRaw p st
  have hmonoR : ∀ {β : Type} (p : OracleComp HashSpec β) st, LazyInv wotsRaw st →
      ∀ x ∈ support (lazyRunHash baseH wotsRaw p st), st.checks.length ≤ x.2.checks.length :=
    fun p st hst x hx => (lazyRunHash_mono_inv baseH wotsRaw p st hst x hx).2
  have hpresI : ∀ {β : Type} (prog : OracleComp (World + SigningSpec M167Sizes) β) rem srem ls,
      LazyInv wotsRaw ls → ∀ r ∈ support (lazyInteract D baseH prfMsg wotsRaw prog rem srem ls),
      LazyInv wotsRaw r.2 :=
    fun prog rem srem ls hi r hr => (lazyInteract_mono_inv D baseH prfMsg wotsRaw prog rem srem ls hi r hr).1
  unfold lazyFinal
  set pk := pkRootOf (v0.av topRootSite)
  rw [expectedValue_bind_eq, expectedValue_bind_eq]
  have htail : ∀ u ∈ support (lazyInteract D baseH prfMsg wotsRaw (adv pk) Q (min Q LIFETIME) (initLazySt v0)),
      expectedValue (match u.1 with
        | some (some forgery, remAfter) =>
            if u.2.log.Contains forgery.message forgery.signature then pure u.2
            else lazyRunHash baseH wotsRaw (cut (fun _ => 1) (idealProgram .verify (forgery.message, pk, forgery.signature)) remAfter) u.2 >>= fun p => pure p.2
        | _ => pure u.2) (fun ls => pot D wotsRaw ls) ≤
      pot D wotsRaw u.2 +
      cMax * expectedValue (match u.1 with
        | some (some forgery, remAfter) =>
            if u.2.log.Contains forgery.message forgery.signature then pure u.2
            else lazyRunHash baseH wotsRaw (cut (fun _ => 1) (idealProgram .verify (forgery.message, pk, forgery.signature)) remAfter) u.2 >>= fun p => pure p.2
        | _ => pure u.2) (fun ls => ((ls.checks.length - u.2.checks.length : Nat) : ℝ≥0∞)) := by
    intro u hu
    have hinv1 := hpresI _ _ _ _ (lazyInv_init wotsRaw v0) u hu
    rcases u with ⟨_ | ⟨_ | forgery, remAfter⟩, ls1⟩
    · rw [expectedValue_pure_eq, expectedValue_pure_eq]; simp
    · rw [expectedValue_pure_eq, expectedValue_pure_eq]; simp
    · dsimp only
      split_ifs
      · rw [expectedValue_pure_eq, expectedValue_pure_eq]; simp
      · rw [expectedValue_bind_eq, expectedValue_bind_eq]; simp_rw [expectedValue_pure_eq]
        exact lazyRunHash_pot_le hSite hSeed baseH wotsRaw _ ls1 hinv1
  refine (expectedValue_mono_support _ htail).trans ?_
  rw [expectedValue_add, expectedValue_const_mul']
  have hint := lazyInteract_pot_le hSite hSeed baseH prfMsg wotsRaw (adv pk) Q (min Q LIFETIME)
    (initLazySt v0) (lazyInv_init wotsRaw v0)
  have hinit0 : pot D wotsRaw (initLazySt v0) = 0 := by
    simp only [pot, staticPot, initLazySt, repPot_nil, List.map_nil, List.sum_nil, zero_add]
    exact expectedValue_const_eq _ (probFailure_sampleRem _ _ _ _) 0
  have hinitLen : (initLazySt v0).checks.length = 0 := rfl
  simp only [hinit0, zero_add, hinitLen, Nat.sub_zero] at hint
  refine le_trans (add_le_add hint le_rfl) ?_
  rw [← mul_add, ← expectedValue_add]
  refine mul_le_mul' le_rfl (expectedValue_mono_support _ fun u hu => ?_)
  have hinv1 := hpresI _ _ _ _ (lazyInv_init wotsRaw v0) u hu
  rcases u with ⟨_ | ⟨_ | forgery, remAfter⟩, ls1⟩
  · dsimp only; rw [expectedValue_pure_eq, expectedValue_pure_eq]; simp
  · dsimp only; rw [expectedValue_pure_eq, expectedValue_pure_eq]; simp
  · dsimp only
    split_ifs
    · rw [expectedValue_pure_eq, expectedValue_pure_eq]; simp
    · rw [expectedValue_bind_eq, expectedValue_bind_eq]; simp_rw [expectedValue_pure_eq]
      rw [← expectedValue_const_eq (lazyRunHash baseH wotsRaw _ ls1) (hpfR _ _) (ls1.checks.length : ℝ≥0∞),
        ← expectedValue_add]
      refine expectedValue_mono_support _ fun r hr => ?_
      have hle := hmonoR _ ls1 hinv1 r hr
      rw [← Nat.cast_add]; exact Nat.cast_le.mpr (by omega)

theorem probEvent_bind_le_const_mul_ev {α β : Type} (m : ProbComp α) (k : α → ProbComp β)
    (P : β → Prop) (f : β → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ a ∈ support m, Pr[P | k a] ≤ c * expectedValue (k a) f) :
    Pr[P | m >>= k] ≤ c * expectedValue (m >>= k) f := by
  rw [probEvent_bind_eq_tsum, expectedValue_bind_eq, ← expectedValue_const_mul']
  exact expectedValue_mono_support m h

theorem inner_finalBadOSafe_le {D : Finset Query} (hSite : ∀ s : Site, s ∈ domSite D)
    (hSeed : ∀ s : Seed, s ∈ domSeed D) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (Q : Nat) (adv : Adversary M167Sizes) (v0 : CircuitVals) :
    Pr[fun st => finalBadOSafe st = true | sampleRem D [] (fun _ => none) v0 >>= fun p =>
        (simulateQ shared (detachedFinalPure baseH ⟨p.1, p.2, prfMsg, wotsRaw⟩ Q adv)).run' ∅] ≤
      cMax * expectedValue (sampleRem D [] (fun _ => none) v0 >>= fun p =>
        (simulateQ shared (detachedFinalPure baseH ⟨p.1, p.2, prfMsg, wotsRaw⟩ Q adv)).run' ∅)
        (fun st => (otherCountO st : ℝ≥0∞)) := by
  have hc := lazyFinal_couple D baseH prfMsg wotsRaw Q adv v0
  rw [probEvent_of_evalSPMF_eq hc, expectedValue_of_evalSPMF_eq hc]
  have hInvFinal : ∀ ls ∈ support (lazyFinal D baseH prfMsg wotsRaw Q adv v0), LazyInv wotsRaw ls := by
    intro ls hls
    unfold lazyFinal at hls
    rcases (mem_support_bind_iff _ _ _).mp hls with ⟨u, hu, hlu⟩
    have hinv1 := (lazyInteract_mono_inv D baseH prfMsg wotsRaw _ _ _ _ (lazyInv_init wotsRaw v0) u hu).1
    rcases u with ⟨_ | ⟨_ | forgery, remAfter⟩, ls1⟩
    · simp only [support_pure, Set.mem_singleton_iff] at hlu; subst hlu; exact hinv1
    · simp only [support_pure, Set.mem_singleton_iff] at hlu; subst hlu; exact hinv1
    · dsimp only at hlu
      split_ifs at hlu
      · simp only [support_pure, Set.mem_singleton_iff] at hlu; subst hlu; exact hinv1
      · rcases (mem_support_bind_iff _ _ _).mp hlu with ⟨u2, hu2, hlu2⟩
        simp only [support_pure, Set.mem_singleton_iff] at hlu2; subst hlu2
        exact (lazyRunHash_mono_inv baseH wotsRaw _ ls1 hinv1 u2 hu2).1
  have hLle : Pr[fun st => finalBadOSafe st = true |
      lazyFinal D baseH prfMsg wotsRaw Q adv v0 >>= fun ls =>
        sampleRem D ls.sd ls.sw ls.v >>= fun p => pure (reconstructDet ls p.1 p.2)] ≤
      expectedValue (lazyFinal D baseH prfMsg wotsRaw Q adv v0) (fun ls => pot D wotsRaw ls) := by
    rw [probEvent_bind_eq_tsum]
    refine expectedValue_mono_support (lazyFinal D baseH prfMsg wotsRaw Q adv v0) fun ls hls => ?_
    have hinv := hInvFinal ls hls
    have h1 : Pr[fun st => finalBadOSafe st = true |
        sampleRem D ls.sd ls.sw ls.v >>= fun p => pure (reconstructDet ls p.1 p.2)] =
        Pr[fun p => finalBadOSafe (reconstructDet ls p.1 p.2) = true | sampleRem D ls.sd ls.sw ls.v] :=
      (probEvent_comp_of_bind_eq (f := fun p : SecretKey × CircuitVals => reconstructDet ls p.1 p.2) rfl _).symm
    rw [h1]
    exact (probEvent_mono fun p _ hp => finalBadOSafe_reconstructDet_imp hinv p.1 p.2 hp).trans
      (probEvent_bad_le_pot D wotsRaw ls)
  have hReq : expectedValue (lazyFinal D baseH prfMsg wotsRaw Q adv v0 >>= fun ls =>
        sampleRem D ls.sd ls.sw ls.v >>= fun p => pure (reconstructDet ls p.1 p.2))
        (fun st => (otherCountO st : ℝ≥0∞)) =
      expectedValue (lazyFinal D baseH prfMsg wotsRaw Q adv v0)
        (fun ls => (ls.checks.length : ℝ≥0∞)) := by
    rw [expectedValue_bind_eq]
    have hpt : ∀ ls ∈ support (lazyFinal D baseH prfMsg wotsRaw Q adv v0),
        expectedValue (sampleRem D ls.sd ls.sw ls.v >>= fun p => pure (reconstructDet ls p.1 p.2))
          (fun st => (otherCountO st : ℝ≥0∞)) = (ls.checks.length : ℝ≥0∞) := by
      intro ls hls
      have hinv := hInvFinal ls hls
      rw [expectedValue_bind_eq]
      simp_rw [expectedValue_pure_eq, otherCountO_reconstructDet hinv]
      exact expectedValue_const_eq _ (probFailure_sampleRem _ _ _ _) _
    exact le_antisymm (expectedValue_mono_support _ fun ls h => (hpt ls h).le)
      (expectedValue_mono_support _ fun ls h => (hpt ls h).ge)
  rw [hReq]
  exact hLle.trans (lazyFinal_pot_le hSite hSeed baseH prfMsg wotsRaw Q adv v0)

/-- **Main Non-`H_msg` Bound for `M167_2832`:**
    `Pr[finalBadOSafe = true | detachedWinSt Q adv] ≤ cMax * E[otherCountO | detachedWinSt Q adv]`. -/
theorem detached_finalBadOSafe_le (adv : Adversary M167Sizes) (Q : Nat) :
    Pr[fun st => finalBadOSafe st = true | detachedWinSt Q adv] ≤
      cMax * expectedValue (detachedWinSt Q adv) (fun st => (otherCountO st : ℝ≥0∞)) := by
  have hSite : ∀ s : Site, s ∈ domSite (allDomain Q adv) :=
    fun s => (mem_listSite _ s).mp (mem_listSite_allDomain Q adv s)
  have hSeed : ∀ s : Seed, s ∈ domSeed (allDomain Q adv) :=
    fun s => (mem_listSeed _ s).mp (mem_listSeed_allDomain Q adv s)
  have hfac := detachedWinSt_eq_factor Q adv
  rw [probEvent_of_evalSPMF_eq hfac, expectedValue_of_evalSPMF_eq hfac]
  refine probEvent_bind_le_const_mul_ev _ _ _ _ _ fun prfMsg _ => ?_
  refine probEvent_bind_le_const_mul_ev _ _ _ _ _ fun wotsRaw _ => ?_
  refine probEvent_bind_le_const_mul_ev _ _ _ _ _ fun gH _ => ?_
  refine probEvent_bind_le_const_mul_ev _ _ _ _ _ fun v0 _ => ?_
  exact inner_finalBadOSafe_le hSite hSeed _ prfMsg wotsRaw Q adv v0

end ShrincsGolfCandidate.M167_2832.SecProjO2
