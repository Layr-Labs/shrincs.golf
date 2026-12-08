import ShrincsGolfCandidate.M167_2832.Pis2SiteBill

/-!
# PIS-2 (WP5): per-query charge, potential, factorization and D1 (`Pis2Pot.lean`)

* `queryBadOSafe_prob_le_PIS`: the per-query charge `cMax` with completed starts.
* `potG` and its supermartingale lemmas for a completion `g` with a per-query charge.
* `detachedWinStPIS_eq_factor`: the M167 factorization with the completion inserted.
* `detached_finalBadOSafe_le_PIS` (**D1**): the site bill under PIS.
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

variable (F : PisFamily)

/-! ### 3. Per-query charge with completed starts -/

theorem htChainLabel_eq_inl {l : Fin D_LAYERS} {tr : Fin (2 ^ htTreeBits l.val)}
    {lf : Fin (2 ^ htHeight l.val)} {c : Fin (htL l.val)} {st : Nat} {hst : st ≤ htW l.val - 1}
    {x : Seed} (h : htChainLabel l tr lf c st hst = .inl x) : st = 0 := by
  cases st with
  | zero => rfl
  | succ k => simp [htChainLabel] at h

theorem two_le_htW (l : Nat) : 2 ≤ htW l := by
  rcases l with _ | _ | _ | n <;> simp [htW]

/-- A non-pad HT start is a parent only of its own step-0 chain site. -/
theorem siteRedBound_of_ht_parent {s : Site} {l : Fin D_LAYERS} {tr : Fin (2 ^ htTreeBits l.val)}
    {lf : Fin (2 ^ htHeight l.val)} {ci : Fin (htL l.val)}
    (h : (Sum.inl (Seed.ht l tr lf ci) : Label) ∈ parents s) (hlf : lf.val < htN l.val) :
    siteRedBound s = m1 := by
  cases s with
  | htF l' tr' lf' ci' st =>
    simp only [parents, List.mem_singleton] at h
    have h0 := htChainLabel_eq_inl h.symm
    simp [siteRedBound, h0]
  | htLeaf l' tr' lf' =>
    exfalso
    simp only [parents] at h
    split_ifs at h with hpad
    · obtain ⟨c, _, hc⟩ := List.mem_map.mp h
      have h1 := htChainLabel_eq_inl hc
      have h2 := two_le_htW l'.val
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> (cases h; exact hpad hlf)
  | bgsLeaf11 pos ow lf0 st =>
    exfalso
    simp only [parents, List.mem_singleton] at h
    rcases st with ⟨sv, hsv⟩
    cases sv with
    | zero => simp [bgsLeafLabel11] at h
    | succ k => simp [bgsLeafLabel11] at h
  | bgsLeafGL => exfalso; simp [parents, bgsTopEdges] at h
  | bgsEdge pos lay ow d ni st =>
    exfalso
    simp only [parents, List.mem_singleton] at h
    rcases st with ⟨sv, hsv⟩
    cases sv with
    | zero => unfold bgsEdgeLabel at h; split_ifs at h <;> simp at h
    | succ k => simp [bgsEdgeLabel] at h
  | bgsNode => exfalso; simp [parents] at h
  | bgsMerkle pos hh idx =>
    exfalso
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> simp at h
  | htH => exfalso; simp [parents] at h

/-- The only site with a non-pad HT start as parent is hashed once and is not the public root. -/
theorem siteExtra_of_ht_parent {s : Site} {l : Fin D_LAYERS} {tr : Fin (2 ^ htTreeBits l.val)}
    {lf : Fin (2 ^ htHeight l.val)} {ci : Fin (htL l.val)}
    (h : (Sum.inl (Seed.ht l tr lf ci) : Label) ∈ parents s) (hlf : lf.val < htN l.val) :
    s ≠ topRootSite ∧ siteExtra s = 0 := by
  cases s with
  | htF => exact ⟨fun h => by simp [topRootSite] at h, rfl⟩
  | bgsLeaf11 => exact ⟨fun h => by simp [topRootSite] at h, rfl⟩
  | bgsLeafGL => exact ⟨fun h => by simp [topRootSite] at h, rfl⟩
  | bgsEdge => exact ⟨fun h => by simp [topRootSite] at h, rfl⟩
  | bgsNode => exfalso; simp [parents] at h
  | bgsMerkle =>
    exfalso
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> simp at h
  | htH => exfalso; simp [parents] at h
  | htLeaf l' tr' lf' =>
    exfalso
    simp only [parents] at h
    split_ifs at h with hpad
    · obtain ⟨c, _, hc⟩ := List.mem_map.mp h
      have h1 := htChainLabel_eq_inl hc
      have h2 := two_le_htW l'.val
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> (cases h; exact hpad hlf)

/-- Away from a step-0 site of a non-pad leaf with an undisclosed start parent, the per-query event
is the same at the completed values and at the raw values. -/
theorem queryBadOSafe_completeV_iff (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits)) (q : Query) (y : BitVec 256)
    (sk : SecretKey) (v : CircuitVals)
    (hq : ∀ s xs, frame q = some (s, xs) → ∀ u ∈ parents s, ¬ Disclosed sd sw u →
      ∀ (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val)) (lf : Fin (2 ^ htHeight l.val))
        (ci : Fin (htL l.val)), u = .inl (.ht l tr lf ci) → htN l.val ≤ lf.val) :
    queryBadOSafe wotsRaw sd sw q y sk (completeV F wotsRaw v) ↔ queryBadOSafe wotsRaw sd sw q y sk v := by
  unfold queryBadOSafe
  cases hfr : frame q with
  | some sxs =>
    rcases sxs with ⟨s, xs⟩
    dsimp only
    have hlab : ∀ (i : Nat) (u : Label), (parents s)[i]? = some u → ¬ Disclosed sd sw u →
        labelNode (completeV F wotsRaw v) u = labelNode v u := by
      intro i u hi hnd
      have hmem : u ∈ parents s := List.mem_of_getElem? hi
      cases u with
      | inr st => rfl
      | inl sd0 =>
        cases sd0 with
        | bgs11 => rfl
        | ht l tr lf ci =>
          have hpad := hq s xs hfr _ hmem hnd l tr lf ci rfl
          have hnl : ¬ (lf.val < htN l.val) := Nat.not_lt.mpr hpad
          simp only [labelNode_inl, completeV, completeSv, hnl, ↓reduceIte]
    have hUPM : UndisclosedParentsMatch (completeV F wotsRaw v) sd sw s xs ↔
        UndisclosedParentsMatch v sd sw s xs := by
      unfold UndisclosedParentsMatch
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun i u hi hnd => (h2 i u hi hnd).trans (congrArg some (hlab i u hi hnd))⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun i u hi hnd => (h2 i u hi hnd).trans (congrArg some (hlab i u hi hnd).symm)⟩
    exact and_congr Iff.rfl (or_congr hUPM Iff.rfl)
  | none => exact Iff.rfl

theorem probEvent_snd_le' {α : Type} (m : ProbComp α) (Q : α → Prop) (b : ℝ≥0∞)
    (hb : Pr[Q | m] ≤ b) :
    Pr[fun p : BitVec 256 × α => Q p.2 |
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => m >>= fun a => pure (y, a)] ≤ b := by
  classical
  rw [probEvent_bind_eq_tsum]
  have hterm : ∀ y, Pr[fun p : BitVec 256 × α => Q p.2 | m >>= fun a => pure (y, a)] = Pr[Q | m] := by
    intro y
    rw [probEvent_bind_eq_tsum, probEvent_eq_tsum_ite]
    refine tsum_congr fun a => by by_cases ha : Q a <;> simp [ha]
  simp_rw [hterm, ENNReal.tsum_mul_right]
  have h1 : ∑' y, Pr[= y | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = 1 := by
    rw [tsum_probOutput_eq_sub, probFailure_uniformSample, tsub_zero]
  rw [h1, one_mul]
  exact hb

theorem probEvent_joint_fst_le' {α : Type} (m : ProbComp α) (hm : Pr[⊥ | m] = 0)
    (P : BitVec 256 → α → Prop) (b : ℝ≥0∞)
    (hb : ∀ a, Pr[fun y => P y a | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤ b) :
    Pr[fun p : BitVec 256 × α => P p.1 p.2 |
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => m >>= fun a => pure (y, a)] ≤ b := by
  classical
  rw [probEvent_of_evalSPMF_eq (evalSPMF_bind_bind_swap _ _ _)]
  rw [probEvent_bind_eq_tsum]
  calc ∑' a, Pr[= a | m] * Pr[fun p : BitVec 256 × α => P p.1 p.2 |
          ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => pure (y, a)]
      ≤ ∑' a, Pr[= a | m] * b := by
        apply ENNReal.tsum_le_tsum; intro a
        apply mul_le_mul' le_rfl
        have heq : Pr[fun p : BitVec 256 × α => P p.1 p.2 |
            ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => pure (y, a)] =
            Pr[fun y => P y a | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
          rw [probEvent_bind_eq_tsum, probEvent_eq_tsum_ite]
          refine tsum_congr fun y => ?_
          rw [probEvent_pure]; split_ifs <;> simp
        rw [heq]; exact hb a
    _ = (∑' a, Pr[= a | m]) * b := ENNReal.tsum_mul_right
    _ = 1 * b := by rw [tsum_probOutput_eq_sub, hm, tsub_zero]
    _ = b := one_mul b

/-- **Per-query charge under PIS** (`queryBadOSafe_prob_le` with completed starts). -/
theorem queryBadOSafe_prob_le_PIS (hskip : SkipRuleW) (D : Finset Query)
    (hSite : ∀ s : Site, s ∈ domSite D) (hSeed : ∀ s : Seed, s ∈ domSeed D)
    (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits)) (hcons : SignedConsistent sd sw)
    (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (hsw : ∀ w p, sw w = some p → wotsTarget wotsRaw w = some p) (v0 : CircuitVals) (q : Query) :
    Pr[fun p => queryBadOSafe wotsRaw sd sw q p.1 p.2.1 (completeV F wotsRaw p.2.2) |
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
        sampleRem D sd sw v0 >>= fun sv => pure (y, sv)] + repCost q ≤ cMax := by
  classical
  by_cases hstep : ∃ s xs, frame q = some (s, xs) ∧ ∃ u ∈ parents s, ¬ Disclosed sd sw u ∧
      ∃ (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val)) (lf : Fin (2 ^ htHeight l.val))
        (ci : Fin (htL l.val)), u = .inl (.ht l tr lf ci) ∧ lf.val < htN l.val
  · obtain ⟨s, xs, hfr, u, hu, hnd, l, tr, lf, ci, rfl, hlf⟩ := hstep
    have hsrb := siteRedBound_of_ht_parent hu hlf
    obtain ⟨htop, h0⟩ := siteExtra_of_ht_parent hu hlf
    have hrc : repCost q = 0 := by unfold repCost; rw [hfr]; exact if_pos h0
    rw [hrc, add_zero]
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hu
    have hle : Pr[fun p => queryBadOSafe wotsRaw sd sw q p.1 p.2.1 (completeV F wotsRaw p.2.2) |
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
          sampleRem D sd sw v0 >>= fun sv => pure (y, sv)] ≤
        Pr[fun p : BitVec 256 × SecretKey × CircuitVals =>
            xs[i]? = some (labelNode (completeV F wotsRaw p.2.2) (.inl (.ht l tr lf ci))) |
          ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
            sampleRem D sd sw v0 >>= fun sv => pure (y, sv)] +
        Pr[fun p : BitVec 256 × SecretKey × CircuitVals => matchesSite p.2.2 s p.1 |
          ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
            sampleRem D sd sw v0 >>= fun sv => pure (y, sv)] := by
      refine (probEvent_mono fun p _ hp => ?_).trans (probEvent_or_le _ _ _)
      unfold queryBadOSafe at hp
      rw [hfr] at hp
      rcases hp.2 with hupm | hms
      · exact Or.inl (hupm.2 i _ hi hnd)
      · exact Or.inr hms.2
    refine hle.trans ?_
    have h1 : Pr[fun p : BitVec 256 × SecretKey × CircuitVals =>
            xs[i]? = some (labelNode (completeV F wotsRaw p.2.2) (.inl (.ht l tr lf ci))) |
          ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
            sampleRem D sd sw v0 >>= fun sv => pure (y, sv)] ≤ mS := by
      refine probEvent_snd_le' (sampleRem D sd sw v0)
        (fun p => xs[i]? = some (labelNode (completeV F wotsRaw p.2) (.inl (.ht l tr lf ci)))) mS ?_
      cases hx : xs[i]? with
      | none =>
        have : Pr[fun p : SecretKey × CircuitVals =>
            (none : Option Node) = some (labelNode (completeV F wotsRaw p.2) (.inl (.ht l tr lf ci))) |
            sampleRem D sd sw v0] = 0 := by
          rw [probEvent_eq_zero_iff]; intro p _ hp; cases hp
        rw [this]; exact bot_le
      | some x =>
        refine (probEvent_mono fun p _ hp => ?_).trans (completeSv_uniform F hskip hSeed wotsRaw hsw v0 hlf hnd x)
        have := Option.some.inj hp
        simp only [labelNode_inl, completeV] at this
        exact this.symm
    have h2 : Pr[fun p : BitVec 256 × SecretKey × CircuitVals => matchesSite p.2.2 s p.1 |
          ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
            sampleRem D sd sw v0 >>= fun sv => pure (y, sv)] ≤ m1 := by
      rw [← hsrb, ← siteOut_eq_redBound htop h0]
      exact probEvent_joint_fst_le' (sampleRem D sd sw v0) (probFailure_sampleRem _ _ _ _)
        (fun y sv => matchesSite sv.2 s y) (siteOut s) (fun sv => probEvent_matchesSite_le s h0 sv.2)
    calc _ ≤ mS + m1 := add_le_add h1 h2
      _ ≤ cMax := mS_add_m1_le_cMax
  · push Not at hstep
    have hiff : ∀ (y : BitVec 256) (sk : SecretKey) (v : CircuitVals),
        queryBadOSafe wotsRaw sd sw q y sk (completeV F wotsRaw v) ↔ queryBadOSafe wotsRaw sd sw q y sk v :=
      fun y sk v => queryBadOSafe_completeV_iff F wotsRaw sd sw q y sk v
        (fun s xs hfr u hu hnd l tr lf ci hu' => hstep s xs hfr u hu hnd l tr lf ci hu')
    have heq : (fun p : BitVec 256 × SecretKey × CircuitVals =>
        queryBadOSafe wotsRaw sd sw q p.1 p.2.1 (completeV F wotsRaw p.2.2)) =
        (fun p => queryBadOSafe wotsRaw sd sw q p.1 p.2.1 p.2.2) := by
      funext p; exact propext (hiff p.1 p.2.1 p.2.2)
    rw [heq]
    exact queryBadOSafe_prob_le D hSite hSeed sd sw hcons v0 wotsRaw q

/-! ### 4. Potential with a completion -/

noncomputable def staticPotG (g : CircuitVals → CircuitVals) (D : Finset Query)
    (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (ls : LazySt) : ℝ≥0∞ :=
  (ls.checks.map fun ch =>
    Pr[fun p : SecretKey × CircuitVals => queryBadOSafe wotsRaw ch.1 ch.2.1 ch.2.2.1 ch.2.2.2 p.1 (g p.2) |
      sampleRem D ls.sd ls.sw ls.v]).sum

/-- `pot` at the completed values: static events plus the mean repeat potential. `repPot_step_le` holds for every
fixed choice of the secrets, so the completion does not change the drift of the second term. -/
noncomputable def potG (g : CircuitVals → CircuitVals) (D : Finset Query)
    (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (ls : LazySt) : ℝ≥0∞ :=
  staticPotG g D wotsRaw ls +
    expectedValue (sampleRem D ls.sd ls.sw ls.v) (fun p => repPot (g p.2) ls.checks)

/-- A completion with the per-query charge `cMax` at every lazy state. -/
def ChargeOK (g : CircuitVals → CircuitVals) (D : Finset Query)
    (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) : Prop :=
  ∀ (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits)), SignedConsistent sd sw →
    (∀ w p, sw w = some p → wotsTarget wotsRaw w = some p) → ∀ (v0 : CircuitVals) (q : Query),
    Pr[fun p => queryBadOSafe wotsRaw sd sw q p.1 p.2.1 (g p.2.2) |
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
        sampleRem D sd sw v0 >>= fun sv => pure (y, sv)] + repCost q ≤ cMax

theorem chargeOK_completeV (hskip : SkipRuleW) {D : Finset Query} (hSite : ∀ s : Site, s ∈ domSite D)
    (hSeed : ∀ s : Seed, s ∈ domSeed D) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) :
    ChargeOK (completeV F wotsRaw) D wotsRaw :=
  fun sd sw hcons hsw v0 q => queryBadOSafe_prob_le_PIS F hskip D hSite hSeed sd sw hcons wotsRaw hsw v0 q

theorem probEvent_any_checks_le_potG (g : CircuitVals → CircuitVals) (D : Finset Query)
    (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (ls : LazySt) :
    Pr[fun p : SecretKey × CircuitVals =>
        ∃ ch ∈ ls.checks, queryBadOSafe wotsRaw ch.1 ch.2.1 ch.2.2.1 ch.2.2.2 p.1 (g p.2) |
      sampleRem D ls.sd ls.sw ls.v] ≤ staticPotG g D wotsRaw ls := by
  unfold staticPotG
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
theorem probEvent_bad_le_potG (g : CircuitVals → CircuitVals) (D : Finset Query)
    (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (ls : LazySt) :
    Pr[fun p : SecretKey × CircuitVals =>
        (∃ ch ∈ ls.checks, queryBadOSafe wotsRaw ch.1 ch.2.1 ch.2.2.1 ch.2.2.2 p.1 (g p.2)) ∨
          ∃ s, RepWin (g p.2) (repFirstOf ls.checks) (repMidOf ls.checks) s |
      sampleRem D ls.sd ls.sw ls.v] ≤ potG g D wotsRaw ls := by
  classical
  refine (probEvent_or_le _ _ _).trans (add_le_add (probEvent_any_checks_le_potG g D wotsRaw ls) ?_)
  rw [probEvent_eq_tsum_ite]
  unfold expectedValue
  refine ENNReal.tsum_le_tsum fun p => ?_
  split_ifs with h
  · obtain ⟨s, hs⟩ := h
    exact le_mul_of_one_le_right' (one_le_repPot_of_repWin hs)
  · exact bot_le

theorem expectedValue_potG_revealStep (g : CircuitVals → CircuitVals) (D : Finset Query)
    (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (ls : LazySt)
    {sd' : List GoodDigest} {sw' : WotsLeaf → Option (Nat × WotsDigits)}
    (hmono : ∀ u, Disclosed ls.sd ls.sw u → Disclosed sd' sw' u)
    (upd : CircuitVals → LazySt)
    (hupd : ∀ v1, (upd v1).sd = sd' ∧ (upd v1).sw = sw' ∧ (upd v1).v = v1 ∧ (upd v1).checks = ls.checks) :
    expectedValue (revealStep D ls.sd ls.sw sd' sw' ls.v) (fun v1 => potG g D wotsRaw (upd v1)) =
      potG g D wotsRaw ls := by
  have hlaw := reveal_sampleRem_law D hmono ls.v
  have h1 : ∀ v1, potG g D wotsRaw (upd v1) =
      (ls.checks.map fun ch =>
        Pr[fun p : SecretKey × CircuitVals => queryBadOSafe wotsRaw ch.1 ch.2.1 ch.2.2.1 ch.2.2.2 p.1 (g p.2) |
          sampleRem D sd' sw' v1]).sum +
        expectedValue (sampleRem D sd' sw' v1) (fun p => repPot (g p.2) ls.checks) := by
    intro v1; unfold potG staticPotG; obtain ⟨h1, h2, h3, h4⟩ := hupd v1; rw [h1, h2, h3, h4]
  simp_rw [h1]
  rw [expectedValue_add, expectedValue_list_sum, ← expectedValue_bind_eq, expectedValue_of_evalSPMF_eq hlaw]
  unfold potG staticPotG; congr 2
  refine List.map_congr_left fun ch _ => ?_
  rw [← probEvent_of_evalSPMF_eq hlaw, probEvent_bind_eq_tsum]; rfl

theorem lazySignStep_potG_eq (g : CircuitVals → CircuitVals) (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    {ls : LazySt} (hinv : LazyInv wotsRaw ls) (msg : Message) :
    expectedValue (lazySignStep D baseH prfMsg wotsRaw ls msg) (fun r => potG g D wotsRaw r.2) =
      potG g D wotsRaw ls := by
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
            exact expectedValue_potG_revealStep g D wotsRaw ls hmono _ (fun _ => ⟨rfl, rfl, rfl, rfl⟩)

theorem lazyQuery_potG_le {g : CircuitVals → CircuitVals} {D : Finset Query}
    {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256} (hch : ChargeOK g D wotsRaw) (baseH : Hash)
    {ls : LazySt} (hinv : LazyInv wotsRaw ls) (q : Query) :
    expectedValue (lazyQuery baseH wotsRaw ls q) (fun r => potG g D wotsRaw r.2) ≤
      potG g D wotsRaw ls +
        cMax * expectedValue (lazyQuery baseH wotsRaw ls q)
          (fun r => ((r.2.checks.length - ls.checks.length : Nat) : ℝ≥0∞)) := by
  classical
  unfold lazyQuery
  cases lazyAllowed wotsRaw ls q with
  | some ans => rw [expectedValue_pure_eq, expectedValue_pure_eq]; simp
  | none =>
    cases hmf : hMsgFrame q with
    | some rm => split_ifs <;> (rw [expectedValue_pure_eq, expectedValue_pure_eq]; simp [potG, staticPotG])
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
            potG g D wotsRaw { ls with
              seenCase2 := q :: ls.seenCase2
              cache := ls.cache.cacheQuery q y
              checks := (ls.sd, ls.sw, q, y) :: ls.checks } =
            Pr[fun p : SecretKey × CircuitVals => queryBadOSafe wotsRaw ls.sd ls.sw q y p.1 (g p.2) |
              sampleRem D ls.sd ls.sw ls.v] + staticPotG g D wotsRaw ls +
              expectedValue (sampleRem D ls.sd ls.sw ls.v)
                (fun p => repPot (g p.2) ((ls.sd, ls.sw, q, y) :: ls.checks)) := fun y => by
          unfold potG staticPotG; simp only [List.map_cons, List.sum_cons]
        simp_rw [hpot]
        rw [expectedValue_add, expectedValue_add, expectedValue_const_eq _ (probFailure_uniformSample (BitVec 256)),
          expectedValue_swap]
        have hnot : q ∉ ls.seenCase2 := (hinv.hcache q (by simp [hmf])).mp hca
        have hrep : expectedValue (sampleRem D ls.sd ls.sw ls.v) (fun p =>
              expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256))
                (fun y => repPot (g p.2) ((ls.sd, ls.sw, q, y) :: ls.checks))) ≤
            expectedValue (sampleRem D ls.sd ls.sw ls.v) (fun p => repPot (g p.2) ls.checks) + repCost q := by
          refine (expectedValue_mono_support _ fun p _ => repPot_step_le (g p.2) ls.checks ls.sd ls.sw q
            fun ch hch he => hnot (he ▸ hinv.hchk.1 ch hch)).trans ?_
          rw [expectedValue_add, expectedValue_const_eq _ (probFailure_sampleRem _ _ _ _)]
        have hq := hch ls.sd ls.sw hinv.hcons hinv.hsw ls.v q
        refine (add_le_add le_rfl hrep).trans ?_
        refine le_trans ?_ (add_le_add (le_refl (potG g D wotsRaw ls)) hq)
        unfold potG
        rw [show ∀ a b c d : ℝ≥0∞, a + b + (c + d) = b + c + (a + d) from fun a b c d => by ring]
        refine add_le_add le_rfl (add_le_add ?_ le_rfl)
        rw [probEvent_bind_eq_tsum]; unfold expectedValue
        refine ENNReal.tsum_le_tsum fun y => mul_le_mul' le_rfl ?_
        beta_reduce
        rw [probEvent_bind_eq_tsum, probEvent_eq_tsum_ite (sampleRem D ls.sd ls.sw ls.v)]
        refine le_of_eq (tsum_congr fun p => ?_)
        by_cases hp : queryBadOSafe wotsRaw ls.sd ls.sw q y p.1 (g p.2) <;> simp [hp, probEvent_pure]

theorem lazyRunHash_potG_le {α : Type} {g : CircuitVals → CircuitVals} {D : Finset Query}
    {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256} (hch : ChargeOK g D wotsRaw) (baseH : Hash)
    (prog : OracleComp HashSpec α) :
    ∀ ls, LazyInv wotsRaw ls →
      expectedValue (lazyRunHash baseH wotsRaw prog ls) (fun r => potG g D wotsRaw r.2) ≤
        potG g D wotsRaw ls +
          cMax * expectedValue (lazyRunHash baseH wotsRaw prog ls)
            (fun r => ((r.2.checks.length - ls.checks.length : Nat) : ℝ≥0∞)) := by
  induction prog using OracleComp.inductionOn with
  | pure a => intro ls _; simp [lazyRunHash, expectedValue_pure_eq]
  | query_bind q k ih =>
    intro ls hinv
    rw [lazyRunHash_query_bind, expectedValue_bind_eq, expectedValue_bind_eq]
    have hstep : expectedValue (lazyQuery baseH wotsRaw ls q)
        (fun u => expectedValue (lazyRunHash baseH wotsRaw (k u.1) u.2) (fun r => potG g D wotsRaw r.2)) ≤
      expectedValue (lazyQuery baseH wotsRaw ls q)
        (fun u => potG g D wotsRaw u.2 +
          cMax * expectedValue (lazyRunHash baseH wotsRaw (k u.1) u.2)
            (fun r => ((r.2.checks.length - u.2.checks.length : Nat) : ℝ≥0∞))) :=
      expectedValue_mono_support _ fun u hu => ih u.1 u.2 (lazyQuery_preserves_inv hinv q hu).1
    refine hstep.trans ?_
    rw [expectedValue_add, expectedValue_const_mul']
    calc expectedValue (lazyQuery baseH wotsRaw ls q) (fun u => potG g D wotsRaw u.2) +
          cMax * expectedValue (lazyQuery baseH wotsRaw ls q)
            (fun u => expectedValue (lazyRunHash baseH wotsRaw (k u.1) u.2)
              (fun r => ((r.2.checks.length - u.2.checks.length : Nat) : ℝ≥0∞)))
        ≤ (potG g D wotsRaw ls + cMax * expectedValue (lazyQuery baseH wotsRaw ls q)
            (fun u => ((u.2.checks.length - ls.checks.length : Nat) : ℝ≥0∞))) +
          cMax * expectedValue (lazyQuery baseH wotsRaw ls q)
            (fun u => expectedValue (lazyRunHash baseH wotsRaw (k u.1) u.2)
              (fun r => ((r.2.checks.length - u.2.checks.length : Nat) : ℝ≥0∞))) :=
          add_le_add (lazyQuery_potG_le hch baseH hinv q) le_rfl
      _ = potG g D wotsRaw ls + cMax *
          (expectedValue (lazyQuery baseH wotsRaw ls q)
            (fun u => ((u.2.checks.length - ls.checks.length : Nat) : ℝ≥0∞)) +
           expectedValue (lazyQuery baseH wotsRaw ls q)
            (fun u => expectedValue (lazyRunHash baseH wotsRaw (k u.1) u.2)
              (fun r => ((r.2.checks.length - u.2.checks.length : Nat) : ℝ≥0∞)))) := by ring
      _ ≤ potG g D wotsRaw ls + cMax *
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

theorem lazyInteract_potG_le {α : Type} {g : CircuitVals → CircuitVals} {D : Finset Query}
    {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256} (hch : ChargeOK g D wotsRaw) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (prog : OracleComp (World + SigningSpec M167Sizes) α) :
    ∀ rem srem ls, LazyInv wotsRaw ls →
      expectedValue (lazyInteract D baseH prfMsg wotsRaw prog rem srem ls) (fun r => potG g D wotsRaw r.2) ≤
        potG g D wotsRaw ls +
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
          refine (expectedValue_mono_support _ fun u hu =>
            ih u.1 (rem - 1) srem u.2 (lazyQuery_preserves_inv hinv hq hu).1).trans ?_
          rw [expectedValue_add, expectedValue_const_mul']
          calc _ ≤ (potG g D wotsRaw ls + cMax * expectedValue (lazyQuery baseH wotsRaw ls hq)
                  (fun u => ((u.2.checks.length - ls.checks.length : Nat) : ℝ≥0∞))) +
                cMax * expectedValue (lazyQuery baseH wotsRaw ls hq)
                  (fun u => expectedValue (lazyInteract D baseH prfMsg wotsRaw (k u.1) (rem - 1) srem u.2)
                    (fun r => ((r.2.checks.length - u.2.checks.length : Nat) : ℝ≥0∞))) :=
                add_le_add (lazyQuery_potG_le hch baseH hinv hq) le_rfl
            _ = potG g D wotsRaw ls + cMax *
                (expectedValue (lazyQuery baseH wotsRaw ls hq)
                  (fun u => ((u.2.checks.length - ls.checks.length : Nat) : ℝ≥0∞)) +
                 expectedValue (lazyQuery baseH wotsRaw ls hq)
                  (fun u => expectedValue (lazyInteract D baseH prfMsg wotsRaw (k u.1) (rem - 1) srem u.2)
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
        refine (expectedValue_mono_support _ fun u hu =>
          ih u.1 (rem - 1) (srem - 1) u.2 (lazySignStep_preserves_inv hinv msg hu).1).trans ?_
        rw [expectedValue_add, expectedValue_const_mul', lazySignStep_potG_eq g D baseH prfMsg wotsRaw hinv msg]
        refine add_le_add le_rfl (mul_le_mul' le_rfl (expectedValue_mono_support _ fun u hu => ?_))
        have hlenEq := (lazySignStep_preserves_inv hinv msg hu).2
        simp_rw [hlenEq]; exact le_rfl

theorem lazyFinal_potG_le {g : CircuitVals → CircuitVals} {D : Finset Query}
    {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256} (hch : ChargeOK g D wotsRaw) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (Q : Nat) (adv : Adversary M167Sizes) (v0 : CircuitVals) :
    expectedValue (lazyFinal D baseH prfMsg wotsRaw Q adv v0) (fun ls => potG g D wotsRaw ls) ≤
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
        | _ => pure u.2) (fun ls => potG g D wotsRaw ls) ≤
      potG g D wotsRaw u.2 +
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
        exact lazyRunHash_potG_le hch baseH _ ls1 hinv1
  refine (expectedValue_mono_support _ htail).trans ?_
  rw [expectedValue_add, expectedValue_const_mul']
  have hint := lazyInteract_potG_le hch baseH prfMsg (adv pk) Q (min Q LIFETIME)
    (initLazySt v0) (lazyInv_init wotsRaw v0)
  have hinit0 : potG g D wotsRaw (initLazySt v0) = 0 := by
    simp only [potG, staticPotG, initLazySt, repPot_nil, List.map_nil, List.sum_nil, zero_add]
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

/-! ### 5. Inner bound with a completion, factorization, and D1 -/

theorem inner_finalBadOSafe_leG {g : CircuitVals → CircuitVals} {D : Finset Query}
    (baseH : Hash) (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (hg : GoodCompletion wotsRaw g) (hch : ChargeOK g D wotsRaw)
    (Q : Nat) (adv : Adversary M167Sizes) (v0 : CircuitVals) :
    Pr[fun st => finalBadOSafe st = true | sampleRem D [] (fun _ => none) v0 >>= fun p =>
        (simulateQ shared (detachedFinalPure baseH ⟨p.1, g p.2, prfMsg, wotsRaw⟩ Q adv)).run' ∅] ≤
      cMax * expectedValue (sampleRem D [] (fun _ => none) v0 >>= fun p =>
        (simulateQ shared (detachedFinalPure baseH ⟨p.1, g p.2, prfMsg, wotsRaw⟩ Q adv)).run' ∅)
        (fun st => (otherCountO st : ℝ≥0∞)) := by
  have hc := lazyFinal_coupleG D baseH prfMsg wotsRaw hg Q adv v0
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
        sampleRem D ls.sd ls.sw ls.v >>= fun p => pure (reconstructDet ls p.1 (g p.2))] ≤
      expectedValue (lazyFinal D baseH prfMsg wotsRaw Q adv v0) (fun ls => potG g D wotsRaw ls) := by
    rw [probEvent_bind_eq_tsum]
    refine expectedValue_mono_support (lazyFinal D baseH prfMsg wotsRaw Q adv v0) fun ls hls => ?_
    have hinv := hInvFinal ls hls
    have h1 : Pr[fun st => finalBadOSafe st = true |
        sampleRem D ls.sd ls.sw ls.v >>= fun p => pure (reconstructDet ls p.1 (g p.2))] =
        Pr[fun p => finalBadOSafe (reconstructDet ls p.1 (g p.2)) = true | sampleRem D ls.sd ls.sw ls.v] :=
      (probEvent_comp_of_bind_eq (f := fun p : SecretKey × CircuitVals => reconstructDet ls p.1 (g p.2)) rfl _).symm
    rw [h1]
    exact (probEvent_mono fun p _ hp => finalBadOSafe_reconstructDet_imp hinv p.1 (g p.2) hp).trans
      (probEvent_bad_le_potG g D wotsRaw ls)
  have hReq : expectedValue (lazyFinal D baseH prfMsg wotsRaw Q adv v0 >>= fun ls =>
        sampleRem D ls.sd ls.sw ls.v >>= fun p => pure (reconstructDet ls p.1 (g p.2)))
        (fun st => (otherCountO st : ℝ≥0∞)) =
      expectedValue (lazyFinal D baseH prfMsg wotsRaw Q adv v0)
        (fun ls => (ls.checks.length : ℝ≥0∞)) := by
    rw [expectedValue_bind_eq]
    have hpt : ∀ ls ∈ support (lazyFinal D baseH prfMsg wotsRaw Q adv v0),
        expectedValue (sampleRem D ls.sd ls.sw ls.v >>= fun p => pure (reconstructDet ls p.1 (g p.2)))
          (fun st => (otherCountO st : ℝ≥0∞)) = (ls.checks.length : ℝ≥0∞) := by
      intro ls hls
      have hinv := hInvFinal ls hls
      rw [expectedValue_bind_eq]
      simp_rw [expectedValue_pure_eq, otherCountO_reconstructDet hinv]
      exact expectedValue_const_eq _ (probFailure_sampleRem _ _ _ _) _
    exact le_antisymm (expectedValue_mono_support _ fun ls h => (hpt ls h).le)
      (expectedValue_mono_support _ fun ls h => (hpt ls h).ge)
  rw [hReq]
  exact hLle.trans (lazyFinal_potG_le hch baseH prfMsg Q adv v0)

/-- PIS planted tables: completed M167 tables. -/
noncomputable def sampleFullSecretsPIS (D : Finset Query) : ProbComp (FullSecrets M_FTS M_WOTS) :=
  sampleFullSecrets M_FTS M_WOTS D >>= fun ω => pure (pisComplete F ω)

/-- The detached game's final-state law with PIS tables. -/
noncomputable def detachedWinStPIS (Q : Nat) (adv : Adversary M167Sizes) : ProbComp DetState :=
  sampleFullSecretsPIS F (allDomain Q adv) >>= fun ω =>
    (simulateQ shared (detachedFinal ω Q adv)).run' ∅

theorem detachedWinStPIS_eq_factor (Q : Nat) (adv : Adversary M167Sizes) :
    let D := allDomain Q adv
    let DH := D.filter (fun q => (hMsgFrame q).isSome)
    𝒮[detachedWinStPIS F Q adv] =
      𝒮[sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun prfMsg =>
        sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS) >>= fun wotsRaw =>
        tableDraw DH >>= fun gH =>
        initReveal D >>= fun v0 =>
        sampleRem D [] (fun _ => none) v0 >>= fun p =>
        (simulateQ shared (detachedFinalPure (extend DH ∅ gH)
          ⟨p.1, completeV F wotsRaw p.2, prfMsg, wotsRaw⟩ Q adv)).run' ∅] := by
  intro D DH
  set DO := D.filter (fun q => (hMsgFrame q).isNone)
  unfold detachedWinStPIS sampleFullSecretsPIS
  simp only [bind_assoc, pure_bind]
  have h1 : 𝒮[sampleFullSecrets M_FTS M_WOTS D >>= fun ω =>
      (simulateQ shared (detachedFinal (pisComplete F ω) Q adv)).run' ∅] =
      𝒮[sampleFullSecrets M_FTS M_WOTS D >>= fun ω =>
        tableDraw DH >>= fun gH =>
        (simulateQ shared (detachedFinalPure (extend DH ∅ gH) (pisComplete F ω) Q adv)).run' ∅] := by
    apply evalSPMF_bind_congr' _; intro ω
    rw [shared_eager _ D (footprint_detachedFinal_subset_allDomain (pisComplete F ω) Q adv) ∅]
    have hts := evalSPMF_bind_left (tableDraw_split_H D)
      (fun base => simulateQ (fixed base) (detachedFinal (pisComplete F ω) Q adv))
    simp only [bind_assoc, pure_bind] at hts
    rw [hts]
    apply evalSPMF_bind_congr' _; intro gH
    rw [shared_eager _ DO (footprint_detachedFinalPure_subset (extend DH ∅ gH) (pisComplete F ω) Q adv) ∅]
    apply evalSPMF_bind_congr' _; intro gO
    have hHagree : ∀ q, (hMsgFrame q).isSome → mergeHO D gH gO q = extend DH ∅ gH q :=
      fun q hq => by unfold mergeHO; rw [if_pos hq]
    rw [simulateQ_fixed_detachedFinal_eq_pure hHagree]
    have hOagree : ∀ {α : Type} (p : OracleComp World α),
        footprint p ⊆ DO →
        simulateQ (fixed (mergeHO D gH gO)) p = simulateQ (fixed (extend DO ∅ gO)) p := by
      intro α p hp
      refine simulateQ_fixed_congr_on_footprint p fun q hq => ?_
      have hqO : q ∈ DO := hp hq
      have hhn : ¬ (hMsgFrame q).isSome := by simpa using (Finset.mem_filter.mp hqO).2
      exact mergeHO_of_not_isSome D gH gO hhn
    exact congrArg evalSPMF (hOagree _ (footprint_detachedFinalPure_subset (extend DH ∅ gH) (pisComplete F ω) Q adv))
  rw [h1, evalSPMF_bind_left (sampleFullSecrets_factor D)]
  simp only [bind_assoc, pure_bind]
  apply evalSPMF_bind_congr' _; intro prfMsg
  apply evalSPMF_bind_congr' _; intro wotsRaw
  have hsw1 : ∀ v0, 𝒮[sampleRem D [] (fun _ => none) v0 >>= fun p =>
      tableDraw DH >>= fun gH =>
      (simulateQ shared (detachedFinalPure (extend DH ∅ gH)
        (pisComplete F ⟨p.1, p.2, prfMsg, wotsRaw⟩) Q adv)).run' ∅] =
      𝒮[tableDraw DH >>= fun gH => sampleRem D [] (fun _ => none) v0 >>= fun p =>
      (simulateQ shared (detachedFinalPure (extend DH ∅ gH)
        (pisComplete F ⟨p.1, p.2, prfMsg, wotsRaw⟩) Q adv)).run' ∅] :=
    fun v0 => evalSPMF_bind_bind_swap _ _ _
  trans 𝒮[initReveal D >>= fun v0 => tableDraw DH >>= fun gH => sampleRem D [] (fun _ => none) v0 >>= fun p =>
      (simulateQ shared (detachedFinalPure (extend DH ∅ gH)
        (pisComplete F ⟨p.1, p.2, prfMsg, wotsRaw⟩) Q adv)).run' ∅]
  · apply evalSPMF_bind_congr' _; intro v0; exact hsw1 v0
  · exact evalSPMF_bind_bind_swap _ _ _

/-- **D1 (WP5).** The site bill under PIS: same constant `cMax` as `detached_finalBadOSafe_le`. -/
theorem detached_finalBadOSafe_le_PIS (hskip : SkipRuleW) (adv : Adversary M167Sizes) (Q : Nat) :
    Pr[fun st => finalBadOSafe st = true | detachedWinStPIS F Q adv] ≤
      cMax * expectedValue (detachedWinStPIS F Q adv) (fun st => (otherCountO st : ℝ≥0∞)) := by
  have hSite : ∀ s : Site, s ∈ domSite (allDomain Q adv) :=
    fun s => (mem_listSite _ s).mp (mem_listSite_allDomain Q adv s)
  have hSeed : ∀ s : Seed, s ∈ domSeed (allDomain Q adv) :=
    fun s => (mem_listSeed _ s).mp (mem_listSeed_allDomain Q adv s)
  have hfac := detachedWinStPIS_eq_factor F Q adv
  rw [probEvent_of_evalSPMF_eq hfac, expectedValue_of_evalSPMF_eq hfac]
  refine probEvent_bind_le_const_mul_ev _ _ _ _ _ fun prfMsg _ => ?_
  refine probEvent_bind_le_const_mul_ev _ _ _ _ _ fun wotsRaw _ => ?_
  refine probEvent_bind_le_const_mul_ev _ _ _ _ _ fun gH _ => ?_
  refine probEvent_bind_le_const_mul_ev _ _ _ _ _ fun v0 _ => ?_
  exact inner_finalBadOSafe_leG _ prfMsg wotsRaw (goodCompletion_completeV F hskip wotsRaw)
    (chargeOK_completeV F hskip hSite hSeed wotsRaw) Q adv v0

end ShrincsGolfCandidate.M167_2832.Pis2
