import ShrincsGolfCandidate.M167_2832.BudgetsCapCore

/-!
# `M167_2832` skip rule B: counting core for capped-search failures (`SkipCount.lean`)

Under skip semantics B (`SKIP_K = 6`, capped continue) a layer block fails iff the pure capped
search `WotsSkip.searchSkipVal` on its `htMaxCtr l` answers returns `none`.  This file proves the
counting facts used by the completeness / cap budget, independently of the definition of `qq`:

* `searchSkipVal_congr`: the search reads only the counters `ctr, …, ctr + fuel - 1`;
* `searchSkipVal_none_split`: failure ⟹ no skip-valid answer in the block, or the first-good
  pattern `EB` with `SKIP_K + 1` skipped hits before the first skip-valid answer;
* `card_searchSkipVal_none_le`: per block, `#fail ≤ (fmS^R + (|A|/|G|)^(k+1)) · #all`
  (`card_fun_forall_dep` for exhaustion, `card_EB_le` for the cap);
* `card_layerSkipFail_le`: at a layer, `#fail ≤ qqB l · #all` with
  `qqB l = 2^-B_l + ((N_HTX - N_SKIP)/N_SKIP)^(SKIP_K + 1)` (the interface text of `qq` under B);
* `card_forall_blocks_le`: product over pairwise disjoint blocks (`card_and_indep`);
* `card_ge_k_bad_le`: the `k`-subset union bound for "at least `k` failing blocks".
-/

namespace ShrincsGolfCandidate.M167_2832.Budgets.SkipC

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Budgets
open scoped BigOperators ENNReal

/-! ### 1. Independence of events on disjoint coordinate sets -/

/-- If `P` reads `g` only on `T` and `R` only off `T`, then `#{P ∧ R} · #all = #{P} · #{R}`. -/
theorem card_and_indep {α V : Type} [Fintype α] [DecidableEq α] [Fintype V] (T : Finset α)
    (P R : (α → V) → Prop) [DecidablePred P] [DecidablePred R]
    (hP : ∀ g g' : α → V, (∀ x ∈ T, g x = g' x) → (P g ↔ P g'))
    (hR : ∀ g g' : α → V, (∀ x, x ∉ T → g x = g' x) → (R g ↔ R g')) :
    Fintype.card {g : α → V // P g ∧ R g} * Fintype.card (α → V) =
      Fintype.card {g : α → V // P g} * Fintype.card {g : α → V // R g} := by
  classical
  let e : (α → V) ≃ ({x // x ∈ T} → V) × ({x // x ∉ T} → V) :=
    Equiv.piEquivPiSubtypeProd (fun x => x ∈ T) (fun _ => V)
  have he1 : ∀ (a : {x // x ∈ T} → V) (b : {x // x ∉ T} → V) (x : α) (hx : x ∈ T),
      e.symm (a, b) x = a ⟨x, hx⟩ := by
    intro a b x hx; simp [e, Equiv.piEquivPiSubtypeProd, hx]
  have he2 : ∀ (a : {x // x ∈ T} → V) (b : {x // x ∉ T} → V) (x : α) (hx : x ∉ T),
      e.symm (a, b) x = b ⟨x, hx⟩ := by
    intro a b x hx; simp [e, Equiv.piEquivPiSubtypeProd, hx]
  let P' : ({x // x ∈ T} → V) → Prop := fun a => ∃ b, P (e.symm (a, b))
  let R' : ({x // x ∉ T} → V) → Prop := fun b => ∃ a, R (e.symm (a, b))
  have hPe : ∀ g, P g ↔ P' (e g).1 := by
    intro g; constructor
    · intro h; exact ⟨(e g).2, by rw [Prod.mk.eta, Equiv.symm_apply_apply]; exact h⟩
    · rintro ⟨b, hb⟩
      exact (hP _ _ (fun x hx => by rw [he1 _ _ x hx]; rfl)).mp hb
  have hRe : ∀ g, R g ↔ R' (e g).2 := by
    intro g; constructor
    · intro h; exact ⟨(e g).1, by rw [Prod.mk.eta, Equiv.symm_apply_apply]; exact h⟩
    · rintro ⟨a, ha⟩
      exact (hR _ _ (fun x hx => by rw [he2 _ _ x hx]; rfl)).mp ha
  have h1 : Fintype.card {g : α → V // P g ∧ R g} =
      Fintype.card {a // P' a} * Fintype.card {b // R' b} := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr ((e.subtypeEquiv (p := fun g => P g ∧ R g)
      (q := fun s => P' s.1 ∧ R' s.2) (fun g => by rw [hPe g, hRe g])).trans Equiv.subtypeProdEquivProd)
  have h2 : Fintype.card {g : α → V // P g} =
      Fintype.card {a // P' a} * Fintype.card ({x // x ∉ T} → V) := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr ((e.subtypeEquiv (p := fun g => P g) (q := fun s => P' s.1)
      (fun g => hPe g)).trans Equiv.prodSubtypeFstEquivSubtypeProd)
  have h3 : Fintype.card {g : α → V // R g} =
      Fintype.card {b // R' b} * Fintype.card ({x // x ∈ T} → V) := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr (((e.trans (Equiv.prodComm _ _)).subtypeEquiv (p := fun g => R g)
      (q := fun s => R' s.1) (fun g => hRe g)).trans Equiv.prodSubtypeFstEquivSubtypeProd)
  have h4 : Fintype.card (α → V) =
      Fintype.card ({x // x ∈ T} → V) * Fintype.card ({x // x ∉ T} → V) := by
    rw [← Fintype.card_prod]; exact Fintype.card_congr e
  rw [h1, h2, h3, h4]; ring

/-! ### 2. The capped search: locality and the failure split -/

/-- Skip-valid answer (the filtered decoder accepts it). -/
def GoodS {β : Type} (decode : BitVec 256 → Option β) (ok : β → Bool) (u : BitVec 256) : Prop :=
  (WotsSkip.filterOk decode ok u).isSome = true

/-- Not skip-valid. -/
def NoGoodS {β : Type} (decode : BitVec 256 → Option β) (ok : β → Bool) (u : BitVec 256) : Prop :=
  ¬ GoodS decode ok u

/-- Skipped hit: decoded by `decode` but rejected by `ok`. -/
def SkipS {β : Type} (decode : BitVec 256 → Option β) (ok : β → Bool) (u : BitVec 256) : Prop :=
  (decode u).isSome = true ∧ ¬ GoodS decode ok u

/-- `searchSkipVal` reads the answers only at the counters `ctr, …, ctr + fuel - 1`. -/
theorem searchSkipVal_congr {β : Type} (ans ans' : Nat → BitVec 256) (decode : BitVec 256 → Option β)
    (ok : β → Bool) : ∀ fuel ctr k, (∀ c, ctr ≤ c → c < ctr + fuel → ans c = ans' c) →
    WotsSkip.searchSkipVal ans decode ok fuel ctr k = WotsSkip.searchSkipVal ans' decode ok fuel ctr k := by
  intro fuel
  induction fuel with
  | zero => intro ctr k _; rfl
  | succ fuel ih =>
    intro ctr k h
    have h0 : ans ctr = ans' ctr := h ctr le_rfl (by omega)
    have h1 : ∀ c, ctr + 1 ≤ c → c < ctr + 1 + fuel → ans c = ans' c :=
      fun c hc1 hc2 => h c (by omega) (by omega)
    simp only [WotsSkip.searchSkipVal, h0]
    rcases decode (ans' ctr) with _ | v
    · exact ih (ctr + 1) k h1
    · dsimp only
      split
      · rfl
      · cases k with
        | zero => rfl
        | succ k' => exact ih (ctr + 1) k' h1

/-- **Failure split (B).** If the capped search fails, then either no answer in the block is
skip-valid, or the answers show the first-good pattern `EB` with `k + 1` skipped hits
(decoded, rejected by `ok`) before the first skip-valid answer. -/
theorem searchSkipVal_none_split {β : Type} (ans : Nat → BitVec 256) (decode : BitVec 256 → Option β)
    (ok : β → Bool) : ∀ fuel ctr k, WotsSkip.searchSkipVal ans decode ok fuel ctr k = none →
    (∀ c, ctr ≤ c → c < ctr + fuel → NoGoodS decode ok (ans c)) ∨
      EB (GoodS decode ok) (List.replicate (k + 1) (SkipS decode ok)) ((List.range' ctr fuel).map ans) := by
  intro fuel
  induction fuel with
  | zero => intro ctr k _; left; intro c h1 h2; omega
  | succ fuel ih =>
    intro ctr k h
    rw [List.range'_succ, List.map_cons]
    rcases hd : decode (ans ctr) with _ | v
    · have hstep : WotsSkip.searchSkipVal ans decode ok fuel (ctr + 1) k = none := by
        simpa only [WotsSkip.searchSkipVal, hd] using h
      have hG : NoGoodS decode ok (ans ctr) := by
        simp [NoGoodS, GoodS, WotsSkip.filterOk, hd]
      rcases ih (ctr + 1) k hstep with hl | hr
      · left; intro c hc1 hc2
        rcases Nat.eq_or_lt_of_le hc1 with rfl | hlt
        · exact hG
        · exact hl c hlt (by omega)
      · right
        rw [List.replicate_succ] at hr ⊢
        simp only [EB, EBaux] at hr ⊢
        exact Or.inr ⟨hG, hr⟩
    · by_cases hv : ok v = true
      · exfalso
        have hsome : WotsSkip.searchSkipVal ans decode ok (fuel + 1) ctr k = some (ctr, v) := by
          simp [WotsSkip.searchSkipVal, hd, hv]
        rw [hsome] at h; exact Option.some_ne_none _ h
      · have hG : NoGoodS decode ok (ans ctr) := by
          simp [NoGoodS, GoodS, WotsSkip.filterOk, hd, hv]
        have hA : SkipS decode ok (ans ctr) := ⟨by simp [hd], hG⟩
        cases k with
        | zero =>
          right
          simp only [List.replicate_succ, List.replicate_zero, EB, EBaux]
          exact Or.inl ⟨hA, trivial⟩
        | succ k' =>
          have hstep : WotsSkip.searchSkipVal ans decode ok fuel (ctr + 1) k' = none := by
            simpa [WotsSkip.searchSkipVal, hd, hv] using h
          rcases ih (ctr + 1) k' hstep with hl | hr
          · left; intro c hc1 hc2
            rcases Nat.eq_or_lt_of_le hc1 with rfl | hlt
            · exact hG
            · exact hl c hlt (by omega)
          · right
            rw [List.replicate_succ]
            simp only [EB, EBaux]
            exact Or.inl ⟨hA, hr⟩

/-! ### 3. Per-block count -/

open Classical in
/-- **Per-block count.** For a block of `R` distinct queries `qf 0, …, qf (R-1)`, the answer
tables on which the capped search fails are at most a `fmS^R + (|A|/|G|)^(k+1)` fraction, where
`G` = skip-valid answers, `A` = skipped hits and `fmS = failMass (filterOk decode ok)`. -/
theorem card_searchSkipVal_none_le {α β : Type} [Fintype α] [DecidableEq α] (R : Nat) (qf : Nat → α)
    (hinj : ∀ c c', c < R → c' < R → qf c = qf c' → c = c')
    (decode : BitVec 256 → Option β) (ok : β → Bool) (k : Nat)
    (hG : Fintype.card {u : BitVec 256 // GoodS decode ok u} ≠ 0) :
    (Fintype.card {g : α → BitVec 256 //
        WotsSkip.searchSkipVal (fun c => g (qf c)) decode ok R 0 k = none} : ENNReal) ≤
      (failMass (WotsSkip.filterOk decode ok) ^ R +
        ((Fintype.card {u : BitVec 256 // SkipS decode ok u} : ENNReal) /
          (Fintype.card {u : BitVec 256 // GoodS decode ok u} : ENNReal)) ^ (k + 1)) *
        Fintype.card (α → BitVec 256) := by
  let qs : List α := (List.range R).map qf
  have hnd : qs.Nodup := by
    apply List.Nodup.map_on _ (List.nodup_range)
    intro c hc c' hc' h
    exact hinj c c' (List.mem_range.mp hc) (List.mem_range.mp hc') h
  have hmap : ∀ g : α → BitVec 256, (List.range' 0 R).map (fun c => g (qf c)) = qs.map g := by
    intro g
    simp only [qs, List.map_map, List.range_eq_range']
    rfl
  let T : Finset α := (Finset.range R).image qf
  have hTcard : T.card = R := by
    simp only [T]
    rw [Finset.card_image_of_injOn]
    · simp
    · intro c hc c' hc' h
      exact hinj c c' (Finset.mem_range.mp hc) (Finset.mem_range.mp hc') h
  have hsub : Fintype.card {g : α → BitVec 256 //
        WotsSkip.searchSkipVal (fun c => g (qf c)) decode ok R 0 k = none} ≤
      Fintype.card {g : α → BitVec 256 // ∀ x ∈ T, NoGoodS decode ok (g x)} +
      Fintype.card {g : α → BitVec 256 //
        EB (GoodS decode ok) (List.replicate (k + 1) (SkipS decode ok)) (qs.map g)} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype]
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro g hg
    rw [Finset.mem_filter] at hg
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases searchSkipVal_none_split (fun c => g (qf c)) decode ok R 0 k hg.2 with hl | hr
    · left
      refine ⟨Finset.mem_univ _, ?_⟩
      intro x hx
      simp only [T, Finset.mem_image, Finset.mem_range] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      exact hl c (Nat.zero_le _) (by omega)
    · right
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hmap]; exact hr
  have hL : (Fintype.card {g : α → BitVec 256 // ∀ x ∈ T, NoGoodS decode ok (g x)} : ENNReal) =
      failMass (WotsSkip.filterOk decode ok) ^ R * Fintype.card (α → BitVec 256) := by
    have hcf := card_fun_forall_dep T (fun (_ : α) (u : BitVec 256) => NoGoodS decode ok u)
    rw [Finset.prod_const, hTcard] at hcf
    have hfm : failMass (WotsSkip.filterOk decode ok) =
        (Fintype.card {u : BitVec 256 // NoGoodS decode ok u} : ENNReal) / 2 ^ 256 := by
      have hc : Fintype.card {u : BitVec 256 // WotsSkip.filterOk decode ok u = none} =
          Fintype.card {u : BitVec 256 // NoGoodS decode ok u} :=
        Fintype.card_congr (Equiv.subtypeEquivRight (fun u => by
          simp only [NoGoodS, GoodS]
          cases WotsSkip.filterOk decode ok u <;> simp))
      rw [failMass_eq_card_subtype, hc]
    rw [hfm]
    exact hcf
  have hR : (Fintype.card {g : α → BitVec 256 //
        EB (GoodS decode ok) (List.replicate (k + 1) (SkipS decode ok)) (qs.map g)} : ENNReal) ≤
      ((Fintype.card {u : BitVec 256 // SkipS decode ok u} : ENNReal) /
          (Fintype.card {u : BitVec 256 // GoodS decode ok u} : ENNReal)) ^ (k + 1) *
        Fintype.card (α → BitVec 256) := by
    have h := card_EB_le (GoodS decode ok) hG qs hnd (List.replicate (k + 1) (SkipS decode ok)) (by
        intro A' hA' u hu
        rw [List.eq_of_mem_replicate hA'] at hu
        exact hu.2)
    rw [List.map_replicate, List.prod_replicate] at h
    exact h
  calc (Fintype.card {g : α → BitVec 256 //
          WotsSkip.searchSkipVal (fun c => g (qf c)) decode ok R 0 k = none} : ENNReal)
      ≤ (Fintype.card {g : α → BitVec 256 // ∀ x ∈ T, NoGoodS decode ok (g x)} : ENNReal) +
          (Fintype.card {g : α → BitVec 256 //
            EB (GoodS decode ok) (List.replicate (k + 1) (SkipS decode ok)) (qs.map g)} : ENNReal) := by
        exact_mod_cast hsub
    _ ≤ _ := add_le_add (le_of_eq hL) hR
    _ = _ := by ring

/-! ### 4. Layer numerics (S 2812 row): the per-block failure fraction is at most `qqB l` -/

/-- The value of `qq` under skip rule B (MAIN BUDGETS interface text, LOG.main 01:20Z). -/
noncomputable def qqB (l : Nat) : ENNReal :=
  ((2 : ENNReal) ^ htPrBits l)⁻¹ +
    (((N_HTX l - WotsSkip.N_SKIP l : Nat) : ENNReal) / (WotsSkip.N_SKIP l : ENNReal)) ^ (WotsSkip.SKIP_K + 1)

open Classical in
/-- **Per-block bound at layer `l`** (target carry `c`): at most a `qqB l` fraction of the answer
tables make the capped search over `htMaxCtr l` distinct queries fail. -/
theorem card_layerSkipFail_le {α : Type} [Fintype α] [DecidableEq α] {l : Nat} (hl : l < D_LAYERS)
    (c : Nat) (hc : c < htCarryT l) (qf : Nat → α)
    (hinj : ∀ i j, i < htMaxCtr l → j < htMaxCtr l → qf i = qf j → i = j) :
    (Fintype.card {g : α → BitVec 256 // WotsSkip.searchSkipVal (fun i => g (qf i))
        (decodeHWotsTarget l c) (WotsSkip.skipOK l) (htMaxCtr l) 0 WotsSkip.SKIP_K = none} : ENNReal) ≤
      qqB l * Fintype.card (α → BitVec 256) := by
  have hGcard : Fintype.card {u : BitVec 256 // GoodS (decodeHWotsTarget l c) (WotsSkip.skipOK l) u} =
      K_HIT_144 * WotsSkip.N_SKIP l * 2 ^ 112 := by
    rw [Fintype.card_subtype]
    have h0 := WotsSkip.card_decodeHWotsTargetS_some l c hc
    convert h0 using 3
    exact Iff.rfl
  have hHcard : (Finset.univ.filter fun u : BitVec 256 => (decodeHWotsTarget l c u).isSome = true).card =
      K_HIT_144 * N_HTX l * 2 ^ 112 := card_decodeHWotsTarget_some l c hc
  have hAcard : Fintype.card {u : BitVec 256 // SkipS (decodeHWotsTarget l c) (WotsSkip.skipOK l) u} =
      (N_HTX l - WotsSkip.N_SKIP l) * (K_HIT_144 * 2 ^ 112) := by
    have hsubGH : (Finset.univ.filter fun u : BitVec 256 =>
        GoodS (decodeHWotsTarget l c) (WotsSkip.skipOK l) u) ⊆
        (Finset.univ.filter fun u : BitVec 256 => (decodeHWotsTarget l c u).isSome = true) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact WotsSkip.decodeHWotsTargetS_isSome_le hu
    have hG' : (Finset.univ.filter fun u : BitVec 256 =>
        GoodS (decodeHWotsTarget l c) (WotsSkip.skipOK l) u).card =
        K_HIT_144 * WotsSkip.N_SKIP l * 2 ^ 112 := by
      rw [← Fintype.card_subtype]; exact hGcard
    have hset : (Finset.univ.filter fun u : BitVec 256 =>
        SkipS (decodeHWotsTarget l c) (WotsSkip.skipOK l) u) =
        (Finset.univ.filter fun u : BitVec 256 => (decodeHWotsTarget l c u).isSome = true) \
        (Finset.univ.filter fun u : BitVec 256 => GoodS (decodeHWotsTarget l c) (WotsSkip.skipOK l) u) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      exact Iff.rfl
    rw [Fintype.card_subtype, hset, Finset.card_sdiff_of_subset hsubGH, hHcard, hG']
    rw [Nat.sub_mul]; ring_nf
  have hNs : 0 < WotsSkip.N_SKIP l := WotsSkip.nSkip_pos l
  have hG0 : Fintype.card {u : BitVec 256 // GoodS (decodeHWotsTarget l c) (WotsSkip.skipOK l) u} ≠ 0 := by
    rw [hGcard]
    exact (Nat.mul_pos (Nat.mul_pos (by unfold K_HIT_144; norm_num) hNs) (pow_pos (by norm_num) _)).ne'
  refine (card_searchSkipVal_none_le (htMaxCtr l) qf hinj _ _ _ hG0).trans ?_
  refine mul_le_mul' ?_ le_rfl
  unfold qqB
  refine add_le_add ?_ (le_of_eq ?_)
  · rw [failMass_decodeHWotsTargetS_eq l c hc, ← ENNReal.ofReal_pow (fmSR_nonneg l)]
    have h2 : ENNReal.ofReal (((1 : ℝ) / 2) ^ htPrBits l) = ((2 : ENNReal) ^ htPrBits l)⁻¹ := by
      rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat, ENNReal.inv_pow]
    rw [← h2]
    exact ENNReal.ofReal_le_ofReal (fmSR_pow_le hl)
  · rw [hAcard, hGcard]
    have e : K_HIT_144 * WotsSkip.N_SKIP l * 2 ^ 112 = WotsSkip.N_SKIP l * (K_HIT_144 * 2 ^ 112) := by ring
    rw [e, Nat.cast_mul (N_HTX l - WotsSkip.N_SKIP l) (K_HIT_144 * 2 ^ 112),
      Nat.cast_mul (WotsSkip.N_SKIP l) (K_HIT_144 * 2 ^ 112)]
    have hc0 : ((K_HIT_144 * 2 ^ 112 : Nat) : ENNReal) ≠ 0 := by
      have : 0 < K_HIT_144 * 2 ^ 112 := by unfold K_HIT_144; positivity
      exact_mod_cast this.ne'
    have hct : ((K_HIT_144 * 2 ^ 112 : Nat) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [ENNReal.mul_div_mul_right _ _ hc0 hct]

/-! ### 5. Products over disjoint blocks and the `k`-subset union bound -/

open Classical in
/-- **Product over disjoint blocks.** If each block predicate `P i` reads `g` only on `Q i`, the
`Q i` are pairwise disjoint on `S`, and each `P i` holds on at most a `w i` fraction, then all of
them hold on at most a `∏ w i` fraction. -/
theorem card_forall_blocks_le {α ι : Type} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (Q : ι → Finset α) (P : ι → (α → BitVec 256) → Prop) (w : ι → ENNReal) :
    ∀ S : Finset ι, (∀ i ∈ S, ∀ (g g' : α → BitVec 256), (∀ x ∈ Q i, g x = g' x) → (P i g ↔ P i g')) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (Q i) (Q j)) →
      (∀ i ∈ S, (Fintype.card {g : α → BitVec 256 // P i g} : ENNReal) ≤
        w i * Fintype.card (α → BitVec 256)) →
      (Fintype.card {g : α → BitVec 256 // ∀ i ∈ S, P i g} : ENNReal) ≤
        (∏ i ∈ S, w i) * Fintype.card (α → BitVec 256) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ _ _
    simp only [Finset.prod_empty, one_mul]
    exact_mod_cast Fintype.card_subtype_le _
  | @insert i S hi ih =>
    intro hP hdisj hw
    have hP' : ∀ a ∈ S, ∀ (g g' : α → BitVec 256), (∀ x ∈ Q a, g x = g' x) → (P a g ↔ P a g') :=
      fun a ha => hP a (Finset.mem_insert_of_mem ha)
    have hdisj' : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (Q a) (Q b) := fun a ha b hb hab =>
      hdisj a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab
    have ih' := ih hP' hdisj' (fun j hj => hw j (Finset.mem_insert_of_mem hj))
    have hwi := hw i (Finset.mem_insert_self i S)
    have hind := card_and_indep (Q i) (P i) (fun g => ∀ j ∈ S, P j g) (hP i (Finset.mem_insert_self i S)) (by
      intro g g' hgg'
      refine forall₂_congr fun j hj => hP' j hj g g' (fun x hx => hgg' x ?_)
      intro hxi
      have hne : i ≠ j := fun h => hi (h ▸ hj)
      exact Finset.disjoint_left.mp
        (hdisj i (Finset.mem_insert_self i S) j (Finset.mem_insert_of_mem hj) hne) hxi hx)
    have heq : Fintype.card {g : α → BitVec 256 // ∀ j ∈ insert i S, P j g} =
        Fintype.card {g : α → BitVec 256 // P i g ∧ ∀ j ∈ S, P j g} :=
      Fintype.card_congr (Equiv.subtypeEquivRight (fun g => Finset.forall_mem_insert _ _ _))
    rw [heq, Finset.prod_insert hi]
    have hT0 : (Fintype.card (α → BitVec 256) : ENNReal) ≠ 0 := card_fun_ne_zero α
    have hTt : (Fintype.card (α → BitVec 256) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    refine (ENNReal.mul_le_mul_iff_left hT0 hTt).mp ?_
    calc (Fintype.card {g : α → BitVec 256 // P i g ∧ ∀ j ∈ S, P j g} : ENNReal) *
          Fintype.card (α → BitVec 256)
        = (Fintype.card {g : α → BitVec 256 // P i g} : ENNReal) *
            Fintype.card {g : α → BitVec 256 // ∀ j ∈ S, P j g} := by exact_mod_cast hind
      _ ≤ (w i * Fintype.card (α → BitVec 256)) * ((∏ j ∈ S, w j) * Fintype.card (α → BitVec 256)) :=
          mul_le_mul' hwi ih'
      _ = w i * (∏ j ∈ S, w j) * Fintype.card (α → BitVec 256) * Fintype.card (α → BitVec 256) := by ring

open Classical in
/-- **At least `k` failing blocks.** Union bound over the `k`-subsets of `range n`, each bounded by
`card_forall_blocks_le`. -/
theorem card_ge_k_bad_le {α : Type} [Fintype α] [DecidableEq α] (n k : Nat) (Q : Nat → Finset α)
    (hdisj : ∀ x y, x < n → y < n → x ≠ y → Disjoint (Q x) (Q y))
    (P : Nat → (α → BitVec 256) → Prop)
    (hP : ∀ x, x < n → ∀ (g g' : α → BitVec 256), (∀ q ∈ Q x, g q = g' q) → (P x g ↔ P x g'))
    (w : ENNReal)
    (hw : ∀ x, x < n → (Fintype.card {g : α → BitVec 256 // P x g} : ENNReal) ≤
      w * Fintype.card (α → BitVec 256))
    (bs : (α → BitVec 256) → Finset Nat) (hbs : ∀ g x, x ∈ bs g ↔ x < n ∧ P x g) :
    ((Finset.univ.filter fun g : α → BitVec 256 => k ≤ (bs g).card).card : ENNReal) ≤
      (n.choose k : ENNReal) * w ^ k * Fintype.card (α → BitVec 256) := by
  have hsub : (Finset.univ.filter fun g : α → BitVec 256 => k ≤ (bs g).card) ⊆
      ((Finset.range n).powersetCard k).biUnion
        (fun S => Finset.univ.filter fun g : α → BitVec 256 => ∀ x ∈ S, P x g) := by
    intro g hg
    rw [Finset.mem_filter] at hg
    obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hg.2
    rw [Finset.mem_biUnion]
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨fun x hx => Finset.mem_range.mpr ((hbs g x).mp (hS hx)).1, hcard⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ((hbs g x).mp (hS hx)).2⟩⟩
  have hSbound : ∀ S ∈ (Finset.range n).powersetCard k,
      ((Finset.univ.filter fun g : α → BitVec 256 => ∀ x ∈ S, P x g).card : ENNReal) ≤
        w ^ k * Fintype.card (α → BitVec 256) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    have h := card_forall_blocks_le Q P (fun _ => w) S
      (fun x hx => hP x (Finset.mem_range.mp (hS.1 hx)))
      (fun x hx y hy hxy => hdisj x y (Finset.mem_range.mp (hS.1 hx)) (Finset.mem_range.mp (hS.1 hy)) hxy)
      (fun x hx => hw x (Finset.mem_range.mp (hS.1 hx)))
    rw [Finset.prod_const, hS.2] at h
    rw [← Fintype.card_subtype (p := fun g : α → BitVec 256 => ∀ x ∈ S, P x g)]
    exact h
  calc ((Finset.univ.filter fun g : α → BitVec 256 => k ≤ (bs g).card).card : ENNReal)
      ≤ ((((Finset.range n).powersetCard k).biUnion
          (fun S => Finset.univ.filter fun g : α → BitVec 256 => ∀ x ∈ S, P x g)).card : ENNReal) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ S ∈ (Finset.range n).powersetCard k,
          ((Finset.univ.filter fun g : α → BitVec 256 => ∀ x ∈ S, P x g).card : ENNReal) := by
        rw [← Nat.cast_sum]; exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ (Finset.range n).powersetCard k, w ^ k * Fintype.card (α → BitVec 256) :=
        Finset.sum_le_sum hSbound
    _ = (n.choose k : ENNReal) * w ^ k * Fintype.card (α → BitVec 256) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_range, mul_assoc]

end ShrincsGolfCandidate.M167_2832.Budgets.SkipC
