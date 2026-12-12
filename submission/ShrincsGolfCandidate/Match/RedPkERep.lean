import ShrincsGolfCandidate.Match.RedPkFPrice
import ShrincsGolfCandidate.Match.RedPkC2

/-!
# Price of a doubled leaf (`PkERep.lean`)

Port of `S2795/RedBillRep.lean` onto the Match plant. The potential `repPot` (one `RepeatCore` potential per doubled leaf) is `0` at the
start, at least `1` once a first call and a recorded second call hit the leaf (`one_le_repPot`, for records with distinct queries), and a
fresh answer raises it by at most `repCost` on average (`repPot_step_le`), which `query_price` already contains. With every layer single
there is no doubled leaf and the potential is `0`.
-/

namespace ShrincsGolfCandidate.S2769.Red.PkE

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel
open ShrincsGolfCandidate.M167_2832
open scoped ENNReal

/-! ### Records -/

theorem repLookup_mem : ∀ {rm : List (MidN × BitVec 256 × BitVec 256)} {m : MidN} {x z : BitVec 256}, repLookup rm m x = some z → (m, x, z) ∈ rm
  | [], _, _, _, h => by cases h
  | (a, b, c) :: rm, m, x, z, h => by
    unfold repLookup at h
    rcases h1 : repLookup rm m x with _ | y
    · rw [h1, Option.none_or] at h
      split_ifs at h with he
      cases h; obtain ⟨rfl, rfl⟩ := he
      exact List.mem_cons_self
    · rw [h1, Option.some_or] at h
      cases h; exact List.mem_cons_of_mem _ (repLookup_mem h1)

theorem repLookup_isSome : ∀ {rm : List (MidN × BitVec 256 × BitVec 256)} {m : MidN} {x z : BitVec 256}, (m, x, z) ∈ rm → (repLookup rm m x).isSome
  | [], _, _, _, h => by cases h
  | (a, b, c) :: rm, m, x, z, h => by
    unfold repLookup
    rcases h1 : repLookup rm m x with _ | y
    · rw [Option.none_or]
      rcases List.mem_cons.1 h with e | h
      · simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        rw [if_pos ⟨rfl, rfl⟩]; rfl
      · have := repLookup_isSome h; rw [h1] at this; cases this
    · rw [Option.some_or]; rfl

theorem repLookup_cons_old {rm : List (MidN × BitVec 256 × BitVec 256)} {m : MidN} {x : BitVec 256} (e : MidN × BitVec 256 × BitVec 256)
    (h : (repLookup rm m x).isSome) : repLookup (e :: rm) m x = repLookup rm m x := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
  show (repLookup rm m x).or _ = _
  rw [hy, Option.some_or]

theorem repLookup_cons_ne {rm : List (MidN × BitVec 256 × BitVec 256)} {m m' : MidN} {x x' y : BitVec 256} (h : ¬ (m = m' ∧ x = x')) :
    repLookup ((m, x, y) :: rm) m' x' = repLookup rm m' x' := by
  show (repLookup rm m' x').or (if m = m' ∧ x = x' then some y else none) = _
  rw [if_neg h, Option.or_none]

theorem repLookup_cons_new {rm : List (MidN × BitVec 256 × BitVec 256)} {m : MidN} {x y : BitVec 256} (h : repLookup rm m x = none) :
    repLookup ((m, x, y) :: rm) m x = some y := by
  show (repLookup rm m x).or (if m = m ∧ x = x then some y else none) = _
  rw [h, Option.none_or, if_pos ⟨rfl, rfl⟩]

theorem mem_repMidOf {checks : List Check} {m : MidN} {x z : BitVec 256} (h : (m, x, z) ∈ repMidOf checks) :
    ∃ ch ∈ checks, ch.2.2.1 = Scheme.Fold.wireLeaf2 m.1.1.val m.2.1.val m.2.2.val x ∧ ch.2.2.2 = z := by
  obtain ⟨ch, hmem, hst⟩ := List.mem_filterMap.1 h
  unfold repMidStep at hst
  obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.1 hst
  obtain ⟨rfl, rfl, rfl⟩ : p.1 = m ∧ p.2 = x ∧ ch.2.2.2 = z := by simpa using he
  exact ⟨ch, hmem, PkACD.leafFrame_spec hp, rfl⟩

open Classical in
theorem mem_firstSet {m : MidN} {checks : List Check} {y : BitVec 256} : y ∈ firstSet m checks ↔ (m, y) ∈ repFirstOf checks := by
  unfold firstSet
  rw [List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨⟨t, z⟩, hm, h⟩
    dsimp only at h
    split_ifs at h with ht
    · cases h; subst ht; exact hm
  · exact fun h => ⟨(m, y), h, if_pos rfl⟩

/-! ### Parameters -/

theorem fr_two_pow_eq (j : Nat) : fr 1 (2 ^ j) = ((1 / 2 ^ j : NNReal) : ℝ≥0∞) := by
  unfold fr
  rw [Nat.cast_one, one_div, one_div, RepeatCore.cast_two_pow_inv]

theorem card256_cast : (Fintype.card (BitVec 256) : ℝ≥0∞) = 2 ^ 256 := by
  rw [RepeatCore.cast_card256, ENNReal.coe_pow]; rfl

theorem two_nRep : ((1 + 1 : Nat) : ℝ≥0∞) * nRep = nM + nM := by
  rw [nRep_eq, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

theorem two_nRep_le : ((1 + 1 : Nat) : ℝ≥0∞) * nRep ≤ ((1 / 2 ^ 121 : NNReal) : ℝ≥0∞) := by
  rw [two_nRep, ← fr_two_pow_eq]; unfold nM
  repeat rw [fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

theorem repParams_ok (w : Plant) (m : MidN) : (repParams w m).Ok := by
  classical
  unfold repParams
  refine RepeatCore.params256_ok (by norm_num) ?_ two_nRep_le
  rw [two_nRep]
  have h := (mass_site m.site (siteRed m.site (w.av m.site))).trans (PkF.siteMass_le m.site)
  rw [probEvent_uniformSample, card256_cast, ENNReal.div_le_iff (by positivity) (by finiteness)] at h
  convert h

theorem repParams_charge_le (w : Plant) (m : MidN) : (repParams w m).charge ≤ mRep :=
  (RepeatCore.params256_charge_le _ _ _ _).trans (add_le_add le_rfl (fr_two_pow_eq 184).ge)

/-! ### The potential at the end -/

/-- **A hit of a doubled leaf** costs the potential, for records with distinct queries. -/
theorem one_le_repPot {w : Plant} {checks : List Check} (hn : (checks.map fun ch => ch.2.2.1).Nodup) (h : RepHit w checks) :
    1 ≤ repPot w checks := by
  classical
  obtain ⟨m, ch, hch, h1, h2⟩ := h
  refine le_trans (RepeatCore.Params.one_le_Phi_of_won ?_)
    (ENNReal.le_tsum (f := fun m => (repParams w m).Phi (firstSet m checks) (midOf w (repMidOf checks) m)) m)
  refine ⟨ch.2.2.2, mem_firstSet.2 (List.mem_filterMap.2 ⟨ch, hch, h1⟩), ?_⟩
  have honest : ch.2.2.2 = w.mid m → ∃ z ∈ (repParams w m).T, RepeatCore.endOf (midOf w (repMidOf checks) m) (repParams w m).n ch.2.2.2 = (0, z) := fun e =>
    ⟨w.av m.site, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩,
      (RepeatCore.endOf_some (r := 0) (y := w.av m.site) (by unfold midOf; rw [if_pos rfl, if_pos e])).trans rfl⟩
  rcases h2 with e | ⟨ch', hch', hl, hz⟩
  · exact honest e
  by_cases e : ch.2.2.2 = w.mid m
  · exact honest e
  have hm : (m, ch.2.2.2, ch'.2.2.2) ∈ repMidOf checks := List.mem_filterMap.2 ⟨ch', hch', by unfold repMidStep; rw [hl]; rfl⟩
  obtain ⟨z, hz'⟩ := Option.isSome_iff_exists.1 (repLookup_isSome hm)
  have ez : z = ch'.2.2.2 := by
    obtain ⟨c1, m1, q1, a1⟩ := mem_repMidOf (repLookup_mem hz')
    obtain ⟨c2, m2, q2, a2⟩ := mem_repMidOf hm
    have := List.inj_on_of_nodup_map hn m1 m2 (q1.trans q2.symm)
    rw [← a1, ← a2, this]
  refine ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [ez]; exact hz⟩, ?_⟩
  exact (RepeatCore.endOf_some (r := 0) (y := z) (by unfold midOf; rw [if_pos rfl, if_neg e]; exact hz')).trans rfl

theorem repPot_nil (w : Plant) : repPot w [] = 0 := by
  classical
  unfold repPot
  refine ENNReal.tsum_eq_zero.mpr fun m => ?_
  have h1 : firstSet m [] = ∅ := rfl
  have h2 : (repParams w m).keys (midOf w (repMidOf []) m) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr ?_
    rintro ⟨r, x⟩ - ⟨hp, hne⟩
    apply hp
    unfold midOf
    split_ifs with hr hx
    · exact absurd hx hne
    · rfl
    · rfl
  simp [RepeatCore.Params.Phi, RepeatCore.Params.mainPot, RepeatCore.Params.ledger, h1, h2]

/-! ### One fresh answer -/

theorem expectedValue_const_eq {α : Type} (m : ProbComp α) (hm : Pr[⊥ | m] = 0) (c : ℝ≥0∞) :
    expectedValue m (fun _ => c) = c := by
  unfold expectedValue
  rw [ENNReal.tsum_mul_right, tsum_probOutput_eq_sub, hm, tsub_zero, one_mul]

/-- If one fresh answer changes only the term of `m`, by at most `c` on average, so does the sum. -/
theorem avg_tsum_le (f : BitVec 256 → MidN → ℝ≥0∞) (g : MidN → ℝ≥0∞) (m : MidN) (c : ℝ≥0∞)
    (hne : ∀ y t, t ≠ m → f y t = g t)
    (hs : expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun y => f y m) ≤ g m + c) :
    expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun y => ∑' t, f y t) ≤ (∑' t, g t) + c := by
  classical
  have hswap : expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun y => ∑' t, f y t) =
      ∑' t, expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun y => f y t) := by
    unfold expectedValue
    simp_rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_comm
  rw [hswap, ← tsum_ite_eq m (fun _ => c), ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun t => ?_
  by_cases ht : t = m
  · subst ht; rw [if_pos rfl]; exact hs
  · rw [if_neg ht, add_zero]
    simp_rw [hne _ t ht]
    exact (expectedValue_const_eq _ (probFailure_uniformSample (BitVec 256)) _).le

/-- **Drift of the repeat potential**, for every fixed plant. -/
theorem repPot_step_le (w : Plant) (checks : List Check) (sd : List GoodDigest) (sw : Words) (q : Query) :
    expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun y => repPot w ((sd, sw, q, y) :: checks)) ≤ repPot w checks + repCost q := by
  classical
  have hconst : (∀ y, repFirstStep (sd, sw, q, y) = none) → (∀ y, repMidStep (sd, sw, q, y) = none) →
      expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun y => repPot w ((sd, sw, q, y) :: checks)) = repPot w checks := fun h1 h2 => by
    have : ∀ y, repPot w ((sd, sw, q, y) :: checks) = repPot w checks := fun y => by
      unfold repPot firstSet repFirstOf repMidOf
      rw [List.filterMap_cons_none (h1 y), List.filterMap_cons_none (h2 y)]
    simp_rw [this]
    exact expectedValue_const_eq _ (probFailure_uniformSample (BitVec 256)) _
  unfold repCost
  cases hfr : frame q with
  | some sxs =>
    rcases sxs with ⟨s, xs⟩
    have hl := PkACD.leafFrame_of_frame (q := q) (by rw [hfr]; rfl)
    have h2 : ∀ y, repMidStep (sd, sw, q, y) = none := fun y => by simp [repMidStep, hl]
    dsimp only
    rcases ho : MidN.ofSite s with _ | m
    · exact (hconst (fun y => by simp [repFirstStep, hfr, ho]) h2).le.trans le_self_add
    · obtain rfl := MidN.site_of ho
      have hc : siteRep m.site = mRep := by
        obtain ⟨⟨l, hd⟩, tree, lf⟩ := m
        simp only [MidN.site, siteRep, if_pos hd]
      rw [hc]
      have h1 : ∀ y, repFirstOf ((sd, sw, q, y) :: checks) = (m, y) :: repFirstOf checks := fun y =>
        List.filterMap_cons_some (by simp [repFirstStep, hfr, ho])
      have h2' : ∀ y, repMidOf ((sd, sw, q, y) :: checks) = repMidOf checks := fun y => List.filterMap_cons_none (h2 y)
      unfold repPot
      refine avg_tsum_le _ _ m mRep (fun y t ht => ?_) ?_
      · have : firstSet t ((sd, sw, q, y) :: checks) = firstSet t checks := by
          ext z; simp only [mem_firstSet, h1, List.mem_cons, Prod.mk.injEq]; exact ⟨fun h => h.resolve_left fun e => ht e.1, .inr⟩
        rw [this, h2']
      · have hs : ∀ y, firstSet m ((sd, sw, q, y) :: checks) = insert y (firstSet m checks) := fun y => by
          ext z; simp only [mem_firstSet, h1, List.mem_cons, Prod.mk.injEq, Finset.mem_insert, true_and]
        simp_rw [hs, h2']
        rw [RepeatCore.expectedValue_uniform]
        exact (RepeatCore.Params.Phi_first (repParams_ok w m) _ _).trans (add_le_add le_rfl (repParams_charge_le w m))
  | none =>
    have h1 : ∀ y, repFirstStep (sd, sw, q, y) = none := fun y => by simp [repFirstStep, hfr]
    dsimp only
    cases hrf : leafFrame q with
    | none =>
      dsimp only
      rw [add_zero]
      exact (hconst h1 (fun y => by simp [repMidStep, hrf])).le
    | some mx =>
      rcases mx with ⟨m, x⟩
      dsimp only
      have h1' : ∀ t y, firstSet t ((sd, sw, q, y) :: checks) = firstSet t checks := fun t y => by
        unfold firstSet repFirstOf; rw [List.filterMap_cons_none (h1 y)]
      have h2 : ∀ y, repMidOf ((sd, sw, q, y) :: checks) = (m, x, y) :: repMidOf checks := fun y =>
        List.filterMap_cons_some (by simp [repMidStep, hrf])
      unfold repPot
      refine avg_tsum_le _ _ m mRep (fun y t ht => ?_) ?_
      · have : midOf w ((m, x, y) :: repMidOf checks) t = midOf w (repMidOf checks) t := by
          funext r z; unfold midOf; rw [repLookup_cons_ne fun h => ht h.1.symm]
        rw [h1', h2, this]
      · simp_rw [h1', h2]
        by_cases hx : x = w.mid m ∨ (repLookup (repMidOf checks) m x).isSome
        · have : ∀ y, midOf w ((m, x, y) :: repMidOf checks) m = midOf w (repMidOf checks) m := fun y => by
            funext r z; unfold midOf
            split_ifs with hr hz
            · rfl
            · by_cases e : x = z
              · subst e
                rcases hx with hx | hx
                · exact absurd hx hz
                · exact repLookup_cons_old _ hx
              · exact repLookup_cons_ne fun h => e h.2
            · rfl
          simp_rw [this]
          rw [expectedValue_const_eq _ (probFailure_uniformSample (BitVec 256))]
          exact le_self_add
        · push Not at hx
          obtain ⟨hx, hn⟩ := hx
          have hn : repLookup (repMidOf checks) m x = none := Option.not_isSome_iff_eq_none.1 hn
          have hnone : midOf w (repMidOf checks) m 0 x = none := by unfold midOf; rw [if_pos rfl, if_neg hx]; exact hn
          have hupd : ∀ y, midOf w ((m, x, y) :: repMidOf checks) m = RepeatCore.upd (midOf w (repMidOf checks) m) 0 x y := fun y => by
            funext r z
            unfold RepeatCore.upd
            by_cases hr : r = 0
            · subst hr
              rw [Function.update_self]
              by_cases hz : z = x
              · subst hz
                rw [Function.update_self]; unfold midOf
                rw [if_pos rfl, if_neg hx, repLookup_cons_new hn]
              · rw [Function.update_of_ne hz]; unfold midOf
                rw [if_pos rfl, if_pos rfl, repLookup_cons_ne fun h => hz h.2.symm]
            · rw [Function.update_of_ne hr]; unfold midOf
              rw [if_neg hr, if_neg hr]
          simp_rw [hupd]
          rw [RepeatCore.expectedValue_uniform]
          exact (RepeatCore.Params.Phi_mid (repParams_ok w m) _ _ (r := 0) Nat.one_pos hnone).trans
            (add_le_add le_rfl (repParams_charge_le w m))

end ShrincsGolfCandidate.S2769.Red.PkE
