import ShrincsGolfCandidate.S2795.RedBillSite
import ShrincsGolfCandidate.M167_2832.RepeatCore

/-!
# Price of a doubled node (`RedBillRep.lean`)

A doubled node has half the radix and is hashed twice. Output hits there are not events of one call, so they are paid through a potential
(`RepeatCore`, one per site): it is 0 at the start, at least 1 once a strike is complete (`one_le_repPot_of_repWin`), and every fresh call raises
its mean by at most `repCost`, which is `mRep` at such a site (`repPot_step_le`). `query_price` already contains `repCost`.
Port of the same part of `M167_2832/SecProjO2Main.lean`.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel
open ShrincsGolfCandidate.M167_2832
open scoped ENNReal

/-! ### Calls at doubled nodes -/

/-- One fresh call outside the digest hash: what was signed before it, the query, the answer. -/
abbrev Check : Type := List GoodDigest × Words × Query × BitVec 256

/-- First call at a doubled node. -/
noncomputable def repFirstStep (ch : Check) : Option (Site × BitVec 256) :=
  match frame ch.2.2.1 with
  | some (s, _) => if siteExtra s = 0 then none else some (s, ch.2.2.2)
  | none => none

/-- Second call at a doubled node. -/
noncomputable def repMidStep (ch : Check) : Option (Site × Nat × BitVec 256 × BitVec 256) :=
  match frame ch.2.2.1 with
  | some _ => none
  | none => (repFrame ch.2.2.1).map fun p => (p.1, p.2.1, p.2.2, ch.2.2.2)

noncomputable def repFirstOf (checks : List Check) : List (Site × BitVec 256) := checks.filterMap repFirstStep
noncomputable def repMidOf (checks : List Check) : List (Site × Nat × BitVec 256 × BitVec 256) := checks.filterMap repMidStep

/-- Cached answer of repeat call `i` of site `s` on `x`. -/
def repLookup (repMid : List (Site × Nat × BitVec 256 × BitVec 256)) (s : Site) (i : Nat) (x : BitVec 256) :
    Option (BitVec 256) :=
  (repMid.find? fun e => decide (e.1 = s ∧ e.2.1 = i ∧ e.2.2.1 = x)).map fun e => e.2.2.2

/-- The middle calls of site `s` in the form of `RepeatCore`: `r` calls are left after call `siteExtra s - 1 - r`.
The honest chain is always present. -/
def midOf (v : CircuitVals) (repMid : List (Site × Nat × BitVec 256 × BitVec 256)) (s : Site) :
    RepeatCore.Mid (BitVec 256) := fun r x =>
  if r < siteExtra s then
    if x = callAns v s (siteExtra s - 1 - r) then some (callAns v s (siteExtra s - 1 - r + 1))
    else repLookup repMid s (siteExtra s - 1 - r) x
  else none

/-- A Case-2 first call at `s` starts a fully cached chain that ends in the node value of `s`. -/
def RepWin (v : CircuitVals) (repFirst : List (Site × BitVec 256))
    (repMid : List (Site × Nat × BitVec 256 × BitVec 256)) (s : Site) : Prop :=
  ∃ y, (s, y) ∈ repFirst ∧
    ∃ z, RepeatCore.endOf (midOf v repMid s) (siteExtra s) y = (0, z) ∧ siteRed s z = siteRed s (v.av s)

theorem repLookup_cons_ne {s t : Site} (h : t ≠ s) (i : Nat) (x y : BitVec 256)
    (rm : List (Site × Nat × BitVec 256 × BitVec 256)) (j : Nat) (z : BitVec 256) :
    repLookup ((s, i, x, y) :: rm) t j z = repLookup rm t j z := by
  unfold repLookup
  rw [List.find?_cons_of_neg (by simp [Ne.symm h])]

theorem mem_repMidOf {checks : List Check} {s : Site} {i : Nat} {x y : BitVec 256}
    (h : (s, i, x, y) ∈ repMidOf checks) : ∃ ch ∈ checks, ch.2.2.1 = siteRepQuery s i x := by
  obtain ⟨ch, hmem, hst⟩ := List.mem_filterMap.mp h
  refine ⟨ch, hmem, ?_⟩
  unfold repMidStep at hst
  cases hfr : frame ch.2.2.1 with
  | some _ => rw [hfr] at hst; cases hst
  | none =>
    rw [hfr] at hst
    obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hst
    obtain ⟨rfl, rfl, rfl, rfl⟩ : p.1 = s ∧ p.2.1 = i ∧ p.2.2 = x ∧ ch.2.2.2 = y := by simpa using he
    exact (siteRepQuery_of_repFrame hp).1

theorem repLookup_repMidOf_eq_none {checks : List Check} {s : Site} {i : Nat} {x : BitVec 256}
    (h : ∀ ch ∈ checks, ch.2.2.1 ≠ siteRepQuery s i x) : repLookup (repMidOf checks) s i x = none := by
  unfold repLookup
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  rintro ⟨s', i', x', y'⟩ he hd
  obtain ⟨rfl, rfl, rfl⟩ : s' = s ∧ i' = i ∧ x' = x := by simpa using hd
  obtain ⟨ch, hmem, hq⟩ := mem_repMidOf he
  exact h ch hmem hq

theorem repLookup_cons_self (s : Site) (i : Nat) (x y : BitVec 256)
    (rm : List (Site × Nat × BitVec 256 × BitVec 256)) (j : Nat) (z : BitVec 256) :
    repLookup ((s, i, x, y) :: rm) s j z = if i = j ∧ x = z then some y else repLookup rm s j z := by
  unfold repLookup
  by_cases h : i = j ∧ x = z
  · rw [if_pos h, List.find?_cons_of_pos (by simp [h])]; rfl
  · rw [if_neg h, List.find?_cons_of_neg (by simpa using h)]

/-! ### The potential -/

/-- `RepeatCore` parameters of site `s`: `siteExtra s` middle calls, target all answers with the node value of `s`,
honest chain `callAns v s`, charge `mM 1 / (siteExtra s + 1)` per call. -/
noncomputable def repParams (v : CircuitVals) (s : Site) : RepeatCore.Params (BitVec 256) :=
  RepeatCore.params256 (siteExtra s) (Finset.univ.filter fun z => siteRed s z = siteRed s (v.av s))
    (fun r => callAns v s (siteExtra s - 1 - r)) (mM 1 / ((siteExtra s + 1 : Nat) : ℝ≥0∞))

/-- Answers of the Case-2 first calls at `s`. -/
noncomputable def firstSet (s : Site) (checks : List Check) : Finset (BitVec 256) :=
  ((repFirstOf checks).filterMap fun p => if p.1 = s then some p.2 else none).toFinset

/-- Potential of the repeated sites: one `RepeatCore.Params.Phi` per site. -/
noncomputable def repPot (v : CircuitVals) (checks : List Check) : ℝ≥0∞ :=
  ∑' s : Site, (repParams v s).Phi (firstSet s checks) (midOf v (repMidOf checks) s)

theorem expectedValue_const_eq {α : Type} (m : ProbComp α) (hm : Pr[⊥ | m] = 0) (c : ℝ≥0∞) :
    expectedValue m (fun _ => c) = c := by
  unfold expectedValue
  rw [ENNReal.tsum_mul_right, tsum_probOutput_eq_sub, hm, tsub_zero, one_mul]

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

private theorem mM_le_inv2_121 : mM 1 ≤ ((1 / 2 ^ 121 : NNReal) : ℝ≥0∞) := by
  have h : mM 1 ≤ fr 1 (2 ^ 121) := by rw [mM_eq]; exact fr_le_fr (by norm_num [mHi]) (by positivity) (by norm_num [mHi])
  exact h.trans (fr_two_pow_eq 121).le

private theorem card256_cast : (Fintype.card (BitVec 256) : ℝ≥0∞) = 2 ^ 256 := by
  rw [RepeatCore.cast_card256, ENNReal.coe_pow]; rfl

theorem repParams_ok (v : CircuitVals) (s : Site) : (repParams v s).Ok := by
  classical
  unfold repParams
  have hne : ((siteExtra s + 1 : Nat) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hmul : ((siteExtra s + 1 : Nat) : ℝ≥0∞) * (mM 1 / ((siteExtra s + 1 : Nat) : ℝ≥0∞)) = mM 1 :=
    ENNReal.mul_div_cancel hne (ENNReal.natCast_ne_top _)
  refine RepeatCore.params256_ok ?_ ?_ ?_
  · have := siteExtra_le s; omega
  · rw [hmul]
    have h := (mass_site s (siteRed s (v.av s))).trans (siteMass_le s)
    rw [probEvent_uniformSample, card256_cast, ENNReal.div_le_iff (by positivity) (by finiteness)] at h
    convert h
  · rw [hmul]; exact mM_le_inv2_121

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
    (sw : Words) (q : Query) (hfresh : ∀ ch ∈ checks, ch.2.2.1 ≠ q) :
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
  unfold repCost siteRep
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

end ShrincsGolfCandidate.S2795.Red
