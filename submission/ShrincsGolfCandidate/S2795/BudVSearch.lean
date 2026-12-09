import ShrincsGolfCandidate.S2795.BudVNum
import ShrincsGolfCandidate.S2795.BudVSkip

/-! # Signing moment: the counter search (`BudVSearch.lean`). Ported from `BudgetsSign.lean` of the 2,803 entry. -/

namespace ShrincsGolfCandidate.S2795.Budgets.SignV

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open scoped BigOperators ENNReal

set_option maxHeartbeats 800000

theorem search_succ {β : Type} (inp : Nat → Query) (dec : BitVec 256 → Option β) (ok : β → Bool) (fuel ctr k : Nat) :
    searchSkipM inp dec ok (fuel + 1) ctr k = hQuery (inp ctr) >>= fun ans => match dec ans with
      | none => searchSkipM inp dec ok fuel (ctr + 1) k
      | some v => if ok v = true then pure (some (ctr, v)) else match k with
        | 0 => pure none
        | k' + 1 => searchSkipM inp dec ok fuel (ctr + 1) k' := by
  rw [searchSkipM.eq_def]; rfl

/-- Three-way split of an expectation under the uniform draw. -/
theorem ev_split3_le (N G : BitVec 256 → Prop) [DecidablePred N] [DecidablePred G] (x y w : ENNReal)
    (g : BitVec 256 → ENNReal) (hg : ∀ u, g u ≤ if N u then x else if G u then y else w) :
    expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) g ≤
      Pr[N | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] * x +
        Pr[fun u => ¬ N u ∧ G u | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] * y +
          Pr[fun u => ¬ N u ∧ ¬ G u | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] * w := by
  calc expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) g
      ≤ expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256))
          (fun u => ((if N u then 1 else 0) * x + (if ¬ N u ∧ G u then 1 else 0) * y) +
            (if ¬ N u ∧ ¬ G u then 1 else 0) * w) :=
        expectedValue_mono _ fun u => (hg u).trans (by by_cases hN : N u <;> by_cases hG : G u <;> simp [hN, hG])
    _ = _ := by
        rw [expectedValue_add, expectedValue_add, expectedValue_mul_const, expectedValue_mul_const,
          expectedValue_mul_const, expectedValue_ite_one, expectedValue_ite_one, expectedValue_ite_one]

/-- Value after a skipped hit with remaining budget `k`: fail (`Xf`) at `k = 0`, else `next (k - 1)`. -/
def capY (next : Nat → ENNReal) (Xf : ENNReal) : Nat → ENNReal
  | 0 => Xf
  | k' + 1 => next k'

/-- Fresh capped counter search (PIS-2 skip rule B, budget `k`) followed by continuation `g`. -/
theorem V_search_cont {β γ : Type} (z S q : ENNReal) (hz : 1 ≤ z) (inputs : Nat → Query)
    (decode : BitVec 256 → Option β) (ok : β → Bool)
    (bound : Nat) (hblk : ∀ c, c < bound → (inputs c).blocks = 1)
    (hinj : ∀ s s', s < bound → s' < bound → inputs s = inputs s' → s = s')
    (g : Option (Nat × β) → OracleComp HashSpec γ) (Xs Xf : ENNReal) (R : RCache → Prop)
    (hR : ∀ c s u, s < bound → R c → R (c.cacheQuery (inputs s) u))
    (hgs : ∀ c ctr v u, R c → decode u = some v → ok v = true → V z (g (some (ctr, v))) c ≤ Xs)
    (hgf : ∀ c, R c → V z (g none) c ≤ Xf)
    (gd fmS : ENNReal) (hgd : Pr[fun u => ∃ v, decode u = some v ∧ ok v = true | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = gd)
    (hbd : Pr[fun u => ¬ ∃ v, decode u = some v ∧ ok v = true | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = fmS)
    (hS : z * (gd + fmS * S) ≤ S)
    (hq : Pr[fun u => ¬ decode u = none ∧ ¬ (∃ v, decode u = some v ∧ ok v = true) |
        ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      q * Pr[fun u => ¬ decode u = none | ($ᵗ BitVec 256 : ProbComp (BitVec 256))]) :
    ∀ fuel ctr0 k, ctr0 + fuel ≤ bound → ∀ c, R c → (∀ s, ctr0 ≤ s → s < bound → c (inputs s) = none) →
      V z (searchSkipM inputs decode ok fuel ctr0 k >>= g) c ≤
        S * Xs + ((z * fmS) ^ fuel + z ^ fuel * q ^ (k + 1)) * Xf := by
  classical
  set mN := Pr[fun u => decode u = none | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] with hmN
  set mG := Pr[fun u => ¬ decode u = none ∧ (∃ v, decode u = some v ∧ ok v = true) |
    ($ᵗ BitVec 256 : ProbComp (BitVec 256))] with hmG
  set mB := Pr[fun u => ¬ decode u = none ∧ ¬ (∃ v, decode u = some v ∧ ok v = true) |
    ($ᵗ BitVec 256 : ProbComp (BitVec 256))] with hmB
  -- masses
  have hNot : Pr[fun u => ¬ decode u = none | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = mG + mB := by
    rw [hmG, hmB, probEvent_eq_tsum_ite, probEvent_eq_tsum_ite, probEvent_eq_tsum_ite, ← ENNReal.tsum_add]
    refine tsum_congr fun u => ?_
    by_cases h1 : decode u = none <;> by_cases h2 : (∃ v, decode u = some v ∧ ok v = true) <;> simp [h1, h2]
  have hNH : mN + (mG + mB) = 1 := by
    rw [← hNot, hmN]
    have h := probEvent_not_uniform (fun u => decode u = none)
    rw [h]; exact add_tsub_cancel_of_le probEvent_le_one
  have hfm : fmS = mN + mB := by
    rw [← hbd, hmN, hmB, probEvent_eq_tsum_ite, probEvent_eq_tsum_ite, probEvent_eq_tsum_ite, ← ENNReal.tsum_add]
    refine tsum_congr fun u => ?_
    by_cases h1 : decode u = none <;> by_cases h2 : (∃ v, decode u = some v ∧ ok v = true) <;> simp [h1, h2] <;> simp [h1] at h2
  have hG1 : gd = mG := by
    rw [← hgd, hmG]
    refine probEvent_ext fun u _ => ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    obtain ⟨v, hv, -⟩ := h; rw [hv]; exact Option.some_ne_none v
  have hqN : mN * q + mB ≤ q :=
    calc mN * q + mB ≤ mN * q + q * (mG + mB) := add_le_add le_rfl (hNot ▸ hq)
      _ = q * (mN + (mG + mB)) := by ring
      _ = q := by rw [hNH, mul_one]
  have hS' : z * (mG + (mN + mB) * S) ≤ S := by rw [← hG1, ← hfm]; exact hS
  intro fuel
  induction fuel with
  | zero =>
    intro ctr0 k _ c hRc _
    simp only [searchSkipM, pure_bind, pow_zero, one_mul]
    calc V z (g none) c ≤ Xf := hgf c hRc
      _ ≤ (1 + q ^ (k + 1)) * Xf := le_mul_of_one_le_left bot_le le_self_add
      _ ≤ S * Xs + (1 + q ^ (k + 1)) * Xf := le_add_self
  | succ fuel ih =>
    intro ctr0 k hb c hRc hfresh
    rw [search_succ, bind_assoc, V_query, hblk ctr0 (by omega),
      expectedValue_ro_fresh _ _ (hfresh ctr0 le_rfl (by omega))]
    have hfresh' : ∀ u, ∀ s, ctr0 + 1 ≤ s → s < bound → (c.cacheQuery (inputs ctr0) u) (inputs s) = none := by
      intro u s hs hsb
      rw [QueryCache.cacheQuery_of_ne]
      · exact hfresh s (by omega) hsb
      · intro heq; have := hinj s ctr0 hsb (by omega) heq; omega
    have hstep := ev_split3_le (fun u => decode u = none) (fun u => ∃ v, decode u = some v ∧ ok v = true)
      (S * Xs + ((z * fmS) ^ fuel + z ^ fuel * q ^ (k + 1)) * Xf) Xs
      (capY (fun k' => S * Xs + ((z * fmS) ^ fuel + z ^ fuel * q ^ (k' + 1)) * Xf) Xf k)
      (fun u => V z ((match decode u with
          | none => searchSkipM inputs decode ok fuel (ctr0 + 1) k
          | some v =>
              if ok v = true then pure (some (ctr0, v))
              else match k with
                | 0 => pure none
                | k' + 1 => searchSkipM inputs decode ok fuel (ctr0 + 1) k') >>= g)
          (c.cacheQuery (inputs ctr0) u))
      (fun u => by
        have hRu := hR c ctr0 u (by omega) hRc
        cases hd : decode u with
        | none =>
          simp only [if_true]
          exact ih (ctr0 + 1) k (by omega) _ hRu (hfresh' u)
        | some v =>
          simp only [reduceCtorEq, if_false]
          cases hok : ok v with
          | true =>
            have hG : ∃ v', some v = some v' ∧ ok v' = true := ⟨v, rfl, hok⟩
            simp only [if_true, pure_bind, hG]
            exact hgs _ ctr0 v u hRu hd hok
          | false =>
            have hG : ¬ ∃ v', some v = some v' ∧ ok v' = true := by
              rintro ⟨v', hv', h'⟩; cases hv'; rw [hok] at h'; cases h'
            simp only [Bool.false_eq_true, if_false, hG]
            cases k with
            | zero => simp only [pure_bind, capY]; exact hgf _ hRu
            | succ k' => simp only [capY]; exact ih (ctr0 + 1) k' (by omega) _ hRu (hfresh' u))
    -- `hstep : E ≤ mN * X1 + mG * Xs + mB * Y`
    rw [← hmN, ← hmG, ← hmB] at hstep
    calc z ^ 1 * expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) _
        ≤ z * (mN * (S * Xs + ((z * fmS) ^ fuel + z ^ fuel * q ^ (k + 1)) * Xf) + mG * Xs +
            mB * capY (fun k' => S * Xs + ((z * fmS) ^ fuel + z ^ fuel * q ^ (k' + 1)) * Xf) Xf k) := by
          rw [pow_one]; exact mul_le_mul' le_rfl hstep
      _ ≤ S * Xs + ((z * fmS) ^ (fuel + 1) + z ^ (fuel + 1) * q ^ (k + 1)) * Xf := by
          cases k with
          | zero =>
            change z * (mN * (S * Xs + ((z * fmS) ^ fuel + z ^ fuel * q ^ (0 + 1)) * Xf) + mG * Xs + mB * Xf) ≤ _
            -- Xs part ≤ S * Xs; Xf part ≤ ...
            have hz1 : (1 : ENNReal) ≤ z ^ fuel := one_le_pow₀ hz
            calc z * (mN * (S * Xs + ((z * fmS) ^ fuel + z ^ fuel * q ^ (0 + 1)) * Xf) + mG * Xs + mB * Xf)
                = (z * (mG + mN * S)) * Xs + (z * mN * (z * fmS) ^ fuel + z * z ^ fuel * (mN * q) + z * mB) * Xf := by ring
              _ ≤ S * Xs + ((z * fmS) ^ (fuel + 1) + z ^ (fuel + 1) * q ^ (0 + 1)) * Xf := by
                refine add_le_add ?_ (mul_le_mul' ?_ le_rfl)
                · refine mul_le_mul' (le_trans ?_ hS') le_rfl
                  exact mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_self_add le_rfl))
                · have h1 : z * mN * (z * fmS) ^ fuel ≤ (z * fmS) ^ (fuel + 1) := by
                    rw [pow_succ, hfm]
                    calc z * mN * (z * (mN + mB)) ^ fuel ≤ z * (mN + mB) * (z * (mN + mB)) ^ fuel :=
                          mul_le_mul' (mul_le_mul' le_rfl le_self_add) le_rfl
                      _ = (z * (mN + mB)) ^ fuel * (z * (mN + mB)) := by ring
                  have h2 : z * z ^ fuel * (mN * q) + z * mB ≤ z ^ (fuel + 1) * q ^ (0 + 1) := by
                    calc z * z ^ fuel * (mN * q) + z * mB ≤ z * z ^ fuel * (mN * q) + z * z ^ fuel * mB :=
                          add_le_add le_rfl (mul_le_mul' (le_mul_of_one_le_right bot_le hz1) le_rfl)
                      _ = z * z ^ fuel * (mN * q + mB) := by ring
                      _ ≤ z * z ^ fuel * q := mul_le_mul' le_rfl hqN
                      _ = z ^ (fuel + 1) * q ^ (0 + 1) := by ring
                  calc z * mN * (z * fmS) ^ fuel + z * z ^ fuel * (mN * q) + z * mB
                      = z * mN * (z * fmS) ^ fuel + (z * z ^ fuel * (mN * q) + z * mB) := by ring
                    _ ≤ (z * fmS) ^ (fuel + 1) + z ^ (fuel + 1) * q ^ (0 + 1) := add_le_add h1 h2
          | succ k' =>
            change z * (mN * (S * Xs + ((z * fmS) ^ fuel + z ^ fuel * q ^ (k' + 1 + 1)) * Xf) + mG * Xs +
              mB * (S * Xs + ((z * fmS) ^ fuel + z ^ fuel * q ^ (k' + 1)) * Xf)) ≤ _
            calc z * (mN * (S * Xs + ((z * fmS) ^ fuel + z ^ fuel * q ^ (k' + 1 + 1)) * Xf) + mG * Xs +
                  mB * (S * Xs + ((z * fmS) ^ fuel + z ^ fuel * q ^ (k' + 1)) * Xf))
                = (z * (mG + (mN + mB) * S)) * Xs +
                    (z * (mN + mB) * (z * fmS) ^ fuel + z * z ^ fuel * q ^ (k' + 1) * (mN * q + mB)) * Xf := by ring
              _ ≤ S * Xs + ((z * fmS) ^ (fuel + 1) + z ^ (fuel + 1) * q ^ (k' + 1 + 1)) * Xf := by
                refine add_le_add (mul_le_mul' hS' le_rfl) (mul_le_mul' ?_ le_rfl)
                refine add_le_add (le_of_eq ?_) ?_
                · rw [hfm]; ring
                · calc z * z ^ fuel * q ^ (k' + 1) * (mN * q + mB) ≤ z * z ^ fuel * q ^ (k' + 1) * q :=
                        mul_le_mul' le_rfl hqN
                    _ = z ^ (fuel + 1) * q ^ (k' + 1 + 1) := by ring

/-- Possibly cached capped counter search followed by continuation `g`. -/
theorem V_search_crude {β γ : Type} (z : ENNReal) (hz : 1 ≤ z) (inputs : Nat → Query)
    (decode : BitVec 256 → Option β) (ok : β → Bool) (bound : Nat)
    (hblk : ∀ c, c < bound → (inputs c).blocks = 1)
    (g : Option (Nat × β) → OracleComp HashSpec γ) (X : ENNReal) (R : RCache → Prop)
    (hR : ∀ c s u, s < bound → R c → R (c.cacheQuery (inputs s) u))
    (hgs : ∀ c ctr v u, R c → decode u = some v → ok v = true → V z (g (some (ctr, v))) c ≤ X)
    (hgf : ∀ c, R c → V z (g none) c ≤ X) :
    ∀ fuel ctr0 k, ctr0 + fuel ≤ bound → ∀ c, R c →
      V z (searchSkipM inputs decode ok fuel ctr0 k >>= g) c ≤ z ^ fuel * X := by
  intro fuel
  induction fuel with
  | zero =>
    intro ctr0 k _ c hRc
    simp only [searchSkipM, pure_bind, pow_zero, one_mul]
    exact hgf c hRc
  | succ fuel ih =>
    intro ctr0 k hb c hRc
    rw [search_succ, bind_assoc, V_query, hblk ctr0 (by omega)]
    have hbnd : ∀ y ∈ support ((HashSpec.randomOracle (inputs ctr0)).run c),
        V z ((match decode y.1 with
          | none => searchSkipM inputs decode ok fuel (ctr0 + 1) k
          | some v =>
              if ok v = true then pure (some (ctr0, v))
              else match k with
                | 0 => pure none
                | k' + 1 => searchSkipM inputs decode ok fuel (ctr0 + 1) k') >>= g) y.2 ≤
          z ^ fuel * X := by
      intro y hy
      have hRy : R y.2 := by
        rcases mem_support_ro _ c y hy with ⟨_, h2⟩ | ⟨_, h2⟩
        · rw [h2]; exact hRc
        · rw [h2]; exact hR c ctr0 y.1 (by omega) hRc
      have hX1 : X ≤ z ^ fuel * X := le_mul_of_one_le_left bot_le (one_le_pow₀ hz)
      cases hd : decode y.1 with
      | none => exact ih (ctr0 + 1) k (by omega) _ hRy
      | some v =>
        dsimp only
        cases hok : ok v with
        | true => simp only [if_true, pure_bind]; exact (hgs _ ctr0 v y.1 hRy hd hok).trans hX1
        | false =>
          simp only [Bool.false_eq_true, if_false]
          cases k with
          | zero => simp only [pure_bind]; exact (hgf _ hRy).trans hX1
          | succ k' => exact ih (ctr0 + 1) k' (by omega) _ hRy
    rw [pow_one, pow_succ, mul_comm (z ^ fuel) z, mul_assoc]
    exact mul_le_mul' le_rfl (expectedValue_le_of_support hbnd)

/-! ### The masses of layer `l` -/

theorem pr_unif (E : BitVec 256 → Prop) [DecidablePred E] : Pr[E | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = ((Finset.univ.filter E).card : ℝ≥0∞) / 2 ^ 256 := by
  rw [probEvent_uniformSample, card_bitVec_any, Nat.cast_pow, Nat.cast_ofNat]

theorem two256 (a : Nat) : ((a * 2 ^ 112 : Nat) : ℝ≥0∞) / 2 ^ 256 = (a : ℝ≥0∞) / 2 ^ 144 := by
  rw [show (256 : Nat) = 144 + 112 from rfl, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ENNReal.mul_div_mul_right _ _ (ENNReal.pow_ne_zero (by norm_num) _) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]

theorem pr_good {l t : Nat} (hl : l < 4) (ht : t < htCarryT l) :
    Pr[fun u => ∃ v, decodeHWotsTarget l t u = some v ∧ skipOK l v = true | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = qE (hit l) := by
  classical
  rw [pr_unif, card_target hl ht (fun v => skipOK l v = true), ranks_skip hl, two256, hit]
  have h := qE_div (K_HIT_144 * N_SKIP l) (b := 2 ^ 144) (by positivity)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at h
  exact h.symm

theorem pr_miss {l t : Nat} (hl : l < 4) (ht : t < htCarryT l) :
    Pr[fun u => ¬ ∃ v, decodeHWotsTarget l t u = some v ∧ skipOK l v = true | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = qE (1 - hit l) := by
  classical
  rw [probEvent_not_uniform, pr_good hl ht]
  refine (ENNReal.eq_sub_of_add_eq (by unfold qE; exact ENNReal.ofReal_ne_top) ?_).symm
  rw [← qE_add (sub_nonneg.mpr (hit_le hl)) (hit_nn l), sub_add_cancel, qE_one]

theorem pr_skip {l t : Nat} (hl : l < 4) (ht : t < htCarryT l) :
    Pr[fun u => ¬ decodeHWotsTarget l t u = none ∧ ¬ (∃ v, decodeHWotsTarget l t u = some v ∧ skipOK l v = true) |
        ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      qE (skq l) * Pr[fun u => ¬ decodeHWotsTarget l t u = none | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  classical
  have e1 : Pr[fun u => ¬ decodeHWotsTarget l t u = none ∧ ¬ (∃ v, decodeHWotsTarget l t u = some v ∧ skipOK l v = true) |
        ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = ((K_HIT_144 * (N_HTX l - N_SKIP l) : Nat) : ℝ≥0∞) / 2 ^ 144 := by
    rw [← two256]
    have h := card_target hl ht (fun v => ¬ skipOK l v = true)
    have h2 := Finset.card_filter_add_card_filter_not (s := Finset.range (N_HTX l)) (fun r => skipOK l (unrankWots l r) = true)
    rw [ranks_skip hl, Finset.card_range] at h2
    rw [show ((Finset.range (N_HTX l)).filter fun r => ¬ skipOK l (unrankWots l r) = true).card = N_HTX l - N_SKIP l by omega] at h
    rw [← h, ← pr_unif]
    refine probEvent_ext fun u _ => ?_
    cases decodeHWotsTarget l t u <;> simp
  have e2 : Pr[fun u => ¬ decodeHWotsTarget l t u = none | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = ((K_HIT_144 * N_HTX l : Nat) : ℝ≥0∞) / 2 ^ 144 := by
    rw [← two256]
    have h := card_target hl ht (fun _ => True)
    rw [Finset.filter_true, Finset.card_range] at h
    rw [← h, ← pr_unif]
    refine probEvent_ext fun u _ => ?_
    cases decodeHWotsTarget l t u <;> simp
  have e3 : qE (skq l) = (Sheet.q l : ℝ≥0∞) / ((10 ^ 7 : Nat) : ℝ≥0∞) := by
    rw [← qE_div _ (by norm_num), skq]; push_cast; rfl
  have hn : K_HIT_144 * (N_HTX l - N_SKIP l) * 10 ^ 7 ≤ Sheet.q l * (K_HIT_144 * N_HTX l) := by
    have := Nat.mul_le_mul_left K_HIT_144 (Sheet.skips l hl)
    calc _ = K_HIT_144 * ((N_HTX l - N_SKIP l) * 10 ^ 7) := Nat.mul_assoc _ _ _
      _ ≤ K_HIT_144 * (Sheet.q l * N_HTX l) := this
      _ = _ := Nat.mul_left_comm _ _ _
  rw [e1, e2, e3, ← mul_div_assoc]
  refine ENNReal.div_le_div_right ?_ _
  rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (ENNReal.natCast_ne_top _))]
  exact_mod_cast hn

end ShrincsGolfCandidate.S2795.Budgets.SignV
