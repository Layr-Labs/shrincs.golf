-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.BudVNum
import ShrincsGolfCandidate.S2795.BudVSkip

/-! # Signing moment: the counter search (`BudVSearch.lean`). Ported from `BudgetsSign.lean` of the 2,803 entry. -/

namespace ShrincsGolfCandidate.S2795.Budgets.SignV

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open scoped BigOperators ENNReal

set_option maxHeartbeats 800000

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
