import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcSR2A3

/-!
# `Cubic3S` Upward-Closure `E_sr2` Case B (`e = 0, 1, ≥ 2` & Total `tSrB`, `UcSR2B.lean`)

Proves `uc_sr2_b0_bound` (`≤ pSrB * wcSrB0`), `uc_sr2_b1_bound` (`≤ pSrB * fExtB * wcSrA2`),
`uc_sr2_b2_bound` (`≤ pSrB * fExtB * fExtB * qLf`), and combines them into
`uc_sr2_b_bound` (`≤ tSrB_q q`).

No `sorry`, no `admit`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcBridge

open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Security.CoverGT
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalMid
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalTerm
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPSound
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UpwardSound
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DirectBridge
open ShrincsGolfCandidate.Lib.VarDecomp
open OracleComp OracleComp.EvalDist
open scoped ENNReal BigOperators

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

/-! ### 1. Decidable Rational Bounds for `B1` & `B2` (`21 ≤ q ≤ 84`) & Base-B Helpers -/

private def descNatB (q : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => (q - k) * descNatB q k

private theorem descNatB_eq_prod (q k : Nat) :
    descNatB q k = ∏ i ∈ Finset.range k, (q - i) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [descNatB, Finset.prod_range_succ, ih, mul_comm]

private theorem exactFallPow_eq_descRatB {q k : Nat} (hq : q ≤ 84) (hk : 1 ≤ k) :
    exactFallPow q k 9 = (descNatB q k : ℚ) / (512 : ℚ) ^ k := by
  by_cases hkq : k ≤ q
  · rw [← fallPow_div_eq_exactFallPow hk hkq (by omega), div_eq_mul_inv, descNatB_eq_prod]
    push_cast; rfl
  · rw [exactFallPow_zero_of_lt 9 (by omega) (by omega)]
    have hz : descNatB q k = 0 := by
      rw [descNatB_eq_prod]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : q < k)) (by omega)
    rw [hz]; simp

private def fExtB_nat (q : Nat) : Nat :=
  15 * 64 * descNatB q 8 +
  64 * 56 * 512 ^ 3 * descNatB (q - 21) 5 +
  64 * 28 * 512 ^ 2 * descNatB (q - 14) 6 +
  72 * 512 * descNatB (q - 6) 7 +
  8 * 512 ^ 2 * descNatB (q - 12) 6

private def starTop1_nat (q : Nat) : Nat :=
  512 * descNatB (q - 21) 7 +
  21 * 64 * 512 * descNatB (q - 21) 6 +
  63 * 16 * 512 ^ 2 * descNatB (q - 21) 5 +
  105 * 2 * 512 ^ 3 * descNatB (q - 21) 4

private def topE2_nat (q : Nat) : Nat :=
  512 * descNatB (q - 7) 7 +
  7 * 8 * 512 * descNatB (q - 7) 6

private def starTop1_q (q : Nat) : ℚ :=
  exactFallPow (q - 21) 7 9 + (21 / 8 : ℚ) * exactFallPow (q - 21) 6 9 +
  (63 / 32 : ℚ) * exactFallPow (q - 21) 5 9 + (105 / 256 : ℚ) * exactFallPow (q - 21) 4 9

private def topE2_q (q : Nat) : ℚ :=
  exactFallPow (q - 7) 7 9 + (7 / 64 : ℚ) * exactFallPow (q - 7) 6 9

private theorem fExtB_q_mul_512_8 {q : Nat} (hq : q ≤ 84) (hq21 : 21 ≤ q) :
    fExtB_q q * (512 : ℚ) ^ 8 = (fExtB_nat q : ℚ) := by
  rw [fExtB_q_eq hq]
  have h14 : q ≥ 14 := by omega
  have h6 : q ≥ 6 := by omega
  have h12 : q ≥ 12 := by omega
  simp only [hq21, h14, h6, h12, ↓reduceIte]
  rw [exactFallPow_eq_descRatB (by omega) (by decide), exactFallPow_eq_descRatB (by omega) (by decide),
      exactFallPow_eq_descRatB (by omega) (by decide), exactFallPow_eq_descRatB (by omega) (by decide),
      exactFallPow_eq_descRatB (by omega) (by decide)]
  unfold fExtB_nat; push_cast; ring

private theorem starTop1_q_mul_512_8 {q : Nat} (hq : q ≤ 84) :
    starTop1_q q * (512 : ℚ) ^ 8 = (starTop1_nat q : ℚ) := by
  unfold starTop1_q starTop1_nat
  rw [exactFallPow_eq_descRatB (by omega) (by decide), exactFallPow_eq_descRatB (by omega) (by decide),
      exactFallPow_eq_descRatB (by omega) (by decide), exactFallPow_eq_descRatB (by omega) (by decide)]
  push_cast; ring

private theorem topE2_q_mul_512_8 {q : Nat} (hq : q ≤ 84) :
    topE2_q q * (512 : ℚ) ^ 8 = (topE2_nat q : ℚ) := by
  unfold topE2_q topE2_nat
  rw [exactFallPow_eq_descRatB (by omega) (by decide), exactFallPow_eq_descRatB (by omega) (by decide)]
  push_cast; ring

private theorem b1_uniform_le {q : Nat} (hq : q ≤ 84) (hq21 : 21 ≤ q) :
    ((11 * 64 : Nat) : ℚ) * exactFallPow q 8 9 +
    (64 : ℚ) * exactFallPow (q - 14) 6 9 +
    (64 : ℚ) * exactFallPow (q - 21) 5 9 +
    ((56 * 28 : Nat) : ℚ) * exactFallPow (q - 21) 6 9 +
    ((8 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 +
    ((64 * 8 : Nat) : ℚ) * exactFallPow (q - 7) 7 9 ≤ fExtB_q q := by
  have hdec : ∀ q' : Fin 85, 21 ≤ q'.val →
      11 * 64 * descNatB q'.val 8 +
      64 * 512 ^ 2 * descNatB (q'.val - 14) 6 +
      64 * 512 ^ 3 * descNatB (q'.val - 21) 5 +
      56 * 28 * 512 ^ 2 * descNatB (q'.val - 21) 6 +
      8 * 56 * 512 ^ 3 * descNatB (q'.val - 21) 5 +
      64 * 8 * 512 * descNatB (q'.val - 7) 7 ≤ fExtB_nat q'.val := by decide
  have hq_rat : ((11 * 64 * descNatB q 8 +
      64 * 512 ^ 2 * descNatB (q - 14) 6 +
      64 * 512 ^ 3 * descNatB (q - 21) 5 +
      56 * 28 * 512 ^ 2 * descNatB (q - 21) 6 +
      8 * 56 * 512 ^ 3 * descNatB (q - 21) 5 +
      64 * 8 * 512 * descNatB (q - 7) 7 : Nat) : ℚ) ≤ (fExtB_nat q : ℚ) := by
    exact_mod_cast hdec ⟨q, by omega⟩ hq21
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℚ) < (512 : ℚ) ^ 8)
  rw [fExtB_q_mul_512_8 hq hq21,
      exactFallPow_eq_descRatB (by omega) (by decide), exactFallPow_eq_descRatB (by omega) (by decide),
      exactFallPow_eq_descRatB (by omega) (by decide), exactFallPow_eq_descRatB (by omega) (by decide),
      exactFallPow_eq_descRatB (by omega) (by decide)]
  push_cast at hq_rat ⊢; linarith

private theorem b2_c1_le {q : Nat} (hq : q ≤ 84) (hq21 : 21 ≤ q) :
    ((11 * 64 : Nat) : ℚ) * exactFallPow q 8 9 +
    (72 : ℚ) * exactFallPow (q - 5) 7 9 +
    (64 : ℚ) * exactFallPow (q - 14) 6 9 +
    (64 : ℚ) * exactFallPow (q - 19) 5 9 ≤ fExtB_q q := by
  have hdec : ∀ q' : Fin 85, 21 ≤ q'.val →
      11 * 64 * descNatB q'.val 8 +
      72 * 512 * descNatB (q'.val - 5) 7 +
      64 * 512 ^ 2 * descNatB (q'.val - 14) 6 +
      64 * 512 ^ 3 * descNatB (q'.val - 19) 5 ≤ fExtB_nat q'.val := by decide
  have hq_rat : ((11 * 64 * descNatB q 8 +
      72 * 512 * descNatB (q - 5) 7 +
      64 * 512 ^ 2 * descNatB (q - 14) 6 +
      64 * 512 ^ 3 * descNatB (q - 19) 5 : Nat) : ℚ) ≤ (fExtB_nat q : ℚ) := by
    exact_mod_cast hdec ⟨q, by omega⟩ hq21
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℚ) < (512 : ℚ) ^ 8)
  rw [fExtB_q_mul_512_8 hq hq21,
      exactFallPow_eq_descRatB (by omega) (by decide), exactFallPow_eq_descRatB (by omega) (by decide),
      exactFallPow_eq_descRatB (by omega) (by decide), exactFallPow_eq_descRatB (by omega) (by decide)]
  push_cast at hq_rat ⊢; linarith

private theorem fall_21_le_19 {q : Nat} (hq : q ≤ 84) (hq21 : 21 ≤ q) :
    exactFallPow (q - 21) 5 9 ≤ exactFallPow (q - 19) 5 9 :=
  exactFallPow_mono_q 5 9 (by omega)

private theorem b2_c3_le {q : Nat} (hq : q ≤ 84) (hq21 : 21 ≤ q) :
    ((9 * 64 : Nat) : ℚ) * exactFallPow q 8 9 +
    (64 : ℚ) * exactFallPow (q - 14) 6 9 +
    (64 : ℚ) * exactFallPow (q - 21) 5 9 +
    ((49 * 28 : Nat) : ℚ) * exactFallPow (q - 21) 6 9 +
    ((7 * 56 + 7 * 21 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 +
    starTop1_q q ≤ fExtB_q q := by
  have hdec : ∀ q' : Fin 85, 21 ≤ q'.val →
      9 * 64 * descNatB q'.val 8 +
      64 * 512 ^ 2 * descNatB (q'.val - 14) 6 +
      64 * 512 ^ 3 * descNatB (q'.val - 21) 5 +
      49 * 28 * 512 ^ 2 * descNatB (q'.val - 21) 6 +
      (7 * 56 + 7 * 21) * 512 ^ 3 * descNatB (q'.val - 21) 5 +
      starTop1_nat q'.val ≤ fExtB_nat q'.val := by decide
  have hq_rat : ((9 * 64 * descNatB q 8 +
      64 * 512 ^ 2 * descNatB (q - 14) 6 +
      64 * 512 ^ 3 * descNatB (q - 21) 5 +
      49 * 28 * 512 ^ 2 * descNatB (q - 21) 6 +
      (7 * 56 + 7 * 21) * 512 ^ 3 * descNatB (q - 21) 5 +
      starTop1_nat q : Nat) : ℚ) ≤ (fExtB_nat q : ℚ) := by
    exact_mod_cast hdec ⟨q, by omega⟩ hq21
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℚ) < (512 : ℚ) ^ 8)
  have hst := starTop1_q_mul_512_8 hq
  rw [fExtB_q_mul_512_8 hq hq21,
      exactFallPow_eq_descRatB (by omega) (by decide), exactFallPow_eq_descRatB (by omega) (by decide),
      exactFallPow_eq_descRatB (by omega) (by decide), exactFallPow_eq_descRatB (by omega) (by decide)]
  push_cast at hq_rat ⊢; linarith

private theorem b2_c4_le {q : Nat} (hq : q ≤ 84) (hq21 : 21 ≤ q) :
    ((9 * 64 : Nat) : ℚ) * exactFallPow q 8 9 +
    (64 : ℚ) * exactFallPow (q - 14) 6 9 +
    (64 : ℚ) * exactFallPow (q - 21) 5 9 +
    ((56 * 21 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 +
    (8 : ℚ) * starTop1_q q +
    ((56 * 8 : Nat) : ℚ) * exactFallPow (q - 7) 7 9 +
    (8 : ℚ) * topE2_q q ≤ fExtB_q q := by
  have hdec : ∀ q' : Fin 85, 21 ≤ q'.val →
      9 * 64 * descNatB q'.val 8 +
      64 * 512 ^ 2 * descNatB (q'.val - 14) 6 +
      64 * 512 ^ 3 * descNatB (q'.val - 21) 5 +
      56 * 21 * 512 ^ 3 * descNatB (q'.val - 21) 5 +
      8 * starTop1_nat q'.val +
      56 * 8 * 512 * descNatB (q'.val - 7) 7 +
      8 * topE2_nat q'.val ≤ fExtB_nat q'.val := by decide
  have hq_rat : ((9 * 64 * descNatB q 8 +
      64 * 512 ^ 2 * descNatB (q - 14) 6 +
      64 * 512 ^ 3 * descNatB (q - 21) 5 +
      56 * 21 * 512 ^ 3 * descNatB (q - 21) 5 +
      8 * starTop1_nat q +
      56 * 8 * 512 * descNatB (q - 7) 7 +
      8 * topE2_nat q : Nat) : ℚ) ≤ (fExtB_nat q : ℚ) := by
    exact_mod_cast hdec ⟨q, by omega⟩ hq21
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℚ) < (512 : ℚ) ^ 8)
  have hst := starTop1_q_mul_512_8 hq
  have hte := topE2_q_mul_512_8 hq
  rw [fExtB_q_mul_512_8 hq hq21,
      exactFallPow_eq_descRatB (by omega) (by decide), exactFallPow_eq_descRatB (by omega) (by decide),
      exactFallPow_eq_descRatB (by omega) (by decide), exactFallPow_eq_descRatB (by omega) (by decide)]
  push_cast at hq_rat ⊢; linarith

private theorem b2_c5_le {q : Nat} (hq : q ≤ 84) (hq21 : 21 ≤ q) :
    ((9 * 64 : Nat) : ℚ) * exactFallPow q 8 9 +
    (8 : ℚ) * exactFallPow (q - 5) 7 9 +
    (64 : ℚ) * exactFallPow (q - 14) 6 9 +
    (64 : ℚ) * exactFallPow (q - 21) 5 9 +
    ((56 * 28 : Nat) : ℚ) * exactFallPow (q - 21) 6 9 +
    ((8 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 +
    (64 : ℚ) * topE2_q q ≤ fExtB_q q := by
  have hdec : ∀ q' : Fin 85, 21 ≤ q'.val →
      9 * 64 * descNatB q'.val 8 +
      8 * 512 * descNatB (q'.val - 5) 7 +
      64 * 512 ^ 2 * descNatB (q'.val - 14) 6 +
      64 * 512 ^ 3 * descNatB (q'.val - 21) 5 +
      56 * 28 * 512 ^ 2 * descNatB (q'.val - 21) 6 +
      8 * 56 * 512 ^ 3 * descNatB (q'.val - 21) 5 +
      64 * topE2_nat q'.val ≤ fExtB_nat q'.val := by decide
  have hq_rat : ((9 * 64 * descNatB q 8 +
      8 * 512 * descNatB (q - 5) 7 +
      64 * 512 ^ 2 * descNatB (q - 14) 6 +
      64 * 512 ^ 3 * descNatB (q - 21) 5 +
      56 * 28 * 512 ^ 2 * descNatB (q - 21) 6 +
      8 * 56 * 512 ^ 3 * descNatB (q - 21) 5 +
      64 * topE2_nat q : Nat) : ℚ) ≤ (fExtB_nat q : ℚ) := by
    exact_mod_cast hdec ⟨q, by omega⟩ hq21
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℚ) < (512 : ℚ) ^ 8)
  have hte := topE2_q_mul_512_8 hq
  rw [fExtB_q_mul_512_8 hq hq21,
      exactFallPow_eq_descRatB (by omega) (by decide), exactFallPow_eq_descRatB (by omega) (by decide),
      exactFallPow_eq_descRatB (by omega) (by decide), exactFallPow_eq_descRatB (by omega) (by decide),
      exactFallPow_eq_descRatB (by omega) (by decide)]
  push_cast at hq_rat ⊢; linarith

private theorem b2_c6_le {q : Nat} (hq : q ≤ 84) (hq21 : 21 ≤ q) :
    ((9 * 64 : Nat) : ℚ) * exactFallPow q 8 9 +
    (72 : ℚ) * exactFallPow (q - 8) 7 9 +
    (64 : ℚ) * exactFallPow (q - 14) 6 9 +
    (64 : ℚ) * exactFallPow (q - 21) 5 9 +
    ((56 * 28 : Nat) : ℚ) * exactFallPow (q - 21) 6 9 +
    ((8 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 +
    ((64 * 8 : Nat) : ℚ) * exactFallPow (q - 7) 7 9 ≤ fExtB_q q := by
  have hdec : ∀ q' : Fin 85, 21 ≤ q'.val →
      9 * 64 * descNatB q'.val 8 +
      72 * 512 * descNatB (q'.val - 8) 7 +
      64 * 512 ^ 2 * descNatB (q'.val - 14) 6 +
      64 * 512 ^ 3 * descNatB (q'.val - 21) 5 +
      56 * 28 * 512 ^ 2 * descNatB (q'.val - 21) 6 +
      8 * 56 * 512 ^ 3 * descNatB (q'.val - 21) 5 +
      64 * 8 * 512 * descNatB (q'.val - 7) 7 ≤ fExtB_nat q'.val := by decide
  have hq_rat : ((9 * 64 * descNatB q 8 +
      72 * 512 * descNatB (q - 8) 7 +
      64 * 512 ^ 2 * descNatB (q - 14) 6 +
      64 * 512 ^ 3 * descNatB (q - 21) 5 +
      56 * 28 * 512 ^ 2 * descNatB (q - 21) 6 +
      8 * 56 * 512 ^ 3 * descNatB (q - 21) 5 +
      64 * 8 * 512 * descNatB (q - 7) 7 : Nat) : ℚ) ≤ (fExtB_nat q : ℚ) := by
    exact_mod_cast hdec ⟨q, by omega⟩ hq21
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℚ) < (512 : ℚ) ^ 8)
  rw [fExtB_q_mul_512_8 hq hq21,
      exactFallPow_eq_descRatB (by omega) (by decide), exactFallPow_eq_descRatB (by omega) (by decide),
      exactFallPow_eq_descRatB (by omega) (by decide), exactFallPow_eq_descRatB (by omega) (by decide),
      exactFallPow_eq_descRatB (by omega) (by decide), exactFallPow_eq_descRatB (by omega) (by decide)]
  push_cast at hq_rat ⊢; linarith

/-- Deterministic `k`-element subset of `S : Finset α` when `k ≤ S.card`. -/
private noncomputable def detSubset {α : Type*} [DecidableEq α] (S : Finset α) {k : Nat} (hk : k ≤ S.card) : Finset α :=
  (Finset.exists_subset_card_eq hk).choose

private theorem detSubset_spec {α : Type*} [DecidableEq α] (S : Finset α) {k : Nat} (hk : k ≤ S.card) :
    detSubset S hk ⊆ S ∧ (detSubset S hk).card = k :=
  (Finset.exists_subset_card_eq hk).choose_spec

theorem baseBList_hasTop_true {q : Nat} {b : SR2Base q} (hb : b ∈ baseBList q) :
    b.hasTop = true := by
  unfold baseBList at hb
  simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_append, List.mem_map] at hb
  rcases hb with ⟨_, _, _, _, _, _, _, _, (⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩)⟩ <;> rfl

theorem baseBList_Wstar_surj {q : Nat} {b : SR2Base q} (hb : b ∈ baseBList q) :
    ∀ i ∈ b.Wstar, ∃ a : Fin b.mTot, b.bs.r a = b.rStar ∧ b.bs.wi a = i := by
  unfold baseBList at hb
  simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_append, List.mem_map] at hb
  rcases hb with ⟨r, _, c1, _, L, _, wTop, _, (⟨B, _, wBot, _, rfl⟩ | ⟨B, _, wBot, _, rfl⟩)⟩
  · intro i hi; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact ⟨Fin.natAdd 7 j, by simp [BarSpec.append, BarSpec.singleRow, Fin.append_right], by simp [BarSpec.append, BarSpec.singleRow, Fin.append_right]⟩
  · intro i hi; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact ⟨Fin.natAdd 7 j, by simp [BarSpec.append, BarSpec.singleRow, Fin.append_right], by simp [BarSpec.append, BarSpec.singleRow, Fin.append_right]⟩

theorem baseBList_Wtop_surj {q : Nat} {b : SR2Base q} (hb : b ∈ baseBList q) :
    ∀ i ∈ b.Wtop, ∃ a : Fin b.mTot, (b.bs.r a).val = b.rStar.val + 1 ∧ b.bs.wi a = i := by
  unfold baseBList at hb
  simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_append, List.mem_map] at hb
  rcases hb with ⟨r, _, c1, _, L, _, wTop, _, (⟨B, _, wBot, _, rfl⟩ | ⟨B, _, wBot, _, rfl⟩)⟩
  · intro i hi; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact ⟨Fin.castAdd 14 j, by simp [BarSpec.append, BarSpec.singleRow, Fin.append_left], by simp [BarSpec.append, BarSpec.singleRow, Fin.append_left]⟩
  · intro i hi; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact ⟨Fin.castAdd 15 j, by simp [BarSpec.append, BarSpec.singleRow, Fin.append_left], by simp [BarSpec.append, BarSpec.singleRow, Fin.append_left]⟩

theorem SR2Base.mem_topHitsLeaf_of_hit {q : Nat} (b : SR2Base q) (hB : b.hasTop = true) (g : Fin 17 × Fin q → Fin 8)
    (hsurj : ∀ i ∈ b.Wtop, ∃ a : Fin b.mTot, (b.bs.r a).val = b.rStar.val + 1 ∧ b.bs.wi a = i)
    (hhit : b.bs.hit g) {i : Fin q} (hi : i ∈ b.Wtop) {d : Fin 8}
    (hd : g (⟨b.rStar.val + 2, by have := b.hrTop hB; unfold R_MID at *; omega⟩, i) = d) :
    i ∈ b.topHitsLeaf d := by
  obtain ⟨a, hra, hwa⟩ := hsurj i hi
  refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hra, ?_⟩, hwa⟩
  have ha := hhit a
  unfold Hit3Grid at ha
  have hlf := ha.2.2
  have h1 : (⟨(b.bs.r a).val + 1, by have := (b.bs.r a).isLt; unfold R_MID at *; omega⟩ : Fin 17) =
      ⟨b.rStar.val + 2, by have := b.hrTop hB; unfold R_MID at *; omega⟩ := Fin.ext (by dsimp; omega)
  rw [h1, hwa] at hlf
  exact hlf.symm.trans hd

private theorem sr2Base_card_union_ge21 {q : Nat} (b : SR2Base q) (hB : b.hasTop = true) :
    21 ≤ (b.Wstar ∪ b.Wtop).card ∧ 21 ≤ q := by
  have h14 := (b.hWstar_card.2 hB).1
  have h7 := b.hWtop_card.2 hB
  have hu : (b.Wstar ∪ b.Wtop).card = b.Wstar.card + b.Wtop.card := Finset.card_union_of_disjoint b.hW_disj
  have hle := Finset.card_le_univ (b.Wstar ∪ b.Wtop); rw [Fintype.card_fin] at hle
  omega

/-! ### 2. Case-B Events (`E_sr2_B`, `E_sr2_B0..B2`) & Subcase `B0` (`≤ pSrB * wcSrB0`) -/

def E_sr2_B (P : List HMsgBody) : Prop :=
  (∀ r : Fin R_MID, (closedBlocksAt P r).card ≤ 2) ∧
  ∃ rStar : Fin R_MID, 1 ≤ rStar.val ∧ (closedBlocksAt P rStar).card = 2 ∧
    (∀ r' : Fin R_MID, r' ≠ rStar → (closedBlocksAt P r').card ≤ 1) ∧
    (∃ hr1 : rStar.val + 1 < R_MID, (closedBlocksAt P ⟨rStar.val + 1, hr1⟩).card = 1)

def E_sr2_B0 (P : List HMsgBody) : Prop := E_sr2_B P ∧ (closedRows P).card = 2
def E_sr2_B1 (P : List HMsgBody) : Prop := E_sr2_B P ∧ (closedRows P).card = 3
def E_sr2_B2 (P : List HMsgBody) : Prop := E_sr2_B P ∧ 4 ≤ (closedRows P).card

theorem uc_sr2_b0_bound (q : Nat) (hq : q ≤ 84) :
    expectedValue (sampleList bodyDist q) (fun P => ind (E_sr2_B0 P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal ((pSrB_q q * wcSrB0_q q : ℚ) : ℝ) := by
  classical
  let indB : SR2Base q → (Fin 17 → Fin 8) → (Unit → Fin 4) → (Fin 16 → Fin 40) → (Unit → Fin 60) →
      (Fin 17 × Fin q → Fin 8) → (Fin q → Fin 4) → (Fin 16 → Fin q → Fin 40) → (Fin q → Fin 60) → ℚ :=
    fun b td tx tmr ttr g px pmr ptr =>
      if hB : b.hasTop = true then
        let pv := sr2PackB0_valid b.rStar b.hrStar (b.hrTop hB)
        if b.bs.hit g ∧
           topSliceOk (sr2PackB0 b.rStar).1 pv.hnt
             (fun j => td ⟨j.val, by have := pv.hnt; omega⟩) (fun j => tmr ⟨j.val, by have := pv.hnt; omega⟩)
             (fun j i => g (⟨j.val, by have := pv.hnt; omega⟩, i)) (fun j => pmr ⟨j.val, by have := pv.hnt; omega⟩) ∧
           (∀ seg ∈ (sr2PackB0 b.rStar).2, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
        then (1 : ℚ) else 0
      else 0
  refine ev_ind_cfun_le_avg_grid E_sr2_B0
    (fun td tx tmr ttr g px pmr ptr =>
      ∃ b, ∃ hb : b ∈ baseBList q,
        let pv := sr2PackB0_valid b.rStar b.hrStar (b.hrTop (baseBList_hasTop_true hb))
        b.bs.hit g ∧
        topSliceOk (sr2PackB0 b.rStar).1 pv.hnt
          (fun j => td ⟨j.val, by have := pv.hnt; omega⟩) (fun j => tmr ⟨j.val, by have := pv.hnt; omega⟩)
          (fun j i => g (⟨j.val, by have := pv.hnt; omega⟩, i)) (fun j => pmr ⟨j.val, by have := pv.hnt; omega⟩) ∧
        (∀ seg ∈ (sr2PackB0 b.rStar).2, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr))
    (pSrB_q q * wcSrB0_q q) ?_ ?_
  · rintro pf tg ⟨⟨_, rStar, hrStar, hcard2, hle1, ⟨hr1, hc1⟩⟩, hrows2⟩ hcov
    obtain ⟨c1, hc1_eq⟩ := Finset.card_eq_one.mp hc1
    let rTop : Fin R_MID := ⟨rStar.val + 1, hr1⟩
    obtain ⟨b, hb_mem, hb_r, _, _, hb_hit, _, _⟩ :=
      exists_baseB_of_row pf rStar hrStar hr1 hcard2 c1 hc1_eq (fun hr2 => hle1 ⟨rStar.val + 2, hr2⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega))
    have hrows_eq : closedRows (List.ofFn pf) = {rStar, rTop} := by
      have hrS_m : rStar ∈ closedRows (List.ofFn pf) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega)⟩
      have hrT_m : rTop ∈ closedRows (List.ofFn pf) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mp (by dsimp [rTop]; omega)⟩
      have hne : rStar ≠ rTop := fun h => by have := congrArg Fin.val h; dsimp [rTop] at this; omega
      symm; refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hne, hrows2])
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact hrS_m; exact hrT_m
    have pv := sr2PackB0_valid b.rStar b.hrStar (b.hrTop (baseBList_hasTop_true hb_mem))
    have hall : ∀ r' : Fin R_MID, (closedBlocksAt (List.ofFn pf) r').Nonempty →
        r'.val ∈ ({b.rStar.val, b.rStar.val + 1} : Finset Nat) := fun r' hr' => by
      have hm : r' ∈ closedRows (List.ofFn pf) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩
      rw [hrows_eq, Finset.mem_insert, Finset.mem_singleton] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hm with rfl | rfl
      · left; exact congrArg Fin.val hb_r.symm
      · right; dsimp [rTop]; rw [hb_r]
    refine ⟨b, hb_mem, hb_hit, ?_, ?_⟩
    · by_cases h0 : (sr2PackB0 b.rStar).1 = 0
      · exact (show ∀ (nt : Nat) (h : nt ≤ 15) f1 f2 f3 f4, nt = 0 → topSliceOk nt h f1 f2 f3 f4 from by rintro _ _ _ _ _ _ rfl; trivial) _ pv.hnt _ _ _ _ h0
      · exact bodyCoveredGT_imp_topSliceOk pf tg (sr2PackB0 b.rStar).1 pv.hnt hcov fun r' blk _ hle hcl => by
          have hm := hall r' ⟨blk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl⟩⟩
          have := pv.htop_rows h0 r'.val hm; omega
    · intro seg hsm
      refine bodyCoveredGT_imp_segSliceGridOk pf tg seg (pv.hseg_leaf_eq seg hsm) hcov fun s hs hs1 blk h1 h2 hcl => ?_
      have hm := hall ⟨s + 1, hs1⟩ ⟨blk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl⟩⟩
      rcases pv.hseg_rows seg hsm (s + 1) hm with h | h <;> omega
  · have hpt : ∀ td tx tmr ttr g px pmr ptr,
        (if ∃ b, ∃ hb : b ∈ baseBList q,
           let pv := sr2PackB0_valid b.rStar b.hrStar (b.hrTop (baseBList_hasTop_true hb))
           b.bs.hit g ∧
           topSliceOk (sr2PackB0 b.rStar).1 pv.hnt
             (fun j => td ⟨j.val, by have := pv.hnt; omega⟩) (fun j => tmr ⟨j.val, by have := pv.hnt; omega⟩)
             (fun j i => g (⟨j.val, by have := pv.hnt; omega⟩, i)) (fun j => pmr ⟨j.val, by have := pv.hnt; omega⟩) ∧
           (∀ seg ∈ (sr2PackB0 b.rStar).2, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
         then (1 : ℚ) else 0) ≤
        ((baseBList q).map fun b => indB b td tx tmr ttr g px pmr ptr).sum := by
      intro td tx tmr ttr g px pmr ptr
      split_ifs with hex
      · obtain ⟨b, hb, h1, h2, h3⟩ := hex
        have hB := baseBList_hasTop_true hb
        have hval : indB b td tx tmr ttr g px pmr ptr = 1 := by dsimp [indB]; rw [dif_pos hB, if_pos ⟨h1, h2, h3⟩]
        rw [← hval]
        exact List.single_le_sum (fun x hx => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; dsimp [indB]; split_ifs <;> norm_num)
          _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
      · exact List.sum_nonneg fun x hx => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; dsimp [indB]; split_ifs <;> norm_num
    have hsum : ∀ (xs : List (SR2Base q)), (∀ b ∈ xs, b ∈ baseBList q) →
        avgPi (Fin 17) (Fin 8) (fun td => avgPi Unit (Fin 4) (fun tx => avgPi (Fin 16) (Fin 40) (fun tmr =>
          avgPi Unit (Fin 60) (fun ttr => avgPi (Fin 17 × Fin q) (Fin 8) (fun g => avgPi (Fin q) (Fin 4) (fun px =>
            avgPi (Fin 16) (Fin q → Fin 40) (fun pmr => avgPi (Fin q) (Fin 60) (fun ptr =>
              (xs.map fun b => indB b td tx tmr ttr g px pmr ptr).sum)))))))) ≤
        (xs.map SR2Base.wt).sum * wcSrB0_q q := by
      intro xs hsub
      induction xs with
      | nil => simp [avgPi]
      | cons b tl ih =>
        have hb := hsub b (List.mem_cons_self ..)
        have hB := baseBList_hasTop_true hb
        have pv := sr2PackB0_valid b.rStar b.hrStar (b.hrTop hB)
        simp only [List.map_cons, List.sum_cons, add_mul]
        simp_rw [avgPi_add]
        refine add_le_add ?_ (ih fun u hu => hsub u (List.mem_cons_of_mem _ hu))
        have hok : ∀ seg ∈ (sr2PackB0 b.rStar).2, seg.okForBars b.bs.r b.bs.blk := fun seg hsm => by
          have ⟨hiso, hmB, hn1B, hn2B⟩ := pv.hseg_params seg hsm
          refine seg.okForBars_of_total_blocks hiso b.bs.r b.bs.hr b.bs.blk
            (fun a => by
              rcases b.hrow_mem a with ⟨hr, _⟩ | ⟨_, hr, _⟩
              · rw [hr]; exact pv.hseg_rows seg hsm b.rStar.val (by simp)
              · rw [hr]; exact pv.hseg_rows seg hsm (b.rStar.val + 1) (by simp))
            (fun t => by
              rw [hn2B]
              by_cases ht : t = b.rStar.val
              · calc (barBlocksAt b.bs.r b.bs.blk t).card ≤ b.bStar.card := Finset.card_le_card fun blk hblk => by
                      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hblk
                      have hta := (Finset.mem_filter.mp ha).2
                      rcases b.hrow_mem a with ⟨_, hm⟩ | ⟨_, hgt, _⟩; exact hm; omega
                  _ ≤ 3 := by rw [b.hbStar]; omega
              · calc (barBlocksAt b.bs.r b.bs.blk t).card ≤ ({b.cTop} : Finset (Fin 64)).card := Finset.card_le_card fun blk hblk => by
                      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hblk
                      have hta := (Finset.mem_filter.mp ha).2
                      rcases b.hrow_mem a with ⟨hr, _⟩ | ⟨_, _, hc⟩
                      · exfalso; exact ht (by rw [← hta, hr])
                      · exact Finset.mem_singleton.mpr hc
                  _ ≤ 3 := by simp)
            ?_
          rw [hmB, hn1B]
          let S_all : Finset (Nat × Fin 64) := (b.bStar.image fun blk => (b.rStar.val, blk)) ∪ {(b.rStar.val + 1, b.cTop)}
          calc (Finset.univ.image fun a : Fin b.mTot => ((b.bs.r a).val, b.bs.blk a)).card
              ≤ S_all.card := Finset.card_le_card fun x hx => by
                  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
                  rcases b.hrow_mem a with ⟨hr, hm⟩ | ⟨_, hr, hc⟩
                  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b.bs.blk a, hm, Prod.ext (by rw [hr]) rfl⟩)
                  · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (Prod.ext hr hc))
            _ ≤ (b.bStar.image fun blk => (b.rStar.val, blk)).card + 1 := (Finset.card_union_le _ _).trans (by simp)
            _ ≤ b.bStar.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
            _ ≤ 3 := by rw [b.hbStar]
        have hsimp : (fun td tx tmr ttr g px pmr ptr => indB b td tx tmr ttr g px pmr ptr) =
            (fun td tx tmr ttr g px pmr ptr =>
              if b.bs.hit g ∧
                 topSliceOk (sr2PackB0 b.rStar).1 pv.hnt
                   (fun j => td ⟨j.val, by have := pv.hnt; omega⟩) (fun j => tmr ⟨j.val, by have := pv.hnt; omega⟩)
                   (fun j i => g (⟨j.val, by have := pv.hnt; omega⟩, i)) (fun j => pmr ⟨j.val, by have := pv.hnt; omega⟩) ∧
                 (∀ seg ∈ (sr2PackB0 b.rStar).2, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
              then (1 : ℚ) else 0) := by
          funext td tx tmr ttr g px pmr ptr; dsimp [indB]; rw [dif_pos hB]
        simp_rw [hsimp]
        have hone := avg_body_bars_segs_le b.bs.r b.bs.hr b.bs.wi b.bs.blk b.bs.lf b.bs.hdisj b.bs.hleaf_inj (sr2PackB0 b.rStar).1 pv.hnt
          (fun hne a => by
            rcases b.hrow_mem a with ⟨hr, _⟩ | ⟨_, hr, _⟩
            · rw [hr]; exact pv.htop_rows hne b.rStar.val (by simp)
            · rw [hr]; exact pv.htop_rows hne (b.rStar.val + 1) (by simp))
          (sr2PackB0 b.rStar).2 pv.htop_segs pv.hseg_disj pv.hseg_leaf hok
        refine hone.trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (sr2PackB0_bound q b.rStar b.hrStar (b.hrTop hB)) b.wt_nonneg
    exact (avgPi_mono fun td => avgPi_mono fun tx => avgPi_mono fun tmr => avgPi_mono fun ttr =>
      avgPi_mono fun g => avgPi_mono fun px => avgPi_mono fun pmr => avgPi_mono fun ptr =>
        hpt td tx tmr ttr g px pmr ptr).trans
      ((hsum (baseBList q) fun _ h => h).trans (mul_le_mul_of_nonneg_right (sum_baseBList_wt_le hq) (wcSrB0_q_nonneg q)))

/-! ### 3. `SR2B1` (Zero-`E` 1-Step Case-B Extension `extendB1`, `uc_sr2_b1_bound`) -/

structure SR2B1 (q : Nat) where
  base : SR2Base q
  hbase_B : base.hasTop = true
  r1 : Fin R_MID
  hr1 : 1 ≤ r1.val
  hr1_ne : r1 ≠ base.rStar
  hr1_ne1 : r1.val ≠ base.rStar.val + 1
  b1 : Fin 64
  W1 : Finset (Fin q)
  hW1_ge : 5 ≤ W1.card
  hW1_far8 : r1.val + 3 ≤ base.rStar.val ∨ base.rStar.val + 4 ≤ r1.val → W1.card = 8
  hW1_disj_m1 : r1.val + 1 = base.rStar.val → Disjoint W1 base.Wstar
  mTot : Nat
  bs : BarSpec q mTot
  hrow_mem : ∀ a : Fin mTot,
    (bs.r a = base.rStar ∧ bs.blk a ∈ base.bStar) ∨
    ((bs.r a).val = base.rStar.val + 1 ∧ bs.blk a = base.cTop) ∨
    (bs.r a = r1 ∧ bs.blk a = b1)
  hWstar_bars : ∀ a : Fin mTot, bs.r a = base.rStar → bs.wi a ∈ base.Wstar
  hWtop_bars : ∀ a : Fin mTot, (bs.r a).val = base.rStar.val + 1 → bs.wi a ∈ base.Wtop
  hW1_bars : ∀ a : Fin mTot, bs.r a = r1 → bs.wi a ∈ W1

def SR2B1.wt {q : Nat} (s : SR2B1 q) : ℚ := ((512 : ℚ) ^ s.mTot)⁻¹
theorem SR2B1.wt_nonneg {q : Nat} (s : SR2B1 q) : 0 ≤ s.wt := by unfold SR2B1.wt; positivity

private def pairBlkEmbB {dm : Nat} (bk : Fin 64) (eL : Fin dm ↪ Fin 8) : Fin dm ↪ Fin 64 × Fin 8 :=
  ⟨fun j => (bk, eL j), fun _ _ h => eL.injective (Prod.mk.inj h).2⟩

private noncomputable def finsetEmbCastB {α : Type} (S : Finset α) {k : Nat} (h : S.card = k) : Fin k ↪ α :=
  ⟨fun j => (finsetEmb S) (Fin.cast h.symm j), fun _ _ e => Fin.cast_injective _ ((finsetEmb S).injective e)⟩

private def mkSR2B1 {q dm : Nat} (b : SR2Base q) (hB : b.hasTop = true)
    (r1 : Fin R_MID) (hr1 : 1 ≤ r1.val) (hr1_ne : r1 ≠ b.rStar) (hr1_ne1 : r1.val ≠ b.rStar.val + 1)
    (b1 : Fin 64) (eL : Fin dm ↪ Fin 8) (w1 : Fin dm ↪ Fin q)
    (hdm5 : 5 ≤ dm) (hdm8 : r1.val + 3 ≤ b.rStar.val ∨ b.rStar.val + 4 ≤ r1.val → dm = 8)
    (hdisj_m1 : r1.val + 1 = b.rStar.val → ∀ j : Fin dm, w1 j ∉ b.Wstar)
    (hcross : ∀ (a : Fin b.mTot) (j : Fin dm),
      b.bs.wi a ≠ w1 j ∨ (b.bs.r a).val + 3 ≤ r1.val ∨ r1.val + 3 ≤ (b.bs.r a).val) : SR2B1 q :=
  let bNew := BarSpec.singleRow r1 hr1 (pairBlkEmbB b1 eL) w1
  let bs := b.bs.append bNew hcross (fun a _ hreq _ => by
    have hv := congrArg Fin.val hreq; dsimp [bNew, BarSpec.singleRow] at hv
    rcases b.hrow_mem a with ⟨hrS, _⟩ | ⟨_, hrT, _⟩
    · rw [hrS] at hv; exact absurd (Fin.ext hv.symm) hr1_ne
    · omega)
  { base := b, hbase_B := hB, r1 := r1, hr1 := hr1, hr1_ne := hr1_ne, hr1_ne1 := hr1_ne1
    b1 := b1, W1 := Finset.univ.image w1
    hW1_ge := by rw [Finset.card_image_of_injective _ w1.injective, Finset.card_univ, Fintype.card_fin]; exact hdm5
    hW1_far8 := fun h => by rw [Finset.card_image_of_injective _ w1.injective, Finset.card_univ, Fintype.card_fin]; exact hdm8 h
    hW1_disj_m1 := fun hm1 => Finset.disjoint_left.mpr fun i hi hS => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact hdisj_m1 hm1 j hS
    mTot := b.mTot + dm, bs := bs
    hrow_mem := Fin.addCases
      (fun a1 => by
        simp only [bs, BarSpec.append, Fin.append_left]
        rcases b.hrow_mem a1 with h | ⟨_, h2, h3⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨h2, h3⟩))
      (fun a2 => by
        simp only [bs, BarSpec.append, Fin.append_right]
        exact Or.inr (Or.inr ⟨rfl, rfl⟩))
    hWstar_bars := Fin.addCases
      (fun a1 hra => by simp only [bs, BarSpec.append, Fin.append_left] at hra ⊢; exact b.hWstar_bars a1 hra)
      (fun a2 hra => by simp only [bs, BarSpec.append, Fin.append_right] at hra; exact absurd hra hr1_ne)
    hWtop_bars := Fin.addCases
      (fun a1 hra => by simp only [bs, BarSpec.append, Fin.append_left] at hra ⊢; exact b.hWtop_bars a1 hra)
      (fun a2 hra => by simp only [bs, BarSpec.append, Fin.append_right, bNew, BarSpec.singleRow] at hra; exact absurd hra hr1_ne1)
    hW1_bars := Fin.addCases
      (fun a1 hra => by
        simp only [bs, BarSpec.append, Fin.append_left] at hra
        rcases b.hrow_mem a1 with ⟨hrS, _⟩ | ⟨_, hrT, _⟩
        · exact absurd (hra.symm.trans hrS) hr1_ne
        · have hv := congrArg Fin.val hra; omega)
      (fun a2 _ => by
        simp only [bs, BarSpec.append, Fin.append_right]
        exact Finset.mem_image.mpr ⟨a2, Finset.mem_univ _, rfl⟩) }

private theorem mkSR2B1_wt {q dm : Nat} (b hB r1 hr1 hr1_ne hr1_ne1 b1 eL w1 hdm5 hdm8 hdisj_m1 hcross) :
    (@mkSR2B1 q dm b hB r1 hr1 hr1_ne hr1_ne1 b1 eL w1 hdm5 hdm8 hdisj_m1 hcross).wt = b.wt * ((512 : ℚ) ^ dm)⁻¹ := by
  unfold mkSR2B1 SR2B1.wt SR2Base.wt; dsimp only; rw [pow_add, mul_inv]

private theorem mkSR2B1_hit {q dm : Nat} {b : SR2Base q} {hB r1 hr1 hr1_ne hr1_ne1 b1 eL w1 hdm5 hdm8 hdisj_m1 hcross}
    {g : Fin 17 × Fin q → Fin 8} (hb : b.bs.hit g) (hnew : ∀ j : Fin dm, Hit3Grid g r1 hr1 (w1 j) b1 (eL j)) :
    (@mkSR2B1 q dm b hB r1 hr1 hr1_ne hr1_ne1 b1 eL w1 hdm5 hdm8 hdisj_m1 hcross).bs.hit g := by
  unfold mkSR2B1; dsimp only; exact (BarSpec.hit_append _ _ _ _ _).mpr ⟨hb, hnew⟩

/-- Zero-`E` 1-step Case-B extension (`≤ b.wt * fExtB_q q` for ALL `rStar ∈ 1..14`, `q ∈ 21..84`)! -/
noncomputable def extendB1 {q : Nat} (b : SR2Base q) (hB : b.hasTop = true) : List (SR2B1 q) :=
  let rS := b.rStar
  let exclST : Finset (Fin q) := b.Wstar ∪ b.Wtop
  have hcross_ST : ∀ (r1 : Fin R_MID) {dm : Nat} (w : Fin dm ↪ ↥(Finset.univ \ exclST : Finset (Fin q)))
      (a : Fin b.mTot) (j : Fin dm),
      b.bs.wi a ≠ (w.trans (Function.Embedding.subtype _)) j ∨ (b.bs.r a).val + 3 ≤ r1.val ∨ r1.val + 3 ≤ (b.bs.r a).val := fun _ {dm} w a j => by
    left; have hn := (Finset.mem_sdiff.mp (w j).2).2; intro heq
    simp only [Function.Embedding.trans_apply, Function.Embedding.subtype_apply] at heq
    rcases b.hrow_mem a with ⟨hrS, _⟩ | ⟨_, hrT, _⟩
    · exact hn (Finset.mem_union_left _ (heq ▸ b.hWstar_bars a hrS))
    · exact hn (Finset.mem_union_right _ (heq ▸ b.hWtop_bars a hrT))
  -- 1. Far from `{rS, rS + 1}` (`r1 + 3 ≤ rS ∨ rS + 4 ≤ r1`): `8` witnesses in `Fin q`
  let Rfar := rowsPos.filter fun r1 : Fin R_MID => r1.val + 3 ≤ rS.val ∨ rS.val + 4 ≤ r1.val
  ((((Rfar.toList.attach.flatMap fun ⟨r1, hrM⟩ =>
      let hf := Finset.mem_filter.mp (Finset.mem_toList.mp hrM)
      have hr1 : 1 ≤ r1.val := (Finset.mem_filter.mp hf.1).2
      have hfar := hf.2
      (Finset.univ : Finset (Fin 64)).toList.flatMap fun b1 =>
        (Finset.univ : Finset (Fin 8 ↪ Fin q)).toList.map fun w =>
          mkSR2B1 b hB r1 hr1 (fun h => by have := congrArg Fin.val h; omega) (by omega)
            b1 (Function.Embedding.refl _) w (by decide) (fun _ => rfl) (fun h => by omega)
            (fun a _ => by rcases b.hrow_mem a with ⟨hrS, _⟩ | ⟨_, hrT, _⟩ <;> (right; omega))) ++
  -- 2. `r1 = rS - 2`: DETERMINISTIC `L6 ⊆ univ \ (bStar.image (· / 8))`, `6` witnesses in `univ \ b.Wstar`
  (if hc : 3 ≤ rS.val then
      let r1 : Fin R_MID := ⟨rS.val - 2, by have := rS.isLt; unfold R_MID at *; omega⟩
      let badS : Finset (Fin 8) := b.bStar.image fun b0 => ⟨b0.val / 8, by omega⟩
      have hgood : 6 ≤ (Finset.univ \ badS).card := by
        have hb : badS.card ≤ 2 := Finset.card_image_le.trans (le_of_eq b.hbStar)
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
      let L6 := detSubset (Finset.univ \ badS) hgood
      have hL6 := (detSubset_spec (Finset.univ \ badS) hgood).2
      let eL : Fin 6 ↪ Fin 8 := finsetEmbCastB L6 hL6
      (Finset.univ : Finset (Fin 64)).toList.flatMap fun b1 =>
        (Finset.univ : Finset (Fin 6 ↪ ↥(Finset.univ \ b.Wstar : Finset (Fin q)))).toList.map fun w =>
          mkSR2B1 b hB r1 (by dsimp [r1]; omega) (fun h => by have := congrArg Fin.val h; dsimp [r1] at this; omega)
            (by dsimp [r1]; omega) b1 eL (w.trans (Function.Embedding.subtype _))
            (by decide) (fun h => by dsimp [r1] at h; omega) (fun h => by dsimp [r1] at h; omega)
            (fun a j => by
              rcases b.hrow_mem a with ⟨hrS, _⟩ | ⟨_, hrT, _⟩
              · left; intro heq; simp only [Function.Embedding.trans_apply, Function.Embedding.subtype_apply] at heq
                exact (Finset.mem_sdiff.mp (w j).2).2 (heq ▸ b.hWstar_bars a hrS)
              · right; right; dsimp [r1]; omega)
    else [])) ++
  -- 3. `r1 = rS - 1`: DETERMINISTIC `L5 ⊆ univ \ ({lf | childBlk b1 lf ∈ bStar} ∪ {cTop / 8})`, `5` witnesses in `univ \ exclST`
  (if hc : 2 ≤ rS.val then
      let r1 : Fin R_MID := ⟨rS.val - 1, by have := rS.isLt; unfold R_MID at *; omega⟩
      (Finset.univ : Finset (Fin 64)).toList.flatMap fun b1 =>
        let bad : Finset (Fin 8) := (Finset.univ.filter fun lf => childBlk b1 lf ∈ b.bStar) ∪ {⟨b.cTop.val / 8, by omega⟩}
        have hbad : bad.card ≤ 3 := by
          have h1 : (Finset.univ.filter fun lf : Fin 8 => childBlk b1 lf ∈ b.bStar).card ≤ 2 := by
            calc _ = ((Finset.univ.filter fun lf : Fin 8 => childBlk b1 lf ∈ b.bStar).image (childBlk b1)).card :=
                  (Finset.card_image_of_injective _ (fun x y h => by have := congrArg Fin.val h; dsimp [childBlk] at this; exact Fin.ext (by omega))).symm
              _ ≤ b.bStar.card := Finset.card_le_card fun x hx => by obtain ⟨lf, hlf, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp hlf).2
              _ = 2 := b.hbStar
          exact (Finset.card_union_le _ _).trans (by simp; omega)
        have hgood : 5 ≤ (Finset.univ \ bad).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
        let L5 := detSubset (Finset.univ \ bad) hgood
        have hL5 := (detSubset_spec (Finset.univ \ bad) hgood).2
        let eL : Fin 5 ↪ Fin 8 := finsetEmbCastB L5 hL5
        (Finset.univ : Finset (Fin 5 ↪ ↥(Finset.univ \ exclST : Finset (Fin q)))).toList.map fun w =>
          mkSR2B1 b hB r1 (by dsimp [r1]; omega) (fun h => by have := congrArg Fin.val h; dsimp [r1] at this; omega)
            (by dsimp [r1]; omega) b1 eL (w.trans (Function.Embedding.subtype _))
            (by decide) (fun h => by dsimp [r1] at h; omega)
            (fun _ j hS => by simp only [Function.Embedding.trans_apply, Function.Embedding.subtype_apply] at hS; exact (Finset.mem_sdiff.mp (w j).2).2 (Finset.mem_union_left b.Wtop hS))
            (hcross_ST r1 w)
    else [])) ++
  -- 4. `r1 = rS + 2`: `b1 / 8 ≠ cTop % 8` (`56` blks, `L6`, `exclST`), `b1 / 8 = cTop % 8` (`8` blks, `L5`, `exclST`)
  (if hc : rS.val + 2 < R_MID then
      let r1 : Fin R_MID := ⟨rS.val + 2, hc⟩
      let blksDiff := (Finset.univ : Finset (Fin 64)).filter fun b1 => b1.val / 8 ≠ b.cTop.val % 8
      let blksSame := (Finset.univ : Finset (Fin 64)).filter fun b1 => b1.val / 8 = b.cTop.val % 8
      (blksDiff.toList.flatMap fun b1 =>
        (Finset.powersetCard 6 (Finset.univ : Finset (Fin 8))).toList.attach.flatMap fun ⟨L6, hLM⟩ =>
          have hL6 : L6.card = 6 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hLM)).2
          let eL : Fin 6 ↪ Fin 8 := finsetEmbCastB L6 hL6
          (Finset.univ : Finset (Fin 6 ↪ ↥(Finset.univ \ exclST : Finset (Fin q)))).toList.map fun w =>
            mkSR2B1 b hB r1 (by dsimp [r1]; omega) (fun h => by have := congrArg Fin.val h; dsimp [r1] at this; omega)
              (by dsimp [r1]; omega) b1 eL (w.trans (Function.Embedding.subtype _))
              (by decide) (fun h => by dsimp [r1] at h; omega) (fun h => by dsimp [r1] at h; omega) (hcross_ST r1 w)) ++
      (blksSame.toList.flatMap fun b1 =>
        (Finset.powersetCard 5 (Finset.univ : Finset (Fin 8))).toList.attach.flatMap fun ⟨L5, hLM⟩ =>
          have hL5 : L5.card = 5 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hLM)).2
          let eL : Fin 5 ↪ Fin 8 := finsetEmbCastB L5 hL5
          (Finset.univ : Finset (Fin 5 ↪ ↥(Finset.univ \ exclST : Finset (Fin q)))).toList.map fun w =>
            mkSR2B1 b hB r1 (by dsimp [r1]; omega) (fun h => by have := congrArg Fin.val h; dsimp [r1] at this; omega)
              (by dsimp [r1]; omega) b1 eL (w.trans (Function.Embedding.subtype _))
              (by decide) (fun h => by dsimp [r1] at h; omega) (fun h => by dsimp [r1] at h; omega) (hcross_ST r1 w))
    else [])) ++
  -- 5. `r1 = rS + 3`: `L7 ∈ powersetCard 7 univ` (`8` choices), `7` witnesses in `univ \ b.Wtop`
  (if hc : rS.val + 3 < R_MID then
      let r1 : Fin R_MID := ⟨rS.val + 3, hc⟩
      (Finset.univ : Finset (Fin 64)).toList.flatMap fun b1 =>
        (Finset.powersetCard 7 (Finset.univ : Finset (Fin 8))).toList.attach.flatMap fun ⟨L7, hLM⟩ =>
          have hL7 : L7.card = 7 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hLM)).2
          let eL : Fin 7 ↪ Fin 8 := finsetEmbCastB L7 hL7
          (Finset.univ : Finset (Fin 7 ↪ ↥(Finset.univ \ b.Wtop : Finset (Fin q)))).toList.map fun w =>
            mkSR2B1 b hB r1 (by dsimp [r1]; omega) (fun h => by have := congrArg Fin.val h; dsimp [r1] at this; omega)
              (by dsimp [r1]; omega) b1 eL (w.trans (Function.Embedding.subtype _))
              (by decide) (fun h => by dsimp [r1] at h; omega) (fun h => by dsimp [r1] at h; omega)
              (fun a j => by
                rcases b.hrow_mem a with ⟨hrS, _⟩ | ⟨_, hrT, _⟩
                · right; left; rw [hrS]
                · left; intro heq; simp only [Function.Embedding.trans_apply, Function.Embedding.subtype_apply] at heq
                  exact (Finset.mem_sdiff.mp (w j).2).2 (heq ▸ b.hWtop_bars a hrT))
    else [])

private theorem card_blksDiff_mod (p : Fin 8) :
    ((Finset.univ : Finset (Fin 64)).filter fun b1 => b1.val / 8 ≠ p.val).card = 56 := by
  have h : ∀ p' : Fin 8, ((Finset.univ : Finset (Fin 64)).filter fun b1 => b1.val / 8 ≠ p'.val).card = 56 := by decide
  exact h p

private theorem card_blksSame_mod (p : Fin 8) :
    ((Finset.univ : Finset (Fin 64)).filter fun b1 => b1.val / 8 = p.val).card = 8 := by
  have h : ∀ p' : Fin 8, ((Finset.univ : Finset (Fin 64)).filter fun b1 => b1.val / 8 = p'.val).card = 8 := by decide
  exact h p

private theorem card_RfarB_le (r0 : Fin R_MID) (h1 : 1 ≤ r0.val) (h2 : r0.val + 1 < R_MID) :
    (rowsPos.filter fun r1 : Fin R_MID => r1.val + 3 ≤ r0.val ∨ r0.val + 4 ≤ r1.val).card ≤ 11 := by
  have hsub : rowsPos.filter (fun r1 : Fin R_MID => r1.val + 3 ≤ r0.val ∨ r0.val + 4 ≤ r1.val) ⊆
      rowsPos \ (if 3 ≤ r0.val then {⟨r0.val - 2, by have := r0.isLt; omega⟩, ⟨r0.val - 1, by have := r0.isLt; omega⟩, r0, ⟨r0.val + 1, h2⟩}
                  else if r0.val = 2 then {⟨1, by decide⟩, r0, ⟨3, by decide⟩, ⟨4, by decide⟩}
                  else {r0, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩}) := by
    intro r1 hr1
    have hf := Finset.mem_filter.mp hr1
    have hfar := hf.2
    refine Finset.mem_sdiff.mpr ⟨hf.1, ?_⟩
    split_ifs <;> (simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro heq; have hv := congrArg Fin.val heq; (try dsimp at hv); omega))
  have hcard4 : (if 3 ≤ r0.val then ({⟨r0.val - 2, by have := r0.isLt; omega⟩, ⟨r0.val - 1, by have := r0.isLt; omega⟩, r0, ⟨r0.val + 1, h2⟩} : Finset (Fin R_MID))
      else if r0.val = 2 then {⟨1, by decide⟩, r0, ⟨3, by decide⟩, ⟨4, by decide⟩}
      else {r0, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩}).card = 4 := by
    split_ifs
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
      · intro h; have := congrArg Fin.val h; dsimp at this; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, fun h => by have := congrArg Fin.val h; dsimp at this; omega, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
      · decide
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, by decide, by decide⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
      · decide
      · decide
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, fun h => by have := congrArg Fin.val h; dsimp at this; omega, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
  have hsubR : (if 3 ≤ r0.val then ({⟨r0.val - 2, by have := r0.isLt; omega⟩, ⟨r0.val - 1, by have := r0.isLt; omega⟩, r0, ⟨r0.val + 1, h2⟩} : Finset (Fin R_MID))
      else if r0.val = 2 then {⟨1, by decide⟩, r0, ⟨3, by decide⟩, ⟨4, by decide⟩}
      else {r0, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩}) ⊆ rowsPos := by
    intro x hx; split_ifs at hx <;> (simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by (try dsimp); omega⟩)
  calc _ ≤ (rowsPos \ _).card := Finset.card_le_card hsub
    _ = rowsPos.card - 4 := by rw [Finset.card_sdiff_of_subset hsubR, hcard4]
    _ = 11 := by rw [card_rowsPos]

theorem sum_extendB1_wt_le {q : Nat} (hq : q ≤ 84) (b : SR2Base q) (hB : b.hasTop = true) :
    ((extendB1 b hB).map SR2B1.wt).sum ≤ b.wt * fExtB_q q := by
  classical
  have ⟨h21_card, hq21⟩ := sr2Base_card_union_ge21 b hB
  have h14_card := (b.hWstar_card.2 hB).1
  have h7_card := b.hWtop_card.2 hB
  have hcard_emb : ∀ (W : Finset (Fin q)) (m : Nat),
      (Finset.univ : Finset (Fin m ↪ ↥(Finset.univ \ W : Finset (Fin q)))).card =
      ∏ i ∈ Finset.range m, (q - W.card - i) := fun W m => by
    rw [Finset.card_univ, card_embedding_fin_any, Fintype.card_coe,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hfall_sdiff : ∀ {W : Finset (Fin q)} {c m : Nat} (hc : c ≤ W.card) (hm : 1 ≤ m) (hqc : c ≤ q),
      ((∏ i ∈ Finset.range m, (q - W.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ m)⁻¹ ≤ exactFallPow (q - c) m 9 := by
    intro W c m hc hm hqc
    have hmono : (∏ i ∈ Finset.range m, (q - W.card - i)) ≤ ∏ i ∈ Finset.range m, (q - c - i) :=
      Finset.prod_le_prod' fun i _ => by omega
    calc ((∏ i ∈ Finset.range m, (q - W.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ m)⁻¹
        ≤ ((∏ i ∈ Finset.range m, (q - c - i) : Nat) : ℚ) * ((512 : ℚ) ^ m)⁻¹ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hmono) (by positivity)
      _ = (∏ i ∈ Finset.range m, ((q - c - i : Nat) : ℚ)) * ((512 : ℚ) ^ m)⁻¹ := by push_cast; rfl
      _ ≤ exactFallPow (q - c) m 9 := fallPow_mul_inv_le_exactFallPow hm (by omega)
  have hRfar_le := card_RfarB_le b.rStar b.hrStar (b.hrTop hB)
  have hblksDiff : ((Finset.univ : Finset (Fin 64)).filter fun b1 => b1.val / 8 ≠ b.cTop.val % 8).card = 56 :=
    card_blksDiff_mod ⟨b.cTop.val % 8, Nat.mod_lt _ (by decide)⟩
  have hblksSame : ((Finset.univ : Finset (Fin 64)).filter fun b1 => b1.val / 8 = b.cTop.val % 8).card = 8 :=
    card_blksSame_mod ⟨b.cTop.val % 8, Nat.mod_lt _ (by decide)⟩
  have hL6c : (Finset.powersetCard 6 (Finset.univ : Finset (Fin 8))).card = 28 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  have hL5c : (Finset.powersetCard 5 (Finset.univ : Finset (Fin 8))).card = 56 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  have hL7c : (Finset.powersetCard 7 (Finset.univ : Finset (Fin 8))).card = 8 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  unfold extendB1; dsimp only
  refine le_trans (show _ ≤
      b.wt * (((11 * 64 : Nat) : ℚ) * exactFallPow q 8 9) +
      b.wt * ((64 : ℚ) * exactFallPow (q - 14) 6 9) +
      b.wt * ((64 : ℚ) * exactFallPow (q - 21) 5 9) +
      b.wt * (((56 * 28 : Nat) : ℚ) * exactFallPow (q - 21) 6 9 + ((8 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9) +
      b.wt * (((64 * 8 : Nat) : ℚ) * exactFallPow (q - 7) 7 9) by
    simp only [List.map_append, List.sum_append]
    refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_
    · simp only [List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
      rw [list_map_const_sum _ _ _ (fun _ _ => by
        rw [list_map_const_sum _ _ _ (fun _ _ => by
          rw [list_map_const_sum _ (b.wt * ((512 : ℚ) ^ 8)⁻¹) _ (fun _ _ => mkSR2B1_wt ..),
              Finset.length_toList, Finset.card_univ, card_embedding_fin_any, Fintype.card_fin]),
          Finset.length_toList, Finset.card_univ, Fintype.card_fin]),
        List.length_attach, Finset.length_toList]
      have hle11 : ((rowsPos.filter fun r1 : Fin R_MID => r1.val + 3 ≤ b.rStar.val ∨ b.rStar.val + 4 ≤ r1.val).card : ℚ) ≤ 11 := by
        exact_mod_cast hRfar_le
      have hfp := fallPow_mul_inv_le_exactFallPow (q := q) (k := 8) (by decide) (by omega)
      calc _ ≤ 11 * ((64 : ℚ) * (((∏ i ∈ Finset.range 8, (q - i) : Nat) : ℚ) * (b.wt * ((512 : ℚ) ^ 8)⁻¹))) := by
              nlinarith [show (0 : ℚ) ≤ (64 : ℚ) * (((∏ i ∈ Finset.range 8, (q - i) : Nat) : ℚ) * (b.wt * ((512 : ℚ) ^ 8)⁻¹)) by have := b.wt_nonneg; positivity]
        _ = b.wt * (((11 * 64 : Nat) : ℚ) * ((∏ i ∈ Finset.range 8, ((q - i : Nat) : ℚ)) * ((512 : ℚ) ^ 8)⁻¹)) := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by positivity)) b.wt_nonneg
    · by_cases hc : 3 ≤ b.rStar.val
      · simp only [dif_pos hc, List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
        rw [list_map_const_sum _ _ _ (fun _ _ => by
          rw [list_map_const_sum _ (b.wt * ((512 : ℚ) ^ 6)⁻¹) _ (fun _ _ => mkSR2B1_wt ..),
              Finset.length_toList, hcard_emb]),
          Finset.length_toList, Finset.card_univ, Fintype.card_fin]
        have hfp := hfall_sdiff (W := b.Wstar) (c := 14) (m := 6) h14_card (by decide) (by omega)
        calc ((64 : Nat) : ℚ) * (((∏ i ∈ Finset.range 6, (q - b.Wstar.card - i) : Nat) : ℚ) * (b.wt * ((512 : ℚ) ^ 6)⁻¹))
            = b.wt * (64 * (((∏ i ∈ Finset.range 6, (q - b.Wstar.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 6)⁻¹)) := by push_cast; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by norm_num)) b.wt_nonneg
      · simp only [dif_neg hc, List.map_nil, List.sum_nil]
        exact mul_nonneg b.wt_nonneg (mul_nonneg (by norm_num) (exactFallPow_nonneg _ _ _))
    · by_cases hc : 2 ≤ b.rStar.val
      · simp only [dif_pos hc, List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
        rw [list_map_const_sum _ _ _ (fun _ _ => by
          rw [list_map_const_sum _ (b.wt * ((512 : ℚ) ^ 5)⁻¹) _ (fun _ _ => mkSR2B1_wt ..),
              Finset.length_toList, hcard_emb]),
          Finset.length_toList, Finset.card_univ, Fintype.card_fin]
        have hfp := hfall_sdiff (W := b.Wstar ∪ b.Wtop) (c := 21) (m := 5) h21_card (by decide) hq21
        calc ((64 : Nat) : ℚ) * (((∏ i ∈ Finset.range 5, (q - (b.Wstar ∪ b.Wtop).card - i) : Nat) : ℚ) * (b.wt * ((512 : ℚ) ^ 5)⁻¹))
            = b.wt * (64 * (((∏ i ∈ Finset.range 5, (q - (b.Wstar ∪ b.Wtop).card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 5)⁻¹)) := by push_cast; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by norm_num)) b.wt_nonneg
      · simp only [dif_neg hc, List.map_nil, List.sum_nil]
        exact mul_nonneg b.wt_nonneg (mul_nonneg (by norm_num) (exactFallPow_nonneg _ _ _))
    · by_cases hc : b.rStar.val + 2 < R_MID
      · simp only [dif_pos hc, List.map_append, List.sum_append, List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def, mul_add]
        refine add_le_add ?_ ?_
        · rw [list_map_const_sum _ _ _ (fun _ _ => by
            rw [list_map_const_sum _ _ _ (fun _ _ => by
              rw [list_map_const_sum _ (b.wt * ((512 : ℚ) ^ 6)⁻¹) _ (fun _ _ => mkSR2B1_wt ..),
                  Finset.length_toList, hcard_emb]),
              List.length_attach, Finset.length_toList, hL6c]),
            Finset.length_toList, hblksDiff]
          have hfp := hfall_sdiff (W := b.Wstar ∪ b.Wtop) (c := 21) (m := 6) h21_card (by decide) hq21
          calc ((56 : Nat) : ℚ) * (((28 : Nat) : ℚ) * (((∏ i ∈ Finset.range 6, (q - (b.Wstar ∪ b.Wtop).card - i) : Nat) : ℚ) * (b.wt * ((512 : ℚ) ^ 6)⁻¹)))
              = b.wt * (((56 * 28 : Nat) : ℚ) * (((∏ i ∈ Finset.range 6, (q - (b.Wstar ∪ b.Wtop).card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 6)⁻¹)) := by push_cast; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by positivity)) b.wt_nonneg
        · rw [list_map_const_sum _ _ _ (fun _ _ => by
            rw [list_map_const_sum _ _ _ (fun _ _ => by
              rw [list_map_const_sum _ (b.wt * ((512 : ℚ) ^ 5)⁻¹) _ (fun _ _ => mkSR2B1_wt ..),
                  Finset.length_toList, hcard_emb]),
              List.length_attach, Finset.length_toList, hL5c]),
            Finset.length_toList, hblksSame]
          have hfp := hfall_sdiff (W := b.Wstar ∪ b.Wtop) (c := 21) (m := 5) h21_card (by decide) hq21
          calc ((8 : Nat) : ℚ) * (((56 : Nat) : ℚ) * (((∏ i ∈ Finset.range 5, (q - (b.Wstar ∪ b.Wtop).card - i) : Nat) : ℚ) * (b.wt * ((512 : ℚ) ^ 5)⁻¹)))
              = b.wt * (((8 * 56 : Nat) : ℚ) * (((∏ i ∈ Finset.range 5, (q - (b.Wstar ∪ b.Wtop).card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 5)⁻¹)) := by push_cast; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by positivity)) b.wt_nonneg
      · simp only [dif_neg hc, List.map_nil, List.sum_nil]
        exact mul_nonneg b.wt_nonneg (add_nonneg (mul_nonneg (by positivity) (exactFallPow_nonneg _ _ _)) (mul_nonneg (by positivity) (exactFallPow_nonneg _ _ _)))
    · by_cases hc : b.rStar.val + 3 < R_MID
      · simp only [dif_pos hc, List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
        rw [list_map_const_sum _ _ _ (fun _ _ => by
          rw [list_map_const_sum _ _ _ (fun _ _ => by
            rw [list_map_const_sum _ (b.wt * ((512 : ℚ) ^ 7)⁻¹) _ (fun _ _ => mkSR2B1_wt ..),
                Finset.length_toList, hcard_emb]),
            List.length_attach, Finset.length_toList, hL7c]),
          Finset.length_toList, Finset.card_univ, Fintype.card_fin]
        have hfp := hfall_sdiff (W := b.Wtop) (c := 7) (m := 7) (le_of_eq h7_card.symm) (by decide) (by omega)
        calc ((64 : Nat) : ℚ) * (((8 : Nat) : ℚ) * (((∏ i ∈ Finset.range 7, (q - b.Wtop.card - i) : Nat) : ℚ) * (b.wt * ((512 : ℚ) ^ 7)⁻¹)))
            = b.wt * (((64 * 8 : Nat) : ℚ) * (((∏ i ∈ Finset.range 7, (q - b.Wtop.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 7)⁻¹)) := by push_cast; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by positivity)) b.wt_nonneg
      · simp only [dif_neg hc, List.map_nil, List.sum_nil]
        exact mul_nonneg b.wt_nonneg (mul_nonneg (by positivity) (exactFallPow_nonneg _ _ _))) ?_
  calc _ = b.wt * (((11 * 64 : Nat) : ℚ) * exactFallPow q 8 9 + (64 : ℚ) * exactFallPow (q - 14) 6 9 +
          (64 : ℚ) * exactFallPow (q - 21) 5 9 + ((56 * 28 : Nat) : ℚ) * exactFallPow (q - 21) 6 9 +
          ((8 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 + ((64 * 8 : Nat) : ℚ) * exactFallPow (q - 7) 7 9) := by ring
    _ ≤ b.wt * fExtB_q q := mul_le_mul_of_nonneg_left (b1_uniform_le hq hq21) b.wt_nonneg

theorem exists_extendB1_of_row {q : Nat} (pf : Fin q → HMsgBody)
    (b : SR2Base q) (hbB : b ∈ baseBList q)
    (hb_hit : b.bs.hit (fun ki => (pathToDigits (pf ki.2).path53).1 ki.1))
    (hWstar_hit : ∀ i ∈ b.Wstar, ∃ b0 ∈ b.bStar, ∃ lf : Fin 8,
      Hit3 (fun u => (pathToDigits (pf u).path53).1) i b.rStar b.hrStar b0 lf)
    (hWtop_hit : ∀ i ∈ b.Wtop, ∃ lf : Fin 8,
      Hit3 (fun u => (pathToDigits (pf u).path53).1) i ⟨b.rStar.val + 1, b.hrTop (baseBList_hasTop_true hbB)⟩
        (by dsimp; omega) b.cTop lf)
    (r1 : Fin R_MID) (hr1 : 1 ≤ r1.val) (hr1_ne : r1 ≠ b.rStar) (hr1_ne1 : r1.val ≠ b.rStar.val + 1)
    (b1 : Fin 64) (hb1 : ClosedBlock (List.ofFn pf) r1 b1)
    (hcl_rS : closedBlocksAt (List.ofFn pf) b.rStar = b.bStar)
    (huncl1 : ∀ hr1' : r1.val + 1 < R_MID, r1.val + 1 ≠ b.rStar.val →
      closedBlocksAt (List.ofFn pf) ⟨r1.val + 1, hr1'⟩ = ∅) :
    ∃ s1 ∈ extendB1 b (baseBList_hasTop_true hbB),
      s1.r1 = r1 ∧ s1.b1 = b1 ∧
      s1.bs.hit (fun ki => (pathToDigits (pf ki.2).path53).1 ki.1) ∧
      (∀ i ∈ s1.W1, ∃ lf : Fin 8, Hit3 (fun u => (pathToDigits (pf u).path53).1) i r1 hr1 b1 lf) := by
  classical
  have hB := baseBList_hasTop_true hbB
  set rS := b.rStar
  set pd : Fin q → Fin 17 → Fin 8 := fun u => (pathToDigits (pf u).path53).1
  set g : Fin 17 × Fin q → Fin 8 := fun ki => pd ki.2 ki.1
  set exclST : Finset (Fin q) := b.Wstar ∪ b.Wtop
  have hdir_free : r1.val + 1 ≠ rS.val → ∀ lf : Fin 8, ∃ i : Fin q, Hit3 pd i r1 hr1 b1 lf := fun hneS lf =>
    closedBlock_direct_of_not_child pf r1 b1 hb1 lf fun hr1' hch => by
      have hm : childBlk b1 lf ∈ closedBlocksAt (List.ofFn pf) ⟨r1.val + 1, hr1'⟩ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
      rw [huncl1 hr1' hneS] at hm; exact Finset.notMem_empty _ hm
  by_cases hfar : r1.val + 3 ≤ rS.val ∨ rS.val + 4 ≤ r1.val
  · have hdir := hdir_free (by omega)
    let wf : Fin 8 → Fin q := fun lf => (hdir lf).choose
    have hwf : ∀ lf, Hit3 pd (wf lf) r1 hr1 b1 lf := fun lf => (hdir lf).choose_spec
    let w : Fin 8 ↪ Fin q := ⟨wf, fun a c hac => (hit3_inj_same_row (hwf a) (hac ▸ hwf c)).2⟩
    have hr1M : r1 ∈ (rowsPos.filter fun r : Fin R_MID => r.val + 3 ≤ rS.val ∨ rS.val + 4 ≤ r.val).toList :=
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1⟩, hfar⟩)
    unfold extendB1
    refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨⟨r1, hr1M⟩, List.mem_attach _ _,
        List.mem_flatMap.mpr ⟨b1, (by simp only [Finset.mem_toList, Finset.mem_univ]),
          List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩)))), rfl, rfl,
      mkSR2B1_hit hb_hit hwf, fun i hi => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact ⟨j, hwf j⟩⟩
  · have hcases : r1.val + 2 = rS.val ∨ r1.val + 1 = rS.val ∨ r1.val = rS.val + 2 ∨ r1.val = rS.val + 3 := by
      have hne : r1.val ≠ rS.val := fun h => hr1_ne (Fin.ext h); omega
    rcases hcases with hm2 | hm1 | hp2 | hp3
    · -- `r1 = rS - 2`
      have hc : 3 ≤ rS.val := by omega
      have hr1_eq : (⟨rS.val - 2, by have := rS.isLt; unfold R_MID at *; omega⟩ : Fin R_MID) = r1 := Fin.ext (by dsimp; omega)
      let badS : Finset (Fin 8) := b.bStar.image fun b0 => ⟨b0.val / 8, by omega⟩
      have hgood : 6 ≤ (Finset.univ \ badS).card := by
        have hb : badS.card ≤ 2 := Finset.card_image_le.trans (le_of_eq b.hbStar)
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
      let L6 := detSubset (Finset.univ \ badS) hgood
      have hL6 := detSubset_spec (Finset.univ \ badS) hgood
      let eL : Fin 6 ↪ Fin 8 := finsetEmbCastB L6 hL6.2
      have hdir0 := hdir_free (by omega)
      let wf : Fin 6 → ↥(Finset.univ \ b.Wstar : Finset (Fin q)) := fun j =>
        ⟨(hdir0 (eL j)).choose, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmS => by
          obtain ⟨b0, hb0, lf0, h0⟩ := hWstar_hit _ hmS
          have hidx : (⟨r1.val + 1, by have := r1.isLt; unfold R_MID at *; omega⟩ : Fin 17) =
              ⟨rS.val - 1, by have := rS.isLt; unfold R_MID at *; omega⟩ := Fin.ext (by dsimp; omega)
          have hlf : eL j = ⟨b0.val / 8, by omega⟩ := ((hdir0 (eL j)).choose_spec.2.2).symm.trans ((congrArg (pd _) hidx).trans h0.1)
          exact (Finset.mem_sdiff.mp (hL6.1 (finsetEmb_mem L6 (Fin.cast hL6.2.symm j)))).2 (Finset.mem_image.mpr ⟨b0, hb0, hlf.symm⟩)⟩⟩
      have hwf : ∀ j, Hit3 pd (wf j).1 r1 hr1 b1 (eL j) := fun j => (hdir0 (eL j)).choose_spec
      let w : Fin 6 ↪ ↥(Finset.univ \ b.Wstar : Finset (Fin q)) :=
        ⟨wf, fun a c hac => eL.injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hac ▸ hwf c)).2⟩
      unfold extendB1; dsimp only; dsimp only [rS] at hc; rw [dif_pos hc]
      refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨b1, (by simp only [Finset.mem_toList, Finset.mem_univ]),
          List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩)))), hr1_eq, rfl, ?_, ?_⟩
      · refine mkSR2B1_hit hb_hit (fun j => ?_)
        have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r1 → Hit3 pd (wf j).1 r' hr' b1 (eL j) := by
          intro r' hr' heq; subst heq; exact hwf j
        exact hcast _ (by dsimp; omega) hr1_eq
      · intro i hi; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact ⟨eL j, hwf j⟩
    · -- `r1 = rS - 1`
      have hc : 2 ≤ rS.val := by omega
      have hr1_eq : (⟨rS.val - 1, by have := rS.isLt; unfold R_MID at *; omega⟩ : Fin R_MID) = r1 := Fin.ext (by dsimp; omega)
      let bad : Finset (Fin 8) := (Finset.univ.filter fun lf => childBlk b1 lf ∈ b.bStar) ∪ {⟨b.cTop.val / 8, by omega⟩}
      have hbad : bad.card ≤ 3 := by
        have h1 : (Finset.univ.filter fun lf : Fin 8 => childBlk b1 lf ∈ b.bStar).card ≤ 2 := by
          calc _ = ((Finset.univ.filter fun lf : Fin 8 => childBlk b1 lf ∈ b.bStar).image (childBlk b1)).card :=
                (Finset.card_image_of_injective _ (fun x y h => by have := congrArg Fin.val h; dsimp [childBlk] at this; exact Fin.ext (by omega))).symm
            _ ≤ b.bStar.card := Finset.card_le_card fun x hx => by obtain ⟨lf, hlf, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp hlf).2
            _ = 2 := b.hbStar
        exact (Finset.card_union_le _ _).trans (by simp; omega)
      have hgood : 5 ≤ (Finset.univ \ bad).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
      let L5 := detSubset (Finset.univ \ bad) hgood
      have hL5 := detSubset_spec (Finset.univ \ bad) hgood
      let eL : Fin 5 ↪ Fin 8 := finsetEmbCastB L5 hL5.2
      have hdir : ∀ j : Fin 5, ∃ i : ↥(Finset.univ \ exclST : Finset (Fin q)), Hit3 pd i.1 r1 hr1 b1 (eL j) := fun j => by
        have hnb : eL j ∉ bad := (Finset.mem_sdiff.mp (hL5.1 (finsetEmb_mem L5 (Fin.cast hL5.2.symm j)))).2
        have hnc : childBlk b1 (eL j) ∉ b.bStar := fun h => hnb (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        have hnt : eL j ≠ ⟨b.cTop.val / 8, by omega⟩ := fun h => hnb (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
        obtain ⟨i, hi⟩ := closedBlock_direct_of_not_child pf r1 b1 hb1 (eL j) fun hr1' hch => by
          have hre : (⟨r1.val + 1, hr1'⟩ : Fin R_MID) = rS := Fin.ext hm1
          have hm : childBlk b1 (eL j) ∈ closedBlocksAt (List.ofFn pf) rS := by rw [← hre]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
          rw [hcl_rS] at hm; exact hnc hm
        have hni : i ∉ exclST := fun hmU => by
          rcases Finset.mem_union.mp hmU with hmS | hmT
          · obtain ⟨b0, hb0, lf0, h0⟩ := hWstar_hit i hmS
            have hre : (⟨r1.val + 1, by have := rS.isLt; omega⟩ : Fin R_MID) = rS := Fin.ext hm1
            have h0' : Hit3 pd i ⟨r1.val + 1, by have := rS.isLt; omega⟩ (by dsimp; omega) b0 lf0 := by
              have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = rS → Hit3 pd i r' hr' b0 lf0 := by
                intro r' hr' heq; subst heq; exact h0
              exact hcast _ _ hre
            exact hnc ((direct_witness_disjoint_from_row_above hi h0').symm ▸ hb0)
          · obtain ⟨lfT, hT⟩ := hWtop_hit i hmT
            have hidx : (⟨r1.val + 1, by have := r1.isLt; unfold R_MID at *; omega⟩ : Fin 17) =
                ⟨rS.val + 1 - 1, by have := b.hrTop hB; unfold R_MID at *; omega⟩ := Fin.ext (by dsimp; omega)
            exact hnt ((hi.2.2).symm.trans ((congrArg (pd i) hidx).trans hT.1))
        exact ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hni⟩⟩, hi⟩
      let wf : Fin 5 → ↥(Finset.univ \ exclST : Finset (Fin q)) := fun j => (hdir j).choose
      have hwf : ∀ j, Hit3 pd (wf j).1 r1 hr1 b1 (eL j) := fun j => (hdir j).choose_spec
      let w : Fin 5 ↪ ↥(Finset.univ \ exclST : Finset (Fin q)) :=
        ⟨wf, fun a c hac => eL.injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hac ▸ hwf c)).2⟩
      unfold extendB1; dsimp only; dsimp only [rS] at hc; rw [dif_pos hc]
      refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨b1, (by simp only [Finset.mem_toList, Finset.mem_univ]),
          List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩))), hr1_eq, rfl, ?_, ?_⟩
      · refine mkSR2B1_hit hb_hit (fun j => ?_)
        have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r1 → Hit3 pd (wf j).1 r' hr' b1 (eL j) := by
          intro r' hr' heq; subst heq; exact hwf j
        exact hcast _ (by dsimp; omega) hr1_eq
      · intro i hi; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact ⟨eL j, hwf j⟩
    · -- `r1 = rS + 2`
      have hc : rS.val + 2 < R_MID := by rw [← hp2]; exact r1.isLt
      have hr1_eq : (⟨rS.val + 2, hc⟩ : Fin R_MID) = r1 := Fin.ext hp2.symm
      have hdir0 := hdir_free (by omega)
      let wf8 : Fin 8 → Fin q := fun lf => (hdir0 lf).choose
      have hwf8 : ∀ lf, Hit3 pd (wf8 lf) r1 hr1 b1 lf := fun lf => (hdir0 lf).choose_spec
      have hwinj : Function.Injective wf8 := fun a c hac => (hit3_inj_same_row (hwf8 a) (hac ▸ hwf8 c)).2
      have hmemS : ∀ lf, wf8 lf ∈ b.Wstar → wf8 lf ∈ b.starHitsLeaf ⟨b1.val / 8, by omega⟩ := fun lf hmS => by
        have hidx : (⟨rS.val + 1, by have := rS.isLt; unfold R_MID at *; omega⟩ : Fin 17) =
            ⟨r1.val - 1, by have := r1.isLt; unfold R_MID at *; omega⟩ := Fin.ext (by dsimp; omega)
        exact b.mem_starHitsLeaf_of_hit g (baseBList_Wstar_surj hbB) hb_hit hmS (by dsimp [g]; rw [hidx]; exact (hwf8 lf).1)
      by_cases hsame : b1.val / 8 = b.cTop.val % 8
      · -- `b1 / 8 = cTop % 8`: `≤ 2` in `Wstar` + `≤ 1` in `Wtop` ⇒ `L5`
        let bad : Finset (Fin 8) := Finset.univ.filter fun lf => wf8 lf ∈ exclST
        have hbad : bad.card ≤ 3 := by
          calc bad.card = (bad.image wf8).card := (Finset.card_image_of_injective _ hwinj).symm
            _ ≤ (b.starHitsLeaf ⟨b1.val / 8, by omega⟩ ∪ b.topHitsLeaf ⟨b1.val % 8, Nat.mod_lt _ (by decide)⟩).card :=
                Finset.card_le_card fun i hi => by
                  obtain ⟨lf, hlf, rfl⟩ := Finset.mem_image.mp hi
                  rcases Finset.mem_union.mp (Finset.mem_filter.mp hlf).2 with hmS | hmT
                  · exact Finset.mem_union_left _ (hmemS lf hmS)
                  · refine Finset.mem_union_right _ (b.mem_topHitsLeaf_of_hit hB g (baseBList_Wtop_surj hbB) hb_hit hmT ?_)
                    have hidx : (⟨rS.val + 2, by have := b.hrTop hB; unfold R_MID at *; omega⟩ : Fin 17) =
                        ⟨r1.val, by have := r1.isLt; unfold R_MID at *; omega⟩ := Fin.ext hp2.symm
                    dsimp [g]; rw [hidx]; exact (hwf8 lf).2.1
            _ ≤ (b.starHitsLeaf ⟨b1.val / 8, by omega⟩).card + (b.topHitsLeaf ⟨b1.val % 8, Nat.mod_lt _ (by decide)⟩).card := Finset.card_union_le ..
            _ ≤ 3 := by have := b.card_starHitsLeaf_le_two ⟨b1.val / 8, by omega⟩; have := b.card_topHitsLeaf_le_one ⟨b1.val % 8, Nat.mod_lt _ (by decide)⟩; omega
        have hgood : 5 ≤ (Finset.univ \ bad).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨L5, hL5sub, hL5c⟩ := Finset.exists_subset_card_eq hgood
        have hL5M : L5 ∈ Finset.powersetCard 5 (Finset.univ : Finset (Fin 8)) := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hL5c⟩
        let eL : Fin 5 ↪ Fin 8 := finsetEmbCastB L5 hL5c
        let wf : Fin 5 → ↥(Finset.univ \ exclST : Finset (Fin q)) := fun j =>
          ⟨wf8 (eL j), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => (Finset.mem_sdiff.mp (hL5sub (finsetEmb_mem L5 (Fin.cast hL5c.symm j)))).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)⟩⟩
        let w : Fin 5 ↪ ↥(Finset.univ \ exclST : Finset (Fin q)) :=
          ⟨wf, fun a c hac => eL.injective (hwinj (congrArg Subtype.val hac))⟩
        unfold extendB1; dsimp only; dsimp only [rS] at hc; rw [dif_pos hc]
        refine ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨b1, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame⟩),
           List.mem_flatMap.mpr ⟨⟨L5, Finset.mem_toList.mpr hL5M⟩, List.mem_attach _ _,
             List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩))), hr1_eq, rfl, ?_, ?_⟩
        · refine mkSR2B1_hit hb_hit (fun j => ?_)
          have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r1 → Hit3 pd (wf8 (eL j)) r' hr' b1 (eL j) := by
            intro r' hr' heq; subst heq; exact hwf8 (eL j)
          exact hcast _ (by dsimp; omega) hr1_eq
        · intro i hi; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact ⟨eL j, hwf8 (eL j)⟩
      · -- `b1 / 8 ≠ cTop % 8`: NO witness hits `Wtop`, at most `2` hit `Wstar` ⇒ `L6`
        have hnotT : ∀ lf, wf8 lf ∉ b.Wtop := fun lf hmT => by
          obtain ⟨lfT, hT⟩ := hWtop_hit (wf8 lf) hmT
          have hidx : (⟨r1.val - 1, by have := r1.isLt; unfold R_MID at *; omega⟩ : Fin 17) =
              ⟨rS.val + 1, by have := b.hrTop hB; unfold R_MID at *; omega⟩ := Fin.ext (by dsimp; omega)
          have heq := ((hwf8 lf).1).symm.trans ((congrArg (pd (wf8 lf)) hidx).trans hT.2.1)
          exact hsame (congrArg Fin.val heq)
        let bad : Finset (Fin 8) := Finset.univ.filter fun lf => wf8 lf ∈ b.Wstar
        have hbad : bad.card ≤ 2 := by
          calc bad.card = (bad.image wf8).card := (Finset.card_image_of_injective _ hwinj).symm
            _ ≤ (b.starHitsLeaf ⟨b1.val / 8, by omega⟩).card := Finset.card_le_card fun i hi => by
                obtain ⟨lf, hlf, rfl⟩ := Finset.mem_image.mp hi; exact hmemS lf (Finset.mem_filter.mp hlf).2
            _ ≤ 2 := b.card_starHitsLeaf_le_two _
        have hgood : 6 ≤ (Finset.univ \ bad).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨L6, hL6sub, hL6c⟩ := Finset.exists_subset_card_eq hgood
        have hL6M : L6 ∈ Finset.powersetCard 6 (Finset.univ : Finset (Fin 8)) := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hL6c⟩
        let eL : Fin 6 ↪ Fin 8 := finsetEmbCastB L6 hL6c
        let wf : Fin 6 → ↥(Finset.univ \ exclST : Finset (Fin q)) := fun j =>
          ⟨wf8 (eL j), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm =>
            (Finset.mem_union.mp hm).elim (fun hmS => (Finset.mem_sdiff.mp (hL6sub (finsetEmb_mem L6 (Fin.cast hL6c.symm j)))).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmS⟩)) (hnotT (eL j))⟩⟩
        let w : Fin 6 ↪ ↥(Finset.univ \ exclST : Finset (Fin q)) :=
          ⟨wf, fun a c hac => eL.injective (hwinj (congrArg Subtype.val hac))⟩
        unfold extendB1; dsimp only; dsimp only [rS] at hc; rw [dif_pos hc]
        refine ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨b1, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame⟩),
           List.mem_flatMap.mpr ⟨⟨L6, Finset.mem_toList.mpr hL6M⟩, List.mem_attach _ _,
             List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩))), hr1_eq, rfl, ?_, ?_⟩
        · refine mkSR2B1_hit hb_hit (fun j => ?_)
          have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r1 → Hit3 pd (wf8 (eL j)) r' hr' b1 (eL j) := by
            intro r' hr' heq; subst heq; exact hwf8 (eL j)
          exact hcast _ (by dsimp; omega) hr1_eq
        · intro i hi; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact ⟨eL j, hwf8 (eL j)⟩
    · -- `r1 = rS + 3`: at most `1` hits `Wtop` (`topHitsLeaf ⟨b1 / 8⟩`) ⇒ `L7`
      have hc : rS.val + 3 < R_MID := by rw [← hp3]; exact r1.isLt
      have hr1_eq : (⟨rS.val + 3, hc⟩ : Fin R_MID) = r1 := Fin.ext hp3.symm
      have hdir0 := hdir_free (by omega)
      let wf8 : Fin 8 → Fin q := fun lf => (hdir0 lf).choose
      have hwf8 : ∀ lf, Hit3 pd (wf8 lf) r1 hr1 b1 lf := fun lf => (hdir0 lf).choose_spec
      have hwinj : Function.Injective wf8 := fun a c hac => (hit3_inj_same_row (hwf8 a) (hac ▸ hwf8 c)).2
      let bad : Finset (Fin 8) := Finset.univ.filter fun lf => wf8 lf ∈ b.Wtop
      have hbad : bad.card ≤ 1 := by
        calc bad.card = (bad.image wf8).card := (Finset.card_image_of_injective _ hwinj).symm
          _ ≤ (b.topHitsLeaf ⟨b1.val / 8, by omega⟩).card := Finset.card_le_card fun i hi => by
              obtain ⟨lf, hlf, rfl⟩ := Finset.mem_image.mp hi
              refine b.mem_topHitsLeaf_of_hit hB g (baseBList_Wtop_surj hbB) hb_hit (Finset.mem_filter.mp hlf).2 ?_
              have hidx : (⟨rS.val + 2, by have := b.hrTop hB; unfold R_MID at *; omega⟩ : Fin 17) =
                  ⟨r1.val - 1, by have := r1.isLt; unfold R_MID at *; omega⟩ := Fin.ext (by dsimp; omega)
              dsimp [g]; rw [hidx]; exact (hwf8 lf).1
          _ ≤ 1 := b.card_topHitsLeaf_le_one _
      have hgood : 7 ≤ (Finset.univ \ bad).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨L7, hL7sub, hL7c⟩ := Finset.exists_subset_card_eq hgood
      have hL7M : L7 ∈ Finset.powersetCard 7 (Finset.univ : Finset (Fin 8)) := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hL7c⟩
      let eL : Fin 7 ↪ Fin 8 := finsetEmbCastB L7 hL7c
      let wf : Fin 7 → ↥(Finset.univ \ b.Wtop : Finset (Fin q)) := fun j =>
        ⟨wf8 (eL j), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => (Finset.mem_sdiff.mp (hL7sub (finsetEmb_mem L7 (Fin.cast hL7c.symm j)))).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)⟩⟩
      let w : Fin 7 ↪ ↥(Finset.univ \ b.Wtop : Finset (Fin q)) :=
        ⟨wf, fun a c hac => eL.injective (hwinj (congrArg Subtype.val hac))⟩
      unfold extendB1; dsimp only; dsimp only [rS] at hc; rw [dif_pos hc]
      refine ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨b1, (by simp only [Finset.mem_toList, Finset.mem_univ]),
        List.mem_flatMap.mpr ⟨⟨L7, Finset.mem_toList.mpr hL7M⟩, List.mem_attach _ _,
          List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩), hr1_eq, rfl, ?_, ?_⟩
      · refine mkSR2B1_hit hb_hit (fun j => ?_)
        have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r1 → Hit3 pd (wf8 (eL j)) r' hr' b1 (eL j) := by
          intro r' hr' heq; subst heq; exact hwf8 (eL j)
        exact hcast _ (by dsimp; omega) hr1_eq
      · intro i hi; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact ⟨eL j, hwf8 (eL j)⟩

theorem uc_sr2_b1_bound (q : Nat) (hq : q ≤ 84) :
    expectedValue (sampleList bodyDist q) (fun P => ind (E_sr2_B1 P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal ((pSrB_q q * fExtB_q q * wcSrA2_q q : ℚ) : ℝ) := by
  classical
  let listB1 : List (SR2B1 q) := (baseBList q).attach.flatMap fun x => extendB1 x.1 (baseBList_hasTop_true x.2)
  let packB1 : SR2B1 q → Nat × List GridSeg := fun s =>
    let t := sort3 s.base.rStar.val (s.base.rStar.val + 1) s.r1.val
    sr2Pack3 t.1 t.2.1 t.2.2
  have hne_all : ∀ s : SR2B1 q,
      s.base.rStar.val ≠ s.base.rStar.val + 1 ∧ s.base.rStar.val ≠ s.r1.val ∧ s.base.rStar.val + 1 ≠ s.r1.val := fun s =>
    ⟨by omega, fun h => s.hr1_ne (Fin.ext h.symm), s.hr1_ne1.symm⟩
  have hpack_valid : ∀ s : SR2B1 q,
      PackValid (packB1 s).1 (packB1 s).2 {s.base.rStar.val, s.base.rStar.val + 1, s.r1.val} 4 4 2 := fun s => by
    have ⟨h1, h2, h3⟩ := hne_all s
    have hsp := sort3_spec h1 h2 h3
    dsimp only [packB1]
    rcases ht : sort3 s.base.rStar.val (s.base.rStar.val + 1) s.r1.val with ⟨x0, x1, x2⟩
    rw [ht] at hsp
    have hmem : ∀ z ∈ ({x0, x1, x2} : Finset Nat), 1 ≤ z ∧ z ≤ 15 := fun z hz => by
      rw [hsp.2.2] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      have := s.base.hrStar; have := s.base.hrTop s.hbase_B; have := s.hr1; have := s.r1.isLt; unfold R_MID at *
      rcases hz with rfl | rfl | rfl <;> omega
    have hpv := sr2Pack3_valid (hmem x0 (by simp)).1 hsp.1 hsp.2.1 (hmem x2 (by simp)).2
    rwa [hsp.2.2] at hpv
  have hpack_bnd : ∀ s : SR2B1 q,
      exactTop1D q (packB1 s).1 * ((packB1 s).2.map (GridSeg.bound q)).prod ≤ wcSrA2_q q := fun s => by
    have ⟨h1, h2, h3⟩ := hne_all s
    have hsp := sort3_spec h1 h2 h3
    dsimp only [packB1]
    rcases ht : sort3 s.base.rStar.val (s.base.rStar.val + 1) s.r1.val with ⟨x0, x1, x2⟩
    rw [ht] at hsp
    have hmem : ∀ z ∈ ({x0, x1, x2} : Finset Nat), 1 ≤ z ∧ z ≤ 15 := fun z hz => by
      rw [hsp.2.2] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      have := s.base.hrStar; have := s.base.hrTop s.hbase_B; have := s.hr1; have := s.r1.isLt; unfold R_MID at *
      rcases hz with rfl | rfl | rfl <;> omega
    exact sr2Pack3_bound q (hmem x0 (by simp)).1 hsp.1 hsp.2.1 (hmem x2 (by simp)).2
  let indS : SR2B1 q → (Fin 17 → Fin 8) → (Unit → Fin 4) → (Fin 16 → Fin 40) → (Unit → Fin 60) →
      (Fin 17 × Fin q → Fin 8) → (Fin q → Fin 4) → (Fin 16 → Fin q → Fin 40) → (Fin q → Fin 60) → ℚ :=
    fun s td tx tmr ttr g px pmr ptr =>
      let pv := hpack_valid s
      if s.bs.hit g ∧
         topSliceOk (packB1 s).1 pv.hnt
           (fun j => td ⟨j.val, by have := pv.hnt; omega⟩) (fun j => tmr ⟨j.val, by have := pv.hnt; omega⟩)
           (fun j i => g (⟨j.val, by have := pv.hnt; omega⟩, i)) (fun j => pmr ⟨j.val, by have := pv.hnt; omega⟩) ∧
         (∀ seg ∈ (packB1 s).2, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
      then (1 : ℚ) else 0
  refine ev_ind_cfun_le_avg_grid E_sr2_B1
    (fun td tx tmr ttr g px pmr ptr =>
      ∃ s ∈ listB1,
        let pv := hpack_valid s
        s.bs.hit g ∧
        topSliceOk (packB1 s).1 pv.hnt
          (fun j => td ⟨j.val, by have := pv.hnt; omega⟩) (fun j => tmr ⟨j.val, by have := pv.hnt; omega⟩)
          (fun j i => g (⟨j.val, by have := pv.hnt; omega⟩, i)) (fun j => pmr ⟨j.val, by have := pv.hnt; omega⟩) ∧
        (∀ seg ∈ (packB1 s).2, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr))
    (pSrB_q q * fExtB_q q * wcSrA2_q q) ?_ ?_
  · rintro pf tg ⟨⟨_, rStar, hrStar, hcard2, hle1, ⟨hr1, hc1⟩⟩, hrows3⟩ hcov
    obtain ⟨c1, hc1_eq⟩ := Finset.card_eq_one.mp hc1
    let rTop : Fin R_MID := ⟨rStar.val + 1, hr1⟩
    obtain ⟨b, hb_in, hb_r, hb_B, hb_c, hb_hit, hb_Wstar, hb_Wtop⟩ :=
      exists_baseB_of_row pf rStar hrStar hr1 hcard2 c1 hc1_eq
        (fun hr2 => hle1 ⟨rStar.val + 2, hr2⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega))
    have hrS_m : rStar ∈ closedRows (List.ofFn pf) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega)⟩
    have hrT_m : rTop ∈ closedRows (List.ofFn pf) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mp (by dsimp [rTop]; omega)⟩
    have hne_ST : rStar ≠ rTop := fun h => by have := congrArg Fin.val h; dsimp [rTop] at this; omega
    set rest := ((closedRows (List.ofFn pf)).erase rStar).erase rTop
    have hrest1 : rest.card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_ST.symm, hrT_m⟩), Finset.card_erase_of_mem hrS_m, hrows3]
    obtain ⟨r1, hr1_eq⟩ := Finset.card_eq_one.mp hrest1
    have hr1_m : r1 ∈ rest := by rw [hr1_eq]; exact Finset.mem_singleton_self _
    have hr1_neT : r1 ≠ rTop := (Finset.mem_erase.mp hr1_m).1
    have hr1_neS : r1 ≠ rStar := (Finset.mem_erase.mp (Finset.mem_erase.mp hr1_m).2).1
    have hr1_ne1 : r1.val ≠ rStar.val + 1 := fun h => hr1_neT (Fin.ext h)
    have hr1_cl : (closedBlocksAt (List.ofFn pf) r1).Nonempty := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr1_m).2).2).2
    obtain ⟨b1, hb1_m⟩ := hr1_cl
    have hb1_cl : ClosedBlock (List.ofFn pf) r1 b1 := (Finset.mem_filter.mp hb1_m).2
    have hrows_eq : closedRows (List.ofFn pf) = {rStar, rTop, r1} := by
      rw [← Finset.insert_erase hrS_m, ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hne_ST.symm, hrT_m⟩)]
      change insert rStar (insert rTop rest) = {rStar, rTop, r1}; rw [hr1_eq]
    have huncl1 : ∀ hr1' : r1.val + 1 < R_MID, r1.val + 1 ≠ rStar.val →
        closedBlocksAt (List.ofFn pf) ⟨r1.val + 1, hr1'⟩ = ∅ := fun hr1' hneS => by
      by_contra hne0
      have hm : (⟨r1.val + 1, hr1'⟩ : Fin R_MID) ∈ closedRows (List.ofFn pf) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.nonempty_iff_ne_empty.mpr hne0⟩
      rw [hrows_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h <;> (have hv := congrArg Fin.val h; dsimp [rTop] at hv; omega)
    have hb_Wstar' : ∀ i ∈ b.Wstar, ∃ b0 ∈ b.bStar, ∃ lf : Fin 8,
        Hit3 (fun u => (pathToDigits (pf u).path53).1) i b.rStar b.hrStar b0 lf := fun i hi => by
      obtain ⟨b0, hb0, lf, hh⟩ := hb_Wstar i hi
      have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = rStar →
          Hit3 (fun u => (pathToDigits (pf u).path53).1) i r' hr' b0 lf := by intro r' hr' heq; subst heq; exact hh
      exact ⟨b0, hb0, lf, hcast b.rStar b.hrStar hb_r⟩
    have hb_Wtop' : ∀ i ∈ b.Wtop, ∃ lf : Fin 8,
        Hit3 (fun u => (pathToDigits (pf u).path53).1) i ⟨b.rStar.val + 1, b.hrTop (baseBList_hasTop_true hb_in)⟩
          (by dsimp; omega) b.cTop lf := fun i hi => by
      obtain ⟨lf, hh⟩ := hb_Wtop i hi
      have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val) (bk : Fin 64), r' = rTop → bk = c1 →
          Hit3 (fun u => (pathToDigits (pf u).path53).1) i r' hr' bk lf := by intro r' hr' bk e1 e2; subst e1; subst e2; exact hh
      exact ⟨lf, hcast _ _ b.cTop (Fin.ext (by dsimp [rTop]; rw [hb_r])) hb_c⟩
    obtain ⟨s1, hs1_in, hs1_r1, _, hs1_hit, _⟩ :=
      exists_extendB1_of_row pf b hb_in hb_hit hb_Wstar' hb_Wtop'
        r1 hb1_cl.1 (hb_r.symm ▸ hr1_neS) (by rw [hb_r]; exact hr1_ne1) b1 hb1_cl
        (by rw [hb_r, hb_B]) (by rw [hb_r]; exact huncl1)
    have hs1_base : s1.base = b := by
      unfold extendB1 at hs1_in
      simp only [List.mem_append] at hs1_in
      rcases hs1_in with (((h1 | h2) | h3) | h4) | h5
      · simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at h1
        rcases h1 with ⟨_, _, _, _, _, _, rfl⟩; rfl
      · split_ifs at h2; · simp only [List.mem_flatMap, List.mem_map] at h2; rcases h2 with ⟨_, _, _, _, rfl⟩; rfl
        · simp at h2
      · split_ifs at h3; · simp only [List.mem_flatMap, List.mem_map] at h3; rcases h3 with ⟨_, _, _, _, rfl⟩; rfl
        · simp at h3
      · split_ifs at h4
        · rcases List.mem_append.mp h4 with hd | hs
          · simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at hd
            rcases hd with ⟨_, _, _, _, _, _, rfl⟩; rfl
          · simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at hs
            rcases hs with ⟨_, _, _, _, _, _, rfl⟩; rfl
        · simp at h4
      · split_ifs at h5
        · simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at h5
          rcases h5 with ⟨_, _, _, _, _, _, rfl⟩; rfl
        · simp at h5
    have pv := hpack_valid s1
    have hall : ∀ r' : Fin R_MID, (closedBlocksAt (List.ofFn pf) r').Nonempty →
        r'.val ∈ ({s1.base.rStar.val, s1.base.rStar.val + 1, s1.r1.val} : Finset Nat) := fun r' hr' => by
      have hm : r' ∈ closedRows (List.ofFn pf) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩
      rw [hrows_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hm with rfl | rfl | rfl
      · left; rw [hs1_base, hb_r]
      · right; left; dsimp [rTop]; rw [hs1_base, hb_r]
      · right; right; exact congrArg Fin.val hs1_r1.symm
    refine ⟨s1, List.mem_flatMap.mpr ⟨⟨b, hb_in⟩, List.mem_attach _ _, hs1_in⟩, hs1_hit, ?_, ?_⟩
    · by_cases h0 : (packB1 s1).1 = 0
      · exact (show ∀ (nt : Nat) (h : nt ≤ 15) f1 f2 f3 f4, nt = 0 → topSliceOk nt h f1 f2 f3 f4 from by rintro _ _ _ _ _ _ rfl; trivial) _ pv.hnt _ _ _ _ h0
      · exact bodyCoveredGT_imp_topSliceOk pf tg (packB1 s1).1 pv.hnt hcov fun r' blk _ hle hcl => by
          have hm := hall r' ⟨blk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl⟩⟩
          have := pv.htop_rows h0 r'.val hm; omega
    · intro seg hsm
      refine bodyCoveredGT_imp_segSliceGridOk pf tg seg (pv.hseg_leaf_eq seg hsm) hcov fun s hs hs1 blk h1 h2 hcl => ?_
      have hm := hall ⟨s + 1, hs1⟩ ⟨blk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl⟩⟩
      rcases pv.hseg_rows seg hsm (s + 1) hm with h | h <;> omega
  · have hpt : ∀ td tx tmr ttr g px pmr ptr,
        (if ∃ s ∈ listB1,
           let pv := hpack_valid s
           s.bs.hit g ∧
           topSliceOk (packB1 s).1 pv.hnt
             (fun j => td ⟨j.val, by have := pv.hnt; omega⟩) (fun j => tmr ⟨j.val, by have := pv.hnt; omega⟩)
             (fun j i => g (⟨j.val, by have := pv.hnt; omega⟩, i)) (fun j => pmr ⟨j.val, by have := pv.hnt; omega⟩) ∧
           (∀ seg ∈ (packB1 s).2, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
         then (1 : ℚ) else 0) ≤
        (listB1.map fun s => indS s td tx tmr ttr g px pmr ptr).sum := by
      intro td tx tmr ttr g px pmr ptr
      split_ifs with hex
      · obtain ⟨s, hs, h1, h2, h3⟩ := hex
        have hval : indS s td tx tmr ttr g px pmr ptr = 1 := if_pos ⟨h1, h2, h3⟩
        rw [← hval]
        exact List.single_le_sum (fun x hx => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; dsimp [indS]; split_ifs <;> norm_num)
          _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
      · exact List.sum_nonneg fun x hx => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; dsimp [indS]; split_ifs <;> norm_num
    have hsum : ∀ (xs : List (SR2B1 q)),
        avgPi (Fin 17) (Fin 8) (fun td => avgPi Unit (Fin 4) (fun tx => avgPi (Fin 16) (Fin 40) (fun tmr =>
          avgPi Unit (Fin 60) (fun ttr => avgPi (Fin 17 × Fin q) (Fin 8) (fun g => avgPi (Fin q) (Fin 4) (fun px =>
            avgPi (Fin 16) (Fin q → Fin 40) (fun pmr => avgPi (Fin q) (Fin 60) (fun ptr =>
              (xs.map fun s => indS s td tx tmr ttr g px pmr ptr).sum)))))))) ≤
        (xs.map SR2B1.wt).sum * wcSrA2_q q := by
      intro xs
      induction xs with
      | nil => simp [avgPi]
      | cons s tl ih =>
        have pv := hpack_valid s
        have ⟨h12, h13, h23⟩ := hne_all s
        simp only [List.map_cons, List.sum_cons, add_mul]
        simp_rw [avgPi_add]
        refine add_le_add ?_ ih
        have hok : ∀ seg ∈ (packB1 s).2, seg.okForBars s.bs.r s.bs.blk := fun seg hsm => by
          have ⟨hiso, hmB, hn1B, hn2B⟩ := pv.hseg_params seg hsm
          refine seg.okForBars_of_total_blocks hiso s.bs.r s.bs.hr s.bs.blk
            (fun a => by
              rcases s.hrow_mem a with ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩
              · rw [hr]; exact pv.hseg_rows seg hsm s.base.rStar.val (by simp)
              · rw [hr]; exact pv.hseg_rows seg hsm (s.base.rStar.val + 1) (by simp)
              · rw [hr]; exact pv.hseg_rows seg hsm s.r1.val (by simp))
            (fun t => by
              rw [hn2B]
              by_cases ht0 : t = s.base.rStar.val
              · calc (barBlocksAt s.bs.r s.bs.blk t).card ≤ s.base.bStar.card := Finset.card_le_card fun blk hblk => by
                      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hblk
                      have hta := (Finset.mem_filter.mp ha).2
                      rcases s.hrow_mem a with ⟨_, hm⟩ | ⟨hrT, _⟩ | ⟨hr1, _⟩
                      · exact hm
                      · omega
                      · exfalso; exact h13 (by rw [← ht0, ← hta, hr1])
                  _ = 2 := s.base.hbStar
              · by_cases ht1 : t = s.base.rStar.val + 1
                · calc (barBlocksAt s.bs.r s.bs.blk t).card ≤ ({s.base.cTop} : Finset (Fin 64)).card := Finset.card_le_card fun blk hblk => by
                        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hblk
                        have hta := (Finset.mem_filter.mp ha).2
                        rcases s.hrow_mem a with ⟨hrS, _⟩ | ⟨_, hc⟩ | ⟨hr1, _⟩
                        · exfalso; exact ht0 (by rw [← hta, hrS])
                        · exact Finset.mem_singleton.mpr hc
                        · exfalso; exact h23 (by rw [← ht1, ← hta, hr1])
                    _ ≤ 2 := by simp
                · calc (barBlocksAt s.bs.r s.bs.blk t).card ≤ ({s.b1} : Finset (Fin 64)).card := Finset.card_le_card fun blk hblk => by
                        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hblk
                        have hta := (Finset.mem_filter.mp ha).2
                        rcases s.hrow_mem a with ⟨hrS, _⟩ | ⟨hrT, _⟩ | ⟨_, hb1⟩
                        · exfalso; exact ht0 (by rw [← hta, hrS])
                        · exfalso; exact ht1 (by rw [← hta, hrT])
                        · exact Finset.mem_singleton.mpr hb1
                    _ ≤ 2 := by simp)
            ?_
          rw [hmB, hn1B]
          let S_all : Finset (Nat × Fin 64) :=
            (s.base.bStar.image fun blk => (s.base.rStar.val, blk)) ∪ {(s.base.rStar.val + 1, s.base.cTop), (s.r1.val, s.b1)}
          calc (Finset.univ.image fun a : Fin s.mTot => ((s.bs.r a).val, s.bs.blk a)).card
              ≤ S_all.card := Finset.card_le_card fun x hx => by
                  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
                  rcases s.hrow_mem a with ⟨hr, hm⟩ | ⟨hr, hc⟩ | ⟨hr, hb1⟩
                  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s.bs.blk a, hm, Prod.ext (by rw [hr]) rfl⟩)
                  · exact Finset.mem_union_right _ (by simp [hr, hc])
                  · exact Finset.mem_union_right _ (by simp [hr, hb1])
            _ ≤ (s.base.bStar.image fun blk => (s.base.rStar.val, blk)).card + 2 :=
                  (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _)
            _ ≤ s.base.bStar.card + 2 := Nat.add_le_add_right Finset.card_image_le 2
            _ ≤ 4 := by rw [s.base.hbStar]
        have hone := avg_body_bars_segs_le s.bs.r s.bs.hr s.bs.wi s.bs.blk s.bs.lf s.bs.hdisj s.bs.hleaf_inj (packB1 s).1 pv.hnt
          (fun hne a => by
            rcases s.hrow_mem a with ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩
            · rw [hr]; exact pv.htop_rows hne s.base.rStar.val (by simp)
            · rw [hr]; exact pv.htop_rows hne (s.base.rStar.val + 1) (by simp)
            · rw [hr]; exact pv.htop_rows hne s.r1.val (by simp))
          (packB1 s).2 pv.htop_segs pv.hseg_disj pv.hseg_leaf hok
        refine hone.trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hpack_bnd s) s.wt_nonneg
    have hwt : (listB1.map SR2B1.wt).sum ≤ pSrB_q q * fExtB_q q := by
      have h1 := sr2_sum_list_wt_bind (baseBList q).attach (fun x => extendB1 x.1 (baseBList_hasTop_true x.2))
        (fun x => x.1.wt) SR2B1.wt (fExtB_q q) (fun x _ => sum_extendB1_wt_le hq x.1 (baseBList_hasTop_true x.2))
      have hmap : ((baseBList q).attach.map fun x => x.1.wt) = (baseBList q).map SR2Base.wt := by
        simp only [List.map_attach_eq_pmap, List.pmap_eq_map]
      rw [hmap] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (sum_baseBList_wt_le hq) (fExtB_q_nonneg q))
    exact (avgPi_mono fun td => avgPi_mono fun tx => avgPi_mono fun tmr => avgPi_mono fun ttr =>
      avgPi_mono fun g => avgPi_mono fun px => avgPi_mono fun pmr => avgPi_mono fun ptr =>
        hpt td tx tmr ttr g px pmr ptr).trans
      ((hsum listB1).trans (mul_le_mul_of_nonneg_right hwt (wcSrA2_q_nonneg q)))

/-! ### 4. Subcase `E_sr2_B2` (`e ≥ 2` Extra Rows → `pSrB * fExtB * fExtB * qLf`) & Total `uc_sr2_b_bound` -/

private def mkWEB2 {q dm : Nat} (s1 : SR2B1 q)
    (r2 : Fin R_MID) (hr2 : 1 ≤ r2.val) (hr2_lt : r2.val < s1.r1.val)
    (hr2_ne : r2 ≠ s1.base.rStar) (hr2_ne1 : r2.val ≠ s1.base.rStar.val + 1)
    (b2 : Fin 64) (eL : Fin dm ↪ Fin 8) (w2 : Fin dm ↪ Fin q)
    (hcross : ∀ (a : Fin s1.mTot) (j : Fin dm),
      s1.bs.wi a ≠ w2 j ∨ (s1.bs.r a).val + 3 ≤ r2.val ∨ r2.val + 3 ≤ (s1.bs.r a).val)
    (E : Finset (Fin 17 × Fin q)) (vals : E → Fin 8)
    (hE_bs : Disjoint E (Finset.univ.biUnion fun a : Fin s1.mTot => hit3Bar (s1.bs.r a) (s1.bs.hr a) (s1.bs.wi a)))
    (hE_w2 : ∀ j : Fin dm, Disjoint E (hit3Bar r2 hr2 (w2 j))) : WeightedExtra q :=
  let bNew := BarSpec.singleRow r2 hr2 (pairBlkEmbB b2 eL) w2
  let bs := s1.bs.append bNew hcross (fun a _ hreq _ => by
    have hv := congrArg Fin.val hreq; dsimp [bNew, BarSpec.singleRow] at hv
    rcases s1.hrow_mem a with ⟨hrS, _⟩ | ⟨hrT, _⟩ | ⟨hr1, _⟩
    · rw [hrS] at hv; exact absurd (Fin.ext hv.symm) hr2_ne
    · omega
    · rw [hr1] at hv; omega)
  have hE_disj : Disjoint E (Finset.univ.biUnion fun a : Fin (s1.mTot + dm) => hit3Bar (bs.r a) (bs.hr a) (bs.wi a)) :=
    Finset.disjoint_left.mpr fun c hc hbi => by
      obtain ⟨a, _, hab⟩ := Finset.mem_biUnion.mp hbi
      refine Fin.addCases
        (fun a1 hab1 => by
          simp only [bs, BarSpec.append, Fin.append_left] at hab1
          exact Finset.disjoint_left.mp hE_bs hc (Finset.mem_biUnion.mpr ⟨a1, Finset.mem_univ _, hab1⟩))
        (fun a2 hab2 => by
          simp only [bs, BarSpec.append, Fin.append_right] at hab2
          exact Finset.disjoint_left.mp (hE_w2 a2) hc hab2) a hab
  { m := s1.mTot + dm, bs := bs, E := E, vals := vals, hE_disj := hE_disj }

private theorem mkWEB2_wt {q dm : Nat} (s1 : SR2B1 q)
    (r2 hr2 hr2_lt hr2_ne hr2_ne1 b2 eL w2 hcross E vals hE_bs hE_w2) :
    (@mkWEB2 q dm s1 r2 hr2 hr2_lt hr2_ne hr2_ne1 b2 eL w2 hcross E vals hE_bs hE_w2).wt =
      s1.wt * (((512 : ℚ) ^ dm)⁻¹ * ((8 : ℚ) ^ E.card)⁻¹) := by
  unfold mkWEB2 SR2B1.wt WeightedExtra.wt; dsimp only; rw [pow_add, mul_inv]; ring

private theorem mkWEB2_wt_empty {q dm : Nat} (s1 : SR2B1 q)
    (r2 hr2 hr2_lt hr2_ne hr2_ne1 b2 eL w2 hcross vals hE_bs hE_w2) :
    (@mkWEB2 q dm s1 r2 hr2 hr2_lt hr2_ne hr2_ne1 b2 eL w2 hcross ∅ vals hE_bs hE_w2).wt =
      s1.wt * ((512 : ℚ) ^ dm)⁻¹ := by
  rw [mkWEB2_wt]; simp

private theorem mkWEB2_hit {q dm : Nat} {s1 : SR2B1 q}
    {r2 hr2 hr2_lt hr2_ne hr2_ne1 b2 eL w2 hcross}
    {E : Finset (Fin 17 × Fin q)} {vals : E → Fin 8} {hE_bs hE_w2}
    {g : Fin 17 × Fin q → Fin 8} (hs1 : s1.bs.hit g)
    (hnew : ∀ j : Fin dm, Hit3Grid g r2 hr2 (w2 j) b2 (eL j))
    (hE : ∀ c : E, g c.1 = vals c) :
    (@mkWEB2 q dm s1 r2 hr2 hr2_lt hr2_ne hr2_ne1 b2 eL w2 hcross E vals hE_bs hE_w2).hit g := by
  unfold mkWEB2 WeightedExtra.hit; dsimp only; exact ⟨(BarSpec.hit_append _ _ _ _ _).mpr ⟨hs1, hnew⟩, hE⟩

/-- 2-cell `E` helper for `r2 = rS + 3`, `L.card = 7`, `Thit ⊆ b.Wtop` (`Thit.card ≤ 1`):
    `c ∈ {0, 1}`, pinning `(r2, i0) = b2 % 8` and `(r2 + 1, i0) = lf0`. Weight `≤ s1.wt * topE2_q q`! -/
private noncomputable def addRowWithTopE2 {q : Nat} (s1 : SR2B1 q)
    (r2 : Fin R_MID) (hr2 : 1 ≤ r2.val) (hr2_lt : r2.val < s1.r1.val)
    (hr2_ne : r2 ≠ s1.base.rStar) (hr2_ne1 : r2.val ≠ s1.base.rStar.val + 1)
    (b2 : Fin 64) (L7 : Finset (Fin 8)) (hL7 : L7.card = 7)
    (excl : Finset (Fin q)) (Thit : Finset (Fin q)) (hThit_sub : Thit ⊆ excl)
    (hcross : ∀ {dm : Nat} (w : Fin dm ↪ ↥(Finset.univ \ excl : Finset (Fin q))) (a : Fin s1.mTot) (j : Fin dm),
      s1.bs.wi a ≠ (w.trans (Function.Embedding.subtype _)) j ∨ (s1.bs.r a).val + 3 ≤ r2.val ∨ r2.val + 3 ≤ (s1.bs.r a).val)
    (hThit_bs : ∀ i ∈ Thit, ∀ a : Fin s1.mTot,
      (⟨r2.val, by have := r2.isLt; unfold R_MID at *; omega⟩, i) ∉ hit3Bar (s1.bs.r a) (s1.bs.hr a) (s1.bs.wi a) ∧
      (⟨r2.val + 1, by have := r2.isLt; unfold R_MID at *; omega⟩, i) ∉ hit3Bar (s1.bs.r a) (s1.bs.hr a) (s1.bs.wi a)) :
    List (WeightedExtra q) :=
  let r2_0 : Fin 17 := ⟨r2.val, by have := r2.isLt; unfold R_MID at *; omega⟩
  let r2_1 : Fin 17 := ⟨r2.val + 1, by have := r2.isLt; unfold R_MID at *; omega⟩
  let eL7 : Fin 7 ↪ Fin 8 := finsetEmbCastB L7 hL7
  let br0 : List (WeightedExtra q) :=
    (Finset.univ : Finset (Fin 7 ↪ ↥(Finset.univ \ excl : Finset (Fin q)))).toList.map fun w =>
      mkWEB2 s1 r2 hr2 hr2_lt hr2_ne hr2_ne1 b2 eL7 (w.trans (Function.Embedding.subtype _)) (hcross w)
        ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _))
        (Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)
  let br1 : List (WeightedExtra q) :=
    Thit.toList.attach.flatMap fun ⟨i0, hi0M⟩ =>
      have hi0 : i0 ∈ Thit := Finset.mem_toList.mp hi0M
      L7.toList.attach.flatMap fun ⟨lf0, hlf0M⟩ =>
        have hlf0 : lf0 ∈ L7 := Finset.mem_toList.mp hlf0M
        let L6 := L7.erase lf0
        have hL6 : L6.card = 6 := by rw [Finset.card_erase_of_mem hlf0, hL7]
        let eL6 : Fin 6 ↪ Fin 8 := finsetEmbCastB L6 hL6
        let E1 : Finset (Fin 17 × Fin q) := {(r2_0, i0), (r2_1, i0)}
        let vals1 : E1 → Fin 8 := fun c => if c.1.1 = r2_0 then ⟨b2.val % 8, Nat.mod_lt _ (by decide)⟩ else lf0
        have hE1_bs : Disjoint E1 (Finset.univ.biUnion fun a : Fin s1.mTot => hit3Bar (s1.bs.r a) (s1.bs.hr a) (s1.bs.wi a)) :=
          Finset.disjoint_left.mpr fun c hc hbi => by
            obtain ⟨a, _, hab⟩ := Finset.mem_biUnion.mp hbi
            simp only [E1, Finset.mem_insert, Finset.mem_singleton] at hc
            rcases hc with rfl | rfl; exact (hThit_bs i0 hi0 a).1 hab; exact (hThit_bs i0 hi0 a).2 hab
        (Finset.univ : Finset (Fin 6 ↪ ↥(Finset.univ \ excl : Finset (Fin q)))).toList.map fun w =>
          mkWEB2 s1 r2 hr2 hr2_lt hr2_ne hr2_ne1 b2 eL6 (w.trans (Function.Embedding.subtype _)) (hcross w)
            E1 vals1 hE1_bs (fun j => Finset.disjoint_left.mpr fun c hc hbar => by
              have hne : i0 ≠ (w j).1 := fun h => (Finset.mem_sdiff.mp (w j).2).2 (h ▸ hThit_sub hi0)
              simp only [E1, Finset.mem_insert, Finset.mem_singleton] at hc
              rcases hc with rfl | rfl <;> (
                simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hbar
                rcases hbar with ⟨_, ei⟩ | ⟨_, ei⟩ | ⟨_, ei⟩ <;> exact hne ei))
  br0 ++ br1

private theorem sum_addRowWithTopE2_wt_le {q : Nat} (hq : q ≤ 84) (s1 : SR2B1 q)
    (r2 hr2 hr2_lt hr2_ne hr2_ne1 b2 L7 hL7 excl Thit hThit_sub hcross hThit_bs)
    (hThit_c : Thit.card ≤ 1) (hexcl7 : 7 ≤ excl.card) (hq7 : 7 ≤ q) :
    ((addRowWithTopE2 s1 r2 hr2 hr2_lt hr2_ne hr2_ne1 b2 L7 hL7 excl Thit hThit_sub hcross hThit_bs).map WeightedExtra.wt).sum ≤
      s1.wt * topE2_q q := by
  classical
  have hcard_emb : ∀ m : Nat, (Finset.univ : Finset (Fin m ↪ ↥(Finset.univ \ excl : Finset (Fin q)))).card =
      ∏ i ∈ Finset.range m, (q - excl.card - i) := fun m => by
    rw [Finset.card_univ, card_embedding_fin_any, Fintype.card_coe,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hfall : ∀ {m : Nat}, 1 ≤ m →
      ((∏ i ∈ Finset.range m, (q - excl.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ m)⁻¹ ≤ exactFallPow (q - 7) m 9 := fun {m} hm => by
    have hmono : (∏ i ∈ Finset.range m, (q - excl.card - i)) ≤ ∏ i ∈ Finset.range m, (q - 7 - i) :=
      Finset.prod_le_prod' fun i _ => by omega
    calc ((∏ i ∈ Finset.range m, (q - excl.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ m)⁻¹
        ≤ ((∏ i ∈ Finset.range m, (q - 7 - i) : Nat) : ℚ) * ((512 : ℚ) ^ m)⁻¹ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hmono) (by positivity)
      _ = (∏ i ∈ Finset.range m, ((q - 7 - i : Nat) : ℚ)) * ((512 : ℚ) ^ m)⁻¹ := by push_cast; rfl
      _ ≤ exactFallPow (q - 7) m 9 := fallPow_mul_inv_le_exactFallPow hm (by omega)
  unfold addRowWithTopE2 topE2_q
  simp only [List.map_append, List.sum_append, mul_add]
  refine add_le_add ?_ ?_
  · simp only [List.map_map, Function.comp_def]
    rw [list_map_const_sum _ (s1.wt * ((512 : ℚ) ^ 7)⁻¹) _
        (fun _ _ => mkWEB2_wt_empty ..), Finset.length_toList, hcard_emb]
    calc ((∏ i ∈ Finset.range 7, (q - excl.card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 7)⁻¹)
        = s1.wt * (((∏ i ∈ Finset.range 7, (q - excl.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 7)⁻¹) := by ring
      _ ≤ s1.wt * exactFallPow (q - 7) 7 9 := mul_le_mul_of_nonneg_left (hfall (by decide)) s1.wt_nonneg
  · simp only [List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
    have hE1_card : ∀ i0 : Fin q,
        (({(⟨r2.val, by have := r2.isLt; unfold R_MID at *; omega⟩, i0),
           (⟨r2.val + 1, by have := r2.isLt; unfold R_MID at *; omega⟩, i0)} : Finset (Fin 17 × Fin q)).card) = 2 := fun i0 =>
      Finset.card_pair fun h => by have := congrArg (fun x : Fin 17 × Fin q => x.1.val) h; dsimp at this; omega
    rw [list_map_const_sum _ _ _ (fun _ _ => by
      rw [list_map_const_sum _ _ _ (fun _ _ => by
        rw [list_map_const_sum _ (s1.wt * (((512 : ℚ) ^ 6)⁻¹ * ((8 : ℚ) ^ 2)⁻¹)) _
            (fun _ _ => by rw [mkWEB2_wt, hE1_card]), Finset.length_toList, hcard_emb]),
        List.length_attach, Finset.length_toList, hL7]),
      List.length_attach, Finset.length_toList]
    have hT1 : (Thit.card : ℚ) ≤ 1 := by exact_mod_cast hThit_c
    have hfp := hfall (m := 6) (by decide)
    calc (Thit.card : ℚ) * ((7 : ℚ) * (((∏ i ∈ Finset.range 6, (q - excl.card - i) : Nat) : ℚ) * (s1.wt * (((512 : ℚ) ^ 6)⁻¹ * ((8 : ℚ) ^ 2)⁻¹))))
        ≤ 1 * ((7 : ℚ) * (((∏ i ∈ Finset.range 6, (q - excl.card - i) : Nat) : ℚ) * (s1.wt * (((512 : ℚ) ^ 6)⁻¹ * ((8 : ℚ) ^ 2)⁻¹)))) := by
          nlinarith [show (0 : ℚ) ≤ (7 : ℚ) * (((∏ i ∈ Finset.range 6, (q - excl.card - i) : Nat) : ℚ) * (s1.wt * (((512 : ℚ) ^ 6)⁻¹ * ((8 : ℚ) ^ 2)⁻¹))) by have := s1.wt_nonneg; positivity]
      _ = s1.wt * ((7 / 64 : ℚ) * (((∏ i ∈ Finset.range 6, (q - excl.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 6)⁻¹)) := by ring
      _ ≤ s1.wt * ((7 / 64 : ℚ) * exactFallPow (q - 7) 6 9) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by norm_num)) s1.wt_nonneg

private theorem exists_addRowWithTopE2 {q : Nat} (pf : Fin q → HMsgBody) (s1 : SR2B1 q)
    (hs1_hit : s1.bs.hit (fun ki => (pathToDigits (pf ki.2).path53).1 ki.1))
    (r2 hr2 hr2_lt hr2_ne hr2_ne1 b2 L7 hL7 excl Thit hThit_sub hcross hThit_bs)
    (hThit_c : Thit.card ≤ 1)
    (hdir : ∀ lf ∈ L7, ∃ i : Fin q, (i ∈ excl → i ∈ Thit) ∧
      Hit3 (fun u => (pathToDigits (pf u).path53).1) i r2 hr2 b2 lf) :
    ∃ we ∈ addRowWithTopE2 s1 r2 hr2 hr2_lt hr2_ne hr2_ne1 b2 L7 hL7 excl Thit hThit_sub hcross hThit_bs,
      we.hit (fun ki => (pathToDigits (pf ki.2).path53).1 ki.1) := by
  classical
  let pd := fun u => (pathToDigits (pf u).path53).1
  let wf : L7 → Fin q := fun lf => (hdir lf.1 lf.2).choose
  have hwf_sh : ∀ lf : L7, wf lf ∈ excl → wf lf ∈ Thit := fun lf => (hdir lf.1 lf.2).choose_spec.1
  have hwf_hit : ∀ lf : L7, Hit3 pd (wf lf) r2 hr2 b2 lf.1 := fun lf => (hdir lf.1 lf.2).choose_spec.2
  have hwf_inj : Function.Injective wf := fun a c hac => Subtype.ext (hit3_inj_same_row (hwf_hit a) (hac ▸ hwf_hit c)).2
  let hitL : Finset (Fin 8) := L7.filter fun lf => ∃ h : lf ∈ L7, wf ⟨lf, h⟩ ∈ excl
  have hhit_le1 : hitL.card ≤ 1 := by
    have hinj : Function.Injective (fun x : {x // x ∈ hitL} => wf ⟨x.1, (Finset.mem_filter.mp x.2).1⟩) :=
      fun a c h => Subtype.ext (Subtype.mk.inj (hwf_inj h))
    calc hitL.card = (hitL.attach.image fun x => wf ⟨x.1, (Finset.mem_filter.mp x.2).1⟩).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
      _ ≤ Thit.card := Finset.card_le_card fun i hi => by
          obtain ⟨⟨lf, hlf⟩, _, rfl⟩ := Finset.mem_image.mp hi; exact hwf_sh _ (Finset.mem_filter.mp hlf).2.2
      _ ≤ 1 := hThit_c
  rcases (show hitL.card = 0 ∨ hitL.card = 1 by omega) with hc0 | hc1
  · have hhit0 : hitL = ∅ := Finset.card_eq_zero.mp hc0
    let eL7 : Fin 7 ↪ Fin 8 := finsetEmbCastB L7 hL7
    let wfn : Fin 7 → ↥(Finset.univ \ excl : Finset (Fin q)) := fun j =>
      ⟨wf ⟨eL7 j, finsetEmb_mem L7 _⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => by
        have : eL7 j ∈ hitL := Finset.mem_filter.mpr ⟨finsetEmb_mem L7 _, finsetEmb_mem L7 _, hm⟩
        rw [hhit0] at this; exact Finset.notMem_empty _ this⟩⟩
    let w : Fin 7 ↪ ↥(Finset.univ \ excl : Finset (Fin q)) :=
      ⟨wfn, fun a c hac => eL7.injective (congrArg Subtype.val (hwf_inj (congrArg Subtype.val hac)))⟩
    refine ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩), ?_⟩
    exact mkWEB2_hit hs1_hit (fun j => hwf_hit _) (fun c => absurd c.2 (Finset.notMem_empty _))
  · obtain ⟨lf0, hhit_eq⟩ := Finset.card_eq_one.mp hc1
    have hlf0_m : lf0 ∈ hitL := by rw [hhit_eq]; exact Finset.mem_singleton_self _
    have hlf0_L : lf0 ∈ L7 := (Finset.mem_filter.mp hlf0_m).1
    let i0 : Fin q := wf ⟨lf0, hlf0_L⟩
    have hi0_T : i0 ∈ Thit := hwf_sh _ (Finset.mem_filter.mp hlf0_m).2.2
    let L6 := L7.erase lf0
    have hL6 : L6.card = 6 := by rw [Finset.card_erase_of_mem hlf0_L, hL7]
    let eL6 : Fin 6 ↪ Fin 8 := finsetEmbCastB L6 hL6
    let wfn : Fin 6 → ↥(Finset.univ \ excl : Finset (Fin q)) := fun j =>
      ⟨wf ⟨eL6 j, (Finset.mem_erase.mp (finsetEmb_mem L6 (Fin.cast hL6.symm j))).2⟩,
       Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => by
        have hmL6 := finsetEmb_mem L6 (Fin.cast hL6.symm j)
        have hmem : eL6 j ∈ hitL := Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hmL6).2, _, hm⟩
        rw [hhit_eq, Finset.mem_singleton] at hmem; exact (Finset.mem_erase.mp hmL6).1 hmem⟩⟩
    let w : Fin 6 ↪ ↥(Finset.univ \ excl : Finset (Fin q)) :=
      ⟨wfn, fun a c hac => by
        have h1 : wf ⟨eL6 a, _⟩ = wf ⟨eL6 c, _⟩ := congrArg Subtype.val hac
        exact eL6.injective (Subtype.mk.inj (hwf_inj h1))⟩
    refine ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨i0, Finset.mem_toList.mpr hi0_T⟩, List.mem_attach _ _,
      List.mem_flatMap.mpr ⟨⟨lf0, Finset.mem_toList.mpr hlf0_L⟩, List.mem_attach _ _,
        List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩), ?_⟩
    refine mkWEB2_hit hs1_hit (fun j => hwf_hit _) (fun ⟨c, hc⟩ => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc ⊢
    rcases hc with rfl | rfl
    · simp only [↓reduceIte]; exact (hwf_hit ⟨lf0, hlf0_L⟩).2.1
    · have hne : (⟨r2.val + 1, by have := r2.isLt; unfold R_MID at *; omega⟩ : Fin 17) ≠
          ⟨r2.val, by have := r2.isLt; unfold R_MID at *; omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [if_neg hne]; exact (hwf_hit ⟨lf0, hlf0_L⟩).2.2

/-- Uniform 1-cell `E` helper at `(r2 + 1, i) = lf` for `r2 = rS + 2`, `L7.card = 7`,
    `Thit ⊆ b.Wstar ∪ b.Wtop` (`Thit.card ≤ 3`), looping uniformly over `c ∈ {0, 1, 2, 3}`!
    Weight `≤ s1.wt * starTop1_q q`! -/
private noncomputable def addRowWithStarTopE1Layer {q : Nat} (s1 : SR2B1 q)
    (r2 : Fin R_MID) (hr2 : 1 ≤ r2.val) (hr2_lt : r2.val < s1.r1.val)
    (hr2_ne : r2 ≠ s1.base.rStar) (hr2_ne1 : r2.val ≠ s1.base.rStar.val + 1)
    (b2 : Fin 64) (L7 : Finset (Fin 8)) (hL7 : L7.card = 7)
    (excl : Finset (Fin q)) (Thit : Finset (Fin q)) (hThit_sub : Thit ⊆ excl)
    (hcross : ∀ {dm : Nat} (w : Fin dm ↪ ↥(Finset.univ \ excl : Finset (Fin q))) (a : Fin s1.mTot) (j : Fin dm),
      s1.bs.wi a ≠ (w.trans (Function.Embedding.subtype _)) j ∨ (s1.bs.r a).val + 3 ≤ r2.val ∨ r2.val + 3 ≤ (s1.bs.r a).val)
    (hThit_bs : ∀ i ∈ Thit, ∀ a : Fin s1.mTot,
      (⟨r2.val + 1, by have := r2.isLt; unfold R_MID at *; omega⟩, i) ∉ hit3Bar (s1.bs.r a) (s1.bs.hr a) (s1.bs.wi a))
    (c : Nat) : List (WeightedExtra q) :=
  let r2_1 : Fin 17 := ⟨r2.val + 1, by have := r2.isLt; unfold R_MID at *; omega⟩
  (Finset.powersetCard c Thit).toList.attach.flatMap fun ⟨T, hTM⟩ =>
    have hTsub : T ⊆ Thit := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hTM)).1
    have hTc : T.card = c := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hTM)).2
    (Finset.univ : Finset (Fin c ↪ L7)).toList.flatMap fun p =>
      let usedL : Finset (Fin 8) := Finset.univ.image fun j : Fin c => (p j).1
      have hused_sub : usedL ⊆ L7 := fun x hx => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact (p j).2
      have hused_c : usedL.card = c := by
        rw [Finset.card_image_of_injective _ (fun a b h => p.injective (Subtype.ext h)), Finset.card_univ, Fintype.card_fin]
      let L' := L7 \ usedL
      have hL' : L'.card = 7 - c := by rw [Finset.card_sdiff_of_subset hused_sub, hL7, hused_c]
      let eL' : Fin (7 - c) ↪ Fin 8 := finsetEmbCastB L' hL'
      let E : Finset (Fin 17 × Fin q) := T.image fun i => (r2_1, i)
      let vals : E → Fin 8 := fun x =>
        have hiT : x.1.2 ∈ T := by obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp x.2; exact (Prod.mk.inj heq).2 ▸ hi
        (p (Fin.cast hTc (T.equivFin ⟨x.1.2, hiT⟩))).1
      have hE_bs : Disjoint E (Finset.univ.biUnion fun a : Fin s1.mTot => hit3Bar (s1.bs.r a) (s1.bs.hr a) (s1.bs.wi a)) :=
        Finset.disjoint_left.mpr fun x hx hbi => by
          obtain ⟨i, hiT, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨a, _, hab⟩ := Finset.mem_biUnion.mp hbi
          exact hThit_bs i (hTsub hiT) a hab
      (Finset.univ : Finset (Fin (7 - c) ↪ ↥(Finset.univ \ excl : Finset (Fin q)))).toList.map fun w =>
        mkWEB2 s1 r2 hr2 hr2_lt hr2_ne hr2_ne1 b2 eL' (w.trans (Function.Embedding.subtype _)) (hcross w)
          E vals hE_bs (fun j => Finset.disjoint_left.mpr fun x hx hbar => by
            obtain ⟨i, hiT, rfl⟩ := Finset.mem_image.mp hx
            have hne : i ≠ (w j).1 := fun h => (Finset.mem_sdiff.mp (w j).2).2 (h ▸ hThit_sub (hTsub hiT))
            simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hbar
            rcases hbar with ⟨_, ei⟩ | ⟨_, ei⟩ | ⟨_, ei⟩ <;> exact hne ei)

private noncomputable def addRowWithStarTopE1 {q : Nat} (s1 : SR2B1 q)
    (r2 : Fin R_MID) (hr2 : 1 ≤ r2.val) (hr2_lt : r2.val < s1.r1.val)
    (hr2_ne : r2 ≠ s1.base.rStar) (hr2_ne1 : r2.val ≠ s1.base.rStar.val + 1)
    (b2 : Fin 64) (L7 : Finset (Fin 8)) (hL7 : L7.card = 7)
    (excl : Finset (Fin q)) (Thit : Finset (Fin q)) (hThit_sub : Thit ⊆ excl)
    (hcross : ∀ {dm : Nat} (w : Fin dm ↪ ↥(Finset.univ \ excl : Finset (Fin q))) (a : Fin s1.mTot) (j : Fin dm),
      s1.bs.wi a ≠ (w.trans (Function.Embedding.subtype _)) j ∨ (s1.bs.r a).val + 3 ≤ r2.val ∨ r2.val + 3 ≤ (s1.bs.r a).val)
    (hThit_bs : ∀ i ∈ Thit, ∀ a : Fin s1.mTot,
      (⟨r2.val + 1, by have := r2.isLt; unfold R_MID at *; omega⟩, i) ∉ hit3Bar (s1.bs.r a) (s1.bs.hr a) (s1.bs.wi a)) :
    List (WeightedExtra q) :=
  ((addRowWithStarTopE1Layer s1 r2 hr2 hr2_lt hr2_ne hr2_ne1 b2 L7 hL7 excl Thit hThit_sub hcross hThit_bs 0 ++
    addRowWithStarTopE1Layer s1 r2 hr2 hr2_lt hr2_ne hr2_ne1 b2 L7 hL7 excl Thit hThit_sub hcross hThit_bs 1) ++
    addRowWithStarTopE1Layer s1 r2 hr2 hr2_lt hr2_ne hr2_ne1 b2 L7 hL7 excl Thit hThit_sub hcross hThit_bs 2) ++
    addRowWithStarTopE1Layer s1 r2 hr2 hr2_lt hr2_ne hr2_ne1 b2 L7 hL7 excl Thit hThit_sub hcross hThit_bs 3

private theorem sum_addRowWithStarTopE1_wt_le {q : Nat} (hq : q ≤ 84) (s1 : SR2B1 q)
    (r2 hr2 hr2_lt hr2_ne hr2_ne1 b2 L7 hL7 excl Thit hThit_sub hcross hThit_bs)
    (hThit_c : Thit.card ≤ 3) (hexcl21 : 21 ≤ excl.card) (hq21 : 21 ≤ q) :
    ((addRowWithStarTopE1 s1 r2 hr2 hr2_lt hr2_ne hr2_ne1 b2 L7 hL7 excl Thit hThit_sub hcross hThit_bs).map WeightedExtra.wt).sum ≤
      s1.wt * starTop1_q q := by
  classical
  have hcard_emb : ∀ m : Nat, (Finset.univ : Finset (Fin m ↪ ↥(Finset.univ \ excl : Finset (Fin q)))).card =
      ∏ i ∈ Finset.range m, (q - excl.card - i) := fun m => by
    rw [Finset.card_univ, card_embedding_fin_any, Fintype.card_coe,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hfall : ∀ {m : Nat}, 1 ≤ m →
      ((∏ i ∈ Finset.range m, (q - excl.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ m)⁻¹ ≤ exactFallPow (q - 21) m 9 := fun {m} hm => by
    have hmono : (∏ i ∈ Finset.range m, (q - excl.card - i)) ≤ ∏ i ∈ Finset.range m, (q - 21 - i) :=
      Finset.prod_le_prod' fun i _ => by omega
    calc ((∏ i ∈ Finset.range m, (q - excl.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ m)⁻¹
        ≤ ((∏ i ∈ Finset.range m, (q - 21 - i) : Nat) : ℚ) * ((512 : ℚ) ^ m)⁻¹ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hmono) (by positivity)
      _ = (∏ i ∈ Finset.range m, ((q - 21 - i : Nat) : ℚ)) * ((512 : ℚ) ^ m)⁻¹ := by push_cast; rfl
      _ ≤ exactFallPow (q - 21) m 9 := fallPow_mul_inv_le_exactFallPow hm (by omega)
  have hchoose_le : ∀ c : Nat, (Finset.powersetCard c Thit).card ≤ Nat.choose 3 c := fun c => by
    rw [Finset.card_powersetCard]; exact Nat.choose_le_choose c hThit_c
  have hlayer : ∀ (c : Nat) (hc : c ≤ 3),
      ((addRowWithStarTopE1Layer s1 r2 hr2 hr2_lt hr2_ne hr2_ne1 b2 L7 hL7 excl Thit hThit_sub hcross hThit_bs c).map WeightedExtra.wt).sum ≤
      s1.wt * (((Nat.choose 3 c * (∏ i ∈ Finset.range c, (7 - i)) : Nat) : ℚ) / (8 : ℚ) ^ c * exactFallPow (q - 21) (7 - c) 9) := fun c hc => by
    unfold addRowWithStarTopE1Layer
    simp only [List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
    have hcard_p : (Finset.univ : Finset (Fin c ↪ L7)).card = ∏ i ∈ Finset.range c, (7 - i) := by
      rw [Finset.card_univ, card_embedding_fin_any, Fintype.card_coe, hL7]
    rw [list_map_const_sum _ _ _ (fun ⟨T, hTM⟩ _ => by
      have hTc : T.card = c := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hTM)).2
      have hEc : (T.image fun i : Fin q => ((⟨r2.val + 1, by have := r2.isLt; unfold R_MID at *; omega⟩ : Fin 17), i)).card = c := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hTc]
      rw [list_map_const_sum _ _ _ (fun _ _ => by
        rw [list_map_const_sum _ (s1.wt * (((512 : ℚ) ^ (7 - c))⁻¹ * ((8 : ℚ) ^ c)⁻¹)) _
            (fun _ _ => by rw [mkWEB2_wt, hEc]), Finset.length_toList, hcard_emb]),
        Finset.length_toList, hcard_p]),
      List.length_attach, Finset.length_toList]
    have hch : ((Finset.powersetCard c Thit).card : ℚ) ≤ (Nat.choose 3 c : ℚ) := by exact_mod_cast hchoose_le c
    have hfp := hfall (m := 7 - c) (by omega)
    have hrest_nn : (0 : ℚ) ≤ ((∏ i ∈ Finset.range c, (7 - i) : Nat) : ℚ) *
        (((∏ i ∈ Finset.range (7 - c), (q - excl.card - i) : Nat) : ℚ) * (s1.wt * (((512 : ℚ) ^ (7 - c))⁻¹ * ((8 : ℚ) ^ c)⁻¹))) := by
      have := s1.wt_nonneg; positivity
    calc ((Finset.powersetCard c Thit).card : ℚ) * (((∏ i ∈ Finset.range c, (7 - i) : Nat) : ℚ) *
            (((∏ i ∈ Finset.range (7 - c), (q - excl.card - i) : Nat) : ℚ) * (s1.wt * (((512 : ℚ) ^ (7 - c))⁻¹ * ((8 : ℚ) ^ c)⁻¹))))
        ≤ (Nat.choose 3 c : ℚ) * (((∏ i ∈ Finset.range c, (7 - i) : Nat) : ℚ) *
            (((∏ i ∈ Finset.range (7 - c), (q - excl.card - i) : Nat) : ℚ) * (s1.wt * (((512 : ℚ) ^ (7 - c))⁻¹ * ((8 : ℚ) ^ c)⁻¹)))) :=
          mul_le_mul_of_nonneg_right hch hrest_nn
      _ = s1.wt * ((((Nat.choose 3 c * (∏ i ∈ Finset.range c, (7 - i)) : Nat) : ℚ) / (8 : ℚ) ^ c) *
            (((∏ i ∈ Finset.range (7 - c), (q - excl.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ (7 - c))⁻¹)) := by
          push_cast; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by positivity)) s1.wt_nonneg
  unfold addRowWithStarTopE1 starTop1_q
  simp only [List.map_append, List.sum_append]
  have h0 := hlayer 0 (by decide)
  have h1 := hlayer 1 (by decide)
  have h2 := hlayer 2 (by decide)
  have h3 := hlayer 3 (by decide)
  refine (add_le_add (add_le_add (add_le_add h0 h1) h2) h3).trans_eq ?_
  norm_num [Finset.prod_range_succ]; ring

private theorem exists_addRowWithStarTopE1 {q : Nat} (pf : Fin q → HMsgBody) (s1 : SR2B1 q)
    (hs1_hit : s1.bs.hit (fun ki => (pathToDigits (pf ki.2).path53).1 ki.1))
    (r2 hr2 hr2_lt hr2_ne hr2_ne1 b2 L7 hL7 excl Thit hThit_sub hcross hThit_bs)
    (hThit_c : Thit.card ≤ 3)
    (hdir : ∀ lf ∈ L7, ∃ i : Fin q, (i ∈ excl → i ∈ Thit) ∧
      Hit3 (fun u => (pathToDigits (pf u).path53).1) i r2 hr2 b2 lf) :
    ∃ we ∈ addRowWithStarTopE1 s1 r2 hr2 hr2_lt hr2_ne hr2_ne1 b2 L7 hL7 excl Thit hThit_sub hcross hThit_bs,
      we.hit (fun ki => (pathToDigits (pf ki.2).path53).1 ki.1) := by
  classical
  let pd := fun u => (pathToDigits (pf u).path53).1
  let wf : L7 → Fin q := fun lf => (hdir lf.1 lf.2).choose
  have hwf_sh : ∀ lf : L7, wf lf ∈ excl → wf lf ∈ Thit := fun lf => (hdir lf.1 lf.2).choose_spec.1
  have hwf_hit : ∀ lf : L7, Hit3 pd (wf lf) r2 hr2 b2 lf.1 := fun lf => (hdir lf.1 lf.2).choose_spec.2
  have hwf_inj : Function.Injective wf := fun a c hac => Subtype.ext (hit3_inj_same_row (hwf_hit a) (hac ▸ hwf_hit c)).2
  let hitL : Finset (Fin 8) := L7.filter fun lf => ∃ h : lf ∈ L7, wf ⟨lf, h⟩ ∈ excl
  let T : Finset (Fin q) := hitL.attach.image fun x => wf ⟨x.1, (Finset.mem_filter.mp x.2).1⟩
  have hTsub : T ⊆ Thit := fun i hi => by
    obtain ⟨⟨lf, hlf⟩, _, rfl⟩ := Finset.mem_image.mp hi; exact hwf_sh _ (Finset.mem_filter.mp hlf).2.2
  have hTcard : T.card = hitL.card := by
    have hinj : Function.Injective (fun x : {x // x ∈ hitL} => wf ⟨x.1, (Finset.mem_filter.mp x.2).1⟩) :=
      fun a c h => Subtype.ext (Subtype.mk.inj (hwf_inj h))
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  have hTle3 : T.card ≤ 3 := (Finset.card_le_card hTsub).trans hThit_c
  have hbuild : ∀ (c : Nat) (hTc : T.card = c),
      ∃ we ∈ addRowWithStarTopE1Layer s1 r2 hr2 hr2_lt hr2_ne hr2_ne1 b2 L7 hL7 excl Thit hThit_sub hcross hThit_bs c,
        we.hit (fun ki => pd ki.2 ki.1) := by
    intro c hTc
    have hget : ∀ i : T, ∃ lf : L7, lf.1 ∈ hitL ∧ wf lf = i.1 := fun ⟨i, hi⟩ => by
      obtain ⟨⟨lf, hlf⟩, _, rfl⟩ := Finset.mem_image.mp hi
      exact ⟨⟨lf, (Finset.mem_filter.mp hlf).1⟩, hlf, rfl⟩
    let lfOf : T → L7 := fun i => (hget i).choose
    have hlfOf_hit : ∀ i : T, (lfOf i).1 ∈ hitL := fun i => (hget i).choose_spec.1
    have hlfOf_wf : ∀ i : T, wf (lfOf i) = i.1 := fun i => (hget i).choose_spec.2
    let p : Fin c ↪ L7 :=
      ⟨fun j => lfOf (T.equivFin.symm (Fin.cast hTc.symm j)), fun a b hab => by
        have h1 : (T.equivFin.symm (Fin.cast hTc.symm a)).1 = (T.equivFin.symm (Fin.cast hTc.symm b)).1 := by
          dsimp only at hab; rw [← hlfOf_wf, ← hlfOf_wf, hab]
        exact Fin.cast_injective _ (T.equivFin.symm.injective (Subtype.ext h1))⟩
    let usedL : Finset (Fin 8) := Finset.univ.image fun j : Fin c => (p j).1
    have hused_eq : usedL = hitL := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact hlfOf_hit _
      · rw [Finset.card_image_of_injective _ (fun a b h => p.injective (Subtype.ext h)), Finset.card_univ, Fintype.card_fin]; omega
    have hused_sub : usedL ⊆ L7 := fun x hx => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact (p j).2
    have hused_c : usedL.card = c := by
      rw [Finset.card_image_of_injective _ (fun a b h => p.injective (Subtype.ext h)), Finset.card_univ, Fintype.card_fin]
    let L' := L7 \ usedL
    have hL' : L'.card = 7 - c := by rw [Finset.card_sdiff_of_subset hused_sub, hL7, hused_c]
    let eL' : Fin (7 - c) ↪ Fin 8 := finsetEmbCastB L' hL'
    let wfn : Fin (7 - c) → ↥(Finset.univ \ excl : Finset (Fin q)) := fun j =>
      ⟨wf ⟨eL' j, (Finset.mem_sdiff.mp (finsetEmb_mem L' (Fin.cast hL'.symm j))).1⟩,
       Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hme => by
        have hm := finsetEmb_mem L' (Fin.cast hL'.symm j)
        have : eL' j ∈ hitL := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hm).1, _, hme⟩
        rw [← hused_eq] at this; exact (Finset.mem_sdiff.mp hm).2 this⟩⟩
    let w : Fin (7 - c) ↪ ↥(Finset.univ \ excl : Finset (Fin q)) :=
      ⟨wfn, fun a b hab => by
        have h1 : wf ⟨eL' a, _⟩ = wf ⟨eL' b, _⟩ := congrArg Subtype.val hab
        exact eL'.injective (Subtype.mk.inj (hwf_inj h1))⟩
    have hTM : T ∈ (Finset.powersetCard c Thit).toList := Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨hTsub, hTc⟩)
    refine ⟨_, List.mem_flatMap.mpr ⟨⟨T, hTM⟩, List.mem_attach _ _,
      List.mem_flatMap.mpr ⟨p, (by simp only [Finset.mem_toList, Finset.mem_univ]),
        List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩, ?_⟩
    refine mkWEB2_hit hs1_hit (fun j => hwf_hit _) (fun ⟨x, hx⟩ => ?_)
    obtain ⟨i, hiT, rfl⟩ := Finset.mem_image.mp hx
    have hcast_eq : T.equivFin.symm (Fin.cast hTc.symm (Fin.cast hTc (T.equivFin ⟨i, hiT⟩))) = ⟨i, hiT⟩ := by simp
    change pd i _ = (lfOf (T.equivFin.symm (Fin.cast hTc.symm (Fin.cast hTc (T.equivFin ⟨i, hiT⟩))))).1
    rw [hcast_eq]
    have hhit := (hwf_hit (lfOf ⟨i, hiT⟩)).2.2
    rw [hlfOf_wf] at hhit; exact hhit
  unfold addRowWithStarTopE1
  rcases (show T.card = 0 ∨ T.card = 1 ∨ T.card = 2 ∨ T.card = 3 by omega) with h0 | h1 | h2 | h3
  · obtain ⟨we, hm, hh⟩ := hbuild 0 h0
    exact ⟨we, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm)), hh⟩
  · obtain ⟨we, hm, hh⟩ := hbuild 1 h1
    exact ⟨we, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hm)), hh⟩
  · obtain ⟨we, hm, hh⟩ := hbuild 2 h2
    exact ⟨we, List.mem_append_left _ (List.mem_append_right _ hm), hh⟩
  · obtain ⟨we, hm, hh⟩ := hbuild 3 h3
    exact ⟨we, List.mem_append_right _ hm, hh⟩

private theorem childBlk_eq_iff_of_parent {b2 b1 : Fin 64} (hp : b2 ∈ parentBlks b1) (lf : Fin 8) :
    childBlk b2 lf = b1 ↔ lf = ⟨b1.val % 8, Nat.mod_lt _ (by decide)⟩ := by
  have hdiv : b2.val % 8 = b1.val / 8 := (Finset.mem_filter.mp hp).2
  constructor
  · intro h; have hv := congrArg Fin.val h; dsimp [childBlk] at hv
    have := b2.isLt; have := b1.isLt; have := lf.isLt; apply Fin.ext; dsimp only; omega
  · intro h; subst h; apply Fin.ext; dsimp [childBlk]; have := b1.isLt; omega

private theorem childBlk_ne_of_not_parent {b2 b1 : Fin 64} (hnp : b2 ∉ parentBlks b1) (lf : Fin 8) :
    childBlk b2 lf ≠ b1 := by
  intro h; apply hnp
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have hv := congrArg Fin.val h; dsimp [childBlk] at hv; have := b2.isLt; have := b1.isLt; have := lf.isLt; omega

private theorem card_B_np_d (b1 c : Fin 64) :
    ((Finset.univ : Finset (Fin 64)).filter fun b2 => b2 ∉ parentBlks b1 ∧ b2.val / 8 ≠ c.val % 8).card = 49 := by
  simp only [parentBlks, Finset.mem_filter, Finset.mem_univ, true_and]
  have h : ∀ p q : Fin 8, ((Finset.univ : Finset (Fin 64)).filter fun b2 => b2.val % 8 ≠ p.val ∧ b2.val / 8 ≠ q.val).card = 49 := by decide
  exact h ⟨b1.val / 8, by omega⟩ ⟨c.val % 8, Nat.mod_lt _ (by decide)⟩

private theorem card_B_np_s (b1 c : Fin 64) :
    ((Finset.univ : Finset (Fin 64)).filter fun b2 => b2 ∉ parentBlks b1 ∧ b2.val / 8 = c.val % 8).card = 7 := by
  simp only [parentBlks, Finset.mem_filter, Finset.mem_univ, true_and]
  have h : ∀ p q : Fin 8, ((Finset.univ : Finset (Fin 64)).filter fun b2 => b2.val % 8 ≠ p.val ∧ b2.val / 8 = q.val).card = 7 := by decide
  exact h ⟨b1.val / 8, by omega⟩ ⟨c.val % 8, Nat.mod_lt _ (by decide)⟩

private theorem card_B_p_d (b1 c : Fin 64) :
    ((Finset.univ : Finset (Fin 64)).filter fun b2 => b2 ∈ parentBlks b1 ∧ b2.val / 8 ≠ c.val % 8).card = 7 := by
  simp only [parentBlks, Finset.mem_filter, Finset.mem_univ, true_and]
  have h : ∀ p q : Fin 8, ((Finset.univ : Finset (Fin 64)).filter fun b2 => b2.val % 8 = p.val ∧ b2.val / 8 ≠ q.val).card = 7 := by decide
  exact h ⟨b1.val / 8, by omega⟩ ⟨c.val % 8, Nat.mod_lt _ (by decide)⟩

private theorem card_B_p_s (b1 c : Fin 64) :
    ((Finset.univ : Finset (Fin 64)).filter fun b2 => b2 ∈ parentBlks b1 ∧ b2.val / 8 = c.val % 8).card = 1 := by
  simp only [parentBlks, Finset.mem_filter, Finset.mem_univ, true_and]
  have h : ∀ p q : Fin 8, ((Finset.univ : Finset (Fin 64)).filter fun b2 => b2.val % 8 = p.val ∧ b2.val / 8 = q.val).card = 1 := by decide
  exact h ⟨b1.val / 8, by omega⟩ ⟨c.val % 8, Nat.mod_lt _ (by decide)⟩

private theorem card_R1_add_c2_le (rS r1 : Fin R_MID)
    (hrS : 1 ≤ rS.val) (hrTop : rS.val + 1 < R_MID)
    (hr1 : 1 ≤ r1.val) (hr1_ne : r1 ≠ rS) (hr1_ne1 : r1.val ≠ rS.val + 1) :
    (rowsPos.filter fun r2 : Fin R_MID => (r2.val + 3 ≤ rS.val ∨ rS.val + 4 ≤ r2.val) ∧ r2.val + 3 ≤ r1.val).card +
    (if 2 ≤ r1.val ∧ (r1.val - 1 + 3 ≤ rS.val ∨ rS.val + 4 ≤ r1.val - 1) then 1 else 0) ≤
    if r1.val < rS.val ∨ r1.val = rS.val + 2 then 11 else 9 := by
  have hrS_lt : rS.val < 16 := rS.isLt
  have hr1_lt : r1.val < 16 := r1.isLt
  have hneS : r1.val ≠ rS.val := fun h => hr1_ne (Fin.ext h)
  set R1 := rowsPos.filter fun r2 : Fin R_MID => (r2.val + 3 ≤ rS.val ∨ rS.val + 4 ≤ r2.val) ∧ r2.val + 3 ≤ r1.val
  set c2 : Prop := 2 ≤ r1.val ∧ (r1.val - 1 + 3 ≤ rS.val ∨ rS.val + 4 ≤ r1.val - 1)
  let S : Finset (Fin R_MID) :=
    if hc : c2 then insert ⟨r1.val - 1, by unfold R_MID at *; omega⟩ R1 else R1
  have hSc : S.card = R1.card + (if c2 then 1 else 0) := by
    by_cases hc : c2
    · simp only [S, dif_pos hc, if_pos hc]
      rw [Finset.card_insert_of_notMem]
      intro hm; have hf := (Finset.mem_filter.mp hm).2.2; dsimp at hf; omega
    · simp only [S, dif_neg hc, if_neg hc, add_zero]
  rw [← hSc]
  by_cases hsmall : r1.val < rS.val ∨ r1.val = rS.val + 2
  · rw [if_pos hsmall]
    refine (Finset.card_le_card (t := rowsPos.filter fun r : Fin R_MID => r.val + 3 ≤ rS.val ∨ rS.val + 4 ≤ r.val) ?_).trans
      (card_RfarB_le rS hrS hrTop)
    intro x hx
    by_cases hc : c2
    · simp only [S, dif_pos hc, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, hc.2⟩
      · have hf := Finset.mem_filter.mp hx; exact Finset.mem_filter.mpr ⟨hf.1, hf.2.1⟩
    · simp only [S, dif_neg hc] at hx
      have hf := Finset.mem_filter.mp hx; exact Finset.mem_filter.mpr ⟨hf.1, hf.2.1⟩
  · rw [if_neg hsmall]
    have hge3 : rS.val + 3 ≤ r1.val := by omega
    by_cases hle4 : r1.val ≤ rS.val + 4
    · have hnc2 : ¬ c2 := by dsimp [c2]; omega
      simp only [S, dif_neg hnc2]
      calc R1.card = (R1.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.Icc 1 9).card := Finset.card_le_card fun k hk => by
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
            have hf := Finset.mem_filter.mp hx
            have hx1 : 1 ≤ x.val := (Finset.mem_filter.mp hf.1).2
            exact Finset.mem_Icc.mpr ⟨hx1, by omega⟩
        _ = 9 := by decide
    · by_cases heq5 : r1.val = rS.val + 5
      · rw [hSc]
        have hR1_le7 : R1.card ≤ 7 := by
          calc R1.card = (R1.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
            _ ≤ (Finset.Icc 1 7).card := Finset.card_le_card fun k hk => by
                obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
                have hf := Finset.mem_filter.mp hx
                have hx1 : 1 ≤ x.val := (Finset.mem_filter.mp hf.1).2
                exact Finset.mem_Icc.mpr ⟨hx1, by omega⟩
            _ = 7 := by decide
        split_ifs <;> omega
      · have hge6 : rS.val + 6 ≤ r1.val := by omega
        let a0 : Fin R_MID := rS
        let a1 : Fin R_MID := ⟨rS.val + 1, hrTop⟩
        let a2 : Fin R_MID := ⟨rS.val + 2, by unfold R_MID at *; omega⟩
        let a3 : Fin R_MID := ⟨rS.val + 3, by unfold R_MID at *; omega⟩
        let a4 : Fin R_MID := ⟨r1.val - 2, by unfold R_MID at *; omega⟩
        let a5 : Fin R_MID := r1
        let T : Finset (Fin R_MID) := {a0, a1, a2, a3, a4, a5}
        have hT6 : T.card = 6 := by
          have hne : ∀ u v : Fin R_MID, u.val ≠ v.val → u ≠ v := fun u v h heq => h (congrArg Fin.val heq)
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_pair]
          · exact hne _ _ (by dsimp [a4, a5]; omega)
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hne _ _ (by dsimp [a3, a4]; omega), hne _ _ (by dsimp [a3, a5]; omega)⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hne _ _ (by dsimp [a2, a3]; omega), hne _ _ (by dsimp [a2, a4]; omega), hne _ _ (by dsimp [a2, a5]; omega)⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hne _ _ (by dsimp [a1, a2]; omega), hne _ _ (by dsimp [a1, a3]; omega),
                   hne _ _ (by dsimp [a1, a4]; omega), hne _ _ (by dsimp [a1, a5]; omega)⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hne _ _ (by dsimp [a0, a1]; omega), hne _ _ (by dsimp [a0, a2]; omega),
                   hne _ _ (by dsimp [a0, a3]; omega), hne _ _ (by dsimp [a0, a4]; omega), hne _ _ (by dsimp [a0, a5]; omega)⟩
        have hTsub : T ⊆ rowsPos := fun x hx => by
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by (try dsimp [a0, a1, a2, a3, a4, a5]); omega⟩
        have hSsub : S ⊆ rowsPos \ T := fun x hx => by
          have hx_props : x ∈ rowsPos ∧ (x.val + 3 ≤ rS.val ∨ rS.val + 4 ≤ x.val) ∧ (x.val + 3 ≤ r1.val ∨ x.val + 1 = r1.val) := by
            by_cases hc : c2
            · simp only [S, dif_pos hc, Finset.mem_insert] at hx
              rcases hx with rfl | hx
              · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, hc.2, Or.inr (by dsimp; omega)⟩
              · have hf := Finset.mem_filter.mp hx; exact ⟨hf.1, hf.2.1, Or.inl hf.2.2⟩
            · simp only [S, dif_neg hc] at hx
              have hf := Finset.mem_filter.mp hx; exact ⟨hf.1, hf.2.1, Or.inl hf.2.2⟩
          refine Finset.mem_sdiff.mpr ⟨hx_props.1, fun hmT => ?_⟩
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hmT
          rcases hmT with rfl | rfl | rfl | rfl | rfl | rfl <;> ((try dsimp [a0, a1, a2, a3, a4, a5] at hx_props); omega)
        calc S.card ≤ (rowsPos \ T).card := Finset.card_le_card hSsub
          _ = rowsPos.card - 6 := by rw [Finset.card_sdiff_of_subset hTsub, hT6]
          _ = 9 := by rw [card_rowsPos]

private theorem hcrossB2_W1 {q dm : Nat} (s1 : SR2B1 q) (r2 : Fin R_MID)
    (hfarS : r2.val + 3 ≤ s1.base.rStar.val ∨ s1.base.rStar.val + 4 ≤ r2.val)
    (w : Fin dm ↪ ↥(Finset.univ \ s1.W1 : Finset (Fin q))) (a : Fin s1.mTot) (j : Fin dm) :
    s1.bs.wi a ≠ (w.trans (Function.Embedding.subtype _)) j ∨ (s1.bs.r a).val + 3 ≤ r2.val ∨ r2.val + 3 ≤ (s1.bs.r a).val := by
  rcases s1.hrow_mem a with ⟨hrS, _⟩ | ⟨hrT, _⟩ | ⟨hr1, _⟩
  · right; rw [hrS]; omega
  · right; omega
  · left; intro heq; simp only [Function.Embedding.trans_apply, Function.Embedding.subtype_apply] at heq
    exact (Finset.mem_sdiff.mp (w j).2).2 (heq ▸ s1.hW1_bars a hr1)

private theorem hcrossB2_ST {q dm : Nat} (s1 : SR2B1 q) (r2 : Fin R_MID)
    (hfar1 : r2.val + 3 ≤ s1.r1.val)
    (w : Fin dm ↪ ↥(Finset.univ \ (s1.base.Wstar ∪ s1.base.Wtop) : Finset (Fin q))) (a : Fin s1.mTot) (j : Fin dm) :
    s1.bs.wi a ≠ (w.trans (Function.Embedding.subtype _)) j ∨ (s1.bs.r a).val + 3 ≤ r2.val ∨ r2.val + 3 ≤ (s1.bs.r a).val := by
  rcases s1.hrow_mem a with ⟨hrS, _⟩ | ⟨hrT, _⟩ | ⟨hr1, _⟩
  · left; intro heq; simp only [Function.Embedding.trans_apply, Function.Embedding.subtype_apply] at heq
    exact (Finset.mem_sdiff.mp (w j).2).2 (Finset.mem_union_left _ (heq ▸ s1.hWstar_bars a hrS))
  · left; intro heq; simp only [Function.Embedding.trans_apply, Function.Embedding.subtype_apply] at heq
    exact (Finset.mem_sdiff.mp (w j).2).2 (Finset.mem_union_right _ (heq ▸ s1.hWtop_bars a hrT))
  · right; right; rw [hr1]; exact hfar1

private theorem hcrossB2_T1 {q dm : Nat} (s1 : SR2B1 q) (r2 : Fin R_MID)
    (hge : s1.base.rStar.val + 3 ≤ r2.val)
    (w : Fin dm ↪ ↥(Finset.univ \ (s1.base.Wtop ∪ s1.W1) : Finset (Fin q))) (a : Fin s1.mTot) (j : Fin dm) :
    s1.bs.wi a ≠ (w.trans (Function.Embedding.subtype _)) j ∨ (s1.bs.r a).val + 3 ≤ r2.val ∨ r2.val + 3 ≤ (s1.bs.r a).val := by
  rcases s1.hrow_mem a with ⟨hrS, _⟩ | ⟨hrT, _⟩ | ⟨hr1, _⟩
  · right; left; rw [hrS]; exact hge
  · left; intro heq; simp only [Function.Embedding.trans_apply, Function.Embedding.subtype_apply] at heq
    exact (Finset.mem_sdiff.mp (w j).2).2 (Finset.mem_union_left _ (heq ▸ s1.hWtop_bars a hrT))
  · left; intro heq; simp only [Function.Embedding.trans_apply, Function.Embedding.subtype_apply] at heq
    exact (Finset.mem_sdiff.mp (w j).2).2 (Finset.mem_union_right _ (heq ▸ s1.hW1_bars a hr1))

private theorem hcrossB2_All {q dm : Nat} (s1 : SR2B1 q) (r2 : Fin R_MID)
    (w : Fin dm ↪ ↥(Finset.univ \ (s1.base.Wstar ∪ s1.base.Wtop ∪ s1.W1) : Finset (Fin q))) (a : Fin s1.mTot) (j : Fin dm) :
    s1.bs.wi a ≠ (w.trans (Function.Embedding.subtype _)) j ∨ (s1.bs.r a).val + 3 ≤ r2.val ∨ r2.val + 3 ≤ (s1.bs.r a).val := by
  left; have hn := (Finset.mem_sdiff.mp (w j).2).2; intro heq
  simp only [Function.Embedding.trans_apply, Function.Embedding.subtype_apply] at heq
  rcases s1.hrow_mem a with ⟨hrS, _⟩ | ⟨hrT, _⟩ | ⟨hr1, _⟩
  · exact hn (Finset.mem_union_left _ (Finset.mem_union_left _ (heq ▸ s1.hWstar_bars a hrS)))
  · exact hn (Finset.mem_union_left _ (Finset.mem_union_right _ (heq ▸ s1.hWtop_bars a hrT)))
  · exact hn (Finset.mem_union_right _ (heq ▸ s1.hW1_bars a hr1))

private theorem hP2_disjB2 {q : Nat} (s1 : SR2B1 q) (r2 : Fin R_MID) (hr2 : r2.val = s1.base.rStar.val + 2)
    (i : Fin q) (hnot1 : i ∉ s1.W1) (a : Fin s1.mTot) :
    (⟨r2.val + 1, by have := r2.isLt; unfold R_MID at *; omega⟩, i) ∉ hit3Bar (s1.bs.r a) (s1.bs.hr a) (s1.bs.wi a) := by
  intro hm; simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
  rcases s1.hrow_mem a with ⟨hrS, _⟩ | ⟨hrT, _⟩ | ⟨hr1, _⟩
  · rcases hm with ⟨ek, _⟩ | ⟨ek, _⟩ | ⟨ek, _⟩ <;> (have hv := Fin.mk.inj ek; rw [hrS] at hv; omega)
  · rcases hm with ⟨ek, _⟩ | ⟨ek, _⟩ | ⟨ek, _⟩ <;> (have hv := Fin.mk.inj ek; omega)
  · rcases hm with ⟨_, ei⟩ | ⟨_, ei⟩ | ⟨_, ei⟩ <;> exact hnot1 (ei ▸ s1.hW1_bars a hr1)

private theorem hP3_disjB2 {q : Nat} (s1 : SR2B1 q) (r2 : Fin R_MID) (hr2 : r2.val = s1.base.rStar.val + 3)
    (i : Fin q) (hnot1 : i ∉ s1.W1) (a : Fin s1.mTot) :
    (⟨r2.val, by have := r2.isLt; unfold R_MID at *; omega⟩, i) ∉ hit3Bar (s1.bs.r a) (s1.bs.hr a) (s1.bs.wi a) ∧
    (⟨r2.val + 1, by have := r2.isLt; unfold R_MID at *; omega⟩, i) ∉ hit3Bar (s1.bs.r a) (s1.bs.hr a) (s1.bs.wi a) := by
  rcases s1.hrow_mem a with ⟨hrS, _⟩ | ⟨hrT, _⟩ | ⟨hr1, _⟩
  · constructor
    · intro hm; simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨ek, _⟩ | ⟨ek, _⟩ | ⟨ek, _⟩ <;> (have hv := Fin.mk.inj ek; rw [hrS] at hv; omega)
    · intro hm; simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨ek, _⟩ | ⟨ek, _⟩ | ⟨ek, _⟩ <;> (have hv := Fin.mk.inj ek; rw [hrS] at hv; omega)
  · constructor
    · intro hm; simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨ek, _⟩ | ⟨ek, _⟩ | ⟨ek, _⟩ <;> (have hv := Fin.mk.inj ek; omega)
    · intro hm; simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨ek, _⟩ | ⟨ek, _⟩ | ⟨ek, _⟩ <;> (have hv := Fin.mk.inj ek; omega)
  · constructor
    · intro hm; simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨_, ei⟩ | ⟨_, ei⟩ | ⟨_, ei⟩ <;> exact hnot1 (ei ▸ s1.hW1_bars a hr1)
    · intro hm; simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨_, ei⟩ | ⟨_, ei⟩ | ⟨_, ei⟩ <;> exact hnot1 (ei ▸ s1.hW1_bars a hr1)

private noncomputable def extendB2Br1 {q : Nat} (s1 : SR2B1 q) : List (WeightedExtra q) :=
  let R1 := rowsPos.filter fun r2 : Fin R_MID => (r2.val + 3 ≤ s1.base.rStar.val ∨ s1.base.rStar.val + 4 ≤ r2.val) ∧ r2.val + 3 ≤ s1.r1.val
  R1.toList.attach.flatMap fun ⟨r2, hrM⟩ =>
    let hf := Finset.mem_filter.mp (Finset.mem_toList.mp hrM)
    have hr2 : 1 ≤ r2.val := (Finset.mem_filter.mp hf.1).2
    have hfarS := hf.2.1; have hfar1 := hf.2.2
    (Finset.univ : Finset (Fin 64)).toList.flatMap fun b2 =>
      (Finset.univ : Finset (Fin 8 ↪ Fin q)).toList.map fun w =>
        mkWEB2 s1 r2 hr2 (by omega) (fun h => by have := congrArg Fin.val h; omega) (by omega)
          b2 (Function.Embedding.refl _) w
          (fun a _ => by rcases s1.hrow_mem a with ⟨hrS, _⟩ | ⟨hrT, _⟩ | ⟨hr1, _⟩ <;> (right; omega))
          ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _))
          (Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)

private noncomputable def extendB2Br2 {q : Nat} (s1 : SR2B1 q) : List (WeightedExtra q) :=
  if hcond : 2 ≤ s1.r1.val ∧ (s1.r1.val - 1 + 3 ≤ s1.base.rStar.val ∨ s1.base.rStar.val + 4 ≤ s1.r1.val - 1) then
    let r2 : Fin R_MID := ⟨s1.r1.val - 1, by have := s1.r1.isLt; unfold R_MID at *; omega⟩
    ((Finset.univ \ parentBlks s1.b1).toList.flatMap fun b2 =>
      (Finset.univ : Finset (Fin 8 ↪ ↥(Finset.univ \ s1.W1 : Finset (Fin q)))).toList.map fun w =>
        mkWEB2 s1 r2 (by dsimp [r2]; omega) (by dsimp [r2]; omega) (fun h => by have := congrArg Fin.val h; dsimp [r2] at this; omega)
          (by dsimp [r2]; omega) b2 (Function.Embedding.refl _) (w.trans (Function.Embedding.subtype _))
          (hcrossB2_W1 s1 r2 hcond.2 w) ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _))
          (Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)) ++
    ((parentBlks s1.b1).toList.flatMap fun b2 =>
      (Finset.univ : Finset (Fin 7 ↪ ↥(Finset.univ \ s1.W1 : Finset (Fin q)))).toList.map fun w =>
        mkWEB2 s1 r2 (by dsimp [r2]; omega) (by dsimp [r2]; omega) (fun h => by have := congrArg Fin.val h; dsimp [r2] at this; omega)
          (by dsimp [r2]; omega) b2 (leavesAvoiding1 ⟨s1.b1.val % 8, Nat.mod_lt _ (by decide)⟩) (w.trans (Function.Embedding.subtype _))
          (hcrossB2_W1 s1 r2 hcond.2 w) ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _))
          (Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _))
  else []

private noncomputable def extendB2Br3 {q : Nat} (s1 : SR2B1 q) : List (WeightedExtra q) :=
  if hcond : 3 ≤ s1.r1.val ∧ (s1.r1.val - 2 + 3 ≤ s1.base.rStar.val ∨ s1.base.rStar.val + 4 ≤ s1.r1.val - 2) then
    let r2 : Fin R_MID := ⟨s1.r1.val - 2, by have := s1.r1.isLt; unfold R_MID at *; omega⟩
    (Finset.univ : Finset (Fin 64)).toList.flatMap fun b2 =>
      (Finset.univ : Finset (Fin 7 ↪ ↥(Finset.univ \ s1.W1 : Finset (Fin q)))).toList.map fun w =>
        mkWEB2 s1 r2 (by dsimp [r2]; omega) (by dsimp [r2]; omega) (fun h => by have := congrArg Fin.val h; dsimp [r2] at this; omega)
          (by dsimp [r2]; omega) b2 (leavesAvoiding1 ⟨s1.b1.val / 8, by omega⟩) (w.trans (Function.Embedding.subtype _))
          (hcrossB2_W1 s1 r2 hcond.2 w) ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _))
          (Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)
  else []

private noncomputable def extendB2Br4 {q : Nat} (s1 : SR2B1 q) : List (WeightedExtra q) :=
  if hcond : 3 ≤ s1.base.rStar.val ∧ s1.base.rStar.val - 2 < s1.r1.val then
    let r2 : Fin R_MID := ⟨s1.base.rStar.val - 2, by have := s1.base.rStar.isLt; unfold R_MID at *; omega⟩
    let badS : Finset (Fin 8) := s1.base.bStar.image fun b0 => ⟨b0.val / 8, by omega⟩
    if hfar1 : r2.val + 3 ≤ s1.r1.val then
      have hgood : 6 ≤ (Finset.univ \ badS).card := by
        have hb : badS.card ≤ 2 := Finset.card_image_le.trans (le_of_eq s1.base.hbStar)
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
      let L6 := detSubset (Finset.univ \ badS) hgood
      have hL6 := (detSubset_spec (Finset.univ \ badS) hgood).2
      let eL : Fin 6 ↪ Fin 8 := finsetEmbCastB L6 hL6
      (Finset.univ : Finset (Fin 64)).toList.flatMap fun b2 =>
        (Finset.univ : Finset (Fin 6 ↪ ↥(Finset.univ \ s1.base.Wstar : Finset (Fin q)))).toList.map fun w =>
          mkWEB2 s1 r2 (by dsimp [r2]; omega) hcond.2 (fun h => by have := congrArg Fin.val h; dsimp [r2] at this; omega)
            (by dsimp [r2]; omega) b2 eL (w.trans (Function.Embedding.subtype _))
            (fun a j => by
              rcases s1.hrow_mem a with ⟨hrS, _⟩ | ⟨hrT, _⟩ | ⟨hr1, _⟩
              · left; intro heq; simp only [Function.Embedding.trans_apply, Function.Embedding.subtype_apply] at heq
                exact (Finset.mem_sdiff.mp (w j).2).2 (heq ▸ s1.hWstar_bars a hrS)
              · right; right; dsimp [r2]; omega
              · right; right; rw [hr1]; exact hfar1)
            ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _))
            (Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)
    else
      (Finset.univ : Finset (Fin 64)).toList.flatMap fun b2 =>
        let bad : Finset (Fin 8) := badS ∪ (Finset.univ.filter fun lf => childBlk b2 lf = s1.b1)
        have hbad : bad.card ≤ 3 := by
          have h1 : badS.card ≤ 2 := Finset.card_image_le.trans (le_of_eq s1.base.hbStar)
          have h2 : (Finset.univ.filter fun lf : Fin 8 => childBlk b2 lf = s1.b1).card ≤ 1 := by
            calc _ = ((Finset.univ.filter fun lf : Fin 8 => childBlk b2 lf = s1.b1).image (childBlk b2)).card :=
                  (Finset.card_image_of_injective _ (fun x y h => by have := congrArg Fin.val h; dsimp [childBlk] at this; exact Fin.ext (by omega))).symm
              _ ≤ ({s1.b1} : Finset (Fin 64)).card := Finset.card_le_card fun x hx => by obtain ⟨lf, hlf, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hlf).2
              _ = 1 := Finset.card_singleton _
          exact (Finset.card_union_le _ _).trans (by omega)
        have hgood : 5 ≤ (Finset.univ \ bad).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
        let L5 := detSubset (Finset.univ \ bad) hgood
        have hL5 := (detSubset_spec (Finset.univ \ bad) hgood).2
        let eL : Fin 5 ↪ Fin 8 := finsetEmbCastB L5 hL5
        (Finset.univ : Finset (Fin 5 ↪ ↥(Finset.univ \ (s1.base.Wstar ∪ s1.W1) : Finset (Fin q)))).toList.map fun w =>
          mkWEB2 s1 r2 (by dsimp [r2]; omega) hcond.2 (fun h => by have := congrArg Fin.val h; dsimp [r2] at this; omega)
            (by dsimp [r2]; omega) b2 eL (w.trans (Function.Embedding.subtype _))
            (fun a j => by
              rcases s1.hrow_mem a with ⟨hrS, _⟩ | ⟨hrT, _⟩ | ⟨hr1, _⟩
              · left; intro heq; simp only [Function.Embedding.trans_apply, Function.Embedding.subtype_apply] at heq
                exact (Finset.mem_sdiff.mp (w j).2).2 (Finset.mem_union_left _ (heq ▸ s1.hWstar_bars a hrS))
              · right; right; dsimp [r2]; omega
              · left; intro heq; simp only [Function.Embedding.trans_apply, Function.Embedding.subtype_apply] at heq
                exact (Finset.mem_sdiff.mp (w j).2).2 (Finset.mem_union_right _ (heq ▸ s1.hW1_bars a hr1)))
            ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _))
            (Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)
  else []

private noncomputable def extendB2Br5 {q : Nat} (s1 : SR2B1 q) : List (WeightedExtra q) :=
  if hcond : 2 ≤ s1.base.rStar.val ∧ s1.base.rStar.val - 1 < s1.r1.val then
    let r2 : Fin R_MID := ⟨s1.base.rStar.val - 1, by have := s1.base.rStar.isLt; unfold R_MID at *; omega⟩
    have hfar1 : r2.val + 3 ≤ s1.r1.val := by
      have hne : s1.r1.val ≠ s1.base.rStar.val := fun h => s1.hr1_ne (Fin.ext h)
      have hne1 := s1.hr1_ne1; dsimp [r2]; omega
    (Finset.univ : Finset (Fin 64)).toList.flatMap fun b2 =>
      let bad : Finset (Fin 8) := (Finset.univ.filter fun lf => childBlk b2 lf ∈ s1.base.bStar) ∪ {⟨s1.base.cTop.val / 8, by omega⟩}
      have hbad : bad.card ≤ 3 := by
        have h1 : (Finset.univ.filter fun lf : Fin 8 => childBlk b2 lf ∈ s1.base.bStar).card ≤ 2 := by
          calc _ = ((Finset.univ.filter fun lf : Fin 8 => childBlk b2 lf ∈ s1.base.bStar).image (childBlk b2)).card :=
                (Finset.card_image_of_injective _ (fun x y h => by have := congrArg Fin.val h; dsimp [childBlk] at this; exact Fin.ext (by omega))).symm
            _ ≤ s1.base.bStar.card := Finset.card_le_card fun x hx => by obtain ⟨lf, hlf, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp hlf).2
            _ = 2 := s1.base.hbStar
        exact (Finset.card_union_le _ _).trans (by simp; omega)
      have hgood : 5 ≤ (Finset.univ \ bad).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
      let L5 := detSubset (Finset.univ \ bad) hgood
      have hL5 := (detSubset_spec (Finset.univ \ bad) hgood).2
      let eL : Fin 5 ↪ Fin 8 := finsetEmbCastB L5 hL5
      (Finset.univ : Finset (Fin 5 ↪ ↥(Finset.univ \ (s1.base.Wstar ∪ s1.base.Wtop) : Finset (Fin q)))).toList.map fun w =>
        mkWEB2 s1 r2 (by dsimp [r2]; omega) hcond.2 (fun h => by have := congrArg Fin.val h; dsimp [r2] at this; omega)
          (by dsimp [r2]; omega) b2 eL (w.trans (Function.Embedding.subtype _)) (hcrossB2_ST s1 r2 hfar1 w)
          ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _))
          (Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)
  else []

private noncomputable def extendB2Br6 {q : Nat} (s1 : SR2B1 q) : List (WeightedExtra q) :=
  if hcond : s1.base.rStar.val + 5 ≤ s1.r1.val then
    let r2 : Fin R_MID := ⟨s1.base.rStar.val + 2, by have := s1.r1.isLt; unfold R_MID at *; omega⟩
    let blksDiff := (Finset.univ : Finset (Fin 64)).filter fun b2 => b2.val / 8 ≠ s1.base.cTop.val % 8
    let blksSame := (Finset.univ : Finset (Fin 64)).filter fun b2 => b2.val / 8 = s1.base.cTop.val % 8
    (blksDiff.toList.flatMap fun b2 =>
      (Finset.powersetCard 6 (Finset.univ : Finset (Fin 8))).toList.attach.flatMap fun ⟨L6, hLM⟩ =>
        have hL6 : L6.card = 6 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hLM)).2
        let eL : Fin 6 ↪ Fin 8 := finsetEmbCastB L6 hL6
        (Finset.univ : Finset (Fin 6 ↪ ↥(Finset.univ \ (s1.base.Wstar ∪ s1.base.Wtop) : Finset (Fin q)))).toList.map fun w =>
          mkWEB2 s1 r2 (by dsimp [r2]; omega) (by dsimp [r2]; omega) (fun h => by have := congrArg Fin.val h; dsimp [r2] at this; omega)
            (by dsimp [r2]; omega) b2 eL (w.trans (Function.Embedding.subtype _)) (hcrossB2_ST s1 r2 (by dsimp [r2]; omega) w)
            ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _))
            (Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)) ++
    (blksSame.toList.flatMap fun b2 =>
      (Finset.powersetCard 5 (Finset.univ : Finset (Fin 8))).toList.attach.flatMap fun ⟨L5, hLM⟩ =>
        have hL5 : L5.card = 5 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hLM)).2
        let eL : Fin 5 ↪ Fin 8 := finsetEmbCastB L5 hL5
        (Finset.univ : Finset (Fin 5 ↪ ↥(Finset.univ \ (s1.base.Wstar ∪ s1.base.Wtop) : Finset (Fin q)))).toList.map fun w =>
          mkWEB2 s1 r2 (by dsimp [r2]; omega) (by dsimp [r2]; omega) (fun h => by have := congrArg Fin.val h; dsimp [r2] at this; omega)
            (by dsimp [r2]; omega) b2 eL (w.trans (Function.Embedding.subtype _)) (hcrossB2_ST s1 r2 (by dsimp [r2]; omega) w)
            ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _))
            (Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _))
  else []

private noncomputable def extendB2Br7 {q : Nat} (s1 : SR2B1 q) : List (WeightedExtra q) :=
  if hcond : s1.r1.val = s1.base.rStar.val + 3 then
    let b := s1.base
    let r2 : Fin R_MID := ⟨s1.base.rStar.val + 2, by have := s1.r1.isLt; unfold R_MID at *; omega⟩
    let L7 : Finset (Fin 8) := Finset.univ.erase ⟨s1.b1.val % 8, Nat.mod_lt _ (by decide)⟩
    have hL7 : L7.card = 7 := by simp [L7]
    let exclAll : Finset (Fin q) := b.Wstar ∪ b.Wtop ∪ s1.W1
    let B_np_d := (Finset.univ : Finset (Fin 64)).filter fun b2 => b2 ∉ parentBlks s1.b1 ∧ b2.val / 8 ≠ b.cTop.val % 8
    let B_np_s := (Finset.univ : Finset (Fin 64)).filter fun b2 => b2 ∉ parentBlks s1.b1 ∧ b2.val / 8 = b.cTop.val % 8
    let B_p_d  := (Finset.univ : Finset (Fin 64)).filter fun b2 => b2 ∈ parentBlks s1.b1 ∧ b2.val / 8 ≠ b.cTop.val % 8
    let B_p_s  := (Finset.univ : Finset (Fin 64)).filter fun b2 => b2 ∈ parentBlks s1.b1 ∧ b2.val / 8 = b.cTop.val % 8
    (((B_np_d.toList.flatMap fun b2 =>
      (Finset.powersetCard 6 (Finset.univ : Finset (Fin 8))).toList.attach.flatMap fun ⟨L6, hLM⟩ =>
        have hL6 : L6.card = 6 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hLM)).2
        let eL : Fin 6 ↪ Fin 8 := finsetEmbCastB L6 hL6
        (Finset.univ : Finset (Fin 6 ↪ ↥(Finset.univ \ exclAll : Finset (Fin q)))).toList.map fun w =>
          mkWEB2 s1 r2 (by dsimp [r2]; omega) (by dsimp [r2]; omega) (fun h => by have := congrArg Fin.val h; dsimp [r2] at this; omega)
            (by dsimp [r2]; omega) b2 eL (w.trans (Function.Embedding.subtype _)) (hcrossB2_All s1 r2 w)
            ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _)) (Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)) ++
    (B_np_s.toList.flatMap fun b2 =>
      (Finset.powersetCard 5 (Finset.univ : Finset (Fin 8))).toList.attach.flatMap fun ⟨L5, hLM⟩ =>
        have hL5 : L5.card = 5 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hLM)).2
        let eL : Fin 5 ↪ Fin 8 := finsetEmbCastB L5 hL5
        (Finset.univ : Finset (Fin 5 ↪ ↥(Finset.univ \ exclAll : Finset (Fin q)))).toList.map fun w =>
          mkWEB2 s1 r2 (by dsimp [r2]; omega) (by dsimp [r2]; omega) (fun h => by have := congrArg Fin.val h; dsimp [r2] at this; omega)
            (by dsimp [r2]; omega) b2 eL (w.trans (Function.Embedding.subtype _)) (hcrossB2_All s1 r2 w)
            ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _)) (Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _))) ++
    (B_p_d.toList.flatMap fun b2 =>
      (Finset.powersetCard 5 L7).toList.attach.flatMap fun ⟨L5, hLM⟩ =>
        have hL5 : L5.card = 5 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hLM)).2
        let eL : Fin 5 ↪ Fin 8 := finsetEmbCastB L5 hL5
        (Finset.univ : Finset (Fin 5 ↪ ↥(Finset.univ \ exclAll : Finset (Fin q)))).toList.map fun w =>
          mkWEB2 s1 r2 (by dsimp [r2]; omega) (by dsimp [r2]; omega) (fun h => by have := congrArg Fin.val h; dsimp [r2] at this; omega)
            (by dsimp [r2]; omega) b2 eL (w.trans (Function.Embedding.subtype _)) (hcrossB2_All s1 r2 w)
            ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _)) (Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _))) ++
    (B_p_s.toList.flatMap fun b2 =>
      let Thit := (b.starHitsLeaf ⟨b2.val / 8, by omega⟩ ∪ b.topHitsLeaf ⟨b2.val % 8, Nat.mod_lt _ (by decide)⟩) \ s1.W1
      addRowWithStarTopE1 s1 r2 (by dsimp [r2]; omega) (by dsimp [r2]; omega) (fun h => by have := congrArg Fin.val h; dsimp [r2] at this; omega)
        (by dsimp [r2]; omega) b2 L7 hL7 exclAll Thit
        (Finset.sdiff_subset.trans ((Finset.union_subset_union (b.starHitsLeaf_sub _) (b.topHitsLeaf_sub _)).trans Finset.subset_union_left))
        (hcrossB2_All s1 r2) (fun i hi => hP2_disjB2 s1 r2 rfl i (Finset.mem_sdiff.mp hi).2))
  else []

private noncomputable def extendB2Br8 {q : Nat} (s1 : SR2B1 q) : List (WeightedExtra q) :=
  if hcond : s1.r1.val = s1.base.rStar.val + 4 then
    let b := s1.base
    let r2 : Fin R_MID := ⟨s1.base.rStar.val + 2, by have := s1.r1.isLt; unfold R_MID at *; omega⟩
    let L7 : Finset (Fin 8) := Finset.univ.erase ⟨s1.b1.val / 8, by omega⟩
    have hL7 : L7.card = 7 := by simp [L7]
    let exclAll : Finset (Fin q) := b.Wstar ∪ b.Wtop ∪ s1.W1
    let blksDiff := (Finset.univ : Finset (Fin 64)).filter fun b2 => b2.val / 8 ≠ b.cTop.val % 8
    let blksSame := (Finset.univ : Finset (Fin 64)).filter fun b2 => b2.val / 8 = b.cTop.val % 8
    (blksDiff.toList.flatMap fun b2 =>
      (Finset.powersetCard 5 L7).toList.attach.flatMap fun ⟨L5, hLM⟩ =>
        have hL5 : L5.card = 5 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hLM)).2
        let eL : Fin 5 ↪ Fin 8 := finsetEmbCastB L5 hL5
        (Finset.univ : Finset (Fin 5 ↪ ↥(Finset.univ \ exclAll : Finset (Fin q)))).toList.map fun w =>
          mkWEB2 s1 r2 (by dsimp [r2]; omega) (by dsimp [r2]; omega) (fun h => by have := congrArg Fin.val h; dsimp [r2] at this; omega)
            (by dsimp [r2]; omega) b2 eL (w.trans (Function.Embedding.subtype _)) (hcrossB2_All s1 r2 w)
            ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _)) (Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)) ++
    (blksSame.toList.flatMap fun b2 =>
      let Thit := (b.starHitsLeaf ⟨b2.val / 8, by omega⟩ ∪ b.topHitsLeaf ⟨b2.val % 8, Nat.mod_lt _ (by decide)⟩) \ s1.W1
      addRowWithStarTopE1 s1 r2 (by dsimp [r2]; omega) (by dsimp [r2]; omega) (fun h => by have := congrArg Fin.val h; dsimp [r2] at this; omega)
        (by dsimp [r2]; omega) b2 L7 hL7 exclAll Thit
        (Finset.sdiff_subset.trans ((Finset.union_subset_union (b.starHitsLeaf_sub _) (b.topHitsLeaf_sub _)).trans Finset.subset_union_left))
        (hcrossB2_All s1 r2) (fun i hi => hP2_disjB2 s1 r2 rfl i (Finset.mem_sdiff.mp hi).2))
  else []

private noncomputable def extendB2Br9 {q : Nat} (s1 : SR2B1 q) : List (WeightedExtra q) :=
  if hcond : s1.base.rStar.val + 6 ≤ s1.r1.val then
    let r2 : Fin R_MID := ⟨s1.base.rStar.val + 3, by have := s1.r1.isLt; unfold R_MID at *; omega⟩
    (Finset.univ : Finset (Fin 64)).toList.flatMap fun b2 =>
      (Finset.powersetCard 7 (Finset.univ : Finset (Fin 8))).toList.attach.flatMap fun ⟨L7, hLM⟩ =>
        have hL7 : L7.card = 7 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hLM)).2
        let eL : Fin 7 ↪ Fin 8 := finsetEmbCastB L7 hL7
        (Finset.univ : Finset (Fin 7 ↪ ↥(Finset.univ \ s1.base.Wtop : Finset (Fin q)))).toList.map fun w =>
          mkWEB2 s1 r2 (by dsimp [r2]; omega) (by dsimp [r2]; omega) (fun h => by have := congrArg Fin.val h; dsimp [r2] at this; omega)
            (by dsimp [r2]; omega) b2 eL (w.trans (Function.Embedding.subtype _))
            (fun a j => by
              rcases s1.hrow_mem a with ⟨hrS, _⟩ | ⟨hrT, _⟩ | ⟨hr1, _⟩
              · right; left; rw [hrS]
              · left; intro heq; simp only [Function.Embedding.trans_apply, Function.Embedding.subtype_apply] at heq
                exact (Finset.mem_sdiff.mp (w j).2).2 (heq ▸ s1.hWtop_bars a hrT)
              · right; right; rw [hr1]; dsimp [r2]; omega)
            ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _)) (Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)
  else []

private noncomputable def extendB2Br10 {q : Nat} (s1 : SR2B1 q) : List (WeightedExtra q) :=
  if hcond : s1.r1.val = s1.base.rStar.val + 4 then
    let b := s1.base
    let r2 : Fin R_MID := ⟨s1.base.rStar.val + 3, by have := s1.r1.isLt; unfold R_MID at *; omega⟩
    let exclT1 : Finset (Fin q) := b.Wtop ∪ s1.W1
    ((Finset.univ \ parentBlks s1.b1).toList.flatMap fun b2 =>
      (Finset.powersetCard 7 (Finset.univ : Finset (Fin 8))).toList.attach.flatMap fun ⟨L7, hLM⟩ =>
        have hL7 : L7.card = 7 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hLM)).2
        let eL : Fin 7 ↪ Fin 8 := finsetEmbCastB L7 hL7
        (Finset.univ : Finset (Fin 7 ↪ ↥(Finset.univ \ exclT1 : Finset (Fin q)))).toList.map fun w =>
          mkWEB2 s1 r2 (by dsimp [r2]; omega) (by dsimp [r2]; omega) (fun h => by have := congrArg Fin.val h; dsimp [r2] at this; omega)
            (by dsimp [r2]; omega) b2 eL (w.trans (Function.Embedding.subtype _)) (hcrossB2_T1 s1 r2 (by dsimp [r2]; omega) w)
            ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _)) (Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)) ++
    ((parentBlks s1.b1).toList.flatMap fun b2 =>
      let L7 : Finset (Fin 8) := Finset.univ.erase ⟨s1.b1.val % 8, Nat.mod_lt _ (by decide)⟩
      let Thit := b.topHitsLeaf ⟨b2.val / 8, by omega⟩ \ s1.W1
      addRowWithTopE2 s1 r2 (by dsimp [r2]; omega) (by dsimp [r2]; omega) (fun h => by have := congrArg Fin.val h; dsimp [r2] at this; omega)
        (by dsimp [r2]; omega) b2 L7 (by simp [L7]) exclT1 Thit
        (Finset.sdiff_subset.trans ((b.topHitsLeaf_sub _).trans Finset.subset_union_left))
        (hcrossB2_T1 s1 r2 (by dsimp [r2]; omega)) (fun i hi => hP3_disjB2 s1 r2 rfl i (Finset.mem_sdiff.mp hi).2))
  else []

private noncomputable def extendB2Br11 {q : Nat} (s1 : SR2B1 q) : List (WeightedExtra q) :=
  if hcond : s1.r1.val = s1.base.rStar.val + 5 then
    let b := s1.base
    let r2 : Fin R_MID := ⟨s1.base.rStar.val + 3, by have := s1.r1.isLt; unfold R_MID at *; omega⟩
    let exclT1 : Finset (Fin q) := b.Wtop ∪ s1.W1
    (Finset.univ : Finset (Fin 64)).toList.flatMap fun b2 =>
      let L7 : Finset (Fin 8) := Finset.univ.erase ⟨s1.b1.val / 8, by omega⟩
      let Thit := b.topHitsLeaf ⟨b2.val / 8, by omega⟩ \ s1.W1
      addRowWithTopE2 s1 r2 (by dsimp [r2]; omega) (by dsimp [r2]; omega) (fun h => by have := congrArg Fin.val h; dsimp [r2] at this; omega)
        (by dsimp [r2]; omega) b2 L7 (by simp [L7]) exclT1 Thit
        (Finset.sdiff_subset.trans ((b.topHitsLeaf_sub _).trans Finset.subset_union_left))
        (hcrossB2_T1 s1 r2 (by dsimp [r2]; omega)) (fun i hi => hP3_disjB2 s1 r2 rfl i (Finset.mem_sdiff.mp hi).2)
  else []

/-- Complete 2nd-step Case-B extension `extendB2 s1` (`≤ s1.wt * fExtB_q q` pointwise!). -/
noncomputable def extendB2 {q : Nat} (s1 : SR2B1 q) : List (WeightedExtra q) :=
  (((((((((extendB2Br1 s1 ++ extendB2Br2 s1) ++ extendB2Br3 s1) ++ extendB2Br4 s1) ++ extendB2Br5 s1) ++
    extendB2Br6 s1) ++ extendB2Br7 s1) ++ extendB2Br8 s1) ++ extendB2Br9 s1) ++ extendB2Br10 s1) ++ extendB2Br11 s1

private theorem hcard_emb_sdiffB {q : Nat} (W : Finset (Fin q)) (m : Nat) :
    (Finset.univ : Finset (Fin m ↪ ↥(Finset.univ \ W : Finset (Fin q)))).card =
    ∏ i ∈ Finset.range m, (q - W.card - i) := by
  rw [Finset.card_univ, card_embedding_fin_any, Fintype.card_coe,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]

private theorem hfall_sdiffB {q : Nat} (hq : q ≤ 84) {W : Finset (Fin q)} {c m : Nat}
    (hc : c ≤ W.card) (hm : 1 ≤ m) (hqc : c ≤ q) :
    ((∏ i ∈ Finset.range m, (q - W.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ m)⁻¹ ≤ exactFallPow (q - c) m 9 := by
  have hmono : (∏ i ∈ Finset.range m, (q - W.card - i)) ≤ ∏ i ∈ Finset.range m, (q - c - i) :=
    Finset.prod_le_prod' fun i _ => by omega
  calc ((∏ i ∈ Finset.range m, (q - W.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ m)⁻¹
      ≤ ((∏ i ∈ Finset.range m, (q - c - i) : Nat) : ℚ) * ((512 : ℚ) ^ m)⁻¹ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hmono) (by positivity)
    _ = (∏ i ∈ Finset.range m, ((q - c - i : Nat) : ℚ)) * ((512 : ℚ) ^ m)⁻¹ := by push_cast; rfl
    _ ≤ exactFallPow (q - c) m 9 := fallPow_mul_inv_le_exactFallPow hm (by omega)

private theorem hsum_le_blkB (L : List (Fin 64)) (f : Fin 64 → ℚ) (c : ℚ)
    (hf : ∀ x ∈ L, f x ≤ c) : (L.map f).sum ≤ (L.length : ℚ) * c := by
  induction L with
  | nil => simp
  | cons x tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [add_comm ((tl.length : ℚ) * c) c]
    exact add_le_add (hf x (List.mem_cons_self ..)) (ih fun y hy => hf y (List.mem_cons_of_mem _ hy))

private theorem sum_extendB2Br1_wt_le {q : Nat} (hq : q ≤ 84) (s1 : SR2B1 q) :
    ((extendB2Br1 s1).map WeightedExtra.wt).sum ≤
      s1.wt * ((((rowsPos.filter fun r2 : Fin R_MID =>
        (r2.val + 3 ≤ s1.base.rStar.val ∨ s1.base.rStar.val + 4 ≤ r2.val) ∧ r2.val + 3 ≤ s1.r1.val).card * 64 : Nat) : ℚ) *
        exactFallPow q 8 9) := by
  unfold extendB2Br1
  simp only [List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
  rw [list_map_const_sum _ _ _ (fun _ _ => by
    rw [list_map_const_sum _ _ _ (fun _ _ => by
      rw [list_map_const_sum _ (s1.wt * ((512 : ℚ) ^ 8)⁻¹) _ (fun _ _ => mkWEB2_wt_empty ..),
          Finset.length_toList, Finset.card_univ, card_embedding_fin_any, Fintype.card_fin]),
      Finset.length_toList, Finset.card_univ, Fintype.card_fin]),
    List.length_attach, Finset.length_toList]
  have hfp := fallPow_mul_inv_le_exactFallPow (q := q) (k := 8) (by decide) (by omega)
  calc _ = s1.wt * ((((rowsPos.filter fun r2 : Fin R_MID =>
            (r2.val + 3 ≤ s1.base.rStar.val ∨ s1.base.rStar.val + 4 ≤ r2.val) ∧ r2.val + 3 ≤ s1.r1.val).card * 64 : Nat) : ℚ) *
            ((∏ i ∈ Finset.range 8, ((q - i : Nat) : ℚ)) * ((512 : ℚ) ^ 8)⁻¹)) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by positivity)) s1.wt_nonneg

private theorem sum_extendB2Br2_wt_le {q : Nat} (hq : q ≤ 84) (s1 : SR2B1 q) :
    ((extendB2Br2 s1).map WeightedExtra.wt).sum ≤
      s1.wt * (if 2 ≤ s1.r1.val ∧ (s1.r1.val - 1 + 3 ≤ s1.base.rStar.val ∨ s1.base.rStar.val + 4 ≤ s1.r1.val - 1) then
        (64 : ℚ) * exactFallPow q 8 9 + (8 : ℚ) * exactFallPow (q - (if s1.base.rStar.val + 6 ≤ s1.r1.val then 8 else 5)) 7 9
      else 0) := by
  have hq21 := (sr2Base_card_union_ge21 s1.base s1.hbase_B).2
  unfold extendB2Br2
  by_cases hc : 2 ≤ s1.r1.val ∧ (s1.r1.val - 1 + 3 ≤ s1.base.rStar.val ∨ s1.base.rStar.val + 4 ≤ s1.r1.val - 1)
  · simp only [dif_pos hc, if_pos hc, List.map_append, List.sum_append, List.map_flatMap, list_sum_flatMap,
      List.map_map, Function.comp_def, mul_add]
    refine add_le_add ?_ ?_
    · rw [list_map_const_sum _ _ _ (fun _ _ => by
        rw [list_map_const_sum _ (s1.wt * ((512 : ℚ) ^ 8)⁻¹) _ (fun _ _ => mkWEB2_wt_empty ..),
            Finset.length_toList, hcard_emb_sdiffB]),
        Finset.length_toList, card_nonParentBlks]
      have hfp : ((∏ i ∈ Finset.range 8, (q - s1.W1.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 8)⁻¹ ≤ exactFallPow q 8 9 := by
        simpa using hfall_sdiffB hq (W := s1.W1) (c := 0) (m := 8) (Nat.zero_le _) (by decide) (Nat.zero_le _)
      have hnn := exactFallPow_nonneg q 8 9
      calc (56 : ℚ) * (((∏ i ∈ Finset.range 8, (q - s1.W1.card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 8)⁻¹))
          = s1.wt * (56 * (((∏ i ∈ Finset.range 8, (q - s1.W1.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 8)⁻¹)) := by ring
        _ ≤ s1.wt * ((64 : ℚ) * exactFallPow q 8 9) := mul_le_mul_of_nonneg_left (by linarith) s1.wt_nonneg
    · rw [list_map_const_sum _ _ _ (fun _ _ => by
        rw [list_map_const_sum _ (s1.wt * ((512 : ℚ) ^ 7)⁻¹) _ (fun _ _ => mkWEB2_wt_empty ..),
            Finset.length_toList, hcard_emb_sdiffB]),
        Finset.length_toList, card_parentBlks]
      have hW1c : (if s1.base.rStar.val + 6 ≤ s1.r1.val then 8 else 5) ≤ s1.W1.card := by
        by_cases h6 : s1.base.rStar.val + 6 ≤ s1.r1.val
        · rw [if_pos h6]; exact le_of_eq (s1.hW1_far8 (Or.inr (by omega))).symm
        · rw [if_neg h6]; exact s1.hW1_ge
      have hfp := hfall_sdiffB hq (W := s1.W1) (c := if s1.base.rStar.val + 6 ≤ s1.r1.val then 8 else 5) (m := 7) hW1c (by decide) (by split_ifs <;> omega)
      calc (8 : ℚ) * (((∏ i ∈ Finset.range 7, (q - s1.W1.card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 7)⁻¹))
          = s1.wt * (8 * (((∏ i ∈ Finset.range 7, (q - s1.W1.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 7)⁻¹)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by norm_num)) s1.wt_nonneg
  · simp [dif_neg hc, if_neg hc]

private theorem sum_extendB2Br3_wt_le {q : Nat} (hq : q ≤ 84) (s1 : SR2B1 q) :
    ((extendB2Br3 s1).map WeightedExtra.wt).sum ≤
      s1.wt * (if 3 ≤ s1.r1.val ∧ (s1.r1.val - 2 + 3 ≤ s1.base.rStar.val ∨ s1.base.rStar.val + 4 ≤ s1.r1.val - 2) then
        (64 : ℚ) * exactFallPow (q - (if s1.base.rStar.val + 6 ≤ s1.r1.val then 8 else 5)) 7 9 else 0) := by
  have hq21 := (sr2Base_card_union_ge21 s1.base s1.hbase_B).2
  unfold extendB2Br3
  by_cases hc : 3 ≤ s1.r1.val ∧ (s1.r1.val - 2 + 3 ≤ s1.base.rStar.val ∨ s1.base.rStar.val + 4 ≤ s1.r1.val - 2)
  · simp only [dif_pos hc, if_pos hc, List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
    rw [list_map_const_sum _ _ _ (fun _ _ => by
      rw [list_map_const_sum _ (s1.wt * ((512 : ℚ) ^ 7)⁻¹) _ (fun _ _ => mkWEB2_wt_empty ..),
          Finset.length_toList, hcard_emb_sdiffB]),
      Finset.length_toList, Finset.card_univ, Fintype.card_fin]
    have hW1c : (if s1.base.rStar.val + 6 ≤ s1.r1.val then 8 else 5) ≤ s1.W1.card := by
      by_cases h6 : s1.base.rStar.val + 6 ≤ s1.r1.val
      · rw [if_pos h6]; exact le_of_eq (s1.hW1_far8 (Or.inr (by omega))).symm
      · rw [if_neg h6]; exact s1.hW1_ge
    have hfp := hfall_sdiffB hq (W := s1.W1) (c := if s1.base.rStar.val + 6 ≤ s1.r1.val then 8 else 5) (m := 7) hW1c (by decide) (by split_ifs <;> omega)
    calc (64 : ℚ) * (((∏ i ∈ Finset.range 7, (q - s1.W1.card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 7)⁻¹))
        = s1.wt * (64 * (((∏ i ∈ Finset.range 7, (q - s1.W1.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 7)⁻¹)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by norm_num)) s1.wt_nonneg
  · simp [dif_neg hc, if_neg hc]

private theorem sum_extendB2Br4_wt_le {q : Nat} (hq : q ≤ 84) (s1 : SR2B1 q) :
    ((extendB2Br4 s1).map WeightedExtra.wt).sum ≤
      s1.wt * ((64 : ℚ) * exactFallPow (q - 14) 6 9 +
        if s1.r1.val < s1.base.rStar.val then (64 : ℚ) * exactFallPow (q - 19) 5 9 else 0) := by
  have hq21 := (sr2Base_card_union_ge21 s1.base s1.hbase_B).2
  have h14 := (s1.base.hWstar_card.2 s1.hbase_B).1
  have hnn14 := exactFallPow_nonneg (q - 14) 6 9
  have hnn19 := exactFallPow_nonneg (q - 19) 5 9
  unfold extendB2Br4
  by_cases hc : 3 ≤ s1.base.rStar.val ∧ s1.base.rStar.val - 2 < s1.r1.val
  · simp only [dif_pos hc]
    by_cases hfar1 : (⟨s1.base.rStar.val - 2, by have := s1.base.rStar.isLt; unfold R_MID at *; omega⟩ : Fin R_MID).val + 3 ≤ s1.r1.val
    · simp only [dif_pos hfar1, List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
      rw [list_map_const_sum _ _ _ (fun _ _ => by
        rw [list_map_const_sum _ (s1.wt * ((512 : ℚ) ^ 6)⁻¹) _ (fun _ _ => mkWEB2_wt_empty ..),
            Finset.length_toList, hcard_emb_sdiffB]),
        Finset.length_toList, Finset.card_univ, Fintype.card_fin]
      have hfp := hfall_sdiffB hq (W := s1.base.Wstar) (c := 14) (m := 6) h14 (by decide) (by omega)
      have hterm : (64 : ℚ) * (((∏ i ∈ Finset.range 6, (q - s1.base.Wstar.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 6)⁻¹) ≤
          (64 : ℚ) * exactFallPow (q - 14) 6 9 := mul_le_mul_of_nonneg_left hfp (by norm_num)
      calc (64 : ℚ) * (((∏ i ∈ Finset.range 6, (q - s1.base.Wstar.card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 6)⁻¹))
          = s1.wt * (64 * (((∏ i ∈ Finset.range 6, (q - s1.base.Wstar.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 6)⁻¹)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by split_ifs <;> linarith) s1.wt_nonneg
    · simp only [dif_neg hfar1, List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
      have hltS : s1.r1.val < s1.base.rStar.val := by
        have hne : s1.r1.val ≠ s1.base.rStar.val := fun h => s1.hr1_ne (Fin.ext h); dsimp at hfar1; omega
      have hm1 : s1.r1.val + 1 = s1.base.rStar.val := by dsimp at hfar1; omega
      rw [if_pos hltS]
      have h19 : 19 ≤ (s1.base.Wstar ∪ s1.W1).card := by
        rw [Finset.card_union_of_disjoint (s1.hW1_disj_m1 hm1).symm]; have := s1.hW1_ge; omega
      rw [list_map_const_sum _ _ _ (fun _ _ => by
        rw [list_map_const_sum _ (s1.wt * ((512 : ℚ) ^ 5)⁻¹) _ (fun _ _ => mkWEB2_wt_empty ..),
            Finset.length_toList, hcard_emb_sdiffB]),
        Finset.length_toList, Finset.card_univ, Fintype.card_fin]
      have hfp := hfall_sdiffB hq (W := s1.base.Wstar ∪ s1.W1) (c := 19) (m := 5) h19 (by decide) (by omega)
      have hterm : (64 : ℚ) * (((∏ i ∈ Finset.range 5, (q - (s1.base.Wstar ∪ s1.W1).card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 5)⁻¹) ≤
          (64 : ℚ) * exactFallPow (q - 19) 5 9 := mul_le_mul_of_nonneg_left hfp (by norm_num)
      calc (64 : ℚ) * (((∏ i ∈ Finset.range 5, (q - (s1.base.Wstar ∪ s1.W1).card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 5)⁻¹))
          = s1.wt * (64 * (((∏ i ∈ Finset.range 5, (q - (s1.base.Wstar ∪ s1.W1).card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 5)⁻¹)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) s1.wt_nonneg
  · simp only [dif_neg hc, List.map_nil, List.sum_nil]
    exact mul_nonneg s1.wt_nonneg (by split_ifs <;> positivity)

private theorem sum_extendB2Br5_wt_le {q : Nat} (hq : q ≤ 84) (s1 : SR2B1 q) :
    ((extendB2Br5 s1).map WeightedExtra.wt).sum ≤
      s1.wt * (if s1.base.rStar.val < s1.r1.val then (64 : ℚ) * exactFallPow (q - 21) 5 9 else 0) := by
  have ⟨h21, hq21⟩ := sr2Base_card_union_ge21 s1.base s1.hbase_B
  unfold extendB2Br5
  by_cases hc : 2 ≤ s1.base.rStar.val ∧ s1.base.rStar.val - 1 < s1.r1.val
  · have hgt : s1.base.rStar.val < s1.r1.val := by
      have hne : s1.r1.val ≠ s1.base.rStar.val := fun h => s1.hr1_ne (Fin.ext h); omega
    simp only [dif_pos hc, if_pos hgt, List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
    rw [list_map_const_sum _ _ _ (fun _ _ => by
      rw [list_map_const_sum _ (s1.wt * ((512 : ℚ) ^ 5)⁻¹) _ (fun _ _ => mkWEB2_wt_empty ..),
          Finset.length_toList, hcard_emb_sdiffB]),
      Finset.length_toList, Finset.card_univ, Fintype.card_fin]
    have hfp := hfall_sdiffB hq (W := s1.base.Wstar ∪ s1.base.Wtop) (c := 21) (m := 5) h21 (by decide) hq21
    calc (64 : ℚ) * (((∏ i ∈ Finset.range 5, (q - (s1.base.Wstar ∪ s1.base.Wtop).card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 5)⁻¹))
        = s1.wt * (64 * (((∏ i ∈ Finset.range 5, (q - (s1.base.Wstar ∪ s1.base.Wtop).card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 5)⁻¹)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by norm_num)) s1.wt_nonneg
  · simp only [dif_neg hc, List.map_nil, List.sum_nil]
    have hnn := exactFallPow_nonneg (q - 21) 5 9
    exact mul_nonneg s1.wt_nonneg (by split_ifs <;> positivity)

private theorem sum_extendB2Br6_wt_le {q : Nat} (hq : q ≤ 84) (s1 : SR2B1 q) :
    ((extendB2Br6 s1).map WeightedExtra.wt).sum ≤
      s1.wt * (if s1.base.rStar.val + 5 ≤ s1.r1.val then
        ((56 * 28 : Nat) : ℚ) * exactFallPow (q - 21) 6 9 + ((8 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 else 0) := by
  have ⟨h21, hq21⟩ := sr2Base_card_union_ge21 s1.base s1.hbase_B
  have hL6c : (Finset.powersetCard 6 (Finset.univ : Finset (Fin 8))).card = 28 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  have hL5c : (Finset.powersetCard 5 (Finset.univ : Finset (Fin 8))).card = 56 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  have hblksDiff : ((Finset.univ : Finset (Fin 64)).filter fun b2 => b2.val / 8 ≠ s1.base.cTop.val % 8).card = 56 :=
    card_blksDiff_mod ⟨s1.base.cTop.val % 8, Nat.mod_lt _ (by decide)⟩
  have hblksSame : ((Finset.univ : Finset (Fin 64)).filter fun b2 => b2.val / 8 = s1.base.cTop.val % 8).card = 8 :=
    card_blksSame_mod ⟨s1.base.cTop.val % 8, Nat.mod_lt _ (by decide)⟩
  unfold extendB2Br6
  by_cases hc : s1.base.rStar.val + 5 ≤ s1.r1.val
  · simp only [dif_pos hc, if_pos hc, List.map_append, List.sum_append, List.map_flatMap, list_sum_flatMap,
      List.map_map, Function.comp_def, mul_add]
    refine add_le_add ?_ ?_
    · rw [list_map_const_sum _ _ _ (fun _ _ => by
        rw [list_map_const_sum _ _ _ (fun _ _ => by
          rw [list_map_const_sum _ (s1.wt * ((512 : ℚ) ^ 6)⁻¹) _ (fun _ _ => mkWEB2_wt_empty ..),
              Finset.length_toList, hcard_emb_sdiffB]),
          List.length_attach, Finset.length_toList, hL6c]),
        Finset.length_toList, hblksDiff]
      have hfp := hfall_sdiffB hq (W := s1.base.Wstar ∪ s1.base.Wtop) (c := 21) (m := 6) h21 (by decide) hq21
      calc (56 : ℚ) * (28 * (((∏ i ∈ Finset.range 6, (q - (s1.base.Wstar ∪ s1.base.Wtop).card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 6)⁻¹)))
          = s1.wt * (((56 * 28 : Nat) : ℚ) * (((∏ i ∈ Finset.range 6, (q - (s1.base.Wstar ∪ s1.base.Wtop).card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 6)⁻¹)) := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by positivity)) s1.wt_nonneg
    · rw [list_map_const_sum _ _ _ (fun _ _ => by
        rw [list_map_const_sum _ _ _ (fun _ _ => by
          rw [list_map_const_sum _ (s1.wt * ((512 : ℚ) ^ 5)⁻¹) _ (fun _ _ => mkWEB2_wt_empty ..),
              Finset.length_toList, hcard_emb_sdiffB]),
          List.length_attach, Finset.length_toList, hL5c]),
        Finset.length_toList, hblksSame]
      have hfp := hfall_sdiffB hq (W := s1.base.Wstar ∪ s1.base.Wtop) (c := 21) (m := 5) h21 (by decide) hq21
      calc (8 : ℚ) * (56 * (((∏ i ∈ Finset.range 5, (q - (s1.base.Wstar ∪ s1.base.Wtop).card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 5)⁻¹)))
          = s1.wt * (((8 * 56 : Nat) : ℚ) * (((∏ i ∈ Finset.range 5, (q - (s1.base.Wstar ∪ s1.base.Wtop).card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 5)⁻¹)) := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by positivity)) s1.wt_nonneg
  · simp [dif_neg hc, if_neg hc]

private theorem sum_extendB2Br7_wt_le {q : Nat} (hq : q ≤ 84) (s1 : SR2B1 q) :
    ((extendB2Br7 s1).map WeightedExtra.wt).sum ≤
      s1.wt * (if s1.r1.val = s1.base.rStar.val + 3 then
        ((49 * 28 : Nat) : ℚ) * exactFallPow (q - 21) 6 9 +
        ((7 * 56 + 7 * 21 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 + starTop1_q q else 0) := by
  have ⟨h21, hq21⟩ := sr2Base_card_union_ge21 s1.base s1.hbase_B
  have h21_all : 21 ≤ (s1.base.Wstar ∪ s1.base.Wtop ∪ s1.W1).card := h21.trans (Finset.card_le_card Finset.subset_union_left)
  have hL6c : (Finset.powersetCard 6 (Finset.univ : Finset (Fin 8))).card = 28 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  have hL5c : (Finset.powersetCard 5 (Finset.univ : Finset (Fin 8))).card = 56 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  have hL5_7c : ∀ a : Fin 8, (Finset.powersetCard 5 ((Finset.univ : Finset (Fin 8)).erase a)).card = 21 := fun a => by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; decide
  unfold extendB2Br7
  by_cases hc : s1.r1.val = s1.base.rStar.val + 3
  · simp only [dif_pos hc, if_pos hc, List.map_append, List.sum_append, List.map_flatMap, list_sum_flatMap,
      List.map_map, Function.comp_def]
    have hfp5 := hfall_sdiffB hq (W := s1.base.Wstar ∪ s1.base.Wtop ∪ s1.W1) (c := 21) (m := 5) h21_all (by decide) hq21
    rw [show s1.wt * (((49 * 28 : Nat) : ℚ) * exactFallPow (q - 21) 6 9 +
          ((7 * 56 + 7 * 21 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 + starTop1_q q) =
        s1.wt * (((49 * 28 : Nat) : ℚ) * exactFallPow (q - 21) 6 9) +
        s1.wt * (((7 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9) +
        s1.wt * (((7 * 21 : Nat) : ℚ) * exactFallPow (q - 21) 5 9) +
        s1.wt * starTop1_q q by push_cast; ring]
    refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
    · rw [list_map_const_sum _ _ _ (fun _ _ => by
        rw [list_map_const_sum _ _ _ (fun _ _ => by
          rw [list_map_const_sum _ (s1.wt * ((512 : ℚ) ^ 6)⁻¹) _ (fun _ _ => mkWEB2_wt_empty ..),
              Finset.length_toList, hcard_emb_sdiffB]),
          List.length_attach, Finset.length_toList, hL6c]),
        Finset.length_toList, card_B_np_d]
      have hfp := hfall_sdiffB hq (W := s1.base.Wstar ∪ s1.base.Wtop ∪ s1.W1) (c := 21) (m := 6) h21_all (by decide) hq21
      calc (49 : ℚ) * (28 * (((∏ i ∈ Finset.range 6, (q - (s1.base.Wstar ∪ s1.base.Wtop ∪ s1.W1).card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 6)⁻¹)))
          = s1.wt * (((49 * 28 : Nat) : ℚ) * (((∏ i ∈ Finset.range 6, (q - (s1.base.Wstar ∪ s1.base.Wtop ∪ s1.W1).card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 6)⁻¹)) := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by positivity)) s1.wt_nonneg
    · rw [list_map_const_sum _ _ _ (fun _ _ => by
        rw [list_map_const_sum _ _ _ (fun _ _ => by
          rw [list_map_const_sum _ (s1.wt * ((512 : ℚ) ^ 5)⁻¹) _ (fun _ _ => mkWEB2_wt_empty ..),
              Finset.length_toList, hcard_emb_sdiffB]),
          List.length_attach, Finset.length_toList, hL5c]),
        Finset.length_toList, card_B_np_s]
      calc (7 : ℚ) * (56 * (((∏ i ∈ Finset.range 5, (q - (s1.base.Wstar ∪ s1.base.Wtop ∪ s1.W1).card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 5)⁻¹)))
          = s1.wt * (((7 * 56 : Nat) : ℚ) * (((∏ i ∈ Finset.range 5, (q - (s1.base.Wstar ∪ s1.base.Wtop ∪ s1.W1).card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 5)⁻¹)) := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp5 (by positivity)) s1.wt_nonneg
    · rw [list_map_const_sum _ _ _ (fun _ _ => by
        rw [list_map_const_sum _ _ _ (fun _ _ => by
          rw [list_map_const_sum _ (s1.wt * ((512 : ℚ) ^ 5)⁻¹) _ (fun _ _ => mkWEB2_wt_empty ..),
              Finset.length_toList, hcard_emb_sdiffB]),
          List.length_attach, Finset.length_toList, hL5_7c]),
        Finset.length_toList, card_B_p_d]
      calc (7 : ℚ) * (21 * (((∏ i ∈ Finset.range 5, (q - (s1.base.Wstar ∪ s1.base.Wtop ∪ s1.W1).card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 5)⁻¹)))
          = s1.wt * (((7 * 21 : Nat) : ℚ) * (((∏ i ∈ Finset.range 5, (q - (s1.base.Wstar ∪ s1.base.Wtop ∪ s1.W1).card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 5)⁻¹)) := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp5 (by positivity)) s1.wt_nonneg
    · refine le_trans (hsum_le_blkB _ _ (s1.wt * starTop1_q q) fun b2 _ =>
        sum_addRowWithStarTopE1_wt_le hq s1 _ _ _ _ _ b2 _ _ _ _ _ _ _
          ((Finset.card_le_card Finset.sdiff_subset).trans ((Finset.card_union_le _ _).trans
            (by have := s1.base.card_starHitsLeaf_le_two ⟨b2.val / 8, by omega⟩; have := s1.base.card_topHitsLeaf_le_one ⟨b2.val % 8, Nat.mod_lt _ (by decide)⟩; omega)))
          h21_all hq21) ?_
      rw [Finset.length_toList, card_B_p_s]; simp
  · simp [dif_neg hc, if_neg hc]

private theorem sum_extendB2Br8_wt_le {q : Nat} (hq : q ≤ 84) (s1 : SR2B1 q) :
    ((extendB2Br8 s1).map WeightedExtra.wt).sum ≤
      s1.wt * (if s1.r1.val = s1.base.rStar.val + 4 then
        ((56 * 21 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 + (8 : ℚ) * starTop1_q q else 0) := by
  have ⟨h21, hq21⟩ := sr2Base_card_union_ge21 s1.base s1.hbase_B
  have h21_all : 21 ≤ (s1.base.Wstar ∪ s1.base.Wtop ∪ s1.W1).card := h21.trans (Finset.card_le_card Finset.subset_union_left)
  have hL5_7c : ∀ a : Fin 8, (Finset.powersetCard 5 ((Finset.univ : Finset (Fin 8)).erase a)).card = 21 := fun a => by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; decide
  have hblksDiff : ((Finset.univ : Finset (Fin 64)).filter fun b2 => b2.val / 8 ≠ s1.base.cTop.val % 8).card = 56 :=
    card_blksDiff_mod ⟨s1.base.cTop.val % 8, Nat.mod_lt _ (by decide)⟩
  have hblksSame : ((Finset.univ : Finset (Fin 64)).filter fun b2 => b2.val / 8 = s1.base.cTop.val % 8).card = 8 :=
    card_blksSame_mod ⟨s1.base.cTop.val % 8, Nat.mod_lt _ (by decide)⟩
  unfold extendB2Br8
  by_cases hc : s1.r1.val = s1.base.rStar.val + 4
  · simp only [dif_pos hc, if_pos hc, List.map_append, List.sum_append, List.map_flatMap, list_sum_flatMap,
      List.map_map, Function.comp_def]
    rw [mul_add]
    refine add_le_add ?_ ?_
    · rw [list_map_const_sum _ _ _ (fun _ _ => by
        rw [list_map_const_sum _ _ _ (fun _ _ => by
          rw [list_map_const_sum _ (s1.wt * ((512 : ℚ) ^ 5)⁻¹) _ (fun _ _ => mkWEB2_wt_empty ..),
              Finset.length_toList, hcard_emb_sdiffB]),
          List.length_attach, Finset.length_toList, hL5_7c]),
        Finset.length_toList, hblksDiff]
      have hfp := hfall_sdiffB hq (W := s1.base.Wstar ∪ s1.base.Wtop ∪ s1.W1) (c := 21) (m := 5) h21_all (by decide) hq21
      calc (56 : ℚ) * (21 * (((∏ i ∈ Finset.range 5, (q - (s1.base.Wstar ∪ s1.base.Wtop ∪ s1.W1).card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 5)⁻¹)))
          = s1.wt * (((56 * 21 : Nat) : ℚ) * (((∏ i ∈ Finset.range 5, (q - (s1.base.Wstar ∪ s1.base.Wtop ∪ s1.W1).card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 5)⁻¹)) := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by positivity)) s1.wt_nonneg
    · refine (hsum_le_blkB _ _ (s1.wt * starTop1_q q) fun b2 _ =>
        sum_addRowWithStarTopE1_wt_le hq s1 _ _ _ _ _ b2 _ _ _ _ _ _ _
          ((Finset.card_le_card Finset.sdiff_subset).trans ((Finset.card_union_le _ _).trans
            (by have := s1.base.card_starHitsLeaf_le_two ⟨b2.val / 8, by omega⟩; have := s1.base.card_topHitsLeaf_le_one ⟨b2.val % 8, Nat.mod_lt _ (by decide)⟩; omega)))
          h21_all hq21).trans_eq ?_
      rw [Finset.length_toList, hblksSame]; norm_num; ring
  · simp [dif_neg hc, if_neg hc]

private theorem sum_extendB2Br9_wt_le {q : Nat} (hq : q ≤ 84) (s1 : SR2B1 q) :
    ((extendB2Br9 s1).map WeightedExtra.wt).sum ≤
      s1.wt * (if s1.base.rStar.val + 6 ≤ s1.r1.val then ((64 * 8 : Nat) : ℚ) * exactFallPow (q - 7) 7 9 else 0) := by
  have hq21 := (sr2Base_card_union_ge21 s1.base s1.hbase_B).2
  have h7 := s1.base.hWtop_card.2 s1.hbase_B
  have hL7c : (Finset.powersetCard 7 (Finset.univ : Finset (Fin 8))).card = 8 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  unfold extendB2Br9
  by_cases hc : s1.base.rStar.val + 6 ≤ s1.r1.val
  · simp only [dif_pos hc, if_pos hc, List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
    rw [list_map_const_sum _ _ _ (fun _ _ => by
      rw [list_map_const_sum _ _ _ (fun _ _ => by
        rw [list_map_const_sum _ (s1.wt * ((512 : ℚ) ^ 7)⁻¹) _ (fun _ _ => mkWEB2_wt_empty ..),
            Finset.length_toList, hcard_emb_sdiffB]),
        List.length_attach, Finset.length_toList, hL7c]),
      Finset.length_toList, Finset.card_univ, Fintype.card_fin]
    have hfp := hfall_sdiffB hq (W := s1.base.Wtop) (c := 7) (m := 7) (le_of_eq h7.symm) (by decide) (by omega)
    calc (64 : ℚ) * (8 * (((∏ i ∈ Finset.range 7, (q - s1.base.Wtop.card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 7)⁻¹)))
        = s1.wt * (((64 * 8 : Nat) : ℚ) * (((∏ i ∈ Finset.range 7, (q - s1.base.Wtop.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 7)⁻¹)) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by positivity)) s1.wt_nonneg
  · simp [dif_neg hc, if_neg hc]

private theorem sum_extendB2Br10_wt_le {q : Nat} (hq : q ≤ 84) (s1 : SR2B1 q) :
    ((extendB2Br10 s1).map WeightedExtra.wt).sum ≤
      s1.wt * (if s1.r1.val = s1.base.rStar.val + 4 then ((56 * 8 : Nat) : ℚ) * exactFallPow (q - 7) 7 9 + (8 : ℚ) * topE2_q q else 0) := by
  have hq21 := (sr2Base_card_union_ge21 s1.base s1.hbase_B).2
  have h7_T1 : 7 ≤ (s1.base.Wtop ∪ s1.W1).card := (s1.base.hWtop_card.2 s1.hbase_B) ▸ Finset.card_le_card Finset.subset_union_left
  have hL7c : (Finset.powersetCard 7 (Finset.univ : Finset (Fin 8))).card = 8 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  unfold extendB2Br10
  by_cases hc : s1.r1.val = s1.base.rStar.val + 4
  · simp only [dif_pos hc, if_pos hc, List.map_append, List.sum_append, List.map_flatMap, list_sum_flatMap,
      List.map_map, Function.comp_def]
    rw [mul_add]
    refine add_le_add ?_ ?_
    · rw [list_map_const_sum _ _ _ (fun _ _ => by
        rw [list_map_const_sum _ _ _ (fun _ _ => by
          rw [list_map_const_sum _ (s1.wt * ((512 : ℚ) ^ 7)⁻¹) _ (fun _ _ => mkWEB2_wt_empty ..),
              Finset.length_toList, hcard_emb_sdiffB]),
          List.length_attach, Finset.length_toList, hL7c]),
        Finset.length_toList, card_nonParentBlks]
      have hfp := hfall_sdiffB hq (W := s1.base.Wtop ∪ s1.W1) (c := 7) (m := 7) h7_T1 (by decide) (by omega)
      calc (56 : ℚ) * (8 * (((∏ i ∈ Finset.range 7, (q - (s1.base.Wtop ∪ s1.W1).card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 7)⁻¹)))
          = s1.wt * (((56 * 8 : Nat) : ℚ) * (((∏ i ∈ Finset.range 7, (q - (s1.base.Wtop ∪ s1.W1).card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 7)⁻¹)) := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by positivity)) s1.wt_nonneg
    · refine (hsum_le_blkB _ _ (s1.wt * topE2_q q) fun b2 _ =>
        sum_addRowWithTopE2_wt_le hq s1 _ _ _ _ _ b2 _ _ _ _ _ _ _
          ((Finset.card_le_card Finset.sdiff_subset).trans (s1.base.card_topHitsLeaf_le_one _)) h7_T1 (by omega)).trans_eq ?_
      rw [Finset.length_toList, card_parentBlks]; norm_num; ring
  · simp [dif_neg hc, if_neg hc]

private theorem sum_extendB2Br11_wt_le {q : Nat} (hq : q ≤ 84) (s1 : SR2B1 q) :
    ((extendB2Br11 s1).map WeightedExtra.wt).sum ≤
      s1.wt * (if s1.r1.val = s1.base.rStar.val + 5 then (64 : ℚ) * topE2_q q else 0) := by
  have hq21 := (sr2Base_card_union_ge21 s1.base s1.hbase_B).2
  have h7_T1 : 7 ≤ (s1.base.Wtop ∪ s1.W1).card := (s1.base.hWtop_card.2 s1.hbase_B) ▸ Finset.card_le_card Finset.subset_union_left
  unfold extendB2Br11
  by_cases hc : s1.r1.val = s1.base.rStar.val + 5
  · simp only [dif_pos hc, if_pos hc, List.map_flatMap, list_sum_flatMap]
    refine (hsum_le_blkB _ _ (s1.wt * topE2_q q) fun b2 _ =>
      sum_addRowWithTopE2_wt_le hq s1 _ _ _ _ _ b2 _ _ _ _ _ _ _
        ((Finset.card_le_card Finset.sdiff_subset).trans (s1.base.card_topHitsLeaf_le_one _)) h7_T1 (by omega)).trans_eq ?_
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin]; norm_num; ring
  · simp [dif_neg hc, if_neg hc]

theorem sum_extendB2_wt_le {q : Nat} (hq : q ≤ 84) (s1 : SR2B1 q) :
    ((extendB2 s1).map WeightedExtra.wt).sum ≤ s1.wt * fExtB_q q := by
  have hq21 := (sr2Base_card_union_ge21 s1.base s1.hbase_B).2
  let R1 := rowsPos.filter fun r2 : Fin R_MID =>
    (r2.val + 3 ≤ s1.base.rStar.val ∨ s1.base.rStar.val + 4 ≤ r2.val) ∧ r2.val + 3 ≤ s1.r1.val
  let c2 : Prop := 2 ≤ s1.r1.val ∧ (s1.r1.val - 1 + 3 ≤ s1.base.rStar.val ∨ s1.base.rStar.val + 4 ≤ s1.r1.val - 1)
  let c3 : Prop := 3 ≤ s1.r1.val ∧ (s1.r1.val - 2 + 3 ≤ s1.base.rStar.val ∨ s1.base.rStar.val + 4 ≤ s1.r1.val - 2)
  have hR1_cap := card_R1_add_c2_le s1.base.rStar s1.r1 s1.base.hrStar (s1.base.hrTop s1.hbase_B) s1.hr1 s1.hr1_ne s1.hr1_ne1
  have hR1q : (R1.card : ℚ) + (if c2 then (1 : ℚ) else 0) ≤
      if s1.r1.val < s1.base.rStar.val ∨ s1.r1.val = s1.base.rStar.val + 2 then 11 else 9 := by
    have h := hR1_cap; dsimp only [R1, c2]; split_ifs at h ⊢ <;> exact_mod_cast h
  unfold extendB2
  simp only [List.map_append, List.sum_append]
  have hsum_all := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add (add_le_add (add_le_add
      (sum_extendB2Br1_wt_le hq s1) (sum_extendB2Br2_wt_le hq s1))
      (sum_extendB2Br3_wt_le hq s1)) (sum_extendB2Br4_wt_le hq s1))
      (sum_extendB2Br5_wt_le hq s1)) (sum_extendB2Br6_wt_le hq s1))
      (sum_extendB2Br7_wt_le hq s1)) (sum_extendB2Br8_wt_le hq s1))
      (sum_extendB2Br9_wt_le hq s1)) (sum_extendB2Br10_wt_le hq s1))
      (sum_extendB2Br11_wt_le hq s1)
  refine hsum_all.trans ?_
  have hnn8 := exactFallPow_nonneg q 8 9
  have hnn5 := exactFallPow_nonneg (q - 5) 7 9
  have hnn8' := exactFallPow_nonneg (q - 8) 7 9
  have hneS : s1.r1.val ≠ s1.base.rStar.val := fun h => s1.hr1_ne (Fin.ext h)
  have hne1 := s1.hr1_ne1
  have hcase_split : s1.r1.val < s1.base.rStar.val ∨ s1.r1.val = s1.base.rStar.val + 2 ∨
      s1.r1.val = s1.base.rStar.val + 3 ∨ s1.r1.val = s1.base.rStar.val + 4 ∨
      s1.r1.val = s1.base.rStar.val + 5 ∨ s1.base.rStar.val + 6 ≤ s1.r1.val := by omega
  rcases hcase_split with hlt | hp2 | hp3 | hp4 | hp5 | hp6
  · have h1 := b2_c1_le hq hq21
    have hcap11 : (R1.card : ℚ) + (if c2 then (1 : ℚ) else 0) ≤ 11 := by
      simpa only [show s1.r1.val < s1.base.rStar.val ∨ s1.r1.val = s1.base.rStar.val + 2 from Or.inl hlt, ↓reduceIte] using hR1q
    have hmul : ((R1.card : ℚ) + (if c2 then (1 : ℚ) else 0)) * (64 * exactFallPow q 8 9) ≤
        11 * (64 * exactFallPow q 8 9) := mul_le_mul_of_nonneg_right hcap11 (by positivity)
    simp only [hlt, show ¬ (s1.base.rStar.val < s1.r1.val) by omega, show ¬ (s1.base.rStar.val + 5 ≤ s1.r1.val) by omega,
      show ¬ (s1.r1.val = s1.base.rStar.val + 3) by omega, show ¬ (s1.r1.val = s1.base.rStar.val + 4) by omega,
      show ¬ (s1.base.rStar.val + 6 ≤ s1.r1.val) by omega, show ¬ (s1.r1.val = s1.base.rStar.val + 5) by omega,
      ↓reduceIte, mul_zero, add_zero]
    calc _ = s1.wt * (((R1.card * 64 : Nat) : ℚ) * exactFallPow q 8 9 +
            (if c2 then (64 : ℚ) * exactFallPow q 8 9 + (8 : ℚ) * exactFallPow (q - 5) 7 9 else 0) +
            (if c3 then (64 : ℚ) * exactFallPow (q - 5) 7 9 else 0) +
            (64 : ℚ) * exactFallPow (q - 14) 6 9 + (64 : ℚ) * exactFallPow (q - 19) 5 9) := by dsimp only [R1, c2, c3]; ring
      _ ≤ s1.wt * fExtB_q q := mul_le_mul_of_nonneg_left (by split_ifs at hmul ⊢ <;> (push_cast at h1 hmul ⊢; linarith)) s1.wt_nonneg
  · have h1 := b2_c1_le hq hq21
    have h21_19 := fall_21_le_19 hq hq21
    have hnc2 : ¬ (2 ≤ s1.r1.val ∧ (s1.r1.val - 1 + 3 ≤ s1.base.rStar.val ∨ s1.base.rStar.val + 4 ≤ s1.r1.val - 1)) := by omega
    have hnc3 : ¬ (3 ≤ s1.r1.val ∧ (s1.r1.val - 2 + 3 ≤ s1.base.rStar.val ∨ s1.base.rStar.val + 4 ≤ s1.r1.val - 2)) := by omega
    have hcap11 : (R1.card : ℚ) ≤ 11 := by
      simpa only [c2, hnc2, show s1.r1.val < s1.base.rStar.val ∨ s1.r1.val = s1.base.rStar.val + 2 from Or.inr hp2, ↓reduceIte, add_zero] using hR1q
    have hmul : (R1.card : ℚ) * (64 * exactFallPow q 8 9) ≤ 11 * (64 * exactFallPow q 8 9) :=
      mul_le_mul_of_nonneg_right hcap11 (by positivity)
    simp only [hnc2, hnc3, show ¬ (s1.r1.val < s1.base.rStar.val) by omega, show s1.base.rStar.val < s1.r1.val by omega,
      show ¬ (s1.base.rStar.val + 5 ≤ s1.r1.val) by omega, show ¬ (s1.r1.val = s1.base.rStar.val + 3) by omega,
      show ¬ (s1.r1.val = s1.base.rStar.val + 4) by omega, show ¬ (s1.base.rStar.val + 6 ≤ s1.r1.val) by omega,
      show ¬ (s1.r1.val = s1.base.rStar.val + 5) by omega, ↓reduceIte, mul_zero, add_zero]
    calc _ = s1.wt * (((R1.card * 64 : Nat) : ℚ) * exactFallPow q 8 9 +
            (64 : ℚ) * exactFallPow (q - 14) 6 9 + (64 : ℚ) * exactFallPow (q - 21) 5 9) := by dsimp only [R1]; ring
      _ ≤ s1.wt * fExtB_q q := mul_le_mul_of_nonneg_left (by push_cast at h1 hmul ⊢; linarith) s1.wt_nonneg
  · have h3 := b2_c3_le hq hq21
    have hnc2 : ¬ (2 ≤ s1.r1.val ∧ (s1.r1.val - 1 + 3 ≤ s1.base.rStar.val ∨ s1.base.rStar.val + 4 ≤ s1.r1.val - 1)) := by omega
    have hnc3 : ¬ (3 ≤ s1.r1.val ∧ (s1.r1.val - 2 + 3 ≤ s1.base.rStar.val ∨ s1.base.rStar.val + 4 ≤ s1.r1.val - 2)) := by omega
    have hcap9 : (R1.card : ℚ) ≤ 9 := by
      simpa only [c2, hnc2, show ¬ (s1.r1.val < s1.base.rStar.val ∨ s1.r1.val = s1.base.rStar.val + 2) by omega, ↓reduceIte, add_zero] using hR1q
    have hmul : (R1.card : ℚ) * (64 * exactFallPow q 8 9) ≤ 9 * (64 * exactFallPow q 8 9) :=
      mul_le_mul_of_nonneg_right hcap9 (by positivity)
    simp only [hnc2, hnc3, show (s1.r1.val = s1.base.rStar.val + 3) ↔ True from iff_true_intro hp3,
      show ¬ (s1.r1.val < s1.base.rStar.val) by omega, show s1.base.rStar.val < s1.r1.val by omega,
      show ¬ (s1.base.rStar.val + 5 ≤ s1.r1.val) by omega, show ¬ (s1.r1.val = s1.base.rStar.val + 4) by omega,
      show ¬ (s1.base.rStar.val + 6 ≤ s1.r1.val) by omega, show ¬ (s1.r1.val = s1.base.rStar.val + 5) by omega,
      ↓reduceIte, mul_zero, add_zero]
    calc _ = s1.wt * (((R1.card * 64 : Nat) : ℚ) * exactFallPow q 8 9 +
            (64 : ℚ) * exactFallPow (q - 14) 6 9 + (64 : ℚ) * exactFallPow (q - 21) 5 9 +
            ((49 * 28 : Nat) : ℚ) * exactFallPow (q - 21) 6 9 + ((7 * 56 + 7 * 21 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 +
            starTop1_q q) := by dsimp only [R1]; ring
      _ ≤ s1.wt * fExtB_q q := mul_le_mul_of_nonneg_left (by push_cast at h3 hmul ⊢; linarith) s1.wt_nonneg
  · have h4 := b2_c4_le hq hq21
    have hnc2 : ¬ (2 ≤ s1.r1.val ∧ (s1.r1.val - 1 + 3 ≤ s1.base.rStar.val ∨ s1.base.rStar.val + 4 ≤ s1.r1.val - 1)) := by omega
    have hnc3 : ¬ (3 ≤ s1.r1.val ∧ (s1.r1.val - 2 + 3 ≤ s1.base.rStar.val ∨ s1.base.rStar.val + 4 ≤ s1.r1.val - 2)) := by omega
    have hcap9 : (R1.card : ℚ) ≤ 9 := by
      simpa only [c2, hnc2, show ¬ (s1.r1.val < s1.base.rStar.val ∨ s1.r1.val = s1.base.rStar.val + 2) by omega, ↓reduceIte, add_zero] using hR1q
    have hmul : (R1.card : ℚ) * (64 * exactFallPow q 8 9) ≤ 9 * (64 * exactFallPow q 8 9) :=
      mul_le_mul_of_nonneg_right hcap9 (by positivity)
    simp only [hnc2, hnc3, show (s1.r1.val = s1.base.rStar.val + 4) ↔ True from iff_true_intro hp4,
      show ¬ (s1.r1.val < s1.base.rStar.val) by omega, show s1.base.rStar.val < s1.r1.val by omega,
      show ¬ (s1.base.rStar.val + 5 ≤ s1.r1.val) by omega, show ¬ (s1.r1.val = s1.base.rStar.val + 3) by omega,
      show ¬ (s1.base.rStar.val + 6 ≤ s1.r1.val) by omega, show ¬ (s1.r1.val = s1.base.rStar.val + 5) by omega,
      ↓reduceIte, mul_zero, add_zero]
    calc _ = s1.wt * (((R1.card * 64 : Nat) : ℚ) * exactFallPow q 8 9 +
            (64 : ℚ) * exactFallPow (q - 14) 6 9 + (64 : ℚ) * exactFallPow (q - 21) 5 9 +
            ((56 * 21 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 + (8 : ℚ) * starTop1_q q +
            ((56 * 8 : Nat) : ℚ) * exactFallPow (q - 7) 7 9 + (8 : ℚ) * topE2_q q) := by dsimp only [R1]; ring
      _ ≤ s1.wt * fExtB_q q := mul_le_mul_of_nonneg_left (by push_cast at h4 hmul ⊢; linarith) s1.wt_nonneg
  · have h5 := b2_c5_le hq hq21
    have hnc3 : ¬ (3 ≤ s1.r1.val ∧ (s1.r1.val - 2 + 3 ≤ s1.base.rStar.val ∨ s1.base.rStar.val + 4 ≤ s1.r1.val - 2)) := by omega
    have hcap9 : (R1.card : ℚ) + (if c2 then (1 : ℚ) else 0) ≤ 9 := by
      simpa only [show ¬ (s1.r1.val < s1.base.rStar.val ∨ s1.r1.val = s1.base.rStar.val + 2) by omega, ↓reduceIte] using hR1q
    have hmul : ((R1.card : ℚ) + (if c2 then (1 : ℚ) else 0)) * (64 * exactFallPow q 8 9) ≤
        9 * (64 * exactFallPow q 8 9) := mul_le_mul_of_nonneg_right hcap9 (by positivity)
    simp only [hnc3, show (s1.r1.val = s1.base.rStar.val + 5) ↔ True from iff_true_intro hp5,
      show ¬ (s1.r1.val < s1.base.rStar.val) by omega, show s1.base.rStar.val < s1.r1.val by omega,
      show s1.base.rStar.val + 5 ≤ s1.r1.val by omega, show ¬ (s1.r1.val = s1.base.rStar.val + 3) by omega,
      show ¬ (s1.r1.val = s1.base.rStar.val + 4) by omega, show ¬ (s1.base.rStar.val + 6 ≤ s1.r1.val) by omega,
      ↓reduceIte, mul_zero, add_zero]
    calc _ = s1.wt * (((R1.card * 64 : Nat) : ℚ) * exactFallPow q 8 9 +
            (if c2 then (64 : ℚ) * exactFallPow q 8 9 + (8 : ℚ) * exactFallPow (q - 5) 7 9 else 0) +
            (64 : ℚ) * exactFallPow (q - 14) 6 9 + (64 : ℚ) * exactFallPow (q - 21) 5 9 +
            ((56 * 28 : Nat) : ℚ) * exactFallPow (q - 21) 6 9 + ((8 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 +
            (64 : ℚ) * topE2_q q) := by dsimp only [R1, c2]; ring
      _ ≤ s1.wt * fExtB_q q := mul_le_mul_of_nonneg_left (by split_ifs at hmul ⊢ <;> (push_cast at h5 hmul ⊢; linarith)) s1.wt_nonneg
  · have h6 := b2_c6_le hq hq21
    have hcap9 : (R1.card : ℚ) + (if c2 then (1 : ℚ) else 0) ≤ 9 := by
      simpa only [show ¬ (s1.r1.val < s1.base.rStar.val ∨ s1.r1.val = s1.base.rStar.val + 2) by omega, ↓reduceIte] using hR1q
    have hmul : ((R1.card : ℚ) + (if c2 then (1 : ℚ) else 0)) * (64 * exactFallPow q 8 9) ≤
        9 * (64 * exactFallPow q 8 9) := mul_le_mul_of_nonneg_right hcap9 (by positivity)
    simp only [hp6, show ¬ (s1.r1.val < s1.base.rStar.val) by omega, show s1.base.rStar.val < s1.r1.val by omega,
      show s1.base.rStar.val + 5 ≤ s1.r1.val by omega, show ¬ (s1.r1.val = s1.base.rStar.val + 3) by omega,
      show ¬ (s1.r1.val = s1.base.rStar.val + 4) by omega, show ¬ (s1.r1.val = s1.base.rStar.val + 5) by omega,
      ↓reduceIte, mul_zero, add_zero]
    calc _ = s1.wt * (((R1.card * 64 : Nat) : ℚ) * exactFallPow q 8 9 +
            (if c2 then (64 : ℚ) * exactFallPow q 8 9 + (8 : ℚ) * exactFallPow (q - 8) 7 9 else 0) +
            (if c3 then (64 : ℚ) * exactFallPow (q - 8) 7 9 else 0) +
            (64 : ℚ) * exactFallPow (q - 14) 6 9 + (64 : ℚ) * exactFallPow (q - 21) 5 9 +
            ((56 * 28 : Nat) : ℚ) * exactFallPow (q - 21) 6 9 + ((8 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 +
            ((64 * 8 : Nat) : ℚ) * exactFallPow (q - 7) 7 9) := by dsimp only [R1, c2, c3]; ring
      _ ≤ s1.wt * fExtB_q q := mul_le_mul_of_nonneg_left (by split_ifs at hmul ⊢ <;> (push_cast at h6 hmul ⊢; linarith)) s1.wt_nonneg

theorem exists_extendB2_of_row {q : Nat} (pf : Fin q → HMsgBody)
    (s1 : SR2B1 q) (hbB : s1.base ∈ baseBList q)
    (hb_hit : s1.base.bs.hit (fun ki => (pathToDigits (pf ki.2).path53).1 ki.1))
    (hs1_hit : s1.bs.hit (fun ki => (pathToDigits (pf ki.2).path53).1 ki.1))
    (hWstar_hit : ∀ i ∈ s1.base.Wstar, ∃ b0 ∈ s1.base.bStar, ∃ lf : Fin 8,
      Hit3 (fun u => (pathToDigits (pf u).path53).1) i s1.base.rStar s1.base.hrStar b0 lf)
    (hWtop_hit : ∀ i ∈ s1.base.Wtop, ∃ lf : Fin 8,
      Hit3 (fun u => (pathToDigits (pf u).path53).1) i ⟨s1.base.rStar.val + 1, s1.base.hrTop s1.hbase_B⟩
        (by dsimp; omega) s1.base.cTop lf)
    (hW1_hit : ∀ i ∈ s1.W1, ∃ lf : Fin 8,
      Hit3 (fun u => (pathToDigits (pf u).path53).1) i s1.r1 s1.hr1 s1.b1 lf)
    (r2 : Fin R_MID) (hr2 : 1 ≤ r2.val) (hr2_lt : r2.val < s1.r1.val)
    (hr2_ne : r2 ≠ s1.base.rStar) (hr2_ne1 : r2.val ≠ s1.base.rStar.val + 1)
    (b2 : Fin 64) (hb2 : ClosedBlock (List.ofFn pf) r2 b2)
    (hcl_rS : closedBlocksAt (List.ofFn pf) s1.base.rStar = s1.base.bStar)
    (hcl_r1 : closedBlocksAt (List.ofFn pf) s1.r1 = {s1.b1})
    (huncl2 : ∀ hr2' : r2.val + 1 < R_MID, r2.val + 1 ≠ s1.base.rStar.val → r2.val + 1 ≠ s1.r1.val →
      closedBlocksAt (List.ofFn pf) ⟨r2.val + 1, hr2'⟩ = ∅) :
    ∃ we ∈ extendB2 s1, we.hit (fun ki => (pathToDigits (pf ki.2).path53).1 ki.1) := by
  classical
  set b := s1.base
  set rS := b.rStar
  set r1 := s1.r1
  have _hrS_b : rS.val = s1.base.rStar.val := rfl
  have _hr1_1 : r1.val = s1.r1.val := rfl
  set pd : Fin q → Fin 17 → Fin 8 := fun u => (pathToDigits (pf u).path53).1
  set g : Fin 17 × Fin q → Fin 8 := fun ki => pd ki.2 ki.1
  set exclST : Finset (Fin q) := b.Wstar ∪ b.Wtop
  set exclT1 : Finset (Fin q) := b.Wtop ∪ s1.W1
  set exclAll : Finset (Fin q) := b.Wstar ∪ b.Wtop ∪ s1.W1
  have hr2_pos : r2 ∈ rowsPos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2⟩
  have hmk0 : ∀ {dm : Nat} {r2' hr2' hr2_lt' hr2_ne' hr2_ne1' eL w2 hcross h1 h2},
      (∀ j : Fin dm, Hit3 pd (w2 j) r2' hr2' b2 (eL j)) →
      (mkWEB2 s1 r2' hr2' hr2_lt' hr2_ne' hr2_ne1' b2 eL w2 hcross
        ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _)) h1 h2).hit g := fun hbars =>
    mkWEB2_hit hs1_hit hbars (fun c => absurd c.2 (Finset.notMem_empty _))
  have hdir_free : r2.val + 1 ≠ rS.val → r2.val + 1 ≠ r1.val →
      ∀ lf : Fin 8, ∃ i : Fin q, Hit3 pd i r2 hr2 b2 lf := fun hneS hne1 lf =>
    closedBlock_direct_of_not_child pf r2 b2 hb2 lf fun hr2' hch => by
      have hm : childBlk b2 lf ∈ closedBlocksAt (List.ofFn pf) ⟨r2.val + 1, hr2'⟩ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
      rw [huncl2 hr2' hneS hne1] at hm; exact Finset.notMem_empty _ hm
  have hdir_adj1 : r2.val + 1 = r1.val → ∀ lf : Fin 8, childBlk b2 lf ≠ s1.b1 →
      ∃ i : Fin q, i ∉ s1.W1 ∧ Hit3 pd i r2 hr2 b2 lf := fun h1 lf hnc => by
    obtain ⟨i, hi⟩ := closedBlock_direct_of_not_child pf r2 b2 hb2 lf fun hr2' hch => by
      have hre : (⟨r2.val + 1, hr2'⟩ : Fin R_MID) = r1 := Fin.ext h1
      have hm : childBlk b2 lf ∈ closedBlocksAt (List.ofFn pf) r1 := by rw [← hre]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
      rw [hcl_r1, Finset.mem_singleton] at hm; exact hnc hm
    refine ⟨i, fun hm1 => ?_, hi⟩
    obtain ⟨lf1, h1hit⟩ := hW1_hit i hm1
    have hre : (⟨r2.val + 1, by have := r1.isLt; omega⟩ : Fin R_MID) = r1 := Fin.ext h1
    have h1hit' : Hit3 pd i ⟨r2.val + 1, by have := r1.isLt; omega⟩ (by dsimp; omega) s1.b1 lf1 := by
      have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r1 → Hit3 pd i r' hr' s1.b1 lf1 := by intro r' hr' heq; subst heq; exact h1hit
      exact hcast _ _ hre
    exact hnc (direct_witness_disjoint_from_row_above hi h1hit')
  have hnot1_m2 : r2.val + 2 = r1.val → ∀ {i : Fin q} {lf : Fin 8},
      lf ≠ ⟨s1.b1.val / 8, by omega⟩ → Hit3 pd i r2 hr2 b2 lf → i ∉ s1.W1 := fun h2 i lf hne hi hm1 => by
    obtain ⟨lf1, h1hit⟩ := hW1_hit i hm1
    have hidx : (⟨r2.val + 1, by have := r2.isLt; unfold R_MID at *; omega⟩ : Fin 17) =
        ⟨r1.val - 1, by have := r1.isLt; unfold R_MID at *; omega⟩ := Fin.ext (by dsimp; omega)
    exact hne ((hi.2.2).symm.trans ((congrArg (pd i) hidx).trans h1hit.1))
  have hmemS_p2 : r2.val = rS.val + 2 → ∀ {i : Fin q} {lf : Fin 8},
      i ∈ b.Wstar → Hit3 pd i r2 hr2 b2 lf → i ∈ b.starHitsLeaf ⟨b2.val / 8, by omega⟩ := fun hp2 i lf hmS hh => by
    have hidx : (⟨rS.val + 1, by have := rS.isLt; unfold R_MID at *; omega⟩ : Fin 17) =
        ⟨r2.val - 1, by have := r2.isLt; unfold R_MID at *; omega⟩ := Fin.ext (by dsimp; omega)
    exact b.mem_starHitsLeaf_of_hit g (baseBList_Wstar_surj hbB) hb_hit hmS (by dsimp [g]; rw [hidx]; exact hh.1)
  have hmemT_p2 : r2.val = rS.val + 2 → ∀ {i : Fin q} {lf : Fin 8},
      i ∈ b.Wtop → Hit3 pd i r2 hr2 b2 lf → i ∈ b.topHitsLeaf ⟨b2.val % 8, Nat.mod_lt _ (by decide)⟩ := fun hp2 i lf hmT hh => by
    have hidx : (⟨rS.val + 2, by have := b.hrTop s1.hbase_B; unfold R_MID at *; omega⟩ : Fin 17) =
        ⟨r2.val, by have := r2.isLt; unfold R_MID at *; omega⟩ := Fin.ext hp2.symm
    exact b.mem_topHitsLeaf_of_hit s1.hbase_B g (baseBList_Wtop_surj hbB) hb_hit hmT (by dsimp [g]; rw [hidx]; exact hh.2.1)
  have hnotT_p2 : r2.val = rS.val + 2 → b2.val / 8 ≠ b.cTop.val % 8 → ∀ {i : Fin q} {lf : Fin 8},
      Hit3 pd i r2 hr2 b2 lf → i ∉ b.Wtop := fun hp2 hne i lf hh hmT => by
    obtain ⟨lfT, hT⟩ := hWtop_hit i hmT
    have hidx : (⟨r2.val - 1, by have := r2.isLt; unfold R_MID at *; omega⟩ : Fin 17) =
        ⟨rS.val + 1, by have := b.hrTop s1.hbase_B; unfold R_MID at *; omega⟩ := Fin.ext (by dsimp; omega)
    exact hne (congrArg Fin.val ((hh.1).symm.trans ((congrArg (pd i) hidx).trans hT.2.1)))
  have hmemT_p3 : r2.val = rS.val + 3 → ∀ {i : Fin q} {lf : Fin 8},
      i ∈ b.Wtop → Hit3 pd i r2 hr2 b2 lf → i ∈ b.topHitsLeaf ⟨b2.val / 8, by omega⟩ := fun hp3 i lf hmT hh => by
    have hidx : (⟨rS.val + 2, by have := b.hrTop s1.hbase_B; unfold R_MID at *; omega⟩ : Fin 17) =
        ⟨r2.val - 1, by have := r2.isLt; unfold R_MID at *; omega⟩ := Fin.ext (by dsimp; omega)
    exact b.mem_topHitsLeaf_of_hit s1.hbase_B g (baseBList_Wtop_surj hbB) hb_hit hmT (by dsimp [g]; rw [hidx]; exact hh.1)
  unfold extendB2
  by_cases hfarS : r2.val + 3 ≤ rS.val ∨ rS.val + 4 ≤ r2.val
  · by_cases hfar1 : r2.val + 3 ≤ r1.val
    · -- Branch 1
      have hdir := hdir_free (by omega) (by omega)
      let wf : Fin 8 → Fin q := fun lf => (hdir lf).choose
      have hwf : ∀ lf, Hit3 pd (wf lf) r2 hr2 b2 lf := fun lf => (hdir lf).choose_spec
      let w : Fin 8 ↪ Fin q := ⟨wf, fun a c hac => (hit3_inj_same_row (hwf a) (hac ▸ hwf c)).2⟩
      have hr2M : r2 ∈ (rowsPos.filter fun r : Fin R_MID => (r.val + 3 ≤ rS.val ∨ rS.val + 4 ≤ r.val) ∧ r.val + 3 ≤ r1.val).toList :=
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hr2_pos, hfarS, hfar1⟩)
      unfold extendB2Br1
      exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨r2, hr2M⟩, List.mem_attach _ _,
              List.mem_flatMap.mpr ⟨b2, (by simp only [Finset.mem_toList, Finset.mem_univ]),
                List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩)))))))))), hmk0 hwf⟩
    · rcases (show r2.val + 1 = r1.val ∨ r2.val + 2 = r1.val by omega) with hm1 | hm2
      · -- Branch 2
        have hcond : 2 ≤ r1.val ∧ (r1.val - 1 + 3 ≤ rS.val ∨ rS.val + 4 ≤ r1.val - 1) := by omega
        have hr2_eq : (⟨r1.val - 1, by have := r1.isLt; unfold R_MID at *; omega⟩ : Fin R_MID) = r2 := Fin.ext (by dsimp; omega)
        by_cases hpar : b2 ∈ parentBlks s1.b1
        · let eL := leavesAvoiding1 ⟨s1.b1.val % 8, Nat.mod_lt _ (by decide)⟩
          have hdir : ∀ j : Fin 7, ∃ i : Fin q, i ∉ s1.W1 ∧ Hit3 pd i r2 hr2 b2 (eL j) := fun j =>
            hdir_adj1 hm1 (eL j) fun hch => leavesAvoiding1_ne _ j ((childBlk_eq_iff_of_parent hpar _).mp hch)
          let wf : Fin 7 → ↥(Finset.univ \ s1.W1 : Finset (Fin q)) := fun j => ⟨(hdir j).choose, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hdir j).choose_spec.1⟩⟩
          have hwf : ∀ j, Hit3 pd (wf j).1 r2 hr2 b2 (eL j) := fun j => (hdir j).choose_spec.2
          let w : Fin 7 ↪ ↥(Finset.univ \ s1.W1 : Finset (Fin q)) := ⟨wf, fun a c hac => eL.injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hac ▸ hwf c)).2⟩
          unfold extendB2Br2; dsimp only [b, rS, r1] at hcond; rw [dif_pos hcond]
          exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
                (List.mem_flatMap.mpr ⟨b2, Finset.mem_toList.mpr hpar, List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩))))))))))),
            hmk0 fun j => by have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r2 → Hit3 pd (wf j).1 r' hr' b2 (eL j) := by intro r' hr' e; subst e; exact hwf j
                             exact hcast _ _ hr2_eq⟩
        · have hdir : ∀ lf : Fin 8, ∃ i : Fin q, i ∉ s1.W1 ∧ Hit3 pd i r2 hr2 b2 lf := fun lf => hdir_adj1 hm1 lf (childBlk_ne_of_not_parent hpar lf)
          let wf : Fin 8 → ↥(Finset.univ \ s1.W1 : Finset (Fin q)) := fun lf => ⟨(hdir lf).choose, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hdir lf).choose_spec.1⟩⟩
          have hwf : ∀ lf, Hit3 pd (wf lf).1 r2 hr2 b2 lf := fun lf => (hdir lf).choose_spec.2
          let w : Fin 8 ↪ ↥(Finset.univ \ s1.W1 : Finset (Fin q)) := ⟨wf, fun a c hac => (hit3_inj_same_row (hwf a) (congrArg Subtype.val hac ▸ hwf c)).2⟩
          unfold extendB2Br2; dsimp only [b, rS, r1] at hcond; rw [dif_pos hcond]
          exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
                (List.mem_flatMap.mpr ⟨b2, Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpar⟩),
                  List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩))))))))))),
            hmk0 fun j => by have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r2 → Hit3 pd (wf j).1 r' hr' b2 j := by intro r' hr' e; subst e; exact hwf j
                             exact hcast _ _ hr2_eq⟩
      · -- Branch 3
        have hcond : 3 ≤ r1.val ∧ (r1.val - 2 + 3 ≤ rS.val ∨ rS.val + 4 ≤ r1.val - 2) := by omega
        have hr2_eq : (⟨r1.val - 2, by have := r1.isLt; unfold R_MID at *; omega⟩ : Fin R_MID) = r2 := Fin.ext (by dsimp; omega)
        let eL := leavesAvoiding1 ⟨s1.b1.val / 8, by omega⟩
        have hdir0 := hdir_free (by omega) (by omega)
        let wf : Fin 7 → ↥(Finset.univ \ s1.W1 : Finset (Fin q)) := fun j =>
          ⟨(hdir0 (eL j)).choose, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot1_m2 hm2 (leavesAvoiding1_ne _ j) (hdir0 (eL j)).choose_spec⟩⟩
        have hwf : ∀ j, Hit3 pd (wf j).1 r2 hr2 b2 (eL j) := fun j => (hdir0 (eL j)).choose_spec
        let w : Fin 7 ↪ ↥(Finset.univ \ s1.W1 : Finset (Fin q)) := ⟨wf, fun a c hac => eL.injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hac ▸ hwf c)).2⟩
        unfold extendB2Br3; dsimp only [b, rS, r1] at hcond; rw [dif_pos hcond]
        exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b2, (by simp only [Finset.mem_toList, Finset.mem_univ]),
              List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩))))))))),
          hmk0 fun j => by have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r2 → Hit3 pd (wf j).1 r' hr' b2 (eL j) := by intro r' hr' e; subst e; exact hwf j
                           exact hcast _ _ hr2_eq⟩
  · -- Near `{rS, rS + 1}`: `r2 ∈ {rS - 2, rS - 1, rS + 2, rS + 3}`!
    have hcases : r2.val + 2 = rS.val ∨ r2.val + 1 = rS.val ∨ r2.val = rS.val + 2 ∨ r2.val = rS.val + 3 := by
      have hne : r2.val ≠ rS.val := fun h => hr2_ne (Fin.ext h); omega
    rcases hcases with hm2 | hm1 | hp2 | hp3
    · -- Branch 4 (`r2 = rS - 2`)
      have hcond : 3 ≤ rS.val ∧ rS.val - 2 < r1.val := by omega
      have hr2_eq : (⟨rS.val - 2, by have := rS.isLt; unfold R_MID at *; omega⟩ : Fin R_MID) = r2 := Fin.ext (by dsimp; omega)
      let badS : Finset (Fin 8) := b.bStar.image fun b0 => ⟨b0.val / 8, by omega⟩
      by_cases hfar1 : (⟨rS.val - 2, by have := rS.isLt; unfold R_MID at *; omega⟩ : Fin R_MID).val + 3 ≤ r1.val
      · have hgood : 6 ≤ (Finset.univ \ badS).card := by
          have hb : badS.card ≤ 2 := Finset.card_image_le.trans (le_of_eq b.hbStar)
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
        let L6 := detSubset (Finset.univ \ badS) hgood
        have hL6 := detSubset_spec (Finset.univ \ badS) hgood
        let eL : Fin 6 ↪ Fin 8 := finsetEmbCastB L6 hL6.2
        have hdir0 := hdir_free (by omega) (by dsimp at hfar1; omega)
        let wf : Fin 6 → ↥(Finset.univ \ b.Wstar : Finset (Fin q)) := fun j =>
          ⟨(hdir0 (eL j)).choose, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmS => by
            obtain ⟨b0, hb0, lf0, h0⟩ := hWstar_hit _ hmS
            have hidx : (⟨r2.val + 1, by have := r2.isLt; unfold R_MID at *; omega⟩ : Fin 17) =
                ⟨rS.val - 1, by have := rS.isLt; unfold R_MID at *; omega⟩ := Fin.ext (by dsimp; omega)
            exact (Finset.mem_sdiff.mp (hL6.1 (finsetEmb_mem L6 _))).2 (Finset.mem_image.mpr ⟨b0, hb0, (((hdir0 (eL j)).choose_spec.2.2).symm.trans ((congrArg (pd _) hidx).trans h0.1)).symm⟩)⟩⟩
        have hwf : ∀ j, Hit3 pd (wf j).1 r2 hr2 b2 (eL j) := fun j => (hdir0 (eL j)).choose_spec
        let w : Fin 6 ↪ ↥(Finset.univ \ b.Wstar : Finset (Fin q)) := ⟨wf, fun a c hac => eL.injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hac ▸ hwf c)).2⟩
        unfold extendB2Br4; dsimp only [b, rS, r1] at hcond hfar1; rw [dif_pos hcond, dif_pos hfar1]
        exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b2, (by simp only [Finset.mem_toList, Finset.mem_univ]),
              List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩)))))))),
          hmk0 fun j => by have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r2 → Hit3 pd (wf j).1 r' hr' b2 (eL j) := by intro r' hr' e; subst e; exact hwf j
                           exact hcast _ _ hr2_eq⟩
      · have hr1_m1 : r2.val + 1 = r1.val := by
          have hne : r1.val ≠ rS.val := fun h => s1.hr1_ne (Fin.ext h); dsimp at hfar1; omega
        let bad : Finset (Fin 8) := badS ∪ (Finset.univ.filter fun lf => childBlk b2 lf = s1.b1)
        have hbad : bad.card ≤ 3 := by
          have h1 : badS.card ≤ 2 := Finset.card_image_le.trans (le_of_eq b.hbStar)
          have h2 : (Finset.univ.filter fun lf : Fin 8 => childBlk b2 lf = s1.b1).card ≤ 1 := by
            calc _ = ((Finset.univ.filter fun lf : Fin 8 => childBlk b2 lf = s1.b1).image (childBlk b2)).card :=
                  (Finset.card_image_of_injective _ (fun x y h => by have := congrArg Fin.val h; dsimp [childBlk] at this; exact Fin.ext (by omega))).symm
              _ ≤ ({s1.b1} : Finset (Fin 64)).card := Finset.card_le_card fun x hx => by obtain ⟨lf, hlf, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hlf).2
              _ = 1 := Finset.card_singleton _
          exact (Finset.card_union_le _ _).trans (by omega)
        have hgood : 5 ≤ (Finset.univ \ bad).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
        let L5 := detSubset (Finset.univ \ bad) hgood
        have hL5 := detSubset_spec (Finset.univ \ bad) hgood
        let eL : Fin 5 ↪ Fin 8 := finsetEmbCastB L5 hL5.2
        have hdir : ∀ j : Fin 5, ∃ i : ↥(Finset.univ \ (b.Wstar ∪ s1.W1) : Finset (Fin q)), Hit3 pd i.1 r2 hr2 b2 (eL j) := fun j => by
          have hnb : eL j ∉ bad := (Finset.mem_sdiff.mp (hL5.1 (finsetEmb_mem L5 (Fin.cast hL5.2.symm j)))).2
          have hns : eL j ∉ badS := fun h => hnb (Finset.mem_union_left _ h)
          have hnc : childBlk b2 (eL j) ≠ s1.b1 := fun h => hnb (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
          obtain ⟨i, hnot1, hi⟩ := hdir_adj1 hr1_m1 (eL j) hnc
          have hnotS : i ∉ b.Wstar := fun hmS => by
            obtain ⟨b0, hb0, lf0, h0⟩ := hWstar_hit i hmS
            have hidx : (⟨r2.val + 1, by have := r2.isLt; unfold R_MID at *; omega⟩ : Fin 17) =
                ⟨rS.val - 1, by have := rS.isLt; unfold R_MID at *; omega⟩ := Fin.ext (by dsimp; omega)
            exact hns (Finset.mem_image.mpr ⟨b0, hb0, ((hi.2.2).symm.trans ((congrArg (pd i) hidx).trans h0.1)).symm⟩)
          exact ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => (Finset.mem_union.mp hm).elim hnotS hnot1⟩⟩, hi⟩
        let wf : Fin 5 → ↥(Finset.univ \ (b.Wstar ∪ s1.W1) : Finset (Fin q)) := fun j => (hdir j).choose
        have hwf : ∀ j, Hit3 pd (wf j).1 r2 hr2 b2 (eL j) := fun j => (hdir j).choose_spec
        let w : Fin 5 ↪ ↥(Finset.univ \ (b.Wstar ∪ s1.W1) : Finset (Fin q)) :=
          ⟨wf, fun a c hac => eL.injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hac ▸ hwf c)).2⟩
        unfold extendB2Br4; dsimp only [b, rS, r1] at hcond hfar1; rw [dif_pos hcond, dif_neg hfar1]
        exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b2, (by simp only [Finset.mem_toList, Finset.mem_univ]),
              List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩)))))))),
          hmk0 fun j => by have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r2 → Hit3 pd (wf j).1 r' hr' b2 (eL j) := by intro r' hr' e; subst e; exact hwf j
                           exact hcast _ _ hr2_eq⟩
    · -- Branch 5 (`r2 = rS - 1`, automatically `r1 ≥ rS + 2`)
      have hcond : 2 ≤ rS.val ∧ rS.val - 1 < r1.val := by omega
      have hr2_eq : (⟨rS.val - 1, by have := rS.isLt; unfold R_MID at *; omega⟩ : Fin R_MID) = r2 := Fin.ext (by dsimp; omega)
      let bad : Finset (Fin 8) := (Finset.univ.filter fun lf => childBlk b2 lf ∈ b.bStar) ∪ {⟨b.cTop.val / 8, by omega⟩}
      have hbad : bad.card ≤ 3 := by
        have h1 : (Finset.univ.filter fun lf : Fin 8 => childBlk b2 lf ∈ b.bStar).card ≤ 2 := by
          calc _ = ((Finset.univ.filter fun lf : Fin 8 => childBlk b2 lf ∈ b.bStar).image (childBlk b2)).card :=
                (Finset.card_image_of_injective _ (fun x y h => by have := congrArg Fin.val h; dsimp [childBlk] at this; exact Fin.ext (by omega))).symm
            _ ≤ b.bStar.card := Finset.card_le_card fun x hx => by obtain ⟨lf, hlf, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp hlf).2
            _ = 2 := b.hbStar
        exact (Finset.card_union_le _ _).trans (by simp; omega)
      have hgood : 5 ≤ (Finset.univ \ bad).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
      let L5 := detSubset (Finset.univ \ bad) hgood
      have hL5 := detSubset_spec (Finset.univ \ bad) hgood
      let eL : Fin 5 ↪ Fin 8 := finsetEmbCastB L5 hL5.2
      have hdir : ∀ j : Fin 5, ∃ i : ↥(Finset.univ \ exclST : Finset (Fin q)), Hit3 pd i.1 r2 hr2 b2 (eL j) := fun j => by
        have hnb : eL j ∉ bad := (Finset.mem_sdiff.mp (hL5.1 (finsetEmb_mem L5 (Fin.cast hL5.2.symm j)))).2
        have hnc : childBlk b2 (eL j) ∉ b.bStar := fun h => hnb (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        have hnt : eL j ≠ ⟨b.cTop.val / 8, by omega⟩ := fun h => hnb (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
        obtain ⟨i, hi⟩ := closedBlock_direct_of_not_child pf r2 b2 hb2 (eL j) fun hr2' hch => by
          have hre : (⟨r2.val + 1, hr2'⟩ : Fin R_MID) = rS := Fin.ext hm1
          have hm : childBlk b2 (eL j) ∈ closedBlocksAt (List.ofFn pf) rS := by rw [← hre]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
          rw [hcl_rS] at hm; exact hnc hm
        have hnotS : i ∉ b.Wstar := fun hmS => by
          obtain ⟨b0, hb0, lf0, h0⟩ := hWstar_hit i hmS
          have hre : (⟨r2.val + 1, by have := rS.isLt; omega⟩ : Fin R_MID) = rS := Fin.ext hm1
          have h0' : Hit3 pd i ⟨r2.val + 1, by have := rS.isLt; omega⟩ (by dsimp; omega) b0 lf0 := by
            have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = rS → Hit3 pd i r' hr' b0 lf0 := by intro r' hr' e; subst e; exact h0
            exact hcast _ _ hre
          exact hnc (direct_witness_disjoint_from_row_above hi h0' ▸ hb0)
        have hnotT : i ∉ b.Wtop := fun hmT => by
          obtain ⟨lfT, hT⟩ := hWtop_hit i hmT
          have hidx : (⟨r2.val + 1, by have := r2.isLt; unfold R_MID at *; omega⟩ : Fin 17) =
              ⟨(⟨rS.val + 1, b.hrTop s1.hbase_B⟩ : Fin R_MID).val - 1, by have := b.hrTop s1.hbase_B; unfold R_MID at *; omega⟩ := Fin.ext (by dsimp; omega)
          exact hnt ((hi.2.2).symm.trans ((congrArg (pd i) hidx).trans hT.1))
        exact ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => (Finset.mem_union.mp hm).elim hnotS hnotT⟩⟩, hi⟩
      let wf : Fin 5 → ↥(Finset.univ \ exclST : Finset (Fin q)) := fun j => (hdir j).choose
      have hwf : ∀ j, Hit3 pd (wf j).1 r2 hr2 b2 (eL j) := fun j => (hdir j).choose_spec
      let w : Fin 5 ↪ ↥(Finset.univ \ exclST : Finset (Fin q)) :=
        ⟨wf, fun a c hac => eL.injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hac ▸ hwf c)).2⟩
      unfold extendB2Br5; dsimp only [b, rS, r1] at hcond; rw [dif_pos hcond]
      exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b2, (by simp only [Finset.mem_toList, Finset.mem_univ]),
            List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩))))))),
        hmk0 fun j => by have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r2 → Hit3 pd (wf j).1 r' hr' b2 (eL j) := by intro r' hr' e; subst e; exact hwf j
                         exact hcast _ _ hr2_eq⟩
    · -- Branches 6, 7, 8 (`r2 = rS + 2`, so `r1 = rS + 3 ∨ r1 = rS + 4 ∨ rS + 5 ≤ r1`)
      have hr1_cases : r1.val = rS.val + 3 ∨ r1.val = rS.val + 4 ∨ rS.val + 5 ≤ r1.val := by omega
      have hr2_eq : (⟨rS.val + 2, by have := r1.isLt; unfold R_MID at *; omega⟩ : Fin R_MID) = r2 := Fin.ext hp2.symm
      rcases hr1_cases with h13 | h14 | h15
      · -- Branch 7 (`r2 = rS + 2 ∧ r1 = rS + 3`)
        have hr21 : r2.val + 1 = r1.val := by omega
        by_cases hpar : b2 ∈ parentBlks s1.b1
        · let L7 : Finset (Fin 8) := Finset.univ.erase ⟨s1.b1.val % 8, Nat.mod_lt _ (by decide)⟩
          have hdir7 : ∀ lf ∈ L7, ∃ i : Fin q, i ∉ s1.W1 ∧ Hit3 pd i r2 hr2 b2 lf := fun lf hlf =>
            hdir_adj1 hr21 lf fun hch => (Finset.mem_erase.mp hlf).1 ((childBlk_eq_iff_of_parent hpar lf).mp hch)
          by_cases hsame : b2.val / 8 = b.cTop.val % 8
          · -- `b7d`: `addRowWithStarTopE1`!
            let Thit := (b.starHitsLeaf ⟨b2.val / 8, by omega⟩ ∪ b.topHitsLeaf ⟨b2.val % 8, Nat.mod_lt _ (by decide)⟩) \ s1.W1
            have hThit_c : Thit.card ≤ 3 := (Finset.card_le_card Finset.sdiff_subset).trans ((Finset.card_union_le _ _).trans
              (by have := b.card_starHitsLeaf_le_two ⟨b2.val / 8, by omega⟩; have := b.card_topHitsLeaf_le_one ⟨b2.val % 8, Nat.mod_lt _ (by decide)⟩; omega))
            have hdirE : ∀ lf ∈ L7, ∃ i : Fin q, (i ∈ exclAll → i ∈ Thit) ∧
                Hit3 (fun u => (pathToDigits (pf u).path53).1) i ⟨rS.val + 2, by have := r1.isLt; unfold R_MID at *; omega⟩ (by dsimp; omega) b2 lf := fun lf hlf => by
              obtain ⟨i, hnot1, hi⟩ := hdir7 lf hlf
              refine ⟨i, fun hm => Finset.mem_sdiff.mpr ⟨?_, hnot1⟩, ?_⟩
              · rcases Finset.mem_union.mp hm with hST | h1
                · rcases Finset.mem_union.mp hST with hS | hT
                  · exact Finset.mem_union_left _ (hmemS_p2 hp2 hS hi)
                  · exact Finset.mem_union_right _ (hmemT_p2 hp2 hT hi)
                · exact absurd h1 hnot1
              · have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r2 → Hit3 pd i r' hr' b2 lf := by intro r' hr' e; subst e; exact hi
                exact hcast _ _ hr2_eq
            obtain ⟨we, hwe_in, hwe_hit⟩ := exists_addRowWithStarTopE1 pf s1 hs1_hit
              ⟨rS.val + 2, by have := r1.isLt; unfold R_MID at *; omega⟩ (by dsimp; omega) (by dsimp; omega)
              (fun h => by have := congrArg Fin.val h; dsimp at this; omega) (by dsimp; omega)
              b2 L7 (by simp [L7]) exclAll Thit
              (Finset.sdiff_subset.trans ((Finset.union_subset_union (b.starHitsLeaf_sub _) (b.topHitsLeaf_sub _)).trans Finset.subset_union_left))
              (hcrossB2_All s1 _) (fun i hi => hP2_disjB2 s1 _ rfl i (Finset.mem_sdiff.mp hi).2) hThit_c hdirE
            have hb2_m : b2 ∈ ((Finset.univ : Finset (Fin 64)).filter fun x => x ∈ parentBlks s1.b1 ∧ x.val / 8 = b.cTop.val % 8).toList :=
              Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpar, hsame⟩)
            unfold extendB2Br7; dsimp only [b, rS, r1] at h13; rw [dif_pos h13]
            exact ⟨we, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b2, hb2_m, hwe_in⟩)))))), hwe_hit⟩
          · -- `b7c`: `b2 ∈ parentBlks ∧ b2 / 8 ≠ cTop % 8` (`L5 ⊆ L7`, `univ \ exclAll`)
            let wf0 : L7 → Fin q := fun lf => (hdir7 lf.1 lf.2).choose
            have hwf0_1 : ∀ lf : L7, wf0 lf ∉ s1.W1 := fun lf => (hdir7 lf.1 lf.2).choose_spec.1
            have hwf0_h : ∀ lf : L7, Hit3 pd (wf0 lf) r2 hr2 b2 lf.1 := fun lf => (hdir7 lf.1 lf.2).choose_spec.2
            have hwf0_inj : Function.Injective wf0 := fun a c hac => Subtype.ext (hit3_inj_same_row (hwf0_h a) (hac ▸ hwf0_h c)).2
            let goodL : Finset (Fin 8) := L7.filter fun lf => ∃ h : lf ∈ L7, wf0 ⟨lf, h⟩ ∉ exclAll
            have hbad_le2 : (L7 \ goodL).card ≤ 2 := by
              have hinj : Function.Injective (fun x : {x // x ∈ L7 \ goodL} => wf0 ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩) :=
                fun a c h => Subtype.ext (Subtype.mk.inj (hwf0_inj h))
              calc (L7 \ goodL).card = ((L7 \ goodL).attach.image fun x => wf0 ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩).card := by
                    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
                _ ≤ (b.starHitsLeaf ⟨b2.val / 8, by omega⟩).card := Finset.card_le_card fun i hi => by
                    obtain ⟨⟨lf, hlf⟩, _, rfl⟩ := Finset.mem_image.mp hi
                    have hlfL := (Finset.mem_sdiff.mp hlf).1
                    have hng := (Finset.mem_sdiff.mp hlf).2
                    have hmem : wf0 ⟨lf, hlfL⟩ ∈ exclAll := by
                      by_contra hn; exact hng (Finset.mem_filter.mpr ⟨hlfL, hlfL, hn⟩)
                    rcases Finset.mem_union.mp hmem with hST | h1
                    · rcases Finset.mem_union.mp hST with hS | hT
                      · exact hmemS_p2 hp2 hS (hwf0_h _)
                      · exact absurd hT (hnotT_p2 hp2 hsame (hwf0_h _))
                    · exact absurd h1 (hwf0_1 _)
                _ ≤ 2 := b.card_starHitsLeaf_le_two _
            have hgood5 : 5 ≤ goodL.card := by
              have hsub : goodL ⊆ L7 := Finset.filter_subset _ _
              have hc := Finset.card_sdiff_add_card_eq_card hsub
              have hL7c : L7.card = 7 := by simp [L7]
              omega
            obtain ⟨L5, hL5_sub, hL5_c⟩ := Finset.exists_subset_card_eq hgood5
            have hL5_L7 : L5 ⊆ L7 := hL5_sub.trans (Finset.filter_subset _ _)
            let eL : Fin 5 ↪ Fin 8 := finsetEmbCastB L5 hL5_c
            let wf : Fin 5 → ↥(Finset.univ \ exclAll : Finset (Fin q)) := fun j =>
              have hm := hL5_sub (finsetEmb_mem L5 (Fin.cast hL5_c.symm j))
              ⟨wf0 ⟨eL j, (Finset.mem_filter.mp hm).1⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2.2⟩⟩
            have hwf : ∀ j, Hit3 pd (wf j).1 r2 hr2 b2 (eL j) := fun j => hwf0_h _
            let w : Fin 5 ↪ ↥(Finset.univ \ exclAll : Finset (Fin q)) :=
              ⟨wf, fun a c hac => eL.injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hac ▸ hwf c)).2⟩
            have hb2_m : b2 ∈ ((Finset.univ : Finset (Fin 64)).filter fun x => x ∈ parentBlks s1.b1 ∧ x.val / 8 ≠ b.cTop.val % 8).toList :=
              Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpar, hsame⟩)
            have hL5M : L5 ∈ (Finset.powersetCard 5 L7).toList := Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨hL5_L7, hL5_c⟩)
            unfold extendB2Br7; dsimp only [b, rS, r1] at h13; rw [dif_pos h13]
            exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
                (List.mem_flatMap.mpr ⟨b2, hb2_m, List.mem_flatMap.mpr ⟨⟨L5, hL5M⟩, List.mem_attach _ _,
                  List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩))))))),
              hmk0 fun j => by have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r2 → Hit3 pd (wf j).1 r' hr' b2 (eL j) := by intro r' hr' e; subst e; exact hwf j
                               exact hcast _ _ hr2_eq⟩
        · -- `b2 ∉ parentBlks s1.b1`: all 8 leaves avoid `s1.W1`!
          have hdir8 : ∀ lf : Fin 8, ∃ i : Fin q, i ∉ s1.W1 ∧ Hit3 pd i r2 hr2 b2 lf := fun lf =>
            hdir_adj1 hr21 lf (childBlk_ne_of_not_parent hpar lf)
          let wf0 : Fin 8 → Fin q := fun lf => (hdir8 lf).choose
          have hwf0_1 : ∀ lf, wf0 lf ∉ s1.W1 := fun lf => (hdir8 lf).choose_spec.1
          have hwf0_h : ∀ lf, Hit3 pd (wf0 lf) r2 hr2 b2 lf := fun lf => (hdir8 lf).choose_spec.2
          have hwf0_inj : Function.Injective wf0 := fun a c hac => (hit3_inj_same_row (hwf0_h a) (hac ▸ hwf0_h c)).2
          let goodL : Finset (Fin 8) := Finset.univ.filter fun lf => wf0 lf ∉ exclAll
          by_cases hsame : b2.val / 8 = b.cTop.val % 8
          · -- `b7b`: `L5 ⊆ univ`, `univ \ exclAll`
            have hbad_le3 : (Finset.univ \ goodL).card ≤ 3 := by
              calc (Finset.univ \ goodL).card = ((Finset.univ \ goodL).image wf0).card := (Finset.card_image_of_injective _ hwf0_inj).symm
                _ ≤ (b.starHitsLeaf ⟨b2.val / 8, by omega⟩ ∪ b.topHitsLeaf ⟨b2.val % 8, Nat.mod_lt _ (by decide)⟩).card :=
                    Finset.card_le_card fun i hi => by
                      obtain ⟨lf, hlf, rfl⟩ := Finset.mem_image.mp hi
                      have hmem : wf0 lf ∈ exclAll := by by_contra hn; exact (Finset.mem_sdiff.mp hlf).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
                      rcases Finset.mem_union.mp hmem with hST | h1
                      · rcases Finset.mem_union.mp hST with hS | hT
                        · exact Finset.mem_union_left _ (hmemS_p2 hp2 hS (hwf0_h lf))
                        · exact Finset.mem_union_right _ (hmemT_p2 hp2 hT (hwf0_h lf))
                      · exact absurd h1 (hwf0_1 lf)
                _ ≤ 3 := (Finset.card_union_le _ _).trans (by have := b.card_starHitsLeaf_le_two ⟨b2.val / 8, by omega⟩; have := b.card_topHitsLeaf_le_one ⟨b2.val % 8, Nat.mod_lt _ (by decide)⟩; omega)
            have hgood5 : 5 ≤ goodL.card := by
              have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ goodL)
              rw [Finset.card_univ, Fintype.card_fin] at hc; omega
            obtain ⟨L5, hL5_sub, hL5_c⟩ := Finset.exists_subset_card_eq hgood5
            let eL : Fin 5 ↪ Fin 8 := finsetEmbCastB L5 hL5_c
            let wf : Fin 5 → ↥(Finset.univ \ exclAll : Finset (Fin q)) := fun j =>
              ⟨wf0 (eL j), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hL5_sub (finsetEmb_mem L5 _))).2⟩⟩
            have hwf : ∀ j, Hit3 pd (wf j).1 r2 hr2 b2 (eL j) := fun j => hwf0_h (eL j)
            let w : Fin 5 ↪ ↥(Finset.univ \ exclAll : Finset (Fin q)) :=
              ⟨wf, fun a c hac => eL.injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hac ▸ hwf c)).2⟩
            have hb2_m : b2 ∈ ((Finset.univ : Finset (Fin 64)).filter fun x => x ∉ parentBlks s1.b1 ∧ x.val / 8 = b.cTop.val % 8).toList :=
              Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpar, hsame⟩)
            have hL5M : L5 ∈ (Finset.powersetCard 5 (Finset.univ : Finset (Fin 8))).toList :=
              Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hL5_c⟩)
            unfold extendB2Br7; dsimp only [b, rS, r1] at h13; rw [dif_pos h13]
            exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
                (List.mem_flatMap.mpr ⟨b2, hb2_m, List.mem_flatMap.mpr ⟨⟨L5, hL5M⟩, List.mem_attach _ _,
                  List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩)))))))),
              hmk0 fun j => by have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r2 → Hit3 pd (wf j).1 r' hr' b2 (eL j) := by intro r' hr' e; subst e; exact hwf j
                               exact hcast _ _ hr2_eq⟩
          · -- `b7a`: `L6 ⊆ univ`, `univ \ exclAll`
            have hbad_le2 : (Finset.univ \ goodL).card ≤ 2 := by
              calc (Finset.univ \ goodL).card = ((Finset.univ \ goodL).image wf0).card := (Finset.card_image_of_injective _ hwf0_inj).symm
                _ ≤ (b.starHitsLeaf ⟨b2.val / 8, by omega⟩).card := Finset.card_le_card fun i hi => by
                    obtain ⟨lf, hlf, rfl⟩ := Finset.mem_image.mp hi
                    have hmem : wf0 lf ∈ exclAll := by by_contra hn; exact (Finset.mem_sdiff.mp hlf).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
                    rcases Finset.mem_union.mp hmem with hST | h1
                    · rcases Finset.mem_union.mp hST with hS | hT
                      · exact hmemS_p2 hp2 hS (hwf0_h lf)
                      · exact absurd hT (hnotT_p2 hp2 hsame (hwf0_h lf))
                    · exact absurd h1 (hwf0_1 lf)
                _ ≤ 2 := b.card_starHitsLeaf_le_two _
            have hgood6 : 6 ≤ goodL.card := by
              have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ goodL)
              rw [Finset.card_univ, Fintype.card_fin] at hc; omega
            obtain ⟨L6, hL6_sub, hL6_c⟩ := Finset.exists_subset_card_eq hgood6
            let eL : Fin 6 ↪ Fin 8 := finsetEmbCastB L6 hL6_c
            let wf : Fin 6 → ↥(Finset.univ \ exclAll : Finset (Fin q)) := fun j =>
              ⟨wf0 (eL j), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hL6_sub (finsetEmb_mem L6 _))).2⟩⟩
            have hwf : ∀ j, Hit3 pd (wf j).1 r2 hr2 b2 (eL j) := fun j => hwf0_h (eL j)
            let w : Fin 6 ↪ ↥(Finset.univ \ exclAll : Finset (Fin q)) :=
              ⟨wf, fun a c hac => eL.injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hac ▸ hwf c)).2⟩
            have hb2_m : b2 ∈ ((Finset.univ : Finset (Fin 64)).filter fun x => x ∉ parentBlks s1.b1 ∧ x.val / 8 ≠ b.cTop.val % 8).toList :=
              Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpar, hsame⟩)
            have hL6M : L6 ∈ (Finset.powersetCard 6 (Finset.univ : Finset (Fin 8))).toList :=
              Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hL6_c⟩)
            unfold extendB2Br7; dsimp only [b, rS, r1] at h13; rw [dif_pos h13]
            exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_flatMap.mpr ⟨b2, hb2_m, List.mem_flatMap.mpr ⟨⟨L6, hL6M⟩, List.mem_attach _ _,
                  List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩)))))))),
              hmk0 fun j => by have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r2 → Hit3 pd (wf j).1 r' hr' b2 (eL j) := by intro r' hr' e; subst e; exact hwf j
                               exact hcast _ _ hr2_eq⟩
      · -- Branch 8 (`r2 = rS + 2 ∧ r1 = rS + 4`)
        have hr22 : r2.val + 2 = r1.val := by omega
        let L7 : Finset (Fin 8) := Finset.univ.erase ⟨s1.b1.val / 8, by omega⟩
        have hdir0 := hdir_free (by omega) (by omega)
        by_cases hsame : b2.val / 8 = b.cTop.val % 8
        · -- `b8b`: `addRowWithStarTopE1`!
          let Thit := (b.starHitsLeaf ⟨b2.val / 8, by omega⟩ ∪ b.topHitsLeaf ⟨b2.val % 8, Nat.mod_lt _ (by decide)⟩) \ s1.W1
          have hThit_c : Thit.card ≤ 3 := (Finset.card_le_card Finset.sdiff_subset).trans ((Finset.card_union_le _ _).trans
            (by have := b.card_starHitsLeaf_le_two ⟨b2.val / 8, by omega⟩; have := b.card_topHitsLeaf_le_one ⟨b2.val % 8, Nat.mod_lt _ (by decide)⟩; omega))
          have hdirE : ∀ lf ∈ L7, ∃ i : Fin q, (i ∈ exclAll → i ∈ Thit) ∧
              Hit3 (fun u => (pathToDigits (pf u).path53).1) i ⟨rS.val + 2, by have := r1.isLt; unfold R_MID at *; omega⟩ (by dsimp; omega) b2 lf := fun lf hlf => by
            obtain ⟨i, hi⟩ := hdir0 lf
            have hnot1 : i ∉ s1.W1 := hnot1_m2 hr22 (Finset.mem_erase.mp hlf).1 hi
            refine ⟨i, fun hm => Finset.mem_sdiff.mpr ⟨?_, hnot1⟩, ?_⟩
            · rcases Finset.mem_union.mp hm with hST | h1
              · rcases Finset.mem_union.mp hST with hS | hT
                · exact Finset.mem_union_left _ (hmemS_p2 hp2 hS hi)
                · exact Finset.mem_union_right _ (hmemT_p2 hp2 hT hi)
              · exact absurd h1 hnot1
            · have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r2 → Hit3 pd i r' hr' b2 lf := by intro r' hr' e; subst e; exact hi
              exact hcast _ _ hr2_eq
          obtain ⟨we, hwe_in, hwe_hit⟩ := exists_addRowWithStarTopE1 pf s1 hs1_hit
            ⟨rS.val + 2, by have := r1.isLt; unfold R_MID at *; omega⟩ (by dsimp; omega) (by dsimp; omega)
            (fun h => by have := congrArg Fin.val h; dsimp at this; omega) (by dsimp; omega)
            b2 L7 (by simp [L7]) exclAll Thit
            (Finset.sdiff_subset.trans ((Finset.union_subset_union (b.starHitsLeaf_sub _) (b.topHitsLeaf_sub _)).trans Finset.subset_union_left))
            (hcrossB2_All s1 _) (fun i hi => hP2_disjB2 s1 _ rfl i (Finset.mem_sdiff.mp hi).2) hThit_c hdirE
          have hb2_m : b2 ∈ ((Finset.univ : Finset (Fin 64)).filter fun x => x.val / 8 = b.cTop.val % 8).toList :=
            Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame⟩)
          unfold extendB2Br8; dsimp only [b, rS, r1] at h14; rw [dif_pos h14]
          exact ⟨we, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b2, hb2_m, hwe_in⟩))))), hwe_hit⟩
        · -- `b8a`: `b2 / 8 ≠ cTop % 8` (`L5 ⊆ L7`, `univ \ exclAll`)
          let wf0 : Fin 8 → Fin q := fun lf => (hdir0 lf).choose
          have hwf0_h : ∀ lf, Hit3 pd (wf0 lf) r2 hr2 b2 lf := fun lf => (hdir0 lf).choose_spec
          have hwf0_inj : Function.Injective wf0 := fun a c hac => (hit3_inj_same_row (hwf0_h a) (hac ▸ hwf0_h c)).2
          let goodL : Finset (Fin 8) := L7.filter fun lf => wf0 lf ∉ exclAll
          have hbad_le2 : (L7 \ goodL).card ≤ 2 := by
            calc (L7 \ goodL).card = ((L7 \ goodL).image wf0).card := (Finset.card_image_of_injective _ hwf0_inj).symm
              _ ≤ (b.starHitsLeaf ⟨b2.val / 8, by omega⟩).card := Finset.card_le_card fun i hi => by
                  obtain ⟨lf, hlf, rfl⟩ := Finset.mem_image.mp hi
                  have hlfL := (Finset.mem_sdiff.mp hlf).1
                  have hmem : wf0 lf ∈ exclAll := by by_contra hn; exact (Finset.mem_sdiff.mp hlf).2 (Finset.mem_filter.mpr ⟨hlfL, hn⟩)
                  rcases Finset.mem_union.mp hmem with hST | h1
                  · rcases Finset.mem_union.mp hST with hS | hT
                    · exact hmemS_p2 hp2 hS (hwf0_h lf)
                    · exact absurd hT (hnotT_p2 hp2 hsame (hwf0_h lf))
                  · exact absurd h1 (hnot1_m2 hr22 (Finset.mem_erase.mp hlfL).1 (hwf0_h lf))
              _ ≤ 2 := b.card_starHitsLeaf_le_two _
          have hgood5 : 5 ≤ goodL.card := by
            have hsub : goodL ⊆ L7 := Finset.filter_subset _ _
            have hc := Finset.card_sdiff_add_card_eq_card hsub
            have hL7c : L7.card = 7 := by simp [L7]
            omega
          obtain ⟨L5, hL5_sub, hL5_c⟩ := Finset.exists_subset_card_eq hgood5
          have hL5_L7 : L5 ⊆ L7 := hL5_sub.trans (Finset.filter_subset _ _)
          let eL : Fin 5 ↪ Fin 8 := finsetEmbCastB L5 hL5_c
          let wf : Fin 5 → ↥(Finset.univ \ exclAll : Finset (Fin q)) := fun j =>
            ⟨wf0 (eL j), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hL5_sub (finsetEmb_mem L5 _))).2⟩⟩
          have hwf : ∀ j, Hit3 pd (wf j).1 r2 hr2 b2 (eL j) := fun j => hwf0_h (eL j)
          let w : Fin 5 ↪ ↥(Finset.univ \ exclAll : Finset (Fin q)) :=
            ⟨wf, fun a c hac => eL.injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hac ▸ hwf c)).2⟩
          have hb2_m : b2 ∈ ((Finset.univ : Finset (Fin 64)).filter fun x => x.val / 8 ≠ b.cTop.val % 8).toList :=
            Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame⟩)
          have hL5M : L5 ∈ (Finset.powersetCard 5 L7).toList := Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨hL5_L7, hL5_c⟩)
          unfold extendB2Br8; dsimp only [b, rS, r1] at h14; rw [dif_pos h14]
          exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_append_left _
              (List.mem_flatMap.mpr ⟨b2, hb2_m, List.mem_flatMap.mpr ⟨⟨L5, hL5M⟩, List.mem_attach _ _,
                List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩))))),
            hmk0 fun j => by have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r2 → Hit3 pd (wf j).1 r' hr' b2 (eL j) := by intro r' hr' e; subst e; exact hwf j
                             exact hcast _ _ hr2_eq⟩
      · -- Branch 6 (`r2 = rS + 2 ∧ rS + 5 ≤ r1`)
        have hdir0 := hdir_free (by omega) (by omega)
        let wf0 : Fin 8 → Fin q := fun lf => (hdir0 lf).choose
        have hwf0_h : ∀ lf, Hit3 pd (wf0 lf) r2 hr2 b2 lf := fun lf => (hdir0 lf).choose_spec
        have hwf0_inj : Function.Injective wf0 := fun a c hac => (hit3_inj_same_row (hwf0_h a) (hac ▸ hwf0_h c)).2
        let goodL : Finset (Fin 8) := Finset.univ.filter fun lf => wf0 lf ∉ exclST
        by_cases hsame : b2.val / 8 = b.cTop.val % 8
        · have hbad_le3 : (Finset.univ \ goodL).card ≤ 3 := by
            calc (Finset.univ \ goodL).card = ((Finset.univ \ goodL).image wf0).card := (Finset.card_image_of_injective _ hwf0_inj).symm
              _ ≤ (b.starHitsLeaf ⟨b2.val / 8, by omega⟩ ∪ b.topHitsLeaf ⟨b2.val % 8, Nat.mod_lt _ (by decide)⟩).card :=
                  Finset.card_le_card fun i hi => by
                    obtain ⟨lf, hlf, rfl⟩ := Finset.mem_image.mp hi
                    have hmem : wf0 lf ∈ exclST := by by_contra hn; exact (Finset.mem_sdiff.mp hlf).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
                    rcases Finset.mem_union.mp hmem with hS | hT
                    · exact Finset.mem_union_left _ (hmemS_p2 hp2 hS (hwf0_h lf))
                    · exact Finset.mem_union_right _ (hmemT_p2 hp2 hT (hwf0_h lf))
              _ ≤ 3 := (Finset.card_union_le _ _).trans (by have := b.card_starHitsLeaf_le_two ⟨b2.val / 8, by omega⟩; have := b.card_topHitsLeaf_le_one ⟨b2.val % 8, Nat.mod_lt _ (by decide)⟩; omega)
          have hgood5 : 5 ≤ goodL.card := by
            have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ goodL)
            rw [Finset.card_univ, Fintype.card_fin] at hc; omega
          obtain ⟨L5, hL5_sub, hL5_c⟩ := Finset.exists_subset_card_eq hgood5
          let eL : Fin 5 ↪ Fin 8 := finsetEmbCastB L5 hL5_c
          let wf : Fin 5 → ↥(Finset.univ \ exclST : Finset (Fin q)) := fun j =>
            ⟨wf0 (eL j), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hL5_sub (finsetEmb_mem L5 _))).2⟩⟩
          have hwf : ∀ j, Hit3 pd (wf j).1 r2 hr2 b2 (eL j) := fun j => hwf0_h (eL j)
          let w : Fin 5 ↪ ↥(Finset.univ \ exclST : Finset (Fin q)) :=
            ⟨wf, fun a c hac => eL.injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hac ▸ hwf c)).2⟩
          have hb2_m : b2 ∈ ((Finset.univ : Finset (Fin 64)).filter fun x => x.val / 8 = b.cTop.val % 8).toList :=
            Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame⟩)
          have hL5M : L5 ∈ (Finset.powersetCard 5 (Finset.univ : Finset (Fin 8))).toList :=
            Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hL5_c⟩)
          unfold extendB2Br6; dsimp only [b, rS, r1] at h15; rw [dif_pos h15]
          exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨b2, hb2_m, List.mem_flatMap.mpr ⟨⟨L5, hL5M⟩, List.mem_attach _ _,
                List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩))))))),
            hmk0 fun j => by have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r2 → Hit3 pd (wf j).1 r' hr' b2 (eL j) := by intro r' hr' e; subst e; exact hwf j
                             exact hcast _ _ hr2_eq⟩
        · have hbad_le2 : (Finset.univ \ goodL).card ≤ 2 := by
            calc (Finset.univ \ goodL).card = ((Finset.univ \ goodL).image wf0).card := (Finset.card_image_of_injective _ hwf0_inj).symm
              _ ≤ (b.starHitsLeaf ⟨b2.val / 8, by omega⟩).card := Finset.card_le_card fun i hi => by
                  obtain ⟨lf, hlf, rfl⟩ := Finset.mem_image.mp hi
                  have hmem : wf0 lf ∈ exclST := by by_contra hn; exact (Finset.mem_sdiff.mp hlf).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
                  rcases Finset.mem_union.mp hmem with hS | hT
                  · exact hmemS_p2 hp2 hS (hwf0_h lf)
                  · exact absurd hT (hnotT_p2 hp2 hsame (hwf0_h lf))
              _ ≤ 2 := b.card_starHitsLeaf_le_two _
          have hgood6 : 6 ≤ goodL.card := by
            have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ goodL)
            rw [Finset.card_univ, Fintype.card_fin] at hc; omega
          obtain ⟨L6, hL6_sub, hL6_c⟩ := Finset.exists_subset_card_eq hgood6
          let eL : Fin 6 ↪ Fin 8 := finsetEmbCastB L6 hL6_c
          let wf : Fin 6 → ↥(Finset.univ \ exclST : Finset (Fin q)) := fun j =>
            ⟨wf0 (eL j), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hL6_sub (finsetEmb_mem L6 _))).2⟩⟩
          have hwf : ∀ j, Hit3 pd (wf j).1 r2 hr2 b2 (eL j) := fun j => hwf0_h (eL j)
          let w : Fin 6 ↪ ↥(Finset.univ \ exclST : Finset (Fin q)) :=
            ⟨wf, fun a c hac => eL.injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hac ▸ hwf c)).2⟩
          have hb2_m : b2 ∈ ((Finset.univ : Finset (Fin 64)).filter fun x => x.val / 8 ≠ b.cTop.val % 8).toList :=
            Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame⟩)
          have hL6M : L6 ∈ (Finset.powersetCard 6 (Finset.univ : Finset (Fin 8))).toList :=
            Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hL6_c⟩)
          unfold extendB2Br6; dsimp only [b, rS, r1] at h15; rw [dif_pos h15]
          exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
              (List.mem_flatMap.mpr ⟨b2, hb2_m, List.mem_flatMap.mpr ⟨⟨L6, hL6M⟩, List.mem_attach _ _,
                List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩))))))),
            hmk0 fun j => by have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r2 → Hit3 pd (wf j).1 r' hr' b2 (eL j) := by intro r' hr' e; subst e; exact hwf j
                             exact hcast _ _ hr2_eq⟩
    · -- Branches 9, 10, 11 (`r2 = rS + 3`, so `r1 = rS + 4 ∨ r1 = rS + 5 ∨ rS + 6 ≤ r1`)
      have hr1_cases : r1.val = rS.val + 4 ∨ r1.val = rS.val + 5 ∨ rS.val + 6 ≤ r1.val := by omega
      have hr2_eq : (⟨rS.val + 3, by have := r1.isLt; unfold R_MID at *; omega⟩ : Fin R_MID) = r2 := Fin.ext hp3.symm
      rcases hr1_cases with h14 | h15 | h16
      · -- Branch 10 (`r2 = rS + 3 ∧ r1 = rS + 4`)
        have hr21 : r2.val + 1 = r1.val := by omega
        by_cases hpar : b2 ∈ parentBlks s1.b1
        · let L7 : Finset (Fin 8) := Finset.univ.erase ⟨s1.b1.val % 8, Nat.mod_lt _ (by decide)⟩
          let Thit := b.topHitsLeaf ⟨b2.val / 8, by omega⟩ \ s1.W1
          have hThit_c : Thit.card ≤ 1 := (Finset.card_le_card Finset.sdiff_subset).trans (b.card_topHitsLeaf_le_one _)
          have hdirE : ∀ lf ∈ L7, ∃ i : Fin q, (i ∈ exclT1 → i ∈ Thit) ∧
              Hit3 (fun u => (pathToDigits (pf u).path53).1) i ⟨rS.val + 3, by have := r1.isLt; unfold R_MID at *; omega⟩ (by dsimp; omega) b2 lf := fun lf hlf => by
            obtain ⟨i, hnot1, hi⟩ := hdir_adj1 hr21 lf fun hch => (Finset.mem_erase.mp hlf).1 ((childBlk_eq_iff_of_parent hpar lf).mp hch)
            refine ⟨i, fun hm => Finset.mem_sdiff.mpr ⟨?_, hnot1⟩, ?_⟩
            · rcases Finset.mem_union.mp hm with hT | h1
              · exact hmemT_p3 hp3 hT hi
              · exact absurd h1 hnot1
            · have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r2 → Hit3 pd i r' hr' b2 lf := by intro r' hr' e; subst e; exact hi
              exact hcast _ _ hr2_eq
          obtain ⟨we, hwe_in, hwe_hit⟩ := exists_addRowWithTopE2 pf s1 hs1_hit
            ⟨rS.val + 3, by have := r1.isLt; unfold R_MID at *; omega⟩ (by dsimp; omega) (by dsimp; omega)
            (fun h => by have := congrArg Fin.val h; dsimp at this; omega) (by dsimp; omega)
            b2 L7 (by simp [L7]) exclT1 Thit
            (Finset.sdiff_subset.trans ((b.topHitsLeaf_sub _).trans Finset.subset_union_left))
            (hcrossB2_T1 s1 _ (by dsimp; omega)) (fun i hi => hP3_disjB2 s1 _ rfl i (Finset.mem_sdiff.mp hi).2) hThit_c hdirE
          unfold extendB2Br10; dsimp only [b, rS, r1] at h14; rw [dif_pos h14]
          exact ⟨we, List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨b2, Finset.mem_toList.mpr hpar, hwe_in⟩))), hwe_hit⟩
        · have hdir8 : ∀ lf : Fin 8, ∃ i : Fin q, i ∉ s1.W1 ∧ Hit3 pd i r2 hr2 b2 lf := fun lf =>
            hdir_adj1 hr21 lf (childBlk_ne_of_not_parent hpar lf)
          let wf0 : Fin 8 → Fin q := fun lf => (hdir8 lf).choose
          have hwf0_1 : ∀ lf, wf0 lf ∉ s1.W1 := fun lf => (hdir8 lf).choose_spec.1
          have hwf0_h : ∀ lf, Hit3 pd (wf0 lf) r2 hr2 b2 lf := fun lf => (hdir8 lf).choose_spec.2
          have hwf0_inj : Function.Injective wf0 := fun a c hac => (hit3_inj_same_row (hwf0_h a) (hac ▸ hwf0_h c)).2
          let goodL : Finset (Fin 8) := Finset.univ.filter fun lf => wf0 lf ∉ exclT1
          have hbad_le1 : (Finset.univ \ goodL).card ≤ 1 := by
            calc (Finset.univ \ goodL).card = ((Finset.univ \ goodL).image wf0).card := (Finset.card_image_of_injective _ hwf0_inj).symm
              _ ≤ (b.topHitsLeaf ⟨b2.val / 8, by omega⟩).card := Finset.card_le_card fun i hi => by
                  obtain ⟨lf, hlf, rfl⟩ := Finset.mem_image.mp hi
                  have hmem : wf0 lf ∈ exclT1 := by by_contra hn; exact (Finset.mem_sdiff.mp hlf).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
                  rcases Finset.mem_union.mp hmem with hT | h1
                  · exact hmemT_p3 hp3 hT (hwf0_h lf)
                  · exact absurd h1 (hwf0_1 lf)
              _ ≤ 1 := b.card_topHitsLeaf_le_one _
          have hgood7 : 7 ≤ goodL.card := by
            have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ goodL)
            rw [Finset.card_univ, Fintype.card_fin] at hc; omega
          obtain ⟨L7, hL7_sub, hL7_c⟩ := Finset.exists_subset_card_eq hgood7
          let eL : Fin 7 ↪ Fin 8 := finsetEmbCastB L7 hL7_c
          let wf : Fin 7 → ↥(Finset.univ \ exclT1 : Finset (Fin q)) := fun j =>
            ⟨wf0 (eL j), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hL7_sub (finsetEmb_mem L7 _))).2⟩⟩
          have hwf : ∀ j, Hit3 pd (wf j).1 r2 hr2 b2 (eL j) := fun j => hwf0_h (eL j)
          let w : Fin 7 ↪ ↥(Finset.univ \ exclT1 : Finset (Fin q)) :=
            ⟨wf, fun a c hac => eL.injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hac ▸ hwf c)).2⟩
          have hL7M : L7 ∈ (Finset.powersetCard 7 (Finset.univ : Finset (Fin 8))).toList :=
            Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hL7_c⟩)
          unfold extendB2Br10; dsimp only [b, rS, r1] at h14; rw [dif_pos h14]
          exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨b2, Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpar⟩),
              List.mem_flatMap.mpr ⟨⟨L7, hL7M⟩, List.mem_attach _ _,
                List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩))),
            hmk0 fun j => by have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r2 → Hit3 pd (wf j).1 r' hr' b2 (eL j) := by intro r' hr' e; subst e; exact hwf j
                             exact hcast _ _ hr2_eq⟩
      · -- Branch 11 (`r2 = rS + 3 ∧ r1 = rS + 5`)
        have hr22 : r2.val + 2 = r1.val := by omega
        let L7 : Finset (Fin 8) := Finset.univ.erase ⟨s1.b1.val / 8, by omega⟩
        let Thit := b.topHitsLeaf ⟨b2.val / 8, by omega⟩ \ s1.W1
        have hThit_c : Thit.card ≤ 1 := (Finset.card_le_card Finset.sdiff_subset).trans (b.card_topHitsLeaf_le_one _)
        have hdir0 := hdir_free (by omega) (by omega)
        have hdirE : ∀ lf ∈ L7, ∃ i : Fin q, (i ∈ exclT1 → i ∈ Thit) ∧
            Hit3 (fun u => (pathToDigits (pf u).path53).1) i ⟨rS.val + 3, by have := r1.isLt; unfold R_MID at *; omega⟩ (by dsimp; omega) b2 lf := fun lf hlf => by
          obtain ⟨i, hi⟩ := hdir0 lf
          have hnot1 : i ∉ s1.W1 := hnot1_m2 hr22 (Finset.mem_erase.mp hlf).1 hi
          refine ⟨i, fun hm => Finset.mem_sdiff.mpr ⟨?_, hnot1⟩, ?_⟩
          · rcases Finset.mem_union.mp hm with hT | h1
            · exact hmemT_p3 hp3 hT hi
            · exact absurd h1 hnot1
          · have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r2 → Hit3 pd i r' hr' b2 lf := by intro r' hr' e; subst e; exact hi
            exact hcast _ _ hr2_eq
        obtain ⟨we, hwe_in, hwe_hit⟩ := exists_addRowWithTopE2 pf s1 hs1_hit
          ⟨rS.val + 3, by have := r1.isLt; unfold R_MID at *; omega⟩ (by dsimp; omega) (by dsimp; omega)
          (fun h => by have := congrArg Fin.val h; dsimp at this; omega) (by dsimp; omega)
          b2 L7 (by simp [L7]) exclT1 Thit
          (Finset.sdiff_subset.trans ((b.topHitsLeaf_sub _).trans Finset.subset_union_left))
          (hcrossB2_T1 s1 _ (by dsimp; omega)) (fun i hi => hP3_disjB2 s1 _ rfl i (Finset.mem_sdiff.mp hi).2) hThit_c hdirE
        unfold extendB2Br11; dsimp only [b, rS, r1] at h15; rw [dif_pos h15]
        exact ⟨we, List.mem_append_right _ (List.mem_flatMap.mpr ⟨b2, (by simp only [Finset.mem_toList, Finset.mem_univ]), hwe_in⟩), hwe_hit⟩
      · -- Branch 9 (`r2 = rS + 3 ∧ rS + 6 ≤ r1`)
        have hdir0 := hdir_free (by omega) (by omega)
        let wf0 : Fin 8 → Fin q := fun lf => (hdir0 lf).choose
        have hwf0_h : ∀ lf, Hit3 pd (wf0 lf) r2 hr2 b2 lf := fun lf => (hdir0 lf).choose_spec
        have hwf0_inj : Function.Injective wf0 := fun a c hac => (hit3_inj_same_row (hwf0_h a) (hac ▸ hwf0_h c)).2
        let goodL : Finset (Fin 8) := Finset.univ.filter fun lf => wf0 lf ∉ b.Wtop
        have hbad_le1 : (Finset.univ \ goodL).card ≤ 1 := by
          calc (Finset.univ \ goodL).card = ((Finset.univ \ goodL).image wf0).card := (Finset.card_image_of_injective _ hwf0_inj).symm
            _ ≤ (b.topHitsLeaf ⟨b2.val / 8, by omega⟩).card := Finset.card_le_card fun i hi => by
                obtain ⟨lf, hlf, rfl⟩ := Finset.mem_image.mp hi
                have hmem : wf0 lf ∈ b.Wtop := by by_contra hn; exact (Finset.mem_sdiff.mp hlf).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
                exact hmemT_p3 hp3 hmem (hwf0_h lf)
            _ ≤ 1 := b.card_topHitsLeaf_le_one _
        have hgood7 : 7 ≤ goodL.card := by
          have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ goodL)
          rw [Finset.card_univ, Fintype.card_fin] at hc; omega
        obtain ⟨L7, hL7_sub, hL7_c⟩ := Finset.exists_subset_card_eq hgood7
        let eL : Fin 7 ↪ Fin 8 := finsetEmbCastB L7 hL7_c
        let wf : Fin 7 → ↥(Finset.univ \ b.Wtop : Finset (Fin q)) := fun j =>
          ⟨wf0 (eL j), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hL7_sub (finsetEmb_mem L7 _))).2⟩⟩
        have hwf : ∀ j, Hit3 pd (wf j).1 r2 hr2 b2 (eL j) := fun j => hwf0_h (eL j)
        let w : Fin 7 ↪ ↥(Finset.univ \ b.Wtop : Finset (Fin q)) :=
          ⟨wf, fun a c hac => eL.injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hac ▸ hwf c)).2⟩
        have hL7M : L7 ∈ (Finset.powersetCard 7 (Finset.univ : Finset (Fin 8))).toList :=
          Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hL7_c⟩)
        unfold extendB2Br9; dsimp only [b, rS, r1] at h16; rw [dif_pos h16]
        exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b2, (by simp only [Finset.mem_toList, Finset.mem_univ]),
            List.mem_flatMap.mpr ⟨⟨L7, hL7M⟩, List.mem_attach _ _,
              List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩))),
          hmk0 fun j => by have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r2 → Hit3 pd (wf j).1 r' hr' b2 (eL j) := by intro r' hr' e; subst e; exact hwf j
                           exact hcast _ _ hr2_eq⟩

/-- **Subcase `E_sr2_B2` (`e ≥ 2` Extra Closed Rows)**: `≤ pSrB * fExtB * fExtB * qLf`! -/
theorem uc_sr2_b2_bound (q : Nat) (hq : q ≤ 84) :
    expectedValue (sampleList bodyDist q) (fun P => ind (E_sr2_B2 P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal (((pSrB_q q * fExtB_q q * fExtB_q q * qLfRat q : ℚ) : ℝ)) := by
  classical
  let listB1 : List (SR2B1 q) := (baseBList q).attach.flatMap fun ⟨b, hb⟩ => extendB1 b (baseBList_hasTop_true hb)
  let listB2 : List (WeightedExtra q) := listB1.flatMap extendB2
  have hB2_nn : 0 ≤ pSrB_q q * fExtB_q q * fExtB_q q :=
    mul_nonneg (mul_nonneg (pSrB_q_nonneg q) (fExtB_q_nonneg q)) (fExtB_q_nonneg q)
  refine ev_ind_cfun_le_mul_qLf_digits E_sr2_B2
    (fun g => ∃ we ∈ listB2, we.hit g) hB2_nn ?_ ?_
  · intro pf hB2
    rcases hB2 with ⟨⟨hall, rS, hrS, h2, hle1, ⟨hrS1_lt, hcTop1⟩⟩, hcard⟩
    let rTop : Fin R_MID := ⟨rS.val + 1, hrS1_lt⟩
    obtain ⟨cTop, hcTop_eq⟩ := Finset.card_eq_one.mp hcTop1
    obtain ⟨b, hb_in, hb_r, hb_B, hb_c, hb_hit, hb_Wstar, hb_Wtop⟩ :=
      exists_baseB_of_row pf rS hrS hrS1_lt h2 cTop hcTop_eq
        (fun hr2 => hle1 ⟨rS.val + 2, hr2⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega))
    have hb_B' : b.hasTop = true := baseBList_hasTop_true hb_in
    let extra : Finset (Fin R_MID) := (closedRows (List.ofFn pf) \ {rS, rTop})
    have hrS_m : rS ∈ closedRows (List.ofFn pf) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega)⟩
    have hrT_m : rTop ∈ closedRows (List.ofFn pf) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcTop_eq]; simp⟩
    have hsub2 : ({rS, rTop} : Finset (Fin R_MID)) ⊆ closedRows (List.ofFn pf) := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl; exact hrS_m; exact hrT_m
    have hne_ST : rS ≠ rTop := fun h => by have := congrArg Fin.val h; dsimp [rTop] at this; omega
    have hextra_c : 2 ≤ extra.card := by
      rw [Finset.card_sdiff_of_subset hsub2, Finset.card_pair hne_ST]; omega
    have hextra_ne : extra.Nonempty := Finset.card_pos.mp (by omega)
    let r1 : Fin R_MID := extra.max' hextra_ne
    have hr1_m : r1 ∈ extra := Finset.max'_mem extra hextra_ne
    have hr1_max : ∀ r ∈ extra, r.val ≤ r1.val := fun r hr => Finset.le_max' extra r hr
    let extra1 := extra.erase r1
    have hextra1_ne : extra1.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hr1_m]; omega)
    let r2 : Fin R_MID := extra1.max' hextra1_ne
    have hr2_m : r2 ∈ extra1 := Finset.max'_mem extra1 hextra1_ne
    have hr2_max : ∀ r ∈ extra1, r.val ≤ r2.val := fun r hr => Finset.le_max' extra1 r hr
    have hr2_ex : r2 ∈ extra := (Finset.mem_erase.mp hr2_m).2
    have hr2_lt_r1 : r2.val < r1.val := by
      have hne : r2 ≠ r1 := (Finset.mem_erase.mp hr2_m).1
      have hle : r2.val ≤ r1.val := hr1_max r2 hr2_ex
      exact Nat.lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
    have hr_props : ∀ r ∈ extra, r ≠ rS ∧ r.val ≠ rS.val + 1 ∧ (closedBlocksAt (List.ofFn pf) r).card = 1 := fun r hr => by
      have hr_cl := (Finset.mem_sdiff.mp hr).1
      have hr_not := (Finset.mem_sdiff.mp hr).2
      have hneS : r ≠ rS := fun h => hr_not (by simp [h])
      have hneT : r ≠ rTop := fun h => hr_not (by simp [h])
      have hne1 : r.val ≠ rS.val + 1 := fun h => hneT (Fin.ext h)
      have hpos : 1 ≤ (closedBlocksAt (List.ofFn pf) r).card := Finset.card_pos.mpr (Finset.mem_filter.mp hr_cl).2
      have hle : (closedBlocksAt (List.ofFn pf) r).card ≤ 1 := hle1 r hneS
      exact ⟨hneS, hne1, by omega⟩
    have ⟨hr1_neS, hr1_ne1, hr1_c1⟩ := hr_props r1 hr1_m
    have ⟨hr2_neS, hr2_ne1, hr2_c1⟩ := hr_props r2 hr2_ex
    obtain ⟨b1, hb1_eq⟩ := Finset.card_eq_one.mp hr1_c1
    obtain ⟨b2, hb2_eq⟩ := Finset.card_eq_one.mp hr2_c1
    have hb1_cl : ClosedBlock (List.ofFn pf) r1 b1 := (Finset.mem_filter.mp (hb1_eq ▸ Finset.mem_singleton_self b1)).2
    have hb2_cl : ClosedBlock (List.ofFn pf) r2 b2 := (Finset.mem_filter.mp (hb2_eq ▸ Finset.mem_singleton_self b2)).2
    have huncl1 : ∀ hr1' : r1.val + 1 < R_MID, r1.val + 1 ≠ rS.val → closedBlocksAt (List.ofFn pf) ⟨r1.val + 1, hr1'⟩ = ∅ := by
      intro hr1' hneS
      by_contra hne
      have hm : (⟨r1.val + 1, hr1'⟩ : Fin R_MID) ∈ closedRows (List.ofFn pf) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.nonempty_iff_ne_empty.mpr hne⟩
      have hne_rS : (⟨r1.val + 1, hr1'⟩ : Fin R_MID) ≠ rS := fun h => hneS (congrArg Fin.val h)
      have hne_rT : (⟨r1.val + 1, hr1'⟩ : Fin R_MID) ≠ rTop := fun h => by
        have hv := congrArg Fin.val h; dsimp [rTop] at hv; exact hr1_neS (Fin.ext (by omega))
      have hex : (⟨r1.val + 1, hr1'⟩ : Fin R_MID) ∈ extra :=
        Finset.mem_sdiff.mpr ⟨hm, by simp [hne_rS, hne_rT]⟩
      have := hr1_max _ hex; dsimp at this; omega
    have huncl2 : ∀ hr2' : r2.val + 1 < R_MID, r2.val + 1 ≠ rS.val → r2.val + 1 ≠ r1.val →
        closedBlocksAt (List.ofFn pf) ⟨r2.val + 1, hr2'⟩ = ∅ := by
      intro hr2' hneS hne1
      by_contra hne
      have hm : (⟨r2.val + 1, hr2'⟩ : Fin R_MID) ∈ closedRows (List.ofFn pf) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.nonempty_iff_ne_empty.mpr hne⟩
      have hne_rS : (⟨r2.val + 1, hr2'⟩ : Fin R_MID) ≠ rS := fun h => hneS (congrArg Fin.val h)
      have hne_rT : (⟨r2.val + 1, hr2'⟩ : Fin R_MID) ≠ rTop := fun h => by
        have hv := congrArg Fin.val h; dsimp [rTop] at hv; exact hr2_neS (Fin.ext (by omega))
      have hne_r1 : (⟨r2.val + 1, hr2'⟩ : Fin R_MID) ≠ r1 := fun h => hne1 (congrArg Fin.val h)
      have hex1 : (⟨r2.val + 1, hr2'⟩ : Fin R_MID) ∈ extra1 :=
        Finset.mem_erase.mpr ⟨hne_r1, Finset.mem_sdiff.mpr ⟨hm, by simp [hne_rS, hne_rT]⟩⟩
      have := hr2_max _ hex1; dsimp at this; omega
    have hb_Wstar' : ∀ i ∈ b.Wstar, ∃ b0 ∈ b.bStar, ∃ lf : Fin 8,
        Hit3 (fun u => (pathToDigits (pf u).path53).1) i b.rStar b.hrStar b0 lf := fun i hi => by
      obtain ⟨b0, hb0, lf, hh⟩ := hb_Wstar i hi
      refine ⟨b0, hb_B ▸ hb0, lf, ?_⟩
      have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = rS →
          Hit3 (fun u => (pathToDigits (pf u).path53).1) i r' hr' b0 lf := by intro r' hr' e; subst e; exact hh
      exact hcast b.rStar b.hrStar hb_r
    have hb_Wtop' : ∀ i ∈ b.Wtop, ∃ lf : Fin 8,
        Hit3 (fun u => (pathToDigits (pf u).path53).1) i ⟨b.rStar.val + 1, b.hrTop hb_B'⟩ (by dsimp; omega) b.cTop lf := fun i hi => by
      obtain ⟨lf, hh⟩ := hb_Wtop i hi
      have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val) (bk : Fin 64), r' = rTop → bk = cTop →
          Hit3 (fun u => (pathToDigits (pf u).path53).1) i r' hr' bk lf := by intro r' hr' bk e1 e2; subst e1; subst e2; exact hh
      exact ⟨lf, hcast _ _ b.cTop (Fin.ext (by dsimp [rTop]; rw [hb_r])) hb_c⟩
    obtain ⟨s1, hs1_in, hs1_r1, hs1_b1, hs1_hit, hs1_W1⟩ :=
      exists_extendB1_of_row pf b hb_in hb_hit hb_Wstar' hb_Wtop'
        r1 hb1_cl.1 (by rw [hb_r]; exact hr1_neS) (by rw [hb_r]; exact hr1_ne1)
        b1 hb1_cl (by rw [hb_r, hb_B]) (by rw [hb_r]; exact huncl1)
    have hs1_base : s1.base = b := by
      unfold extendB1 at hs1_in
      simp only [List.mem_append] at hs1_in
      rcases hs1_in with (((h1 | h2) | h3) | h4) | h5
      · simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at h1
        rcases h1 with ⟨_, _, _, _, _, _, rfl⟩; rfl
      · split_ifs at h2; · simp only [List.mem_flatMap, List.mem_map] at h2; rcases h2 with ⟨_, _, _, _, rfl⟩; rfl
        · simp at h2
      · split_ifs at h3; · simp only [List.mem_flatMap, List.mem_map] at h3; rcases h3 with ⟨_, _, _, _, rfl⟩; rfl
        · simp at h3
      · split_ifs at h4
        · rcases List.mem_append.mp h4 with hd | hs
          · simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at hd
            rcases hd with ⟨_, _, _, _, _, _, rfl⟩; rfl
          · simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at hs
            rcases hs with ⟨_, _, _, _, _, _, rfl⟩; rfl
        · simp at h4
      · split_ifs at h5
        · simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at h5
          rcases h5 with ⟨_, _, _, _, _, _, rfl⟩; rfl
        · simp at h5
    have hs1_W1' : ∀ i ∈ s1.W1, ∃ lf : Fin 8,
        Hit3 (fun u => (pathToDigits (pf u).path53).1) i s1.r1 s1.hr1 s1.b1 lf := fun i hi => by
      obtain ⟨lf, hh⟩ := hs1_W1 i hi
      have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val) (bk : Fin 64), r' = r1 → bk = b1 →
          Hit3 (fun u => (pathToDigits (pf u).path53).1) i r' hr' bk lf := by intro r' hr' bk e1 e2; subst e1; subst e2; exact hh
      exact ⟨lf, hcast s1.r1 s1.hr1 s1.b1 hs1_r1 hs1_b1⟩
    obtain ⟨we, hwe_in, hwe_hit⟩ :=
      exists_extendB2_of_row pf s1 (by rw [hs1_base]; exact hb_in)
        (by rw [hs1_base]; exact hb_hit) hs1_hit
        (by rw [hs1_base]; exact hb_Wstar')
        (fun i hi => by
          have hcast : ∀ (b' : SR2Base q) (hB' : b'.hasTop = true), b' = b →
              i ∈ b'.Wtop → ∃ lf : Fin 8, Hit3 (fun u => (pathToDigits (pf u).path53).1) i ⟨b'.rStar.val + 1, b'.hrTop hB'⟩ (by dsimp; omega) b'.cTop lf := by
            intro b' hB' heq hi'; subst heq; exact hb_Wtop' i hi'
          exact hcast s1.base s1.hbase_B hs1_base hi) hs1_W1'
        r2 hb2_cl.1 (by rw [hs1_r1]; exact hr2_lt_r1) (by rw [hs1_base, hb_r]; exact hr2_neS)
        (by rw [hs1_base, hb_r]; exact hr2_ne1) b2 hb2_cl
        (by rw [hs1_base, hb_r, hb_B]) (by rw [hs1_r1, hs1_b1]; exact hb1_eq)
        (by rw [hs1_base, hb_r, hs1_r1]; exact huncl2)
    exact ⟨we, List.mem_flatMap.mpr ⟨s1, List.mem_flatMap.mpr ⟨⟨b, hb_in⟩, List.mem_attach _ _, hs1_in⟩, hwe_in⟩, hwe_hit⟩
  · refine (avgPi_exists_we_le listB2).trans ?_
    have h1 := sr2_sum_list_wt_bind listB1 extendB2 SR2B1.wt WeightedExtra.wt (fExtB_q q)
      (fun s1 _ => sum_extendB2_wt_le hq s1)
    have hB1_wt : (listB1.map SR2B1.wt).sum ≤ pSrB_q q * fExtB_q q := by
      have h2 := sr2_sum_list_wt_bind (baseBList q).attach (fun x => extendB1 x.1 (baseBList_hasTop_true x.2))
        (fun x => x.1.wt) SR2B1.wt (fExtB_q q) (fun x _ => sum_extendB1_wt_le hq x.1 (baseBList_hasTop_true x.2))
      have hmap : ((baseBList q).attach.map fun x => x.1.wt) = (baseBList q).map SR2Base.wt := by
        simp only [List.map_attach_eq_pmap, List.pmap_eq_map]
      rw [hmap] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right (sum_baseBList_wt_le hq) (fExtB_q_nonneg q))
    exact h1.trans (mul_le_mul_of_nonneg_right hB1_wt (fExtB_q_nonneg q))

/-- **Complete Case-B `E_sr2` Bound (`uc_sr2_b_bound`)**: `≤ tSrB_q q`! -/
theorem uc_sr2_b_bound (q : Nat) (hq : q ≤ 84) :
    expectedValue (sampleList bodyDist q) (fun P => ind (E_sr2_B P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal ((tSrB_q q : ℚ) : ℝ) := by
  classical
  have hpart : ∀ P, E_sr2_B P → (E_sr2_B0 P ∨ E_sr2_B1 P) ∨ E_sr2_B2 P := by
    intro P hB
    rcases hB with ⟨hall, rS, hrS, h2, hle1, ⟨hrS1_lt, hcTop1⟩⟩
    have hrS_m : rS ∈ closedRows P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega)⟩
    have hrT_m : (⟨rS.val + 1, hrS1_lt⟩ : Fin R_MID) ∈ closedRows P :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega)⟩
    have hne : rS ≠ ⟨rS.val + 1, hrS1_lt⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    have hge2 : 2 ≤ (closedRows P).card := by
      calc 2 = ({rS, ⟨rS.val + 1, hrS1_lt⟩} : Finset (Fin R_MID)).card := (Finset.card_pair hne).symm
        _ ≤ (closedRows P).card := Finset.card_le_card fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl; exact hrS_m; exact hrT_m
    have hcases : (closedRows P).card = 2 ∨ (closedRows P).card = 3 ∨ 4 ≤ (closedRows P).card := by omega
    rcases hcases with h2' | h3 | h4
    · exact Or.inl (Or.inl ⟨⟨hall, rS, hrS, h2, hle1, ⟨hrS1_lt, hcTop1⟩⟩, h2'⟩)
    · exact Or.inl (Or.inr ⟨⟨hall, rS, hrS, h2, hle1, ⟨hrS1_lt, hcTop1⟩⟩, h3⟩)
    · exact Or.inr ⟨⟨hall, rS, hrS, h2, hle1, ⟨hrS1_lt, hcTop1⟩⟩, h4⟩
  have h0_nn : 0 ≤ pSrB_q q * wcSrB0_q q := mul_nonneg (pSrB_q_nonneg q) (wcSrB0_q_nonneg q)
  have h1_nn : 0 ≤ pSrB_q q * fExtB_q q * wcSrA2_q q :=
    mul_nonneg (mul_nonneg (pSrB_q_nonneg q) (fExtB_q_nonneg q)) (wcSrA2_q_nonneg q)
  have h2_nn : 0 ≤ pSrB_q q * fExtB_q q * fExtB_q q * qLfRat q :=
    mul_nonneg (mul_nonneg (mul_nonneg (pSrB_q_nonneg q) (fExtB_q_nonneg q)) (fExtB_q_nonneg q)) (qLfRat_nonneg q)
  have h01 := ev_ind_or_le E_sr2_B0 E_sr2_B1 h0_nn h1_nn (uc_sr2_b0_bound q hq) (uc_sr2_b1_bound q hq)
  have hall := ev_ind_or_le (fun P => E_sr2_B0 P ∨ E_sr2_B1 P) E_sr2_B2 (qAdd_nonneg h0_nn h1_nn) h2_nn h01 (uc_sr2_b2_bound q hq)
  refine (ev_ind_mono_cfun hpart).trans (hall.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr ?_)))
  unfold tSrB_q; rfl

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcBridge
