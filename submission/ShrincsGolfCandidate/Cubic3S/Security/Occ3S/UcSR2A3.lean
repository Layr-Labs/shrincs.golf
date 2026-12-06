import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcSR2A2

/-!
# `Cubic3S` Upward-Closure `E_sr2` Case A (`e ≥ 3` & Total `tSrA`, `UcSR2A3.lean`)

Proves `uc_sr2_a3_bound` (`≤ pSrA * fExt1A * fExt2A * fExt2A * qLf`) and combines
`A0`, `A1`, `A2`, `A3` into `uc_sr2_a_bound` (`≤ tSrA_q q`).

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

/-! ### 1. Exact Decidable Rational Bounds for `q ≤ 84` -/

private def descNat (q : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => (q - k) * descNat q k

private theorem descNat_eq_prod (q k : Nat) :
    descNat q k = ∏ i ∈ Finset.range k, (q - i) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [descNat, Finset.prod_range_succ, ih, mul_comm]

private theorem exactFallPow_eq_descRat {q k : Nat} (hq : q ≤ 84) (hk : 1 ≤ k) :
    exactFallPow q k 9 = (descNat q k : ℚ) / (512 : ℚ) ^ k := by
  by_cases hkq : k ≤ q
  · rw [← fallPow_div_eq_exactFallPow hk hkq (by omega), div_eq_mul_inv, descNat_eq_prod]
    push_cast; rfl
  · rw [exactFallPow_zero_of_lt 9 (by omega) (by omega)]
    have hz : descNat q k = 0 := by
      rw [descNat_eq_prod]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : q < k)) (by omega)
    rw [hz]; simp

private theorem a3_sub1B_le {q : Nat} (hq : q ≤ 84) (hq27 : 27 ≤ q) :
    ((10 * 64 : Nat) : ℚ) * exactFallPow q 8 9 +
    (64 : ℚ) * exactFallPow (q - 5) 7 9 +
    (56 : ℚ) * exactFallPow (q - 11) 7 9 +
    (8 : ℚ) * exactFallPow (q - 11) 6 9 ≤ fExt2A_q q := by
  rw [fExt2A_q_eq hq]
  have h16 : q ≥ 16 := by omega
  have h21 : q ≥ 21 := by omega
  have h6 : q ≥ 6 := by omega
  have h12 : q ≥ 12 := by omega
  simp only [h16, h21, h6, h12, ↓reduceIte]
  rw [exactFallPow_eq_descRat (by omega) (by decide), exactFallPow_eq_descRat (by omega) (by decide),
      exactFallPow_eq_descRat (by omega) (by decide), exactFallPow_eq_descRat (by omega) (by decide),
      exactFallPow_eq_descRat (by omega) (by decide), exactFallPow_eq_descRat (by omega) (by decide),
      exactFallPow_eq_descRat (by omega) (by decide), exactFallPow_eq_descRat (by omega) (by decide)]
  have hdec : ∀ q' : Fin 85, 27 ≤ q'.val →
      10 * 64 * descNat q'.val 8 +
      64 * 512 * descNat (q'.val - 5) 7 +
      56 * 512 * descNat (q'.val - 11) 7 +
      8 * 512 ^ 2 * descNat (q'.val - 11) 6 ≤
      15 * 64 * descNat q'.val 8 +
      3 * 64 * 28 * 512 ^ 2 * descNat (q'.val - 16) 6 +
      3 * 64 * 56 * 512 ^ 3 * descNat (q'.val - 21) 5 +
      72 * 512 * descNat (q'.val - 6) 7 +
      8 * 512 ^ 2 * descNat (q'.val - 12) 6 := by decide
  have hq_nat := hdec ⟨q, by omega⟩ hq27
  have hq_rat : ((10 * 64 * descNat q 8 +
      64 * 512 * descNat (q - 5) 7 +
      56 * 512 * descNat (q - 11) 7 +
      8 * 512 ^ 2 * descNat (q - 11) 6 : Nat) : ℚ) ≤
      ((15 * 64 * descNat q 8 +
      3 * 64 * 28 * 512 ^ 2 * descNat (q - 16) 6 +
      3 * 64 * 56 * 512 ^ 3 * descNat (q - 21) 5 +
      72 * 512 * descNat (q - 6) 7 +
      8 * 512 ^ 2 * descNat (q - 12) 6 : Nat) : ℚ) := by exact_mod_cast hq_nat
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℚ) < (512 : ℚ) ^ 8)
  push_cast at hq_rat ⊢
  linarith

private theorem a3_starE2_k7_le {q : Nat} (hq : q ≤ 84) (hq16 : 16 ≤ q) :
    (64 : ℚ) * (exactFallPow (q - 16) 7 9 + (14 / 64 : ℚ) * exactFallPow (q - 16) 6 9 +
      (42 / 4096 : ℚ) * exactFallPow (q - 16) 5 9) ≤
    ((64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 +
    (if q ≥ 21 then ((3 * 64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 else 0) +
    (64 : ℚ) * exactFallPow q 8 9 := by
  rw [exactFallPow_eq_descRat (by omega) (by decide), exactFallPow_eq_descRat (by omega) (by decide),
      exactFallPow_eq_descRat (by omega) (by decide), exactFallPow_eq_descRat (by omega) (by decide),
      exactFallPow_eq_descRat (by omega) (by decide)]
  have hdec : ∀ q' : Fin 85, 16 ≤ q'.val →
      64 * 512 * descNat (q'.val - 16) 7 +
      14 * 512 ^ 2 * descNat (q'.val - 16) 6 +
      42 * 8 * 512 ^ 2 * descNat (q'.val - 16) 5 ≤
      64 * 28 * 512 ^ 2 * descNat (q'.val - 16) 6 +
      (if q'.val ≥ 21 then 3 * 64 * 56 * 512 ^ 3 * descNat (q'.val - 21) 5 else 0) +
      64 * descNat q'.val 8 := by decide
  have hq_nat := hdec ⟨q, by omega⟩ hq16
  by_cases h21 : q ≥ 21
  · simp only [h21, ↓reduceIte] at hq_nat ⊢
    have hq_rat : ((64 * 512 * descNat (q - 16) 7 +
        14 * 512 ^ 2 * descNat (q - 16) 6 +
        42 * 8 * 512 ^ 2 * descNat (q - 16) 5 : Nat) : ℚ) ≤
        ((64 * 28 * 512 ^ 2 * descNat (q - 16) 6 +
        3 * 64 * 56 * 512 ^ 3 * descNat (q - 21) 5 +
        64 * descNat q 8 : Nat) : ℚ) := by exact_mod_cast hq_nat
    apply le_of_mul_le_mul_right _ (by positivity : (0 : ℚ) < (512 : ℚ) ^ 8)
    push_cast at hq_rat ⊢
    linarith
  · simp only [h21, ↓reduceIte] at hq_nat ⊢
    have hq_rat : ((64 * 512 * descNat (q - 16) 7 +
        14 * 512 ^ 2 * descNat (q - 16) 6 +
        42 * 8 * 512 ^ 2 * descNat (q - 16) 5 : Nat) : ℚ) ≤
        ((64 * 28 * 512 ^ 2 * descNat (q - 16) 6 + 0 +
        64 * descNat q 8 : Nat) : ℚ) := by exact_mod_cast hq_nat
    apply le_of_mul_le_mul_right _ (by positivity : (0 : ℚ) < (512 : ℚ) ^ 8)
    push_cast at hq_rat ⊢
    linarith

private theorem a3_starE2_br8_le {q : Nat} (hq : q ≤ 84) (hq16 : 16 ≤ q) :
    ((56 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 +
    (8 : ℚ) * (exactFallPow (q - 16) 7 9 + (14 / 64 : ℚ) * exactFallPow (q - 16) 6 9 +
      (42 / 4096 : ℚ) * exactFallPow (q - 16) 5 9) ≤
    ((64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 +
    (if q ≥ 21 then ((3 * 64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 else 0) +
    (64 : ℚ) * exactFallPow q 8 9 := by
  rw [exactFallPow_eq_descRat (by omega) (by decide), exactFallPow_eq_descRat (by omega) (by decide),
      exactFallPow_eq_descRat (by omega) (by decide), exactFallPow_eq_descRat (by omega) (by decide),
      exactFallPow_eq_descRat (by omega) (by decide)]
  have hdec : ∀ q' : Fin 85, 16 ≤ q'.val →
      56 * 28 * 512 ^ 2 * descNat (q'.val - 16) 6 +
      8 * 512 * descNat (q'.val - 16) 7 +
      14 * 64 * 512 * descNat (q'.val - 16) 6 +
      42 * 512 ^ 2 * descNat (q'.val - 16) 5 ≤
      64 * 28 * 512 ^ 2 * descNat (q'.val - 16) 6 +
      (if q'.val ≥ 21 then 3 * 64 * 56 * 512 ^ 3 * descNat (q'.val - 21) 5 else 0) +
      64 * descNat q'.val 8 := by decide
  have hq_nat := hdec ⟨q, by omega⟩ hq16
  by_cases h21 : q ≥ 21
  · simp only [h21, ↓reduceIte] at hq_nat ⊢
    have hq_rat : ((56 * 28 * 512 ^ 2 * descNat (q - 16) 6 +
        8 * 512 * descNat (q - 16) 7 +
        14 * 64 * 512 * descNat (q - 16) 6 +
        42 * 512 ^ 2 * descNat (q - 16) 5 : Nat) : ℚ) ≤
        ((64 * 28 * 512 ^ 2 * descNat (q - 16) 6 +
        3 * 64 * 56 * 512 ^ 3 * descNat (q - 21) 5 +
        64 * descNat q 8 : Nat) : ℚ) := by exact_mod_cast hq_nat
    apply le_of_mul_le_mul_right _ (by positivity : (0 : ℚ) < (512 : ℚ) ^ 8)
    push_cast at hq_rat ⊢
    linarith
  · simp only [h21, ↓reduceIte] at hq_nat ⊢
    have hq_rat : ((56 * 28 * 512 ^ 2 * descNat (q - 16) 6 +
        8 * 512 * descNat (q - 16) 7 +
        14 * 64 * 512 * descNat (q - 16) 6 +
        42 * 512 ^ 2 * descNat (q - 16) 5 : Nat) : ℚ) ≤
        ((64 * 28 * 512 ^ 2 * descNat (q - 16) 6 + 0 +
        64 * descNat q 8 : Nat) : ℚ) := by exact_mod_cast hq_nat
    apply le_of_mul_le_mul_right _ (by positivity : (0 : ℚ) < (512 : ℚ) ^ 8)
    push_cast at hq_rat ⊢
    linarith

private theorem a3_starE2_both_le {q : Nat} (hq : q ≤ 84) (hq16 : 16 ≤ q) :
    (56 : ℚ) * (exactFallPow (q - 16) 7 9 + (14 / 64 : ℚ) * exactFallPow (q - 16) 6 9 +
      (42 / 4096 : ℚ) * exactFallPow (q - 16) 5 9) +
    (8 : ℚ) * (exactFallPow (q - 16) 6 9 + (12 / 64 : ℚ) * exactFallPow (q - 16) 5 9 +
      (30 / 4096 : ℚ) * exactFallPow (q - 16) 4 9) ≤
    ((64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 +
    (if q ≥ 21 then ((3 * 64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 else 0) +
    ((72 : Nat) : ℚ) * exactFallPow (q - 6) 7 9 +
    ((8 : Nat) : ℚ) * exactFallPow (q - 12) 6 9 +
    (64 : ℚ) * exactFallPow q 8 9 := by
  rw [exactFallPow_eq_descRat (by omega) (by decide), exactFallPow_eq_descRat (by omega) (by decide),
      exactFallPow_eq_descRat (by omega) (by decide), exactFallPow_eq_descRat (by omega) (by decide),
      exactFallPow_eq_descRat (by omega) (by decide), exactFallPow_eq_descRat (by omega) (by decide),
      exactFallPow_eq_descRat (by omega) (by decide), exactFallPow_eq_descRat (by omega) (by decide)]
  have hdec : ∀ q' : Fin 85, 16 ≤ q'.val →
      56 * 512 * descNat (q'.val - 16) 7 +
      56 * 14 * 8 * 512 * descNat (q'.val - 16) 6 +
      56 * 42 * 64 * 512 * descNat (q'.val - 16) 5 +
      8 * 512 ^ 2 * descNat (q'.val - 16) 6 +
      12 * 64 * 512 ^ 2 * descNat (q'.val - 16) 5 +
      30 * 512 ^ 3 * descNat (q'.val - 16) 4 ≤
      64 * 28 * 512 ^ 2 * descNat (q'.val - 16) 6 +
      (if q'.val ≥ 21 then 3 * 64 * 56 * 512 ^ 3 * descNat (q'.val - 21) 5 else 0) +
      72 * 512 * descNat (q'.val - 6) 7 +
      8 * 512 ^ 2 * descNat (q'.val - 12) 6 +
      64 * descNat q'.val 8 := by decide
  have hq_nat := hdec ⟨q, by omega⟩ hq16
  by_cases h21 : q ≥ 21
  · simp only [h21, ↓reduceIte] at hq_nat ⊢
    have hq_rat : ((56 * 512 * descNat (q - 16) 7 +
        56 * 14 * 8 * 512 * descNat (q - 16) 6 +
        56 * 42 * 64 * 512 * descNat (q - 16) 5 +
        8 * 512 ^ 2 * descNat (q - 16) 6 +
        12 * 64 * 512 ^ 2 * descNat (q - 16) 5 +
        30 * 512 ^ 3 * descNat (q - 16) 4 : Nat) : ℚ) ≤
        ((64 * 28 * 512 ^ 2 * descNat (q - 16) 6 +
        3 * 64 * 56 * 512 ^ 3 * descNat (q - 21) 5 +
        72 * 512 * descNat (q - 6) 7 +
        8 * 512 ^ 2 * descNat (q - 12) 6 +
        64 * descNat q 8 : Nat) : ℚ) := by exact_mod_cast hq_nat
    apply le_of_mul_le_mul_right _ (by positivity : (0 : ℚ) < (512 : ℚ) ^ 8)
    push_cast at hq_rat ⊢
    linarith
  · simp only [h21, ↓reduceIte] at hq_nat ⊢
    have hq_rat : ((56 * 512 * descNat (q - 16) 7 +
        56 * 14 * 8 * 512 * descNat (q - 16) 6 +
        56 * 42 * 64 * 512 * descNat (q - 16) 5 +
        8 * 512 ^ 2 * descNat (q - 16) 6 +
        12 * 64 * 512 ^ 2 * descNat (q - 16) 5 +
        30 * 512 ^ 3 * descNat (q - 16) 4 : Nat) : ℚ) ≤
        ((64 * 28 * 512 ^ 2 * descNat (q - 16) 6 + 0 +
        72 * 512 * descNat (q - 6) 7 +
        8 * 512 ^ 2 * descNat (q - 12) 6 +
        64 * descNat q 8 : Nat) : ℚ) := by exact_mod_cast hq_nat
    apply le_of_mul_le_mul_right _ (by positivity : (0 : ℚ) < (512 : ℚ) ^ 8)
    push_cast at hq_rat ⊢
    linarith

/-! ### 2. Structural Invariants of `extendA1` / `extendA2` -/

private theorem mem_extendA1_props {q : Nat} {b : SR2Base q} {hA : b.hasTop = false} {s1 : SR2A1 q}
    (hs1 : s1 ∈ extendA1 b hA) : s1.base = b ∧ s1.W1.card ≤ 8 := by
  unfold extendA1 at hs1
  simp only [List.mem_append, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at hs1
  rcases hs1 with ⟨_, _, _, _, w, _, rfl⟩ | ⟨_, _, _, _, _, _, w, _, rfl⟩
  · refine ⟨rfl, ?_⟩
    exact Finset.card_image_le.trans (by simp)
  · refine ⟨rfl, ?_⟩
    exact Finset.card_image_le.trans (by simp)

private theorem mem_extendA2_props {q : Nat} {s1 : SR2A1 q} {s2 : SR2A2 q}
    (hs2 : s2 ∈ extendA2 s1) :
    s2.s1 = s1 ∧
    (s2.r2.val + 1 = s1.base.rStar.val → 6 ≤ s2.W2.card ∧ Disjoint s2.W2 s1.base.Wstar) ∧
    (s2.r2.val + 2 = s1.base.rStar.val ∧ s1.r1.val + 1 = s1.base.rStar.val →
      Disjoint s2.W2 (s1.base.Wstar ∪ s1.W1)) ∧
    (s2.we.E = ∅ → ¬ (s2.r2.val + 2 = s1.base.rStar.val ∧ s1.r1.val + 1 = s1.base.rStar.val) →
      ¬ (s2.r2.val = s1.base.rStar.val + 2 ∧ s1.r1.val = s1.base.rStar.val + 3 ∧ s1.base.rStar.val = 12) →
      6 ≤ s2.W2.card) := by
  unfold extendA2 at hs2; dsimp only at hs2
  have hmk6 : ∀ {dm : Nat} {r2 hr2 hr2_lt hr2_ne hr2_ne1 b2 eL w2 hdm5 hdm6 hW2_disj hcross T hT1 hT2 hT3},
      6 ≤ dm → 6 ≤ (@mkSR2A2 q dm s1 r2 hr2 hr2_lt hr2_ne hr2_ne1 b2 eL w2 hdm5 hdm6 hW2_disj hcross T hT1 hT2 hT3).W2.card := by
    intro dm r2 _ _ _ _ _ _ w2 _ _ _ _ _ _ _ _ h6
    dsimp [mkSR2A2]; rw [Finset.card_image_of_injective _ w2.injective, Finset.card_univ, Fintype.card_fin]; exact h6
  simp only [List.mem_append] at hs2
  rcases hs2 with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7a) | h7b
  · simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at h1
    rcases h1 with ⟨r2, hrM, _, _, w, _, rfl⟩
    have hfar := (Finset.mem_filter.mp (Finset.mem_toList.mp hrM)).2.1
    exact ⟨rfl, fun h => by dsimp [mkSR2A2] at h; omega, fun h => by dsimp [mkSR2A2] at h; omega,
      fun _ _ _ => hmk6 (by decide)⟩
  · split_ifs at h2 with hcond
    · simp only [List.mem_flatMap, List.mem_map] at h2
      rcases h2 with ⟨_, _, w, _, rfl⟩
      exact ⟨rfl, fun h => by dsimp [mkSR2A2] at h; omega, fun h => by dsimp [mkSR2A2] at h; omega,
        fun _ _ _ => hmk6 (by decide)⟩
    · simp at h2
  · split_ifs at h3 with hcond
    · simp only [List.mem_flatMap, List.mem_map] at h3
      rcases h3 with ⟨_, _, w, _, rfl⟩
      exact ⟨rfl, fun h => by dsimp [mkSR2A2] at h; omega, fun h => by dsimp [mkSR2A2] at h; omega,
        fun _ _ _ => hmk6 (by decide)⟩
    · simp at h3
  · split_ifs at h4 with hcond
    · simp only [List.mem_flatMap, List.mem_map] at h4
      rcases h4 with ⟨_, _, w, _, rfl⟩
      exact ⟨rfl, fun h => by dsimp [mkSR2A2] at h; omega, fun h => by dsimp [mkSR2A2] at h; omega,
        fun _ _ _ => hmk6 (by decide)⟩
    · simp at h4
  · simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at h5
    rcases h5 with ⟨r2, hrM, _, _, L6, _, w, _, rfl⟩
    have hfar1 := (Finset.mem_filter.mp (Finset.mem_toList.mp hrM)).2.2
    refine ⟨rfl, fun _ => ⟨hmk6 (by decide), Finset.disjoint_left.mpr fun i hi hiS => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact (Finset.mem_sdiff.mp (w j).2).2 hiS⟩,
      fun h => by dsimp [mkSR2A2] at h; omega, fun _ _ _ => hmk6 (by decide)⟩
  · split_ifs at h6 with hcond
    · simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at h6
      rcases h6 with ⟨_, _, L5, _, w, _, rfl⟩
      refine ⟨rfl, fun h => by dsimp [mkSR2A2] at h; omega, fun _ => Finset.disjoint_left.mpr fun i hi hiU => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact (Finset.mem_sdiff.mp (w j).2).2 hiU,
        fun _ hnot _ => absurd ⟨by dsimp [mkSR2A2]; omega, hcond.2⟩ hnot⟩
    · simp at h6
  · by_cases hcond : s1.r1.val = s1.base.rStar.val + 3
    · rw [dif_pos hcond] at h7a
      rcases List.mem_append.mp h7a with hnp | hp
      · simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at hnp
        rcases hnp with ⟨_, _, L6, _, w, _, rfl⟩
        exact ⟨rfl, fun h => by dsimp [mkSR2A2] at h; omega, fun h => by dsimp [mkSR2A2] at h; omega,
          fun _ _ _ => hmk6 (by decide)⟩
      · by_cases hrS11 : s1.base.rStar.val ≤ 11
        · rw [dif_pos hrS11] at hp
          obtain ⟨_, _, hu⟩ := List.mem_flatMap.mp hp
          unfold addRowWithStarE at hu
          simp only [List.mem_append, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at hu
          rcases hu with (⟨w, _, rfl⟩ | ⟨i0, _, L6, _, w, _, rfl⟩) | ⟨T, hTM, L5, _, w, _, rfl⟩
          · exact ⟨rfl, fun h => by dsimp [mkSR2A2] at h; omega, fun h => by dsimp [mkSR2A2] at h; omega,
              fun _ _ _ => hmk6 (by decide)⟩
          · exact ⟨rfl, fun h => by dsimp [mkSR2A2] at h; omega, fun h => by dsimp [mkSR2A2] at h; omega,
              fun _ _ _ => hmk6 (by decide)⟩
          · refine ⟨rfl, fun h => by dsimp [mkSR2A2] at h; omega, fun h => by dsimp [mkSR2A2] at h; omega,
              fun hE _ _ => ?_⟩
            exfalso
            have hT2 : T.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hTM)).2
            dsimp [mkSR2A2] at hE
            have hne : (T.image fun i : Fin q => ((⟨s1.base.rStar.val + 2, by have := s1.base.rStar.isLt; unfold R_MID at *; omega⟩ : Fin 17), i)).Nonempty :=
              (Finset.card_pos.mp (by omega)).image _
            exact hne.ne_empty hE
        · rw [dif_neg hrS11] at hp
          simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at hp
          rcases hp with ⟨_, _, L5, _, w, _, rfl⟩
          have hrS12 : s1.base.rStar.val = 12 := by have := s1.r1.isLt; unfold R_MID at *; omega
          exact ⟨rfl, fun h => by dsimp [mkSR2A2] at h; omega, fun h => by dsimp [mkSR2A2] at h; omega,
            fun _ _ hnot12 => absurd ⟨rfl, hcond, hrS12⟩ hnot12⟩
    · rw [dif_neg hcond] at h7a; simp at h7a
  · split_ifs at h7b with hcond
    · obtain ⟨_, _, hu⟩ := List.mem_flatMap.mp h7b
      unfold addRowWithStarE at hu
      simp only [List.mem_append, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at hu
      rcases hu with (⟨w, _, rfl⟩ | ⟨i0, _, L6, _, w, _, rfl⟩) | ⟨T, hTM, L5, _, w, _, rfl⟩
      · exact ⟨rfl, fun h => by dsimp [mkSR2A2] at h; omega, fun h => by dsimp [mkSR2A2] at h; omega,
          fun _ _ _ => hmk6 (by decide)⟩
      · exact ⟨rfl, fun h => by dsimp [mkSR2A2] at h; omega, fun h => by dsimp [mkSR2A2] at h; omega,
          fun _ _ _ => hmk6 (by decide)⟩
      · refine ⟨rfl, fun h => by dsimp [mkSR2A2] at h; omega, fun h => by dsimp [mkSR2A2] at h; omega,
          fun hE _ _ => ?_⟩
        exfalso
        have hT2 : T.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hTM)).2
        dsimp [mkSR2A2] at hE
        have hne : (T.image fun i : Fin q => ((⟨s1.base.rStar.val + 2, by have := s1.base.rStar.isLt; unfold R_MID at *; omega⟩ : Fin 17), i)).Nonempty :=
          (Finset.card_pos.mp (by omega)).image _
        exact hne.ne_empty hE
    · simp at h7b

/-! ### 3. WeightedExtra Extension Builders (`mkWE3`, `addRowWithStarE2`, `addRowWithW1E2`) -/

/-- Append a single row `(r3, b3)` and disjoint extra cell set `Enew` onto `s2.we`! -/
private def pairBlkEmb3 {dm : Nat} (b3 : Fin 64) (eL : Fin dm ↪ Fin 8) : Fin dm ↪ Fin 64 × Fin 8 :=
  ⟨fun j => (b3, eL j), fun _ _ h => eL.injective (Prod.mk.inj h).2⟩

private noncomputable def finsetEmbCast3 {α : Type} (S : Finset α) {k : Nat} (h : S.card = k) : Fin k ↪ α :=
  ⟨fun j => (finsetEmb S) (Fin.cast h.symm j), fun _ _ e => Fin.cast_injective _ ((finsetEmb S).injective e)⟩

private def mkWE3 {q dm : Nat} (s2 : SR2A2 q)
    (r3 : Fin R_MID) (hr3 : 1 ≤ r3.val) (hr3_lt : r3.val < s2.r2.val)
    (hr3_ne : r3 ≠ s2.base.rStar) (b3 : Fin 64) (eL : Fin dm ↪ Fin 8) (w3 : Fin dm ↪ Fin q)
    (hcross : ∀ (a : Fin s2.we.m) (j : Fin dm),
      s2.we.bs.wi a ≠ w3 j ∨ (s2.we.bs.r a).val + 3 ≤ r3.val ∨ r3.val + 3 ≤ (s2.we.bs.r a).val)
    (hE_old_disj : ∀ j : Fin dm, Disjoint s2.we.E (hit3Bar r3 hr3 (w3 j)))
    (Enew : Finset (Fin 17 × Fin q)) (valsNew : Enew → Fin 8)
    (hEnew_disj_old : Disjoint Enew s2.we.E)
    (hEnew_disj_bs : Disjoint Enew (Finset.univ.biUnion fun a : Fin s2.we.m => hit3Bar (s2.we.bs.r a) (s2.we.bs.hr a) (s2.we.bs.wi a)))
    (hEnew_disj_w3 : ∀ j : Fin dm, Disjoint Enew (hit3Bar r3 hr3 (w3 j))) : WeightedExtra q :=
  let eL' : Fin dm ↪ Fin 64 × Fin 8 := pairBlkEmb3 b3 eL
  let bNew := BarSpec.singleRow r3 hr3 eL' w3
  let bs := s2.we.bs.append bNew hcross (fun a _ hreq _ => by
    have hv := congrArg Fin.val hreq; dsimp [bNew, BarSpec.singleRow] at hv
    rcases s2.hrow_mem a with ⟨hrS, _⟩ | ⟨hr1, _⟩ | ⟨hr2, _⟩
    · rw [hrS] at hv; exact absurd (Fin.ext hv.symm) hr3_ne
    · rw [hr1] at hv; have := s2.hr2_lt; omega
    · rw [hr2] at hv; omega)
  let E : Finset (Fin 17 × Fin q) := s2.we.E ∪ Enew
  let vals : E → Fin 8 := fun c =>
    if h : c.1 ∈ s2.we.E then s2.we.vals ⟨c.1, h⟩
    else valsNew ⟨c.1, (Finset.mem_union.mp c.2).resolve_left h⟩
  have hE_disj : Disjoint E (Finset.univ.biUnion fun a : Fin (s2.we.m + dm) => hit3Bar (bs.r a) (bs.hr a) (bs.wi a)) := by
    refine Finset.disjoint_left.mpr fun c hc hbi => ?_
    obtain ⟨a, _, hab⟩ := Finset.mem_biUnion.mp hbi
    revert hab
    refine Fin.addCases (fun a1 hab => ?_) (fun a2 hab => ?_) a
    · simp only [bs, BarSpec.append, Fin.append_left] at hab
      rcases Finset.mem_union.mp hc with hco | hcn
      · exact Finset.disjoint_left.mp s2.we.hE_disj hco (Finset.mem_biUnion.mpr ⟨a1, Finset.mem_univ _, hab⟩)
      · exact Finset.disjoint_left.mp hEnew_disj_bs hcn (Finset.mem_biUnion.mpr ⟨a1, Finset.mem_univ _, hab⟩)
    · simp only [bs, bNew, BarSpec.append, BarSpec.singleRow, Fin.append_right] at hab
      rcases Finset.mem_union.mp hc with hco | hcn
      · exact Finset.disjoint_left.mp (hE_old_disj a2) hco hab
      · exact Finset.disjoint_left.mp (hEnew_disj_w3 a2) hcn hab
  { m := s2.we.m + dm, bs := bs, E := E, vals := vals, hE_disj := hE_disj }

private theorem mkWE3_wt {q dm : Nat} (s2 : SR2A2 q)
    (r3 hr3 hr3_lt hr3_ne b3 eL w3 hcross hE_old Enew valsNew hEnew_old hEnew_bs hEnew_w3) :
    (@mkWE3 q dm s2 r3 hr3 hr3_lt hr3_ne b3 eL w3 hcross hE_old Enew valsNew hEnew_old hEnew_bs hEnew_w3).wt =
      s2.wt * (((512 : ℚ) ^ dm)⁻¹ * ((8 : ℚ) ^ Enew.card)⁻¹) := by
  unfold mkWE3 SR2A2.wt WeightedExtra.wt
  dsimp only
  rw [Finset.card_union_of_disjoint hEnew_old.symm, pow_add, pow_add, mul_inv, mul_inv]; ring

private theorem mkWE3_wt_empty {q dm : Nat} (s2 : SR2A2 q)
    (r3 hr3 hr3_lt hr3_ne b3 eL w3 hcross hE_old valsNew hEnew_old hEnew_bs hEnew_w3) :
    (@mkWE3 q dm s2 r3 hr3 hr3_lt hr3_ne b3 eL w3 hcross hE_old ∅ valsNew hEnew_old hEnew_bs hEnew_w3).wt =
      s2.wt * ((512 : ℚ) ^ dm)⁻¹ := by
  rw [mkWE3_wt]; simp

/-- Helper: 2-cell `E` builder (`E = {(r3, i), (r3 + 1, i)}` per colliding `i ∈ Shit ⊆ b.Wstar`)
    for `s2.we.E = ∅`, `r3 = rS + 2`, `L : Finset (Fin 8)` with `L.card = k` (`k ∈ {6, 7}`),
    splitting on `c ∈ {0, 1, 2}` hits in `Shit`! -/
private noncomputable def addRowWithStarE2 {q k : Nat} (hk : 2 ≤ k) (s2 : SR2A2 q) (hE0 : s2.we.E = ∅)
    (r3 : Fin R_MID) (hr3 : 1 ≤ r3.val) (hr3_lt : r3.val < s2.r2.val) (hr3_ne : r3 ≠ s2.base.rStar)
    (b3 : Fin 64) (L : Finset (Fin 8)) (hL : L.card = k)
    (excl : Finset (Fin q)) (Shit : Finset (Fin q)) (hShit_sub : Shit ⊆ excl)
    (hcross : ∀ {dm : Nat} (w : Fin dm ↪ ↥(Finset.univ \ excl : Finset (Fin q))) (a : Fin s2.we.m) (j : Fin dm),
      s2.we.bs.wi a ≠ (w.trans (Function.Embedding.subtype _)) j ∨ (s2.we.bs.r a).val + 3 ≤ r3.val ∨ r3.val + 3 ≤ (s2.we.bs.r a).val)
    (hShit_disj_bs : ∀ i ∈ Shit, ∀ a : Fin s2.we.m,
      (⟨r3.val, by have := r3.isLt; unfold R_MID at *; omega⟩, i) ∉ hit3Bar (s2.we.bs.r a) (s2.we.bs.hr a) (s2.we.bs.wi a) ∧
      (⟨r3.val + 1, by have := r3.isLt; unfold R_MID at *; omega⟩, i) ∉ hit3Bar (s2.we.bs.r a) (s2.we.bs.hr a) (s2.we.bs.wi a)) :
    List (WeightedExtra q) :=
  let r3_0 : Fin 17 := ⟨r3.val, by have := r3.isLt; unfold R_MID at *; omega⟩
  let r3_1 : Fin 17 := ⟨r3.val + 1, by have := r3.isLt; unfold R_MID at *; omega⟩
  have hr01 : r3_0 ≠ r3_1 := fun h => by have := congrArg Fin.val h; dsimp [r3_0, r3_1] at this; omega
  have hE_old_disj : ∀ {dm : Nat} (w : Fin dm ↪ Fin q) (j : Fin dm), Disjoint s2.we.E (hit3Bar r3 hr3 (w j)) :=
    fun _ _ => by rw [hE0]; exact Finset.disjoint_empty_left _
  -- `c = 0`: `k` witnesses in `univ \ excl`, `Enew = ∅`
  let eLk : Fin k ↪ Fin 8 := finsetEmbCast3 L hL
  let br0 : List (WeightedExtra q) :=
    (Finset.univ : Finset (Fin k ↪ ↥(Finset.univ \ excl : Finset (Fin q)))).toList.map fun w =>
      mkWE3 s2 r3 hr3 hr3_lt hr3_ne b3 eLk (w.trans (Function.Embedding.subtype _))
        (hcross w) (hE_old_disj _) ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _))
        (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)
  -- `c = 1`: `(i0, lf0) ∈ Shit × L`, `k - 1` witnesses in `univ \ excl`, `Enew = {(r3_0, i0), (r3_1, i0)}`
  let br1 : List (WeightedExtra q) :=
    Shit.toList.attach.flatMap fun ⟨i0, hi0M⟩ =>
      have hi0 : i0 ∈ Shit := Finset.mem_toList.mp hi0M
      L.toList.attach.flatMap fun ⟨lf0, hlf0M⟩ =>
        have hlf0 : lf0 ∈ L := Finset.mem_toList.mp hlf0M
        let L' := L.erase lf0
        have hL' : L'.card = k - 1 := by rw [Finset.card_erase_of_mem hlf0, hL]
        let eL' : Fin (k - 1) ↪ Fin 8 := finsetEmbCast3 L' hL'
        let E1 : Finset (Fin 17 × Fin q) := {(r3_0, i0), (r3_1, i0)}
        let vals1 : E1 → Fin 8 := fun c => if c.1.1 = r3_0 then ⟨b3.val % 8, Nat.mod_lt _ (by decide)⟩ else lf0
        have hE1_bs : Disjoint E1 (Finset.univ.biUnion fun a : Fin s2.we.m => hit3Bar (s2.we.bs.r a) (s2.we.bs.hr a) (s2.we.bs.wi a)) :=
          Finset.disjoint_left.mpr fun c hc hbi => by
            obtain ⟨a, _, hab⟩ := Finset.mem_biUnion.mp hbi
            simp only [E1, Finset.mem_insert, Finset.mem_singleton] at hc
            rcases hc with rfl | rfl
            · exact (hShit_disj_bs i0 hi0 a).1 hab
            · exact (hShit_disj_bs i0 hi0 a).2 hab
        (Finset.univ : Finset (Fin (k - 1) ↪ ↥(Finset.univ \ excl : Finset (Fin q)))).toList.map fun w =>
          mkWE3 s2 r3 hr3 hr3_lt hr3_ne b3 eL' (w.trans (Function.Embedding.subtype _))
            (hcross w) (hE_old_disj _) E1 vals1 (by rw [hE0]; exact Finset.disjoint_empty_right _) hE1_bs
            (fun j => Finset.disjoint_left.mpr fun c hc hbar => by
              have hne : i0 ≠ (w j).1 := fun h => (Finset.mem_sdiff.mp (w j).2).2 (h ▸ hShit_sub hi0)
              simp only [E1, Finset.mem_insert, Finset.mem_singleton] at hc
              rcases hc with rfl | rfl <;> (
                simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hbar
                rcases hbar with ⟨_, ei⟩ | ⟨_, ei⟩ | ⟨_, ei⟩ <;> exact hne ei))
  -- `c = 2`: `T ∈ powersetCard 2 Shit`, `p : Fin 2 ↪ L`, `k - 2` witnesses in `univ \ excl`, `|Enew| = 4`
  let br2 : List (WeightedExtra q) :=
    (Finset.powersetCard 2 Shit).toList.attach.flatMap fun ⟨T, hTM⟩ =>
      have hTsub : T ⊆ Shit := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hTM)).1
      have hT2 : T.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hTM)).2
      let i0 : Fin q := finsetEmb T (Fin.cast hT2.symm ⟨0, by decide⟩)
      let i1 : Fin q := finsetEmb T (Fin.cast hT2.symm ⟨1, by decide⟩)
      have hi0 : i0 ∈ Shit := hTsub (finsetEmb_mem T _)
      have hi1 : i1 ∈ Shit := hTsub (finsetEmb_mem T _)
      (Finset.univ : Finset (Fin 2 ↪ L)).toList.flatMap fun p =>
        let lf0 : Fin 8 := (p ⟨0, by decide⟩).1
        let lf1 : Fin 8 := (p ⟨1, by decide⟩).1
        let L' := (L.erase lf0).erase lf1
        have hne01 : lf0 ≠ lf1 := fun h => by
          have := p.injective (Subtype.ext h); exact (by decide : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩) this
        have hL' : L'.card = k - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne01.symm, (p ⟨1, by decide⟩).2⟩),
              Finset.card_erase_of_mem (p ⟨0, by decide⟩).2, hL]; omega
        let eL' : Fin (k - 2) ↪ Fin 8 := finsetEmbCast3 L' hL'
        let E2 : Finset (Fin 17 × Fin q) := {(r3_0, i0), (r3_1, i0), (r3_0, i1), (r3_1, i1)}
        let vals2 : E2 → Fin 8 := fun c =>
          if c.1.1 = r3_0 then ⟨b3.val % 8, Nat.mod_lt _ (by decide)⟩
          else if c.1.2 = i0 then lf0 else lf1
        have hE2_bs : Disjoint E2 (Finset.univ.biUnion fun a : Fin s2.we.m => hit3Bar (s2.we.bs.r a) (s2.we.bs.hr a) (s2.we.bs.wi a)) :=
          Finset.disjoint_left.mpr fun c hc hbi => by
            obtain ⟨a, _, hab⟩ := Finset.mem_biUnion.mp hbi
            simp only [E2, Finset.mem_insert, Finset.mem_singleton] at hc
            rcases hc with rfl | rfl | rfl | rfl
            · exact (hShit_disj_bs i0 hi0 a).1 hab
            · exact (hShit_disj_bs i0 hi0 a).2 hab
            · exact (hShit_disj_bs i1 hi1 a).1 hab
            · exact (hShit_disj_bs i1 hi1 a).2 hab
        (Finset.univ : Finset (Fin (k - 2) ↪ ↥(Finset.univ \ excl : Finset (Fin q)))).toList.map fun w =>
          mkWE3 s2 r3 hr3 hr3_lt hr3_ne b3 eL' (w.trans (Function.Embedding.subtype _))
            (hcross w) (hE_old_disj _) E2 vals2 (by rw [hE0]; exact Finset.disjoint_empty_right _) hE2_bs
            (fun j => Finset.disjoint_left.mpr fun c hc hbar => by
              have hne0 : i0 ≠ (w j).1 := fun h => (Finset.mem_sdiff.mp (w j).2).2 (h ▸ hShit_sub hi0)
              have hne1 : i1 ≠ (w j).1 := fun h => (Finset.mem_sdiff.mp (w j).2).2 (h ▸ hShit_sub hi1)
              simp only [E2, Finset.mem_insert, Finset.mem_singleton] at hc
              rcases hc with rfl | rfl | rfl | rfl <;> (
                simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hbar
                rcases hbar with ⟨_, ei⟩ | ⟨_, ei⟩ | ⟨_, ei⟩ <;> first | exact hne0 ei | exact hne1 ei))
  (br0 ++ br1) ++ br2

private theorem sum_addRowWithStarE2_wt_le {q k : Nat} (hq : q ≤ 84) (hk : 3 ≤ k) (s2 : SR2A2 q) (hE0 : s2.we.E = ∅)
    (r3 hr3 hr3_lt hr3_ne b3 L hL excl Shit hShit_sub hcross hShit_disj_bs)
    (hShit_c : Shit.card ≤ 2) (hexcl_c : 16 ≤ excl.card) (hq16 : 16 ≤ q) :
    ((@addRowWithStarE2 q k (by omega) s2 hE0 r3 hr3 hr3_lt hr3_ne b3 L hL excl Shit hShit_sub hcross hShit_disj_bs).map WeightedExtra.wt).sum ≤
      s2.wt * (exactFallPow (q - 16) k 9 +
        ((2 * k : Nat) : ℚ) / 64 * exactFallPow (q - 16) (k - 1) 9 +
        ((k * (k - 1) : Nat) : ℚ) / 4096 * exactFallPow (q - 16) (k - 2) 9) := by
  classical
  have hcard_emb : ∀ m : Nat, (Finset.univ : Finset (Fin m ↪ ↥(Finset.univ \ excl : Finset (Fin q)))).card =
      ∏ i ∈ Finset.range m, (q - excl.card - i) := fun m => by
    rw [Finset.card_univ, card_embedding_fin_any, Fintype.card_coe,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hfall : ∀ {m : Nat}, 1 ≤ m →
      ((∏ i ∈ Finset.range m, (q - excl.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ m)⁻¹ ≤ exactFallPow (q - 16) m 9 := fun {m} hm => by
    have hmono : (∏ i ∈ Finset.range m, (q - excl.card - i)) ≤ ∏ i ∈ Finset.range m, (q - 16 - i) :=
      Finset.prod_le_prod' fun i _ => by omega
    calc ((∏ i ∈ Finset.range m, (q - excl.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ m)⁻¹
        ≤ ((∏ i ∈ Finset.range m, (q - 16 - i) : Nat) : ℚ) * ((512 : ℚ) ^ m)⁻¹ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hmono) (by positivity)
      _ = (∏ i ∈ Finset.range m, ((q - 16 - i : Nat) : ℚ)) * ((512 : ℚ) ^ m)⁻¹ := by push_cast; rfl
      _ ≤ exactFallPow (q - 16) m 9 := fallPow_mul_inv_le_exactFallPow hm (by omega)
  unfold addRowWithStarE2
  simp only [List.map_append, List.sum_append]
  rw [mul_add, mul_add]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · -- `c = 0`
    simp only [List.map_map, Function.comp_def]
    refine (list_map_const_sum _ (s2.wt * (((512 : ℚ) ^ k)⁻¹ * ((8 : ℚ) ^ (∅ : Finset (Fin 17 × Fin q)).card)⁻¹)) _
        (fun _ _ => mkWE3_wt ..)).trans_le ?_
    rw [Finset.length_toList, hcard_emb]
    simp only [Finset.card_empty, pow_zero, inv_one, mul_one]
    calc ((∏ i ∈ Finset.range k, (q - excl.card - i) : Nat) : ℚ) * (s2.wt * ((512 : ℚ) ^ k)⁻¹)
        = s2.wt * (((∏ i ∈ Finset.range k, (q - excl.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ k)⁻¹) := by ring
      _ ≤ s2.wt * exactFallPow (q - 16) k 9 := mul_le_mul_of_nonneg_left (hfall (by omega)) s2.wt_nonneg
  · -- `c = 1`: `|E1| = 2`, `|Shit| ≤ 2`, `|L| = k`
    simp only [List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
    have hE1_card : ∀ i0 : Fin q,
        (({(⟨r3.val, by have := r3.isLt; unfold R_MID at *; omega⟩, i0),
           (⟨r3.val + 1, by have := r3.isLt; unfold R_MID at *; omega⟩, i0)} : Finset (Fin 17 × Fin q)).card) = 2 := fun i0 =>
      Finset.card_pair fun h => by have := congrArg (fun x : Fin 17 × Fin q => x.1.val) h; dsimp at this; omega
    rw [list_map_const_sum _ _ _ (fun x _ => by
      rw [list_map_const_sum _ _ _ (fun _ _ => by
        rw [list_map_const_sum _ (s2.wt * (((512 : ℚ) ^ (k - 1))⁻¹ * ((8 : ℚ) ^ 2)⁻¹)) _
            (fun _ _ => by rw [mkWE3_wt, hE1_card]), Finset.length_toList, hcard_emb]),
        List.length_attach, Finset.length_toList, hL]),
      List.length_attach, Finset.length_toList]
    have hS2 : (Shit.card : ℚ) ≤ 2 := by exact_mod_cast hShit_c
    have hfp := hfall (m := k - 1) (by omega)
    calc (Shit.card : ℚ) * ((k : ℚ) * (((∏ i ∈ Finset.range (k - 1), (q - excl.card - i) : Nat) : ℚ) * (s2.wt * (((512 : ℚ) ^ (k - 1))⁻¹ * ((8 : ℚ) ^ 2)⁻¹))))
        ≤ 2 * ((k : ℚ) * (((∏ i ∈ Finset.range (k - 1), (q - excl.card - i) : Nat) : ℚ) * (s2.wt * (((512 : ℚ) ^ (k - 1))⁻¹ * ((8 : ℚ) ^ 2)⁻¹)))) := by
          nlinarith [show (0 : ℚ) ≤ (k : ℚ) * (((∏ i ∈ Finset.range (k - 1), (q - excl.card - i) : Nat) : ℚ) * (s2.wt * (((512 : ℚ) ^ (k - 1))⁻¹ * ((8 : ℚ) ^ 2)⁻¹))) by
            have := s2.wt_nonneg; positivity]
      _ = s2.wt * ((((2 * k : Nat) : ℚ) / 64) * (((∏ i ∈ Finset.range (k - 1), (q - excl.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ (k - 1))⁻¹)) := by
          push_cast; ring
      _ ≤ s2.wt * ((((2 * k : Nat) : ℚ) / 64) * exactFallPow (q - 16) (k - 1) 9) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by positivity)) s2.wt_nonneg
  · -- `c = 2`: `|E2| = 4`, `|powersetCard 2 Shit| ≤ 1`, `|Fin 2 ↪ L| = k * (k - 1)`
    simp only [List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
    have hE2_card : ∀ (i0 i1 : Fin q), i0 ≠ i1 →
        (({(⟨r3.val, by have := r3.isLt; unfold R_MID at *; omega⟩, i0),
           (⟨r3.val + 1, by have := r3.isLt; unfold R_MID at *; omega⟩, i0),
           (⟨r3.val, by have := r3.isLt; unfold R_MID at *; omega⟩, i1),
           (⟨r3.val + 1, by have := r3.isLt; unfold R_MID at *; omega⟩, i1)} : Finset (Fin 17 × Fin q)).card) = 4 := fun i0 i1 hne => by
      have h1 : (⟨r3.val, by have := r3.isLt; unfold R_MID at *; omega⟩, i0) ∉
          ({(⟨r3.val + 1, by have := r3.isLt; unfold R_MID at *; omega⟩, i0), (⟨r3.val, by have := r3.isLt; unfold R_MID at *; omega⟩, i1), (⟨r3.val + 1, by have := r3.isLt; unfold R_MID at *; omega⟩, i1)} : Finset (Fin 17 × Fin q)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
        exact ⟨fun h => by have := congrArg Fin.val h.1; dsimp at this; omega, fun h => hne h.2, fun h => hne h.2⟩
      have h2 : (⟨r3.val + 1, by have := r3.isLt; unfold R_MID at *; omega⟩, i0) ∉
          ({(⟨r3.val, by have := r3.isLt; unfold R_MID at *; omega⟩, i1), (⟨r3.val + 1, by have := r3.isLt; unfold R_MID at *; omega⟩, i1)} : Finset (Fin 17 × Fin q)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
        exact ⟨fun h => hne h.2, fun h => hne h.2⟩
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
          Finset.card_pair fun h => by have := congrArg (fun x : Fin 17 × Fin q => x.1.val) h; dsimp at this; omega]
    have hcard_p : (Finset.univ : Finset (Fin 2 ↪ L)).card = k * (k - 1) := by
      rw [Finset.card_univ, card_embedding_fin_any, Fintype.card_coe, hL, Finset.prod_range_succ, Finset.prod_range_one, Nat.sub_zero, mul_comm]
    have hT2c : (Finset.powersetCard 2 Shit).card ≤ 1 := by
      rw [Finset.card_powersetCard]
      rcases Nat.le_iff_lt_or_eq.mp hShit_c with hlt | heq
      · have : Shit.card ≤ 1 := by omega
        interval_cases Shit.card <;> decide
      · rw [heq]; decide
    rw [list_map_const_sum _ _ _ (fun ⟨T, hTM⟩ _ => by
      have hT2 : T.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hTM)).2
      have hne01 : finsetEmb T (Fin.cast hT2.symm ⟨0, by decide⟩) ≠ finsetEmb T (Fin.cast hT2.symm ⟨1, by decide⟩) := fun h => by
        have := Fin.cast_injective _ ((finsetEmb T).injective h)
        exact (by decide : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩) this
      rw [list_map_const_sum _ _ _ (fun _ _ => by
        rw [list_map_const_sum _ (s2.wt * (((512 : ℚ) ^ (k - 2))⁻¹ * ((8 : ℚ) ^ 4)⁻¹)) _
            (fun _ _ => by rw [mkWE3_wt, hE2_card _ _ hne01]), Finset.length_toList, hcard_emb]),
        Finset.length_toList, hcard_p]),
      List.length_attach, Finset.length_toList]
    have hT1 : ((Finset.powersetCard 2 Shit).card : ℚ) ≤ 1 := by exact_mod_cast hT2c
    have hfp := hfall (m := k - 2) (by omega)
    calc ((Finset.powersetCard 2 Shit).card : ℚ) * (((k * (k - 1) : Nat) : ℚ) * (((∏ i ∈ Finset.range (k - 2), (q - excl.card - i) : Nat) : ℚ) * (s2.wt * (((512 : ℚ) ^ (k - 2))⁻¹ * ((8 : ℚ) ^ 4)⁻¹))))
        ≤ 1 * (((k * (k - 1) : Nat) : ℚ) * (((∏ i ∈ Finset.range (k - 2), (q - excl.card - i) : Nat) : ℚ) * (s2.wt * (((512 : ℚ) ^ (k - 2))⁻¹ * ((8 : ℚ) ^ 4)⁻¹)))) := by
          nlinarith [show (0 : ℚ) ≤ ((k * (k - 1) : Nat) : ℚ) * (((∏ i ∈ Finset.range (k - 2), (q - excl.card - i) : Nat) : ℚ) * (s2.wt * (((512 : ℚ) ^ (k - 2))⁻¹ * ((8 : ℚ) ^ 4)⁻¹))) by
            have := s2.wt_nonneg; positivity]
      _ = s2.wt * ((((k * (k - 1) : Nat) : ℚ) / 4096) * (((∏ i ∈ Finset.range (k - 2), (q - excl.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ (k - 2))⁻¹)) := by
          ring
      _ ≤ s2.wt * ((((k * (k - 1) : Nat) : ℚ) / 4096) * exactFallPow (q - 16) (k - 2) 9) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by positivity)) s2.wt_nonneg

private theorem exists_addRowWithStarE2 {q k : Nat} (hk : 2 ≤ k) (pf : Fin q → HMsgBody) (s2 : SR2A2 q) (hE0 : s2.we.E = ∅)
    (hs2_hit : s2.we.bs.hit (fun ki => (pathToDigits (pf ki.2).path53).1 ki.1))
    (r3 hr3 hr3_lt hr3_ne b3 L hL excl Shit hShit_sub hcross hShit_disj_bs)
    (hShit_c : Shit.card ≤ 2)
    (hdir : ∀ lf ∈ L, ∃ i : Fin q, (i ∈ excl → i ∈ Shit) ∧
      Hit3 (fun u => (pathToDigits (pf u).path53).1) i r3 hr3 b3 lf) :
    ∃ we ∈ addRowWithStarE2 hk s2 hE0 r3 hr3 hr3_lt hr3_ne b3 L hL excl Shit hShit_sub hcross hShit_disj_bs,
      we.hit (fun ki => (pathToDigits (pf ki.2).path53).1 ki.1) := by
  classical
  let pd := fun u => (pathToDigits (pf u).path53).1
  let wf : L → Fin q := fun lf => (hdir lf.1 lf.2).choose
  have hwf_sh : ∀ lf : L, wf lf ∈ excl → wf lf ∈ Shit := fun lf => (hdir lf.1 lf.2).choose_spec.1
  have hwf_hit : ∀ lf : L, Hit3 pd (wf lf) r3 hr3 b3 lf.1 := fun lf => (hdir lf.1 lf.2).choose_spec.2
  have hwf_inj : Function.Injective wf := fun a c hac => Subtype.ext (hit3_inj_same_row (hwf_hit a) (hac ▸ hwf_hit c)).2
  let hitL : Finset (Fin 8) := L.filter fun lf => ∃ h : lf ∈ L, wf ⟨lf, h⟩ ∈ excl
  let T : Finset (Fin q) := hitL.attach.image fun x => wf ⟨x.1, (Finset.mem_filter.mp x.2).1⟩
  have hT_sub : T ⊆ Shit := fun i hi => by
    obtain ⟨⟨lf, hlf⟩, _, rfl⟩ := Finset.mem_image.mp hi; exact hwf_sh _ (Finset.mem_filter.mp hlf).2.2
  have hT_card : T.card = hitL.card := by
    dsimp only [T]
    rw [Finset.card_image_of_injective hitL.attach (fun a c h => Subtype.ext (Subtype.mk.inj (hwf_inj h))), Finset.card_attach]
  have hT_le2 : T.card ≤ 2 := (Finset.card_le_card hT_sub).trans hShit_c
  have hcases : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
  rcases hcases with hc0 | hc1 | hc2
  · -- `c = 0`
    have hhit0 : hitL = ∅ := Finset.card_eq_zero.mp (by omega)
    let eLk : Fin k ↪ Fin 8 := finsetEmbCast3 L hL
    let wfn : Fin k → ↥(Finset.univ \ excl : Finset (Fin q)) := fun j =>
      ⟨wf ⟨eLk j, finsetEmb_mem L _⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => by
        have : eLk j ∈ hitL := Finset.mem_filter.mpr ⟨finsetEmb_mem L _, finsetEmb_mem L _, hm⟩
        rw [hhit0] at this; exact Finset.notMem_empty _ this⟩⟩
    let w : Fin k ↪ ↥(Finset.univ \ excl : Finset (Fin q)) :=
      ⟨wfn, fun a c hac => eLk.injective (congrArg Subtype.val (hwf_inj (congrArg Subtype.val hac)))⟩
    refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩)), ?_⟩
    refine ⟨?_, fun c => absurd c.2 (by simp [mkWE3, hE0])⟩
    dsimp [mkWE3]; exact (BarSpec.hit_append _ _ _ _ _).mpr ⟨hs2_hit, fun j => hwf_hit _⟩
  · -- `c = 1`
    obtain ⟨lf0, hhit_eq⟩ := Finset.card_eq_one.mp (by omega : hitL.card = 1)
    have hlf0_m : lf0 ∈ hitL := by rw [hhit_eq]; exact Finset.mem_singleton_self _
    have hlf0_L : lf0 ∈ L := (Finset.mem_filter.mp hlf0_m).1
    let i0 : Fin q := wf ⟨lf0, hlf0_L⟩
    have hi0_S : i0 ∈ Shit := hwf_sh _ (Finset.mem_filter.mp hlf0_m).2.2
    let L' := L.erase lf0
    have hL' : L'.card = k - 1 := by rw [Finset.card_erase_of_mem hlf0_L, hL]
    let eL' : Fin (k - 1) ↪ Fin 8 := finsetEmbCast3 L' hL'
    let wfn : Fin (k - 1) → ↥(Finset.univ \ excl : Finset (Fin q)) := fun j =>
      have hmL' := finsetEmb_mem L' (Fin.cast hL'.symm j)
      ⟨wf ⟨eL' j, (Finset.mem_erase.mp hmL').2⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => by
        have hmem : eL' j ∈ hitL := Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hmL').2, _, hm⟩
        rw [hhit_eq, Finset.mem_singleton] at hmem
        exact (Finset.mem_erase.mp hmL').1 hmem⟩⟩
    let w : Fin (k - 1) ↪ ↥(Finset.univ \ excl : Finset (Fin q)) :=
      ⟨wfn, fun a c hac => by
        have h1 : (wfn a).1 = (wfn c).1 := congrArg Subtype.val hac
        exact eL'.injective (Subtype.mk.inj (hwf_inj h1))⟩
    refine ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨i0, Finset.mem_toList.mpr hi0_S⟩, List.mem_attach _ _,
      List.mem_flatMap.mpr ⟨⟨lf0, Finset.mem_toList.mpr hlf0_L⟩, List.mem_attach _ _,
        List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩)), ?_⟩
    refine ⟨?_, fun ⟨c, hc⟩ => ?_⟩
    · dsimp [mkWE3]; exact (BarSpec.hit_append _ _ _ _ _).mpr ⟨hs2_hit, fun j => hwf_hit _⟩
    · dsimp [mkWE3] at hc ⊢
      have hnotE : c ∉ s2.we.E := by rw [hE0]; exact Finset.notMem_empty _
      rw [dif_neg hnotE]
      have hmem1 : c ∈ ({(⟨r3.val, by have := r3.isLt; unfold R_MID at *; omega⟩, i0),
          (⟨r3.val + 1, by have := r3.isLt; unfold R_MID at *; omega⟩, i0)} : Finset (Fin 17 × Fin q)) :=
        (Finset.mem_union.mp hc).resolve_left hnotE
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1
      rcases hmem1 with rfl | rfl
      · simp only [↓reduceIte]; exact (hwf_hit ⟨lf0, hlf0_L⟩).2.1
      · have hne : (⟨r3.val + 1, by have := r3.isLt; unfold R_MID at *; omega⟩ : Fin 17) ≠
            ⟨r3.val, by have := r3.isLt; unfold R_MID at *; omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [if_neg hne]; exact (hwf_hit ⟨lf0, hlf0_L⟩).2.2
  · -- `c = 2`
    have hT2M : T ∈ (Finset.powersetCard 2 Shit).toList :=
      Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨hT_sub, hc2⟩)
    let i0 : Fin q := finsetEmb T (Fin.cast hc2.symm ⟨0, by decide⟩)
    let i1 : Fin q := finsetEmb T (Fin.cast hc2.symm ⟨1, by decide⟩)
    have hget : ∀ i ∈ T, ∃ lf : L, lf.1 ∈ hitL ∧ wf lf = i := fun i hi => by
      obtain ⟨⟨lf, hlf⟩, _, rfl⟩ := Finset.mem_image.mp hi
      exact ⟨⟨lf, (Finset.mem_filter.mp hlf).1⟩, hlf, rfl⟩
    obtain ⟨lf0, hlf0_hit, hwf0⟩ := hget i0 (finsetEmb_mem T _)
    obtain ⟨lf1, hlf1_hit, hwf1⟩ := hget i1 (finsetEmb_mem T _)
    have hi01 : i0 ≠ i1 := fun h => by
      have := Fin.cast_injective _ ((finsetEmb T).injective h)
      exact (by decide : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩) this
    have hlf01 : lf0 ≠ lf1 := fun h => hi01 (hwf0.symm.trans (congrArg wf h |>.trans hwf1))
    let p : Fin 2 ↪ L :=
      ⟨fun j => if j.val = 0 then lf0 else lf1, fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp_all [hlf01, hlf01.symm]⟩
    have hhit_pair : hitL = {lf0.1, lf1.1} := by
      apply Finset.eq_of_subset_of_card_le
      · intro lf hlf; simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnot; push Not at hnot
        have hmT : wf ⟨lf, (Finset.mem_filter.mp hlf).1⟩ ∈ T :=
          Finset.mem_image.mpr ⟨⟨lf, hlf⟩, Finset.mem_attach _ _, rfl⟩
        have hTpair : T = {i0, i1} := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx; have hx' : x ∈ ({i0, i1} : Finset (Fin q)) := by
              obtain ⟨j, rfl⟩ : ∃ j : Fin 2, finsetEmb T (Fin.cast hc2.symm j) = x := by
                refine ⟨Fin.cast hc2 (T.equivFin ⟨x, hx⟩), ?_⟩
                simp [finsetEmb]
              fin_cases j <;> simp [i0, i1]
            exact hx'
          · rw [Finset.card_pair hi01, hc2]
        rw [hTpair, Finset.mem_insert, Finset.mem_singleton] at hmT
        rcases hmT with h0 | h1
        · exact hnot.1 (congrArg Subtype.val (hwf_inj (h0.trans hwf0.symm)))
        · exact hnot.2 (congrArg Subtype.val (hwf_inj (h1.trans hwf1.symm)))
      · rw [Finset.card_pair (fun h => hlf01 (Subtype.ext h))]; omega
    let L' := (L.erase lf0.1).erase lf1.1
    have hL' : L'.card = k - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun h => hlf01 (Subtype.ext h.symm), lf1.2⟩),
          Finset.card_erase_of_mem lf0.2, hL]; omega
    let eL' : Fin (k - 2) ↪ Fin 8 := finsetEmbCast3 L' hL'
    let wfn : Fin (k - 2) → ↥(Finset.univ \ excl : Finset (Fin q)) := fun j =>
      have hmL' := finsetEmb_mem L' (Fin.cast hL'.symm j)
      have hne1 := (Finset.mem_erase.mp hmL').1
      have hm0 := (Finset.mem_erase.mp hmL').2
      have hne0 := (Finset.mem_erase.mp hm0).1
      have hmL := (Finset.mem_erase.mp hm0).2
      ⟨wf ⟨eL' j, hmL⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => by
        have hmem : eL' j ∈ hitL := Finset.mem_filter.mpr ⟨hmL, hmL, hm⟩
        rw [hhit_pair, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h0 | h1; exact hne0 h0; exact hne1 h1⟩⟩
    let w : Fin (k - 2) ↪ ↥(Finset.univ \ excl : Finset (Fin q)) :=
      ⟨wfn, fun a c hac => by
        have h1 : (wfn a).1 = (wfn c).1 := congrArg Subtype.val hac
        exact eL'.injective (Subtype.mk.inj (hwf_inj h1))⟩
    refine ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨T, hT2M⟩, List.mem_attach _ _,
      List.mem_flatMap.mpr ⟨p, (by simp only [Finset.mem_toList, Finset.mem_univ]),
        List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩), ?_⟩
    refine ⟨?_, fun ⟨c, hc⟩ => ?_⟩
    · dsimp [mkWE3]; exact (BarSpec.hit_append _ _ _ _ _).mpr ⟨hs2_hit, fun j => hwf_hit _⟩
    · dsimp [mkWE3] at hc ⊢
      have hnotE : c ∉ s2.we.E := by rw [hE0]; exact Finset.notMem_empty _
      rw [dif_neg hnotE]
      have hmem2 := (Finset.mem_union.mp hc).resolve_left hnotE
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
      have hne_row : (⟨r3.val + 1, by have := r3.isLt; unfold R_MID at *; omega⟩ : Fin 17) ≠
          ⟨r3.val, by have := r3.isLt; unfold R_MID at *; omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      rcases hmem2 with rfl | rfl | rfl | rfl
      · dsimp only; rw [if_pos rfl]; change pd i0 _ = _; rw [← hwf0]; exact (hwf_hit lf0).2.1
      · dsimp only; rw [if_neg hne_row, if_pos rfl]; change pd i0 _ = lf0.1; rw [← hwf0]; exact (hwf_hit lf0).2.2
      · dsimp only; rw [if_pos rfl]; change pd i1 _ = _; rw [← hwf1]; exact (hwf_hit lf1).2.1
      · dsimp only; rw [if_neg hne_row]; change pd i1 _ = if i1 = i0 then _ else _; rw [if_neg hi01.symm]; change pd i1 _ = lf1.1; rw [← hwf1]; exact (hwf_hit lf1).2.2

/-- Helper: 2-cell `E` builder on `i0 ∈ s1.W1` at `(r3 - 1, i0)` and `(r3, i0)` for `far_rS`,
    `r3 + 1 = r2`, `r2 + 1 = r1`, `b3 ∉ parentBlks b2` (`56` blocks).
    Gives weight `≤ s2.wt * (fall(q, 8) + (1/8) * fall(q - 12, 7))` per block! -/
private noncomputable def addRowWithW1E2 {q : Nat} (s2 : SR2A2 q) (hE0 : s2.we.E = ∅)
    (r3 : Fin R_MID) (hr3 : 1 ≤ r3.val) (hr3_lt : r3.val < s2.r2.val) (hr3_ne : r3 ≠ s2.base.rStar)
    (hfarS : r3.val + 3 ≤ s2.base.rStar.val ∨ s2.base.rStar.val + 3 ≤ r3.val)
    (hr3_2 : r3.val + 1 = s2.r2.val) (hr2_1 : s2.r2.val + 1 = s2.r1.val)
    (b3 : Fin 64) : List (WeightedExtra q) :=
  let excl12 : Finset (Fin q) := s2.s1.W1 ∪ s2.W2
  let r3_m1 : Fin 17 := ⟨r3.val - 1, by have := r3.isLt; unfold R_MID at *; omega⟩
  let r3_0 : Fin 17 := ⟨r3.val, by have := r3.isLt; unfold R_MID at *; omega⟩
  have hcross12 : ∀ {dm : Nat} (w : Fin dm ↪ ↥(Finset.univ \ excl12 : Finset (Fin q))) (a : Fin s2.we.m) (j : Fin dm),
      s2.we.bs.wi a ≠ (w.trans (Function.Embedding.subtype _)) j ∨ (s2.we.bs.r a).val + 3 ≤ r3.val ∨ r3.val + 3 ≤ (s2.we.bs.r a).val := fun {dm} w a j => by
    rcases s2.hrow_mem a with ⟨hrS, _⟩ | ⟨hr1, _⟩ | ⟨hr2, _⟩
    · right; rw [hrS]; exact hfarS.symm
    · left; intro heq; simp only [Function.Embedding.trans_apply, Function.Embedding.subtype_apply] at heq; exact (Finset.mem_sdiff.mp (w j).2).2 (Finset.mem_union_left _ (heq ▸ s2.hW1_bars a hr1))
    · left; intro heq; simp only [Function.Embedding.trans_apply, Function.Embedding.subtype_apply] at heq; exact (Finset.mem_sdiff.mp (w j).2).2 (Finset.mem_union_right _ (heq ▸ s2.hW2_bars a hr2))
  have hE_old_disj : ∀ {dm : Nat} (w : Fin dm ↪ Fin q) (j : Fin dm), Disjoint s2.we.E (hit3Bar r3 hr3 (w j)) :=
    fun _ _ => by rw [hE0]; exact Finset.disjoint_empty_left _
  -- `c = 0`: `8` witnesses in `univ \ excl12`, `Enew = ∅`
  let br0 : List (WeightedExtra q) :=
    (Finset.univ : Finset (Fin 8 ↪ ↥(Finset.univ \ excl12 : Finset (Fin q)))).toList.map fun w =>
      mkWE3 s2 r3 hr3 hr3_lt hr3_ne b3 (Function.Embedding.refl _) (w.trans (Function.Embedding.subtype _))
        (hcross12 w) (hE_old_disj _) ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _))
        (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)
  -- `c = 1`: `i0 ∈ s1.W1`, `7` witnesses avoiding `b1/8` in `univ \ excl12`, `Enew = {(r3-1, i0), (r3, i0)}`
  let br1 : List (WeightedExtra q) :=
    s2.s1.W1.toList.attach.flatMap fun ⟨i0, hi0M⟩ =>
      have hi0 : i0 ∈ s2.s1.W1 := Finset.mem_toList.mp hi0M
      let E1 : Finset (Fin 17 × Fin q) := {(r3_m1, i0), (r3_0, i0)}
      let vals1 : E1 → Fin 8 := fun c =>
        if c.1.1 = r3_m1 then ⟨b3.val / 8, by omega⟩ else ⟨b3.val % 8, Nat.mod_lt _ (by decide)⟩
      have hdisj21 := s2.hW2_disj_W1 (Or.inl hr2_1)
      have hE1_bs : Disjoint E1 (Finset.univ.biUnion fun a : Fin s2.we.m => hit3Bar (s2.we.bs.r a) (s2.we.bs.hr a) (s2.we.bs.wi a)) :=
        Finset.disjoint_left.mpr fun c hc hbi => by
          obtain ⟨a, _, hab⟩ := Finset.mem_biUnion.mp hbi
          simp only [E1, Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl <;> (
            simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hab
            rcases s2.hrow_mem a with ⟨hrS, _⟩ | ⟨hr1, _⟩ | ⟨hr2, _⟩
            · rcases hab with ⟨ek, _⟩ | ⟨ek, _⟩ | ⟨ek, _⟩ <;>
                (have hv := congrArg Fin.val ek; have _hb : s2.base.rStar.val = s2.s1.base.rStar.val := rfl; dsimp [r3_m1, r3_0] at hv; rw [hrS] at hv; omega)
            · rcases hab with ⟨ek, _⟩ | ⟨ek, _⟩ | ⟨ek, _⟩ <;>
                (have hv := congrArg Fin.val ek; have _hr1 : s2.r1.val = s2.s1.r1.val := rfl; dsimp [r3_m1, r3_0] at hv; rw [hr1] at hv; omega)
            · rcases hab with ⟨_, ei⟩ | ⟨_, ei⟩ | ⟨_, ei⟩ <;>
                exact Finset.disjoint_right.mp hdisj21 hi0 (ei ▸ s2.hW2_bars a hr2))
      (Finset.univ : Finset (Fin 7 ↪ ↥(Finset.univ \ excl12 : Finset (Fin q)))).toList.map fun w =>
        mkWE3 s2 r3 hr3 hr3_lt hr3_ne b3 (leavesAvoiding1 ⟨s2.s1.b1.val / 8, by omega⟩) (w.trans (Function.Embedding.subtype _))
          (hcross12 w) (hE_old_disj _) E1 vals1 (by rw [hE0]; exact Finset.disjoint_empty_right _) hE1_bs
          (fun j => Finset.disjoint_left.mpr fun c hc hbar => by
            have hne : i0 ≠ (w j).1 := fun h => (Finset.mem_sdiff.mp (w j).2).2 (Finset.mem_union_left _ (h ▸ hi0))
            simp only [E1, Finset.mem_insert, Finset.mem_singleton] at hc
            rcases hc with rfl | rfl <;> (
              simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hbar
              rcases hbar with ⟨_, ei⟩ | ⟨_, ei⟩ | ⟨_, ei⟩ <;> exact hne ei))
  br0 ++ br1

private theorem sum_addRowWithW1E2_wt_le {q : Nat} (hq : q ≤ 84) (s2 : SR2A2 q) (hE0 : s2.we.E = ∅)
    (r3 hr3 hr3_lt hr3_ne hfarS hr3_2 hr2_1 b3)
    (hW1_le : s2.s1.W1.card ≤ 8) (hW2_ge6 : 6 ≤ s2.W2.card) :
    ((addRowWithW1E2 s2 hE0 r3 hr3 hr3_lt hr3_ne hfarS hr3_2 hr2_1 b3).map WeightedExtra.wt).sum ≤
      s2.wt * (exactFallPow q 8 9 + (if q ≥ 12 then (1 / 8 : ℚ) * exactFallPow (q - 12) 7 9 else 0)) := by
  classical
  set excl12 : Finset (Fin q) := s2.s1.W1 ∪ s2.W2
  have h12 : 12 ≤ excl12.card := by
    rw [Finset.card_union_of_disjoint (s2.hW2_disj_W1 (Or.inl hr2_1)).symm]
    have := s2.s1.hW1_ge; omega
  have hcard_emb : ∀ m : Nat, (Finset.univ : Finset (Fin m ↪ ↥(Finset.univ \ excl12 : Finset (Fin q)))).card =
      ∏ i ∈ Finset.range m, (q - excl12.card - i) := fun m => by
    rw [Finset.card_univ, card_embedding_fin_any, Fintype.card_coe,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  unfold addRowWithW1E2
  simp only [List.map_append, List.sum_append, mul_add]
  refine add_le_add ?_ ?_
  · simp only [List.map_map, Function.comp_def]
    refine (list_map_const_sum _ (s2.wt * (((512 : ℚ) ^ 8)⁻¹ * ((8 : ℚ) ^ (∅ : Finset (Fin 17 × Fin q)).card)⁻¹)) _
        (fun _ _ => mkWE3_wt ..)).trans_le ?_
    rw [Finset.length_toList, hcard_emb]
    simp only [Finset.card_empty, pow_zero, inv_one, mul_one]
    have hmono : (∏ i ∈ Finset.range 8, (q - excl12.card - i)) ≤ ∏ i ∈ Finset.range 8, (q - i) :=
      Finset.prod_le_prod' fun i _ => by omega
    have hfp := fallPow_mul_inv_le_exactFallPow (q := q) (k := 8) (by decide) (by omega)
    calc ((∏ i ∈ Finset.range 8, (q - excl12.card - i) : Nat) : ℚ) * (s2.wt * ((512 : ℚ) ^ 8)⁻¹)
        ≤ ((∏ i ∈ Finset.range 8, (q - i) : Nat) : ℚ) * (s2.wt * ((512 : ℚ) ^ 8)⁻¹) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hmono) (mul_nonneg s2.wt_nonneg (by positivity))
      _ = s2.wt * ((∏ i ∈ Finset.range 8, ((q - i : Nat) : ℚ)) * ((512 : ℚ) ^ 8)⁻¹) := by push_cast; ring
      _ ≤ s2.wt * exactFallPow q 8 9 := mul_le_mul_of_nonneg_left hfp s2.wt_nonneg
  · by_cases hq12 : q ≥ 12
    · simp only [hq12, ↓reduceIte, List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
      have hE1_card : ∀ i0 : Fin q,
          (({(⟨r3.val - 1, by have := r3.isLt; unfold R_MID at *; omega⟩, i0),
             (⟨r3.val, by have := r3.isLt; unfold R_MID at *; omega⟩, i0)} : Finset (Fin 17 × Fin q)).card) = 2 := fun i0 =>
        Finset.card_pair fun h => by have := congrArg (fun x : Fin 17 × Fin q => x.1.val) h; dsimp at this; omega
      rw [list_map_const_sum _ _ _ (fun _ _ => by
        rw [list_map_const_sum _ (s2.wt * (((512 : ℚ) ^ 7)⁻¹ * ((8 : ℚ) ^ 2)⁻¹)) _
            (fun _ _ => by rw [mkWE3_wt, hE1_card]), Finset.length_toList, hcard_emb]),
        List.length_attach, Finset.length_toList]
      have hW8 : (s2.s1.W1.card : ℚ) ≤ 8 := by exact_mod_cast hW1_le
      have hmono : (∏ i ∈ Finset.range 7, (q - excl12.card - i)) ≤ ∏ i ∈ Finset.range 7, (q - 12 - i) :=
        Finset.prod_le_prod' fun i _ => by omega
      have hfp := fallPow_mul_inv_le_exactFallPow (q := q - 12) (k := 7) (by decide) (by omega)
      calc (s2.s1.W1.card : ℚ) * (((∏ i ∈ Finset.range 7, (q - excl12.card - i) : Nat) : ℚ) * (s2.wt * (((512 : ℚ) ^ 7)⁻¹ * ((8 : ℚ) ^ 2)⁻¹)))
          ≤ 8 * (((∏ i ∈ Finset.range 7, (q - 12 - i) : Nat) : ℚ) * (s2.wt * (((512 : ℚ) ^ 7)⁻¹ * ((8 : ℚ) ^ 2)⁻¹))) := by
            have h1 : ((∏ i ∈ Finset.range 7, (q - excl12.card - i) : Nat) : ℚ) ≤ ((∏ i ∈ Finset.range 7, (q - 12 - i) : Nat) : ℚ) := by
              exact_mod_cast hmono
            have hnn : 0 ≤ s2.wt * (((512 : ℚ) ^ 7)⁻¹ * ((8 : ℚ) ^ 2)⁻¹) := mul_nonneg s2.wt_nonneg (by positivity)
            exact mul_le_mul hW8 (mul_le_mul_of_nonneg_right h1 hnn) (mul_nonneg (Nat.cast_nonneg _) hnn) (by norm_num)
        _ = s2.wt * ((1 / 8 : ℚ) * ((∏ i ∈ Finset.range 7, ((q - 12 - i : Nat) : ℚ)) * ((512 : ℚ) ^ 7)⁻¹)) := by push_cast; ring
        _ ≤ s2.wt * ((1 / 8 : ℚ) * exactFallPow (q - 12) 7 9) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by norm_num)) s2.wt_nonneg
    · simp only [hq12, ↓reduceIte, mul_zero]
      have hemp : (Finset.univ : Finset (Fin 7 ↪ ↥(Finset.univ \ excl12 : Finset (Fin q)))).toList = [] := by
        rw [Finset.toList_eq_nil, Finset.eq_empty_iff_forall_notMem]
        intro w _; have hle := Fintype.card_le_of_injective w w.injective
        simp only [Fintype.card_fin, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at hle; omega
      have hfnil : ∀ {α β : Type} (L : List α) (f : α → List β), (∀ a ∈ L, f a = []) → L.flatMap f = [] := fun L f hf => by
        induction L with | nil => rfl | cons x tl ih => simp [hf x (List.mem_cons_self ..), ih fun y hy => hf y (List.mem_cons_of_mem _ hy)]
      exact le_of_eq (by rw [hfnil _ _ fun _ _ => by rw [hemp]; rfl]; rfl)

/-! ### 4. Complete 3rd-Step Extension `extendA3` (`≤ s2.wt * fExt2A_q q` Pointwise!) -/

/-- Pick a deterministic 6-element subset of `(univ.erase a).erase b` (card is `6` or `7`). -/
private noncomputable def leavesAvoiding2Set (a b : Fin 8) : Finset (Fin 8) :=
  have hc : 6 ≤ ((Finset.univ.erase a).erase b).card := by
    have h1 : ((Finset.univ : Finset (Fin 8)).erase a).card = 7 := by simp
    by_cases h : b ∈ (Finset.univ : Finset (Fin 8)).erase a
    · rw [Finset.card_erase_of_mem h, h1]
    · rw [Finset.erase_eq_of_notMem h, h1]; omega
  (Finset.exists_subset_card_eq hc).choose

private theorem leavesAvoiding2Set_spec (a b : Fin 8) :
    leavesAvoiding2Set a b ⊆ (Finset.univ.erase a).erase b ∧ (leavesAvoiding2Set a b).card = 6 := by
  classical
  have hc : 6 ≤ ((Finset.univ.erase a).erase b).card := by
    have h1 : ((Finset.univ : Finset (Fin 8)).erase a).card = 7 := by simp
    by_cases h : b ∈ (Finset.univ : Finset (Fin 8)).erase a
    · rw [Finset.card_erase_of_mem h, h1]
    · rw [Finset.erase_eq_of_notMem h, h1]; omega
  exact (Finset.exists_subset_card_eq hc).choose_spec

private theorem hcrossA3_Wstar_lt {q dm : Nat} (s2 : SR2A2 q) (r3 : Fin R_MID)
    (hfar2 : r3.val + 3 ≤ s2.r2.val)
    (w : Fin dm ↪ ↥(Finset.univ \ s2.base.Wstar : Finset (Fin q))) (a : Fin s2.we.m) (j : Fin dm) :
    s2.we.bs.wi a ≠ (w.trans (Function.Embedding.subtype _)) j ∨ (s2.we.bs.r a).val + 3 ≤ r3.val ∨ r3.val + 3 ≤ (s2.we.bs.r a).val := by
  rcases s2.hrow_mem a with ⟨hrS, _⟩ | ⟨hr1, _⟩ | ⟨hr2, _⟩
  · left; intro heq; simp only [Function.Embedding.trans_apply, Function.Embedding.subtype_apply] at heq
    exact (Finset.mem_sdiff.mp (w j).2).2 (heq ▸ s2.hWstar_bars a hrS)
  · right; right; rw [hr1]; have := s2.hr2_lt; have _ : s2.r1.val = s2.s1.r1.val := rfl; omega
  · right; right; rw [hr2]; exact hfar2

private theorem hcrossA3_W2 {q dm : Nat} (s2 : SR2A2 q) (r3 : Fin R_MID)
    (hfarS : r3.val + 3 ≤ s2.base.rStar.val ∨ s2.base.rStar.val + 3 ≤ r3.val)
    (hfar1 : r3.val + 3 ≤ s2.r1.val)
    (w : Fin dm ↪ ↥(Finset.univ \ s2.W2 : Finset (Fin q))) (a : Fin s2.we.m) (j : Fin dm) :
    s2.we.bs.wi a ≠ (w.trans (Function.Embedding.subtype _)) j ∨ (s2.we.bs.r a).val + 3 ≤ r3.val ∨ r3.val + 3 ≤ (s2.we.bs.r a).val := by
  rcases s2.hrow_mem a with ⟨hrS, _⟩ | ⟨hr1, _⟩ | ⟨hr2, _⟩
  · right; rw [hrS]; exact hfarS.symm
  · right; right; rw [hr1]; exact hfar1
  · left; intro heq; simp only [Function.Embedding.trans_apply, Function.Embedding.subtype_apply] at heq
    exact (Finset.mem_sdiff.mp (w j).2).2 (heq ▸ s2.hW2_bars a hr2)

private theorem hcrossA3_12 {q dm : Nat} (s2 : SR2A2 q) (r3 : Fin R_MID)
    (hfarS : r3.val + 3 ≤ s2.base.rStar.val ∨ s2.base.rStar.val + 3 ≤ r3.val)
    (w : Fin dm ↪ ↥(Finset.univ \ (s2.s1.W1 ∪ s2.W2) : Finset (Fin q))) (a : Fin s2.we.m) (j : Fin dm) :
    s2.we.bs.wi a ≠ (w.trans (Function.Embedding.subtype _)) j ∨ (s2.we.bs.r a).val + 3 ≤ r3.val ∨ r3.val + 3 ≤ (s2.we.bs.r a).val := by
  rcases s2.hrow_mem a with ⟨hrS, _⟩ | ⟨hr1, _⟩ | ⟨hr2, _⟩
  · right; rw [hrS]; exact hfarS.symm
  · left; intro heq; simp only [Function.Embedding.trans_apply, Function.Embedding.subtype_apply] at heq
    exact (Finset.mem_sdiff.mp (w j).2).2 (Finset.mem_union_left _ (heq ▸ s2.hW1_bars a hr1))
  · left; intro heq; simp only [Function.Embedding.trans_apply, Function.Embedding.subtype_apply] at heq
    exact (Finset.mem_sdiff.mp (w j).2).2 (Finset.mem_union_right _ (heq ▸ s2.hW2_bars a hr2))

private theorem hcrossA3_S2 {q dm : Nat} (s2 : SR2A2 q) (r3 : Fin R_MID)
    (hfar1 : r3.val + 3 ≤ s2.r1.val)
    (w : Fin dm ↪ ↥(Finset.univ \ (s2.base.Wstar ∪ s2.W2) : Finset (Fin q))) (a : Fin s2.we.m) (j : Fin dm) :
    s2.we.bs.wi a ≠ (w.trans (Function.Embedding.subtype _)) j ∨ (s2.we.bs.r a).val + 3 ≤ r3.val ∨ r3.val + 3 ≤ (s2.we.bs.r a).val := by
  rcases s2.hrow_mem a with ⟨hrS, _⟩ | ⟨hr1, _⟩ | ⟨hr2, _⟩
  · left; intro heq; simp only [Function.Embedding.trans_apply, Function.Embedding.subtype_apply] at heq
    exact (Finset.mem_sdiff.mp (w j).2).2 (Finset.mem_union_left _ (heq ▸ s2.hWstar_bars a hrS))
  · right; right; rw [hr1]; exact hfar1
  · left; intro heq; simp only [Function.Embedding.trans_apply, Function.Embedding.subtype_apply] at heq
    exact (Finset.mem_sdiff.mp (w j).2).2 (Finset.mem_union_right _ (heq ▸ s2.hW2_bars a hr2))

private theorem hcrossA3_All {q dm : Nat} (s2 : SR2A2 q) (r3 : Fin R_MID)
    (w : Fin dm ↪ ↥(Finset.univ \ (s2.base.Wstar ∪ s2.s1.W1 ∪ s2.W2) : Finset (Fin q))) (a : Fin s2.we.m) (j : Fin dm) :
    s2.we.bs.wi a ≠ (w.trans (Function.Embedding.subtype _)) j ∨ (s2.we.bs.r a).val + 3 ≤ r3.val ∨ r3.val + 3 ≤ (s2.we.bs.r a).val := by
  left; have hn := (Finset.mem_sdiff.mp (w j).2).2; intro heq
  simp only [Function.Embedding.trans_apply, Function.Embedding.subtype_apply] at heq
  rcases s2.hrow_mem a with ⟨hrS, _⟩ | ⟨hr1, _⟩ | ⟨hr2, _⟩
  · exact hn (Finset.mem_union_left _ (Finset.mem_union_left _ (heq ▸ s2.hWstar_bars a hrS)))
  · exact hn (Finset.mem_union_left _ (Finset.mem_union_right _ (heq ▸ s2.hW1_bars a hr1)))
  · exact hn (Finset.mem_union_right _ (heq ▸ s2.hW2_bars a hr2))

private theorem hEoldA3_disj {q dm : Nat} (s2 : SR2A2 q) (hE0 : s2.we.E = ∅)
    (r3 : Fin R_MID) (hr3 : 1 ≤ r3.val) (w : Fin dm ↪ Fin q) (j : Fin dm) :
    Disjoint s2.we.E (hit3Bar r3 hr3 (w j)) := by
  rw [hE0]; exact Finset.disjoint_empty_left _

private noncomputable def extendA3Mode0 {q : Nat} (s2 : SR2A2 q)
    (hmode0 : s2.we.E ≠ ∅ ∨ (s2.r2.val = s2.base.rStar.val + 2 ∧ s2.r1.val = s2.base.rStar.val + 3 ∧ s2.base.rStar.val = 12)) :
    List (WeightedExtra q) :=
  let b := s2.base; let rS := b.rStar; let r1 := s2.r1; let r2 := s2.r2
  have _hrS_v : rS.val = s2.s1.base.rStar.val := rfl
  have _hrS_b : rS.val = s2.base.rStar.val := rfl
  have _hr1_v : r1.val = s2.s1.r1.val := rfl
  have _hr1_2 : r1.val = s2.r1.val := rfl
  have _hr2_v : r2.val = s2.r2.val := rfl
  have hr2_p2 : r2.val = rS.val + 2 := by
    rcases hmode0 with hE | h12
    · obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hE; exact (s2.hE_loc c hc).2.1
    · exact h12.1
  have hE_disj_le : ∀ (r3 : Fin R_MID) (hr3 : 1 ≤ r3.val) (_ : r3.val + 1 ≤ rS.val) (i : Fin q),
      Disjoint s2.we.E (hit3Bar r3 hr3 i) := fun r3 hr3 hle i =>
    Finset.disjoint_left.mpr fun c hc hbar => by
      have hloc := (s2.hE_loc c hc).2.2.1
      simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton] at hbar
      rcases hbar with rfl | rfl | rfl <;> (dsimp at hloc; omega)
  let rFar := (rowsPos.filter fun r3 : Fin R_MID => r3.val + 3 ≤ rS.val).toList
  let rNear := (rowsPos.filter fun r3 : Fin R_MID => r3.val + 2 = rS.val ∨ r3.val + 1 = rS.val).toList
  (rFar.attach.flatMap fun ⟨r3, hrM⟩ =>
    let hf := Finset.mem_filter.mp (Finset.mem_toList.mp hrM)
    have hr3 : 1 ≤ r3.val := (Finset.mem_filter.mp hf.1).2
    have hfar := hf.2
    (Finset.univ : Finset (Fin 64)).toList.flatMap fun b3 =>
      (Finset.univ : Finset (Fin 8 ↪ Fin q)).toList.map fun w =>
        mkWE3 s2 r3 hr3 (by omega) (fun h => by have := congrArg Fin.val h; omega) b3 (Function.Embedding.refl _) w
          (fun a _ => by rcases s2.hrow_mem a with ⟨hrS, _⟩ | ⟨hr1, _⟩ | ⟨hr2, _⟩ <;> (right; right; dsimp [b, rS, r1, r2, SR2A2.base, SR2A2.r1] at *; have := s2.hr2_lt; omega))
          (fun j => hE_disj_le r3 hr3 (by omega) (w j))
          ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _))
          (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)) ++
  (rNear.attach.flatMap fun ⟨r3, hrM⟩ =>
    let hf := Finset.mem_filter.mp (Finset.mem_toList.mp hrM)
    have hr3 : 1 ≤ r3.val := (Finset.mem_filter.mp hf.1).2
    have hnear := hf.2
    (Finset.univ : Finset (Fin 64)).toList.flatMap fun b3 =>
      (Finset.powersetCard 6 (Finset.univ : Finset (Fin 8))).toList.attach.flatMap fun ⟨L6, hLM⟩ =>
        have hL6 : L6.card = 6 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hLM)).2
        let eL : Fin 6 ↪ Fin 8 := finsetEmbCast3 L6 hL6
        (Finset.univ : Finset (Fin 6 ↪ ↥(Finset.univ \ b.Wstar : Finset (Fin q)))).toList.map fun w =>
          mkWE3 s2 r3 hr3 (by omega) (fun h => by have := congrArg Fin.val h; omega) b3 eL (w.trans (Function.Embedding.subtype _))
            (hcrossA3_Wstar_lt s2 r3 (by omega) w) (fun j => hE_disj_le r3 hr3 (by omega) ((w.trans (Function.Embedding.subtype _)) j))
            ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _))
            (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _))

private noncomputable def extendA3Mode1 {q : Nat} (s2 : SR2A2 q) (hE0 : s2.we.E = ∅)
    (hmode1 : s2.r2.val + 2 = s2.base.rStar.val ∧ s2.r1.val + 1 = s2.base.rStar.val) :
    List (WeightedExtra q) :=
  let b := s2.base; let rS := b.rStar; let r1 := s2.r1; let r2 := s2.r2
  have _hrS_v : rS.val = s2.s1.base.rStar.val := rfl
  have _hrS_b : rS.val = s2.base.rStar.val := rfl
  have _hr1_v : r1.val = s2.s1.r1.val := rfl
  have _hr1_2 : r1.val = s2.r1.val := rfl
  have _hr2_v : r2.val = s2.r2.val := rfl
  let excl12 : Finset (Fin q) := s2.s1.W1 ∪ s2.W2
  let rF := (rowsPos.filter fun r3 : Fin R_MID => r3.val + 3 ≤ r2.val).toList
  ((rF.attach.flatMap fun ⟨r3, hrM⟩ =>
    let hf := Finset.mem_filter.mp (Finset.mem_toList.mp hrM)
    have hr3 : 1 ≤ r3.val := (Finset.mem_filter.mp hf.1).2
    have hfar := hf.2
    (Finset.univ : Finset (Fin 64)).toList.flatMap fun b3 =>
      (Finset.univ : Finset (Fin 8 ↪ Fin q)).toList.map fun w =>
        mkWE3 s2 r3 hr3 (by omega) (fun h => by have := congrArg Fin.val h; omega) b3 (Function.Embedding.refl _) w
          (fun a _ => by rcases s2.hrow_mem a with ⟨hrS, _⟩ | ⟨hr1, _⟩ | ⟨hr2, _⟩ <;> (right; right; dsimp [b, rS, r1, r2, SR2A2.base, SR2A2.r1] at *; omega))
          (hEoldA3_disj s2 hE0 r3 hr3 w) ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _))
          (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)) ++
  (if hc : 3 ≤ r2.val then
    let r3 : Fin R_MID := ⟨r2.val - 2, by have := r2.isLt; unfold R_MID at *; omega⟩
    (Finset.univ : Finset (Fin 64)).toList.flatMap fun b3 =>
      (Finset.univ : Finset (Fin 7 ↪ ↥(Finset.univ \ s2.W2 : Finset (Fin q)))).toList.map fun w =>
        mkWE3 s2 r3 (by dsimp [r3]; omega) (by dsimp [r3]; omega) (fun h => by have := congrArg Fin.val h; dsimp [r3] at this; omega)
          b3 (leavesAvoiding1 ⟨s2.b2.val / 8, by omega⟩) (w.trans (Function.Embedding.subtype _))
          (hcrossA3_W2 s2 r3 (by dsimp [r3]; omega) (by dsimp [r3]; omega) w) (hEoldA3_disj s2 hE0 r3 _ _)
          ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _))
          (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)
  else [])) ++
  (if hc : 2 ≤ r2.val then
    let r3 : Fin R_MID := ⟨r2.val - 1, by have := r2.isLt; unfold R_MID at *; omega⟩
    ((Finset.univ \ parentBlks s2.b2).toList.flatMap fun b3 =>
      (Finset.univ : Finset (Fin 7 ↪ ↥(Finset.univ \ excl12 : Finset (Fin q)))).toList.map fun w =>
        mkWE3 s2 r3 (by dsimp [r3]; omega) (by dsimp [r3]; omega) (fun h => by have := congrArg Fin.val h; dsimp [r3] at this; omega)
          b3 (leavesAvoiding1 ⟨s2.s1.b1.val / 8, by omega⟩) (w.trans (Function.Embedding.subtype _))
          (hcrossA3_12 s2 r3 (by dsimp [r3]; omega) w) (hEoldA3_disj s2 hE0 r3 _ _)
          ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _))
          (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)) ++
    ((parentBlks s2.b2).toList.flatMap fun b3 =>
      let L6 := leavesAvoiding2Set ⟨s2.b2.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨s2.s1.b1.val / 8, by omega⟩
      have hL6 := (leavesAvoiding2Set_spec ⟨s2.b2.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨s2.s1.b1.val / 8, by omega⟩).2
      let eL : Fin 6 ↪ Fin 8 := finsetEmbCast3 L6 hL6
      (Finset.univ : Finset (Fin 6 ↪ ↥(Finset.univ \ excl12 : Finset (Fin q)))).toList.map fun w =>
        mkWE3 s2 r3 (by dsimp [r3]; omega) (by dsimp [r3]; omega) (fun h => by have := congrArg Fin.val h; dsimp [r3] at this; omega)
          b3 eL (w.trans (Function.Embedding.subtype _))
          (hcrossA3_12 s2 r3 (by dsimp [r3]; omega) w) (hEoldA3_disj s2 hE0 r3 _ _)
          ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _))
          (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _))
  else [])

private noncomputable def extendA3Br1 {q : Nat} (s2 : SR2A2 q) (hE0 : s2.we.E = ∅) : List (WeightedExtra q) :=
  let rS := s2.base.rStar; let r2 := s2.r2
  have _hrS_b : rS.val = s2.base.rStar.val := rfl
  have _hr2_v : r2.val = s2.r2.val := rfl
  let R1 := rowsPos.filter fun r3 : Fin R_MID => (r3.val + 3 ≤ rS.val ∨ rS.val + 3 ≤ r3.val) ∧ r3.val + 3 ≤ r2.val
  R1.toList.attach.flatMap fun ⟨r3, hrM⟩ =>
    let hf := Finset.mem_filter.mp (Finset.mem_toList.mp hrM)
    have hr3 : 1 ≤ r3.val := (Finset.mem_filter.mp hf.1).2
    have hfarS := hf.2.1; have hfar2 := hf.2.2
    (Finset.univ : Finset (Fin 64)).toList.flatMap fun b3 =>
      (Finset.univ : Finset (Fin 8 ↪ Fin q)).toList.map fun w =>
        mkWE3 s2 r3 hr3 (by omega) (fun h => by have := congrArg Fin.val h; omega) b3 (Function.Embedding.refl _) w
          (fun a _ => by rcases s2.hrow_mem a with ⟨hrS, _⟩ | ⟨hr1, _⟩ | ⟨hr2, _⟩; right; rw [hrS]; exact hfarS.symm; right; right; rw [hr1]; have := s2.hr2_lt; have _ : s2.r1.val = s2.s1.r1.val := rfl; omega; right; right; rw [hr2]; exact hfar2)
          (hEoldA3_disj s2 hE0 r3 hr3 w) ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _))
          (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)

private noncomputable def extendA3Br2 {q : Nat} (s2 : SR2A2 q) (hE0 : s2.we.E = ∅) : List (WeightedExtra q) :=
  let rS := s2.base.rStar; let r1 := s2.r1; let r2 := s2.r2
  have _hrS_v : rS.val = s2.s1.base.rStar.val := rfl
  have _hrS_b : rS.val = s2.base.rStar.val := rfl
  have _hr1_v : r1.val = s2.s1.r1.val := rfl
  have _hr1_2 : r1.val = s2.r1.val := rfl
  have _hr2_v : r2.val = s2.r2.val := rfl
  if hcond : 2 ≤ r2.val ∧ (r2.val - 1 + 3 ≤ rS.val ∨ rS.val + 3 ≤ r2.val - 1) ∧ r2.val + 2 ≤ r1.val then
    let r3 : Fin R_MID := ⟨r2.val - 1, by have := r2.isLt; unfold R_MID at *; omega⟩
    ((Finset.univ \ parentBlks s2.b2).toList.flatMap fun b3 =>
      (Finset.univ : Finset (Fin 8 ↪ ↥(Finset.univ \ s2.W2 : Finset (Fin q)))).toList.map fun w =>
        mkWE3 s2 r3 (by dsimp [r3]; omega) (by dsimp [r3]; omega) (fun h => by have := congrArg Fin.val h; dsimp [r3] at this; omega)
          b3 (Function.Embedding.refl _) (w.trans (Function.Embedding.subtype _))
          (hcrossA3_W2 s2 r3 hcond.2.1 (by dsimp [r3]; omega) w) (hEoldA3_disj s2 hE0 r3 _ _)
          ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _))
          (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)) ++
    ((parentBlks s2.b2).toList.flatMap fun b3 =>
      (Finset.univ : Finset (Fin 7 ↪ ↥(Finset.univ \ s2.W2 : Finset (Fin q)))).toList.map fun w =>
        mkWE3 s2 r3 (by dsimp [r3]; omega) (by dsimp [r3]; omega) (fun h => by have := congrArg Fin.val h; dsimp [r3] at this; omega)
          b3 (leavesAvoiding1 ⟨s2.b2.val % 8, Nat.mod_lt _ (by decide)⟩) (w.trans (Function.Embedding.subtype _))
          (hcrossA3_W2 s2 r3 hcond.2.1 (by dsimp [r3]; omega) w) (hEoldA3_disj s2 hE0 r3 _ _)
          ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _))
          (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _))
  else []

private noncomputable def extendA3Br3 {q : Nat} (s2 : SR2A2 q) (hE0 : s2.we.E = ∅) : List (WeightedExtra q) :=
  let rS := s2.base.rStar; let r1 := s2.r1; let r2 := s2.r2
  have _hrS_v : rS.val = s2.s1.base.rStar.val := rfl
  have _hrS_b : rS.val = s2.base.rStar.val := rfl
  have _hr1_v : r1.val = s2.s1.r1.val := rfl
  have _hr1_2 : r1.val = s2.r1.val := rfl
  have _hr2_v : r2.val = s2.r2.val := rfl
  let excl12 : Finset (Fin q) := s2.s1.W1 ∪ s2.W2
  if hcond : 2 ≤ r2.val ∧ (r2.val - 1 + 3 ≤ rS.val ∨ rS.val + 3 ≤ r2.val - 1) ∧ r2.val + 1 = r1.val then
    let r3 : Fin R_MID := ⟨r2.val - 1, by have := r2.isLt; unfold R_MID at *; omega⟩
    ((Finset.univ \ parentBlks s2.b2).toList.flatMap fun b3 =>
      addRowWithW1E2 s2 hE0 r3 (by dsimp [r3]; omega) (by dsimp [r3]; omega)
        (fun h => by have := congrArg Fin.val h; dsimp [r3] at this; omega) hcond.2.1 (by dsimp [r3]; omega) hcond.2.2 b3) ++
    ((parentBlks s2.b2).toList.flatMap fun b3 =>
      let L6 := leavesAvoiding2Set ⟨s2.b2.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨s2.s1.b1.val / 8, by omega⟩
      have hL6 := (leavesAvoiding2Set_spec ⟨s2.b2.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨s2.s1.b1.val / 8, by omega⟩).2
      let eL : Fin 6 ↪ Fin 8 := finsetEmbCast3 L6 hL6
      (Finset.univ : Finset (Fin 6 ↪ ↥(Finset.univ \ excl12 : Finset (Fin q)))).toList.map fun w =>
        mkWE3 s2 r3 (by dsimp [r3]; omega) (by dsimp [r3]; omega) (fun h => by have := congrArg Fin.val h; dsimp [r3] at this; omega)
          b3 eL (w.trans (Function.Embedding.subtype _))
          (hcrossA3_12 s2 r3 hcond.2.1 w) (hEoldA3_disj s2 hE0 r3 _ _)
          ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _))
          (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _))
  else []

private noncomputable def extendA3Br4 {q : Nat} (s2 : SR2A2 q) (hE0 : s2.we.E = ∅) : List (WeightedExtra q) :=
  let rS := s2.base.rStar; let r2 := s2.r2
  have _hrS_v : rS.val = s2.s1.base.rStar.val := rfl
  have _hrS_b : rS.val = s2.base.rStar.val := rfl
  have _hr2_v : r2.val = s2.r2.val := rfl
  if hcond : 3 ≤ r2.val ∧ (r2.val - 2 + 3 ≤ rS.val ∨ rS.val + 3 ≤ r2.val - 2) then
    let r3 : Fin R_MID := ⟨r2.val - 2, by have := r2.isLt; unfold R_MID at *; omega⟩
    (Finset.univ : Finset (Fin 64)).toList.flatMap fun b3 =>
      (Finset.univ : Finset (Fin 7 ↪ ↥(Finset.univ \ s2.W2 : Finset (Fin q)))).toList.map fun w =>
        mkWE3 s2 r3 (by dsimp [r3]; omega) (by dsimp [r3]; omega) (fun h => by have := congrArg Fin.val h; dsimp [r3] at this; omega)
          b3 (leavesAvoiding1 ⟨s2.b2.val / 8, by omega⟩) (w.trans (Function.Embedding.subtype _))
          (hcrossA3_W2 s2 r3 hcond.2 (by dsimp [r3]; have := s2.hr2_lt; have _ : s2.r1.val = s2.s1.r1.val := rfl; omega) w) (hEoldA3_disj s2 hE0 r3 _ _)
          ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _))
          (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)
  else []

private noncomputable def extendA3Br5 {q : Nat} (s2 : SR2A2 q) (hE0 : s2.we.E = ∅) : List (WeightedExtra q) :=
  let b := s2.base; let rS := b.rStar; let r2 := s2.r2
  have _hrS_b : rS.val = s2.base.rStar.val := rfl
  have _hr2_v : r2.val = s2.r2.val := rfl
  let R5 := rowsPos.filter fun r3 : Fin R_MID =>
    (r3.val + 2 = rS.val ∨ r3.val + 1 = rS.val ∨ rS.val + 2 = r3.val) ∧ r3.val + 3 ≤ r2.val
  R5.toList.attach.flatMap fun ⟨r3, hrM⟩ =>
    let hf := Finset.mem_filter.mp (Finset.mem_toList.mp hrM)
    have hr3 : 1 ≤ r3.val := (Finset.mem_filter.mp hf.1).2
    have hnear := hf.2.1; have hfar2 := hf.2.2
    (Finset.univ : Finset (Fin 64)).toList.flatMap fun b3 =>
      (Finset.powersetCard 6 (Finset.univ : Finset (Fin 8))).toList.attach.flatMap fun ⟨L6, hLM⟩ =>
        have hL6 : L6.card = 6 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hLM)).2
        let eL : Fin 6 ↪ Fin 8 := finsetEmbCast3 L6 hL6
        (Finset.univ : Finset (Fin 6 ↪ ↥(Finset.univ \ b.Wstar : Finset (Fin q)))).toList.map fun w =>
          mkWE3 s2 r3 hr3 (by omega) (fun h => by have := congrArg Fin.val h; omega) b3 eL (w.trans (Function.Embedding.subtype _))
            (hcrossA3_Wstar_lt s2 r3 hfar2 w) (hEoldA3_disj s2 hE0 r3 hr3 _)
            ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _))
            (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)

private noncomputable def extendA3Br6 {q : Nat} (s2 : SR2A2 q) (hE0 : s2.we.E = ∅) : List (WeightedExtra q) :=
  let b := s2.base; let rS := b.rStar; let r1 := s2.r1; let r2 := s2.r2
  have _hrS_v : rS.val = s2.s1.base.rStar.val := rfl
  have _hrS_b : rS.val = s2.base.rStar.val := rfl
  have _hr1_v : r1.val = s2.s1.r1.val := rfl
  have _hr1_2 : r1.val = s2.r1.val := rfl
  have _hr2_v : r2.val = s2.r2.val := rfl
  let exclS2 : Finset (Fin q) := b.Wstar ∪ s2.W2
  if hcond : 3 ≤ rS.val ∧ r2.val + 1 = rS.val then
    let r3 : Fin R_MID := ⟨rS.val - 2, by have := rS.isLt; unfold R_MID at *; omega⟩
    have hr1_ge : r3.val + 3 ≤ r1.val := by
      have h1 := s2.s1.hr1_ne; have h2 := s2.s1.hr1_ne1; have h3 := s2.hr2_lt
      have hne : r1.val ≠ rS.val := fun h => h1 (Fin.ext h)
      dsimp [r3]; omega
    (Finset.univ : Finset (Fin 64)).toList.flatMap fun b3 =>
      (Finset.powersetCard 5 (Finset.univ : Finset (Fin 8))).toList.attach.flatMap fun ⟨L5, hLM⟩ =>
        have hL5 : L5.card = 5 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hLM)).2
        let eL : Fin 5 ↪ Fin 8 := finsetEmbCast3 L5 hL5
        (Finset.univ : Finset (Fin 5 ↪ ↥(Finset.univ \ exclS2 : Finset (Fin q)))).toList.map fun w =>
          mkWE3 s2 r3 (by dsimp [r3]; omega) (by dsimp [r3]; omega) (fun h => by have := congrArg Fin.val h; dsimp [r3] at this; omega)
            b3 eL (w.trans (Function.Embedding.subtype _))
            (hcrossA3_S2 s2 r3 hr1_ge w) (hEoldA3_disj s2 hE0 r3 _ _)
            ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _))
            (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)
  else []

private noncomputable def extendA3Br7 {q : Nat} (s2 : SR2A2 q) (hE0 : s2.we.E = ∅) : List (WeightedExtra q) :=
  let b := s2.base; let rS := b.rStar; let r1 := s2.r1; let r2 := s2.r2
  have _hrS_v : rS.val = s2.s1.base.rStar.val := rfl
  have _hrS_b : rS.val = s2.base.rStar.val := rfl
  have _hr1_v : r1.val = s2.s1.r1.val := rfl
  have _hr1_2 : r1.val = s2.r1.val := rfl
  have _hr2_v : r2.val = s2.r2.val := rfl
  let excl12 : Finset (Fin q) := s2.s1.W1 ∪ s2.W2
  let exclAll : Finset (Fin q) := b.Wstar ∪ s2.s1.W1 ∪ s2.W2
  if hcond : r2.val = rS.val + 3 ∧ r1.val = rS.val + 4 then
    let r3 : Fin R_MID := ⟨rS.val + 2, by have := r2.isLt; unfold R_MID at *; omega⟩
    have hShit_disj : ∀ (b3 : Fin 64) (i : Fin q), i ∈ b.starHitsLeaf ⟨b3.val / 8, by omega⟩ \ excl12 →
        ∀ a : Fin s2.we.m,
          (⟨r3.val, by have := r3.isLt; unfold R_MID at *; omega⟩, i) ∉ hit3Bar (s2.we.bs.r a) (s2.we.bs.hr a) (s2.we.bs.wi a) ∧
          (⟨r3.val + 1, by have := r3.isLt; unfold R_MID at *; omega⟩, i) ∉ hit3Bar (s2.we.bs.r a) (s2.we.bs.hr a) (s2.we.bs.wi a) := fun b3 i hi a => by
      have hnot12 := (Finset.mem_sdiff.mp hi).2
      rcases s2.hrow_mem a with ⟨hrS, _⟩ | ⟨hr1, _⟩ | ⟨hr2, _⟩
      · constructor <;> (intro hm; simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨ek, _⟩ | ⟨ek, _⟩ | ⟨ek, _⟩ <;> (have hv := congrArg Fin.val ek; dsimp [r3] at hv; rw [hrS] at hv; omega))
      · constructor <;> (intro hm; simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨_, ei⟩ | ⟨_, ei⟩ | ⟨_, ei⟩ <;> exact hnot12 (Finset.mem_union_left _ (ei ▸ s2.hW1_bars a hr1)))
      · constructor <;> (intro hm; simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨_, ei⟩ | ⟨_, ei⟩ | ⟨_, ei⟩ <;> exact hnot12 (Finset.mem_union_right _ (ei ▸ s2.hW2_bars a hr2)))
    ((Finset.univ \ parentBlks s2.b2).toList.flatMap fun b3 =>
      let L7 : Finset (Fin 8) := Finset.univ.erase ⟨s2.s1.b1.val / 8, by omega⟩
      let Shit := b.starHitsLeaf ⟨b3.val / 8, by omega⟩ \ excl12
      @addRowWithStarE2 q 7 (by decide) s2 hE0 r3 (by dsimp [r3]; omega) (by dsimp [r3]; omega)
        (fun h => by have := congrArg Fin.val h; dsimp [r3] at this; omega) b3 L7 (by simp [L7])
        exclAll Shit (Finset.sdiff_subset.trans ((b.starHitsLeaf_sub _).trans (Finset.subset_union_left.trans Finset.subset_union_left)))
        (hcrossA3_All s2 r3) (hShit_disj b3)) ++
    ((parentBlks s2.b2).toList.flatMap fun b3 =>
      let L6 := leavesAvoiding2Set ⟨s2.b2.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨s2.s1.b1.val / 8, by omega⟩
      let Shit := b.starHitsLeaf ⟨b3.val / 8, by omega⟩ \ excl12
      @addRowWithStarE2 q 6 (by decide) s2 hE0 r3 (by dsimp [r3]; omega) (by dsimp [r3]; omega)
        (fun h => by have := congrArg Fin.val h; dsimp [r3] at this; omega) b3 L6
        (leavesAvoiding2Set_spec _ _).2 exclAll Shit
        (Finset.sdiff_subset.trans ((b.starHitsLeaf_sub _).trans (Finset.subset_union_left.trans Finset.subset_union_left)))
        (hcrossA3_All s2 r3) (hShit_disj b3))
  else []

private noncomputable def extendA3Br8 {q : Nat} (s2 : SR2A2 q) (hE0 : s2.we.E = ∅) : List (WeightedExtra q) :=
  let b := s2.base; let rS := b.rStar; let r1 := s2.r1; let r2 := s2.r2
  have _hrS_v : rS.val = s2.s1.base.rStar.val := rfl
  have _hrS_b : rS.val = s2.base.rStar.val := rfl
  have _hr1_v : r1.val = s2.s1.r1.val := rfl
  have _hr1_2 : r1.val = s2.r1.val := rfl
  have _hr2_v : r2.val = s2.r2.val := rfl
  let exclS2 : Finset (Fin q) := b.Wstar ∪ s2.W2
  if hcond : r2.val = rS.val + 3 ∧ rS.val + 5 ≤ r1.val then
    let r3 : Fin R_MID := ⟨rS.val + 2, by have := r2.isLt; unfold R_MID at *; omega⟩
    ((Finset.univ \ parentBlks s2.b2).toList.flatMap fun b3 =>
      (Finset.powersetCard 6 (Finset.univ : Finset (Fin 8))).toList.attach.flatMap fun ⟨L6, hLM⟩ =>
        have hL6 : L6.card = 6 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hLM)).2
        let eL : Fin 6 ↪ Fin 8 := finsetEmbCast3 L6 hL6
        (Finset.univ : Finset (Fin 6 ↪ ↥(Finset.univ \ exclS2 : Finset (Fin q)))).toList.map fun w =>
          mkWE3 s2 r3 (by dsimp [r3]; omega) (by dsimp [r3]; omega) (fun h => by have := congrArg Fin.val h; dsimp [r3] at this; omega)
            b3 eL (w.trans (Function.Embedding.subtype _))
            (hcrossA3_S2 s2 r3 (by dsimp [r3]; omega) w) (hEoldA3_disj s2 hE0 r3 _ _)
            ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _))
            (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)) ++
    ((parentBlks s2.b2).toList.flatMap fun b3 =>
      let L7 : Finset (Fin 8) := Finset.univ.erase ⟨s2.b2.val % 8, Nat.mod_lt _ (by decide)⟩
      let Shit := b.starHitsLeaf ⟨b3.val / 8, by omega⟩ \ s2.W2
      @addRowWithStarE2 q 7 (by decide) s2 hE0 r3 (by dsimp [r3]; omega) (by dsimp [r3]; omega)
        (fun h => by have := congrArg Fin.val h; dsimp [r3] at this; omega) b3 L7 (by simp [L7])
        exclS2 Shit (Finset.sdiff_subset.trans ((b.starHitsLeaf_sub _).trans Finset.subset_union_left))
        (hcrossA3_S2 s2 r3 (by dsimp [r3]; omega))
        (fun i hi a => by
          have hnot2 := (Finset.mem_sdiff.mp hi).2
          rcases s2.hrow_mem a with ⟨hrS, _⟩ | ⟨hr1, _⟩ | ⟨hr2, _⟩
          · constructor <;> (intro hm; simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨ek, _⟩ | ⟨ek, _⟩ | ⟨ek, _⟩ <;> (have hv := congrArg Fin.val ek; dsimp [r3] at hv; rw [hrS] at hv; omega))
          · constructor <;> (intro hm; simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨ek, _⟩ | ⟨ek, _⟩ | ⟨ek, _⟩ <;> (have hv := congrArg Fin.val ek; dsimp [r3] at hv; rw [hr1] at hv; omega))
          · constructor <;> (intro hm; simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨_, ei⟩ | ⟨_, ei⟩ | ⟨_, ei⟩ <;> exact hnot2 (ei ▸ s2.hW2_bars a hr2))))
  else []

private noncomputable def extendA3Br9 {q : Nat} (s2 : SR2A2 q) (hE0 : s2.we.E = ∅) : List (WeightedExtra q) :=
  let b := s2.base; let rS := b.rStar; let r1 := s2.r1; let r2 := s2.r2
  have _hrS_v : rS.val = s2.s1.base.rStar.val := rfl
  have _hrS_b : rS.val = s2.base.rStar.val := rfl
  have _hr1_v : r1.val = s2.s1.r1.val := rfl
  have _hr1_2 : r1.val = s2.r1.val := rfl
  have _hr2_v : r2.val = s2.r2.val := rfl
  let exclS2 : Finset (Fin q) := b.Wstar ∪ s2.W2
  if hcond : r2.val = rS.val + 4 then
    let r3 : Fin R_MID := ⟨rS.val + 2, by have := r2.isLt; unfold R_MID at *; omega⟩
    (Finset.univ : Finset (Fin 64)).toList.flatMap fun b3 =>
      let L7 : Finset (Fin 8) := Finset.univ.erase ⟨s2.b2.val / 8, by omega⟩
      let Shit := b.starHitsLeaf ⟨b3.val / 8, by omega⟩ \ s2.W2
      @addRowWithStarE2 q 7 (by decide) s2 hE0 r3 (by dsimp [r3]; omega) (by dsimp [r3]; omega)
        (fun h => by have := congrArg Fin.val h; dsimp [r3] at this; omega) b3 L7 (by simp [L7])
        exclS2 Shit (Finset.sdiff_subset.trans ((b.starHitsLeaf_sub _).trans Finset.subset_union_left))
        (hcrossA3_S2 s2 r3 (by have := s2.hr2_lt; dsimp [r3]; omega))
        (fun i hi a => by
          have hnot2 := (Finset.mem_sdiff.mp hi).2
          rcases s2.hrow_mem a with ⟨hrS, _⟩ | ⟨hr1, _⟩ | ⟨hr2, _⟩
          · constructor <;> (intro hm; simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨ek, _⟩ | ⟨ek, _⟩ | ⟨ek, _⟩ <;> (have hv := congrArg Fin.val ek; dsimp [r3] at hv; rw [hrS] at hv; omega))
          · constructor <;> (intro hm; simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨ek, _⟩ | ⟨ek, _⟩ | ⟨ek, _⟩ <;> (have hv := congrArg Fin.val ek; have := s2.hr2_lt; dsimp [r3] at hv; rw [hr1] at hv; omega))
          · constructor <;> (intro hm; simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨_, ei⟩ | ⟨_, ei⟩ | ⟨_, ei⟩ <;> exact hnot2 (ei ▸ s2.hW2_bars a hr2)))
  else []

noncomputable def extendA3 {q : Nat} (s2 : SR2A2 q) : List (WeightedExtra q) :=
  if hmode0 : s2.we.E ≠ ∅ ∨ (s2.r2.val = s2.base.rStar.val + 2 ∧ s2.r1.val = s2.base.rStar.val + 3 ∧ s2.base.rStar.val = 12) then
    extendA3Mode0 s2 hmode0
  else
    have hE0 : s2.we.E = ∅ := by push Not at hmode0; exact hmode0.1
    if hmode1 : s2.r2.val + 2 = s2.base.rStar.val ∧ s2.r1.val + 1 = s2.base.rStar.val then
      extendA3Mode1 s2 hE0 hmode1
    else
      ((((((((extendA3Br1 s2 hE0 ++ extendA3Br2 s2 hE0) ++ extendA3Br3 s2 hE0) ++ extendA3Br4 s2 hE0) ++
        extendA3Br5 s2 hE0) ++ extendA3Br6 s2 hE0) ++ extendA3Br7 s2 hE0) ++ extendA3Br8 s2 hE0) ++ extendA3Br9 s2 hE0)

/-! ### 5. Exact Pointwise Weight Bound `sum_extendA3_wt_le` (`≤ s2.wt * fExt2A_q q`) -/

private theorem hcard_emb_sdiff {q : Nat} (W : Finset (Fin q)) (m : Nat) :
    (Finset.univ : Finset (Fin m ↪ ↥(Finset.univ \ W : Finset (Fin q)))).card =
    ∏ i ∈ Finset.range m, (q - W.card - i) := by
  classical
  rw [Finset.card_univ, card_embedding_fin_any, Fintype.card_coe,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]

private theorem hfall_sdiff_le {q : Nat} (hq : q ≤ 84) {W : Finset (Fin q)} {c m : Nat}
    (hc : c ≤ W.card) (hm : 1 ≤ m) (hqc : c ≤ q) :
    ((∏ i ∈ Finset.range m, (q - W.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ m)⁻¹ ≤ exactFallPow (q - c) m 9 := by
  have hmono : (∏ i ∈ Finset.range m, (q - W.card - i)) ≤ ∏ i ∈ Finset.range m, (q - c - i) :=
    Finset.prod_le_prod' fun i _ => by omega
  calc ((∏ i ∈ Finset.range m, (q - W.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ m)⁻¹
      ≤ ((∏ i ∈ Finset.range m, (q - c - i) : Nat) : ℚ) * ((512 : ℚ) ^ m)⁻¹ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hmono) (by positivity)
    _ = (∏ i ∈ Finset.range m, ((q - c - i : Nat) : ℚ)) * ((512 : ℚ) ^ m)⁻¹ := by push_cast; rfl
    _ ≤ exactFallPow (q - c) m 9 := fallPow_mul_inv_le_exactFallPow hm (by omega)

private theorem hsum_le_blk64 (L : List (Fin 64)) (f : Fin 64 → ℚ) (c : ℚ)
    (hf : ∀ x ∈ L, f x ≤ c) : (L.map f).sum ≤ (L.length : ℚ) * c := by
  induction L with
  | nil => simp
  | cons x tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [add_comm (tl.length : ℚ) 1, add_mul, one_mul]
    exact add_le_add (hf x (List.mem_cons_self ..)) (ih fun y hy => hf y (List.mem_cons_of_mem _ hy))

private theorem card_powersetCard_6_fin8 : (Finset.powersetCard 6 (Finset.univ : Finset (Fin 8))).card = 28 := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide

private theorem card_powersetCard_5_fin8 : (Finset.powersetCard 5 (Finset.univ : Finset (Fin 8))).card = 56 := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide

private theorem sum_extendA3Mode0_wt_le {q : Nat} (hq : q ≤ 84) (s2 : SR2A2 q)
    (hmode0 : s2.we.E ≠ ∅ ∨ (s2.r2.val = s2.base.rStar.val + 2 ∧ s2.r1.val = s2.base.rStar.val + 3 ∧ s2.base.rStar.val = 12)) :
    ((extendA3Mode0 s2 hmode0).map WeightedExtra.wt).sum ≤ s2.wt * fExt1A_q q := by
  classical
  have hW16 : s2.base.Wstar.card = 16 := s2.base.hWstar_card.1 s2.s1.hbase_A
  have hq16 : 16 ≤ q := by have h := Finset.card_le_univ s2.base.Wstar; rw [Fintype.card_fin, hW16] at h; exact h
  have hF_le : ((rowsPos.filter fun r3 : Fin R_MID => r3.val + 3 ≤ s2.base.rStar.val).card : ℚ) ≤ 15 := by
    exact_mod_cast ((Finset.card_filter_le _ _).trans (le_of_eq card_rowsPos))
  have hN_le : ((rowsPos.filter fun r3 : Fin R_MID => r3.val + 2 = s2.base.rStar.val ∨ r3.val + 1 = s2.base.rStar.val).card : ℚ) ≤ 3 := by
    have hc : (rowsPos.filter fun r3 : Fin R_MID => r3.val + 2 = s2.base.rStar.val ∨ r3.val + 1 = s2.base.rStar.val).card ≤ 3 := by
      calc (rowsPos.filter fun r3 : Fin R_MID => r3.val + 2 = s2.base.rStar.val ∨ r3.val + 1 = s2.base.rStar.val).card
          = ((rowsPos.filter fun r3 : Fin R_MID => r3.val + 2 = s2.base.rStar.val ∨ r3.val + 1 = s2.base.rStar.val).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ ({s2.base.rStar.val - 2, s2.base.rStar.val - 1} : Finset Nat).card := Finset.card_le_card fun x hx => by
              obtain ⟨r3, hr3, rfl⟩ := Finset.mem_image.mp hx
              have h := (Finset.mem_filter.mp hr3).2
              simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        _ ≤ 3 := (Finset.card_le_two).trans (by decide)
    exact_mod_cast hc
  unfold extendA3Mode0; dsimp only
  refine le_trans (show _ ≤ s2.wt * (((15 * 64 : Nat) : ℚ) * exactFallPow q 8 9) +
      s2.wt * (((3 * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9) by
    simp only [List.map_append, List.sum_append]
    refine add_le_add ?_ ?_
    · simp only [List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
      rw [list_map_const_sum _ _ _ (fun _ _ => by
        rw [list_map_const_sum _ _ _ (fun _ _ => by
          rw [list_map_const_sum _ (s2.wt * ((512 : ℚ) ^ 8)⁻¹) _ (fun _ _ => mkWE3_wt_empty ..),
              Finset.length_toList, Finset.card_univ, card_embedding_fin_any, Fintype.card_fin]),
          Finset.length_toList, Finset.card_univ, Fintype.card_fin]),
        List.length_attach, Finset.length_toList]
      have hfp := fallPow_mul_inv_le_exactFallPow (q := q) (k := 8) (by decide) (by omega)
      calc _ ≤ 15 * ((64 : ℚ) * (((∏ i ∈ Finset.range 8, (q - i) : Nat) : ℚ) * (s2.wt * ((512 : ℚ) ^ 8)⁻¹))) := by
              nlinarith [show (0 : ℚ) ≤ (64 : ℚ) * (((∏ i ∈ Finset.range 8, (q - i) : Nat) : ℚ) * (s2.wt * ((512 : ℚ) ^ 8)⁻¹)) by have := s2.wt_nonneg; positivity]
        _ = s2.wt * (((15 * 64 : Nat) : ℚ) * ((∏ i ∈ Finset.range 8, ((q - i : Nat) : ℚ)) * ((512 : ℚ) ^ 8)⁻¹)) := by push_cast; ring
        _ ≤ s2.wt * (((15 * 64 : Nat) : ℚ) * exactFallPow q 8 9) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by positivity)) s2.wt_nonneg
    · simp only [List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
      rw [list_map_const_sum _ _ _ (fun _ _ => by
        rw [list_map_const_sum _ _ _ (fun _ _ => by
          rw [list_map_const_sum _ _ _ (fun _ _ => by
            rw [list_map_const_sum _ (s2.wt * ((512 : ℚ) ^ 6)⁻¹) _ (fun _ _ => mkWE3_wt_empty ..),
                Finset.length_toList, hcard_emb_sdiff]),
            List.length_attach, Finset.length_toList, card_powersetCard_6_fin8]),
          Finset.length_toList, Finset.card_univ, Fintype.card_fin]),
        List.length_attach, Finset.length_toList]
      have hfp := hfall_sdiff_le hq (W := s2.base.Wstar) (c := 16) (m := 6) (le_of_eq hW16.symm) (by decide) hq16
      calc _ ≤ 3 * ((64 : ℚ) * ((28 : ℚ) * (((∏ i ∈ Finset.range 6, (q - s2.base.Wstar.card - i) : Nat) : ℚ) * (s2.wt * ((512 : ℚ) ^ 6)⁻¹)))) := by
              nlinarith [show (0 : ℚ) ≤ (64 : ℚ) * ((28 : ℚ) * (((∏ i ∈ Finset.range 6, (q - s2.base.Wstar.card - i) : Nat) : ℚ) * (s2.wt * ((512 : ℚ) ^ 6)⁻¹))) by have := s2.wt_nonneg; positivity]
        _ = s2.wt * (((3 * 64 * 28 : Nat) : ℚ) * (((∏ i ∈ Finset.range 6, (q - s2.base.Wstar.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 6)⁻¹)) := by push_cast; ring
        _ ≤ s2.wt * (((3 * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by positivity)) s2.wt_nonneg) ?_
  rw [← mul_add, fExt1A_q_eq hq]; simp [hq16]

private theorem sum_extendA3Mode1_wt_le {q : Nat} (hq : q ≤ 84) (s2 : SR2A2 q) (hE0 : s2.we.E = ∅)
    (hmode1 : s2.r2.val + 2 = s2.base.rStar.val ∧ s2.r1.val + 1 = s2.base.rStar.val)
    (hW2_m2 : Disjoint s2.W2 (s2.base.Wstar ∪ s2.s1.W1)) :
    ((extendA3Mode1 s2 hE0 hmode1).map WeightedExtra.wt).sum ≤ s2.wt * fExt2A_q q := by
  classical
  have hW16 : s2.base.Wstar.card = 16 := s2.base.hWstar_card.1 s2.s1.hbase_A
  have hdisj1S : Disjoint s2.s1.W1 s2.base.Wstar := s2.s1.hW1_disj_near (Or.inr (Or.inl hmode1.2))
  have h11 : 11 ≤ (s2.s1.W1 ∪ s2.W2).card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mp hW2_m2).2.symm]
    have := s2.s1.hW1_ge; have := s2.hW2_ge; omega
  have hq27 : 27 ≤ q := by
    have hcardU : (s2.base.Wstar ∪ s2.s1.W1 ∪ s2.W2).card = s2.base.Wstar.card + s2.s1.W1.card + s2.W2.card := by
      rw [Finset.card_union_of_disjoint hW2_m2.symm, Finset.card_union_of_disjoint hdisj1S.symm]
    have hle := Finset.card_le_univ (s2.base.Wstar ∪ s2.s1.W1 ∪ s2.W2)
    rw [Fintype.card_fin, hcardU, hW16] at hle; have := s2.s1.hW1_ge; have := s2.hW2_ge; omega
  have hF10_le : ((rowsPos.filter fun r3 : Fin R_MID => r3.val + 3 ≤ s2.r2.val).card : ℚ) ≤ 10 := by
    have hr2_le : s2.r2.val ≤ 13 := by have := s2.base.rStar.isLt; unfold R_MID at *; omega
    have hc : (rowsPos.filter fun r3 : Fin R_MID => r3.val + 3 ≤ s2.r2.val).card ≤ 10 := by
      calc (rowsPos.filter fun r3 : Fin R_MID => r3.val + 3 ≤ s2.r2.val).card
          = ((rowsPos.filter fun r3 : Fin R_MID => r3.val + 3 ≤ s2.r2.val).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.Icc 1 10).card := Finset.card_le_card fun x hx => by
              obtain ⟨r3, hr3, rfl⟩ := Finset.mem_image.mp hx
              have hf := Finset.mem_filter.mp hr3
              have h1 := (Finset.mem_filter.mp hf.1).2
              exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
        _ = 10 := by decide
    exact_mod_cast hc
  unfold extendA3Mode1; dsimp only
  refine le_trans (show _ ≤ s2.wt * (((10 * 64 : Nat) : ℚ) * exactFallPow q 8 9) +
      s2.wt * ((64 : ℚ) * exactFallPow (q - 5) 7 9) +
      s2.wt * ((56 : ℚ) * exactFallPow (q - 11) 7 9 + (8 : ℚ) * exactFallPow (q - 11) 6 9) by
    simp only [List.map_append, List.sum_append]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · simp only [List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
      rw [list_map_const_sum _ _ _ (fun _ _ => by
        rw [list_map_const_sum _ _ _ (fun _ _ => by
          rw [list_map_const_sum _ (s2.wt * ((512 : ℚ) ^ 8)⁻¹) _ (fun _ _ => mkWE3_wt_empty ..),
              Finset.length_toList, Finset.card_univ, card_embedding_fin_any, Fintype.card_fin]),
          Finset.length_toList, Finset.card_univ, Fintype.card_fin]),
        List.length_attach, Finset.length_toList]
      have hfp := fallPow_mul_inv_le_exactFallPow (q := q) (k := 8) (by decide) (by omega)
      calc _ ≤ 10 * ((64 : ℚ) * (((∏ i ∈ Finset.range 8, (q - i) : Nat) : ℚ) * (s2.wt * ((512 : ℚ) ^ 8)⁻¹))) := by
              nlinarith [show (0 : ℚ) ≤ (64 : ℚ) * (((∏ i ∈ Finset.range 8, (q - i) : Nat) : ℚ) * (s2.wt * ((512 : ℚ) ^ 8)⁻¹)) by have := s2.wt_nonneg; positivity]
        _ = s2.wt * (((10 * 64 : Nat) : ℚ) * ((∏ i ∈ Finset.range 8, ((q - i : Nat) : ℚ)) * ((512 : ℚ) ^ 8)⁻¹)) := by push_cast; ring
        _ ≤ s2.wt * (((10 * 64 : Nat) : ℚ) * exactFallPow q 8 9) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by positivity)) s2.wt_nonneg
    · by_cases hc : 3 ≤ s2.r2.val
      · simp only [dif_pos hc, List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
        rw [list_map_const_sum _ _ _ (fun _ _ => by
          rw [list_map_const_sum _ (s2.wt * ((512 : ℚ) ^ 7)⁻¹) _ (fun _ _ => mkWE3_wt_empty ..),
              Finset.length_toList, hcard_emb_sdiff]),
          Finset.length_toList, Finset.card_univ, Fintype.card_fin]
        have hfp := hfall_sdiff_le hq (W := s2.W2) (c := 5) (m := 7) s2.hW2_ge (by decide) (by omega)
        calc ((64 : Nat) : ℚ) * (((∏ i ∈ Finset.range 7, (q - s2.W2.card - i) : Nat) : ℚ) * (s2.wt * ((512 : ℚ) ^ 7)⁻¹))
            = s2.wt * (64 * (((∏ i ∈ Finset.range 7, (q - s2.W2.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 7)⁻¹)) := by push_cast; ring
          _ ≤ s2.wt * ((64 : ℚ) * exactFallPow (q - 5) 7 9) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by norm_num)) s2.wt_nonneg
      · simp only [dif_neg hc, List.map_nil, List.sum_nil]
        exact mul_nonneg s2.wt_nonneg (mul_nonneg (by norm_num) (exactFallPow_nonneg _ _ _))
    · by_cases hc : 2 ≤ s2.r2.val
      · simp only [dif_pos hc, List.map_append, List.sum_append, List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def, mul_add]
        refine add_le_add ?_ ?_
        · rw [list_map_const_sum _ _ _ (fun _ _ => by
            rw [list_map_const_sum _ (s2.wt * ((512 : ℚ) ^ 7)⁻¹) _ (fun _ _ => mkWE3_wt_empty ..),
                Finset.length_toList, hcard_emb_sdiff]),
            Finset.length_toList, card_nonParentBlks]
          have hfp := hfall_sdiff_le hq (W := s2.s1.W1 ∪ s2.W2) (c := 11) (m := 7) h11 (by decide) (by omega)
          calc ((56 : Nat) : ℚ) * (((∏ i ∈ Finset.range 7, (q - (s2.s1.W1 ∪ s2.W2).card - i) : Nat) : ℚ) * (s2.wt * ((512 : ℚ) ^ 7)⁻¹))
              = s2.wt * (56 * (((∏ i ∈ Finset.range 7, (q - (s2.s1.W1 ∪ s2.W2).card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 7)⁻¹)) := by push_cast; ring
            _ ≤ s2.wt * ((56 : ℚ) * exactFallPow (q - 11) 7 9) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by norm_num)) s2.wt_nonneg
        · rw [list_map_const_sum _ _ _ (fun _ _ => by
            rw [list_map_const_sum _ (s2.wt * ((512 : ℚ) ^ 6)⁻¹) _ (fun _ _ => mkWE3_wt_empty ..),
                Finset.length_toList, hcard_emb_sdiff]),
            Finset.length_toList, card_parentBlks]
          have hfp := hfall_sdiff_le hq (W := s2.s1.W1 ∪ s2.W2) (c := 11) (m := 6) h11 (by decide) (by omega)
          calc ((8 : Nat) : ℚ) * (((∏ i ∈ Finset.range 6, (q - (s2.s1.W1 ∪ s2.W2).card - i) : Nat) : ℚ) * (s2.wt * ((512 : ℚ) ^ 6)⁻¹))
              = s2.wt * (8 * (((∏ i ∈ Finset.range 6, (q - (s2.s1.W1 ∪ s2.W2).card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 6)⁻¹)) := by push_cast; ring
            _ ≤ s2.wt * ((8 : ℚ) * exactFallPow (q - 11) 6 9) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by norm_num)) s2.wt_nonneg
      · simp only [dif_neg hc, List.map_nil, List.sum_nil]
        exact mul_nonneg s2.wt_nonneg (add_nonneg (mul_nonneg (by norm_num) (exactFallPow_nonneg _ _ _)) (mul_nonneg (by norm_num) (exactFallPow_nonneg _ _ _)))) ?_
  calc _ = s2.wt * (((10 * 64 : Nat) : ℚ) * exactFallPow q 8 9 + (64 : ℚ) * exactFallPow (q - 5) 7 9 +
          (56 : ℚ) * exactFallPow (q - 11) 7 9 + (8 : ℚ) * exactFallPow (q - 11) 6 9) := by ring
    _ ≤ s2.wt * fExt2A_q q := mul_le_mul_of_nonneg_left (a3_sub1B_le hq hq27) s2.wt_nonneg

private theorem sum_extendA3Br1_wt_le {q : Nat} (hq : q ≤ 84) (s2 : SR2A2 q) (hE0 : s2.we.E = ∅) :
    ((extendA3Br1 s2 hE0).map WeightedExtra.wt).sum ≤
      s2.wt * ((((rowsPos.filter fun r3 : Fin R_MID => (r3.val + 3 ≤ s2.base.rStar.val ∨ s2.base.rStar.val + 3 ≤ r3.val) ∧ r3.val + 3 ≤ s2.r2.val).card * 64 : Nat) : ℚ) * exactFallPow q 8 9) := by
  classical
  unfold extendA3Br1; dsimp only
  simp only [List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
  rw [list_map_const_sum _ _ _ (fun _ _ => by
    rw [list_map_const_sum _ _ _ (fun _ _ => by
      rw [list_map_const_sum _ (s2.wt * ((512 : ℚ) ^ 8)⁻¹) _ (fun _ _ => mkWE3_wt_empty ..),
          Finset.length_toList, Finset.card_univ, card_embedding_fin_any, Fintype.card_fin]),
      Finset.length_toList, Finset.card_univ, Fintype.card_fin]),
    List.length_attach, Finset.length_toList]
  have hfp := fallPow_mul_inv_le_exactFallPow (q := q) (k := 8) (by decide) (by omega)
  calc _ = s2.wt * (((((rowsPos.filter fun r3 : Fin R_MID => (r3.val + 3 ≤ s2.base.rStar.val ∨ s2.base.rStar.val + 3 ≤ r3.val) ∧ r3.val + 3 ≤ s2.r2.val).card * 64 : Nat) : ℚ)) * ((∏ i ∈ Finset.range 8, ((q - i : Nat) : ℚ)) * ((512 : ℚ) ^ 8)⁻¹)) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by positivity)) s2.wt_nonneg

private theorem sum_extendA3Br2_wt_le {q : Nat} (hq : q ≤ 84) (s2 : SR2A2 q) (hE0 : s2.we.E = ∅)
    (hW2_6 : 6 ≤ s2.W2.card) (hq16 : 16 ≤ q) :
    ((extendA3Br2 s2 hE0).map WeightedExtra.wt).sum ≤
      s2.wt * (if (2 ≤ s2.r2.val ∧ (s2.r2.val - 1 + 3 ≤ s2.base.rStar.val ∨ s2.base.rStar.val + 3 ≤ s2.r2.val - 1)) ∧ s2.r2.val + 2 ≤ s2.r1.val then
        (64 : ℚ) * exactFallPow q 8 9 + (8 : ℚ) * exactFallPow (q - 6) 7 9 else 0) := by
  classical
  unfold extendA3Br2; dsimp only
  by_cases hcond : 2 ≤ s2.r2.val ∧ (s2.r2.val - 1 + 3 ≤ s2.base.rStar.val ∨ s2.base.rStar.val + 3 ≤ s2.r2.val - 1) ∧ s2.r2.val + 2 ≤ s2.r1.val
  · have hcond' : (2 ≤ s2.r2.val ∧ (s2.r2.val - 1 + 3 ≤ s2.base.rStar.val ∨ s2.base.rStar.val + 3 ≤ s2.r2.val - 1)) ∧ s2.r2.val + 2 ≤ s2.r1.val := ⟨⟨hcond.1, hcond.2.1⟩, hcond.2.2⟩
    simp only [dif_pos hcond, if_pos hcond', List.map_append, List.sum_append, List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def, mul_add]
    refine add_le_add ?_ ?_
    · rw [list_map_const_sum _ _ _ (fun _ _ => by
        rw [list_map_const_sum _ (s2.wt * ((512 : ℚ) ^ 8)⁻¹) _ (fun _ _ => mkWE3_wt_empty ..),
            Finset.length_toList, hcard_emb_sdiff]),
        Finset.length_toList, card_nonParentBlks]
      have hfp : ((∏ i ∈ Finset.range 8, (q - s2.W2.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 8)⁻¹ ≤ exactFallPow q 8 9 := by
        simpa using hfall_sdiff_le hq (W := s2.W2) (c := 0) (m := 8) (Nat.zero_le _) (by decide) (Nat.zero_le _)
      calc ((56 : Nat) : ℚ) * (((∏ i ∈ Finset.range 8, (q - s2.W2.card - i) : Nat) : ℚ) * (s2.wt * ((512 : ℚ) ^ 8)⁻¹))
          = s2.wt * (56 * (((∏ i ∈ Finset.range 8, (q - s2.W2.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 8)⁻¹)) := by push_cast; ring
        _ ≤ s2.wt * ((64 : ℚ) * exactFallPow q 8 9) :=
            mul_le_mul_of_nonneg_left (by nlinarith [exactFallPow_nonneg q 8 9]) s2.wt_nonneg
    · rw [list_map_const_sum _ _ _ (fun _ _ => by
        rw [list_map_const_sum _ (s2.wt * ((512 : ℚ) ^ 7)⁻¹) _ (fun _ _ => mkWE3_wt_empty ..),
            Finset.length_toList, hcard_emb_sdiff]),
        Finset.length_toList, card_parentBlks]
      have hfp := hfall_sdiff_le hq (W := s2.W2) (c := 6) (m := 7) hW2_6 (by decide) (by omega)
      calc ((8 : Nat) : ℚ) * (((∏ i ∈ Finset.range 7, (q - s2.W2.card - i) : Nat) : ℚ) * (s2.wt * ((512 : ℚ) ^ 7)⁻¹))
          = s2.wt * (8 * (((∏ i ∈ Finset.range 7, (q - s2.W2.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 7)⁻¹)) := by push_cast; ring
        _ ≤ s2.wt * ((8 : ℚ) * exactFallPow (q - 6) 7 9) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by norm_num)) s2.wt_nonneg
  · have hcond' : ¬ ((2 ≤ s2.r2.val ∧ (s2.r2.val - 1 + 3 ≤ s2.base.rStar.val ∨ s2.base.rStar.val + 3 ≤ s2.r2.val - 1)) ∧ s2.r2.val + 2 ≤ s2.r1.val) :=
      fun h => hcond ⟨h.1.1, h.1.2, h.2⟩
    simp only [dif_neg hcond, if_neg hcond', List.map_nil, List.sum_nil, mul_zero, le_refl]

private theorem sum_extendA3Br3_wt_le {q : Nat} (hq : q ≤ 84) (s2 : SR2A2 q) (hE0 : s2.we.E = ∅)
    (hW1_le : s2.s1.W1.card ≤ 8) (hW2_6 : 6 ≤ s2.W2.card) (hq16 : 16 ≤ q) :
    ((extendA3Br3 s2 hE0).map WeightedExtra.wt).sum ≤
      s2.wt * (if (2 ≤ s2.r2.val ∧ (s2.r2.val - 1 + 3 ≤ s2.base.rStar.val ∨ s2.base.rStar.val + 3 ≤ s2.r2.val - 1)) ∧ s2.r2.val + 1 = s2.r1.val then
        (64 : ℚ) * exactFallPow q 8 9 + (8 : ℚ) * exactFallPow (q - 6) 7 9 + (8 : ℚ) * exactFallPow (q - 12) 6 9 else 0) := by
  classical
  unfold extendA3Br3; dsimp only
  by_cases hcond : 2 ≤ s2.r2.val ∧ (s2.r2.val - 1 + 3 ≤ s2.base.rStar.val ∨ s2.base.rStar.val + 3 ≤ s2.r2.val - 1) ∧ s2.r2.val + 1 = s2.r1.val
  · have hcond' : (2 ≤ s2.r2.val ∧ (s2.r2.val - 1 + 3 ≤ s2.base.rStar.val ∨ s2.base.rStar.val + 3 ≤ s2.r2.val - 1)) ∧ s2.r2.val + 1 = s2.r1.val := ⟨⟨hcond.1, hcond.2.1⟩, hcond.2.2⟩
    have h12 : 12 ≤ (s2.s1.W1 ∪ s2.W2).card := by
      rw [Finset.card_union_of_disjoint (s2.hW2_disj_W1 (Or.inl hcond.2.2)).symm]
      have := s2.s1.hW1_ge; omega
    simp only [dif_pos hcond, if_pos hcond', List.map_append, List.sum_append, List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
    refine le_trans (show _ ≤ s2.wt * ((64 : ℚ) * exactFallPow q 8 9 + (8 : ℚ) * exactFallPow (q - 6) 7 9) +
        s2.wt * ((8 : ℚ) * exactFallPow (q - 12) 6 9) by
      refine add_le_add ?_ ?_
      · refine le_trans (hsum_le_blk64 _ _ (s2.wt * (exactFallPow q 8 9 + if q ≥ 12 then (1 / 8 : ℚ) * exactFallPow (q - 12) 7 9 else 0))
          fun b3 _ => sum_addRowWithW1E2_wt_le hq s2 hE0 _ _ _ _ _ _ hcond.2.2 b3 hW1_le hW2_6) ?_
        rw [Finset.length_toList, card_nonParentBlks]
        have hq12 : q ≥ 12 := by omega
        simp only [hq12, ↓reduceIte]
        have hmono7 : exactFallPow (q - 12) 7 9 ≤ exactFallPow (q - 6) 7 9 := exactFallPow_mono_q 7 9 (by omega)
        have hnn8 := exactFallPow_nonneg q 8 9
        have hnn7 := exactFallPow_nonneg (q - 6) 7 9
        have hnn7' := exactFallPow_nonneg (q - 12) 7 9
        calc ((56 : Nat) : ℚ) * (s2.wt * (exactFallPow q 8 9 + (1 / 8 : ℚ) * exactFallPow (q - 12) 7 9))
            = s2.wt * (56 * exactFallPow q 8 9 + 7 * exactFallPow (q - 12) 7 9) := by push_cast; ring
          _ ≤ s2.wt * ((64 : ℚ) * exactFallPow q 8 9 + (8 : ℚ) * exactFallPow (q - 6) 7 9) :=
              mul_le_mul_of_nonneg_left (by linarith) s2.wt_nonneg
      · rw [list_map_const_sum _ _ _ (fun _ _ => by
          rw [list_map_const_sum _ (s2.wt * ((512 : ℚ) ^ 6)⁻¹) _ (fun _ _ => mkWE3_wt_empty ..),
              Finset.length_toList, hcard_emb_sdiff]),
          Finset.length_toList, card_parentBlks]
        have hfp := hfall_sdiff_le hq (W := s2.s1.W1 ∪ s2.W2) (c := 12) (m := 6) h12 (by decide) (by omega)
        calc ((8 : Nat) : ℚ) * (((∏ i ∈ Finset.range 6, (q - (s2.s1.W1 ∪ s2.W2).card - i) : Nat) : ℚ) * (s2.wt * ((512 : ℚ) ^ 6)⁻¹))
            = s2.wt * (8 * (((∏ i ∈ Finset.range 6, (q - (s2.s1.W1 ∪ s2.W2).card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 6)⁻¹)) := by push_cast; ring
          _ ≤ s2.wt * ((8 : ℚ) * exactFallPow (q - 12) 6 9) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by norm_num)) s2.wt_nonneg) (by ring_nf; exact le_rfl)
  · have hcond' : ¬ ((2 ≤ s2.r2.val ∧ (s2.r2.val - 1 + 3 ≤ s2.base.rStar.val ∨ s2.base.rStar.val + 3 ≤ s2.r2.val - 1)) ∧ s2.r2.val + 1 = s2.r1.val) :=
      fun h => hcond ⟨h.1.1, h.1.2, h.2⟩
    simp only [dif_neg hcond, if_neg hcond', List.map_nil, List.sum_nil, mul_zero, le_refl]

private theorem sum_extendA3Br4_wt_le {q : Nat} (hq : q ≤ 84) (s2 : SR2A2 q) (hE0 : s2.we.E = ∅)
    (hW2_6 : 6 ≤ s2.W2.card) (hq16 : 16 ≤ q) :
    ((extendA3Br4 s2 hE0).map WeightedExtra.wt).sum ≤
      s2.wt * (if 3 ≤ s2.r2.val ∧ (s2.r2.val - 2 + 3 ≤ s2.base.rStar.val ∨ s2.base.rStar.val + 3 ≤ s2.r2.val - 2) then
        (64 : ℚ) * exactFallPow (q - 6) 7 9 else 0) := by
  classical
  unfold extendA3Br4; dsimp only
  by_cases hcond : 3 ≤ s2.r2.val ∧ (s2.r2.val - 2 + 3 ≤ s2.base.rStar.val ∨ s2.base.rStar.val + 3 ≤ s2.r2.val - 2)
  · simp only [dif_pos hcond, if_pos hcond, List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
    rw [list_map_const_sum _ _ _ (fun _ _ => by
      rw [list_map_const_sum _ (s2.wt * ((512 : ℚ) ^ 7)⁻¹) _ (fun _ _ => mkWE3_wt_empty ..),
          Finset.length_toList, hcard_emb_sdiff]),
      Finset.length_toList, Finset.card_univ, Fintype.card_fin]
    have hfp := hfall_sdiff_le hq (W := s2.W2) (c := 6) (m := 7) hW2_6 (by decide) (by omega)
    calc ((64 : Nat) : ℚ) * (((∏ i ∈ Finset.range 7, (q - s2.W2.card - i) : Nat) : ℚ) * (s2.wt * ((512 : ℚ) ^ 7)⁻¹))
        = s2.wt * (64 * (((∏ i ∈ Finset.range 7, (q - s2.W2.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 7)⁻¹)) := by push_cast; ring
      _ ≤ s2.wt * ((64 : ℚ) * exactFallPow (q - 6) 7 9) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by norm_num)) s2.wt_nonneg
  · simp only [dif_neg hcond, if_neg hcond, List.map_nil, List.sum_nil, mul_zero, le_refl]

private theorem sum_extendA3Br5_wt_le {q : Nat} (hq : q ≤ 84) (s2 : SR2A2 q) (hE0 : s2.we.E = ∅)
    (hq16 : 16 ≤ q) :
    ((extendA3Br5 s2 hE0).map WeightedExtra.wt).sum ≤
      s2.wt * ((((rowsPos.filter fun r3 : Fin R_MID =>
        (r3.val + 2 = s2.base.rStar.val ∨ r3.val + 1 = s2.base.rStar.val ∨ s2.base.rStar.val + 2 = r3.val) ∧ r3.val + 3 ≤ s2.r2.val).card * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9) := by
  classical
  have hW16 : s2.base.Wstar.card = 16 := s2.base.hWstar_card.1 s2.s1.hbase_A
  unfold extendA3Br5; dsimp only
  simp only [List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
  rw [list_map_const_sum _ _ _ (fun _ _ => by
    rw [list_map_const_sum _ _ _ (fun _ _ => by
      rw [list_map_const_sum _ _ _ (fun _ _ => by
        rw [list_map_const_sum _ (s2.wt * ((512 : ℚ) ^ 6)⁻¹) _ (fun _ _ => mkWE3_wt_empty ..),
            Finset.length_toList, hcard_emb_sdiff]),
        List.length_attach, Finset.length_toList, card_powersetCard_6_fin8]),
      Finset.length_toList, Finset.card_univ, Fintype.card_fin]),
    List.length_attach, Finset.length_toList]
  have hfp := hfall_sdiff_le hq (W := s2.base.Wstar) (c := 16) (m := 6) (le_of_eq hW16.symm) (by decide) hq16
  calc _ = s2.wt * (((((rowsPos.filter fun r3 : Fin R_MID =>
        (r3.val + 2 = s2.base.rStar.val ∨ r3.val + 1 = s2.base.rStar.val ∨ s2.base.rStar.val + 2 = r3.val) ∧ r3.val + 3 ≤ s2.r2.val).card * 64 * 28 : Nat) : ℚ)) * (((∏ i ∈ Finset.range 6, (q - s2.base.Wstar.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 6)⁻¹)) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by positivity)) s2.wt_nonneg

private theorem sum_extendA3Br6_wt_le {q : Nat} (hq : q ≤ 84) (s2 : SR2A2 q) (hE0 : s2.we.E = ∅)
    (hW2_m1 : s2.r2.val + 1 = s2.base.rStar.val → 6 ≤ s2.W2.card ∧ Disjoint s2.W2 s2.base.Wstar) :
    ((extendA3Br6 s2 hE0).map WeightedExtra.wt).sum ≤
      s2.wt * (if 3 ≤ s2.base.rStar.val ∧ s2.r2.val + 1 = s2.base.rStar.val then
        (if q ≥ 21 then ((64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 else 0) else 0) := by
  classical
  have hW16 : s2.base.Wstar.card = 16 := s2.base.hWstar_card.1 s2.s1.hbase_A
  unfold extendA3Br6; dsimp only
  by_cases hcond : 3 ≤ s2.base.rStar.val ∧ s2.r2.val + 1 = s2.base.rStar.val
  · have ⟨hW2c, hdisj⟩ := hW2_m1 hcond.2
    have h21 : 21 ≤ (s2.base.Wstar ∪ s2.W2).card := by
      rw [Finset.card_union_of_disjoint hdisj.symm, hW16]; omega
    have hq21 : q ≥ 21 := by
      have hle := Finset.card_le_univ (s2.base.Wstar ∪ s2.W2); rw [Fintype.card_fin] at hle; omega
    simp only [dif_pos hcond, if_pos hcond, if_pos hq21, List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
    rw [list_map_const_sum _ _ _ (fun _ _ => by
      rw [list_map_const_sum _ _ _ (fun _ _ => by
        rw [list_map_const_sum _ (s2.wt * ((512 : ℚ) ^ 5)⁻¹) _ (fun _ _ => mkWE3_wt_empty ..),
            Finset.length_toList, hcard_emb_sdiff]),
        List.length_attach, Finset.length_toList, card_powersetCard_5_fin8]),
      Finset.length_toList, Finset.card_univ, Fintype.card_fin]
    have hfp := hfall_sdiff_le hq (W := s2.base.Wstar ∪ s2.W2) (c := 21) (m := 5) h21 (by decide) hq21
    calc ((64 : Nat) : ℚ) * (((56 : Nat) : ℚ) * (((∏ i ∈ Finset.range 5, (q - (s2.base.Wstar ∪ s2.W2).card - i) : Nat) : ℚ) * (s2.wt * ((512 : ℚ) ^ 5)⁻¹)))
        = s2.wt * (((64 * 56 : Nat) : ℚ) * (((∏ i ∈ Finset.range 5, (q - (s2.base.Wstar ∪ s2.W2).card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 5)⁻¹)) := by push_cast; ring
      _ ≤ s2.wt * (((64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by positivity)) s2.wt_nonneg
  · simp only [dif_neg hcond, if_neg hcond, List.map_nil, List.sum_nil, mul_zero, le_refl]

private theorem sum_extendA3Br7_wt_le {q : Nat} (hq : q ≤ 84) (s2 : SR2A2 q) (hE0 : s2.we.E = ∅) (hq16 : 16 ≤ q) :
    ((extendA3Br7 s2 hE0).map WeightedExtra.wt).sum ≤
      s2.wt * (if s2.r2.val = s2.base.rStar.val + 3 ∧ s2.r1.val = s2.base.rStar.val + 4 then
        ((64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 +
        (if q ≥ 21 then ((3 * 64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 else 0) +
        ((72 : Nat) : ℚ) * exactFallPow (q - 6) 7 9 + ((8 : Nat) : ℚ) * exactFallPow (q - 12) 6 9 +
        (64 : ℚ) * exactFallPow q 8 9 else 0) := by
  classical
  have hW16 : s2.base.Wstar.card = 16 := s2.base.hWstar_card.1 s2.s1.hbase_A
  unfold extendA3Br7; dsimp only
  by_cases hcond : s2.r2.val = s2.base.rStar.val + 3 ∧ s2.r1.val = s2.base.rStar.val + 4
  · simp only [dif_pos hcond, if_pos hcond, List.map_append, List.sum_append, List.map_flatMap, list_sum_flatMap]
    have h16_all : 16 ≤ (s2.base.Wstar ∪ s2.s1.W1 ∪ s2.W2).card :=
      hW16 ▸ Finset.card_le_card (Finset.subset_union_left.trans Finset.subset_union_left)
    let c7 : ℚ := s2.wt * (exactFallPow (q - 16) 7 9 + ((2 * 7 : Nat) : ℚ) / 64 * exactFallPow (q - 16) (7 - 1) 9 + ((7 * (7 - 1) : Nat) : ℚ) / 4096 * exactFallPow (q - 16) (7 - 2) 9)
    let c6 : ℚ := s2.wt * (exactFallPow (q - 16) 6 9 + ((2 * 6 : Nat) : ℚ) / 64 * exactFallPow (q - 16) (6 - 1) 9 + ((6 * (6 - 1) : Nat) : ℚ) / 4096 * exactFallPow (q - 16) (6 - 2) 9)
    refine le_trans (show _ ≤ ((Finset.univ \ parentBlks s2.b2).toList.length : ℚ) * c7 + ((parentBlks s2.b2).toList.length : ℚ) * c6 by
      refine add_le_add ?_ ?_
      · exact hsum_le_blk64 _ _ c7 fun b3 _ =>
          @sum_addRowWithStarE2_wt_le q 7 hq (by decide) s2 hE0 _ _ _ _ b3 _ _ _ _ _ _ _
            ((Finset.card_le_card Finset.sdiff_subset).trans (s2.base.card_starHitsLeaf_le_two _)) h16_all hq16
      · exact hsum_le_blk64 _ _ c6 fun b3 _ =>
          @sum_addRowWithStarE2_wt_le q 6 hq (by decide) s2 hE0 _ _ _ _ b3 _ _ _ _ _ _ _
            ((Finset.card_le_card Finset.sdiff_subset).trans (s2.base.card_starHitsLeaf_le_two _)) h16_all hq16) ?_
    rw [Finset.length_toList, card_nonParentBlks, Finset.length_toList, card_parentBlks]
    have hboth := a3_starE2_both_le hq hq16
    calc _ = s2.wt * ((56 : ℚ) * (exactFallPow (q - 16) 7 9 + (14 / 64 : ℚ) * exactFallPow (q - 16) 6 9 +
              (42 / 4096 : ℚ) * exactFallPow (q - 16) 5 9) +
            (8 : ℚ) * (exactFallPow (q - 16) 6 9 + (12 / 64 : ℚ) * exactFallPow (q - 16) 5 9 +
              (30 / 4096 : ℚ) * exactFallPow (q - 16) 4 9)) := by dsimp [c7, c6]; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hboth s2.wt_nonneg
  · simp only [dif_neg hcond, if_neg hcond, List.map_nil, List.sum_nil, mul_zero, le_refl]

private theorem sum_extendA3Br8_wt_le {q : Nat} (hq : q ≤ 84) (s2 : SR2A2 q) (hE0 : s2.we.E = ∅) (hq16 : 16 ≤ q) :
    ((extendA3Br8 s2 hE0).map WeightedExtra.wt).sum ≤
      s2.wt * (if s2.r2.val = s2.base.rStar.val + 3 ∧ s2.base.rStar.val + 5 ≤ s2.r1.val then
        ((64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 +
        (if q ≥ 21 then ((3 * 64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 else 0) +
        (64 : ℚ) * exactFallPow q 8 9 else 0) := by
  classical
  have hW16 : s2.base.Wstar.card = 16 := s2.base.hWstar_card.1 s2.s1.hbase_A
  unfold extendA3Br8; dsimp only
  by_cases hcond : s2.r2.val = s2.base.rStar.val + 3 ∧ s2.base.rStar.val + 5 ≤ s2.r1.val
  · simp only [dif_pos hcond, if_pos hcond, List.map_append, List.sum_append, List.map_flatMap, list_sum_flatMap]
    have h16_S2 : 16 ≤ (s2.base.Wstar ∪ s2.W2).card := hW16 ▸ Finset.card_le_card Finset.subset_union_left
    let c7 : ℚ := s2.wt * (exactFallPow (q - 16) 7 9 + ((2 * 7 : Nat) : ℚ) / 64 * exactFallPow (q - 16) (7 - 1) 9 + ((7 * (7 - 1) : Nat) : ℚ) / 4096 * exactFallPow (q - 16) (7 - 2) 9)
    refine le_trans (show _ ≤ s2.wt * (((56 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9) + ((parentBlks s2.b2).toList.length : ℚ) * c7 by
      refine add_le_add ?_ ?_
      · simp only [List.map_map, Function.comp_def]
        rw [list_map_const_sum _ _ _ (fun _ _ => by
          rw [list_map_const_sum _ _ _ (fun _ _ => by
            rw [list_map_const_sum _ (s2.wt * ((512 : ℚ) ^ 6)⁻¹) _ (fun _ _ => mkWE3_wt_empty ..),
                Finset.length_toList, hcard_emb_sdiff]),
            List.length_attach, Finset.length_toList, card_powersetCard_6_fin8]),
          Finset.length_toList, card_nonParentBlks]
        have hfp := hfall_sdiff_le hq (W := s2.base.Wstar ∪ s2.W2) (c := 16) (m := 6) h16_S2 (by decide) hq16
        calc ((56 : Nat) : ℚ) * (((28 : Nat) : ℚ) * (((∏ i ∈ Finset.range 6, (q - (s2.base.Wstar ∪ s2.W2).card - i) : Nat) : ℚ) * (s2.wt * ((512 : ℚ) ^ 6)⁻¹)))
            = s2.wt * (((56 * 28 : Nat) : ℚ) * (((∏ i ∈ Finset.range 6, (q - (s2.base.Wstar ∪ s2.W2).card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 6)⁻¹)) := by push_cast; ring
          _ ≤ s2.wt * (((56 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by positivity)) s2.wt_nonneg
      · exact hsum_le_blk64 _ _ c7 fun b3 _ =>
          @sum_addRowWithStarE2_wt_le q 7 hq (by decide) s2 hE0 _ _ _ _ b3 _ _ _ _ _ _ _
            ((Finset.card_le_card Finset.sdiff_subset).trans (s2.base.card_starHitsLeaf_le_two _)) h16_S2 hq16) ?_
    rw [Finset.length_toList, card_parentBlks]
    have hbr8_le := a3_starE2_br8_le hq hq16
    calc _ = s2.wt * (((56 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 +
            (8 : ℚ) * (exactFallPow (q - 16) 7 9 + (14 / 64 : ℚ) * exactFallPow (q - 16) 6 9 +
              (42 / 4096 : ℚ) * exactFallPow (q - 16) 5 9)) := by dsimp [c7]; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbr8_le s2.wt_nonneg
  · simp only [dif_neg hcond, if_neg hcond, List.map_nil, List.sum_nil, mul_zero, le_refl]

private theorem sum_extendA3Br9_wt_le {q : Nat} (hq : q ≤ 84) (s2 : SR2A2 q) (hE0 : s2.we.E = ∅) (hq16 : 16 ≤ q) :
    ((extendA3Br9 s2 hE0).map WeightedExtra.wt).sum ≤
      s2.wt * (if s2.r2.val = s2.base.rStar.val + 4 then
        ((64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 +
        (if q ≥ 21 then ((3 * 64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 else 0) +
        (64 : ℚ) * exactFallPow q 8 9 else 0) := by
  classical
  have hW16 : s2.base.Wstar.card = 16 := s2.base.hWstar_card.1 s2.s1.hbase_A
  unfold extendA3Br9; dsimp only
  by_cases hcond : s2.r2.val = s2.base.rStar.val + 4
  · simp only [dif_pos hcond, if_pos hcond, List.map_flatMap, list_sum_flatMap]
    have h16_S2 : 16 ≤ (s2.base.Wstar ∪ s2.W2).card := hW16 ▸ Finset.card_le_card Finset.subset_union_left
    let c7 : ℚ := s2.wt * (exactFallPow (q - 16) 7 9 + ((2 * 7 : Nat) : ℚ) / 64 * exactFallPow (q - 16) (7 - 1) 9 + ((7 * (7 - 1) : Nat) : ℚ) / 4096 * exactFallPow (q - 16) (7 - 2) 9)
    refine le_trans (hsum_le_blk64 _ _ c7 fun b3 _ =>
      @sum_addRowWithStarE2_wt_le q 7 hq (by decide) s2 hE0 _ _ _ _ b3 _ _ _ _ _ _ _
        ((Finset.card_le_card Finset.sdiff_subset).trans (s2.base.card_starHitsLeaf_le_two _)) h16_S2 hq16) ?_
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin]
    have hk7 := a3_starE2_k7_le hq hq16
    calc _ = s2.wt * ((64 : ℚ) * (exactFallPow (q - 16) 7 9 + (14 / 64 : ℚ) * exactFallPow (q - 16) 6 9 +
              (42 / 4096 : ℚ) * exactFallPow (q - 16) 5 9)) := by dsimp [c7]; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hk7 s2.wt_nonneg
  · simp only [dif_neg hcond, if_neg hcond, List.map_nil, List.sum_nil, mul_zero, le_refl]

theorem sum_extendA3_wt_le {q : Nat} (hq : q ≤ 84) (s2 : SR2A2 q)
    (hW1_le : s2.s1.W1.card ≤ 8)
    (hW2_m1 : s2.r2.val + 1 = s2.base.rStar.val → 6 ≤ s2.W2.card ∧ Disjoint s2.W2 s2.base.Wstar)
    (hW2_m2 : s2.r2.val + 2 = s2.base.rStar.val ∧ s2.r1.val + 1 = s2.base.rStar.val →
      Disjoint s2.W2 (s2.base.Wstar ∪ s2.s1.W1))
    (hW2_ge6 : s2.we.E = ∅ → ¬ (s2.r2.val + 2 = s2.base.rStar.val ∧ s2.r1.val + 1 = s2.base.rStar.val) →
      ¬ (s2.r2.val = s2.base.rStar.val + 2 ∧ s2.r1.val = s2.base.rStar.val + 3 ∧ s2.base.rStar.val = 12) →
      6 ≤ s2.W2.card) :
    ((extendA3 s2).map WeightedExtra.wt).sum ≤ s2.wt * fExt2A_q q := by
  classical
  set b := s2.base; set rS := b.rStar; set r1 := s2.r1; set r2 := s2.r2
  have hW16 : b.Wstar.card = 16 := b.hWstar_card.1 s2.s1.hbase_A
  have hq16 : 16 ≤ q := by have h := Finset.card_le_univ b.Wstar; rw [Fintype.card_fin, hW16] at h; exact h
  have hf1_le_f2 : fExt1A_q q ≤ fExt2A_q q := by
    rw [fExt1A_q_eq hq, fExt2A_q_eq hq]
    have h1 : (0 : ℚ) ≤ (if q ≥ 21 then ((3 * 64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 else 0) := by
      split_ifs; positivity [exactFallPow_nonneg (q - 21) 5 9]; norm_num
    have h2 : (0 : ℚ) ≤ (if q ≥ 6 then ((72 : Nat) : ℚ) * exactFallPow (q - 6) 7 9 else 0) := by
      split_ifs; positivity [exactFallPow_nonneg (q - 6) 7 9]; norm_num
    have h3 : (0 : ℚ) ≤ (if q ≥ 12 then ((8 : Nat) : ℚ) * exactFallPow (q - 12) 6 9 else 0) := by
      split_ifs; positivity [exactFallPow_nonneg (q - 12) 6 9]; norm_num
    linarith
  unfold extendA3
  dsimp only
  split_ifs with hmode0 hmode1
  · exact (sum_extendA3Mode0_wt_le hq s2 hmode0).trans (mul_le_mul_of_nonneg_left hf1_le_f2 s2.wt_nonneg)
  · exact sum_extendA3Mode1_wt_le hq s2 _ hmode1 (hW2_m2 hmode1)
  · have hE0 : s2.we.E = ∅ := by push Not at hmode0; exact hmode0.1
    have hnot12 : ¬ (r2.val = rS.val + 2 ∧ r1.val = rS.val + 3 ∧ rS.val = 12) := fun h => hmode0 (Or.inr h)
    have _hr1_v : r1.val = s2.s1.r1.val := rfl
    have hW2_6 : 6 ≤ s2.W2.card := hW2_ge6 hE0 hmode1 hnot12
    set R1 := rowsPos.filter fun r3 : Fin R_MID => (r3.val + 3 ≤ rS.val ∨ rS.val + 3 ≤ r3.val) ∧ r3.val + 3 ≤ r2.val
    set R5 := rowsPos.filter fun r3 : Fin R_MID =>
      (r3.val + 2 = rS.val ∨ r3.val + 1 = rS.val ∨ rS.val + 2 = r3.val) ∧ r3.val + 3 ≤ r2.val
    set cond23 : Prop := 2 ≤ r2.val ∧ (r2.val - 1 + 3 ≤ rS.val ∨ rS.val + 3 ≤ r2.val - 1)
    set cond4 : Prop := 3 ≤ r2.val ∧ (r2.val - 2 + 3 ≤ rS.val ∨ rS.val + 3 ≤ r2.val - 2)
    set cond789 : Prop := r2.val = rS.val + 3 ∨ r2.val = rS.val + 4
    have hR1_cnt : R1.card + (if cond23 then 1 else 0) + (if cond789 then 1 else 0) ≤ 15 := by
      split_ifs with hc23 hc789
      · let r3m : Fin R_MID := ⟨r2.val - 1, by have := r2.isLt; unfold R_MID at *; omega⟩
        have hr3m_pos : r3m ∈ rowsPos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [r3m]; omega⟩
        have hr3m_not : r3m ∉ R1 := fun hm => by have := (Finset.mem_filter.mp hm).2.2; dsimp [r3m] at this; omega
        have hr2_pos : r2 ∈ rowsPos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s2.hr2⟩
        have hr2_not : r2 ∉ insert r3m R1 := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨fun h => by have := congrArg Fin.val h; dsimp [r3m] at this; omega,
                 fun hm => by have := (Finset.mem_filter.mp hm).2.2; omega⟩
        have hsub : insert r2 (insert r3m R1) ⊆ rowsPos :=
          Finset.insert_subset_iff.mpr ⟨hr2_pos, Finset.insert_subset_iff.mpr ⟨hr3m_pos, Finset.filter_subset _ _⟩⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hr2_not, Finset.card_insert_of_notMem hr3m_not, card_rowsPos] at hc; omega
      · let r3m : Fin R_MID := ⟨r2.val - 1, by have := r2.isLt; unfold R_MID at *; omega⟩
        have hr3m_pos : r3m ∈ rowsPos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [r3m]; omega⟩
        have hr3m_not : r3m ∉ R1 := fun hm => by have := (Finset.mem_filter.mp hm).2.2; dsimp [r3m] at this; omega
        have hsub : insert r3m R1 ⊆ rowsPos := Finset.insert_subset_iff.mpr ⟨hr3m_pos, Finset.filter_subset _ _⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hr3m_not, card_rowsPos] at hc; omega
      · have hr2_pos : r2 ∈ rowsPos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s2.hr2⟩
        have hr2_not : r2 ∉ R1 := fun hm => by have := (Finset.mem_filter.mp hm).2.2; omega
        have hsub : insert r2 R1 ⊆ rowsPos := Finset.insert_subset_iff.mpr ⟨hr2_pos, Finset.filter_subset _ _⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hr2_not, card_rowsPos] at hc; omega
      · exact (Finset.card_filter_le _ _).trans (le_of_eq card_rowsPos)
    have hR5_cnt : R5.card + (if cond789 then 1 else 0) ≤ 3 := by
      split_ifs with hc789
      · have hle2 : R5.card ≤ 2 := by
          calc R5.card = (R5.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
            _ ≤ ({rS.val - 2, rS.val - 1} : Finset Nat).card := Finset.card_le_card fun x hx => by
                  obtain ⟨r3, hr3, rfl⟩ := Finset.mem_image.mp hx
                  have h := (Finset.mem_filter.mp hr3).2
                  simp only [Finset.mem_insert, Finset.mem_singleton]; dsimp [cond789] at hc789; omega
            _ ≤ 2 := Finset.card_le_two
        omega
      · have hle3 : R5.card ≤ 3 := by
          calc R5.card = (R5.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
            _ ≤ ({rS.val - 2, rS.val - 1, rS.val + 2} : Finset Nat).card := Finset.card_le_card fun x hx => by
                  obtain ⟨r3, hr3, rfl⟩ := Finset.mem_image.mp hx
                  have h := (Finset.mem_filter.mp hr3).2
                  simp only [Finset.mem_insert, Finset.mem_singleton]; omega
            _ ≤ 3 := Finset.card_le_three
        omega
    simp only [List.map_append, List.sum_append]
    refine le_trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (sum_extendA3Br1_wt_le hq s2 hE0) (sum_extendA3Br2_wt_le hq s2 hE0 hW2_6 hq16))
      (sum_extendA3Br3_wt_le hq s2 hE0 hW1_le hW2_6 hq16)) (sum_extendA3Br4_wt_le hq s2 hE0 hW2_6 hq16))
      (sum_extendA3Br5_wt_le hq s2 hE0 hq16)) (sum_extendA3Br6_wt_le hq s2 hE0 hW2_m1))
      (sum_extendA3Br7_wt_le hq s2 hE0 hq16)) (sum_extendA3Br8_wt_le hq s2 hE0 hq16))
      (sum_extendA3Br9_wt_le hq s2 hE0 hq16)) ?_
    have hfactor : s2.wt * (((R1.card * 64 : Nat) : ℚ) * exactFallPow q 8 9) +
        s2.wt * (if cond23 ∧ r2.val + 2 ≤ r1.val then (64 : ℚ) * exactFallPow q 8 9 + (8 : ℚ) * exactFallPow (q - 6) 7 9 else 0) +
        s2.wt * (if cond23 ∧ r2.val + 1 = r1.val then (64 : ℚ) * exactFallPow q 8 9 + (8 : ℚ) * exactFallPow (q - 6) 7 9 + (8 : ℚ) * exactFallPow (q - 12) 6 9 else 0) +
        s2.wt * (if cond4 then (64 : ℚ) * exactFallPow (q - 6) 7 9 else 0) +
        s2.wt * (((R5.card * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9) +
        s2.wt * (if 3 ≤ rS.val ∧ r2.val + 1 = rS.val then (if q ≥ 21 then ((64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 else 0) else 0) +
        s2.wt * (if r2.val = rS.val + 3 ∧ r1.val = rS.val + 4 then
          ((64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 +
          (if q ≥ 21 then ((3 * 64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 else 0) +
          ((72 : Nat) : ℚ) * exactFallPow (q - 6) 7 9 + ((8 : Nat) : ℚ) * exactFallPow (q - 12) 6 9 +
          (64 : ℚ) * exactFallPow q 8 9 else 0) +
        s2.wt * (if r2.val = rS.val + 3 ∧ rS.val + 5 ≤ r1.val then
          ((64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 +
          (if q ≥ 21 then ((3 * 64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 else 0) +
          (64 : ℚ) * exactFallPow q 8 9 else 0) +
        s2.wt * (if r2.val = rS.val + 4 then
          ((64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 +
          (if q ≥ 21 then ((3 * 64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 else 0) +
          (64 : ℚ) * exactFallPow q 8 9 else 0) ≤ s2.wt * fExt2A_q q := by
      rw [← mul_add, ← mul_add, ← mul_add, ← mul_add, ← mul_add, ← mul_add, ← mul_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ s2.wt_nonneg
      rw [fExt2A_q_eq hq]
      have hq6 : q ≥ 6 := by omega
      have hq12 : q ≥ 12 := by omega
      simp only [hq16, hq6, hq12, ↓reduceIte]
      have hnn8 := exactFallPow_nonneg q 8 9
      have hnn6 := exactFallPow_nonneg (q - 16) 6 9
      have hnn7 := exactFallPow_nonneg (q - 6) 7 9
      have hnn12 := exactFallPow_nonneg (q - 12) 6 9
      have hnn21 : (0 : ℚ) ≤ (if q ≥ 21 then ((3 * 64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 else 0) := by
        split_ifs; positivity [exactFallPow_nonneg (q - 21) 5 9]; norm_num
      have hR1q : (R1.card : ℚ) + (if cond23 then (1 : ℚ) else 0) + (if cond789 then (1 : ℚ) else 0) ≤ 15 := by
        have h : R1.card + (if cond23 then 1 else 0) + (if cond789 then 1 else 0) ≤ 15 := hR1_cnt
        split_ifs at h ⊢ <;> exact_mod_cast h
      have hR5q : (R5.card : ℚ) + (if cond789 then (1 : ℚ) else 0) ≤ 3 := by
        have h : R5.card + (if cond789 then 1 else 0) ≤ 3 := hR5_cnt
        split_ifs at h ⊢ <;> exact_mod_cast h
      have hR1_mul : (R1.card : ℚ) * 64 * exactFallPow q 8 9 ≤
          (15 - (if cond23 then (1 : ℚ) else 0) - (if cond789 then (1 : ℚ) else 0)) * 64 * exactFallPow q 8 9 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by norm_num)) hnn8
      have hR5_mul : (R5.card : ℚ) * 64 * 28 * exactFallPow (q - 16) 6 9 ≤
          (3 - (if cond789 then (1 : ℚ) else 0)) * 64 * 28 * exactFallPow (q - 16) 6 9 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by norm_num)) (by norm_num)) hnn6
      -- Split on `r2 = rS + 3`, `r2 = rS + 4`, or neither!
      by_cases h78 : r2.val = rS.val + 3
      · have hnot23 : ¬ cond23 := by dsimp [cond23]; omega
        have hnot4 : ¬ cond4 := by dsimp [cond4]; omega
        have hnot6 : ¬ (3 ≤ rS.val ∧ r2.val + 1 = rS.val) := by omega
        have hnot9 : ¬ (r2.val = rS.val + 4) := by omega
        have hc789 : cond789 := Or.inl h78
        simp only [hnot23, hnot4, hnot6, hnot9, hc789, false_and, ↓reduceIte, add_zero] at hR1_mul hR5_mul ⊢
        by_cases h4 : r1.val = rS.val + 4
        · have hnot5 : ¬ (r2.val = rS.val + 3 ∧ rS.val + 5 ≤ r1.val) := by omega
          have h7 : r2.val = rS.val + 3 ∧ r1.val = rS.val + 4 := ⟨h78, h4⟩
          rw [if_pos h7, if_neg hnot5]; push_cast; linarith
        · have h5 : r2.val = rS.val + 3 ∧ rS.val + 5 ≤ r1.val := ⟨h78, by have := s2.hr2_lt; omega⟩
          have hnot7 : ¬ (r2.val = rS.val + 3 ∧ r1.val = rS.val + 4) := fun h => h4 h.2
          rw [if_neg hnot7, if_pos h5]; push_cast; linarith
      · by_cases h9 : r2.val = rS.val + 4
        · have hnot4 : ¬ cond4 := by dsimp [cond4]; omega
          have hnot6 : ¬ (3 ≤ rS.val ∧ r2.val + 1 = rS.val) := by omega
          have hc789 : cond789 := Or.inr h9
          have hnot7 : ¬ (r2.val = rS.val + 3 ∧ r1.val = rS.val + 4) := fun h => h78 h.1
          have hnot8 : ¬ (r2.val = rS.val + 3 ∧ rS.val + 5 ≤ r1.val) := fun h => h78 h.1
          simp only [hnot7, hnot8, hnot4, hnot6, hc789, ↓reduceIte, add_zero] at hR1_mul hR5_mul ⊢
          rw [if_pos h9]
          by_cases hc23 : cond23
          · by_cases hr12 : r2.val + 2 ≤ r1.val
            · have hc2 : cond23 ∧ r2.val + 2 ≤ r1.val := ⟨hc23, hr12⟩
              have hnot3 : ¬ (cond23 ∧ r2.val + 1 = r1.val) := fun h => by omega
              simp only [hc23, ↓reduceIte] at hR1_mul
              rw [if_pos hc2, if_neg hnot3]; push_cast; linarith
            · have hc3 : cond23 ∧ r2.val + 1 = r1.val := ⟨hc23, by have := s2.hr2_lt; omega⟩
              have hnot2 : ¬ (cond23 ∧ r2.val + 2 ≤ r1.val) := fun h => hr12 h.2
              simp only [hc23, ↓reduceIte] at hR1_mul
              rw [if_neg hnot2, if_pos hc3]; push_cast; linarith
          · have hnot2 : ¬ (cond23 ∧ r2.val + 2 ≤ r1.val) := fun h => hc23 h.1
            have hnot3 : ¬ (cond23 ∧ r2.val + 1 = r1.val) := fun h => hc23 h.1
            simp only [hc23, ↓reduceIte] at hR1_mul
            rw [if_neg hnot2, if_neg hnot3]; push_cast; linarith
        · have hnot789 : ¬ cond789 := fun h => h.elim h78 h9
          have hnot7 : ¬ (r2.val = rS.val + 3 ∧ r1.val = rS.val + 4) := fun h => h78 h.1
          have hnot8 : ¬ (r2.val = rS.val + 3 ∧ rS.val + 5 ≤ r1.val) := fun h => h78 h.1
          simp only [hnot7, hnot8, h9, hnot789, ↓reduceIte, add_zero] at hR1_mul hR5_mul ⊢
          have hbr6_le : (if 3 ≤ rS.val ∧ r2.val + 1 = rS.val then
              (if q ≥ 21 then ((64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 else 0) else 0) ≤
              (if q ≥ 21 then ((3 * 64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 else 0) := by
            split_ifs
            · push_cast; linarith [exactFallPow_nonneg (q - 21) 5 9]
            · exact le_rfl
            · push_cast; linarith [exactFallPow_nonneg (q - 21) 5 9]
            · exact le_rfl
          have hbr4_le : (if cond4 then (64 : ℚ) * exactFallPow (q - 6) 7 9 else 0) ≤ (64 : ℚ) * exactFallPow (q - 6) 7 9 := by
            split_ifs
            · exact le_rfl
            · linarith
          by_cases hc23 : cond23
          · by_cases hr12 : r2.val + 2 ≤ r1.val
            · have hc2 : cond23 ∧ r2.val + 2 ≤ r1.val := ⟨hc23, hr12⟩
              have hnot3 : ¬ (cond23 ∧ r2.val + 1 = r1.val) := fun h => by omega
              simp only [hc23, ↓reduceIte] at hR1_mul
              rw [if_pos hc2, if_neg hnot3]; push_cast at hbr6_le ⊢; linarith
            · have hc3 : cond23 ∧ r2.val + 1 = r1.val := ⟨hc23, by have := s2.hr2_lt; omega⟩
              have hnot2 : ¬ (cond23 ∧ r2.val + 2 ≤ r1.val) := fun h => hr12 h.2
              simp only [hc23, ↓reduceIte] at hR1_mul
              rw [if_neg hnot2, if_pos hc3]; push_cast at hbr6_le ⊢; linarith
          · have hnot2 : ¬ (cond23 ∧ r2.val + 2 ≤ r1.val) := fun h => hc23 h.1
            have hnot3 : ¬ (cond23 ∧ r2.val + 1 = r1.val) := fun h => hc23 h.1
            simp only [hc23, ↓reduceIte] at hR1_mul
            rw [if_neg hnot2, if_neg hnot3]; push_cast at hbr6_le ⊢; linarith
    exact hfactor

/-! ### 6. Extraction `exists_extendA3_of_row`, `uc_sr2_a3_bound`, & `uc_sr2_a_bound` -/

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

theorem exists_extendA3_of_row {q : Nat} (pf : Fin q → HMsgBody)
    (s2 : SR2A2 q) (hbA : s2.base ∈ baseAList q)
    (hb_hit : s2.base.bs.hit (fun ki => (pathToDigits (pf ki.2).path53).1 ki.1))
    (hs2_hit : s2.we.hit (fun ki => (pathToDigits (pf ki.2).path53).1 ki.1))
    (hWstar_hit : ∀ i ∈ s2.base.Wstar, ∃ b0 ∈ s2.base.bStar, ∃ lf : Fin 8,
      Hit3 (fun u => (pathToDigits (pf u).path53).1) i s2.base.rStar s2.base.hrStar b0 lf)
    (hW1_hit : ∀ i ∈ s2.s1.W1, ∃ lf : Fin 8,
      Hit3 (fun u => (pathToDigits (pf u).path53).1) i s2.r1 s2.s1.hr1 s2.s1.b1 lf)
    (hW2_hit : ∀ i ∈ s2.W2, ∃ lf : Fin 8,
      Hit3 (fun u => (pathToDigits (pf u).path53).1) i s2.r2 s2.hr2 s2.b2 lf)
    (r3 : Fin R_MID) (hr3 : 1 ≤ r3.val) (hr3_lt : r3.val < s2.r2.val)
    (hr3_ne : r3 ≠ s2.base.rStar) (hr3_ne1 : r3.val ≠ s2.base.rStar.val + 1)
    (b3 : Fin 64) (hb3 : ClosedBlock (List.ofFn pf) r3 b3)
    (hcl_rS : closedBlocksAt (List.ofFn pf) s2.base.rStar = s2.base.bStar)
    (hcl_r1 : closedBlocksAt (List.ofFn pf) s2.r1 = {s2.s1.b1})
    (hcl_r2 : closedBlocksAt (List.ofFn pf) s2.r2 = {s2.b2})
    (huncl3 : ∀ hr3' : r3.val + 1 < R_MID, r3.val + 1 ≠ s2.base.rStar.val →
      r3.val + 1 ≠ s2.r1.val → r3.val + 1 ≠ s2.r2.val →
      closedBlocksAt (List.ofFn pf) ⟨r3.val + 1, hr3'⟩ = ∅) :
    ∃ we ∈ extendA3 s2, we.hit (fun ki => (pathToDigits (pf ki.2).path53).1 ki.1) := by
  classical
  set b := s2.base
  set rS := b.rStar
  set r1 := s2.r1
  set r2 := s2.r2
  have _hrS_v : rS.val = s2.s1.base.rStar.val := rfl
  have _hrS_b : rS.val = s2.base.rStar.val := rfl
  have _hr1_v : r1.val = s2.s1.r1.val := rfl
  have _hr1_2 : r1.val = s2.r1.val := rfl
  have _hr2_2 : r2.val = s2.r2.val := rfl
  set pd : Fin q → Fin 17 → Fin 8 := fun u => (pathToDigits (pf u).path53).1
  set g : Fin 17 × Fin q → Fin 8 := fun ki => pd ki.2 ki.1
  set excl12 : Finset (Fin q) := s2.s1.W1 ∪ s2.W2
  set exclS2 : Finset (Fin q) := b.Wstar ∪ s2.W2
  set exclAll : Finset (Fin q) := b.Wstar ∪ s2.s1.W1 ∪ s2.W2
  have hr3_pos : r3 ∈ rowsPos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr3⟩
  -- Basic direct-witness helpers (mirroring `exists_extendA2_of_row`):
  have hdir_free : r3.val + 1 ≠ rS.val → r3.val + 1 ≠ r1.val → r3.val + 1 ≠ r2.val →
      ∀ lf : Fin 8, ∃ i : Fin q, Hit3 pd i r3 hr3 b3 lf := fun hneS hne1 hne2 lf =>
    closedBlock_direct_of_not_child pf r3 b3 hb3 lf fun hr3' hch => by
      have hm : childBlk b3 lf ∈ closedBlocksAt (List.ofFn pf) ⟨r3.val + 1, hr3'⟩ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
      rw [huncl3 hr3' hneS hne1 hne2] at hm; exact Finset.notMem_empty _ hm
  have hdir_adj2 : r3.val + 1 = r2.val → ∀ lf : Fin 8, childBlk b3 lf ≠ s2.b2 →
      ∃ i : Fin q, i ∉ s2.W2 ∧ Hit3 pd i r3 hr3 b3 lf := fun h2 lf hnc => by
    obtain ⟨i, hi⟩ := closedBlock_direct_of_not_child pf r3 b3 hb3 lf fun hr3' hch => by
      have hre : (⟨r3.val + 1, hr3'⟩ : Fin R_MID) = r2 := Fin.ext h2
      have hm : childBlk b3 lf ∈ closedBlocksAt (List.ofFn pf) r2 := by
        rw [← hre]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
      rw [hcl_r2, Finset.mem_singleton] at hm; exact hnc hm
    refine ⟨i, fun hm2 => ?_, hi⟩
    obtain ⟨lf2, h2hit⟩ := hW2_hit i hm2
    have hre : (⟨r3.val + 1, by have := r2.isLt; omega⟩ : Fin R_MID) = r2 := Fin.ext h2
    have h2hit' : Hit3 pd i ⟨r3.val + 1, by have := r2.isLt; omega⟩ (by dsimp; omega) s2.b2 lf2 := by
      have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r2 → Hit3 pd i r' hr' s2.b2 lf2 := by
        intro r' hr' heq; subst heq; exact h2hit
      exact hcast _ _ hre
    exact hnc (direct_witness_disjoint_from_row_above hi h2hit')
  have hnot2_of_m2 : r3.val + 2 = r2.val → ∀ {i : Fin q} {lf : Fin 8},
      lf ≠ ⟨s2.b2.val / 8, by omega⟩ → Hit3 pd i r3 hr3 b3 lf → i ∉ s2.W2 := fun h2 i lf hne hi hm2 => by
    obtain ⟨lf2, h2hit⟩ := hW2_hit i hm2
    have hidx : (⟨r3.val + 1, by have := r3.isLt; unfold R_MID at *; omega⟩ : Fin 17) =
        ⟨r2.val - 1, by have := r2.isLt; unfold R_MID at *; omega⟩ := Fin.ext (by dsimp; omega)
    exact hne ((hi.2.2).symm.trans ((congrArg (pd i) hidx).trans h2hit.1))
  have hnot1_of_m2 : r3.val + 2 = r1.val → ∀ {i : Fin q} {lf : Fin 8},
      lf ≠ ⟨s2.s1.b1.val / 8, by omega⟩ → Hit3 pd i r3 hr3 b3 lf → i ∉ s2.s1.W1 := fun h1 i lf hne hi hm1 => by
    obtain ⟨lf1, h1hit⟩ := hW1_hit i hm1
    have hidx : (⟨r3.val + 1, by have := r3.isLt; unfold R_MID at *; omega⟩ : Fin 17) =
        ⟨r1.val - 1, by have := r1.isLt; unfold R_MID at *; omega⟩ := Fin.ext (by dsimp; omega)
    exact hne ((hi.2.2).symm.trans ((congrArg (pd i) hidx).trans h1hit.1))
  have hmem_starLeaf : r3.val = rS.val + 2 → ∀ {i : Fin q} {lf : Fin 8},
      i ∈ b.Wstar → Hit3 pd i r3 hr3 b3 lf → i ∈ b.starHitsLeaf ⟨b3.val / 8, by omega⟩ := fun hp2 i lf hiS hhit => by
    have hidx : (⟨rS.val + 1, by have := rS.isLt; unfold R_MID at *; omega⟩ : Fin 17) =
        ⟨r3.val - 1, by have := r3.isLt; unfold R_MID at *; omega⟩ := Fin.ext (by dsimp; omega)
    have hd : g (⟨rS.val + 1, by have := rS.isLt; unfold R_MID at *; omega⟩, i) = ⟨b3.val / 8, by omega⟩ := by
      dsimp [g]; rw [hidx]; exact hhit.1
    exact b.mem_starHitsLeaf_of_hit g (baseAList_Wstar_surj hbA) hb_hit hiS hd
  -- Helper: `mkWE3` hit when `Enew = ∅`!
  have hmk_hit0 : ∀ {dm : Nat} {r3' hr3' hr3_lt' hr3_ne' eL w3 hcross hE_old h1 h2 h3},
      (∀ j : Fin dm, Hit3 pd (w3 j) r3' hr3' b3 (eL j)) →
      (mkWE3 s2 r3' hr3' hr3_lt' hr3_ne' b3 eL w3 hcross hE_old
        ∅ (Fin.elim0 ∘ fun c => absurd c.2 (Finset.notMem_empty _)) h1 h2 h3).hit g := fun hbars => by
    refine ⟨?_, fun ⟨c, hc⟩ => ?_⟩
    · dsimp [mkWE3]; exact (BarSpec.hit_append _ _ _ _ _).mpr ⟨hs2_hit.1, hbars⟩
    · dsimp [mkWE3] at hc ⊢
      have hm : c ∈ s2.we.E := by simpa using hc
      rw [dif_pos hm]; exact hs2_hit.2 ⟨c, hm⟩
  -- Helper: near-`rS` (`r3 ∈ {rS - 2, rS - 1, rS + 2}`) with `r3 + 3 ≤ r2` produces `L6` avoiding `b.Wstar`!
  have hnear_L6 : (r3.val + 2 = rS.val ∨ r3.val + 1 = rS.val ∨ rS.val + 2 = r3.val) → r3.val + 3 ≤ r2.val →
      ∃ L6 ∈ Finset.powersetCard 6 (Finset.univ : Finset (Fin 8)),
        ∀ lf ∈ L6, ∃ i : ↥(Finset.univ \ b.Wstar : Finset (Fin q)), Hit3 pd i.1 r3 hr3 b3 lf := fun hnearS hfar2 => by
    have hfar1 : r3.val + 3 ≤ r1.val := by dsimp [r1, r2, SR2A2.r1] at *; have := s2.hr2_lt; omega
    rcases hnearS with hm2 | hm1 | hp2
    · let bad : Finset (Fin 8) := b.bStar.image fun b0 => ⟨b0.val / 8, by omega⟩
      have hbad : bad.card ≤ 2 := Finset.card_image_le.trans (le_of_eq b.hbStar)
      have hgood : 6 ≤ (Finset.univ \ bad).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨L6, hL6sub, hL6c⟩ := Finset.exists_subset_card_eq hgood
      refine ⟨L6, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hL6c⟩, fun lf hlf => ?_⟩
      have hnotbad : lf ∉ bad := (Finset.mem_sdiff.mp (hL6sub hlf)).2
      obtain ⟨i, hi⟩ := hdir_free (by omega) (by omega) (by omega) lf
      refine ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmS => ?_⟩⟩, hi⟩
      obtain ⟨b0, hb0, lf0, h0⟩ := hWstar_hit i hmS
      have hidx : (⟨r3.val + 1, by have := r3.isLt; unfold R_MID at *; omega⟩ : Fin 17) =
          ⟨rS.val - 1, by have := rS.isLt; unfold R_MID at *; omega⟩ := Fin.ext (by dsimp; omega)
      have hlf_eq : lf = ⟨b0.val / 8, by omega⟩ := (hi.2.2).symm.trans ((congrArg (pd i) hidx).trans h0.1)
      exact hnotbad (Finset.mem_image.mpr ⟨b0, hb0, hlf_eq.symm⟩)
    · let bad : Finset (Fin 8) := Finset.univ.filter fun lf => childBlk b3 lf ∈ b.bStar
      have hbad : bad.card ≤ 2 := by
        calc bad.card = (bad.image (childBlk b3)).card := (Finset.card_image_of_injective _ (fun x y h => by
              have := congrArg Fin.val h; dsimp [childBlk] at this; exact Fin.ext (by omega))).symm
          _ ≤ b.bStar.card := Finset.card_le_card fun x hx => by
              obtain ⟨lf, hlf, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp hlf).2
          _ = 2 := b.hbStar
      have hgood : 6 ≤ (Finset.univ \ bad).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨L6, hL6sub, hL6c⟩ := Finset.exists_subset_card_eq hgood
      refine ⟨L6, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hL6c⟩, fun lf hlf => ?_⟩
      have hnotbad : childBlk b3 lf ∉ b.bStar := fun hm =>
        (Finset.mem_sdiff.mp (hL6sub hlf)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
      obtain ⟨i, hi⟩ := closedBlock_direct_of_not_child pf r3 b3 hb3 lf fun hr3' hch => by
        have hre : (⟨r3.val + 1, hr3'⟩ : Fin R_MID) = rS := Fin.ext hm1
        have hm : childBlk b3 lf ∈ closedBlocksAt (List.ofFn pf) rS := by
          rw [← hre]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
        rw [hcl_rS] at hm; exact hnotbad hm
      refine ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmS => ?_⟩⟩, hi⟩
      obtain ⟨b0, hb0, lf0, h0⟩ := hWstar_hit i hmS
      have hre : (⟨r3.val + 1, by have := rS.isLt; omega⟩ : Fin R_MID) = rS := Fin.ext hm1
      have h0' : Hit3 pd i ⟨r3.val + 1, by have := rS.isLt; omega⟩ (by dsimp; omega) b0 lf0 := by
        have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = rS → Hit3 pd i r' hr' b0 lf0 := by
          intro r' hr' heq; subst heq; exact h0
        exact hcast _ _ hre
      exact hnotbad ((direct_witness_disjoint_from_row_above hi h0').symm ▸ hb0)
    · have hdir := hdir_free (by omega) (by omega) (by omega)
      let wf : Fin 8 → Fin q := fun lf => (hdir lf).choose
      have hwf : ∀ lf, Hit3 pd (wf lf) r3 hr3 b3 lf := fun lf => (hdir lf).choose_spec
      have hwinj : Function.Injective wf := fun a c hac => (hit3_inj_same_row (hwf a) (hac ▸ hwf c)).2
      let bad : Finset (Fin 8) := Finset.univ.filter fun lf => wf lf ∈ b.Wstar
      have hbad : bad.card ≤ 2 := by
        calc bad.card = (bad.image wf).card := (Finset.card_image_of_injective _ hwinj).symm
          _ ≤ (b.starHitsLeaf ⟨b3.val / 8, by omega⟩).card := Finset.card_le_card fun i hi => by
              obtain ⟨lf, hlf, rfl⟩ := Finset.mem_image.mp hi
              exact hmem_starLeaf hp2.symm (Finset.mem_filter.mp hlf).2 (hwf lf)
          _ ≤ 2 := b.card_starHitsLeaf_le_two _
      have hgood : 6 ≤ (Finset.univ \ bad).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨L6, hL6sub, hL6c⟩ := Finset.exists_subset_card_eq hgood
      refine ⟨L6, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hL6c⟩, fun lf hlf => ?_⟩
      have hnotS : wf lf ∉ b.Wstar := fun hm =>
        (Finset.mem_sdiff.mp (hL6sub hlf)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
      exact ⟨⟨wf lf, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotS⟩⟩, hwf lf⟩
  -- Unfold `extendA3` and match Mode 0 / Mode 1 / Mode 2!
  unfold extendA3
  dsimp only
  split_ifs with hmode0 hmode1
  · -- Mode 0: `r2 = rS + 2`, so `r3 ≤ rS - 1`!
    unfold extendA3Mode0; dsimp only
    have hr2_p2 : r2.val = rS.val + 2 := by
      rcases hmode0 with hE | h12
      · obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hE; exact (s2.hE_loc c hc).2.1
      · exact h12.1
    have hr3_le : r3.val + 1 ≤ rS.val := by
      have hne : r3.val ≠ rS.val := fun h => hr3_ne (Fin.ext h); omega
    by_cases hfar : r3.val + 3 ≤ rS.val
    · have hdir := hdir_free (by omega) (by have := s2.hr2_lt; omega) (by omega)
      let wf : Fin 8 → Fin q := fun lf => (hdir lf).choose
      have hwf : ∀ lf, Hit3 pd (wf lf) r3 hr3 b3 lf := fun lf => (hdir lf).choose_spec
      let w : Fin 8 ↪ Fin q := ⟨wf, fun a c hac => (hit3_inj_same_row (hwf a) (hac ▸ hwf c)).2⟩
      have hr3M : r3 ∈ (rowsPos.filter fun r : Fin R_MID => r.val + 3 ≤ rS.val).toList :=
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hr3_pos, hfar⟩)
      refine ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨r3, hr3M⟩, List.mem_attach _ _,
        List.mem_flatMap.mpr ⟨b3, (by simp only [Finset.mem_toList, Finset.mem_univ]),
          List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩), hmk_hit0 hwf⟩
    · have hnear : r3.val + 2 = rS.val ∨ r3.val + 1 = rS.val := by omega
      obtain ⟨L6, hL6M, hL6dir⟩ := hnear_L6 (hnear.elim Or.inl (Or.inr ∘ Or.inl)) (by omega)
      have hL6c : L6.card = 6 := (Finset.mem_powersetCard.mp hL6M).2
      let eL : Fin 6 ↪ Fin 8 := finsetEmbCast3 L6 hL6c
      let wf : Fin 6 → ↥(Finset.univ \ b.Wstar : Finset (Fin q)) := fun j => (hL6dir (eL j) (finsetEmb_mem L6 (Fin.cast hL6c.symm j))).choose
      have hwf : ∀ j, Hit3 pd (wf j).1 r3 hr3 b3 (eL j) := fun j => (hL6dir (eL j) (finsetEmb_mem L6 (Fin.cast hL6c.symm j))).choose_spec
      let w : Fin 6 ↪ ↥(Finset.univ \ b.Wstar : Finset (Fin q)) :=
        ⟨wf, fun a c hac => eL.injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hac ▸ hwf c)).2⟩
      have hr3M : r3 ∈ (rowsPos.filter fun r : Fin R_MID => r.val + 2 = rS.val ∨ r.val + 1 = rS.val).toList :=
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hr3_pos, hnear⟩)
      refine ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨r3, hr3M⟩, List.mem_attach _ _,
        List.mem_flatMap.mpr ⟨b3, (by simp only [Finset.mem_toList, Finset.mem_univ]),
          List.mem_flatMap.mpr ⟨⟨L6, Finset.mem_toList.mpr hL6M⟩, List.mem_attach _ _,
            List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩⟩), hmk_hit0 hwf⟩
  · -- Mode 1: `r2 = rS - 2 ∧ r1 = rS - 1` (`r3 < r2`)!
    unfold extendA3Mode1; dsimp only
    by_cases hfar2 : r3.val + 3 ≤ r2.val
    · have hdir := hdir_free (by omega) (by omega) (by omega)
      let wf : Fin 8 → Fin q := fun lf => (hdir lf).choose
      have hwf : ∀ lf, Hit3 pd (wf lf) r3 hr3 b3 lf := fun lf => (hdir lf).choose_spec
      let w : Fin 8 ↪ Fin q := ⟨wf, fun a c hac => (hit3_inj_same_row (hwf a) (hac ▸ hwf c)).2⟩
      have hr3M : r3 ∈ (rowsPos.filter fun r : Fin R_MID => r.val + 3 ≤ r2.val).toList :=
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hr3_pos, hfar2⟩)
      refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨r3, hr3M⟩, List.mem_attach _ _,
        List.mem_flatMap.mpr ⟨b3, (by simp only [Finset.mem_toList, Finset.mem_univ]),
          List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩)), hmk_hit0 hwf⟩
    · rcases (show r3.val + 2 = r2.val ∨ r3.val + 1 = r2.val by omega) with hm2 | hm1
      · have hc : 3 ≤ r2.val := by omega
        have hr3_eq : (⟨r2.val - 2, by have := r2.isLt; unfold R_MID at *; omega⟩ : Fin R_MID) = r3 := Fin.ext (by dsimp; omega)
        let eL := leavesAvoiding1 ⟨s2.b2.val / 8, by omega⟩
        have hdir0 := hdir_free (by omega) (by omega) (by omega)
        let wf : Fin 7 → ↥(Finset.univ \ s2.W2 : Finset (Fin q)) := fun j =>
          ⟨(hdir0 (eL j)).choose, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot2_of_m2 hm2 (leavesAvoiding1_ne _ j) (hdir0 (eL j)).choose_spec⟩⟩
        have hwf : ∀ j, Hit3 pd (wf j).1 r3 hr3 b3 (eL j) := fun j => (hdir0 (eL j)).choose_spec
        let w : Fin 7 ↪ ↥(Finset.univ \ s2.W2 : Finset (Fin q)) :=
          ⟨wf, fun a c hac => eL.injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hac ▸ hwf c)).2⟩
        dsimp only [b, rS, r1, r2] at hc; simp only [dif_pos hc]
        refine ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b3, (by simp only [Finset.mem_toList, Finset.mem_univ]),
            List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩)),
          hmk_hit0 fun j => by
            have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r3 → Hit3 pd (wf j).1 r' hr' b3 (eL j) := by
              intro r' hr' heq; subst heq; exact hwf j
            exact hcast _ _ hr3_eq⟩
      · have hc : 2 ≤ r2.val := by omega
        have hr3_eq : (⟨r2.val - 1, by have := r2.isLt; unfold R_MID at *; omega⟩ : Fin R_MID) = r3 := Fin.ext (by dsimp; omega)
        by_cases hpar : b3 ∈ parentBlks s2.b2
        · let L6 := leavesAvoiding2Set ⟨s2.b2.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨s2.s1.b1.val / 8, by omega⟩
          have hL6 := leavesAvoiding2Set_spec ⟨s2.b2.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨s2.s1.b1.val / 8, by omega⟩
          let eL : Fin 6 ↪ Fin 8 := finsetEmbCast3 L6 hL6.2
          have hdir : ∀ j : Fin 6, ∃ i : ↥(Finset.univ \ excl12 : Finset (Fin q)), Hit3 pd i.1 r3 hr3 b3 (eL j) := fun j => by
            have hmem := hL6.1 (finsetEmb_mem L6 (Fin.cast hL6.2.symm j))
            have hne1 : eL j ≠ ⟨s2.s1.b1.val / 8, by omega⟩ := (Finset.mem_erase.mp hmem).1
            have hne2 : eL j ≠ ⟨s2.b2.val % 8, Nat.mod_lt _ (by decide)⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
            obtain ⟨i, hnot2, hi⟩ := hdir_adj2 hm1 (eL j) fun hch => hne2 ((childBlk_eq_iff_of_parent hpar _).mp hch)
            exact ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmU =>
              (Finset.mem_union.mp hmU).elim (hnot1_of_m2 (by omega) hne1 hi) hnot2⟩⟩, hi⟩
          let wf : Fin 6 → ↥(Finset.univ \ excl12 : Finset (Fin q)) := fun j => (hdir j).choose
          have hwf : ∀ j, Hit3 pd (wf j).1 r3 hr3 b3 (eL j) := fun j => (hdir j).choose_spec
          let w : Fin 6 ↪ ↥(Finset.univ \ excl12 : Finset (Fin q)) :=
            ⟨wf, fun a c hac => eL.injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hac ▸ hwf c)).2⟩
          dsimp only [b, rS, r1, r2] at hc; simp only [dif_pos hc]
          refine ⟨_, List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b3, Finset.mem_toList.mpr hpar,
              List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩)),
            hmk_hit0 fun j => by
              have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r3 → Hit3 pd (wf j).1 r' hr' b3 (eL j) := by
                intro r' hr' heq; subst heq; exact hwf j
              exact hcast _ _ hr3_eq⟩
        · let eL := leavesAvoiding1 ⟨s2.s1.b1.val / 8, by omega⟩
          have hdir : ∀ j : Fin 7, ∃ i : ↥(Finset.univ \ excl12 : Finset (Fin q)), Hit3 pd i.1 r3 hr3 b3 (eL j) := fun j => by
            obtain ⟨i, hnot2, hi⟩ := hdir_adj2 hm1 (eL j) (childBlk_ne_of_not_parent hpar _)
            exact ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmU =>
              (Finset.mem_union.mp hmU).elim (hnot1_of_m2 (by omega) (leavesAvoiding1_ne _ j) hi) hnot2⟩⟩, hi⟩
          let wf : Fin 7 → ↥(Finset.univ \ excl12 : Finset (Fin q)) := fun j => (hdir j).choose
          have hwf : ∀ j, Hit3 pd (wf j).1 r3 hr3 b3 (eL j) := fun j => (hdir j).choose_spec
          let w : Fin 7 ↪ ↥(Finset.univ \ excl12 : Finset (Fin q)) :=
            ⟨wf, fun a c hac => eL.injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hac ▸ hwf c)).2⟩
          dsimp only [b, rS, r1, r2] at hc; simp only [dif_pos hc]
          refine ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr
              ⟨b3, Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpar⟩),
               List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩)),
            hmk_hit0 fun j => by
              have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r3 → Hit3 pd (wf j).1 r' hr' b3 (eL j) := by
                intro r' hr' heq; subst heq; exact hwf j
              exact hcast _ _ hr3_eq⟩
  · -- Mode 2 (General `E = ∅`): match all 9 branches!
    have hE0 : s2.we.E = ∅ := by push Not at hmode0; exact hmode0.1
    by_cases hfarS : r3.val + 3 ≤ rS.val ∨ rS.val + 3 ≤ r3.val
    · by_cases hfar2 : r3.val + 3 ≤ r2.val
      · -- Branch 1
        unfold extendA3Br1; dsimp only
        have hdir := hdir_free (by omega) (by have := s2.hr2_lt; omega) (by omega)
        let wf : Fin 8 → Fin q := fun lf => (hdir lf).choose
        have hwf : ∀ lf, Hit3 pd (wf lf) r3 hr3 b3 lf := fun lf => (hdir lf).choose_spec
        let w : Fin 8 ↪ Fin q := ⟨wf, fun a c hac => (hit3_inj_same_row (hwf a) (hac ▸ hwf c)).2⟩
        have hr3M : r3 ∈ (rowsPos.filter fun r : Fin R_MID => (r.val + 3 ≤ rS.val ∨ rS.val + 3 ≤ r.val) ∧ r.val + 3 ≤ r2.val).toList :=
          Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hr3_pos, hfarS, hfar2⟩)
        refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨r3, hr3M⟩, List.mem_attach _ _,
              List.mem_flatMap.mpr ⟨b3, (by simp only [Finset.mem_toList, Finset.mem_univ]),
                List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩)))))))), hmk_hit0 hwf⟩
      · rcases (show r3.val + 1 = r2.val ∨ r3.val + 2 = r2.val by omega) with hm1 | hm2
        · -- `r3 = r2 - 1`: Branch 2 (`r2 + 2 ≤ r1`) or Branch 3 (`r2 + 1 = r1`)!
          have hr3_eq : (⟨r2.val - 1, by have := r2.isLt; unfold R_MID at *; omega⟩ : Fin R_MID) = r3 := Fin.ext (by dsimp; omega)
          by_cases hr12 : r2.val + 2 ≤ r1.val
          · -- Branch 2
            unfold extendA3Br2; dsimp only
            have hcond : 2 ≤ r2.val ∧ (r2.val - 1 + 3 ≤ rS.val ∨ rS.val + 3 ≤ r2.val - 1) ∧ r2.val + 2 ≤ r1.val := by omega
            by_cases hpar : b3 ∈ parentBlks s2.b2
            · let eL := leavesAvoiding1 ⟨s2.b2.val % 8, Nat.mod_lt _ (by decide)⟩
              have hdir : ∀ j : Fin 7, ∃ i : Fin q, i ∉ s2.W2 ∧ Hit3 pd i r3 hr3 b3 (eL j) := fun j =>
                hdir_adj2 hm1 (eL j) fun hch => leavesAvoiding1_ne _ j ((childBlk_eq_iff_of_parent hpar _).mp hch)
              let wf : Fin 7 → ↥(Finset.univ \ s2.W2 : Finset (Fin q)) := fun j =>
                ⟨(hdir j).choose, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hdir j).choose_spec.1⟩⟩
              have hwf : ∀ j, Hit3 pd (wf j).1 r3 hr3 b3 (eL j) := fun j => (hdir j).choose_spec.2
              let w : Fin 7 ↪ ↥(Finset.univ \ s2.W2 : Finset (Fin q)) :=
                ⟨wf, fun a c hac => eL.injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hac ▸ hwf c)).2⟩
              dsimp only [b, rS, r1, r2] at hcond; simp only [dif_pos hcond]
              refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b3, Finset.mem_toList.mpr hpar,
                      List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩))))))))),
                hmk_hit0 fun j => by
                  have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r3 → Hit3 pd (wf j).1 r' hr' b3 (eL j) := by
                    intro r' hr' heq; subst heq; exact hwf j
                  exact hcast _ _ hr3_eq⟩
            · have hdir : ∀ lf : Fin 8, ∃ i : Fin q, i ∉ s2.W2 ∧ Hit3 pd i r3 hr3 b3 lf := fun lf =>
                hdir_adj2 hm1 lf (childBlk_ne_of_not_parent hpar lf)
              let wf : Fin 8 → ↥(Finset.univ \ s2.W2 : Finset (Fin q)) := fun lf =>
                ⟨(hdir lf).choose, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hdir lf).choose_spec.1⟩⟩
              have hwf : ∀ lf, Hit3 pd (wf lf).1 r3 hr3 b3 lf := fun lf => (hdir lf).choose_spec.2
              let w : Fin 8 ↪ ↥(Finset.univ \ s2.W2 : Finset (Fin q)) :=
                ⟨wf, fun a c hac => (hit3_inj_same_row (hwf a) (congrArg Subtype.val hac ▸ hwf c)).2⟩
              dsimp only [b, rS, r1, r2] at hcond; simp only [dif_pos hcond]
              refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr
                      ⟨b3, Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpar⟩),
                       List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩))))))))),
                hmk_hit0 fun j => by
                  have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r3 → Hit3 pd (wf j).1 r' hr' b3 j := by
                    intro r' hr' heq; subst heq; exact hwf j
                  exact hcast _ _ hr3_eq⟩
          · -- Branch 3 (`r2 + 1 = r1`)
            unfold extendA3Br3; dsimp only
            have hr11 : r2.val + 1 = r1.val := by have := s2.hr2_lt; omega
            have hcond : 2 ≤ r2.val ∧ (r2.val - 1 + 3 ≤ rS.val ∨ rS.val + 3 ≤ r2.val - 1) ∧ r2.val + 1 = r1.val := by omega
            by_cases hpar : b3 ∈ parentBlks s2.b2
            · let L6 := leavesAvoiding2Set ⟨s2.b2.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨s2.s1.b1.val / 8, by omega⟩
              have hL6 := leavesAvoiding2Set_spec ⟨s2.b2.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨s2.s1.b1.val / 8, by omega⟩
              let eL : Fin 6 ↪ Fin 8 := finsetEmbCast3 L6 hL6.2
              have hdir : ∀ j : Fin 6, ∃ i : ↥(Finset.univ \ excl12 : Finset (Fin q)), Hit3 pd i.1 r3 hr3 b3 (eL j) := fun j => by
                have hmem := hL6.1 (finsetEmb_mem L6 (Fin.cast hL6.2.symm j))
                have hne1 : eL j ≠ ⟨s2.s1.b1.val / 8, by omega⟩ := (Finset.mem_erase.mp hmem).1
                have hne2 : eL j ≠ ⟨s2.b2.val % 8, Nat.mod_lt _ (by decide)⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
                obtain ⟨i, hnot2, hi⟩ := hdir_adj2 hm1 (eL j) fun hch => hne2 ((childBlk_eq_iff_of_parent hpar _).mp hch)
                exact ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmU =>
                  (Finset.mem_union.mp hmU).elim (hnot1_of_m2 (by omega) hne1 hi) hnot2⟩⟩, hi⟩
              let wf : Fin 6 → ↥(Finset.univ \ excl12 : Finset (Fin q)) := fun j => (hdir j).choose
              have hwf : ∀ j, Hit3 pd (wf j).1 r3 hr3 b3 (eL j) := fun j => (hdir j).choose_spec
              let w : Fin 6 ↪ ↥(Finset.univ \ excl12 : Finset (Fin q)) :=
                ⟨wf, fun a c hac => eL.injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hac ▸ hwf c)).2⟩
              dsimp only [b, rS, r1, r2] at hcond; simp only [dif_pos hcond]
              refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b3, Finset.mem_toList.mpr hpar,
                      List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩)))))))),
                hmk_hit0 fun j => by
                  have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r3 → Hit3 pd (wf j).1 r' hr' b3 (eL j) := by
                    intro r' hr' heq; subst heq; exact hwf j
                  exact hcast _ _ hr3_eq⟩
            · -- `b3 ∉ parentBlks b2`: `addRowWithW1E2` (`c = 0` if `wf ⟨b1/8⟩ ∉ s1.W1`, else `c = 1`)!
              have hdir8 : ∀ lf : Fin 8, ∃ i : Fin q, i ∉ s2.W2 ∧ Hit3 pd i r3 hr3 b3 lf := fun lf =>
                hdir_adj2 hm1 lf (childBlk_ne_of_not_parent hpar lf)
              let wf8 : Fin 8 → Fin q := fun lf => (hdir8 lf).choose
              have hwf8_not2 : ∀ lf, wf8 lf ∉ s2.W2 := fun lf => (hdir8 lf).choose_spec.1
              have hwf8_hit : ∀ lf, Hit3 pd (wf8 lf) r3 hr3 b3 lf := fun lf => (hdir8 lf).choose_spec.2
              let lfBad : Fin 8 := ⟨s2.s1.b1.val / 8, by omega⟩
              by_cases hhit1 : wf8 lfBad ∈ s2.s1.W1
              · -- `c = 1`: `i0 = wf8 lfBad ∈ s1.W1`, `7` witnesses on `leavesAvoiding1 lfBad`!
                let i0 : Fin q := wf8 lfBad
                let eL := leavesAvoiding1 lfBad
                let wfn : Fin 7 → ↥(Finset.univ \ excl12 : Finset (Fin q)) := fun j =>
                  ⟨wf8 (eL j), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmU =>
                    (Finset.mem_union.mp hmU).elim (hnot1_of_m2 (by omega) (leavesAvoiding1_ne _ j) (hwf8_hit (eL j))) (hwf8_not2 (eL j))⟩⟩
                let w : Fin 7 ↪ ↥(Finset.univ \ excl12 : Finset (Fin q)) :=
                  ⟨wfn, fun a c hac => eL.injective (hit3_inj_same_row (hwf8_hit (eL a)) ((show wf8 (eL a) = wf8 (eL c) from congrArg Subtype.val hac) ▸ hwf8_hit (eL c))).2⟩
                dsimp only [b, rS, r1, r2] at hcond; simp only [dif_pos hcond]
                unfold addRowWithW1E2
                dsimp only
                refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr
                        ⟨b3, Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpar⟩),
                          List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨i0, Finset.mem_toList.mpr hhit1⟩, List.mem_attach _ _,
                            List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩)⟩)))))))), ?_⟩
                constructor
                · dsimp [mkWE3]; refine (BarSpec.hit_append _ _ _ _ _).mpr ?_
                  refine ⟨hs2_hit.1, fun j => ?_⟩
                  have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r3 → Hit3 pd (wf8 (eL j)) r' hr' b3 (eL j) := by
                    intro r' hr' heq; subst heq; exact hwf8_hit (eL j)
                  exact hcast ⟨r2.val - 1, by have := r2.isLt; unfold R_MID at *; omega⟩ (by dsimp; omega) hr3_eq
                · rintro ⟨c, hc⟩
                  dsimp [mkWE3] at hc ⊢
                  have hnotE : c ∉ s2.we.E := by rw [hE0]; exact Finset.notMem_empty _
                  rw [dif_neg hnotE]
                  have hmem1 := (Finset.mem_union.mp hc).resolve_left hnotE
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1
                  have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r3 → Hit3 pd i0 r' hr' b3 lfBad := by
                    intro r' hr' heq; subst heq; exact hwf8_hit lfBad
                  have hh0 := hcast ⟨r2.val - 1, by have := r2.isLt; unfold R_MID at *; omega⟩ (by dsimp; omega) hr3_eq
                  rcases hmem1 with rfl | rfl
                  · simp only [↓reduceIte]; exact hh0.1
                  · have hne : (⟨r2.val - 1, by have := r2.isLt; unfold R_MID at *; omega⟩ : Fin 17) ≠
                        ⟨r2.val - 1 - 1, by have := r2.isLt; unfold R_MID at *; omega⟩ := fun h => by
                      have := congrArg Fin.val h; dsimp at this; omega
                    rw [if_neg hne]; exact hh0.2.1
              · -- `c = 0`: ALL 8 witnesses avoid `excl12`!
                let wfn : Fin 8 → ↥(Finset.univ \ excl12 : Finset (Fin q)) := fun lf =>
                  ⟨wf8 lf, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmU =>
                    (Finset.mem_union.mp hmU).elim (fun hm1 => by
                      by_cases he : lf = lfBad
                      · exact hhit1 (he ▸ hm1)
                      · exact hnot1_of_m2 (by omega) he (hwf8_hit lf) hm1) (hwf8_not2 lf)⟩⟩
                let w : Fin 8 ↪ ↥(Finset.univ \ excl12 : Finset (Fin q)) :=
                  ⟨wfn, fun a c hac => (hit3_inj_same_row (hwf8_hit a) ((show wf8 a = wf8 c from congrArg Subtype.val hac) ▸ hwf8_hit c)).2⟩
                dsimp only [b, rS, r1, r2] at hcond; simp only [dif_pos hcond]
                unfold addRowWithW1E2
                dsimp only
                refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr
                        ⟨b3, Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpar⟩),
                          List.mem_append_left _ (List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩)⟩)))))))),
                  hmk_hit0 fun j => by
                    have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r3 → Hit3 pd (wf8 j) r' hr' b3 j := by
                      intro r' hr' heq; subst heq; exact hwf8_hit j
                    exact hcast _ _ hr3_eq⟩
        · -- Branch 4 (`far_rS ∧ r3 + 2 = r2`)
          unfold extendA3Br4; dsimp only
          have hcond : 3 ≤ r2.val ∧ (r2.val - 2 + 3 ≤ rS.val ∨ rS.val + 3 ≤ r2.val - 2) := by omega
          have hr3_eq : (⟨r2.val - 2, by have := r2.isLt; unfold R_MID at *; omega⟩ : Fin R_MID) = r3 := Fin.ext (by dsimp; omega)
          let eL := leavesAvoiding1 ⟨s2.b2.val / 8, by omega⟩
          have hdir0 := hdir_free (by omega) (by have := s2.hr2_lt; omega) (by omega)
          let wf : Fin 7 → ↥(Finset.univ \ s2.W2 : Finset (Fin q)) := fun j =>
            ⟨(hdir0 (eL j)).choose, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot2_of_m2 hm2 (leavesAvoiding1_ne _ j) (hdir0 (eL j)).choose_spec⟩⟩
          have hwf : ∀ j, Hit3 pd (wf j).1 r3 hr3 b3 (eL j) := fun j => (hdir0 (eL j)).choose_spec
          let w : Fin 7 ↪ ↥(Finset.univ \ s2.W2 : Finset (Fin q)) :=
            ⟨wf, fun a c hac => eL.injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hac ▸ hwf c)).2⟩
          dsimp only [b, rS, r1, r2] at hcond; simp only [dif_pos hcond]
          refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b3, (by simp only [Finset.mem_toList, Finset.mem_univ]),
                List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩)))))),
            hmk_hit0 fun j => by
              have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r3 → Hit3 pd (wf j).1 r' hr' b3 (eL j) := by
                intro r' hr' heq; subst heq; exact hwf j
              exact hcast _ _ hr3_eq⟩
    · -- `near_rS`: Branches 5, 6, 7, 8, 9!
      have hnearS : r3.val + 2 = rS.val ∨ r3.val + 1 = rS.val ∨ rS.val + 2 = r3.val := by
        have hne : r3.val ≠ rS.val := fun h => hr3_ne (Fin.ext h); omega
      by_cases hfar2 : r3.val + 3 ≤ r2.val
      · -- Branch 5
        unfold extendA3Br5; dsimp only
        obtain ⟨L6, hL6M, hL6dir⟩ := hnear_L6 hnearS hfar2
        have hL6c : L6.card = 6 := (Finset.mem_powersetCard.mp hL6M).2
        let eL : Fin 6 ↪ Fin 8 := finsetEmbCast3 L6 hL6c
        let wf : Fin 6 → ↥(Finset.univ \ b.Wstar : Finset (Fin q)) := fun j => (hL6dir (eL j) (finsetEmb_mem L6 (Fin.cast hL6c.symm j))).choose
        have hwf : ∀ j, Hit3 pd (wf j).1 r3 hr3 b3 (eL j) := fun j => (hL6dir (eL j) (finsetEmb_mem L6 (Fin.cast hL6c.symm j))).choose_spec
        let w : Fin 6 ↪ ↥(Finset.univ \ b.Wstar : Finset (Fin q)) :=
          ⟨wf, fun a c hac => eL.injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hac ▸ hwf c)).2⟩
        have hr3M : r3 ∈ (rowsPos.filter fun r : Fin R_MID =>
            (r.val + 2 = rS.val ∨ r.val + 1 = rS.val ∨ rS.val + 2 = r.val) ∧ r.val + 3 ≤ r2.val).toList :=
          Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hr3_pos, hnearS, hfar2⟩)
        refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨r3, hr3M⟩, List.mem_attach _ _,
            List.mem_flatMap.mpr ⟨b3, (by simp only [Finset.mem_toList, Finset.mem_univ]),
              List.mem_flatMap.mpr ⟨⟨L6, Finset.mem_toList.mpr hL6M⟩, List.mem_attach _ _,
                List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩⟩))))), hmk_hit0 hwf⟩
      · have hr2_ne : r2.val ≠ rS.val := fun h => s2.hr2_ne (Fin.ext h)
        have hr2_ne1 : r2.val ≠ rS.val + 1 := s2.hr2_ne1
        rcases hnearS with hm2 | hm1 | hp2
        · -- Branch 6: `r3 = rS - 2 ∧ r2 = rS - 1`
          unfold extendA3Br6; dsimp only
          have hcond : 3 ≤ rS.val ∧ r2.val + 1 = rS.val := by omega
          have hr3_eq : (⟨rS.val - 2, by have := rS.isLt; unfold R_MID at *; omega⟩ : Fin R_MID) = r3 := Fin.ext (by dsimp; omega)
          let bad2 : Finset (Fin 8) := Finset.univ.filter fun lf => childBlk b3 lf = s2.b2
          have hbad2 : bad2.card ≤ 1 := by
            calc bad2.card = (bad2.image (childBlk b3)).card := (Finset.card_image_of_injective _ (fun x y h => by
                  have := congrArg Fin.val h; dsimp [childBlk] at this; exact Fin.ext (by omega))).symm
              _ ≤ ({s2.b2} : Finset (Fin 64)).card := Finset.card_le_card fun x hx => by
                  obtain ⟨lf, hlf, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hlf).2
              _ = 1 := Finset.card_singleton _
          let badS : Finset (Fin 8) := b.bStar.image fun b0 => ⟨b0.val / 8, by omega⟩
          have hbadS : badS.card ≤ 2 := Finset.card_image_le.trans (le_of_eq b.hbStar)
          have hgood : 5 ≤ (Finset.univ \ (bad2 ∪ badS)).card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
            have := Finset.card_union_le bad2 badS; omega
          obtain ⟨L5, hL5sub, hL5c⟩ := Finset.exists_subset_card_eq hgood
          have hL5M : L5 ∈ Finset.powersetCard 5 (Finset.univ : Finset (Fin 8)) :=
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hL5c⟩
          let eL : Fin 5 ↪ Fin 8 := finsetEmbCast3 L5 hL5c
          have hdir : ∀ j : Fin 5, ∃ i : ↥(Finset.univ \ exclS2 : Finset (Fin q)), Hit3 pd i.1 r3 hr3 b3 (eL j) := fun j => by
            have hnotu := (Finset.mem_sdiff.mp (hL5sub (finsetEmb_mem L5 (Fin.cast hL5c.symm j)))).2
            have hnc : childBlk b3 (eL j) ≠ s2.b2 := fun h => hnotu (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
            have hns : eL j ∉ badS := fun h => hnotu (Finset.mem_union_right _ h)
            obtain ⟨i, hnot2, hi⟩ := hdir_adj2 (by omega) (eL j) hnc
            refine ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmU => ?_⟩⟩, hi⟩
            rcases Finset.mem_union.mp hmU with hmS | hm2'
            · obtain ⟨b0, hb0, lf0, h0⟩ := hWstar_hit i hmS
              have hidx : (⟨r3.val + 1, by have := r3.isLt; unfold R_MID at *; omega⟩ : Fin 17) =
                  ⟨rS.val - 1, by have := rS.isLt; unfold R_MID at *; omega⟩ := Fin.ext (by dsimp; omega)
              exact hns (Finset.mem_image.mpr ⟨b0, hb0, ((hi.2.2).symm.trans ((congrArg (pd i) hidx).trans h0.1)).symm⟩)
            · exact hnot2 hm2'
          let wf : Fin 5 → ↥(Finset.univ \ exclS2 : Finset (Fin q)) := fun j => (hdir j).choose
          have hwf : ∀ j, Hit3 pd (wf j).1 r3 hr3 b3 (eL j) := fun j => (hdir j).choose_spec
          let w : Fin 5 ↪ ↥(Finset.univ \ exclS2 : Finset (Fin q)) :=
            ⟨wf, fun a c hac => eL.injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hac ▸ hwf c)).2⟩
          dsimp only [b, rS, r1, r2] at hcond; simp only [dif_pos hcond]
          refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b3, (by simp only [Finset.mem_toList, Finset.mem_univ]),
                List.mem_flatMap.mpr ⟨⟨L5, Finset.mem_toList.mpr hL5M⟩, List.mem_attach _ _,
                  List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩)))),
            hmk_hit0 fun j => by
              have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r3 → Hit3 pd (wf j).1 r' hr' b3 (eL j) := by
                intro r' hr' heq; subst heq; exact hwf j
              exact hcast _ _ hr3_eq⟩
        · omega
        · -- `r3 = rS + 2`: `r2 = rS + 3` (Branches 7, 8) or `r2 = rS + 4` (Branch 9)!
          have hr3_eq : (⟨rS.val + 2, by have := r2.isLt; unfold R_MID at *; omega⟩ : Fin R_MID) = r3 := Fin.ext (by dsimp; omega)
          let r3' : Fin R_MID := ⟨rS.val + 2, by have := r2.isLt; unfold R_MID at *; omega⟩
          rcases (show r2.val = rS.val + 3 ∨ r2.val = rS.val + 4 by omega) with h23 | h24
          · by_cases h14 : r1.val = rS.val + 4
            · -- Branch 7 (`r2 = rS + 3 ∧ r1 = rS + 4`)
              unfold extendA3Br7; dsimp only
              have hcond : r2.val = rS.val + 3 ∧ r1.val = rS.val + 4 := ⟨h23, h14⟩
              by_cases hpar : b3 ∈ parentBlks s2.b2
              · let L6 := leavesAvoiding2Set ⟨s2.b2.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨s2.s1.b1.val / 8, by omega⟩
                have hL6 := leavesAvoiding2Set_spec ⟨s2.b2.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨s2.s1.b1.val / 8, by omega⟩
                have hdir : ∀ lf ∈ L6, ∃ i : Fin q, (i ∈ exclAll → i ∈ b.starHitsLeaf ⟨b3.val / 8, by omega⟩ \ excl12) ∧
                    Hit3 pd i r3' (by dsimp [r3']; omega) b3 lf := fun lf hlf => by
                  have hmem := hL6.1 hlf
                  have hne1 : lf ≠ ⟨s2.s1.b1.val / 8, by omega⟩ := (Finset.mem_erase.mp hmem).1
                  have hne2 : lf ≠ ⟨s2.b2.val % 8, Nat.mod_lt _ (by decide)⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
                  obtain ⟨i, hnot2, hi⟩ := hdir_adj2 (by omega) lf fun hch => hne2 ((childBlk_eq_iff_of_parent hpar _).mp hch)
                  have hnot1 : i ∉ s2.s1.W1 := hnot1_of_m2 (by omega) hne1 hi
                  have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r3 → Hit3 pd i r' hr' b3 lf := by
                    intro r' hr' heq; subst heq; exact hi
                  refine ⟨i, fun hm => ?_, hcast r3' _ hr3_eq⟩
                  have hnot12 : i ∉ excl12 := fun h => (Finset.mem_union.mp h).elim hnot1 hnot2
                  have hmS : i ∈ b.Wstar := by
                    rcases Finset.mem_union.mp hm with hS1 | h2; exact (Finset.mem_union.mp hS1).resolve_right hnot1; exact absurd h2 hnot2
                  exact Finset.mem_sdiff.mpr ⟨hmem_starLeaf hp2.symm hmS hi, hnot12⟩
                dsimp only [b, rS, r1, r2] at hcond; simp only [dif_pos hcond]
                obtain ⟨we, hweM, hwe_hit⟩ := @exists_addRowWithStarE2 q 6 (by decide) pf s2 hE0 hs2_hit.1
                  r3' (by dsimp [r3']; omega) (by dsimp [r3']; omega) (fun h => by have := congrArg Fin.val h; dsimp [r3'] at this; omega)
                  b3 L6 hL6.2 exclAll (b.starHitsLeaf ⟨b3.val / 8, by omega⟩ \ excl12)
                  (Finset.sdiff_subset.trans ((b.starHitsLeaf_sub _).trans (Finset.subset_union_left.trans Finset.subset_union_left)))
                  (hcrossA3_All s2 r3')
                  (fun i hi a => by
                    have hnot12 := (Finset.mem_sdiff.mp hi).2
                    rcases s2.hrow_mem a with ⟨hrS, _⟩ | ⟨hr1, _⟩ | ⟨hr2, _⟩
                    · constructor <;> (intro hm; simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨ek, _⟩ | ⟨ek, _⟩ | ⟨ek, _⟩ <;> (have hv := Fin.mk.inj ek; dsimp [r3'] at hv; rw [hrS, ← _hrS_v] at hv; omega))
                    · constructor <;> (intro hm; simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨_, ei⟩ | ⟨_, ei⟩ | ⟨_, ei⟩ <;> exact hnot12 (Finset.mem_union_left _ (ei ▸ s2.hW1_bars a hr1)))
                    · constructor <;> (intro hm; simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨_, ei⟩ | ⟨_, ei⟩ | ⟨_, ei⟩ <;> exact hnot12 (Finset.mem_union_right _ (ei ▸ s2.hW2_bars a hr2))))
                  ((Finset.card_le_card Finset.sdiff_subset).trans (b.card_starHitsLeaf_le_two _)) hdir
                exact ⟨we, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
                  (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b3, Finset.mem_toList.mpr hpar, hweM⟩)))), hwe_hit⟩
              · let L7 : Finset (Fin 8) := Finset.univ.erase ⟨s2.s1.b1.val / 8, by omega⟩
                have hdir : ∀ lf ∈ L7, ∃ i : Fin q, (i ∈ exclAll → i ∈ b.starHitsLeaf ⟨b3.val / 8, by omega⟩ \ excl12) ∧
                    Hit3 pd i r3' (by dsimp [r3']; omega) b3 lf := fun lf hlf => by
                  have hne1 : lf ≠ ⟨s2.s1.b1.val / 8, by omega⟩ := (Finset.mem_erase.mp hlf).1
                  obtain ⟨i, hnot2, hi⟩ := hdir_adj2 (by omega) lf (childBlk_ne_of_not_parent hpar lf)
                  have hnot1 : i ∉ s2.s1.W1 := hnot1_of_m2 (by omega) hne1 hi
                  have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r3 → Hit3 pd i r' hr' b3 lf := by
                    intro r' hr' heq; subst heq; exact hi
                  refine ⟨i, fun hm => ?_, hcast r3' _ hr3_eq⟩
                  have hnot12 : i ∉ excl12 := fun h => (Finset.mem_union.mp h).elim hnot1 hnot2
                  have hmS : i ∈ b.Wstar := by
                    rcases Finset.mem_union.mp hm with hS1 | h2; exact (Finset.mem_union.mp hS1).resolve_right hnot1; exact absurd h2 hnot2
                  exact Finset.mem_sdiff.mpr ⟨hmem_starLeaf hp2.symm hmS hi, hnot12⟩
                dsimp only [b, rS, r1, r2] at hcond; simp only [dif_pos hcond]
                obtain ⟨we, hweM, hwe_hit⟩ := @exists_addRowWithStarE2 q 7 (by decide) pf s2 hE0 hs2_hit.1
                  r3' (by dsimp [r3']; omega) (by dsimp [r3']; omega) (fun h => by have := congrArg Fin.val h; dsimp [r3'] at this; omega)
                  b3 L7 (by simp [L7]) exclAll (b.starHitsLeaf ⟨b3.val / 8, by omega⟩ \ excl12)
                  (Finset.sdiff_subset.trans ((b.starHitsLeaf_sub _).trans (Finset.subset_union_left.trans Finset.subset_union_left)))
                  (hcrossA3_All s2 r3')
                  (fun i hi a => by
                    have hnot12 := (Finset.mem_sdiff.mp hi).2
                    rcases s2.hrow_mem a with ⟨hrS, _⟩ | ⟨hr1, _⟩ | ⟨hr2, _⟩
                    · constructor <;> (intro hm; simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨ek, _⟩ | ⟨ek, _⟩ | ⟨ek, _⟩ <;> (have hv := Fin.mk.inj ek; dsimp [r3'] at hv; rw [hrS, ← _hrS_v] at hv; omega))
                    · constructor <;> (intro hm; simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨_, ei⟩ | ⟨_, ei⟩ | ⟨_, ei⟩ <;> exact hnot12 (Finset.mem_union_left _ (ei ▸ s2.hW1_bars a hr1)))
                    · constructor <;> (intro hm; simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨_, ei⟩ | ⟨_, ei⟩ | ⟨_, ei⟩ <;> exact hnot12 (Finset.mem_union_right _ (ei ▸ s2.hW2_bars a hr2))))
                  ((Finset.card_le_card Finset.sdiff_subset).trans (b.card_starHitsLeaf_le_two _)) hdir
                exact ⟨we, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
                  (List.mem_append_left _ (List.mem_flatMap.mpr
                    ⟨b3, Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpar⟩), hweM⟩)))), hwe_hit⟩
            · -- Branch 8 (`r2 = rS + 3 ∧ rS + 5 ≤ r1`)
              unfold extendA3Br8; dsimp only
              have hcond : r2.val = rS.val + 3 ∧ rS.val + 5 ≤ r1.val := ⟨h23, by have := s2.hr2_lt; omega⟩
              by_cases hpar : b3 ∈ parentBlks s2.b2
              · let L7 : Finset (Fin 8) := Finset.univ.erase ⟨s2.b2.val % 8, Nat.mod_lt _ (by decide)⟩
                have hdir : ∀ lf ∈ L7, ∃ i : Fin q, (i ∈ exclS2 → i ∈ b.starHitsLeaf ⟨b3.val / 8, by omega⟩ \ s2.W2) ∧
                    Hit3 pd i r3' (by dsimp [r3']; omega) b3 lf := fun lf hlf => by
                  have hne2 : lf ≠ ⟨s2.b2.val % 8, Nat.mod_lt _ (by decide)⟩ := (Finset.mem_erase.mp hlf).1
                  obtain ⟨i, hnot2, hi⟩ := hdir_adj2 (by omega) lf fun hch => hne2 ((childBlk_eq_iff_of_parent hpar _).mp hch)
                  have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r3 → Hit3 pd i r' hr' b3 lf := by
                    intro r' hr' heq; subst heq; exact hi
                  exact ⟨i, fun hm => Finset.mem_sdiff.mpr ⟨hmem_starLeaf hp2.symm ((Finset.mem_union.mp hm).resolve_right hnot2) hi, hnot2⟩, hcast r3' _ hr3_eq⟩
                dsimp only [b, rS, r1, r2] at hcond; simp only [dif_pos hcond]
                obtain ⟨we, hweM, hwe_hit⟩ := @exists_addRowWithStarE2 q 7 (by decide) pf s2 hE0 hs2_hit.1
                  r3' (by dsimp [r3']; omega) (by dsimp [r3']; omega) (fun h => by have := congrArg Fin.val h; dsimp [r3'] at this; omega)
                  b3 L7 (by simp [L7]) exclS2 (b.starHitsLeaf ⟨b3.val / 8, by omega⟩ \ s2.W2)
                  (Finset.sdiff_subset.trans ((b.starHitsLeaf_sub _).trans Finset.subset_union_left))
                  (hcrossA3_S2 s2 r3' (by dsimp [r3']; omega))
                  (fun i hi a => by
                    have hnot2 := (Finset.mem_sdiff.mp hi).2
                    rcases s2.hrow_mem a with ⟨hrS, _⟩ | ⟨hr1, _⟩ | ⟨hr2, _⟩
                    · constructor <;> (intro hm; simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨ek, _⟩ | ⟨ek, _⟩ | ⟨ek, _⟩ <;> (have hv := Fin.mk.inj ek; dsimp [r3'] at hv; rw [hrS, ← _hrS_v] at hv; omega))
                    · constructor <;> (intro hm; simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨ek, _⟩ | ⟨ek, _⟩ | ⟨ek, _⟩ <;> (have hv := Fin.mk.inj ek; dsimp [r3'] at hv; rw [hr1] at hv; omega))
                    · constructor <;> (intro hm; simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨_, ei⟩ | ⟨_, ei⟩ | ⟨_, ei⟩ <;> exact hnot2 (ei ▸ s2.hW2_bars a hr2)))
                  ((Finset.card_le_card Finset.sdiff_subset).trans (b.card_starHitsLeaf_le_two _)) hdir
                exact ⟨we, List.mem_append_left _ (List.mem_append_right _
                  (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b3, Finset.mem_toList.mpr hpar, hweM⟩))), hwe_hit⟩
              · -- `b3 ∉ parentBlks b2`: `L6` in `univ \ exclS2`
                have hdir8 : ∀ lf : Fin 8, ∃ i : Fin q, i ∉ s2.W2 ∧ Hit3 pd i r3 hr3 b3 lf := fun lf =>
                  hdir_adj2 (by omega) lf (childBlk_ne_of_not_parent hpar lf)
                let wf8 : Fin 8 → Fin q := fun lf => (hdir8 lf).choose
                have hwf8_not2 : ∀ lf, wf8 lf ∉ s2.W2 := fun lf => (hdir8 lf).choose_spec.1
                have hwf8_hit : ∀ lf, Hit3 pd (wf8 lf) r3 hr3 b3 lf := fun lf => (hdir8 lf).choose_spec.2
                have hwf8_inj : Function.Injective wf8 := fun a c hac => (hit3_inj_same_row (hwf8_hit a) (hac ▸ hwf8_hit c)).2
                let bad : Finset (Fin 8) := Finset.univ.filter fun lf => wf8 lf ∈ b.Wstar
                have hbad : bad.card ≤ 2 := by
                  calc bad.card = (bad.image wf8).card := (Finset.card_image_of_injective _ hwf8_inj).symm
                    _ ≤ (b.starHitsLeaf ⟨b3.val / 8, by omega⟩).card := Finset.card_le_card fun i hi => by
                        obtain ⟨lf, hlf, rfl⟩ := Finset.mem_image.mp hi
                        exact hmem_starLeaf hp2.symm (Finset.mem_filter.mp hlf).2 (hwf8_hit lf)
                    _ ≤ 2 := b.card_starHitsLeaf_le_two _
                have hgood : 6 ≤ (Finset.univ \ bad).card := by
                  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
                obtain ⟨L6, hL6sub, hL6c⟩ := Finset.exists_subset_card_eq hgood
                have hL6M : L6 ∈ Finset.powersetCard 6 (Finset.univ : Finset (Fin 8)) :=
                  Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hL6c⟩
                let eL : Fin 6 ↪ Fin 8 := finsetEmbCast3 L6 hL6c
                let wf : Fin 6 → ↥(Finset.univ \ exclS2 : Finset (Fin q)) := fun j =>
                  have hnotB := (Finset.mem_sdiff.mp (hL6sub (finsetEmb_mem L6 (Fin.cast hL6c.symm j)))).2
                  ⟨wf8 (eL j), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmU =>
                    (Finset.mem_union.mp hmU).elim (fun hmS => hnotB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmS⟩)) (hwf8_not2 (eL j))⟩⟩
                let w : Fin 6 ↪ ↥(Finset.univ \ exclS2 : Finset (Fin q)) :=
                  ⟨wf, fun a c hac => eL.injective (hit3_inj_same_row (hwf8_hit (eL a)) ((show wf8 (eL a) = wf8 (eL c) from congrArg Subtype.val hac) ▸ hwf8_hit (eL c))).2⟩
                dsimp only [b, rS, r1, r2] at hcond; simp only [dif_pos hcond]
                refine ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr
                    ⟨b3, Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpar⟩),
                     List.mem_flatMap.mpr ⟨⟨L6, Finset.mem_toList.mpr hL6M⟩, List.mem_attach _ _,
                       List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩))),
                  hmk_hit0 fun j => by
                    have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r3 → Hit3 pd (wf8 (eL j)) r' hr' b3 (eL j) := by
                      intro r' hr' heq; subst heq; exact hwf8_hit (eL j)
                    exact hcast _ _ hr3_eq⟩
          · -- Branch 9 (`r2 = rS + 4`)
            unfold extendA3Br9; dsimp only
            let L7 : Finset (Fin 8) := Finset.univ.erase ⟨s2.b2.val / 8, by omega⟩
            have hdir0 := hdir_free (by omega) (by have := s2.hr2_lt; omega) (by omega)
            have hdir : ∀ lf ∈ L7, ∃ i : Fin q, (i ∈ exclS2 → i ∈ b.starHitsLeaf ⟨b3.val / 8, by omega⟩ \ s2.W2) ∧
                Hit3 pd i r3' (by dsimp [r3']; omega) b3 lf := fun lf hlf => by
              obtain ⟨i, hi⟩ := hdir0 lf
              have hne2 : lf ≠ ⟨s2.b2.val / 8, by omega⟩ := (Finset.mem_erase.mp hlf).1
              have hnot2 : i ∉ s2.W2 := hnot2_of_m2 (by omega) hne2 hi
              have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r3 → Hit3 pd i r' hr' b3 lf := by
                intro r' hr' heq; subst heq; exact hi
              exact ⟨i, fun hm => Finset.mem_sdiff.mpr ⟨hmem_starLeaf hp2.symm ((Finset.mem_union.mp hm).resolve_right hnot2) hi, hnot2⟩, hcast r3' _ hr3_eq⟩
            dsimp only [b, rS, r1, r2] at h24; simp only [dif_pos h24]
            obtain ⟨we, hweM, hwe_hit⟩ := @exists_addRowWithStarE2 q 7 (by decide) pf s2 hE0 hs2_hit.1
              r3' (by dsimp [r3']; omega) (by dsimp [r3']; omega) (fun h => by have := congrArg Fin.val h; dsimp [r3'] at this; omega)
              b3 L7 (by simp [L7]) exclS2 (b.starHitsLeaf ⟨b3.val / 8, by omega⟩ \ s2.W2)
              (Finset.sdiff_subset.trans ((b.starHitsLeaf_sub _).trans Finset.subset_union_left))
              (hcrossA3_S2 s2 r3' (by have := s2.hr2_lt; dsimp [r3']; omega))
              (fun i hi a => by
                have hnot2 := (Finset.mem_sdiff.mp hi).2
                rcases s2.hrow_mem a with ⟨hrS, _⟩ | ⟨hr1, _⟩ | ⟨hr2, _⟩
                · constructor <;> (intro hm; simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨ek, _⟩ | ⟨ek, _⟩ | ⟨ek, _⟩ <;> (have hv := Fin.mk.inj ek; dsimp [r3'] at hv; rw [hrS, ← _hrS_v] at hv; omega))
                · constructor <;> (intro hm; simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨ek, _⟩ | ⟨ek, _⟩ | ⟨ek, _⟩ <;> (have hv := Fin.mk.inj ek; have := s2.hr2_lt; dsimp [r3'] at hv; rw [hr1] at hv; omega))
                · constructor <;> (intro hm; simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨_, ei⟩ | ⟨_, ei⟩ | ⟨_, ei⟩ <;> exact hnot2 (ei ▸ s2.hW2_bars a hr2)))
              ((Finset.card_le_card Finset.sdiff_subset).trans (b.card_starHitsLeaf_le_two _)) hdir
            exact ⟨we, List.mem_append_right _ (List.mem_flatMap.mpr ⟨b3, (by simp only [Finset.mem_toList, Finset.mem_univ]), hweM⟩), hwe_hit⟩

/-- Exact `E_sr2_A3` (`e ≥ 3`) bound: `≤ pSrA * fExt1A * fExt2A * fExt2A * qLf`! -/
theorem uc_sr2_a3_bound (q : Nat) (hq : q ≤ 84) :
    expectedValue (sampleList bodyDist q) (fun P => ind (E_sr2_A3 P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal ((pSrA_q q * fExt1A_q q * fExt2A_q q * fExt2A_q q * qLfRat q : ℚ) : ℝ) := by
  classical
  let listA2 : List (SR2A2 q) :=
    (baseAList q).attach.flatMap fun x => (extendA1 x.1 (baseAList_hasTop_false x.2)).flatMap extendA2
  let listA3 : List (WeightedExtra q) := listA2.flatMap extendA3
  have hB_nn : 0 ≤ pSrA_q q * fExt1A_q q * fExt2A_q q * fExt2A_q q :=
    mul_nonneg (mul_nonneg (mul_nonneg (pSrA_q_nonneg q) (fExt1A_q_nonneg q)) (fExt2A_q_nonneg q)) (fExt2A_q_nonneg q)
  refine ev_ind_cfun_le_mul_qLf_digits E_sr2_A3 (fun g => ∃ we ∈ listA3, we.hit g) hB_nn ?_ ?_
  · rintro pf ⟨⟨hall_le, rStar, hrStar_pos, h2, hle1_other, huncl_rStar⟩, hrows4⟩
    obtain ⟨b, hb_in, hb_r, hb_B, hb_hit, hb_Wstar⟩ := exists_baseA_of_row pf rStar hrStar_pos h2 huncl_rStar
    set R := closedRows (List.ofFn pf)
    have hrS_cl : rStar ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega)⟩
    set rest1 := R.erase rStar
    have hrest1_c : 3 ≤ rest1.card := by rw [Finset.card_erase_of_mem hrS_cl]; omega
    have hne1 : rest1.Nonempty := Finset.card_pos.mp (by omega)
    let r1 := rest1.max' hne1
    have hr1_m : r1 ∈ rest1 := Finset.max'_mem rest1 hne1
    set rest2 := rest1.erase r1
    have hrest2_c : 2 ≤ rest2.card := by rw [Finset.card_erase_of_mem hr1_m]; omega
    have hne2 : rest2.Nonempty := Finset.card_pos.mp (by omega)
    let r2 := rest2.max' hne2
    have hr2_m : r2 ∈ rest2 := Finset.max'_mem rest2 hne2
    set rest3 := rest2.erase r2
    have hrest3_c : 1 ≤ rest3.card := by rw [Finset.card_erase_of_mem hr2_m]; omega
    have hne3 : rest3.Nonempty := Finset.card_pos.mp (by omega)
    let r3 := rest3.max' hne3
    have hr3_m : r3 ∈ rest3 := Finset.max'_mem rest3 hne3
    have hr2_lt_r1 : r2.val < r1.val := by
      have hne := (Finset.mem_erase.mp hr2_m).1
      have hle : r2.val ≤ r1.val := Finset.le_max' rest1 r2 (Finset.mem_erase.mp hr2_m).2
      have hne' : r2.val ≠ r1.val := fun e => hne (Fin.ext e); omega
    have hr3_lt_r2 : r3.val < r2.val := by
      have hne := (Finset.mem_erase.mp hr3_m).1
      have hle : r3.val ≤ r2.val := Finset.le_max' rest2 r3 (Finset.mem_erase.mp hr3_m).2
      have hne' : r3.val ≠ r2.val := fun e => hne (Fin.ext e); omega
    have hr1_ne_rS : r1 ≠ rStar := (Finset.mem_erase.mp hr1_m).1
    have hr2_ne_rS : r2 ≠ rStar := (Finset.mem_erase.mp (Finset.mem_erase.mp hr2_m).2).1
    have hr3_ne_rS : r3 ≠ rStar := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr3_m).2).2).1
    have hcl_get : ∀ r ∈ rest1, ∃ blk : Fin 64, closedBlocksAt (List.ofFn pf) r = {blk} ∧ ClosedBlock (List.ofFn pf) r blk := fun r hr => by
      have hneS : r ≠ rStar := (Finset.mem_erase.mp hr).1
      have hne := (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).2
      have hpos := Finset.card_pos.mpr hne
      have hle := hle1_other r hneS
      obtain ⟨blk, hbeq⟩ := Finset.card_eq_one.mp (by omega : (closedBlocksAt (List.ofFn pf) r).card = 1)
      have hbm : blk ∈ closedBlocksAt (List.ofFn pf) r := by rw [hbeq]; exact Finset.mem_singleton_self blk
      exact ⟨blk, hbeq, (Finset.mem_filter.mp hbm).2⟩
    obtain ⟨b1, hb1_eq, hb1_cl⟩ := hcl_get r1 hr1_m
    obtain ⟨b2, hb2_eq, hb2_cl⟩ := hcl_get r2 (Finset.mem_erase.mp hr2_m).2
    obtain ⟨b3, hb3_eq, hb3_cl⟩ := hcl_get r3 (Finset.mem_erase.mp (Finset.mem_erase.mp hr3_m).2).2
    have hr_ne1 : ∀ r ∈ rest1, r.val ≠ rStar.val + 1 := fun r hr h => by
      have hemp := huncl_rStar (by rw [← h]; exact r.isLt)
      have hre : (⟨rStar.val + 1, by rw [← h]; exact r.isLt⟩ : Fin R_MID) = r := Fin.ext h.symm
      rw [hre] at hemp; exact Finset.Nonempty.ne_empty (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).2 hemp
    -- Maximality gives `huncl1`, `huncl2`, `huncl3` automatically!
    have huncl1 : ∀ hr1' : r1.val + 1 < R_MID, r1.val + 1 ≠ rStar.val →
        closedBlocksAt (List.ofFn pf) ⟨r1.val + 1, hr1'⟩ = ∅ := fun hr1' hneS => by
      by_contra hne0
      have hm : (⟨r1.val + 1, hr1'⟩ : Fin R_MID) ∈ rest1 :=
        Finset.mem_erase.mpr ⟨fun h => hneS (congrArg Fin.val h), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.nonempty_iff_ne_empty.mpr hne0⟩⟩
      have hle : r1.val + 1 ≤ r1.val := Finset.le_max' rest1 _ hm; omega
    have huncl2 : ∀ hr2' : r2.val + 1 < R_MID, r2.val + 1 ≠ rStar.val → r2.val + 1 ≠ r1.val →
        closedBlocksAt (List.ofFn pf) ⟨r2.val + 1, hr2'⟩ = ∅ := fun hr2' hneS hne1 => by
      by_contra hne0
      have hm : (⟨r2.val + 1, hr2'⟩ : Fin R_MID) ∈ rest2 :=
        Finset.mem_erase.mpr ⟨fun h => hne1 (congrArg Fin.val h),
          Finset.mem_erase.mpr ⟨fun h => hneS (congrArg Fin.val h), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.nonempty_iff_ne_empty.mpr hne0⟩⟩⟩
      have hle : r2.val + 1 ≤ r2.val := Finset.le_max' rest2 _ hm; omega
    have huncl3 : ∀ hr3' : r3.val + 1 < R_MID, r3.val + 1 ≠ rStar.val → r3.val + 1 ≠ r1.val → r3.val + 1 ≠ r2.val →
        closedBlocksAt (List.ofFn pf) ⟨r3.val + 1, hr3'⟩ = ∅ := fun hr3' hneS hne1 hne2 => by
      by_contra hne0
      have hm : (⟨r3.val + 1, hr3'⟩ : Fin R_MID) ∈ rest3 :=
        Finset.mem_erase.mpr ⟨fun h => hne2 (congrArg Fin.val h),
          Finset.mem_erase.mpr ⟨fun h => hne1 (congrArg Fin.val h),
            Finset.mem_erase.mpr ⟨fun h => hneS (congrArg Fin.val h), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.nonempty_iff_ne_empty.mpr hne0⟩⟩⟩⟩
      have hle : r3.val + 1 ≤ r3.val := Finset.le_max' rest3 _ hm; omega
    have hb_Wstar' : ∀ i ∈ b.Wstar, ∃ blk ∈ b.bStar, ∃ lf : Fin 8,
        Hit3 (fun u => (pathToDigits (pf u).path53).1) i b.rStar b.hrStar blk lf := fun i hi => by
      obtain ⟨blk, hblk, lf, hh⟩ := hb_Wstar i hi
      have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = rStar →
          Hit3 (fun u => (pathToDigits (pf u).path53).1) i r' hr' blk lf := by
        intro r' hr' heq; subst heq; exact hh
      exact ⟨blk, hblk, lf, hcast b.rStar b.hrStar hb_r⟩
    obtain ⟨s1, hs1_in, hs1_r1, hs1_b1, hs1_hit, hs1_W1⟩ :=
      exists_extendA1_of_row pf b hb_in hb_hit (hb_B.trans (congrArg _ hb_r.symm)) hb_Wstar'
        r1 hb1_cl.1 (hb_r.symm ▸ hr1_ne_rS) (by rw [hb_r]; exact hr_ne1 r1 hr1_m) b1 hb1_cl (by rw [hb_r]; exact huncl1)
    have hs1_base := (mem_extendA1_props hs1_in).1
    have hs1_W1' : ∀ i ∈ s1.W1, ∃ lf : Fin 8,
        Hit3 (fun u => (pathToDigits (pf u).path53).1) i s1.r1 s1.hr1 s1.b1 lf := fun i hi => by
      obtain ⟨lf, hh⟩ := hs1_W1 i hi
      have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val) (bk : Fin 64), r' = r1 → bk = b1 →
          Hit3 (fun u => (pathToDigits (pf u).path53).1) i r' hr' bk lf := by
        intro r' hr' bk e1 e2; subst e1; subst e2; exact hh
      exact ⟨lf, hcast s1.r1 s1.hr1 s1.b1 hs1_r1 hs1_b1⟩
    obtain ⟨s2, hs2_in, hs2_r2, hs2_b2, hs2_hit, hs2_W2⟩ :=
      exists_extendA2_of_row pf s1 (hs1_base.symm ▸ hb_in) (hs1_base.symm ▸ hb_hit) hs1_hit
        (hs1_base.symm ▸ hb_Wstar') hs1_W1'
        r2 hb2_cl.1 (by rw [hs1_r1]; exact hr2_lt_r1) (by rw [hs1_base, hb_r]; exact hr2_ne_rS)
        (by rw [hs1_base, hb_r]; exact hr_ne1 r2 (Finset.mem_erase.mp hr2_m).2) b2 hb2_cl
        (by rw [hs1_base, hb_r, hb_B]) (by rw [hs1_r1, hs1_b1]; exact hb1_eq)
        (by rw [hs1_base, hb_r, hs1_r1]; exact huncl2)
    have hs2_s1 := (mem_extendA2_props hs2_in).1
    have hs2_W2' : ∀ i ∈ s2.W2, ∃ lf : Fin 8,
        Hit3 (fun u => (pathToDigits (pf u).path53).1) i s2.r2 s2.hr2 s2.b2 lf := fun i hi => by
      obtain ⟨lf, hh⟩ := hs2_W2 i hi
      have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val) (bk : Fin 64), r' = r2 → bk = b2 →
          Hit3 (fun u => (pathToDigits (pf u).path53).1) i r' hr' bk lf := by
        intro r' hr' bk e1 e2; subst e1; subst e2; exact hh
      exact ⟨lf, hcast s2.r2 s2.hr2 s2.b2 hs2_r2 hs2_b2⟩
    obtain ⟨we, hwe_in, hwe_hit⟩ :=
      exists_extendA3_of_row pf s2 (by rw [SR2A2.base, hs2_s1, hs1_base]; exact hb_in)
        (by rw [SR2A2.base, hs2_s1, hs1_base]; exact hb_hit) hs2_hit
        (by rw [SR2A2.base, hs2_s1, hs1_base]; exact hb_Wstar')
        (by cases hs2_s1; exact hs1_W1') hs2_W2'
        r3 hb3_cl.1 (by rw [hs2_r2]; exact hr3_lt_r2) (by rw [SR2A2.base, hs2_s1, hs1_base, hb_r]; exact hr3_ne_rS)
        (by rw [SR2A2.base, hs2_s1, hs1_base, hb_r]; exact hr_ne1 r3 (Finset.mem_erase.mp (Finset.mem_erase.mp hr3_m).2).2)
        b3 hb3_cl (by rw [SR2A2.base, hs2_s1, hs1_base, hb_r, hb_B])
        (by rw [SR2A2.r1, hs2_s1, hs1_r1, hs1_b1]; exact hb1_eq) (by rw [hs2_r2, hs2_b2]; exact hb2_eq)
        (by rw [SR2A2.base, SR2A2.r1, hs2_s1, hs1_base, hb_r, hs1_r1, hs2_r2]; exact huncl3)
    exact ⟨we, List.mem_flatMap.mpr ⟨s2, List.mem_flatMap.mpr ⟨⟨b, hb_in⟩, List.mem_attach _ _,
      List.mem_flatMap.mpr ⟨s1, hs1_in, hs2_in⟩⟩, hwe_in⟩, hwe_hit⟩
  · refine (avgPi_exists_we_le listA3).trans ?_
    have hstep : ∀ s2 ∈ listA2, ((extendA3 s2).map WeightedExtra.wt).sum ≤ s2.wt * fExt2A_q q := fun s2 hs2 => by
      obtain ⟨⟨b, hb_in⟩, _, hs2'⟩ := List.mem_flatMap.mp hs2
      obtain ⟨s1, hs1_in, hs2_in⟩ := List.mem_flatMap.mp hs2'
      have ⟨_, hW1_le⟩ := mem_extendA1_props hs1_in
      have ⟨hs2_s1, hm1, hm2, hge6⟩ := mem_extendA2_props hs2_in
      exact sum_extendA3_wt_le hq s2 (by rw [hs2_s1]; exact hW1_le) (by dsimp [SR2A2.base]; rw [hs2_s1]; exact hm1) (by dsimp [SR2A2.base, SR2A2.r1]; rw [hs2_s1]; exact hm2) (by dsimp [SR2A2.base, SR2A2.r1]; rw [hs2_s1]; exact hge6)
    have h1 := sr2_sum_list_wt_bind listA2 extendA3 SR2A2.wt WeightedExtra.wt (fExt2A_q q) hstep
    have hA2_wt : (listA2.map SR2A2.wt).sum ≤ pSrA_q q * fExt1A_q q * fExt2A_q q := by
      have h2 := sr2_sum_list_wt_bind (baseAList q).attach
        (fun x => (extendA1 x.1 (baseAList_hasTop_false x.2)).flatMap extendA2)
        (fun x => x.1.wt) SR2A2.wt (fExt1A_q q * fExt2A_q q)
        (fun x _ => sum_extendA2_of_base_le hq x.1 (baseAList_hasTop_false x.2))
      have hmap : ((baseAList q).attach.map fun x => x.1.wt) = (baseAList q).map SR2Base.wt := by
        simp only [List.map_attach_eq_pmap, List.pmap_eq_map]
      rw [hmap] at h2
      calc (listA2.map SR2A2.wt).sum ≤ ((baseAList q).map SR2Base.wt).sum * (fExt1A_q q * fExt2A_q q) := h2
        _ ≤ pSrA_q q * (fExt1A_q q * fExt2A_q q) :=
            mul_le_mul_of_nonneg_right (sum_baseAList_wt_le hq) (mul_nonneg (fExt1A_q_nonneg q) (fExt2A_q_nonneg q))
        _ = pSrA_q q * fExt1A_q q * fExt2A_q q := by ring
    exact h1.trans (mul_le_mul_of_nonneg_right hA2_wt (fExt2A_q_nonneg q))

/-- **Complete Case-A `E_sr2` Bound (`uc_sr2_a_bound`)**: `≤ tSrA_q q`! -/
theorem uc_sr2_a_bound (q : Nat) (hq : q ≤ 84) :
    expectedValue (sampleList bodyDist q) (fun P => ind (E_sr2_A P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal ((tSrA_q q : ℚ) : ℝ) := by
  classical
  have hpart : ∀ P, E_sr2_A P → (E_sr2_A0 P ∨ E_sr2_A1 P) ∨ (E_sr2_A2 P ∨ E_sr2_A3 P) := by
    intro P hA
    rcases hA with ⟨hall, rStar, hrS, h2, hle1, huncl⟩
    have hrS_m : rStar ∈ closedRows P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega)⟩
    have hc_pos : 1 ≤ (closedRows P).card := Finset.card_pos.mpr ⟨rStar, hrS_m⟩
    have hcases : (closedRows P).card = 1 ∨ (closedRows P).card = 2 ∨ (closedRows P).card = 3 ∨ 4 ≤ (closedRows P).card := by omega
    rcases hcases with h1 | h2' | h3 | h4
    · exact Or.inl (Or.inl ⟨⟨hall, rStar, hrS, h2, hle1, huncl⟩, h1⟩)
    · exact Or.inl (Or.inr ⟨⟨hall, rStar, hrS, h2, hle1, huncl⟩, h2'⟩)
    · exact Or.inr (Or.inl ⟨⟨hall, rStar, hrS, h2, hle1, huncl⟩, h3⟩)
    · exact Or.inr (Or.inr ⟨⟨hall, rStar, hrS, h2, hle1, huncl⟩, h4⟩)
  have h0_nn : 0 ≤ pSrA_q q * wcSrA0_q q := mul_nonneg (pSrA_q_nonneg q) (wcSrA0_q_nonneg q)
  have h1_nn : 0 ≤ pSrA_q q * fExt1A_q q * wcSrA1_q q :=
    mul_nonneg (mul_nonneg (pSrA_q_nonneg q) (fExt1A_q_nonneg q)) (wcSrA1_q_nonneg q)
  have h2_nn : 0 ≤ pSrA_q q * fExt1A_q q * fExt2A_q q * wcSrA2_q q :=
    mul_nonneg (mul_nonneg (mul_nonneg (pSrA_q_nonneg q) (fExt1A_q_nonneg q)) (fExt2A_q_nonneg q)) (wcSrA2_q_nonneg q)
  have h3_nn : 0 ≤ pSrA_q q * fExt1A_q q * fExt2A_q q * fExt2A_q q * qLfRat q :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pSrA_q_nonneg q) (fExt1A_q_nonneg q)) (fExt2A_q_nonneg q)) (fExt2A_q_nonneg q)) (qLfRat_nonneg q)
  have h01 := ev_ind_or_le E_sr2_A0 E_sr2_A1 h0_nn h1_nn (uc_sr2_a0_bound q hq) (uc_sr2_a1_bound q hq)
  have h23 := ev_ind_or_le E_sr2_A2 E_sr2_A3 h2_nn h3_nn (uc_sr2_a2_bound q hq) (uc_sr2_a3_bound q hq)
  have hall := ev_ind_or_le (fun P => E_sr2_A0 P ∨ E_sr2_A1 P) (fun P => E_sr2_A2 P ∨ E_sr2_A3 P)
    (qAdd_nonneg h0_nn h1_nn) (qAdd_nonneg h2_nn h3_nn) h01 h23
  refine (ev_ind_mono_cfun hpart).trans (hall.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr ?_)))
  unfold tSrA_q; rfl

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcBridge
