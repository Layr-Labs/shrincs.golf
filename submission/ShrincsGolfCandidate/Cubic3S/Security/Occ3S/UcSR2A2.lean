import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcSR2A1

/-!
# `Cubic3S` Upward-Closure `E_sr2` Case A (`e = 2` Extra Rows, `UcSR2A2.lean`)

Defines `SR2A2`, `extendA2`, proves the exact weight bound `sum_extendA2_of_base_le`
(`≤ b.wt * (fExt1A * fExt2A)`), completeness `exists_extendA2_of_row`, and `uc_sr2_a2_bound`.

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
set_option maxHeartbeats 2500000

/-! ### 1. Exact Falling-Factorial Shift Lemma (`exactFallPow (q - 16) 5 9 ≤ 252 * exactFallPow (q - 21) 5 9`) -/

theorem fallPow5_shift16_le {q : Nat} (hq26 : 26 ≤ q) (hq : q ≤ 84) :
    exactFallPow (q - 16) 5 9 ≤ 252 * exactFallPow (q - 21) 5 9 := by
  have h1 := fallPow_div_eq_exactFallPow (q := q - 16) (k := 5) (by decide) (by omega) (by omega)
  have h2 := fallPow_div_eq_exactFallPow (q := q - 21) (k := 5) (by decide) (by omega) (by omega)
  rw [← h1, ← h2]
  have hprod : (∏ i ∈ Finset.range 5, ((q - 16 - i : Nat) : ℚ)) ≤
      252 * (∏ i ∈ Finset.range 5, ((q - 21 - i : Nat) : ℚ)) := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    have e0 : ((q - 16 - 0 : Nat) : ℚ) ≤ 2 * ((q - 21 - 0 : Nat) : ℚ) := by
      have : q - 16 ≤ 2 * (q - 21) := by omega
      exact_mod_cast this
    have e1 : ((q - 16 - 1 : Nat) : ℚ) ≤ (9 / 4 : ℚ) * ((q - 21 - 1 : Nat) : ℚ) := by
      have : 4 * (q - 16 - 1) ≤ 9 * (q - 21 - 1) := by omega
      have : (4 : ℚ) * ((q - 16 - 1 : Nat) : ℚ) ≤ 9 * ((q - 21 - 1 : Nat) : ℚ) := by exact_mod_cast this
      linarith
    have e2 : ((q - 16 - 2 : Nat) : ℚ) ≤ (8 / 3 : ℚ) * ((q - 21 - 2 : Nat) : ℚ) := by
      have : 3 * (q - 16 - 2) ≤ 8 * (q - 21 - 2) := by omega
      have : (3 : ℚ) * ((q - 16 - 2 : Nat) : ℚ) ≤ 8 * ((q - 21 - 2 : Nat) : ℚ) := by exact_mod_cast this
      linarith
    have e3 : ((q - 16 - 3 : Nat) : ℚ) ≤ (7 / 2 : ℚ) * ((q - 21 - 3 : Nat) : ℚ) := by
      have : 2 * (q - 16 - 3) ≤ 7 * (q - 21 - 3) := by omega
      have : (2 : ℚ) * ((q - 16 - 3 : Nat) : ℚ) ≤ 7 * ((q - 21 - 3 : Nat) : ℚ) := by exact_mod_cast this
      linarith
    have e4 : ((q - 16 - 4 : Nat) : ℚ) ≤ 6 * ((q - 21 - 4 : Nat) : ℚ) := by
      have : q - 16 - 4 ≤ 6 * (q - 21 - 4) := by omega
      exact_mod_cast this
    have hmul := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul e0 e1 (by positivity) (by positivity))
      e2 (by positivity) (by positivity)) e3 (by positivity) (by positivity)) e4 (by positivity) (by positivity)
    linarith
  have hpos : (0 : ℚ) ≤ ((512 : ℚ) ^ 5)⁻¹ := by positivity
  calc (∏ i ∈ Finset.range 5, ((q - 16 - i : Nat) : ℚ)) * ((512 : ℚ) ^ 5)⁻¹
      ≤ (252 * ∏ i ∈ Finset.range 5, ((q - 21 - i : Nat) : ℚ)) * ((512 : ℚ) ^ 5)⁻¹ :=
        mul_le_mul_of_nonneg_right hprod hpos
    _ = 252 * ((∏ i ∈ Finset.range 5, ((q - 21 - i : Nat) : ℚ)) * ((512 : ℚ) ^ 5)⁻¹) := by ring

theorem extra_a2_le_two_fExt2A {q : Nat} (hq : q ≤ 84) :
    ((189 / 8 : ℚ) * exactFallPow (q - 16) 5 9) ≤ 2 * fExt2A_q q := by
  by_cases hq21 : q < 21
  · have hz : exactFallPow (q - 16) 5 9 = 0 := exactFallPow_zero_of_lt 9 (by omega) (by omega)
    rw [hz, mul_zero]; exact mul_nonneg (by norm_num) (fExt2A_q_nonneg q)
  · by_cases hq26 : 26 ≤ q
    · rw [fExt2A_q_eq hq]
      have hq21' : q ≥ 21 := by omega
      simp only [hq21', ↓reduceIte]
      have hsh := fallPow5_shift16_le hq26 hq
      have hnn1 : (0 : ℚ) ≤ ((15 * 64 : Nat) : ℚ) * exactFallPow q 8 9 := by positivity [exactFallPow_nonneg q 8 9]
      have hnn2 : (0 : ℚ) ≤ (if q ≥ 16 then ((3 * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0) := by
        split_ifs; positivity [exactFallPow_nonneg (q - 16) 6 9]; norm_num
      have hnn4 : (0 : ℚ) ≤ (if q ≥ 6 then ((72 : Nat) : ℚ) * exactFallPow (q - 6) 7 9 else 0) := by
        split_ifs; positivity [exactFallPow_nonneg (q - 6) 7 9]; norm_num
      have hnn5 : (0 : ℚ) ≤ (if q ≥ 12 then ((8 : Nat) : ℚ) * exactFallPow (q - 12) 6 9 else 0) := by
        split_ifs; positivity [exactFallPow_nonneg (q - 12) 6 9]; norm_num
      have hnn3 : (0 : ℚ) ≤ exactFallPow (q - 21) 5 9 := exactFallPow_nonneg _ _ _
      have hle : (189 / 8 : ℚ) * exactFallPow (q - 16) 5 9 ≤ 2 * (((3 * 64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9) := by
        push_cast; nlinarith
      have hsum : ((3 * 64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 ≤
          ((15 * 64 : Nat) : ℚ) * exactFallPow q 8 9 + (if q ≥ 16 then ((3 * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0) +
          ((3 * 64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 +
          ((if q ≥ 6 then ((72 : Nat) : ℚ) * exactFallPow (q - 6) 7 9 else 0) + (if q ≥ 12 then ((8 : Nat) : ℚ) * exactFallPow (q - 12) 6 9 else 0)) :=
        le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (add_nonneg hnn1 hnn2) le_rfl) (add_nonneg hnn4 hnn5)
      exact hle.trans (mul_le_mul_of_nonneg_left hsum (by norm_num))
    · rw [fExt2A_q_eq hq]
      have hq_lo : 21 ≤ q := by omega
      have hq_hi : q ≤ 25 := by omega
      interval_cases q <;> norm_num [exactFallPow, Finset.prod_range_succ]

theorem extra_a2_r12_le_five_fExt2A {q : Nat} (hq : q ≤ 84) :
    ((168 : ℚ) * exactFallPow (q - 16) 5 9) ≤ 5 * fExt2A_q q := by
  by_cases hq21 : q < 21
  · have hz : exactFallPow (q - 16) 5 9 = 0 := exactFallPow_zero_of_lt 9 (by omega) (by omega)
    rw [hz, mul_zero]; exact mul_nonneg (by norm_num) (fExt2A_q_nonneg q)
  · by_cases hq26 : 26 ≤ q
    · rw [fExt2A_q_eq hq]
      have hq21' : q ≥ 21 := by omega
      simp only [hq21', ↓reduceIte]
      have hsh := fallPow5_shift16_le hq26 hq
      have hnn1 : (0 : ℚ) ≤ ((15 * 64 : Nat) : ℚ) * exactFallPow q 8 9 := by positivity [exactFallPow_nonneg q 8 9]
      have hnn2 : (0 : ℚ) ≤ (if q ≥ 16 then ((3 * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0) := by
        split_ifs; positivity [exactFallPow_nonneg (q - 16) 6 9]; norm_num
      have hnn4 : (0 : ℚ) ≤ (if q ≥ 6 then ((72 : Nat) : ℚ) * exactFallPow (q - 6) 7 9 else 0) := by
        split_ifs; positivity [exactFallPow_nonneg (q - 6) 7 9]; norm_num
      have hnn5 : (0 : ℚ) ≤ (if q ≥ 12 then ((8 : Nat) : ℚ) * exactFallPow (q - 12) 6 9 else 0) := by
        split_ifs; positivity [exactFallPow_nonneg (q - 12) 6 9]; norm_num
      have hnn3 : (0 : ℚ) ≤ exactFallPow (q - 21) 5 9 := exactFallPow_nonneg _ _ _
      have hle : (168 : ℚ) * exactFallPow (q - 16) 5 9 ≤ 5 * (((3 * 64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9) := by
        push_cast; nlinarith
      linarith
    · rw [fExt2A_q_eq hq]
      have hq_lo : 21 ≤ q := by omega
      have hq_hi : q ≤ 25 := by omega
      interval_cases q <;> norm_num [exactFallPow, Finset.prod_range_succ]

/-! ### 2. `SR2A2` Structure & Helper for `r2 = rStar + 2` 1-Cell `E` Branching -/

structure SR2A2 (q : Nat) where
  s1 : SR2A1 q
  r2 : Fin R_MID
  hr2 : 1 ≤ r2.val
  hr2_lt : r2.val < s1.r1.val
  hr2_ne : r2 ≠ s1.base.rStar
  hr2_ne1 : r2.val ≠ s1.base.rStar.val + 1
  b2 : Fin 64
  W2 : Finset (Fin q)
  hW2_ge : 5 ≤ W2.card
  hW2_ge6 : s1.base.rStar.val + 3 ≤ r2.val ∨ r2.val + 3 ≤ s1.base.rStar.val → 6 ≤ W2.card
  hW2_disj_W1 : r2.val + 1 = s1.r1.val ∨ r2.val + 2 = s1.r1.val → Disjoint W2 s1.W1
  we : WeightedExtra q
  hrow_mem : ∀ a : Fin we.m,
    (we.bs.r a = s1.base.rStar ∧ we.bs.blk a ∈ s1.base.bStar) ∨
    (we.bs.r a = s1.r1 ∧ we.bs.blk a = s1.b1) ∨
    (we.bs.r a = r2 ∧ we.bs.blk a = b2)
  hWstar_bars : ∀ a : Fin we.m, we.bs.r a = s1.base.rStar → we.bs.wi a ∈ s1.base.Wstar
  hW1_bars : ∀ a : Fin we.m, we.bs.r a = s1.r1 → we.bs.wi a ∈ s1.W1
  hW2_bars : ∀ a : Fin we.m, we.bs.r a = r2 → we.bs.wi a ∈ W2
  hE_loc : ∀ c ∈ we.E, s1.base.rStar.val ≤ 11 ∧ r2.val = s1.base.rStar.val + 2 ∧ c.1.val = r2.val ∧ c.2 ∈ s1.base.Wstar ∧
    (s1.r1.val = s1.base.rStar.val + 3 ∨ s1.r1.val = s1.base.rStar.val + 4)

abbrev SR2A2.base {q : Nat} (s : SR2A2 q) : SR2Base q := s.s1.base
abbrev SR2A2.r1 {q : Nat} (s : SR2A2 q) : Fin R_MID := s.s1.r1
def SR2A2.wt {q : Nat} (s : SR2A2 q) : ℚ := s.we.wt

theorem SR2A2.wt_nonneg {q : Nat} (s : SR2A2 q) : 0 ≤ s.wt := s.we.wt_nonneg

/-- Helper: attach a single new row `(r2, b2)` with `dm` leaves `eL : Fin dm ↪ Fin 8` and witness
    `w2 : Fin dm ↪ Fin q` and optional 1-cell `E = T.image (r2, ·)` (`T ⊆ s1.base.Wstar`, `Disjoint T (image w2)`)
    to `s1 : SR2A1 q` to form an `SR2A2 q`! -/
private def pairBlkEmb {dm : Nat} (b2 : Fin 64) (eL : Fin dm ↪ Fin 8) : Fin dm ↪ Fin 64 × Fin 8 :=
  ⟨fun j => (b2, eL j), fun _ _ h => eL.injective (Prod.mk.inj h).2⟩

def mkSR2A2 {q dm : Nat} (s1 : SR2A1 q)
    (r2 : Fin R_MID) (hr2 : 1 ≤ r2.val) (hr2_lt : r2.val < s1.r1.val)
    (hr2_ne : r2 ≠ s1.base.rStar) (hr2_ne1 : r2.val ≠ s1.base.rStar.val + 1)
    (b2 : Fin 64) (eL : Fin dm ↪ Fin 8) (w2 : Fin dm ↪ Fin q)
    (hdm5 : 5 ≤ dm) (hdm6 : s1.base.rStar.val + 3 ≤ r2.val ∨ r2.val + 3 ≤ s1.base.rStar.val → 6 ≤ dm)
    (hW2_disj : r2.val + 1 = s1.r1.val ∨ r2.val + 2 = s1.r1.val → ∀ j : Fin dm, w2 j ∉ s1.W1)
    (hcross : ∀ (a : Fin s1.mTot) (j : Fin dm),
      s1.bs.wi a ≠ w2 j ∨ (s1.bs.r a).val + 3 ≤ r2.val ∨ r2.val + 3 ≤ (s1.bs.r a).val)
    (T : Finset (Fin q))
    (hT_loc : ∀ i ∈ T, s1.base.rStar.val ≤ 11 ∧ r2.val = s1.base.rStar.val + 2 ∧ i ∈ s1.base.Wstar ∧
      (s1.r1.val = s1.base.rStar.val + 3 ∨ s1.r1.val = s1.base.rStar.val + 4))
    (hT_disj_s1 : ∀ i ∈ T, ∀ a : Fin s1.mTot, (⟨r2.val, by have := r2.isLt; unfold R_MID at *; omega⟩, i) ∉
      hit3Bar (s1.bs.r a) (s1.bs.hr a) (s1.bs.wi a))
    (hT_disj_w2 : ∀ i ∈ T, ∀ j : Fin dm, i ≠ w2 j) : SR2A2 q :=
  let eL' : Fin dm ↪ Fin 64 × Fin 8 := pairBlkEmb b2 eL
  let bNew := BarSpec.singleRow r2 hr2 eL' w2
  let bs := s1.bs.append bNew hcross (fun a _ hreq _ => by
    have hv := congrArg Fin.val hreq; dsimp [bNew, BarSpec.singleRow] at hv
    rcases s1.hrow_mem a with ⟨hrS, _⟩ | ⟨hr1, _⟩
    · rw [hrS] at hv; exact absurd (Fin.ext hv.symm) hr2_ne
    · rw [hr1] at hv; omega)
  let r2_17 : Fin 17 := ⟨r2.val, by have := r2.isLt; unfold R_MID at *; omega⟩
  let E : Finset (Fin 17 × Fin q) := T.image fun i => (r2_17, i)
  let vals : E → Fin 8 := fun _ => ⟨b2.val % 8, Nat.mod_lt _ (by decide)⟩
  have hE_disj : Disjoint E (Finset.univ.biUnion fun a : Fin (s1.mTot + dm) => hit3Bar (bs.r a) (bs.hr a) (bs.wi a)) := by
    refine Finset.disjoint_left.mpr fun c hc hbi => ?_
    obtain ⟨i, hiT, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨a, _, hab⟩ := Finset.mem_biUnion.mp hbi
    revert hab
    refine Fin.addCases (fun a1 hab => ?_) (fun a2 hab => ?_) a
    · simp only [bs, BarSpec.append, Fin.append_left] at hab
      exact hT_disj_s1 i hiT a1 hab
    · simp only [bs, bNew, BarSpec.append, BarSpec.singleRow, Fin.append_right, hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hab
      rcases hab with ⟨_, ei⟩ | ⟨_, ei⟩ | ⟨_, ei⟩ <;> exact hT_disj_w2 i hiT a2 ei
  { s1 := s1, r2 := r2, hr2 := hr2, hr2_lt := hr2_lt, hr2_ne := hr2_ne, hr2_ne1 := hr2_ne1
    b2 := b2, W2 := Finset.univ.image w2
    hW2_ge := by rw [Finset.card_image_of_injective _ w2.injective, Finset.card_univ, Fintype.card_fin]; exact hdm5
    hW2_ge6 := fun h => by rw [Finset.card_image_of_injective _ w2.injective, Finset.card_univ, Fintype.card_fin]; exact hdm6 h
    hW2_disj_W1 := fun h => Finset.disjoint_left.mpr fun i hi hi1 => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact hW2_disj h j hi1
    we := { m := s1.mTot + dm, bs := bs, E := E, vals := vals, hE_disj := hE_disj }
    hrow_mem := Fin.addCases
      (fun a1 => by
        simp only [bs, BarSpec.append, Fin.append_left]
        rcases s1.hrow_mem a1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h))
      (fun a2 => Or.inr (Or.inr (by simp only [bs, bNew, BarSpec.append, BarSpec.singleRow, Fin.append_right]; exact ⟨trivial, rfl⟩)))
    hWstar_bars := Fin.addCases
      (fun a1 hra => by simp only [bs, BarSpec.append, Fin.append_left] at hra ⊢; exact s1.hWstar_bars a1 hra)
      (fun a2 hra => by simp only [bs, bNew, BarSpec.append, BarSpec.singleRow, Fin.append_right] at hra; exact absurd hra hr2_ne)
    hW1_bars := Fin.addCases
      (fun a1 hra => by simp only [bs, BarSpec.append, Fin.append_left] at hra ⊢; exact s1.hW1_bars a1 hra)
      (fun a2 hra => by simp only [bs, bNew, BarSpec.append, BarSpec.singleRow, Fin.append_right] at hra; have hv := congrArg Fin.val hra; omega)
    hW2_bars := Fin.addCases
      (fun a1 hra => by
        simp only [bs, BarSpec.append, Fin.append_left] at hra
        rcases s1.hrow_mem a1 with ⟨hrS, _⟩ | ⟨hr1, _⟩
        · exact absurd (hra.symm.trans hrS) hr2_ne
        · have hv := congrArg Fin.val (hra.symm.trans hr1); omega)
      (fun a2 _ => by
        simp only [bs, bNew, BarSpec.append, BarSpec.singleRow, Fin.append_right]
        exact Finset.mem_image.mpr ⟨a2, Finset.mem_univ _, rfl⟩)
    hE_loc := fun c hc => by
      obtain ⟨i, hiT, rfl⟩ := Finset.mem_image.mp hc
      have ⟨h1, h2, h3, h4⟩ := hT_loc i hiT
      exact ⟨h1, h2, rfl, h3, h4⟩ }

private theorem mkSR2A2_wt {q dm : Nat} (s1 : SR2A1 q)
    (r2 hr2 hr2_lt hr2_ne hr2_ne1 b2 eL w2 hdm5 hdm6 hW2_disj hcross T hT_loc hT_disj_s1 hT_disj_w2) :
    (@mkSR2A2 q dm s1 r2 hr2 hr2_lt hr2_ne hr2_ne1 b2 eL w2 hdm5 hdm6 hW2_disj hcross T hT_loc hT_disj_s1 hT_disj_w2).wt =
      s1.wt * (((512 : ℚ) ^ dm)⁻¹ * ((8 : ℚ) ^ T.card)⁻¹) := by
  have hcardE : (T.image fun i : Fin q => ((⟨r2.val, by have := r2.isLt; unfold R_MID at *; omega⟩ : Fin 17), i)).card = T.card :=
    Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
  unfold mkSR2A2 SR2A2.wt WeightedExtra.wt SR2A1.wt
  dsimp only
  rw [hcardE, pow_add, mul_inv]; ring

private noncomputable def finsetEmbCast {α : Type} (S : Finset α) {k : Nat} (h : S.card = k) : Fin k ↪ α :=
  ⟨fun j => (finsetEmb S) (Fin.cast h.symm j), fun _ _ e => Fin.cast_injective _ ((finsetEmb S).injective e)⟩

/-- Reusable 1-cell-`E` extension at `r2 = rStar + 2` (`rStar ≤ 11`) for a 7-leaf set `L7` and
    collision set `Shit ⊆ b.Wstar` (`Shit.card ≤ 2`), splitting on `c ∈ {0, 1, 2}` hits in `Shit`! -/
noncomputable def addRowWithStarE {q : Nat} (s1 : SR2A1 q)
    (r2 : Fin R_MID) (hr2 : 1 ≤ r2.val) (hr2_lt : r2.val < s1.r1.val)
    (hr2_ne : r2 ≠ s1.base.rStar) (hr2_ne1 : r2.val ≠ s1.base.rStar.val + 1)
    (hrS11 : s1.base.rStar.val ≤ 11) (hr2_eq : r2.val = s1.base.rStar.val + 2)
    (hr1_cases : s1.r1.val = s1.base.rStar.val + 3 ∨ s1.r1.val = s1.base.rStar.val + 4)
    (b2 : Fin 64) (L7 : Finset (Fin 8)) (hL7 : L7.card = 7)
    (Shit : Finset (Fin q)) (hShit_sub : Shit ⊆ s1.base.Wstar)
    (hShit_disj : ∀ i ∈ Shit, ∀ a : Fin s1.mTot, (⟨r2.val, by have := r2.isLt; unfold R_MID at *; omega⟩, i) ∉
      hit3Bar (s1.bs.r a) (s1.bs.hr a) (s1.bs.wi a)) : List (SR2A2 q) :=
  let excl : Finset (Fin q) := s1.base.Wstar ∪ s1.W1
  have hcross_excl : ∀ {dm : Nat} (w : Fin dm ↪ ↥(Finset.univ \ excl : Finset (Fin q))) (a : Fin s1.mTot) (j : Fin dm),
      s1.bs.wi a ≠ (w.trans (Function.Embedding.subtype _)) j ∨ (s1.bs.r a).val + 3 ≤ r2.val ∨ r2.val + 3 ≤ (s1.bs.r a).val := fun {dm} w a j => by
    left; have hn : (w j).1 ∉ excl := (Finset.mem_sdiff.mp (w j).2).2
    intro heq; simp only [Function.Embedding.trans_apply, Function.Embedding.subtype_apply] at heq
    rcases s1.hrow_mem a with ⟨hrS, _⟩ | ⟨hr1, _⟩
    · exact hn (Finset.mem_union_left _ (heq ▸ s1.hWstar_bars a hrS))
    · exact hn (Finset.mem_union_right _ (heq ▸ s1.hW1_bars a hr1))
  have hdisj_W1 : ∀ {dm : Nat} (w : Fin dm ↪ ↥(Finset.univ \ excl : Finset (Fin q))) (j : Fin dm),
      (w.trans (Function.Embedding.subtype _)) j ∉ s1.W1 := fun {dm} w j hi1 =>
    (Finset.mem_sdiff.mp (w j).2).2 (Finset.mem_union_right _ hi1)
  have hT_disj_w : ∀ {dm : Nat} (T : Finset (Fin q)) (hT : T ⊆ s1.base.Wstar)
      (w : Fin dm ↪ ↥(Finset.univ \ excl : Finset (Fin q))) (i : Fin q) (_ : i ∈ T) (j : Fin dm),
      i ≠ (w.trans (Function.Embedding.subtype _)) j := fun {dm} T hT w i hi j heq => by
    simp only [Function.Embedding.trans_apply, Function.Embedding.subtype_apply] at heq
    exact (Finset.mem_sdiff.mp (w j).2).2 (Finset.mem_union_left _ (heq ▸ hT hi))
  -- c = 0: `7` leaves in `L7`, `E = ∅`
  let eL7 : Fin 7 ↪ Fin 8 := finsetEmbCast L7 hL7
  let br0 : List (SR2A2 q) :=
    (Finset.univ : Finset (Fin 7 ↪ ↥(Finset.univ \ excl : Finset (Fin q)))).toList.map fun w =>
      mkSR2A2 s1 r2 hr2 hr2_lt hr2_ne hr2_ne1 b2 eL7 (w.trans (Function.Embedding.subtype _))
        (by decide) (fun _ => by decide) (fun _ => hdisj_W1 w) (hcross_excl w)
        ∅ (fun _ h => absurd h (Finset.notMem_empty _)) (fun _ h => absurd h (Finset.notMem_empty _))
        (fun _ h => absurd h (Finset.notMem_empty _))
  -- c = 1: `i0 ∈ Shit`, `L6 ∈ powersetCard 6 L7`, `E = {(r2, i0)}`
  let br1 : List (SR2A2 q) :=
    Shit.toList.attach.flatMap fun ⟨i0, hi0M⟩ =>
      have hi0 : i0 ∈ Shit := Finset.mem_toList.mp hi0M
      (Finset.powersetCard 6 L7).toList.attach.flatMap fun ⟨L6, hL6M⟩ =>
        have hL6 : L6.card = 6 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hL6M)).2
        let eL6 : Fin 6 ↪ Fin 8 := finsetEmbCast L6 hL6
        (Finset.univ : Finset (Fin 6 ↪ ↥(Finset.univ \ excl : Finset (Fin q)))).toList.map fun w =>
          mkSR2A2 s1 r2 hr2 hr2_lt hr2_ne hr2_ne1 b2 eL6 (w.trans (Function.Embedding.subtype _))
            (by decide) (fun _ => by decide) (fun _ => hdisj_W1 w) (hcross_excl w)
            {i0} (fun i hi => by rw [Finset.mem_singleton.mp hi]; exact ⟨hrS11, hr2_eq, hShit_sub hi0, hr1_cases⟩)
            (fun i hi => by rw [Finset.mem_singleton.mp hi]; exact hShit_disj i0 hi0)
            (hT_disj_w {i0} (Finset.singleton_subset_iff.mpr (hShit_sub hi0)) w)
  -- c = 2: `T2 ∈ powersetCard 2 Shit`, `L5 ∈ powersetCard 5 L7`, `E = T2.image (r2, ·)`
  let br2 : List (SR2A2 q) :=
    (Finset.powersetCard 2 Shit).toList.attach.flatMap fun ⟨T2, hT2M⟩ =>
      have hT2sub : T2 ⊆ Shit := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hT2M)).1
      (Finset.powersetCard 5 L7).toList.attach.flatMap fun ⟨L5, hL5M⟩ =>
        have hL5 : L5.card = 5 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hL5M)).2
        let eL5 : Fin 5 ↪ Fin 8 := finsetEmbCast L5 hL5
        (Finset.univ : Finset (Fin 5 ↪ ↥(Finset.univ \ excl : Finset (Fin q)))).toList.map fun w =>
          mkSR2A2 s1 r2 hr2 hr2_lt hr2_ne hr2_ne1 b2 eL5 (w.trans (Function.Embedding.subtype _))
            (by decide) (fun h => by omega) (fun _ => hdisj_W1 w) (hcross_excl w)
            T2 (fun i hi => ⟨hrS11, hr2_eq, hShit_sub (hT2sub hi), hr1_cases⟩)
            (fun i hi => hShit_disj i (hT2sub hi))
            (hT_disj_w T2 (hT2sub.trans hShit_sub) w)
  (br0 ++ br1) ++ br2

private theorem sum_addRowWithStarE_wt_le {q : Nat} (hq : q ≤ 84) (s1 : SR2A1 q)
    {r2 hr2 hr2_lt hr2_ne hr2_ne1 hrS11 hr2_eq hr1_cases b2 L7 hL7 Shit hShit_sub hShit_disj}
    (hShit_card : Shit.card ≤ 2) :
    ((addRowWithStarE s1 r2 hr2 hr2_lt hr2_ne hr2_ne1 hrS11 hr2_eq hr1_cases b2 L7 hL7 Shit hShit_sub hShit_disj).map SR2A2.wt).sum ≤
      s1.wt * ((if q ≥ 6 then exactFallPow (q - 6) 7 9 else 0) +
               (if q ≥ 16 then (7 / 4 : ℚ) * exactFallPow (q - 16) 6 9 else 0) +
               (21 / 64 : ℚ) * exactFallPow (q - 16) 5 9) := by
  classical
  have hW16 : s1.base.Wstar.card = 16 := s1.base.hWstar_card.1 s1.hbase_A
  set excl : Finset (Fin q) := s1.base.Wstar ∪ s1.W1
  have hexcl_ge16 : 16 ≤ excl.card := hW16 ▸ Finset.card_le_card Finset.subset_union_left
  have hexcl_ge6 : 6 ≤ excl.card := by omega
  have hcard_emb : ∀ k : Nat, (Finset.univ : Finset (Fin k ↪ ↥(Finset.univ \ excl : Finset (Fin q)))).card =
      ∏ i ∈ Finset.range k, (q - excl.card - i) := fun k => by
    rw [Finset.card_univ, card_embedding_fin_any, Fintype.card_coe,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  unfold addRowWithStarE
  simp only [List.map_append, List.sum_append]
  rw [mul_add, mul_add]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · -- `br0`: `≤ s1.wt * (if q ≥ 6 then exactFallPow (q - 6) 7 9 else 0)`
    simp only [List.map_map, Function.comp_def]
    refine (list_map_const_sum _ (s1.wt * (((512 : ℚ) ^ 7)⁻¹ * ((8 : ℚ) ^ (∅ : Finset (Fin q)).card)⁻¹)) _
        (fun w _ => mkSR2A2_wt ..)).trans_le ?_
    rw [Finset.length_toList, hcard_emb 7]
    simp only [Finset.card_empty, pow_zero, inv_one, mul_one]
    by_cases hq6 : q ≥ 6
    · simp only [hq6, ↓reduceIte]
      have hmono : (∏ i ∈ Finset.range 7, (q - excl.card - i)) ≤ ∏ i ∈ Finset.range 7, (q - 6 - i) :=
        Finset.prod_le_prod' fun i _ => by omega
      have hfp := fallPow_mul_inv_le_exactFallPow (q := q - 6) (k := 7) (by decide) (by omega)
      calc ((∏ i ∈ Finset.range 7, (q - excl.card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 7)⁻¹)
          = s1.wt * (((∏ i ∈ Finset.range 7, (q - excl.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 7)⁻¹) := by ring
        _ ≤ s1.wt * (((∏ i ∈ Finset.range 7, (q - 6 - i) : Nat) : ℚ) * ((512 : ℚ) ^ 7)⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hmono) (by positivity)) s1.wt_nonneg
        _ = s1.wt * ((∏ i ∈ Finset.range 7, ((q - 6 - i : Nat) : ℚ)) * ((512 : ℚ) ^ 7)⁻¹) := by push_cast; rfl
        _ ≤ s1.wt * exactFallPow (q - 6) 7 9 := mul_le_mul_of_nonneg_left hfp s1.wt_nonneg
    · simp only [hq6, ↓reduceIte, mul_zero]
      have hz : ∏ i ∈ Finset.range 7, (q - excl.card - i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 0 < 7)) (by omega)
      rw [hz]; simp
  · -- `br1`: `≤ s1.wt * (if q ≥ 16 then (7 / 4) * exactFallPow (q - 16) 6 9 else 0)`
    have hL6c : (Finset.powersetCard 6 L7).card = 7 := by
      rw [Finset.card_powersetCard, hL7]; decide
    simp only [List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
    refine (list_map_const_sum _ (7 * (((∏ i ∈ Finset.range 6, (q - excl.card - i) : Nat) : ℚ) * (s1.wt * (((512 : ℚ) ^ 6)⁻¹ * (8 : ℚ)⁻¹)))) _ (fun i0 _ => by
      refine (list_map_const_sum _ (((∏ i ∈ Finset.range 6, (q - excl.card - i) : Nat) : ℚ) * (s1.wt * (((512 : ℚ) ^ 6)⁻¹ * (8 : ℚ)⁻¹))) _ (fun L6 _ => by
        refine (list_map_const_sum _ (s1.wt * (((512 : ℚ) ^ 6)⁻¹ * ((8 : ℚ) ^ ({i0.1} : Finset (Fin q)).card)⁻¹)) _
            (fun w _ => mkSR2A2_wt ..)).trans ?_
        rw [Finset.length_toList, hcard_emb 6, Finset.card_singleton, pow_one])).trans ?_
      rw [List.length_attach, Finset.length_toList, hL6c]; norm_num)).trans_le ?_
    rw [List.length_attach, Finset.length_toList]
    by_cases hq16 : q ≥ 16
    · simp only [hq16, ↓reduceIte]
      have hmono : (∏ i ∈ Finset.range 6, (q - excl.card - i)) ≤ ∏ i ∈ Finset.range 6, (q - 16 - i) :=
        Finset.prod_le_prod' fun i _ => by omega
      have hfp := fallPow_mul_inv_le_exactFallPow (q := q - 16) (k := 6) (by decide) (by omega)
      calc (Shit.card : ℚ) * (7 * (((∏ i ∈ Finset.range 6, (q - excl.card - i) : Nat) : ℚ) * (s1.wt * (((512 : ℚ) ^ 6)⁻¹ * (8 : ℚ)⁻¹))))
          ≤ 2 * (7 * (((∏ i ∈ Finset.range 6, (q - 16 - i) : Nat) : ℚ) * (s1.wt * (((512 : ℚ) ^ 6)⁻¹ * (8 : ℚ)⁻¹)))) := by
            have h1 : (Shit.card : ℚ) ≤ 2 := by exact_mod_cast hShit_card
            have h2 : ((∏ i ∈ Finset.range 6, (q - excl.card - i) : Nat) : ℚ) ≤ ((∏ i ∈ Finset.range 6, (q - 16 - i) : Nat) : ℚ) := by
              exact_mod_cast hmono
            have hnn : 0 ≤ s1.wt * (((512 : ℚ) ^ 6)⁻¹ * (8 : ℚ)⁻¹) := mul_nonneg s1.wt_nonneg (by positivity)
            exact mul_le_mul h1 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hnn) (by norm_num))
              (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hnn)) (by norm_num)
        _ = s1.wt * ((7 / 4 : ℚ) * ((∏ i ∈ Finset.range 6, ((q - 16 - i : Nat) : ℚ)) * ((512 : ℚ) ^ 6)⁻¹)) := by push_cast; ring
        _ ≤ s1.wt * ((7 / 4 : ℚ) * exactFallPow (q - 16) 6 9) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by norm_num)) s1.wt_nonneg
    · simp only [hq16, ↓reduceIte, mul_zero]
      have hz : ∏ i ∈ Finset.range 6, (q - excl.card - i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 0 < 6)) (by omega)
      rw [hz]; simp
  · -- `br2`: `≤ s1.wt * ((21 / 64) * exactFallPow (q - 16) 5 9)`
    have hL5c : (Finset.powersetCard 5 L7).card = 21 := by
      rw [Finset.card_powersetCard, hL7]; decide
    have hT2c : (Finset.powersetCard 2 Shit).card ≤ 1 := by
      rw [Finset.card_powersetCard]
      have : Shit.card = 0 ∨ Shit.card = 1 ∨ Shit.card = 2 := by omega
      rcases this with h | h | h <;> rw [h] <;> decide
    simp only [List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
    refine (list_map_const_sum _ (21 * (((∏ i ∈ Finset.range 5, (q - excl.card - i) : Nat) : ℚ) * (s1.wt * (((512 : ℚ) ^ 5)⁻¹ * ((8 : ℚ) ^ 2)⁻¹)))) _ (fun T2 _ => by
      have hT2_card : T2.1.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp T2.2)).2
      refine (list_map_const_sum _ (((∏ i ∈ Finset.range 5, (q - excl.card - i) : Nat) : ℚ) * (s1.wt * (((512 : ℚ) ^ 5)⁻¹ * ((8 : ℚ) ^ 2)⁻¹))) _ (fun L5 _ => by
        refine (list_map_const_sum _ (s1.wt * (((512 : ℚ) ^ 5)⁻¹ * ((8 : ℚ) ^ T2.1.card)⁻¹)) _
            (fun w _ => mkSR2A2_wt ..)).trans ?_
        rw [Finset.length_toList, hcard_emb 5, hT2_card])).trans ?_
      rw [List.length_attach, Finset.length_toList, hL5c]; norm_num)).trans_le ?_
    rw [List.length_attach, Finset.length_toList]
    have hmono : (∏ i ∈ Finset.range 5, (q - excl.card - i)) ≤ ∏ i ∈ Finset.range 5, (q - 16 - i) :=
      Finset.prod_le_prod' fun i _ => by omega
    have hfp := fallPow_mul_inv_le_exactFallPow (q := q - 16) (k := 5) (by decide) (by omega)
    calc ((Finset.powersetCard 2 Shit).card : ℚ) *
          (21 * (((∏ i ∈ Finset.range 5, (q - excl.card - i) : Nat) : ℚ) * (s1.wt * (((512 : ℚ) ^ 5)⁻¹ * ((8 : ℚ) ^ 2)⁻¹))))
        ≤ 1 * (21 * (((∏ i ∈ Finset.range 5, (q - 16 - i) : Nat) : ℚ) * (s1.wt * (((512 : ℚ) ^ 5)⁻¹ * ((8 : ℚ) ^ 2)⁻¹)))) := by
          have h1 : ((Finset.powersetCard 2 Shit).card : ℚ) ≤ 1 := by exact_mod_cast hT2c
          have h2 : ((∏ i ∈ Finset.range 5, (q - excl.card - i) : Nat) : ℚ) ≤ ((∏ i ∈ Finset.range 5, (q - 16 - i) : Nat) : ℚ) := by
            exact_mod_cast hmono
          have hnn : 0 ≤ s1.wt * (((512 : ℚ) ^ 5)⁻¹ * ((8 : ℚ) ^ 2)⁻¹) := mul_nonneg s1.wt_nonneg (by positivity)
          exact mul_le_mul h1 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hnn) (by norm_num))
            (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hnn)) (by norm_num)
      _ = s1.wt * ((21 / 64 : ℚ) * ((∏ i ∈ Finset.range 5, ((q - 16 - i : Nat) : ℚ)) * ((512 : ℚ) ^ 5)⁻¹)) := by push_cast; ring
      _ ≤ s1.wt * ((21 / 64 : ℚ) * exactFallPow (q - 16) 5 9) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by norm_num)) s1.wt_nonneg

/-- Completeness of `addRowWithStarE`: whenever `s1.bs` hits `pf`, and every leaf `lf ∈ L7` has a direct witness
    `wf lf` at `(r2, b2, lf)` outside `s1.W1` whose hits in `s1.base.Wstar` lie in `Shit` (`Shit.card ≤ 2`),
    some `s2 ∈ addRowWithStarE ...` hits `pf`! -/
private theorem exists_addRowWithStarE {q : Nat} (pf : Fin q → HMsgBody) (s1 : SR2A1 q)
    (hs1_hit : s1.bs.hit (fun ki => (pathToDigits (pf ki.2).path53).1 ki.1))
    (r2 hr2 hr2_lt hr2_ne hr2_ne1 hrS11 hr2_eq hr1_cases b2 L7 hL7 Shit hShit_sub hShit_disj)
    (hShit_card : Shit.card ≤ 2)
    (hdir : ∀ lf ∈ L7, ∃ i : Fin q, i ∉ s1.W1 ∧
      (i ∈ s1.base.Wstar → i ∈ Shit) ∧
      Hit3 (fun u => (pathToDigits (pf u).path53).1) i r2 hr2 b2 lf) :
    ∃ s2 ∈ addRowWithStarE s1 r2 hr2 hr2_lt hr2_ne hr2_ne1 hrS11 hr2_eq hr1_cases b2 L7 hL7 Shit hShit_sub hShit_disj,
      s2.r2 = r2 ∧ s2.b2 = b2 ∧
      s2.we.hit (fun ki => (pathToDigits (pf ki.2).path53).1 ki.1) ∧
      (∀ i ∈ s2.W2, ∃ lf : Fin 8, Hit3 (fun u => (pathToDigits (pf u).path53).1) i r2 hr2 b2 lf) := by
  classical
  let pd := fun u => (pathToDigits (pf u).path53).1
  let excl : Finset (Fin q) := s1.base.Wstar ∪ s1.W1
  let wf : L7 → Fin q := fun lf => (hdir lf.1 lf.2).choose
  have hwf_not1 : ∀ lf : L7, wf lf ∉ s1.W1 := fun lf => (hdir lf.1 lf.2).choose_spec.1
  have hwf_sh : ∀ lf : L7, wf lf ∈ s1.base.Wstar → wf lf ∈ Shit := fun lf => (hdir lf.1 lf.2).choose_spec.2.1
  have hwf_hit : ∀ lf : L7, Hit3 pd (wf lf) r2 hr2 b2 lf.1 := fun lf => (hdir lf.1 lf.2).choose_spec.2.2
  have hwf_inj : Function.Injective wf := fun a b hab => Subtype.ext (hit3_inj_same_row (hwf_hit a) (hab ▸ hwf_hit b)).2
  let hitL : Finset (Fin 8) := L7.filter fun lf => ∃ h : lf ∈ L7, wf ⟨lf, h⟩ ∈ s1.base.Wstar
  let T : Finset (Fin q) := hitL.attach.image fun x => wf ⟨x.1, (Finset.mem_filter.mp x.2).1⟩
  have hT_sub_Shit : T ⊆ Shit := by
    intro i hi
    obtain ⟨⟨lf, hlf⟩, _, rfl⟩ := Finset.mem_image.mp hi
    exact hwf_sh _ (Finset.mem_filter.mp hlf).2.2
  have hT_card_eq : T.card = hitL.card := by
    dsimp only [T]; rw [Finset.card_image_of_injective hitL.attach (fun a b hab => Subtype.ext (Subtype.mk.inj (hwf_inj hab))), Finset.card_attach]
  have hT_le2 : T.card ≤ 2 := (Finset.card_le_card hT_sub_Shit).trans hShit_card
  have hT_d : ∀ i ∈ T, pd i ⟨r2.val, by have := r2.isLt; unfold R_MID at *; omega⟩ = ⟨b2.val % 8, Nat.mod_lt _ (by decide)⟩ := by
    intro i hi
    obtain ⟨⟨lf, hlf⟩, _, rfl⟩ := Finset.mem_image.mp hi
    exact (hwf_hit _).2.1
  have hgood_not : ∀ lf, ∀ hlf : lf ∈ L7 \ hitL, wf ⟨lf, (Finset.mem_sdiff.mp hlf).1⟩ ∉ excl := fun lf hlf hm => by
    have h1 := (Finset.mem_sdiff.mp hlf).1
    have h2 := (Finset.mem_sdiff.mp hlf).2
    rcases Finset.mem_union.mp hm with hS | hW1
    · exact h2 (Finset.mem_filter.mpr ⟨h1, h1, hS⟩)
    · exact hwf_not1 ⟨lf, h1⟩ hW1
  have hcases : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
  rcases hcases with hc0 | hc1 | hc2
  · -- `c = 0`: ALL `7` leaves in `L7` avoid `excl`!
    have hhit_emp : hitL = ∅ := Finset.card_eq_zero.mp (by omega)
    let eL7 : Fin 7 ↪ Fin 8 := finsetEmbCast L7 hL7
    let wfn : Fin 7 → ↥(Finset.univ \ excl : Finset (Fin q)) := fun j =>
      ⟨wf ⟨eL7 j, finsetEmb_mem L7 _⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => by
        have hsd : eL7 j ∈ L7 \ hitL := by rw [hhit_emp, Finset.sdiff_empty]; exact finsetEmb_mem L7 _
        exact hgood_not (eL7 j) hsd hm⟩⟩
    let w : Fin 7 ↪ ↥(Finset.univ \ excl : Finset (Fin q)) :=
      ⟨wfn, fun a b hab => eL7.injective (congrArg Subtype.val (hwf_inj (congrArg Subtype.val hab)))⟩
    refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩)),
      rfl, rfl, ?_, ?_⟩
    · refine ⟨?_, fun c => absurd c.2 (by simp [mkSR2A2])⟩
      dsimp [mkSR2A2]; exact (BarSpec.hit_append _ _ _ _ _).mpr ⟨hs1_hit, fun j => hwf_hit _⟩
    · intro i hi; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact ⟨eL7 j, hwf_hit _⟩
  · -- `c = 1`: `T = {i0}`, `L7 \ hitL` has `6` leaves!
    obtain ⟨i0, hT_eq⟩ := Finset.card_eq_one.mp hc1
    have hi0_T : i0 ∈ T := by rw [hT_eq]; exact Finset.mem_singleton_self _
    have hi0_M : i0 ∈ Shit.toList := Finset.mem_toList.mpr (hT_sub_Shit hi0_T)
    have hgood_card : (L7 \ hitL).card = 6 := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hL7]; change 7 - hitL.card = 6; omega
    set L6 := L7 \ hitL
    have hL6M : L6 ∈ (Finset.powersetCard 6 L7).toList :=
      Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, hgood_card⟩)
    let eL6 : Fin 6 ↪ Fin 8 := finsetEmbCast L6 hgood_card
    let wfn : Fin 6 → ↥(Finset.univ \ excl : Finset (Fin q)) := fun j =>
      ⟨wf ⟨eL6 j, (Finset.mem_sdiff.mp (finsetEmb_mem L6 (Fin.cast hgood_card.symm j))).1⟩,
       Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hgood_not (eL6 j) (finsetEmb_mem L6 (Fin.cast hgood_card.symm j))⟩⟩
    let w : Fin 6 ↪ ↥(Finset.univ \ excl : Finset (Fin q)) :=
      ⟨wfn, fun a b hab => by
        have h1 : (wfn a).1 = (wfn b).1 := congrArg Subtype.val hab
        exact eL6.injective (Subtype.mk.inj (hwf_inj h1))⟩
    refine ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨i0, hi0_M⟩, List.mem_attach _ _,
      List.mem_flatMap.mpr ⟨⟨L6, hL6M⟩, List.mem_attach _ _,
        List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩)),
      rfl, rfl, ?_, ?_⟩
    · refine ⟨?_, fun ⟨c, hc⟩ => ?_⟩
      · dsimp [mkSR2A2]; exact (BarSpec.hit_append _ _ _ _ _).mpr ⟨hs1_hit, fun j => hwf_hit _⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
        cases Finset.mem_singleton.mp hi; exact hT_d i0 hi0_T
    · intro i hi; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact ⟨eL6 j, hwf_hit _⟩
  · -- `c = 2`: `T ∈ powersetCard 2 Shit`, `L7 \ hitL` has `5` leaves!
    have hT2M : T ∈ (Finset.powersetCard 2 Shit).toList :=
      Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨hT_sub_Shit, hc2⟩)
    have hgood_card : (L7 \ hitL).card = 5 := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hL7]; change 7 - hitL.card = 5; omega
    set L5 := L7 \ hitL
    have hL5M : L5 ∈ (Finset.powersetCard 5 L7).toList :=
      Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, hgood_card⟩)
    let eL5 : Fin 5 ↪ Fin 8 := finsetEmbCast L5 hgood_card
    let wfn : Fin 5 → ↥(Finset.univ \ excl : Finset (Fin q)) := fun j =>
      ⟨wf ⟨eL5 j, (Finset.mem_sdiff.mp (finsetEmb_mem L5 (Fin.cast hgood_card.symm j))).1⟩,
       Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hgood_not (eL5 j) (finsetEmb_mem L5 (Fin.cast hgood_card.symm j))⟩⟩
    let w : Fin 5 ↪ ↥(Finset.univ \ excl : Finset (Fin q)) :=
      ⟨wfn, fun a b hab => by
        have h1 : (wfn a).1 = (wfn b).1 := congrArg Subtype.val hab
        exact eL5.injective (Subtype.mk.inj (hwf_inj h1))⟩
    refine ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨T, hT2M⟩, List.mem_attach _ _,
      List.mem_flatMap.mpr ⟨⟨L5, hL5M⟩, List.mem_attach _ _,
        List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩),
      rfl, rfl, ?_, ?_⟩
    · refine ⟨?_, fun ⟨c, hc⟩ => ?_⟩
      · dsimp [mkSR2A2]; exact (BarSpec.hit_append _ _ _ _ _).mpr ⟨hs1_hit, fun j => hwf_hit _⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc; exact hT_d i hi
    · intro i hi; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact ⟨eL5 j, hwf_hit _⟩


/-! ### 3. Complete 2nd-Step Extension `extendA2` & Exact Weight Bound (`sum_extendA2_of_base_le`) -/

/-- Check: for `b2 ∈ parentBlks b1`, there is a unique child leaf `⟨b1.val % 8, _⟩` whose `childBlk b2 lf = b1`. -/
private theorem childBlk_eq_iff_of_parent {b2 b1 : Fin 64} (hp : b2 ∈ parentBlks b1) (lf : Fin 8) :
    childBlk b2 lf = b1 ↔ lf = ⟨b1.val % 8, Nat.mod_lt _ (by decide)⟩ := by
  have hdiv : b2.val % 8 = b1.val / 8 := (Finset.mem_filter.mp hp).2
  constructor
  · intro h; have hv := congrArg Fin.val h; dsimp [childBlk] at hv
    have := b2.isLt; have := b1.isLt; have := lf.isLt; apply Fin.ext; dsimp only; omega
  · intro h; subst h; apply Fin.ext; dsimp [childBlk]; omega

/-- For `b2 ∉ parentBlks b1`, NO leaf `lf` has `childBlk b2 lf = b1`. -/
private theorem childBlk_ne_of_not_parent {b2 b1 : Fin 64} (hnp : b2 ∉ parentBlks b1) (lf : Fin 8) :
    childBlk b2 lf ≠ b1 := by
  intro h; apply hnp
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have hv := congrArg Fin.val h; dsimp [childBlk] at hv; have := b2.isLt; have := b1.isLt; have := lf.isLt; omega

/-- Helper: `s1.r1 = r2 + 2` or `r2 + 1` → `Hit3` bars of `s1` at `rStar` / `r1` do not touch `(r2, i)` for `i ∈ Shit`. -/
private theorem starHit_disj_s1_of_r2_p2 {q : Nat} (s1 : SR2A1 q)
    (r2 : Fin R_MID) (hr2_eq : r2.val = s1.base.rStar.val + 2)
    (hge3 : s1.r1.val = s1.base.rStar.val + 3 ∨ s1.r1.val = s1.base.rStar.val + 4)
    (i : Fin q) (hi_not1 : s1.r1.val = s1.base.rStar.val + 3 → i ∉ s1.W1) :
    ∀ a : Fin s1.mTot, (⟨r2.val, by have := r2.isLt; unfold R_MID at *; omega⟩, i) ∉
      hit3Bar (s1.bs.r a) (s1.bs.hr a) (s1.bs.wi a) := by
  intro a hm
  simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
  rcases s1.hrow_mem a with ⟨hrS, _⟩ | ⟨hr1, _⟩
  · rcases hm with ⟨ek, _⟩ | ⟨ek, _⟩ | ⟨ek, _⟩ <;>
      (have hv := congrArg Fin.val ek; dsimp at hv; rw [hrS] at hv; omega)
  · rcases hge3 with h3 | h4
    · rcases hm with ⟨_, ei⟩ | ⟨_, ei⟩ | ⟨_, ei⟩ <;>
        exact hi_not1 h3 (ei ▸ s1.hW1_bars a hr1)
    · rcases hm with ⟨ek, _⟩ | ⟨ek, _⟩ | ⟨ek, _⟩ <;>
        (have hv := congrArg Fin.val ek; dsimp at hv; rw [hr1] at hv; omega)

noncomputable def extendA2 {q : Nat} (s1 : SR2A1 q) : List (SR2A2 q) :=
  let b := s1.base
  let rS := b.rStar
  let r1 := s1.r1
  let exclBoth : Finset (Fin q) := b.Wstar ∪ s1.W1
  have hcross_W1 : ∀ (r2 : Fin R_MID) (_ : r2.val + 3 ≤ rS.val ∨ rS.val + 3 ≤ r2.val)
      {dm : Nat} (w : Fin dm ↪ ↥(Finset.univ \ s1.W1 : Finset (Fin q))) (a : Fin s1.mTot) (j : Fin dm),
      s1.bs.wi a ≠ (w.trans (Function.Embedding.subtype _)) j ∨ (s1.bs.r a).val + 3 ≤ r2.val ∨ r2.val + 3 ≤ (s1.bs.r a).val := fun r2 hfarS {dm} w a j => by
    rcases s1.hrow_mem a with ⟨hrS, _⟩ | ⟨hr1, _⟩
    · right; rw [hrS]; exact hfarS.symm
    · left; intro heq; simp only [Function.Embedding.trans_apply, Function.Embedding.subtype_apply] at heq; exact (Finset.mem_sdiff.mp (w j).2).2 (heq ▸ s1.hW1_bars a hr1)
  have hcross_Wstar : ∀ (r2 : Fin R_MID) (_ : r2.val + 3 ≤ r1.val)
      {dm : Nat} (w : Fin dm ↪ ↥(Finset.univ \ b.Wstar : Finset (Fin q))) (a : Fin s1.mTot) (j : Fin dm),
      s1.bs.wi a ≠ (w.trans (Function.Embedding.subtype _)) j ∨ (s1.bs.r a).val + 3 ≤ r2.val ∨ r2.val + 3 ≤ (s1.bs.r a).val := fun r2 hfar1 {dm} w a j => by
    rcases s1.hrow_mem a with ⟨hrS, _⟩ | ⟨hr1, _⟩
    · left; intro heq; simp only [Function.Embedding.trans_apply, Function.Embedding.subtype_apply] at heq; exact (Finset.mem_sdiff.mp (w j).2).2 (heq ▸ s1.hWstar_bars a hrS)
    · right; right; rw [hr1]; exact hfar1
  have hcross_both : ∀ (r2 : Fin R_MID) {dm : Nat} (w : Fin dm ↪ ↥(Finset.univ \ exclBoth : Finset (Fin q)))
      (a : Fin s1.mTot) (j : Fin dm),
      s1.bs.wi a ≠ (w.trans (Function.Embedding.subtype _)) j ∨ (s1.bs.r a).val + 3 ≤ r2.val ∨ r2.val + 3 ≤ (s1.bs.r a).val := fun _ {dm} w a j => by
    left; have hn := (Finset.mem_sdiff.mp (w j).2).2
    intro heq; simp only [Function.Embedding.trans_apply, Function.Embedding.subtype_apply] at heq
    rcases s1.hrow_mem a with ⟨hrS, _⟩ | ⟨hr1, _⟩
    · exact hn (Finset.mem_union_left _ (heq ▸ s1.hWstar_bars a hrS))
    · exact hn (Finset.mem_union_right _ (heq ▸ s1.hW1_bars a hr1))
  have hdisj_W1_sub : ∀ {dm : Nat} (w : Fin dm ↪ ↥(Finset.univ \ s1.W1 : Finset (Fin q))) (j : Fin dm),
      (w.trans (Function.Embedding.subtype _)) j ∉ s1.W1 := fun {dm} w j hi1 =>
    (Finset.mem_sdiff.mp (w j).2).2 hi1
  have hdisj_both_W1 : ∀ {dm : Nat} (w : Fin dm ↪ ↥(Finset.univ \ exclBoth : Finset (Fin q))) (j : Fin dm),
      (w.trans (Function.Embedding.subtype _)) j ∉ s1.W1 := fun {dm} w j hi1 =>
    (Finset.mem_sdiff.mp (w j).2).2 (Finset.mem_union_right _ hi1)
  -- Branch 1: `far_rS ∧ far_r1` (`8` witnesses in `Fin q`, `E = ∅`)
  (((((((
    let rows1 := (rowsPos.filter fun r2 : Fin R_MID =>
      (r2.val + 3 ≤ rS.val ∨ rS.val + 3 ≤ r2.val) ∧ r2.val + 3 ≤ r1.val).toList
    rows1.attach.flatMap fun ⟨r2, hrM⟩ =>
      let hf := Finset.mem_filter.mp (Finset.mem_toList.mp hrM)
      have hr2 : 1 ≤ r2.val := (Finset.mem_filter.mp hf.1).2
      have hfarS := hf.2.1; have hfar1 := hf.2.2
      (Finset.univ : Finset (Fin 64)).toList.flatMap fun b2 =>
        (Finset.univ : Finset (Fin 8 ↪ Fin q)).toList.map fun w =>
          mkSR2A2 s1 r2 hr2 (by dsimp [r1] at hfar1; omega) (fun h => by have := congrArg Fin.val h; dsimp [rS, b] at hfarS; omega) (by dsimp [rS, b] at hfarS; omega)
            b2 (Function.Embedding.refl _) w (by decide) (fun _ => by decide) (fun h => by dsimp [r1] at hfar1; omega)
            (fun a _ => by rcases s1.hrow_mem a with ⟨hrS, _⟩ | ⟨hr1, _⟩; right; rw [hrS]; exact hfarS.symm; right; right; rw [hr1]; exact hfar1)
            ∅ (fun _ h => absurd h (Finset.notMem_empty _)) (fun _ h => absurd h (Finset.notMem_empty _))
            (fun _ h => absurd h (Finset.notMem_empty _))
  ) ++
  -- Branch 2: `far_rS ∧ r2 = r1 - 1`, `b2 ∉ parentBlks s1.b1` (`8` witnesses in `univ \ s1.W1`)
  (if hcond : 2 ≤ r1.val ∧ (r1.val - 1 + 3 ≤ rS.val ∨ rS.val + 3 ≤ r1.val - 1) then
      let r2 : Fin R_MID := ⟨r1.val - 1, by have := r1.isLt; unfold R_MID at *; omega⟩
      have hfarS : r2.val + 3 ≤ rS.val ∨ rS.val + 3 ≤ r2.val := hcond.2
      (Finset.univ \ parentBlks s1.b1).toList.flatMap fun b2 =>
        (Finset.univ : Finset (Fin 8 ↪ ↥(Finset.univ \ s1.W1 : Finset (Fin q)))).toList.map fun w =>
          mkSR2A2 s1 r2 (by dsimp [r2, rS, r1, b] at hcond ⊢; omega) (by dsimp [r2, rS, r1, b] at hcond ⊢; omega)
            (fun h => by have := congrArg Fin.val h; dsimp [r2, rS, r1, b] at this hcond ⊢; omega) (by dsimp [r2, rS, r1, b] at hcond ⊢; omega)
            b2 (Function.Embedding.refl _) (w.trans (Function.Embedding.subtype _))
            (by decide) (fun _ => by decide) (fun _ => hdisj_W1_sub w) (hcross_W1 r2 hfarS w)
            ∅ (fun _ h => absurd h (Finset.notMem_empty _)) (fun _ h => absurd h (Finset.notMem_empty _))
            (fun _ h => absurd h (Finset.notMem_empty _))
    else [])) ++
  -- Branch 3: `far_rS ∧ r2 = r1 - 1`, `b2 ∈ parentBlks s1.b1` (`7` non-child leaves, `univ \ s1.W1`)
  (if hcond : 2 ≤ r1.val ∧ (r1.val - 1 + 3 ≤ rS.val ∨ rS.val + 3 ≤ r1.val - 1) then
      let r2 : Fin R_MID := ⟨r1.val - 1, by have := r1.isLt; unfold R_MID at *; omega⟩
      have hfarS : r2.val + 3 ≤ rS.val ∨ rS.val + 3 ≤ r2.val := hcond.2
      (parentBlks s1.b1).toList.flatMap fun b2 =>
        (Finset.univ : Finset (Fin 7 ↪ ↥(Finset.univ \ s1.W1 : Finset (Fin q)))).toList.map fun w =>
          mkSR2A2 s1 r2 (by dsimp [r2, rS, r1, b] at hcond ⊢; omega) (by dsimp [r2, rS, r1, b] at hcond ⊢; omega)
            (fun h => by have := congrArg Fin.val h; dsimp [r2, rS, r1, b] at this hcond ⊢; omega) (by dsimp [r2, rS, r1, b] at hcond ⊢; omega)
            b2 (leavesAvoiding1 ⟨s1.b1.val % 8, Nat.mod_lt _ (by decide)⟩) (w.trans (Function.Embedding.subtype _))
            (by decide) (fun _ => by decide) (fun _ => hdisj_W1_sub w) (hcross_W1 r2 hfarS w)
            ∅ (fun _ h => absurd h (Finset.notMem_empty _)) (fun _ h => absurd h (Finset.notMem_empty _))
            (fun _ h => absurd h (Finset.notMem_empty _))
    else [])) ++
  -- Branch 4: `far_rS ∧ r2 = r1 - 2`, any `b2`, `7` leaves avoiding `b1 / 8`, `univ \ s1.W1`
  (if hcond : 3 ≤ r1.val ∧ (r1.val - 2 + 3 ≤ rS.val ∨ rS.val + 3 ≤ r1.val - 2) then
      let r2 : Fin R_MID := ⟨r1.val - 2, by have := r1.isLt; unfold R_MID at *; omega⟩
      have hfarS : r2.val + 3 ≤ rS.val ∨ rS.val + 3 ≤ r2.val := hcond.2
      (Finset.univ : Finset (Fin 64)).toList.flatMap fun b2 =>
        (Finset.univ : Finset (Fin 7 ↪ ↥(Finset.univ \ s1.W1 : Finset (Fin q)))).toList.map fun w =>
          mkSR2A2 s1 r2 (by dsimp [r2, rS, r1, b] at hcond ⊢; omega) (by dsimp [r2, rS, r1, b] at hcond ⊢; omega)
            (fun h => by have := congrArg Fin.val h; dsimp [r2, rS, r1, b] at this hcond ⊢; omega) (by dsimp [r2, rS, r1, b] at hcond ⊢; omega)
            b2 (leavesAvoiding1 ⟨s1.b1.val / 8, by omega⟩) (w.trans (Function.Embedding.subtype _))
            (by decide) (fun _ => by decide) (fun _ => hdisj_W1_sub w) (hcross_W1 r2 hfarS w)
            ∅ (fun _ h => absurd h (Finset.notMem_empty _)) (fun _ h => absurd h (Finset.notMem_empty _))
            (fun _ h => absurd h (Finset.notMem_empty _))
    else [])) ++
  -- Branch 5: `near_rS ∧ far_r1`, `L6 ∈ powersetCard 6 Fin 8`, `univ \ Wstar`
  (
    let rows5 := (rowsPos.filter fun r2 : Fin R_MID =>
      (r2.val + 2 = rS.val ∨ r2.val + 1 = rS.val ∨ rS.val + 2 = r2.val) ∧ r2.val + 3 ≤ r1.val).toList
    rows5.attach.flatMap fun ⟨r2, hrM⟩ =>
      let hf := Finset.mem_filter.mp (Finset.mem_toList.mp hrM)
      have hr2 : 1 ≤ r2.val := (Finset.mem_filter.mp hf.1).2
      have hnearS := hf.2.1; have hfar1 := hf.2.2
      (Finset.univ : Finset (Fin 64)).toList.flatMap fun b2 =>
        (Finset.powersetCard 6 (Finset.univ : Finset (Fin 8))).toList.attach.flatMap fun ⟨L6, hLM⟩ =>
          have hL6 : L6.card = 6 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hLM)).2
          let eL : Fin 6 ↪ Fin 8 := finsetEmbCast L6 hL6
          (Finset.univ : Finset (Fin 6 ↪ ↥(Finset.univ \ b.Wstar : Finset (Fin q)))).toList.map fun w =>
            mkSR2A2 s1 r2 hr2 (by dsimp [r1] at hfar1; omega) (fun h => by have := congrArg Fin.val h; dsimp [rS, b] at hnearS; omega) (by dsimp [rS, b] at hnearS; omega)
              b2 eL (w.trans (Function.Embedding.subtype _))
              (by decide) (fun _ => by decide) (fun h => by dsimp [r1] at hfar1; omega) (hcross_Wstar r2 hfar1 w)
              ∅ (fun _ h => absurd h (Finset.notMem_empty _)) (fun _ h => absurd h (Finset.notMem_empty _))
              (fun _ h => absurd h (Finset.notMem_empty _))
  )) ++
  -- Branch 6: `r2 = rS - 2 ∧ r1 = rS - 1`, `L5 ∈ powersetCard 5 Fin 8`, `univ \ exclBoth`
  (if hcond : 3 ≤ rS.val ∧ r1.val + 1 = rS.val then
      let r2 : Fin R_MID := ⟨rS.val - 2, by have := rS.isLt; unfold R_MID at *; omega⟩
      (Finset.univ : Finset (Fin 64)).toList.flatMap fun b2 =>
        (Finset.powersetCard 5 (Finset.univ : Finset (Fin 8))).toList.attach.flatMap fun ⟨L5, hLM⟩ =>
          have hL5 : L5.card = 5 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hLM)).2
          let eL : Fin 5 ↪ Fin 8 := finsetEmbCast L5 hL5
          (Finset.univ : Finset (Fin 5 ↪ ↥(Finset.univ \ exclBoth : Finset (Fin q)))).toList.map fun w =>
            mkSR2A2 s1 r2 (by dsimp [r2, rS, r1, b] at hcond ⊢; omega) (by dsimp [r2, rS, r1, b] at hcond ⊢; omega)
              (fun h => by have := congrArg Fin.val h; dsimp [r2, rS, r1, b] at this hcond ⊢; omega) (by dsimp [r2, rS, r1, b] at hcond ⊢; omega)
              b2 eL (w.trans (Function.Embedding.subtype _))
              (by decide) (fun h => by dsimp [r2, rS, r1, b] at h hcond ⊢; omega) (fun _ => hdisj_both_W1 w) (hcross_both r2 w)
              ∅ (fun _ h => absurd h (Finset.notMem_empty _)) (fun _ h => absurd h (Finset.notMem_empty _))
              (fun _ h => absurd h (Finset.notMem_empty _))
    else [])) ++
  -- Branch 7a: `r2 = rS + 2 ∧ r1 = rS + 3`
  (if hcond : r1.val = rS.val + 3 then
      let r2 : Fin R_MID := ⟨rS.val + 2, by have := r1.isLt; unfold R_MID at *; omega⟩
      let brNonPar : List (SR2A2 q) :=
        (Finset.univ \ parentBlks s1.b1).toList.flatMap fun b2 =>
          (Finset.powersetCard 6 (Finset.univ : Finset (Fin 8))).toList.attach.flatMap fun ⟨L6, hLM⟩ =>
            have hL6 : L6.card = 6 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hLM)).2
            let eL : Fin 6 ↪ Fin 8 := finsetEmbCast L6 hL6
            (Finset.univ : Finset (Fin 6 ↪ ↥(Finset.univ \ exclBoth : Finset (Fin q)))).toList.map fun w =>
              mkSR2A2 s1 r2 (by dsimp [r2, rS, r1, b] at hcond ⊢; omega) (by dsimp [r2, rS, r1, b] at hcond ⊢; omega)
                (fun h => by have := congrArg Fin.val h; dsimp [r2, rS, r1, b] at this hcond ⊢; omega) (by dsimp [r2, rS, r1, b] at hcond ⊢; omega)
                b2 eL (w.trans (Function.Embedding.subtype _))
                (by decide) (fun _ => by decide) (fun _ => hdisj_both_W1 w) (hcross_both r2 w)
                ∅ (fun _ h => absurd h (Finset.notMem_empty _)) (fun _ h => absurd h (Finset.notMem_empty _))
                (fun _ h => absurd h (Finset.notMem_empty _))
      let L7 : Finset (Fin 8) := Finset.univ.erase ⟨s1.b1.val % 8, Nat.mod_lt _ (by decide)⟩
      have hL7 : L7.card = 7 := by simp [L7]
      let brPar : List (SR2A2 q) :=
        if hrS11 : rS.val ≤ 11 then
          (parentBlks s1.b1).toList.flatMap fun b2 =>
            let Shit : Finset (Fin q) := b.starHitsLeaf ⟨b2.val / 8, by omega⟩ \ s1.W1
            addRowWithStarE s1 r2 (by dsimp [r2]; omega) (by dsimp [r2]; omega)
              (fun h => by have := congrArg Fin.val h; dsimp [r2, rS, r1, b] at this hcond ⊢; omega) (by dsimp [r2, rS, r1, b] at hcond ⊢; omega)
              hrS11 rfl (Or.inl hcond) b2 L7 hL7 Shit (Finset.sdiff_subset.trans (b.starHitsLeaf_sub _))
              (fun i hi => starHit_disj_s1_of_r2_p2 s1 r2 rfl (Or.inl hcond) i fun _ => (Finset.mem_sdiff.mp hi).2)
        else
          (parentBlks s1.b1).toList.flatMap fun b2 =>
            (Finset.powersetCard 5 L7).toList.attach.flatMap fun ⟨L5, hLM⟩ =>
              have hL5 : L5.card = 5 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hLM)).2
              let eL : Fin 5 ↪ Fin 8 := finsetEmbCast L5 hL5
              (Finset.univ : Finset (Fin 5 ↪ ↥(Finset.univ \ exclBoth : Finset (Fin q)))).toList.map fun w =>
                mkSR2A2 s1 r2 (by dsimp [r2, rS, r1, b] at hcond ⊢; omega) (by dsimp [r2, rS, r1, b] at hcond ⊢; omega)
                  (fun h => by have := congrArg Fin.val h; dsimp [r2, rS, r1, b] at this hcond ⊢; omega) (by dsimp [r2, rS, r1, b] at hcond ⊢; omega)
                  b2 eL (w.trans (Function.Embedding.subtype _))
                  (by decide) (fun h => by dsimp [r2, rS, r1, b] at h hcond ⊢; omega) (fun _ => hdisj_both_W1 w) (hcross_both r2 w)
                  ∅ (fun _ h => absurd h (Finset.notMem_empty _)) (fun _ h => absurd h (Finset.notMem_empty _))
                  (fun _ h => absurd h (Finset.notMem_empty _))
      brNonPar ++ brPar
    else [])) ++
  -- Branch 7b: `r2 = rS + 2 ∧ r1 = rS + 4` (`rS ≤ 11` automatically since `r1 < 16`!)
  (if hcond : r1.val = rS.val + 4 then
      have hrS11 : rS.val ≤ 11 := by have := r1.isLt; unfold R_MID at *; omega
      let r2 : Fin R_MID := ⟨rS.val + 2, by have := r1.isLt; unfold R_MID at *; omega⟩
      let L7 : Finset (Fin 8) := Finset.univ.erase ⟨s1.b1.val / 8, by omega⟩
      have hL7 : L7.card = 7 := by simp [L7]
      (Finset.univ : Finset (Fin 64)).toList.flatMap fun b2 =>
        let Shit : Finset (Fin q) := b.starHitsLeaf ⟨b2.val / 8, by omega⟩
        addRowWithStarE s1 r2 (by dsimp [r2]; omega) (by dsimp [r2]; omega)
          (fun h => by have := congrArg Fin.val h; dsimp [r2, rS, r1, b] at this hcond ⊢; omega) (by dsimp [r2, rS, r1, b] at hcond ⊢; omega)
          hrS11 rfl (Or.inr hcond) b2 L7 hL7 Shit (b.starHitsLeaf_sub _)
          (fun i _ => starHit_disj_s1_of_r2_p2 s1 r2 rfl (Or.inr hcond) i (fun h => by dsimp [r1, rS, b] at hcond; omega))
    else [])


/-- Per-`s1` weight bound for `extendA2 s1`:
    `≤ s1.wt * (fExt2A_q q + extra)` where `extra` is `0` unless `s1.r1 ∈ {rStar + 3, rStar + 4}`! -/
theorem sum_extendA2_wt_le {q : Nat} (hq : q ≤ 84) (s1 : SR2A1 q) :
    ((extendA2 s1).map SR2A2.wt).sum ≤
      s1.wt * (fExt2A_q q +
        (if s1.r1.val = s1.base.rStar.val + 3 then
           (if s1.base.rStar.val ≤ 11 then (21 / 8 : ℚ) else 168) * exactFallPow (q - 16) 5 9
         else if s1.r1.val = s1.base.rStar.val + 4 then
           (21 : ℚ) * exactFallPow (q - 16) 5 9
         else 0)) := by
  classical
  set b := s1.base
  set rS := b.rStar
  set r1 := s1.r1
  have hW16 : b.Wstar.card = 16 := b.hWstar_card.1 s1.hbase_A
  have hW1_6 : 6 ≤ s1.W1.card := s1.hW1_ge
  set exclBoth : Finset (Fin q) := b.Wstar ∪ s1.W1
  have hexcl_ge16 : 16 ≤ exclBoth.card := hW16 ▸ Finset.card_le_card Finset.subset_union_left
  have hcard_emb_sdiff : ∀ (W : Finset (Fin q)) (k : Nat),
      (Finset.univ : Finset (Fin k ↪ ↥(Finset.univ \ W : Finset (Fin q)))).card =
      ∏ i ∈ Finset.range k, (q - W.card - i) := fun W k => by
    rw [Finset.card_univ, card_embedding_fin_any, Fintype.card_coe,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hfall_sdiff : ∀ {W : Finset (Fin q)} {c k : Nat} (hc : c ≤ W.card) (hk : 1 ≤ k) (hqc : c ≤ q),
      ((∏ i ∈ Finset.range k, (q - W.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ k)⁻¹ ≤ exactFallPow (q - c) k 9 := by
    intro W c k hc hk hqc
    have hmono : (∏ i ∈ Finset.range k, (q - W.card - i)) ≤ ∏ i ∈ Finset.range k, (q - c - i) :=
      Finset.prod_le_prod' fun i _ => by omega
    calc ((∏ i ∈ Finset.range k, (q - W.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ k)⁻¹
        ≤ ((∏ i ∈ Finset.range k, (q - c - i) : Nat) : ℚ) * ((512 : ℚ) ^ k)⁻¹ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hmono) (by positivity)
      _ = (∏ i ∈ Finset.range k, ((q - c - i : Nat) : ℚ)) * ((512 : ℚ) ^ k)⁻¹ := by push_cast; rfl
      _ ≤ exactFallPow (q - c) k 9 := fallPow_mul_inv_le_exactFallPow hk (by omega)
  have hfnil : ∀ {α β : Type} (L : List α) (f : α → List β), (∀ a ∈ L, f a = []) → L.flatMap f = [] := fun L f hf => by
    induction L with | nil => rfl | cons x tl ih => simp [hf x (List.mem_cons_self ..), ih fun y hy => hf y (List.mem_cons_of_mem _ hy)]
  set R1 := rowsPos.filter fun r2 : Fin R_MID => (r2.val + 3 ≤ rS.val ∨ rS.val + 3 ≤ r2.val) ∧ r2.val + 3 ≤ r1.val
  have hR12_le : R1.card + (if 2 ≤ r1.val ∧ (r1.val - 1 + 3 ≤ rS.val ∨ rS.val + 3 ≤ r1.val - 1) then 1 else 0) ≤ 15 := by
    split_ifs with hcond
    · let r2 : Fin R_MID := ⟨r1.val - 1, by have := r1.isLt; unfold R_MID at *; omega⟩
      have hr2_pos : r2 ∈ rowsPos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [r2]; omega⟩
      have hr2_not : r2 ∉ R1 := fun hm => by have := (Finset.mem_filter.mp hm).2.2; dsimp [r2] at this; omega
      have hsub : insert r2 R1 ⊆ rowsPos := Finset.insert_subset_iff.mpr ⟨hr2_pos, Finset.filter_subset _ _⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hr2_not, card_rowsPos] at hc; omega
    · exact (Finset.card_filter_le _ _).trans (le_of_eq card_rowsPos)
  set R5 := rowsPos.filter fun r2 : Fin R_MID =>
    (r2.val + 2 = rS.val ∨ r2.val + 1 = rS.val ∨ rS.val + 2 = r2.val) ∧ r2.val + 3 ≤ r1.val
  have hR5_le : R5.card ≤ (if r1.val = rS.val + 3 ∨ r1.val = rS.val + 4 then 2 else 3) := by
    have hall3 : ∀ r0 : Fin R_MID, (rowsPos.filter fun r : Fin R_MID =>
        r.val + 2 = r0.val ∨ r.val + 1 = r0.val ∨ r0.val + 2 = r.val).card ≤ 3 := by decide
    split_ifs with h34
    · have hsub : R5 ⊆ rowsPos.filter fun r : Fin R_MID => r.val + 2 = rS.val ∨ r.val + 1 = rS.val := by
        intro r hr; have hf := Finset.mem_filter.mp hr
        refine Finset.mem_filter.mpr ⟨hf.1, ?_⟩
        rcases hf.2.1 with h | h | h; exact Or.inl h; exact Or.inr h; omega
      have h2 : ∀ r0 : Fin R_MID, (rowsPos.filter fun r : Fin R_MID =>
          r.val + 2 = r0.val ∨ r.val + 1 = r0.val).card ≤ 2 := by decide
      exact (Finset.card_le_card hsub).trans (h2 rS)
    · exact (Finset.card_le_card fun r hr =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2.1⟩).trans (hall3 rS)
  have hL6c : (Finset.powersetCard 6 (Finset.univ : Finset (Fin 8))).card = 28 := by decide
  have hL5c : (Finset.powersetCard 5 (Finset.univ : Finset (Fin 8))).card = 56 := by decide
  have hall : ((extendA2 s1).map SR2A2.wt).sum ≤
      s1.wt * (((R1.card * 64 : Nat) : ℚ) * exactFallPow q 8 9) +
      s1.wt * (if 2 ≤ r1.val ∧ (r1.val - 1 + 3 ≤ rS.val ∨ rS.val + 3 ≤ r1.val - 1) then (64 : ℚ) * exactFallPow q 8 9 else 0) +
      s1.wt * (if 2 ≤ r1.val ∧ (r1.val - 1 + 3 ≤ rS.val ∨ rS.val + 3 ≤ r1.val - 1) then
        (if q ≥ 6 then (8 : ℚ) * exactFallPow (q - 6) 7 9 else 0) else 0) +
      s1.wt * (if 3 ≤ r1.val ∧ (r1.val - 2 + 3 ≤ rS.val ∨ rS.val + 3 ≤ r1.val - 2) then
        (if q ≥ 6 then (64 : ℚ) * exactFallPow (q - 6) 7 9 else 0) else 0) +
      s1.wt * (if q ≥ 16 then ((R5.card * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0) +
      s1.wt * (if q ≥ 21 then ((3 * 64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 else 0) +
      (if r1.val = rS.val + 3 then
        s1.wt * ((if q ≥ 6 then (8 : ℚ) * exactFallPow (q - 6) 7 9 else 0) +
                 (if q ≥ 16 then ((64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0) +
                 (if rS.val ≤ 11 then (21 / 8 : ℚ) else 168) * exactFallPow (q - 16) 5 9)
      else 0) +
      (if r1.val = rS.val + 4 then
        s1.wt * ((if q ≥ 6 then (64 : ℚ) * exactFallPow (q - 6) 7 9 else 0) +
                 (if q ≥ 16 then ((64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0) +
                 (21 : ℚ) * exactFallPow (q - 16) 5 9)
      else 0) := by
    unfold extendA2; dsimp only
    simp only [List.map_append, List.sum_append]
    refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · -- Branch 1
      simp only [List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
      refine (list_map_const_sum _ ((64 : ℚ) * (((∏ i ∈ Finset.range 8, (q - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 8)⁻¹))) _ (fun _ _ => by
        refine (list_map_const_sum _ (((∏ i ∈ Finset.range 8, (q - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 8)⁻¹)) _ (fun _ _ => by
          refine (list_map_const_sum _ (s1.wt * (((512 : ℚ) ^ 8)⁻¹ * ((8 : ℚ) ^ (∅ : Finset (Fin q)).card)⁻¹)) _
              (fun _ _ => mkSR2A2_wt ..)).trans ?_
          rw [Finset.length_toList, Finset.card_univ, card_embedding_fin_any, Fintype.card_fin]
          simp only [Finset.card_empty, pow_zero, inv_one, mul_one])).trans ?_
        rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin]; simp only [Nat.cast_ofNat])).trans_le ?_
      rw [List.length_attach, Finset.length_toList]
      have hfp := fallPow_mul_inv_le_exactFallPow (q := q) (k := 8) (by decide) (by omega)
      calc (R1.card : ℚ) * (64 * (((∏ i ∈ Finset.range 8, (q - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 8)⁻¹)))
          = s1.wt * (((R1.card * 64 : Nat) : ℚ) * ((∏ i ∈ Finset.range 8, ((q - i : Nat) : ℚ)) * ((512 : ℚ) ^ 8)⁻¹)) := by push_cast; ring
        _ ≤ s1.wt * (((R1.card * 64 : Nat) : ℚ) * exactFallPow q 8 9) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by positivity)) s1.wt_nonneg
    · -- Branch 2
      split_ifs with hcond
      · simp only [List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
        refine (list_map_const_sum _ (((∏ i ∈ Finset.range 8, (q - s1.W1.card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 8)⁻¹)) _ (fun _ _ => by
          refine (list_map_const_sum _ (s1.wt * (((512 : ℚ) ^ 8)⁻¹ * ((8 : ℚ) ^ (∅ : Finset (Fin q)).card)⁻¹)) _
              (fun _ _ => mkSR2A2_wt ..)).trans ?_
          rw [Finset.length_toList, hcard_emb_sdiff]
          simp only [Finset.card_empty, pow_zero, inv_one, mul_one])).trans_le ?_
        rw [Finset.length_toList, card_nonParentBlks]; simp only [Nat.cast_ofNat]
        have hfp : ((∏ i ∈ Finset.range 8, (q - s1.W1.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 8)⁻¹ ≤ exactFallPow q 8 9 := by
          simpa using hfall_sdiff (W := s1.W1) (c := 0) (k := 8) (Nat.zero_le _) (by decide) (Nat.zero_le _)
        calc (56 : ℚ) * (((∏ i ∈ Finset.range 8, (q - s1.W1.card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 8)⁻¹))
            = s1.wt * (56 * (((∏ i ∈ Finset.range 8, (q - s1.W1.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 8)⁻¹)) := by ring
          _ ≤ s1.wt * (64 * exactFallPow q 8 9) :=
              mul_le_mul_of_nonneg_left (by nlinarith [exactFallPow_nonneg q 8 9]) s1.wt_nonneg
      · simp
    · -- Branch 3
      split_ifs with hcond hq6
      · simp only [List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
        refine (list_map_const_sum _ (((∏ i ∈ Finset.range 7, (q - s1.W1.card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 7)⁻¹)) _ (fun _ _ => by
          refine (list_map_const_sum _ (s1.wt * (((512 : ℚ) ^ 7)⁻¹ * ((8 : ℚ) ^ (∅ : Finset (Fin q)).card)⁻¹)) _
              (fun _ _ => mkSR2A2_wt ..)).trans ?_
          rw [Finset.length_toList, hcard_emb_sdiff]
          simp only [Finset.card_empty, pow_zero, inv_one, mul_one])).trans_le ?_
        rw [Finset.length_toList, card_parentBlks]; simp only [Nat.cast_ofNat]
        have hfp := hfall_sdiff (W := s1.W1) (c := 6) (k := 7) hW1_6 (by decide) hq6
        calc (8 : ℚ) * (((∏ i ∈ Finset.range 7, (q - s1.W1.card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 7)⁻¹))
            = s1.wt * (8 * (((∏ i ∈ Finset.range 7, (q - s1.W1.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 7)⁻¹)) := by ring
          _ ≤ s1.wt * (8 * exactFallPow (q - 6) 7 9) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by norm_num)) s1.wt_nonneg
      · simp only [mul_zero]
        have hemp : (Finset.univ : Finset (Fin 7 ↪ ↥(Finset.univ \ s1.W1 : Finset (Fin q)))).toList = [] := by
          rw [Finset.toList_eq_nil, Finset.eq_empty_iff_forall_notMem]
          intro w _; have hle := Fintype.card_le_of_injective w w.injective
          simp only [Fintype.card_fin, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at hle; omega
        exact le_of_eq (by rw [hfnil _ _ fun _ _ => by rw [hemp]; rfl]; rfl)
      · simp
    · -- Branch 4
      split_ifs with hcond hq6
      · simp only [List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
        refine (list_map_const_sum _ (((∏ i ∈ Finset.range 7, (q - s1.W1.card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 7)⁻¹)) _ (fun _ _ => by
          refine (list_map_const_sum _ (s1.wt * (((512 : ℚ) ^ 7)⁻¹ * ((8 : ℚ) ^ (∅ : Finset (Fin q)).card)⁻¹)) _
              (fun _ _ => mkSR2A2_wt ..)).trans ?_
          rw [Finset.length_toList, hcard_emb_sdiff]
          simp only [Finset.card_empty, pow_zero, inv_one, mul_one])).trans_le ?_
        rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin]; simp only [Nat.cast_ofNat]
        have hfp := hfall_sdiff (W := s1.W1) (c := 6) (k := 7) hW1_6 (by decide) hq6
        calc (64 : ℚ) * (((∏ i ∈ Finset.range 7, (q - s1.W1.card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 7)⁻¹))
            = s1.wt * (64 * (((∏ i ∈ Finset.range 7, (q - s1.W1.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 7)⁻¹)) := by ring
          _ ≤ s1.wt * (64 * exactFallPow (q - 6) 7 9) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by norm_num)) s1.wt_nonneg
      · simp only [mul_zero]
        have hemp : (Finset.univ : Finset (Fin 7 ↪ ↥(Finset.univ \ s1.W1 : Finset (Fin q)))).toList = [] := by
          rw [Finset.toList_eq_nil, Finset.eq_empty_iff_forall_notMem]
          intro w _; have hle := Fintype.card_le_of_injective w w.injective
          simp only [Fintype.card_fin, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at hle; omega
        exact le_of_eq (by rw [hfnil _ _ fun _ _ => by rw [hemp]; rfl]; rfl)
      · simp
    · -- Branch 5
      by_cases hq16 : q ≥ 16
      · simp only [hq16, ↓reduceIte, List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
        refine (list_map_const_sum _ ((64 : ℚ) * (28 * (((∏ i ∈ Finset.range 6, (q - b.Wstar.card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 6)⁻¹)))) _ (fun _ _ => by
          refine (list_map_const_sum _ ((28 : ℚ) * (((∏ i ∈ Finset.range 6, (q - b.Wstar.card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 6)⁻¹))) _ (fun _ _ => by
            refine (list_map_const_sum _ (((∏ i ∈ Finset.range 6, (q - b.Wstar.card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 6)⁻¹)) _ (fun _ _ => by
              refine (list_map_const_sum _ (s1.wt * (((512 : ℚ) ^ 6)⁻¹ * ((8 : ℚ) ^ (∅ : Finset (Fin q)).card)⁻¹)) _
                  (fun _ _ => mkSR2A2_wt ..)).trans ?_
              rw [Finset.length_toList, hcard_emb_sdiff]
              simp only [Finset.card_empty, pow_zero, inv_one, mul_one]; rfl)).trans ?_
            rw [List.length_attach, Finset.length_toList, hL6c]; simp only [Nat.cast_ofNat])).trans ?_
          rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin]; simp only [Nat.cast_ofNat])).trans_le ?_
        rw [List.length_attach, Finset.length_toList]
        have hfp := hfall_sdiff (W := b.Wstar) (c := 16) (k := 6) (le_of_eq hW16.symm) (by decide) hq16
        calc (R5.card : ℚ) * (64 * (28 * (((∏ i ∈ Finset.range 6, (q - b.Wstar.card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 6)⁻¹))))
            = s1.wt * (((R5.card * 64 * 28 : Nat) : ℚ) * (((∏ i ∈ Finset.range 6, (q - b.Wstar.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 6)⁻¹)) := by push_cast; ring
          _ ≤ s1.wt * (((R5.card * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by positivity)) s1.wt_nonneg
      · simp only [hq16, ↓reduceIte, mul_zero]
        have hemp : (Finset.univ : Finset (Fin 6 ↪ ↥(Finset.univ \ b.Wstar : Finset (Fin q)))).toList = [] := by
          rw [Finset.toList_eq_nil, Finset.eq_empty_iff_forall_notMem]
          intro w _; have hle := Fintype.card_le_of_injective w w.injective
          simp only [Fintype.card_fin, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hW16] at hle; omega
        exact le_of_eq (by rw [hfnil _ _ fun _ _ => hfnil _ _ fun _ _ => hfnil _ _ fun _ _ => by rw [hemp]; rfl]; rfl)
    · -- Branch 6
      by_cases hcond : 3 ≤ s1.base.rStar.val ∧ s1.r1.val + 1 = s1.base.rStar.val
      · have hdisj : Disjoint s1.W1 b.Wstar := s1.hW1_disj_near (Or.inr (Or.inl hcond.2))
        have hexcl21 : 21 ≤ exclBoth.card := by
          have := Finset.card_union_of_disjoint hdisj.symm
          dsimp [exclBoth]; rw [this, hW16]; omega
        rw [dif_pos hcond]
        by_cases hq21 : q ≥ 21
        · simp only [hq21, ↓reduceIte, List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
          refine (list_map_const_sum _ ((56 : ℚ) * (((∏ i ∈ Finset.range 5, (q - exclBoth.card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 5)⁻¹))) _ (fun _ _ => by
            refine (list_map_const_sum _ (((∏ i ∈ Finset.range 5, (q - exclBoth.card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 5)⁻¹)) _ (fun _ _ => by
              refine (list_map_const_sum _ (s1.wt * (((512 : ℚ) ^ 5)⁻¹ * ((8 : ℚ) ^ (∅ : Finset (Fin q)).card)⁻¹)) _
                  (fun _ _ => mkSR2A2_wt ..)).trans ?_
              rw [Finset.length_toList, hcard_emb_sdiff]
              simp only [Finset.card_empty, pow_zero, inv_one, mul_one]; rfl)).trans ?_
            rw [List.length_attach, Finset.length_toList, hL5c]; simp only [Nat.cast_ofNat])).trans_le ?_
          rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin]; simp only [Nat.cast_ofNat]
          have hfp := hfall_sdiff (W := exclBoth) (c := 21) (k := 5) hexcl21 (by decide) hq21
          calc (64 : ℚ) * (56 * (((∏ i ∈ Finset.range 5, (q - exclBoth.card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 5)⁻¹)))
              = s1.wt * (((64 * 56 : Nat) : ℚ) * (((∏ i ∈ Finset.range 5, (q - exclBoth.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 5)⁻¹)) := by push_cast; ring
            _ ≤ s1.wt * (((3 * 64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9) := by
                refine mul_le_mul_of_nonneg_left ?_ s1.wt_nonneg
                have := mul_le_mul_of_nonneg_left hfp (by positivity : (0 : ℚ) ≤ ((64 * 56 : Nat) : ℚ))
                push_cast at this ⊢; linarith [exactFallPow_nonneg (q - 21) 5 9]
        · simp only [hq21, ↓reduceIte, mul_zero]
          have hemp : (Finset.univ : Finset (Fin 5 ↪ ↥(Finset.univ \ exclBoth : Finset (Fin q)))).toList = [] := by
            rw [Finset.toList_eq_nil, Finset.eq_empty_iff_forall_notMem]
            intro w _; have hle := Fintype.card_le_of_injective w w.injective
            simp only [Fintype.card_fin, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at hle; omega
          exact le_of_eq (by rw [hfnil _ _ fun _ _ => hfnil _ _ fun _ _ => by rw [hemp]; rfl]; rfl)
      · rw [dif_neg hcond]; simp only [List.map_nil, List.sum_nil]
        refine mul_nonneg s1.wt_nonneg (by split_ifs; positivity [exactFallPow_nonneg (q - 21) 5 9]; norm_num)
    · -- Branch 7a
      by_cases hcond : s1.r1.val = s1.base.rStar.val + 3
      · dsimp only [r1, rS, b]
        simp only [dif_pos hcond, if_pos hcond, List.map_append, List.sum_append]
        by_cases hrS11 : s1.base.rStar.val ≤ 11
        · simp only [hrS11, ↓reduceDIte, ↓reduceIte]
          refine (add_le_add
            (?_ : _ ≤ s1.wt * (if q ≥ 16 then ((56 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0))
            (?_ : _ ≤ s1.wt * ((if q ≥ 6 then (8 : ℚ) * exactFallPow (q - 6) 7 9 else 0) +
                     (if q ≥ 16 then (14 : ℚ) * exactFallPow (q - 16) 6 9 else 0) +
                     (21 / 8 : ℚ) * exactFallPow (q - 16) 5 9))).trans ?_
          · by_cases hq16 : q ≥ 16
            · simp only [hq16, ↓reduceIte, List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
              refine (list_map_const_sum _ ((28 : ℚ) * (((∏ i ∈ Finset.range 6, (q - exclBoth.card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 6)⁻¹))) _ (fun _ _ => by
                refine (list_map_const_sum _ (((∏ i ∈ Finset.range 6, (q - exclBoth.card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 6)⁻¹)) _ (fun _ _ => by
                  refine (list_map_const_sum _ (s1.wt * (((512 : ℚ) ^ 6)⁻¹ * ((8 : ℚ) ^ (∅ : Finset (Fin q)).card)⁻¹)) _
                      (fun _ _ => mkSR2A2_wt ..)).trans ?_
                  rw [Finset.length_toList, hcard_emb_sdiff]
                  simp only [Finset.card_empty, pow_zero, inv_one, mul_one]; rfl)).trans ?_
                rw [List.length_attach, Finset.length_toList, hL6c]; simp only [Nat.cast_ofNat])).trans_le ?_
              rw [Finset.length_toList, card_nonParentBlks]; simp only [Nat.cast_ofNat]
              have hfp := hfall_sdiff (W := exclBoth) (c := 16) (k := 6) hexcl_ge16 (by decide) hq16
              calc (56 : ℚ) * (28 * (((∏ i ∈ Finset.range 6, (q - exclBoth.card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 6)⁻¹)))
                  = s1.wt * (((56 * 28 : Nat) : ℚ) * (((∏ i ∈ Finset.range 6, (q - exclBoth.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 6)⁻¹)) := by push_cast; ring
                _ ≤ s1.wt * (((56 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by positivity)) s1.wt_nonneg
            · simp only [hq16, ↓reduceIte, mul_zero]
              have hemp : (Finset.univ : Finset (Fin 6 ↪ ↥(Finset.univ \ exclBoth : Finset (Fin q)))).toList = [] := by
                rw [Finset.toList_eq_nil, Finset.eq_empty_iff_forall_notMem]
                intro w _; have hle := Fintype.card_le_of_injective w w.injective
                simp only [Fintype.card_fin, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at hle; omega
              exact le_of_eq (by rw [hfnil _ _ fun _ _ => hfnil _ _ fun _ _ => by rw [hemp]; rfl]; rfl)
          · refine (sr2_sum_list_wt_bind (parentBlks s1.b1).toList _ (fun _ => s1.wt) SR2A2.wt
              ((if q ≥ 6 then exactFallPow (q - 6) 7 9 else 0) +
               (if q ≥ 16 then (7 / 4 : ℚ) * exactFallPow (q - 16) 6 9 else 0) +
               (21 / 64 : ℚ) * exactFallPow (q - 16) 5 9)
              (fun b2 _ => sum_addRowWithStarE_wt_le hq s1 ((Finset.card_le_card Finset.sdiff_subset).trans (b.card_starHitsLeaf_le_two _)))).trans_eq ?_
            rw [list_map_const_sum _ s1.wt _ (fun _ _ => rfl), Finset.length_toList, card_parentBlks]; simp only [Nat.cast_ofNat]; split_ifs <;> ring
          · rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ s1.wt_nonneg
            split_ifs <;> push_cast <;> linarith [exactFallPow_nonneg (q - 16) 6 9]
        · simp only [hrS11, ↓reduceDIte, ↓reduceIte]
          have hL5_7 : (Finset.powersetCard 5 (Finset.univ.erase (⟨s1.b1.val % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8))).card = 21 := by
            rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; decide
          refine (add_le_add
            (?_ : _ ≤ s1.wt * (if q ≥ 16 then ((56 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0))
            (?_ : _ ≤ s1.wt * ((168 : ℚ) * exactFallPow (q - 16) 5 9))).trans ?_
          · by_cases hq16 : q ≥ 16
            · simp only [hq16, ↓reduceIte, List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
              refine (list_map_const_sum _ ((28 : ℚ) * (((∏ i ∈ Finset.range 6, (q - exclBoth.card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 6)⁻¹))) _ (fun _ _ => by
                refine (list_map_const_sum _ (((∏ i ∈ Finset.range 6, (q - exclBoth.card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 6)⁻¹)) _ (fun _ _ => by
                  refine (list_map_const_sum _ (s1.wt * (((512 : ℚ) ^ 6)⁻¹ * ((8 : ℚ) ^ (∅ : Finset (Fin q)).card)⁻¹)) _
                      (fun _ _ => mkSR2A2_wt ..)).trans ?_
                  rw [Finset.length_toList, hcard_emb_sdiff]
                  simp only [Finset.card_empty, pow_zero, inv_one, mul_one]; rfl)).trans ?_
                rw [List.length_attach, Finset.length_toList, hL6c]; simp only [Nat.cast_ofNat])).trans_le ?_
              rw [Finset.length_toList, card_nonParentBlks]; simp only [Nat.cast_ofNat]
              have hfp := hfall_sdiff (W := exclBoth) (c := 16) (k := 6) hexcl_ge16 (by decide) hq16
              calc (56 : ℚ) * (28 * (((∏ i ∈ Finset.range 6, (q - exclBoth.card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 6)⁻¹)))
                  = s1.wt * (((56 * 28 : Nat) : ℚ) * (((∏ i ∈ Finset.range 6, (q - exclBoth.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 6)⁻¹)) := by push_cast; ring
                _ ≤ s1.wt * (((56 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by positivity)) s1.wt_nonneg
            · simp only [hq16, ↓reduceIte, mul_zero]
              have hemp : (Finset.univ : Finset (Fin 6 ↪ ↥(Finset.univ \ exclBoth : Finset (Fin q)))).toList = [] := by
                rw [Finset.toList_eq_nil, Finset.eq_empty_iff_forall_notMem]
                intro w _; have hle := Fintype.card_le_of_injective w w.injective
                simp only [Fintype.card_fin, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at hle; omega
              exact le_of_eq (by rw [hfnil _ _ fun _ _ => hfnil _ _ fun _ _ => by rw [hemp]; rfl]; rfl)
          · simp only [List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
            refine (list_map_const_sum _ ((21 : ℚ) * (((∏ i ∈ Finset.range 5, (q - exclBoth.card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 5)⁻¹))) _ (fun _ _ => by
              refine (list_map_const_sum _ (((∏ i ∈ Finset.range 5, (q - exclBoth.card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 5)⁻¹)) _ (fun _ _ => by
                refine (list_map_const_sum _ (s1.wt * (((512 : ℚ) ^ 5)⁻¹ * ((8 : ℚ) ^ (∅ : Finset (Fin q)).card)⁻¹)) _
                    (fun _ _ => mkSR2A2_wt ..)).trans ?_
                rw [Finset.length_toList, hcard_emb_sdiff]
                simp only [Finset.card_empty, pow_zero, inv_one, mul_one]; rfl)).trans ?_
              rw [List.length_attach, Finset.length_toList, hL5_7]; simp only [Nat.cast_ofNat])).trans_le ?_
            rw [Finset.length_toList, card_parentBlks]; simp only [Nat.cast_ofNat]
            by_cases hq16 : q ≥ 16
            · have hfp := hfall_sdiff (W := exclBoth) (c := 16) (k := 5) hexcl_ge16 (by decide) hq16
              calc (8 : ℚ) * (21 * (((∏ i ∈ Finset.range 5, (q - exclBoth.card - i) : Nat) : ℚ) * (s1.wt * ((512 : ℚ) ^ 5)⁻¹)))
                  = s1.wt * (168 * (((∏ i ∈ Finset.range 5, (q - exclBoth.card - i) : Nat) : ℚ) * ((512 : ℚ) ^ 5)⁻¹)) := by ring
                _ ≤ s1.wt * (168 * exactFallPow (q - 16) 5 9) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by norm_num)) s1.wt_nonneg
            · have hz : ∏ i ∈ Finset.range 5, (q - exclBoth.card - i) = 0 :=
                Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 0 < 5)) (by omega)
              rw [hz]; simp only [Nat.cast_zero, zero_mul, mul_zero]; exact mul_nonneg s1.wt_nonneg (mul_nonneg (by norm_num) (exactFallPow_nonneg (q - 16) 5 9))
          · rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ s1.wt_nonneg
            split_ifs <;> push_cast <;> linarith [exactFallPow_nonneg (q - 6) 7 9, exactFallPow_nonneg (q - 16) 6 9]
      · dsimp only [r1, rS, b]; simp only [dif_neg hcond, if_neg hcond, List.map_nil, List.sum_nil, le_refl]
    · -- Branch 7b
      by_cases hcond : s1.r1.val = s1.base.rStar.val + 4
      · dsimp only [r1, rS, b]
        simp only [dif_pos hcond, if_pos hcond]
        refine (sr2_sum_list_wt_bind (Finset.univ : Finset (Fin 64)).toList _ (fun _ => s1.wt) SR2A2.wt
          ((if q ≥ 6 then exactFallPow (q - 6) 7 9 else 0) +
           (if q ≥ 16 then (7 / 4 : ℚ) * exactFallPow (q - 16) 6 9 else 0) +
           (21 / 64 : ℚ) * exactFallPow (q - 16) 5 9)
          (fun b2 _ => sum_addRowWithStarE_wt_le hq s1 (b.card_starHitsLeaf_le_two _))).trans ?_
        rw [list_map_const_sum _ s1.wt _ (fun _ _ => rfl), Finset.length_toList, Finset.card_univ, Fintype.card_fin]; simp only [Nat.cast_ofNat]
        have h1 : (64 : ℚ) * s1.wt * ((if q ≥ 6 then exactFallPow (q - 6) 7 9 else 0) +
            (if q ≥ 16 then (7 / 4 : ℚ) * exactFallPow (q - 16) 6 9 else 0) +
            (21 / 64 : ℚ) * exactFallPow (q - 16) 5 9) =
            s1.wt * ((if q ≥ 6 then (64 : ℚ) * exactFallPow (q - 6) 7 9 else 0) +
            (if q ≥ 16 then (112 : ℚ) * exactFallPow (q - 16) 6 9 else 0) + (21 : ℚ) * exactFallPow (q - 16) 5 9) := by
          split_ifs <;> ring
        rw [h1]; refine mul_le_mul_of_nonneg_left ?_ s1.wt_nonneg
        split_ifs <;> push_cast <;> linarith [exactFallPow_nonneg (q - 16) 6 9]
      · dsimp only [r1, rS, b]; simp only [dif_neg hcond, if_neg hcond, List.map_nil, List.sum_nil, le_refl]
  refine hall.trans ?_
  rw [fExt2A_q_eq hq]
  have h12 : (if q ≥ 12 then ((8 : Nat) : ℚ) * exactFallPow (q - 12) 6 9 else 0) ≥ 0 := by
    split_ifs; positivity [exactFallPow_nonneg (q - 12) 6 9]; norm_num
  have hR12_q : (R1.card : ℚ) + (if 2 ≤ r1.val ∧ (r1.val - 1 + 3 ≤ rS.val ∨ rS.val + 3 ≤ r1.val - 1) then 1 else 0) ≤ 15 := by
    exact_mod_cast hR12_le
  have hR5_q : (R5.card : ℚ) ≤ (if r1.val = rS.val + 3 ∨ r1.val = rS.val + 4 then 2 else 3) := by
    exact_mod_cast hR5_le
  -- Note: when `r1 = rS + 3`, `¬ (r1 - 1 + 3 ≤ rS ∨ rS + 3 ≤ r1 - 1)` (so `br3 = 0`);
  -- when `r1 = rS + 4`, `¬ (r1 - 2 + 3 ≤ rS ∨ rS + 3 ≤ r1 - 2)` (so `br4 = 0`)!
  have hmut3 : r1.val = rS.val + 3 → ¬ (2 ≤ r1.val ∧ (r1.val - 1 + 3 ≤ rS.val ∨ rS.val + 3 ≤ r1.val - 1)) := by omega
  have hmut4 : r1.val = rS.val + 4 → ¬ (3 ≤ r1.val ∧ (r1.val - 2 + 3 ≤ rS.val ∨ rS.val + 3 ≤ r1.val - 2)) := by omega
  have hnn8 := exactFallPow_nonneg q 8 9
  have hnn6 := exactFallPow_nonneg (q - 16) 6 9
  have hnn7 := exactFallPow_nonneg (q - 6) 7 9
  have hnn5 := exactFallPow_nonneg (q - 16) 5 9
  have hsum_le :
      ((R1.card * 64 : Nat) : ℚ) * exactFallPow q 8 9 +
      (if 2 ≤ r1.val ∧ (r1.val - 1 + 3 ≤ rS.val ∨ rS.val + 3 ≤ r1.val - 1) then (64 : ℚ) * exactFallPow q 8 9 else 0) +
      (if 2 ≤ r1.val ∧ (r1.val - 1 + 3 ≤ rS.val ∨ rS.val + 3 ≤ r1.val - 1) then (if q ≥ 6 then (8 : ℚ) * exactFallPow (q - 6) 7 9 else 0) else 0) +
      (if 3 ≤ r1.val ∧ (r1.val - 2 + 3 ≤ rS.val ∨ rS.val + 3 ≤ r1.val - 2) then (if q ≥ 6 then (64 : ℚ) * exactFallPow (q - 6) 7 9 else 0) else 0) +
      (if q ≥ 16 then ((R5.card * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0) +
      (if q ≥ 21 then ((3 * 64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 else 0) +
      (if r1.val = rS.val + 3 then
        ((if q ≥ 6 then (8 : ℚ) * exactFallPow (q - 6) 7 9 else 0) +
         (if q ≥ 16 then ((64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0) +
         (if rS.val ≤ 11 then (21 / 8 : ℚ) else 168) * exactFallPow (q - 16) 5 9) else 0) +
      (if r1.val = rS.val + 4 then
        ((if q ≥ 6 then (64 : ℚ) * exactFallPow (q - 6) 7 9 else 0) +
         (if q ≥ 16 then ((64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0) +
         (21 : ℚ) * exactFallPow (q - 16) 5 9) else 0) ≤
      (((15 * 64 : Nat) : ℚ) * exactFallPow q 8 9 +
       (if q ≥ 16 then ((3 * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0) +
       (if q ≥ 21 then ((3 * 64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 else 0) +
       ((if q ≥ 6 then ((72 : Nat) : ℚ) * exactFallPow (q - 6) 7 9 else 0) +
        (if q ≥ 12 then ((8 : Nat) : ℚ) * exactFallPow (q - 12) 6 9 else 0))) +
      (if r1.val = rS.val + 3 then (if rS.val ≤ 11 then (21 / 8 : ℚ) else 168) * exactFallPow (q - 16) 5 9
       else if r1.val = rS.val + 4 then (21 : ℚ) * exactFallPow (q - 16) 5 9 else 0) := by
    dsimp only [r1, rS, b] at *
    by_cases h3 : s1.r1.val = s1.base.rStar.val + 3
    · have h4 : s1.r1.val ≠ s1.base.rStar.val + 4 := by omega
      have hm3 := hmut3 h3
      have hR5' : (R5.card : ℚ) ≤ 2 := by simpa [h3] using hR5_q
      simp only [if_pos h3, if_neg h4, if_neg hm3]
      have hfar : ((R1.card * 64 : Nat) : ℚ) * exactFallPow q 8 9 ≤ ((15 * 64 : Nat) : ℚ) * exactFallPow q 8 9 := by
        have : (R1.card : ℚ) ≤ 15 := by simpa [hm3] using hR12_q
        push_cast; nlinarith
      have hnear : (if q ≥ 16 then ((R5.card * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0) +
          (if q ≥ 16 then ((64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0) ≤
          (if q ≥ 16 then ((3 * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0) := by
        split_ifs; · push_cast; nlinarith
        · norm_num
      have hnc4 : ¬ (3 ≤ s1.r1.val ∧ (s1.r1.val - 2 + 3 ≤ s1.base.rStar.val ∨ s1.base.rStar.val + 3 ≤ s1.r1.val - 2)) := by omega
      have h7 : (if q ≥ 6 then (8 : ℚ) * exactFallPow (q - 6) 7 9 else 0) ≤
          (if q ≥ 6 then ((72 : Nat) : ℚ) * exactFallPow (q - 6) 7 9 else 0) := by
        split_ifs <;> push_cast <;> linarith
      have hbody : ((R1.card * 64 : Nat) : ℚ) * exactFallPow q 8 9 +
          (if q ≥ 16 then ((R5.card * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0) +
          (if q ≥ 21 then ((3 * 64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 else 0) +
          (if q ≥ 6 then (8 : ℚ) * exactFallPow (q - 6) 7 9 else 0) +
          (if q ≥ 16 then ((64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0) ≤
          (((15 * 64 : Nat) : ℚ) * exactFallPow q 8 9 +
           (if q ≥ 16 then ((3 * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0) +
           (if q ≥ 21 then ((3 * 64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 else 0)) +
          ((if q ≥ 6 then ((72 : Nat) : ℚ) * exactFallPow (q - 6) 7 9 else 0) +
           (if q ≥ 12 then ((8 : Nat) : ℚ) * exactFallPow (q - 12) 6 9 else 0)) := by linarith
      simp only [if_neg hnc4, add_zero]
      calc (((R1.card * 64 : Nat) : ℚ) * exactFallPow q 8 9 +
              (if q ≥ 16 then ((R5.card * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0) +
              (if q ≥ 21 then ((3 * 64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 else 0)) +
            (((if q ≥ 6 then (8 : ℚ) * exactFallPow (q - 6) 7 9 else 0) +
              (if q ≥ 16 then ((64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0)) +
             (if s1.base.rStar.val ≤ 11 then (21 / 8 : ℚ) else 168) * exactFallPow (q - 16) 5 9)
          = (((R1.card * 64 : Nat) : ℚ) * exactFallPow q 8 9 +
             (if q ≥ 16 then ((R5.card * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0) +
             (if q ≥ 21 then ((3 * 64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 else 0) +
             (if q ≥ 6 then (8 : ℚ) * exactFallPow (q - 6) 7 9 else 0) +
             (if q ≥ 16 then ((64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0)) +
            (if s1.base.rStar.val ≤ 11 then (21 / 8 : ℚ) else 168) * exactFallPow (q - 16) 5 9 := by ring
        _ ≤ _ := add_le_add hbody (le_refl _)
    · by_cases h4 : s1.r1.val = s1.base.rStar.val + 4
      · have hm4 := hmut4 h4
        have hR5' : (R5.card : ℚ) ≤ 2 := by simpa [h4] using hR5_q
        simp only [if_neg h3, if_pos h4, if_neg hm4]
        have hfar : ((R1.card * 64 : Nat) : ℚ) * exactFallPow q 8 9 +
            (if 2 ≤ r1.val ∧ (r1.val - 1 + 3 ≤ rS.val ∨ rS.val + 3 ≤ r1.val - 1) then (64 : ℚ) * exactFallPow q 8 9 else 0) ≤
            ((15 * 64 : Nat) : ℚ) * exactFallPow q 8 9 := by
          split_ifs at hR12_q ⊢ <;> push_cast <;> nlinarith
        have hnear : (if q ≥ 16 then ((R5.card * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0) +
            (if q ≥ 16 then ((64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0) ≤
            (if q ≥ 16 then ((3 * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0) := by
          split_ifs; · push_cast; nlinarith
          · norm_num
        have h7 : (if 2 ≤ r1.val ∧ (r1.val - 1 + 3 ≤ rS.val ∨ rS.val + 3 ≤ r1.val - 1) then
              (if q ≥ 6 then (8 : ℚ) * exactFallPow (q - 6) 7 9 else 0) else 0) +
            (if q ≥ 6 then (64 : ℚ) * exactFallPow (q - 6) 7 9 else 0) ≤
            (if q ≥ 6 then ((72 : Nat) : ℚ) * exactFallPow (q - 6) 7 9 else 0) := by
          split_ifs <;> push_cast <;> linarith
        linarith
      · have hR5' : (R5.card : ℚ) ≤ 3 := by simpa [h3, h4] using hR5_q
        simp only [if_neg h3, if_neg h4]
        have hfar : ((R1.card * 64 : Nat) : ℚ) * exactFallPow q 8 9 +
            (if 2 ≤ r1.val ∧ (r1.val - 1 + 3 ≤ rS.val ∨ rS.val + 3 ≤ r1.val - 1) then (64 : ℚ) * exactFallPow q 8 9 else 0) ≤
            ((15 * 64 : Nat) : ℚ) * exactFallPow q 8 9 := by
          split_ifs at hR12_q ⊢ <;> push_cast <;> nlinarith
        have hnear : (if q ≥ 16 then ((R5.card * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0) ≤
            (if q ≥ 16 then ((3 * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0) := by
          split_ifs; · push_cast; nlinarith
          · norm_num
        have h7 : (if 2 ≤ r1.val ∧ (r1.val - 1 + 3 ≤ rS.val ∨ rS.val + 3 ≤ r1.val - 1) then
              (if q ≥ 6 then (8 : ℚ) * exactFallPow (q - 6) 7 9 else 0) else 0) +
            (if 3 ≤ r1.val ∧ (r1.val - 2 + 3 ≤ rS.val ∨ rS.val + 3 ≤ r1.val - 2) then
              (if q ≥ 6 then (64 : ℚ) * exactFallPow (q - 6) 7 9 else 0) else 0) ≤
            (if q ≥ 6 then ((72 : Nat) : ℚ) * exactFallPow (q - 6) 7 9 else 0) := by
          split_ifs <;> push_cast <;> linarith
        linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_le s1.wt_nonneg
  refine le_trans (le_of_eq ?_) hmul
  split_ifs <;> ring

/-- **Master 2-Step Case-A Weight Bound (`≤ b.wt * (fExt1A * fExt2A)`)** for EVERY `b ∈ baseAList q`! -/
theorem sum_extendA2_of_base_le {q : Nat} (hq : q ≤ 84) (b : SR2Base q) (hA : b.hasTop = false) :
    (((extendA1 b hA).flatMap extendA2).map SR2A2.wt).sum ≤ b.wt * (fExt1A_q q * fExt2A_q q) := by
  classical
  have hstep : ∀ s1 ∈ extendA1 b hA,
      ((extendA2 s1).map SR2A2.wt).sum ≤
        s1.wt * fExt2A_q q +
        s1.wt * (if s1.r1.val = b.rStar.val + 3 then
                   (if b.rStar.val ≤ 11 then (21 / 8 : ℚ) else 168) * exactFallPow (q - 16) 5 9
                 else if s1.r1.val = b.rStar.val + 4 then
                   (21 : ℚ) * exactFallPow (q - 16) 5 9
                 else 0) := fun s1 hs1 => by
    have hbase : s1.base = b := by
      unfold extendA1 at hs1
      simp only [List.mem_append, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at hs1
      rcases hs1 with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ <;> rfl
    have h := sum_extendA2_wt_le hq s1
    rw [hbase] at h; linarith
  have hsplit : ∀ (L : List (SR2A1 q)), (∀ s1 ∈ L, s1 ∈ extendA1 b hA) →
      ((L.flatMap extendA2).map SR2A2.wt).sum ≤
        (L.map SR2A1.wt).sum * fExt2A_q q +
        (L.map fun s1 => s1.wt *
          (if s1.r1.val = b.rStar.val + 3 then
             (if b.rStar.val ≤ 11 then (21 / 8 : ℚ) else 168) * exactFallPow (q - 16) 5 9
           else if s1.r1.val = b.rStar.val + 4 then
             (21 : ℚ) * exactFallPow (q - 16) 5 9
           else 0)).sum := by
    intro L hsub
    induction L with
    | nil => simp
    | cons s1 tl ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, add_mul]
      have h1 := hstep s1 (hsub s1 (List.mem_cons_self ..))
      have h2 := ih fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      linarith
  have hmain := hsplit (extendA1 b hA) (fun _ h => h)
  -- Compute exact `farRows.card` and bound the extra sum!
  set farR := rowsPos.filter fun r : Fin R_MID => r.val + 3 ≤ b.rStar.val ∨ b.rStar.val + 3 ≤ r.val
  have hW16 : b.Wstar.card = 16 := b.hWstar_card.1 hA
  have hfp8 := fallPow_mul_inv_le_exactFallPow (q := q) (k := 8) (by decide) (by omega)
  have hrow_wt : ∀ (r1 : Fin R_MID),
      (((Finset.univ : Finset (Fin 64)).toList.flatMap fun b1 =>
        (Finset.univ : Finset (Fin 8 ↪ Fin q)).toList.map fun _ => ((512 : ℚ) ^ (b.mTot + 8))⁻¹)).sum ≤
      b.wt * ((64 : ℚ) * exactFallPow q 8 9) := fun _ => by
    simp only [list_sum_flatMap, List.map_flatMap, List.map_map, Function.comp_def]
    rw [list_map_const_sum _ _ _ (fun _ _ => by
      rw [list_map_const_sum _ _ _ (fun _ _ => rfl), Finset.length_toList, Finset.card_univ, card_embedding_fin_any, Fintype.card_fin]),
      Finset.length_toList, Finset.card_univ, Fintype.card_fin, SR2Base.wt, pow_add, mul_inv]
    calc (64 : ℚ) * (((∏ i ∈ Finset.range 8, (q - i) : Nat) : ℚ) * (((512 : ℚ) ^ b.mTot)⁻¹ * ((512 : ℚ) ^ 8)⁻¹))
        = ((512 : ℚ) ^ b.mTot)⁻¹ * (64 * ((∏ i ∈ Finset.range 8, ((q - i : Nat) : ℚ)) * ((512 : ℚ) ^ 8)⁻¹)) := by push_cast; ring
      _ ≤ ((512 : ℚ) ^ b.mTot)⁻¹ * (64 * exactFallPow q 8 9) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp8 (by norm_num)) (by positivity)
  -- For `b.rStar.val ≥ 13`: NO `r1` in `extendA1` has `r1 = rS + 3` or `rS + 4`!
  by_cases hr13 : 13 ≤ b.rStar.val
  · have hzero : ∀ s1 ∈ extendA1 b hA,
        s1.wt * (if s1.r1.val = b.rStar.val + 3 then
          (if b.rStar.val ≤ 11 then (21 / 8 : ℚ) else 168) * exactFallPow (q - 16) 5 9
        else if s1.r1.val = b.rStar.val + 4 then (21 : ℚ) * exactFallPow (q - 16) 5 9 else 0) = 0 := by
      intro s1 _; have hlt := s1.r1.isLt; unfold R_MID at hlt
      rw [if_neg (by omega), if_neg (by omega), mul_zero]
    have hsum0 : ((extendA1 b hA).map fun s1 => s1.wt *
        (if s1.r1.val = b.rStar.val + 3 then
          (if b.rStar.val ≤ 11 then (21 / 8 : ℚ) else 168) * exactFallPow (q - 16) 5 9
        else if s1.r1.val = b.rStar.val + 4 then (21 : ℚ) * exactFallPow (q - 16) 5 9 else 0)).sum = 0 := by
      rw [list_map_const_sum _ 0 _ hzero, mul_zero]
    rw [hsum0, add_zero] at hmain
    exact hmain.trans ((mul_le_mul_of_nonneg_right (sum_extendA1_wt_le hq b hA) (fExt2A_q_nonneg q)).trans_eq (mul_assoc ..))
  · -- `b.rStar.val ≤ 12`: split into `rS ≤ 11` (`farR.card ≤ 13`) and `rS = 12` (`farR.card ≤ 10`)!
    have hfar_card_le : farR.card ≤ if b.rStar.val ≤ 11 then 13 else 10 := by
      have hdec : ∀ r0 : Fin R_MID, r0.val ≤ 12 →
          (rowsPos.filter fun r : Fin R_MID => r.val + 3 ≤ r0.val ∨ r0.val + 3 ≤ r.val).card ≤
          (if r0.val ≤ 11 then 13 else 10) := by decide
      exact hdec b.rStar (by omega)
    -- Bound `(extendA1 b hA).map SR2A1.wt |>.sum` with the tighter `farR.card` (instead of 15)!
    have hA1_tight : ((extendA1 b hA).map SR2A1.wt).sum ≤
        b.wt * (((farR.card : ℚ) * 64) * exactFallPow q 8 9 +
          (if q ≥ 16 then ((3 * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0)) := by
      unfold extendA1; simp only [List.map_append, List.sum_append]; rw [mul_add]
      refine add_le_add ?_ ?_
      · simp only [List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def, SR2A1.wt]
        have h1 : ∀ x ∈ farR.toList.attach,
            ((Finset.univ : Finset (Fin 64)).toList.map fun _ =>
              ((Finset.univ : Finset (Fin 8 ↪ Fin q)).toList.map fun _ => ((512 : ℚ) ^ (b.mTot + 8))⁻¹).sum).sum ≤
            b.wt * ((64 : ℚ) * exactFallPow q 8 9) := fun x _ => by
          simpa only [List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def] using hrow_wt x.1
        have hle_sum : ∀ (L : List {x // x ∈ farR.toList}) (f : _ → ℚ) (c : ℚ),
            (∀ x ∈ L, f x ≤ c) → (L.map f).sum ≤ (L.length : ℚ) * c := fun L f c hf => by
          induction L with
          | nil => simp
          | cons x tl ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
            rw [add_comm ((tl.length : ℚ) * c) c]
            exact add_le_add (hf x (List.mem_cons_self ..)) (ih fun y hy => hf y (List.mem_cons_of_mem _ hy))
        refine (hle_sum _ _ _ h1).trans_eq ?_
        rw [List.length_attach, Finset.length_toList]; ring
      · -- Near branch identical to `sum_extendA1_wt_le`!
        have hnear_card : (rowsPos.filter fun r : Fin R_MID =>
            r.val + 2 = b.rStar.val ∨ r.val + 1 = b.rStar.val ∨ b.rStar.val + 2 = r.val).card ≤ 3 := by
          have h1 : ∀ r0 : Fin R_MID, (rowsPos.filter fun r : Fin R_MID =>
              r.val + 2 = r0.val ∨ r.val + 1 = r0.val ∨ r0.val + 2 = r.val).card ≤ 3 := by decide
          exact h1 b.rStar
        by_cases hq16 : q ≥ 16
        · simp only [hq16, ↓reduceIte, List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def, SR2A1.wt]
          have hcard_emb : (Finset.univ : Finset (Fin 6 ↪ ↥(Finset.univ \ b.Wstar : Finset (Fin q)))).card =
              ∏ i ∈ Finset.range 6, (q - 16 - i) := by
            rw [Finset.card_univ, card_embedding_fin_any, Fintype.card_coe,
                Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hW16]
          have hL6_card : (Finset.powersetCard 6 (Finset.univ : Finset (Fin 8))).card = 28 := by decide
          rw [list_map_const_sum _ _ _ (fun _ _ => by
            rw [list_map_const_sum _ _ _ (fun _ _ => by
              rw [list_map_const_sum _ _ _ (fun _ _ => by
                rw [list_map_const_sum _ _ _ (fun _ _ => rfl), Finset.length_toList, hcard_emb]),
                List.length_attach, Finset.length_toList, hL6_card]),
              Finset.length_toList, Finset.card_univ, Fintype.card_fin]),
            List.length_attach, Finset.length_toList, SR2Base.wt, pow_add, mul_inv]
          have hfp := fallPow_mul_inv_le_exactFallPow (q := q - 16) (k := 6) (by decide) (by omega)
          calc ((rowsPos.filter _).card : ℚ) * (64 * (28 * (((∏ i ∈ Finset.range 6, (q - 16 - i) : Nat) : ℚ) * (((512 : ℚ) ^ b.mTot)⁻¹ * ((512 : ℚ) ^ 6)⁻¹))))
              ≤ 3 * (64 * (28 * (((∏ i ∈ Finset.range 6, (q - 16 - i) : Nat) : ℚ) * (((512 : ℚ) ^ b.mTot)⁻¹ * ((512 : ℚ) ^ 6)⁻¹)))) := by
                have h3 : ((rowsPos.filter fun r : Fin R_MID => r.val + 2 = b.rStar.val ∨ r.val + 1 = b.rStar.val ∨ b.rStar.val + 2 = r.val).card : ℚ) ≤ 3 := by exact_mod_cast hnear_card
                exact mul_le_mul_of_nonneg_right h3 (by positivity)
            _ = ((512 : ℚ) ^ b.mTot)⁻¹ * (((3 * 64 * 28 : Nat) : ℚ) * ((∏ i ∈ Finset.range 6, ((q - 16 - i : Nat) : ℚ)) * ((512 : ℚ) ^ 6)⁻¹)) := by push_cast; ring
            _ ≤ ((512 : ℚ) ^ b.mTot)⁻¹ * (((3 * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by positivity)) (by positivity)
        · simp only [hq16, ↓reduceIte, mul_zero]
          have hemp : (Finset.univ : Finset (Fin 6 ↪ ↥(Finset.univ \ b.Wstar : Finset (Fin q)))).toList = [] := by
            rw [Finset.toList_eq_nil, Finset.eq_empty_iff_forall_notMem]
            intro w _; have hle := Fintype.card_le_of_injective w w.injective
            simp only [Fintype.card_fin, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hW16] at hle; omega
          have hfnil : ∀ {α β : Type} (L : List α) (f : α → List β), (∀ a ∈ L, f a = []) → L.flatMap f = [] := fun L f hf => by
            induction L with | nil => rfl | cons x tl ih => simp [hf x (List.mem_cons_self ..), ih fun y hy => hf y (List.mem_cons_of_mem _ hy)]
          exact le_of_eq (by rw [hfnil _ _ fun _ _ => hfnil _ _ fun _ _ => hfnil _ _ fun _ _ => by rw [hemp]; rfl]; rfl)
    -- Bound the extra sum over `extendA1 b hA`: near branch contributes `0`, and in `farR` at most 1 row is `rS+3` and at most 1 is `rS+4`!
    let exF : Nat → ℚ := fun r =>
      if r = b.rStar.val + 3 then (if b.rStar.val ≤ 11 then (21 / 8 : ℚ) else 168) * exactFallPow (q - 16) 5 9
      else if r = b.rStar.val + 4 then (21 : ℚ) * exactFallPow (q - 16) 5 9 else 0
    have hexF_nn : ∀ r, 0 ≤ exF r := fun r => by
      dsimp [exF]; split_ifs <;> positivity [exactFallPow_nonneg (q - 16) 5 9]
    have hextra_le : ((extendA1 b hA).map fun s1 => s1.wt * exF s1.r1.val).sum ≤
        b.wt * ((64 : ℚ) * exactFallPow q 8 9) *
          ((if b.rStar.val ≤ 11 then (189 / 8 : ℚ) else 168) * exactFallPow (q - 16) 5 9) := by
      unfold extendA1; simp only [List.map_append, List.sum_append]
      -- Near branch contributes `0` since `r1 ∈ {rS-2, rS-1, rS+2}` has `exF r1 = 0`!
      refine (add_le_add ?_ (le_of_eq (List.sum_eq_zero fun y hy => ?_))).trans_eq (add_zero _)
      swap
      · obtain ⟨s1, hs1, rfl⟩ := List.mem_map.mp hy
        simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at hs1
        rcases hs1 with ⟨r1, hr1M, _, _, _, _, _, _, rfl⟩
        have hnear := (Finset.mem_filter.mp (Finset.mem_toList.mp hr1M)).2
        dsimp [exF]; rw [if_neg (by omega), if_neg (by omega), mul_zero]
      -- Far branch: sum over `farR.toList` of `(row wt) * exF r1.val ≤ b.wt * (64 * exactFallPow q 8 9) * ∑ r ∈ farR, exF r.val`!
      simp only [List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def, SR2A1.wt]
      have hper : ∀ x ∈ farR.toList.attach,
          ((Finset.univ : Finset (Fin 64)).toList.map fun _ =>
            ((Finset.univ : Finset (Fin 8 ↪ Fin q)).toList.map fun _ => ((512 : ℚ) ^ (b.mTot + 8))⁻¹ * exF x.1.val).sum).sum ≤
          b.wt * ((64 : ℚ) * exactFallPow q 8 9) * exF x.1.val := fun x _ => by
        have hpull : ((Finset.univ : Finset (Fin 64)).toList.map fun _ =>
            ((Finset.univ : Finset (Fin 8 ↪ Fin q)).toList.map fun _ => ((512 : ℚ) ^ (b.mTot + 8))⁻¹ * exF x.1.val).sum).sum =
            (((Finset.univ : Finset (Fin 64)).toList.flatMap fun _ =>
              (Finset.univ : Finset (Fin 8 ↪ Fin q)).toList.map fun _ => ((512 : ℚ) ^ (b.mTot + 8))⁻¹)).sum * exF x.1.val := by
          simp only [list_sum_flatMap, List.map_map, Function.comp_def]
          rw [list_map_const_sum _ _ _ (fun _ _ => list_map_const_sum _ _ _ (fun _ _ => rfl)),
              list_map_const_sum _ _ _ (fun _ _ => list_map_const_sum _ _ _ (fun _ _ => rfl))]
          ring
        rw [hpull]; exact mul_le_mul_of_nonneg_right (hrow_wt x.1) (hexF_nn x.1.val)
      have hsum_per : ∀ (L : List {x // x ∈ farR.toList}) (f g : {x // x ∈ farR.toList} → ℚ),
          (∀ x ∈ L, f x ≤ g x) → (L.map f).sum ≤ (L.map g).sum := fun L f g hfg => by
        induction L with
        | nil => simp
        | cons x tl ih => simp only [List.map_cons, List.sum_cons]; exact add_le_add (hfg x (List.mem_cons_self ..)) (ih fun y hy => hfg y (List.mem_cons_of_mem _ hy))
      refine (hsum_per _ _ _ hper).trans ?_
      have hfac : (farR.toList.attach.map fun x => b.wt * ((64 : ℚ) * exactFallPow q 8 9) * exF x.1.val).sum =
          b.wt * ((64 : ℚ) * exactFallPow q 8 9) * (∑ r ∈ farR, exF r.val) := by
        have hms : ∀ (c : ℚ) (L : List {x // x ∈ farR.toList}) (f : _ → ℚ), (L.map fun x => c * f x).sum = c * (L.map f).sum := fun c L f => by
          induction L with | nil => simp | cons a tl ih => simp [ih, mul_add]
        rw [hms]; congr 1
        simp only [List.map_attach_eq_pmap, List.pmap_eq_map]
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      rw [hfac]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg b.wt_nonneg (by positivity [exactFallPow_nonneg q 8 9]))
      -- `∑ r ∈ farR, exF r.val ≤ (if b.rStar.val ≤ 11 then 189/8 else 168) * exactFallPow (q-16) 5 9`!
      by_cases hr11 : b.rStar.val ≤ 11
      · simp only [hr11, ↓reduceIte]
        let r3 : Fin R_MID := ⟨b.rStar.val + 3, by unfold R_MID; omega⟩
        let r4 : Fin R_MID := ⟨b.rStar.val + 4, by unfold R_MID; omega⟩
        have h34_ne : r3 ≠ r4 := fun h => by have := congrArg Fin.val h; dsimp [r3, r4] at this; omega
        have hsub : farR.filter (fun r => exF r.val ≠ 0) ⊆ {r3, r4} := by
          intro r hr; have hne := (Finset.mem_filter.mp hr).2
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases e3 : r.val = b.rStar.val + 3
          · left; exact Fin.ext e3
          · by_cases e4 : r.val = b.rStar.val + 4
            · right; exact Fin.ext e4
            · exfalso; apply hne; dsimp [exF]; rw [if_neg e3, if_neg e4]
        calc ∑ r ∈ farR, exF r.val = ∑ r ∈ farR.filter (fun r => exF r.val ≠ 0), exF r.val :=
              (Finset.sum_filter_ne_zero _).symm
          _ ≤ ∑ r ∈ ({r3, r4} : Finset (Fin R_MID)), exF r.val := Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => hexF_nn r.val
          _ = exF r3.val + exF r4.val := Finset.sum_pair h34_ne
          _ = (189 / 8 : ℚ) * exactFallPow (q - 16) 5 9 := by
              dsimp [exF, r3, r4]; simp only [hr11, ↓reduceIte, show b.rStar.val + 4 ≠ b.rStar.val + 3 by omega]; ring
      · have hr12 : b.rStar.val = 12 := by omega
        simp only [hr11, ↓reduceIte]
        let r3 : Fin R_MID := ⟨15, by decide⟩
        have hsub : farR.filter (fun r => exF r.val ≠ 0) ⊆ {r3} := by
          intro r hr; have hne := (Finset.mem_filter.mp hr).2
          have hlt := r.isLt; unfold R_MID at hlt
          simp only [Finset.mem_singleton]
          by_cases e3 : r.val = 15
          · exact Fin.ext e3
          · exfalso; apply hne; dsimp [exF]; rw [hr12, if_neg (by omega), if_neg (by omega)]
        calc ∑ r ∈ farR, exF r.val = ∑ r ∈ farR.filter (fun r => exF r.val ≠ 0), exF r.val :=
              (Finset.sum_filter_ne_zero _).symm
          _ ≤ ∑ r ∈ ({r3} : Finset (Fin R_MID)), exF r.val := Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => hexF_nn r.val
          _ = exF r3.val := Finset.sum_singleton ..
          _ = 168 * exactFallPow (q - 16) 5 9 := by dsimp [exF, r3]; rw [hr12]; simp
    -- Combine `hmain`, `hA1_tight`, `hextra_le`, and `extra_a2_le_two_fExt2A` / `extra_a2_r12_le_five_fExt2A`!
    refine hmain.trans ((add_le_add (mul_le_mul_of_nonneg_right hA1_tight (fExt2A_q_nonneg q)) hextra_le).trans ?_)
    rw [fExt1A_q_eq hq]
    have hnn8 : (0 : ℚ) ≤ exactFallPow q 8 9 := exactFallPow_nonneg q 8 9
    have hf2_nn : (0 : ℚ) ≤ fExt2A_q q := fExt2A_q_nonneg q
    by_cases hr11 : b.rStar.val ≤ 11
    · simp only [hr11, ↓reduceIte] at hfar_card_le ⊢
      have hfc : (farR.card : ℚ) ≤ 13 := by exact_mod_cast hfar_card_le
      have hex := extra_a2_le_two_fExt2A hq
      have h1 : (((farR.card : ℚ) * 64) * exactFallPow q 8 9 +
          (if q ≥ 16 then ((3 * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0)) * fExt2A_q q +
          ((64 : ℚ) * exactFallPow q 8 9) * ((189 / 8 : ℚ) * exactFallPow (q - 16) 5 9) ≤
          (((15 * 64 : Nat) : ℚ) * exactFallPow q 8 9 +
          (if q ≥ 16 then ((3 * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0)) * fExt2A_q q := by
        have hm1 : ((farR.card : ℚ) * 64) * exactFallPow q 8 9 * fExt2A_q q ≤ (13 * 64) * exactFallPow q 8 9 * fExt2A_q q :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfc (by norm_num)) hnn8) hf2_nn
        have hm2 : (64 : ℚ) * exactFallPow q 8 9 * ((189 / 8 : ℚ) * exactFallPow (q - 16) 5 9) ≤
            (64 : ℚ) * exactFallPow q 8 9 * (2 * fExt2A_q q) :=
          mul_le_mul_of_nonneg_left hex (mul_nonneg (by norm_num) hnn8)
        push_cast; linarith
      calc _ = b.wt * ((((farR.card : ℚ) * 64) * exactFallPow q 8 9 +
              (if q ≥ 16 then ((3 * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0)) * fExt2A_q q +
              ((64 : ℚ) * exactFallPow q 8 9) * ((189 / 8 : ℚ) * exactFallPow (q - 16) 5 9)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 b.wt_nonneg
    · simp only [hr11, ↓reduceIte] at hfar_card_le ⊢
      have hfc : (farR.card : ℚ) ≤ 10 := by exact_mod_cast hfar_card_le
      have hex := extra_a2_r12_le_five_fExt2A hq
      have h1 : (((farR.card : ℚ) * 64) * exactFallPow q 8 9 +
          (if q ≥ 16 then ((3 * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0)) * fExt2A_q q +
          ((64 : ℚ) * exactFallPow q 8 9) * (168 * exactFallPow (q - 16) 5 9) ≤
          (((15 * 64 : Nat) : ℚ) * exactFallPow q 8 9 +
          (if q ≥ 16 then ((3 * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0)) * fExt2A_q q := by
        have hm1 : ((farR.card : ℚ) * 64) * exactFallPow q 8 9 * fExt2A_q q ≤ (10 * 64) * exactFallPow q 8 9 * fExt2A_q q :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfc (by norm_num)) hnn8) hf2_nn
        have hm2 : (64 : ℚ) * exactFallPow q 8 9 * (168 * exactFallPow (q - 16) 5 9) ≤
            (64 : ℚ) * exactFallPow q 8 9 * (5 * fExt2A_q q) :=
          mul_le_mul_of_nonneg_left hex (mul_nonneg (by norm_num) hnn8)
        push_cast; linarith
      calc _ = b.wt * ((((farR.card : ℚ) * 64) * exactFallPow q 8 9 +
              (if q ≥ 16 then ((3 * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0)) * fExt2A_q q +
              ((64 : ℚ) * exactFallPow q 8 9) * (168 * exactFallPow (q - 16) 5 9)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 b.wt_nonneg

/-! ### 4. Extraction `exists_extendA2_of_row` & `uc_sr2_a2_bound` -/

/-- Whenever `s1` (`s1.base ∈ baseAList q`) is hit by `pf` and `r2 < s1.r1`
    (`1 ≤ r2`, `r2 ≠ rStar`, `r2 ≠ rStar + 1`) has closed block `b2` (with no closed blocks at `r2 + 1`
    other than possibly `bStar` if `r2 + 1 = rStar` or `{s1.b1}` if `r2 + 1 = s1.r1`),
    some `s2 ∈ extendA2 s1` hits `pf`! -/
theorem exists_extendA2_of_row {q : Nat} (pf : Fin q → HMsgBody)
    (s1 : SR2A1 q) (hbA : s1.base ∈ baseAList q)
    (hb_hit : s1.base.bs.hit (fun ki => (pathToDigits (pf ki.2).path53).1 ki.1))
    (hs1_hit : s1.bs.hit (fun ki => (pathToDigits (pf ki.2).path53).1 ki.1))
    (hWstar_hit : ∀ i ∈ s1.base.Wstar, ∃ b0 ∈ s1.base.bStar, ∃ lf : Fin 8,
      Hit3 (fun u => (pathToDigits (pf u).path53).1) i s1.base.rStar s1.base.hrStar b0 lf)
    (hW1_hit : ∀ i ∈ s1.W1, ∃ lf : Fin 8,
      Hit3 (fun u => (pathToDigits (pf u).path53).1) i s1.r1 s1.hr1 s1.b1 lf)
    (r2 : Fin R_MID) (hr2 : 1 ≤ r2.val) (hr2_lt : r2.val < s1.r1.val)
    (hr2_ne : r2 ≠ s1.base.rStar) (hr2_ne1 : r2.val ≠ s1.base.rStar.val + 1)
    (b2 : Fin 64) (hb2 : ClosedBlock (List.ofFn pf) r2 b2)
    (hcl_rS : closedBlocksAt (List.ofFn pf) s1.base.rStar = s1.base.bStar)
    (hcl_r1 : closedBlocksAt (List.ofFn pf) s1.r1 = {s1.b1})
    (huncl2 : ∀ hr2' : r2.val + 1 < R_MID, r2.val + 1 ≠ s1.base.rStar.val → r2.val + 1 ≠ s1.r1.val →
      closedBlocksAt (List.ofFn pf) ⟨r2.val + 1, hr2'⟩ = ∅) :
    ∃ s2 ∈ extendA2 s1,
      s2.r2 = r2 ∧ s2.b2 = b2 ∧
      s2.we.hit (fun ki => (pathToDigits (pf ki.2).path53).1 ki.1) ∧
      (∀ i ∈ s2.W2, ∃ lf : Fin 8, Hit3 (fun u => (pathToDigits (pf u).path53).1) i r2 hr2 b2 lf) := by
  classical
  set b := s1.base
  set rS := b.rStar
  set r1 := s1.r1
  set pd : Fin q → Fin 17 → Fin 8 := fun u => (pathToDigits (pf u).path53).1
  set g : Fin 17 × Fin q → Fin 8 := fun ki => pd ki.2 ki.1
  set exclBoth : Finset (Fin q) := b.Wstar ∪ s1.W1
  have hr2_pos : r2 ∈ rowsPos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2⟩
  -- Helper: direct witness for leaf `lf` whenever `r2 + 1 ≠ rS` and `r2 + 1 ≠ r1`!
  have hdir_free : r2.val + 1 ≠ rS.val → r2.val + 1 ≠ r1.val →
      ∀ lf : Fin 8, ∃ i : Fin q, Hit3 pd i r2 hr2 b2 lf := fun hneS hne1 lf =>
    closedBlock_direct_of_not_child pf r2 b2 hb2 lf fun hr2' hch => by
      have hm : childBlk b2 lf ∈ closedBlocksAt (List.ofFn pf) ⟨r2.val + 1, hr2'⟩ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
      rw [huncl2 hr2' hneS hne1] at hm; exact Finset.notMem_empty _ hm
  -- Helper: direct witness avoiding `s1.W1` when `r2 + 1 = r1` and `childBlk b2 lf ≠ s1.b1`!
  have hdir_adj1 : r2.val + 1 = r1.val → ∀ lf : Fin 8, childBlk b2 lf ≠ s1.b1 →
      ∃ i : Fin q, i ∉ s1.W1 ∧ Hit3 pd i r2 hr2 b2 lf := fun h1 lf hnc => by
    obtain ⟨i, hi⟩ := closedBlock_direct_of_not_child pf r2 b2 hb2 lf fun hr2' hch => by
      have hre : (⟨r2.val + 1, hr2'⟩ : Fin R_MID) = r1 := Fin.ext h1
      have hm : childBlk b2 lf ∈ closedBlocksAt (List.ofFn pf) r1 := by
        rw [← hre]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
      rw [hcl_r1, Finset.mem_singleton] at hm; exact hnc hm
    refine ⟨i, fun hm1 => ?_, hi⟩
    obtain ⟨lf1, h1hit⟩ := hW1_hit i hm1
    have hre : (⟨r2.val + 1, by have := r1.isLt; omega⟩ : Fin R_MID) = r1 := Fin.ext h1
    have h1hit' : Hit3 pd i ⟨r2.val + 1, by have := r1.isLt; omega⟩ (by dsimp; omega) s1.b1 lf1 := by
      have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r1 → Hit3 pd i r' hr' s1.b1 lf1 := by
        intro r' hr' heq; subst heq; exact h1hit
      exact hcast _ _ hre
    exact hnc (direct_witness_disjoint_from_row_above hi h1hit')
  -- Helper: when `r2 + 2 = r1` and `lf ≠ ⟨b1 / 8⟩`, any `Hit3 pd i r2 hr2 b2 lf` avoids `s1.W1`!
  have hnot1_of_m2 : r2.val + 2 = r1.val → ∀ {i : Fin q} {lf : Fin 8},
      lf ≠ ⟨s1.b1.val / 8, by omega⟩ → Hit3 pd i r2 hr2 b2 lf → i ∉ s1.W1 := fun h2 i lf hne hi hm1 => by
    obtain ⟨lf1, h1hit⟩ := hW1_hit i hm1
    have hidx : (⟨r2.val + 1, by have := r2.isLt; unfold R_MID at *; omega⟩ : Fin 17) =
        ⟨r1.val - 1, by have := r1.isLt; unfold R_MID at *; omega⟩ := Fin.ext (by dsimp; omega)
    have hEq := (hi.2.2).symm.trans ((congrArg (pd i) hidx).trans h1hit.1)
    exact hne hEq
  -- Helper: when `r2 = rS + 2`, any `i ∈ b.Wstar` with `Hit3 pd i r2 hr2 b2 lf` lies in `b.starHitsLeaf ⟨b2 / 8⟩`!
  have hmem_starLeaf : r2.val = rS.val + 2 → ∀ {i : Fin q} {lf : Fin 8},
      i ∈ b.Wstar → Hit3 pd i r2 hr2 b2 lf → i ∈ b.starHitsLeaf ⟨b2.val / 8, by omega⟩ := fun hp2 i lf hiS hhit => by
    have hidx : (⟨rS.val + 1, by have := rS.isLt; unfold R_MID at *; omega⟩ : Fin 17) =
        ⟨r2.val - 1, by have := r2.isLt; unfold R_MID at *; omega⟩ := Fin.ext (by dsimp; omega)
    have hd : g (⟨rS.val + 1, by have := rS.isLt; unfold R_MID at *; omega⟩, i) = ⟨b2.val / 8, by omega⟩ := by
      dsimp [g]; rw [hidx]; exact hhit.1
    exact b.mem_starHitsLeaf_of_hit g (baseAList_Wstar_surj hbA) hb_hit hiS hd
  -- Split on `far_rS` vs `near_rS`!
  by_cases hfarS : r2.val + 3 ≤ rS.val ∨ rS.val + 3 ≤ r2.val
  · -- `far_rS`: split on `r2 + 3 ≤ r1` (Branch 1), `r2 + 1 = r1` (Branches 2 & 3), `r2 + 2 = r1` (Branch 4)!
    by_cases hfar1 : r2.val + 3 ≤ r1.val
    · -- Branch 1
      have hdir := hdir_free (by omega) (by omega)
      let wf : Fin 8 → Fin q := fun lf => (hdir lf).choose
      have hwf : ∀ lf, Hit3 pd (wf lf) r2 hr2 b2 lf := fun lf => (hdir lf).choose_spec
      let w : Fin 8 ↪ Fin q := ⟨wf, fun a c hac => (hit3_inj_same_row (hwf a) (hac ▸ hwf c)).2⟩
      have hr2M : r2 ∈ (rowsPos.filter fun r : Fin R_MID =>
          (r.val + 3 ≤ rS.val ∨ rS.val + 3 ≤ r.val) ∧ r.val + 3 ≤ r1.val).toList :=
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hr2_pos, hfarS, hfar1⟩)
      unfold extendA2; dsimp only
      refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨r2, hr2M⟩, List.mem_attach _ _,
            List.mem_flatMap.mpr ⟨b2, (by simp only [Finset.mem_toList, Finset.mem_univ]),
              List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩))))))), rfl, rfl, ?_, ?_⟩
      · refine ⟨?_, fun c => absurd c.2 (Finset.notMem_empty _)⟩
        dsimp [mkSR2A2]; exact (BarSpec.hit_append _ _ _ _ _).mpr ⟨hs1_hit, fun j => hwf j⟩
      · intro i hi; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact ⟨j, hwf j⟩
    · have hadj : r2.val + 1 = r1.val ∨ r2.val + 2 = r1.val := by omega
      rcases hadj with h1 | h2
      · -- `r2 = r1 - 1`: Branch 2 (`b2 ∉ parentBlks b1`) or Branch 3 (`b2 ∈ parentBlks b1`)!
        have hcond : 2 ≤ r1.val ∧ (r1.val - 1 + 3 ≤ rS.val ∨ rS.val + 3 ≤ r1.val - 1) := by omega
        have hr2_eq : (⟨r1.val - 1, by have := r1.isLt; unfold R_MID at *; omega⟩ : Fin R_MID) = r2 := Fin.ext (by dsimp; omega)
        by_cases hpar : b2 ∈ parentBlks s1.b1
        · -- Branch 3
          let eL := leavesAvoiding1 ⟨s1.b1.val % 8, Nat.mod_lt _ (by decide)⟩
          have hdir : ∀ j : Fin 7, ∃ i : Fin q, i ∉ s1.W1 ∧ Hit3 pd i r2 hr2 b2 (eL j) := fun j =>
            hdir_adj1 h1 (eL j) fun hch =>
              leavesAvoiding1_ne ⟨s1.b1.val % 8, Nat.mod_lt _ (by decide)⟩ j ((childBlk_eq_iff_of_parent hpar (eL j)).mp hch)
          let wf : Fin 7 → ↥(Finset.univ \ s1.W1 : Finset (Fin q)) := fun j =>
            ⟨(hdir j).choose, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hdir j).choose_spec.1⟩⟩
          have hwf : ∀ j, Hit3 pd (wf j).1 r2 hr2 b2 (eL j) := fun j => (hdir j).choose_spec.2
          let w : Fin 7 ↪ ↥(Finset.univ \ s1.W1 : Finset (Fin q)) :=
            ⟨wf, fun a c hac => eL.injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hac ▸ hwf c)).2⟩
          unfold extendA2; dsimp only
          have hcond' : 2 ≤ s1.r1.val ∧ (s1.r1.val - 1 + 3 ≤ s1.base.rStar.val ∨ s1.base.rStar.val + 3 ≤ s1.r1.val - 1) := hcond
          simp only [dif_pos hcond']
          refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨b2, Finset.mem_toList.mpr hpar,
                List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩)))))), hr2_eq, rfl, ?_, ?_⟩
          · refine ⟨?_, fun c => absurd c.2 (Finset.notMem_empty _)⟩
            dsimp [mkSR2A2]; refine (BarSpec.hit_append _ _ _ _ _).mpr ?_
            refine ⟨hs1_hit, fun j => ?_⟩
            have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r2 → Hit3 pd (wf j).1 r' hr' b2 (eL j) := by
              intro r' hr' heq; subst heq; exact hwf j
            dsimp [BarSpec.singleRow, pairBlkEmb]
            exact hcast _ (by dsimp; omega) hr2_eq
          · intro i hi; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact ⟨eL j, hwf j⟩
        · -- Branch 2
          have hdir : ∀ lf : Fin 8, ∃ i : Fin q, i ∉ s1.W1 ∧ Hit3 pd i r2 hr2 b2 lf := fun lf =>
            hdir_adj1 h1 lf (childBlk_ne_of_not_parent hpar lf)
          let wf : Fin 8 → ↥(Finset.univ \ s1.W1 : Finset (Fin q)) := fun lf =>
            ⟨(hdir lf).choose, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hdir lf).choose_spec.1⟩⟩
          have hwf : ∀ lf, Hit3 pd (wf lf).1 r2 hr2 b2 lf := fun lf => (hdir lf).choose_spec.2
          let w : Fin 8 ↪ ↥(Finset.univ \ s1.W1 : Finset (Fin q)) :=
            ⟨wf, fun a c hac => (hit3_inj_same_row (hwf a) (congrArg Subtype.val hac ▸ hwf c)).2⟩
          unfold extendA2; dsimp only
          have hcond' : 2 ≤ s1.r1.val ∧ (s1.r1.val - 1 + 3 ≤ s1.base.rStar.val ∨ s1.base.rStar.val + 3 ≤ s1.r1.val - 1) := hcond
          simp only [dif_pos hcond']
          refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _
                (List.mem_flatMap.mpr ⟨b2, Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpar⟩),
                  List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩))))))), hr2_eq, rfl, ?_, ?_⟩
          · refine ⟨?_, fun c => absurd c.2 (Finset.notMem_empty _)⟩
            dsimp [mkSR2A2]; refine (BarSpec.hit_append _ _ _ _ _).mpr ?_
            refine ⟨hs1_hit, fun j => ?_⟩
            have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r2 → Hit3 pd (wf j).1 r' hr' b2 j := by
              intro r' hr' heq; subst heq; exact hwf j
            dsimp [BarSpec.singleRow, pairBlkEmb]; exact hcast _ (by dsimp; omega) hr2_eq
          · intro i hi; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact ⟨j, hwf j⟩
      · -- `r2 = r1 - 2`: Branch 4
        have hcond : 3 ≤ r1.val ∧ (r1.val - 2 + 3 ≤ rS.val ∨ rS.val + 3 ≤ r1.val - 2) := by omega
        have hr2_eq : (⟨r1.val - 2, by have := r1.isLt; unfold R_MID at *; omega⟩ : Fin R_MID) = r2 := Fin.ext (by dsimp; omega)
        let eL := leavesAvoiding1 ⟨s1.b1.val / 8, by omega⟩
        have hdir0 := hdir_free (by omega) (by omega)
        let wf : Fin 7 → ↥(Finset.univ \ s1.W1 : Finset (Fin q)) := fun j =>
          ⟨(hdir0 (eL j)).choose, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
            hnot1_of_m2 h2 (leavesAvoiding1_ne _ j) (hdir0 (eL j)).choose_spec⟩⟩
        have hwf : ∀ j, Hit3 pd (wf j).1 r2 hr2 b2 (eL j) := fun j => (hdir0 (eL j)).choose_spec
        let w : Fin 7 ↪ ↥(Finset.univ \ s1.W1 : Finset (Fin q)) :=
          ⟨wf, fun a c hac => eL.injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hac ▸ hwf c)).2⟩
        unfold extendA2; dsimp only
        have hcond' : 3 ≤ s1.r1.val ∧ (s1.r1.val - 2 + 3 ≤ s1.base.rStar.val ∨ s1.base.rStar.val + 3 ≤ s1.r1.val - 2) := hcond
        simp only [dif_pos hcond']
        refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨b2, (by simp only [Finset.mem_toList, Finset.mem_univ]),
              List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩))))), hr2_eq, rfl, ?_, ?_⟩
        · refine ⟨?_, fun c => absurd c.2 (Finset.notMem_empty _)⟩
          dsimp [mkSR2A2]; refine (BarSpec.hit_append _ _ _ _ _).mpr ?_
          refine ⟨hs1_hit, fun j => ?_⟩
          have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r2 → Hit3 pd (wf j).1 r' hr' b2 (eL j) := by
            intro r' hr' heq; subst heq; exact hwf j
          dsimp [BarSpec.singleRow, pairBlkEmb]; exact hcast _ (by dsimp; omega) hr2_eq
        · intro i hi; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact ⟨eL j, hwf j⟩
  · -- `near_rS`: `r2 ∈ {rS - 2, rS - 1, rS + 2}`!
    have hnearS : r2.val + 2 = rS.val ∨ r2.val + 1 = rS.val ∨ rS.val + 2 = r2.val := by
      have hne : r2.val ≠ rS.val := fun h => hr2_ne (Fin.ext h); omega
    by_cases hfar1 : r2.val + 3 ≤ r1.val
    · -- Branch 5: `near_rS ∧ far_r1` (`L6 ∈ powersetCard 6 univ`, `univ \ b.Wstar`)!
      have hL6 : ∃ L6 ∈ Finset.powersetCard 6 (Finset.univ : Finset (Fin 8)),
          ∀ lf ∈ L6, ∃ i : ↥(Finset.univ \ b.Wstar : Finset (Fin q)), Hit3 pd i.1 r2 hr2 b2 lf := by
        rcases hnearS with hm2 | hm1 | hp2
        · -- `r2 + 2 = rS`: avoid `bStar.image (· / 8)` (`card ≤ 2`)
          let bad : Finset (Fin 8) := b.bStar.image fun b0 => ⟨b0.val / 8, by omega⟩
          have hbad : bad.card ≤ 2 := Finset.card_image_le.trans (le_of_eq b.hbStar)
          have hgood : 6 ≤ (Finset.univ \ bad).card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
          obtain ⟨L6, hL6sub, hL6card⟩ := Finset.exists_subset_card_eq hgood
          refine ⟨L6, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hL6card⟩, fun lf hlf => ?_⟩
          have hnotbad : lf ∉ bad := (Finset.mem_sdiff.mp (hL6sub hlf)).2
          obtain ⟨i, hi⟩ := hdir_free (by omega) (by omega) lf
          refine ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmS => ?_⟩⟩, hi⟩
          obtain ⟨b0, hb0, lf0, h0⟩ := hWstar_hit i hmS
          have hidx : (⟨r2.val + 1, by have := r2.isLt; unfold R_MID at *; omega⟩ : Fin 17) =
              ⟨rS.val - 1, by have := rS.isLt; unfold R_MID at *; omega⟩ := Fin.ext (by dsimp; omega)
          have hlf_eq : lf = ⟨b0.val / 8, by omega⟩ := (hi.2.2).symm.trans ((congrArg (pd i) hidx).trans h0.1)
          exact hnotbad (Finset.mem_image.mpr ⟨b0, hb0, hlf_eq.symm⟩)
        · -- `r2 + 1 = rS`: avoid `{lf | childBlk b2 lf ∈ bStar}` (`card ≤ 2`)
          let bad : Finset (Fin 8) := Finset.univ.filter fun lf => childBlk b2 lf ∈ b.bStar
          have hbad : bad.card ≤ 2 := by
            calc bad.card = (bad.image (childBlk b2)).card := (Finset.card_image_of_injective _ (fun x y h => by
                  have := congrArg Fin.val h; dsimp [childBlk] at this; exact Fin.ext (by omega))).symm
              _ ≤ b.bStar.card := Finset.card_le_card fun x hx => by
                  obtain ⟨lf, hlf, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp hlf).2
              _ = 2 := b.hbStar
          have hgood : 6 ≤ (Finset.univ \ bad).card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
          obtain ⟨L6, hL6sub, hL6card⟩ := Finset.exists_subset_card_eq hgood
          refine ⟨L6, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hL6card⟩, fun lf hlf => ?_⟩
          have hnotbad : childBlk b2 lf ∉ b.bStar := fun hm =>
            (Finset.mem_sdiff.mp (hL6sub hlf)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
          obtain ⟨i, hi⟩ := closedBlock_direct_of_not_child pf r2 b2 hb2 lf fun hr2' hch => by
            have hre : (⟨r2.val + 1, hr2'⟩ : Fin R_MID) = rS := Fin.ext hm1
            have hm : childBlk b2 lf ∈ closedBlocksAt (List.ofFn pf) rS := by
              rw [← hre]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
            rw [hcl_rS] at hm; exact hnotbad hm
          refine ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmS => ?_⟩⟩, hi⟩
          obtain ⟨b0, hb0, lf0, h0⟩ := hWstar_hit i hmS
          have hre : (⟨r2.val + 1, by have := rS.isLt; omega⟩ : Fin R_MID) = rS := Fin.ext hm1
          have h0' : Hit3 pd i ⟨r2.val + 1, by have := rS.isLt; omega⟩ (by dsimp; omega) b0 lf0 := by
            have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = rS → Hit3 pd i r' hr' b0 lf0 := by
              intro r' hr' heq; subst heq; exact h0
            exact hcast _ _ hre
          exact hnotbad ((direct_witness_disjoint_from_row_above hi h0').symm ▸ hb0)
        · -- `r2 = rS + 2`: at most 2 leaves have `wf lf ∈ b.Wstar` (`starHitsLeaf` card `≤ 2`)
          have hdir := hdir_free (by omega) (by omega)
          let wf : Fin 8 → Fin q := fun lf => (hdir lf).choose
          have hwf : ∀ lf, Hit3 pd (wf lf) r2 hr2 b2 lf := fun lf => (hdir lf).choose_spec
          have hwinj : Function.Injective wf := fun a c hac => (hit3_inj_same_row (hwf a) (hac ▸ hwf c)).2
          let bad : Finset (Fin 8) := Finset.univ.filter fun lf => wf lf ∈ b.Wstar
          have hbad : bad.card ≤ 2 := by
            calc bad.card = (bad.image wf).card := (Finset.card_image_of_injective _ hwinj).symm
              _ ≤ (b.starHitsLeaf ⟨b2.val / 8, by omega⟩).card := Finset.card_le_card fun i hi => by
                  obtain ⟨lf, hlf, rfl⟩ := Finset.mem_image.mp hi
                  exact hmem_starLeaf hp2.symm (Finset.mem_filter.mp hlf).2 (hwf lf)
              _ ≤ 2 := b.card_starHitsLeaf_le_two _
          have hgood : 6 ≤ (Finset.univ \ bad).card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
          obtain ⟨L6, hL6sub, hL6card⟩ := Finset.exists_subset_card_eq hgood
          refine ⟨L6, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hL6card⟩, fun lf hlf => ?_⟩
          have hnotS : wf lf ∉ b.Wstar := fun hm =>
            (Finset.mem_sdiff.mp (hL6sub hlf)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
          exact ⟨⟨wf lf, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotS⟩⟩, hwf lf⟩
      obtain ⟨L6, hL6M, hL6dir⟩ := hL6
      have hL6c : L6.card = 6 := (Finset.mem_powersetCard.mp hL6M).2
      let eL : Fin 6 ↪ Fin 8 := finsetEmbCast L6 hL6c
      let wf : Fin 6 → ↥(Finset.univ \ b.Wstar : Finset (Fin q)) := fun j => (hL6dir (eL j) (finsetEmb_mem L6 _)).choose
      have hwf : ∀ j, Hit3 pd (wf j).1 r2 hr2 b2 (eL j) := fun j => (hL6dir (eL j) (finsetEmb_mem L6 _)).choose_spec
      let w : Fin 6 ↪ ↥(Finset.univ \ b.Wstar : Finset (Fin q)) :=
        ⟨wf, fun a c hac => eL.injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hac ▸ hwf c)).2⟩
      have hr2M : r2 ∈ (rowsPos.filter fun r : Fin R_MID =>
          (r.val + 2 = rS.val ∨ r.val + 1 = rS.val ∨ rS.val + 2 = r.val) ∧ r.val + 3 ≤ r1.val).toList :=
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hr2_pos, hnearS, hfar1⟩)
      unfold extendA2; dsimp only
      refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨r2, hr2M⟩, List.mem_attach _ _,
          List.mem_flatMap.mpr ⟨b2, (by simp only [Finset.mem_toList, Finset.mem_univ]),
            List.mem_flatMap.mpr ⟨⟨L6, Finset.mem_toList.mpr hL6M⟩, List.mem_attach _ _,
              List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩⟩)))), rfl, rfl, ?_, ?_⟩
      · refine ⟨?_, fun c => absurd c.2 (Finset.notMem_empty _)⟩
        dsimp [mkSR2A2]; exact (BarSpec.hit_append _ _ _ _ _).mpr ⟨hs1_hit, fun j => hwf j⟩
      · intro i hi; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact ⟨eL j, hwf j⟩
    · -- `near_rS ∧ ¬ far_r1`: `r2 < r1 ≤ r2 + 2`, `r1 ≠ rS`, `r1 ≠ rS + 1`!
      have hr1_ne : r1.val ≠ rS.val := fun h => s1.hr1_ne (Fin.ext h)
      have hr1_ne1 : r1.val ≠ rS.val + 1 := s1.hr1_ne1
      rcases hnearS with hm2 | hm1 | hp2
      · -- `r2 = rS - 2 ∧ r1 = rS - 1`: Branch 6!
        have hcond : 3 ≤ rS.val ∧ r1.val + 1 = rS.val := by omega
        have hr2_eq : (⟨rS.val - 2, by have := rS.isLt; unfold R_MID at *; omega⟩ : Fin R_MID) = r2 := Fin.ext (by dsimp; omega)
        let bad1 : Finset (Fin 8) := Finset.univ.filter fun lf => childBlk b2 lf = s1.b1
        have hbad1 : bad1.card ≤ 1 := by
          calc bad1.card = (bad1.image (childBlk b2)).card := (Finset.card_image_of_injective _ (fun x y h => by
                have := congrArg Fin.val h; dsimp [childBlk] at this; exact Fin.ext (by omega))).symm
            _ ≤ ({s1.b1} : Finset (Fin 64)).card := Finset.card_le_card fun x hx => by
                obtain ⟨lf, hlf, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hlf).2
            _ = 1 := Finset.card_singleton _
        let badS : Finset (Fin 8) := b.bStar.image fun b0 => ⟨b0.val / 8, by omega⟩
        have hbadS : badS.card ≤ 2 := Finset.card_image_le.trans (le_of_eq b.hbStar)
        have hgood : 5 ≤ (Finset.univ \ (bad1 ∪ badS)).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
          have := Finset.card_union_le bad1 badS; omega
        obtain ⟨L5, hL5sub, hL5c⟩ := Finset.exists_subset_card_eq hgood
        have hL5M : L5 ∈ Finset.powersetCard 5 (Finset.univ : Finset (Fin 8)) :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hL5c⟩
        let eL : Fin 5 ↪ Fin 8 := finsetEmbCast L5 hL5c
        have hdir : ∀ j : Fin 5, ∃ i : ↥(Finset.univ \ exclBoth : Finset (Fin q)), Hit3 pd i.1 r2 hr2 b2 (eL j) := fun j => by
          have hnotu := (Finset.mem_sdiff.mp (hL5sub (finsetEmb_mem L5 (Fin.cast hL5c.symm j)))).2
          have hnc : childBlk b2 (eL j) ≠ s1.b1 := fun h => hnotu (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
          have hns : eL j ∉ badS := fun h => hnotu (Finset.mem_union_right _ h)
          obtain ⟨i, hi_not1, hi⟩ := hdir_adj1 (by omega) (eL j) hnc
          refine ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmU => ?_⟩⟩, hi⟩
          rcases Finset.mem_union.mp hmU with hmS | hm1
          · obtain ⟨b0, hb0, lf0, h0⟩ := hWstar_hit i hmS
            have hidx : (⟨r2.val + 1, by have := r2.isLt; unfold R_MID at *; omega⟩ : Fin 17) =
                ⟨rS.val - 1, by have := rS.isLt; unfold R_MID at *; omega⟩ := Fin.ext (by dsimp; omega)
            have hlf_eq : eL j = ⟨b0.val / 8, by omega⟩ := (hi.2.2).symm.trans ((congrArg (pd i) hidx).trans h0.1)
            exact hns (Finset.mem_image.mpr ⟨b0, hb0, hlf_eq.symm⟩)
          · exact hi_not1 hm1
        let wf : Fin 5 → ↥(Finset.univ \ exclBoth : Finset (Fin q)) := fun j => (hdir j).choose
        have hwf : ∀ j, Hit3 pd (wf j).1 r2 hr2 b2 (eL j) := fun j => (hdir j).choose_spec
        let w : Fin 5 ↪ ↥(Finset.univ \ exclBoth : Finset (Fin q)) :=
          ⟨wf, fun a c hac => eL.injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hac ▸ hwf c)).2⟩
        unfold extendA2; dsimp only
        have hcond' : 3 ≤ s1.base.rStar.val ∧ s1.r1.val + 1 = s1.base.rStar.val := hcond
        simp only [dif_pos hcond']
        refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨b2, (by simp only [Finset.mem_toList, Finset.mem_univ]),
            List.mem_flatMap.mpr ⟨⟨L5, Finset.mem_toList.mpr hL5M⟩, List.mem_attach _ _,
              List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩))), hr2_eq, rfl, ?_, ?_⟩
        · refine ⟨?_, fun c => absurd c.2 (Finset.notMem_empty _)⟩
          dsimp [mkSR2A2]; refine (BarSpec.hit_append _ _ _ _ _).mpr ?_
          refine ⟨hs1_hit, fun j => ?_⟩
          have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r2 → Hit3 pd (wf j).1 r' hr' b2 (eL j) := by
            intro r' hr' heq; subst heq; exact hwf j
          dsimp [BarSpec.singleRow, pairBlkEmb]; exact hcast _ (by dsimp; omega) hr2_eq
        · intro i hi; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact ⟨eL j, hwf j⟩
      · -- `r2 + 1 = rS` impossible with `r2 < r1 < r2 + 3` since `r1 ≠ rS` and `r1 ≠ rS + 1`!
        omega
      · -- `r2 = rS + 2`: either `r1 = rS + 3` (Branch 7a) or `r1 = rS + 4` (Branch 7b)!
        have hr1_cases : r1.val = rS.val + 3 ∨ r1.val = rS.val + 4 := by omega
        have hr2_eq : (⟨rS.val + 2, by have := r1.isLt; unfold R_MID at *; omega⟩ : Fin R_MID) = r2 := Fin.ext (by dsimp; omega)
        rcases hr1_cases with h3 | h4
        · -- Branch 7a (`r1 = rS + 3`)
          by_cases hpar : b2 ∈ parentBlks s1.b1
          · -- `brPar`
            let L7 : Finset (Fin 8) := Finset.univ.erase ⟨s1.b1.val % 8, Nat.mod_lt _ (by decide)⟩
            have hL7 : L7.card = 7 := by simp [L7]
            have hdir7 : ∀ lf ∈ L7, ∃ i : Fin q, i ∉ s1.W1 ∧
                (i ∈ b.Wstar → i ∈ b.starHitsLeaf ⟨b2.val / 8, by omega⟩ \ s1.W1) ∧
                Hit3 pd i r2 hr2 b2 lf := fun lf hlf => by
              have hne : lf ≠ ⟨s1.b1.val % 8, Nat.mod_lt _ (by decide)⟩ := (Finset.mem_erase.mp hlf).1
              obtain ⟨i, hi_not1, hi⟩ := hdir_adj1 (by omega) lf fun hch => hne ((childBlk_eq_iff_of_parent hpar lf).mp hch)
              exact ⟨i, hi_not1, fun hmS => Finset.mem_sdiff.mpr ⟨hmem_starLeaf hp2.symm hmS hi, hi_not1⟩, hi⟩
            by_cases hrS11 : rS.val ≤ 11
            · -- Use `exists_addRowWithStarE`!
              let r2' : Fin R_MID := ⟨rS.val + 2, by have := r1.isLt; unfold R_MID at *; omega⟩
              have hdir7' : ∀ lf ∈ L7, ∃ i : Fin q, i ∉ s1.W1 ∧
                  (i ∈ b.Wstar → i ∈ b.starHitsLeaf ⟨b2.val / 8, by omega⟩ \ s1.W1) ∧
                  Hit3 pd i r2' (by dsimp [r2']; omega) b2 lf := fun lf hlf => by
                obtain ⟨i, h1, h2, h3'⟩ := hdir7 lf hlf
                have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r2 → Hit3 pd i r' hr' b2 lf := by
                  intro r' hr' heq; subst heq; exact h3'
                exact ⟨i, h1, h2, hcast r2' _ hr2_eq⟩
              obtain ⟨s2, hs2M, hs2r, hs2b, hs2hit, hs2W2⟩ :=
                exists_addRowWithStarE pf s1 hs1_hit r2' (by dsimp [r2']; omega) (by dsimp [r2', r1, rS, b] at h3 ⊢; omega)
                  (fun h => by have := congrArg Fin.val h; dsimp [r2', rS, b] at this; omega) (by dsimp [r2', rS, b]; omega)
                  hrS11 rfl (Or.inl h3) b2 L7 hL7 (b.starHitsLeaf ⟨b2.val / 8, by omega⟩ \ s1.W1)
                  (Finset.sdiff_subset.trans (b.starHitsLeaf_sub _))
                  (fun i hi => starHit_disj_s1_of_r2_p2 s1 r2' rfl (Or.inl h3) i fun _ => (Finset.mem_sdiff.mp hi).2)
                  ((Finset.card_le_card Finset.sdiff_subset).trans (b.card_starHitsLeaf_le_two _))
                  hdir7'
              refine ⟨s2, ?_, hs2r.trans hr2_eq, hs2b, hs2hit, fun i hi => ?_⟩
              · unfold extendA2; dsimp only
                refine List.mem_append_left _ (List.mem_append_right _ ?_)
                rw [dif_pos h3]; refine List.mem_append_right _ ?_
                rw [dif_pos hrS11]
                exact List.mem_flatMap.mpr ⟨b2, Finset.mem_toList.mpr hpar, hs2M⟩
              · obtain ⟨lf, hlf⟩ := hs2W2 i hi
                have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r2' → Hit3 pd i r' hr' b2 lf := by
                  intro r' hr' heq; subst heq; exact hlf
                exact ⟨lf, hcast r2 hr2 hr2_eq.symm⟩
            · -- `rS = 12`: `L7` has `7` leaves avoiding `s1.W1`, at most `2` hit `b.Wstar` ⇒ `L5 ⊆ L7`!
              let wf7 : L7 → Fin q := fun lf => (hdir7 lf.1 lf.2).choose
              have hwf7_not1 : ∀ lf : L7, wf7 lf ∉ s1.W1 := fun lf => (hdir7 lf.1 lf.2).choose_spec.1
              have hwf7_sh : ∀ lf : L7, wf7 lf ∈ b.Wstar → wf7 lf ∈ b.starHitsLeaf ⟨b2.val / 8, by omega⟩ \ s1.W1 :=
                fun lf => (hdir7 lf.1 lf.2).choose_spec.2.1
              have hwf7_hit : ∀ lf : L7, Hit3 pd (wf7 lf) r2 hr2 b2 lf.1 := fun lf => (hdir7 lf.1 lf.2).choose_spec.2.2
              have hwf7_inj : Function.Injective wf7 := fun a c hac => Subtype.ext (hit3_inj_same_row (hwf7_hit a) (hac ▸ hwf7_hit c)).2
              let bad : Finset (Fin 8) := L7.filter fun lf => ∃ h : lf ∈ L7, wf7 ⟨lf, h⟩ ∈ b.Wstar
              have hbad : bad.card ≤ 2 := by
                calc bad.card = (bad.attach.image fun x => wf7 ⟨x.1, (Finset.mem_filter.mp x.2).1⟩).card := by
                      rw [Finset.card_image_of_injective bad.attach (fun a c h => Subtype.ext (Subtype.mk.inj (hwf7_inj h))), Finset.card_attach]
                  _ ≤ (b.starHitsLeaf ⟨b2.val / 8, by omega⟩).card := Finset.card_le_card fun i hi => by
                      obtain ⟨⟨lf, hlf⟩, _, rfl⟩ := Finset.mem_image.mp hi
                      exact (Finset.mem_sdiff.mp (hwf7_sh _ (Finset.mem_filter.mp hlf).2.2)).1
                  _ ≤ 2 := b.card_starHitsLeaf_le_two _
              have hgood : 5 ≤ (L7 \ bad).card := by
                rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hL7]; change 5 ≤ 7 - bad.card; omega
              obtain ⟨L5, hL5sub, hL5c⟩ := Finset.exists_subset_card_eq hgood
              have hL5M : L5 ∈ Finset.powersetCard 5 L7 := Finset.mem_powersetCard.mpr ⟨hL5sub.trans Finset.sdiff_subset, hL5c⟩
              let eL : Fin 5 ↪ Fin 8 := finsetEmbCast L5 hL5c
              let wf : Fin 5 → ↥(Finset.univ \ exclBoth : Finset (Fin q)) := fun j =>
                have hmem := hL5sub (finsetEmb_mem L5 _)
                have hL7m := (Finset.mem_sdiff.mp hmem).1
                have hnotB := (Finset.mem_sdiff.mp hmem).2
                ⟨wf7 ⟨eL j, hL7m⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmU => by
                  rcases Finset.mem_union.mp hmU with hmS | hm1
                  · exact hnotB (Finset.mem_filter.mpr ⟨hL7m, hL7m, hmS⟩)
                  · exact hwf7_not1 ⟨eL j, hL7m⟩ hm1⟩⟩
              have hwf : ∀ j, Hit3 pd (wf j).1 r2 hr2 b2 (eL j) := fun j => hwf7_hit _
              let w : Fin 5 ↪ ↥(Finset.univ \ exclBoth : Finset (Fin q)) :=
                ⟨wf, fun a c hac => eL.injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hac ▸ hwf c)).2⟩
              unfold extendA2; dsimp only
              have h3' : s1.r1.val = s1.base.rStar.val + 3 := h3
              have hrS11' : ¬ s1.base.rStar.val ≤ 11 := hrS11
              simp only [dif_pos h3', dif_neg hrS11']
              refine ⟨_, List.mem_append_left _ (List.mem_append_right _
                (List.mem_append_right _
                  (List.mem_flatMap.mpr ⟨b2, Finset.mem_toList.mpr hpar,
                    List.mem_flatMap.mpr ⟨⟨L5, Finset.mem_toList.mpr hL5M⟩, List.mem_attach _ _,
                      List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩))), hr2_eq, rfl, ?_, ?_⟩
              · refine ⟨?_, fun c => absurd c.2 (Finset.notMem_empty _)⟩
                dsimp [mkSR2A2]; refine (BarSpec.hit_append _ _ _ _ _).mpr ?_
                refine ⟨hs1_hit, fun j => ?_⟩
                have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r2 → Hit3 pd (wf j).1 r' hr' b2 (eL j) := by
                  intro r' hr' heq; subst heq; exact hwf j
                dsimp [BarSpec.singleRow, pairBlkEmb]; exact hcast _ (by dsimp; omega) hr2_eq
              · intro i hi; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact ⟨eL j, hwf j⟩
          · -- `brNonPar` (`b2 ∉ parentBlks b1`): ALL 8 leaves avoid `s1.W1`, at most 2 hit `b.Wstar` ⇒ `L6`!
            have hdir8 : ∀ lf : Fin 8, ∃ i : Fin q, i ∉ s1.W1 ∧ Hit3 pd i r2 hr2 b2 lf := fun lf =>
              hdir_adj1 (by omega) lf (childBlk_ne_of_not_parent hpar lf)
            let wf8 : Fin 8 → Fin q := fun lf => (hdir8 lf).choose
            have hwf8_not1 : ∀ lf, wf8 lf ∉ s1.W1 := fun lf => (hdir8 lf).choose_spec.1
            have hwf8_hit : ∀ lf, Hit3 pd (wf8 lf) r2 hr2 b2 lf := fun lf => (hdir8 lf).choose_spec.2
            have hwf8_inj : Function.Injective wf8 := fun a c hac => (hit3_inj_same_row (hwf8_hit a) (hac ▸ hwf8_hit c)).2
            let bad : Finset (Fin 8) := Finset.univ.filter fun lf => wf8 lf ∈ b.Wstar
            have hbad : bad.card ≤ 2 := by
              calc bad.card = (bad.image wf8).card := (Finset.card_image_of_injective _ hwf8_inj).symm
                _ ≤ (b.starHitsLeaf ⟨b2.val / 8, by omega⟩).card := Finset.card_le_card fun i hi => by
                    obtain ⟨lf, hlf, rfl⟩ := Finset.mem_image.mp hi
                    exact hmem_starLeaf hp2.symm (Finset.mem_filter.mp hlf).2 (hwf8_hit lf)
                _ ≤ 2 := b.card_starHitsLeaf_le_two _
            have hgood : 6 ≤ (Finset.univ \ bad).card := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
            obtain ⟨L6, hL6sub, hL6c⟩ := Finset.exists_subset_card_eq hgood
            have hL6M : L6 ∈ Finset.powersetCard 6 (Finset.univ : Finset (Fin 8)) :=
              Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hL6c⟩
            let eL : Fin 6 ↪ Fin 8 := finsetEmbCast L6 hL6c
            let wf : Fin 6 → ↥(Finset.univ \ exclBoth : Finset (Fin q)) := fun j =>
              have hnotB := (Finset.mem_sdiff.mp (hL6sub (finsetEmb_mem L6 _))).2
              ⟨wf8 (eL j), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmU => by
                rcases Finset.mem_union.mp hmU with hmS | hm1
                · exact hnotB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmS⟩)
                · exact hwf8_not1 (eL j) hm1⟩⟩
            have hwf : ∀ j, Hit3 pd (wf j).1 r2 hr2 b2 (eL j) := fun j => hwf8_hit (eL j)
            let w : Fin 6 ↪ ↥(Finset.univ \ exclBoth : Finset (Fin q)) :=
              ⟨wf, fun a c hac => eL.injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hac ▸ hwf c)).2⟩
            unfold extendA2; dsimp only
            have h3' : s1.r1.val = s1.base.rStar.val + 3 := h3
            simp only [dif_pos h3']
            refine ⟨_, List.mem_append_left _ (List.mem_append_right _
              (List.mem_append_left _
                (List.mem_flatMap.mpr ⟨b2, Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpar⟩),
                  List.mem_flatMap.mpr ⟨⟨L6, Finset.mem_toList.mpr hL6M⟩, List.mem_attach _ _,
                    List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩))), hr2_eq, rfl, ?_, ?_⟩
            · refine ⟨?_, fun c => absurd c.2 (Finset.notMem_empty _)⟩
              dsimp [mkSR2A2]; refine (BarSpec.hit_append _ _ _ _ _).mpr ?_
              refine ⟨hs1_hit, fun j => ?_⟩
              have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r2 → Hit3 pd (wf j).1 r' hr' b2 (eL j) := by
                intro r' hr' heq; subst heq; exact hwf j
              dsimp [BarSpec.singleRow, pairBlkEmb]; exact hcast _ (by dsimp; omega) hr2_eq
            · intro i hi; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact ⟨eL j, hwf j⟩
        · -- Branch 7b (`r1 = rS + 4`): `rS ≤ 11` automatically, use `exists_addRowWithStarE`!
          have hrS11 : rS.val ≤ 11 := by have := r1.isLt; unfold R_MID at *; omega
          let r2' : Fin R_MID := ⟨rS.val + 2, by have := r1.isLt; unfold R_MID at *; omega⟩
          let L7 : Finset (Fin 8) := Finset.univ.erase ⟨s1.b1.val / 8, by omega⟩
          have hL7 : L7.card = 7 := by simp [L7]
          have hdir0 := hdir_free (by omega) (by omega)
          have hdir7' : ∀ lf ∈ L7, ∃ i : Fin q, i ∉ s1.W1 ∧
              (i ∈ b.Wstar → i ∈ b.starHitsLeaf ⟨b2.val / 8, by omega⟩) ∧
              Hit3 pd i r2' (by dsimp [r2']; omega) b2 lf := fun lf hlf => by
            obtain ⟨i, hi⟩ := hdir0 lf
            have hne : lf ≠ ⟨s1.b1.val / 8, by omega⟩ := (Finset.mem_erase.mp hlf).1
            have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r2 → Hit3 pd i r' hr' b2 lf := by
              intro r' hr' heq; subst heq; exact hi
            exact ⟨i, hnot1_of_m2 (by omega) hne hi, fun hmS => hmem_starLeaf hp2.symm hmS hi, hcast r2' _ hr2_eq⟩
          obtain ⟨s2, hs2M, hs2r, hs2b, hs2hit, hs2W2⟩ :=
            exists_addRowWithStarE pf s1 hs1_hit r2' (by dsimp [r2']; omega) (by dsimp [r2', r1, rS, b] at h4 ⊢; omega)
              (fun h => by have := congrArg Fin.val h; dsimp [r2', rS, b] at this; omega) (by dsimp [r2', rS, b]; omega)
              hrS11 rfl (Or.inr h4) b2 L7 hL7 (b.starHitsLeaf ⟨b2.val / 8, by omega⟩)
              (b.starHitsLeaf_sub _)
              (fun i _ => starHit_disj_s1_of_r2_p2 s1 r2' rfl (Or.inr h4) i (fun h => by dsimp [r1, rS, b] at h4; omega))
              (b.card_starHitsLeaf_le_two _)
              hdir7'
          refine ⟨s2, ?_, hs2r.trans hr2_eq, hs2b, hs2hit, fun i hi => ?_⟩
          · unfold extendA2; dsimp only
            refine List.mem_append_right _ ?_
            rw [dif_pos h4]
            exact List.mem_flatMap.mpr ⟨b2, (by simp only [Finset.mem_toList, Finset.mem_univ]), hs2M⟩
          · obtain ⟨lf, hlf⟩ := hs2W2 i hi
            have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = r2' → Hit3 pd i r' hr' b2 lf := by
              intro r' hr' heq; subst heq; exact hlf
            exact ⟨lf, hcast r2 hr2 hr2_eq.symm⟩

/-- Sorted triple of `3` distinct natural numbers `{a, b, c}` as `(x0, x1, x2)` with `x0 < x1 < x2`. -/
def sort3 (a b c : Nat) : Nat × Nat × Nat :=
  let u := min a b; let v := max a b
  if c < u then (c, u, v) else if c < v then (u, c, v) else (u, v, c)

theorem sort3_spec {a b c : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let (x0, x1, x2) := sort3 a b c
    x0 < x1 ∧ x1 < x2 ∧ ({x0, x1, x2} : Finset Nat) = {a, b, c} := by
  unfold sort3
  dsimp only
  split_ifs <;> refine ⟨by omega, by omega, ?_⟩ <;> (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; omega)

theorem sort3_eq_of_lt {a b c : Nat} (h1 : a < b) (h2 : b < c) : sort3 a b c = (a, b, c) := by
  unfold sort3; dsimp only; rw [min_eq_left h1.le, max_eq_right h1.le, if_neg (by omega), if_neg (by omega)]

/-- Exact `E_sr2_A2` (`e = 2`) bound: `≤ pSrA * fExt1A * fExt2A * wcSrA2`! -/
theorem uc_sr2_a2_bound (q : Nat) (hq : q ≤ 84) :
    expectedValue (sampleList bodyDist q) (fun P => ind (E_sr2_A2 P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal ((pSrA_q q * fExt1A_q q * fExt2A_q q * wcSrA2_q q : ℚ) : ℝ) := by
  classical
  let listA2 : List (SR2A2 q) :=
    (baseAList q).attach.flatMap fun x => (extendA1 x.1 (baseAList_hasTop_false x.2)).flatMap extendA2
  let packA2 : SR2A2 q → Nat × List GridSeg := fun s =>
    let t := sort3 s.base.rStar.val s.r1.val s.r2.val
    sr2Pack3 t.1 t.2.1 t.2.2
  have hne_all : ∀ s : SR2A2 q,
      s.base.rStar.val ≠ s.r1.val ∧ s.base.rStar.val ≠ s.r2.val ∧ s.r1.val ≠ s.r2.val := fun s =>
    ⟨fun h => s.s1.hr1_ne (Fin.ext h.symm),
     fun h => s.hr2_ne (Fin.ext h.symm),
     by dsimp [SR2A2.r1]; have := s.hr2_lt; omega⟩
  have hpack_valid : ∀ s : SR2A2 q,
      PackValid (packA2 s).1 (packA2 s).2 {s.base.rStar.val, s.r1.val, s.r2.val} 4 4 2 := fun s => by
    have ⟨h1, h2, h3⟩ := hne_all s
    have hsp := sort3_spec h1 h2 h3
    dsimp only [packA2]
    rcases ht : sort3 s.base.rStar.val s.r1.val s.r2.val with ⟨x0, x1, x2⟩
    rw [ht] at hsp; dsimp only at hsp ⊢
    have hmem : ∀ z ∈ ({x0, x1, x2} : Finset Nat), 1 ≤ z ∧ z ≤ 15 := fun z hz => by
      rw [hsp.2.2] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      have := s.base.hrStar; have := s.base.rStar.isLt
      have := s.s1.hr1; have := s.s1.r1.isLt
      have := s.hr2; have := s.r2.isLt; unfold R_MID at *; dsimp [SR2A2.r1, SR2A2.base] at *
      rcases hz with rfl | rfl | rfl <;> omega
    have hpv := sr2Pack3_valid (hmem x0 (by simp)).1 hsp.1 hsp.2.1 (hmem x2 (by simp)).2
    rwa [hsp.2.2] at hpv
  have hpack_bnd : ∀ s : SR2A2 q,
      exactTop1D q (packA2 s).1 * ((packA2 s).2.map (GridSeg.bound q)).prod ≤ wcSrA2_q q := fun s => by
    have ⟨h1, h2, h3⟩ := hne_all s
    have hsp := sort3_spec h1 h2 h3
    dsimp only [packA2]
    rcases ht : sort3 s.base.rStar.val s.r1.val s.r2.val with ⟨x0, x1, x2⟩
    rw [ht] at hsp; dsimp only at hsp ⊢
    have hmem : ∀ z ∈ ({x0, x1, x2} : Finset Nat), 1 ≤ z ∧ z ≤ 15 := fun z hz => by
      rw [hsp.2.2] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      have := s.base.hrStar; have := s.base.rStar.isLt
      have := s.s1.hr1; have := s.s1.r1.isLt
      have := s.hr2; have := s.r2.isLt; unfold R_MID at *; dsimp [SR2A2.r1, SR2A2.base] at *
      rcases hz with rfl | rfl | rfl <;> omega
    exact sr2Pack3_bound q (hmem x0 (by simp)).1 hsp.1 hsp.2.1 (hmem x2 (by simp)).2
  have hE_disj_pack : ∀ s : SR2A2 q,
      ((packA2 s).1 ≠ 0 → ∀ c ∈ s.we.E, (packA2 s).1 + 1 ≤ c.1.val) ∧
      (∀ seg ∈ (packA2 s).2, ∀ c ∈ s.we.E, c ∉ seg.cells q) := fun s => by
    by_cases hE : s.we.E = ∅
    · simp [hE]
    · obtain ⟨c0, hc0⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      have ⟨hrS11, hr2_eq, _, _, hr1_cases⟩ := s.hE_loc c0 hc0
      dsimp [SR2A2.r1, SR2A2.base] at *
      have hsort : sort3 s.base.rStar.val s.r1.val s.r2.val = (s.base.rStar.val, s.r2.val, s.r1.val) := by
        unfold sort3; dsimp [SR2A2.r1, SR2A2.base] at *
        have hlt1 : s.base.rStar.val < s.r1.val := by dsimp [SR2A2.r1, SR2A2.base]; omega
        rw [min_eq_left hlt1.le, max_eq_right hlt1.le, if_neg (by dsimp [SR2A2.r1, SR2A2.base]; omega), if_pos (by dsimp [SR2A2.r1, SR2A2.base]; omega)]
      have hd := sr2Pack3_E_disj (q := q) s.base.hrStar hrS11 hr2_eq s.hr2_lt (by omega)
        (by have := s.r1.isLt; unfold R_MID at *; omega)
      have hpk : packA2 s = sr2Pack3 s.base.rStar.val s.r2.val s.r1.val := by dsimp [packA2]; rw [hsort]
      rw [hpk]
      exact ⟨fun hne c hc => (s.hE_loc c hc).2.2.1 ▸ hd.1 hne,
             fun seg hsm c hc => hd.2 seg hsm c (s.hE_loc c hc).2.2.1⟩
  let indS : SR2A2 q → (Fin 17 → Fin 8) → (Unit → Fin 4) → (Fin 16 → Fin 40) → (Unit → Fin 60) →
      (Fin 17 × Fin q → Fin 8) → (Fin q → Fin 4) → (Fin 16 → Fin q → Fin 40) → (Fin q → Fin 60) → ℚ :=
    fun s td tx tmr ttr g px pmr ptr =>
      let pv := hpack_valid s
      if s.we.hit g ∧
         topSliceOk (packA2 s).1 pv.hnt
           (fun j => td ⟨j.val, by have := pv.hnt; omega⟩) (fun j => tmr ⟨j.val, by have := pv.hnt; omega⟩)
           (fun j i => g (⟨j.val, by have := pv.hnt; omega⟩, i)) (fun j => pmr ⟨j.val, by have := pv.hnt; omega⟩) ∧
         (∀ seg ∈ (packA2 s).2, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
      then (1 : ℚ) else 0
  refine ev_ind_cfun_le_avg_grid E_sr2_A2
    (fun td tx tmr ttr g px pmr ptr =>
      ∃ s ∈ listA2,
        let pv := hpack_valid s
        s.we.hit g ∧
        topSliceOk (packA2 s).1 pv.hnt
          (fun j => td ⟨j.val, by have := pv.hnt; omega⟩) (fun j => tmr ⟨j.val, by have := pv.hnt; omega⟩)
          (fun j i => g (⟨j.val, by have := pv.hnt; omega⟩, i)) (fun j => pmr ⟨j.val, by have := pv.hnt; omega⟩) ∧
        (∀ seg ∈ (packA2 s).2, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr))
    (pSrA_q q * fExt1A_q q * fExt2A_q q * wcSrA2_q q) ?_ ?_
  · rintro pf tg ⟨⟨hall_le, rStar, hrStar_pos, h2, hle1_other, huncl_rStar⟩, hrows3⟩ hcov
    obtain ⟨b, hb_in, hb_r, hb_B, hb_hit, hb_Wstar⟩ := exists_baseA_of_row pf rStar hrStar_pos h2 huncl_rStar
    set rest := (closedRows (List.ofFn pf)).erase rStar
    have hrS_cl : rStar ∈ closedRows (List.ofFn pf) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega)⟩
    have hrest2 : rest.card = 2 := by rw [Finset.card_erase_of_mem hrS_cl, hrows3]
    obtain ⟨r_a, r_b, hr_ab, hrest_eq⟩ := Finset.card_eq_two.mp hrest2
    -- Order `(r_a, r_b)` so `r2 < r1`!
    let r1 : Fin R_MID := if r_a.val < r_b.val then r_b else r_a
    let r2 : Fin R_MID := if r_a.val < r_b.val then r_a else r_b
    have hr2_lt : r2.val < r1.val := by
      dsimp [r1, r2]; split_ifs with h
      · exact h
      · have hne : r_a.val ≠ r_b.val := fun e => hr_ab (Fin.ext e); omega
    have hrest_pair : rest = {r1, r2} := by
      rw [hrest_eq]; dsimp [r1, r2]; split_ifs
      · exact Finset.pair_comm ..
      · rfl
    have hr1_mem : r1 ∈ rest := by rw [hrest_pair]; simp
    have hr2_mem : r2 ∈ rest := by rw [hrest_pair]; simp
    have hr1_ne_rS : r1 ≠ rStar := (Finset.mem_erase.mp hr1_mem).1
    have hr2_ne_rS : r2 ≠ rStar := (Finset.mem_erase.mp hr2_mem).1
    have hr1_cl : (closedBlocksAt (List.ofFn pf) r1).Nonempty := (Finset.mem_filter.mp (Finset.mem_erase.mp hr1_mem).2).2
    have hr2_cl : (closedBlocksAt (List.ofFn pf) r2).Nonempty := (Finset.mem_filter.mp (Finset.mem_erase.mp hr2_mem).2).2
    have hr1_c1 : (closedBlocksAt (List.ofFn pf) r1).card = 1 := by
      have hpos := Finset.card_pos.mpr hr1_cl
      have hle := hle1_other r1 hr1_ne_rS
      omega
    have hr2_c1 : (closedBlocksAt (List.ofFn pf) r2).card = 1 := by
      have hpos := Finset.card_pos.mpr hr2_cl
      have hle := hle1_other r2 hr2_ne_rS
      omega
    obtain ⟨b1, hb1_eq⟩ := Finset.card_eq_one.mp hr1_c1
    obtain ⟨b2, hb2_eq⟩ := Finset.card_eq_one.mp hr2_c1
    have hm1 : b1 ∈ closedBlocksAt (List.ofFn pf) r1 := by rw [hb1_eq]; exact Finset.mem_singleton_self b1
    have hm2 : b2 ∈ closedBlocksAt (List.ofFn pf) r2 := by rw [hb2_eq]; exact Finset.mem_singleton_self b2
    have hb1_cl : ClosedBlock (List.ofFn pf) r1 b1 := (Finset.mem_filter.mp hm1).2
    have hb2_cl : ClosedBlock (List.ofFn pf) r2 b2 := (Finset.mem_filter.mp hm2).2
    have hr1_pos : 1 ≤ r1.val := hb1_cl.1
    have hr2_pos : 1 ≤ r2.val := hb2_cl.1
    have hr1_ne1 : r1.val ≠ rStar.val + 1 := fun h => by
      have hemp := huncl_rStar (by rw [← h]; exact r1.isLt)
      have hre : (⟨rStar.val + 1, by rw [← h]; exact r1.isLt⟩ : Fin R_MID) = r1 := Fin.ext h.symm
      rw [hre] at hemp; exact Finset.Nonempty.ne_empty hr1_cl hemp
    have hr2_ne1 : r2.val ≠ rStar.val + 1 := fun h => by
      have hemp := huncl_rStar (by rw [← h]; exact r2.isLt)
      have hre : (⟨rStar.val + 1, by rw [← h]; exact r2.isLt⟩ : Fin R_MID) = r2 := Fin.ext h.symm
      rw [hre] at hemp; exact Finset.Nonempty.ne_empty hr2_cl hemp
    have hrows_eq : closedRows (List.ofFn pf) = {rStar, r1, r2} := by
      rw [← Finset.insert_erase hrS_cl]; change insert rStar rest = {rStar, r1, r2}; rw [hrest_pair]
    have huncl1 : ∀ hr1' : r1.val + 1 < R_MID, r1.val + 1 ≠ rStar.val →
        closedBlocksAt (List.ofFn pf) ⟨r1.val + 1, hr1'⟩ = ∅ := fun hr1' hne => by
      by_contra hne0
      have hm : (⟨r1.val + 1, hr1'⟩ : Fin R_MID) ∈ closedRows (List.ofFn pf) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.nonempty_iff_ne_empty.mpr hne0⟩
      rw [hrows_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h <;> (have hv := congrArg Fin.val h; dsimp at hv; omega)
    have huncl2 : ∀ hr2' : r2.val + 1 < R_MID, r2.val + 1 ≠ rStar.val → r2.val + 1 ≠ r1.val →
        closedBlocksAt (List.ofFn pf) ⟨r2.val + 1, hr2'⟩ = ∅ := fun hr2' hneS hne1 => by
      by_contra hne0
      have hm : (⟨r2.val + 1, hr2'⟩ : Fin R_MID) ∈ closedRows (List.ofFn pf) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.nonempty_iff_ne_empty.mpr hne0⟩
      rw [hrows_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h <;> (have hv := congrArg Fin.val h; dsimp at hv; omega)
    have hb_Wstar' : ∀ i ∈ b.Wstar, ∃ blk ∈ b.bStar, ∃ lf : Fin 8,
        Hit3 (fun u => (pathToDigits (pf u).path53).1) i b.rStar b.hrStar blk lf := fun i hi => by
      obtain ⟨blk, hblk, lf, hh⟩ := hb_Wstar i hi
      have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val), r' = rStar →
          Hit3 (fun u => (pathToDigits (pf u).path53).1) i r' hr' blk lf := by
        intro r' hr' heq; subst heq; exact hh
      exact ⟨blk, hblk, lf, hcast b.rStar b.hrStar hb_r⟩
    obtain ⟨s1, hs1_in, hs1_r1, hs1_b1, hs1_hit, hs1_W1⟩ :=
      exists_extendA1_of_row pf b hb_in hb_hit (hb_B.trans (congrArg _ hb_r.symm)) hb_Wstar'
        r1 hr1_pos (hb_r.symm ▸ hr1_ne_rS) (by rw [hb_r]; exact hr1_ne1) b1 hb1_cl
        (by rw [hb_r]; exact huncl1)
    have hs1_base : s1.base = b := by
      unfold extendA1 at hs1_in
      simp only [List.mem_append, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at hs1_in
      rcases hs1_in with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ <;> rfl
    have hs1_W1' : ∀ i ∈ s1.W1, ∃ lf : Fin 8,
        Hit3 (fun u => (pathToDigits (pf u).path53).1) i s1.r1 s1.hr1 s1.b1 lf := fun i hi => by
      obtain ⟨lf, hh⟩ := hs1_W1 i hi
      have hcast : ∀ (r' : Fin R_MID) (hr' : 1 ≤ r'.val) (bk : Fin 64), r' = r1 → bk = b1 →
          Hit3 (fun u => (pathToDigits (pf u).path53).1) i r' hr' bk lf := by
        intro r' hr' bk he1 he2; subst he1; subst he2; exact hh
      exact ⟨lf, hcast s1.r1 s1.hr1 s1.b1 hs1_r1 hs1_b1⟩
    obtain ⟨s2, hs2_in, hs2_r2, _, hs2_hit, _⟩ :=
      exists_extendA2_of_row pf s1 (hs1_base.symm ▸ hb_in) (hs1_base.symm ▸ hb_hit) hs1_hit
        (hs1_base.symm ▸ hb_Wstar') hs1_W1'
        r2 hr2_pos (by rw [hs1_r1]; exact hr2_lt) (by rw [hs1_base, hb_r]; exact hr2_ne_rS)
        (by rw [hs1_base, hb_r]; exact hr2_ne1) b2 hb2_cl
        (by rw [hs1_base, hb_r, hb_B]) (by rw [hs1_r1, hs1_b1]; exact hb1_eq)
        (by rw [hs1_base, hb_r, hs1_r1]; exact huncl2)
    have hs2_in_list : s2 ∈ listA2 :=
      List.mem_flatMap.mpr ⟨⟨b, hb_in⟩, List.mem_attach _ _,
        List.mem_flatMap.mpr ⟨s1, hs1_in, hs2_in⟩⟩
    have hs2_s1 : s2.s1 = s1 := by
      unfold extendA2 at hs2_in; dsimp only at hs2_in
      have h_addE : ∀ {r2' hr2' hr2_lt' hr2_ne' hr2_ne1' hrS11' hr2_eq' hr1_cases' b2' L7' hL7' Shit' h1 h2} {u : SR2A2 q},
          u ∈ addRowWithStarE s1 r2' hr2' hr2_lt' hr2_ne' hr2_ne1' hrS11' hr2_eq' hr1_cases' b2' L7' hL7' Shit' h1 h2 →
          u.s1 = s1 := fun hu => by
        unfold addRowWithStarE at hu
        simp only [List.mem_append, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at hu
        rcases hu with (⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩ <;> rfl
      simp only [List.mem_append] at hs2_in
      rcases hs2_in with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7a) | h7b
      · simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at h1
        rcases h1 with ⟨_, _, _, _, _, _, rfl⟩; rfl
      · split_ifs at h2; · simp only [List.mem_flatMap, List.mem_map] at h2; rcases h2 with ⟨_, _, _, _, rfl⟩; rfl
        · simp at h2
      · split_ifs at h3; · simp only [List.mem_flatMap, List.mem_map] at h3; rcases h3 with ⟨_, _, _, _, rfl⟩; rfl
        · simp at h3
      · split_ifs at h4; · simp only [List.mem_flatMap, List.mem_map] at h4; rcases h4 with ⟨_, _, _, _, rfl⟩; rfl
        · simp at h4
      · simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at h5
        rcases h5 with ⟨_, _, _, _, _, _, _, _, rfl⟩; rfl
      · split_ifs at h6
        · simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at h6
          rcases h6 with ⟨_, _, _, _, _, _, rfl⟩; rfl
        · simp at h6
      · by_cases hc7a : s1.r1.val = s1.base.rStar.val + 3
        · rw [dif_pos hc7a] at h7a
          rcases List.mem_append.mp h7a with hnp | hp
          · simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at hnp
            rcases hnp with ⟨_, _, _, _, _, _, rfl⟩; rfl
          · by_cases hr11 : s1.base.rStar.val ≤ 11
            · rw [dif_pos hr11] at hp; obtain ⟨_, _, hu⟩ := List.mem_flatMap.mp hp; exact h_addE hu
            · rw [dif_neg hr11] at hp
              simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at hp
              rcases hp with ⟨_, _, _, _, _, _, rfl⟩; rfl
        · rw [dif_neg hc7a] at h7a; simp at h7a
      · split_ifs at h7b
        · obtain ⟨_, _, hu⟩ := List.mem_flatMap.mp h7b; exact h_addE hu
        · simp at h7b
    have pv := hpack_valid s2
    have hall : ∀ r' : Fin R_MID, (closedBlocksAt (List.ofFn pf) r').Nonempty →
        r'.val ∈ ({s2.base.rStar.val, s2.r1.val, s2.r2.val} : Finset Nat) := fun r' hr' => by
      have hm : r' ∈ closedRows (List.ofFn pf) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩
      rw [hrows_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hm with rfl | rfl | rfl
      · left; exact (congrArg Fin.val (show s2.base.rStar = r' by rw [SR2A2.base, hs2_s1, hs1_base, hb_r])).symm
      · right; left; exact (congrArg Fin.val (show s2.r1 = r1 by rw [SR2A2.r1, hs2_s1, hs1_r1])).symm
      · right; right; exact congrArg Fin.val hs2_r2.symm
    refine ⟨s2, hs2_in_list, hs2_hit, ?_, ?_⟩
    · by_cases h0 : (packA2 s2).1 = 0
      · exact (show ∀ (nt : Nat) (h : nt ≤ 15) f1 f2 f3 f4, nt = 0 → topSliceOk nt h f1 f2 f3 f4 from by rintro _ _ _ _ _ _ rfl; trivial) _ pv.hnt _ _ _ _ h0
      · exact bodyCoveredGT_imp_topSliceOk pf tg (packA2 s2).1 pv.hnt hcov fun r' blk _ hle hcl => by
          have hm := hall r' ⟨blk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl⟩⟩
          have := pv.htop_rows h0 r'.val hm
          omega
    · intro seg hsm
      refine bodyCoveredGT_imp_segSliceGridOk pf tg seg (pv.hseg_leaf_eq seg hsm) hcov fun s hs hs1 blk h1 h2 hcl => ?_
      have hm := hall ⟨s + 1, hs1⟩ ⟨blk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl⟩⟩
      rcases pv.hseg_rows seg hsm (s + 1) hm with h | h <;> omega
  · have hpt : ∀ td tx tmr ttr g px pmr ptr,
        (if ∃ s ∈ listA2,
           let pv := hpack_valid s
           s.we.hit g ∧
           topSliceOk (packA2 s).1 pv.hnt
             (fun j => td ⟨j.val, by have := pv.hnt; omega⟩) (fun j => tmr ⟨j.val, by have := pv.hnt; omega⟩)
             (fun j i => g (⟨j.val, by have := pv.hnt; omega⟩, i)) (fun j => pmr ⟨j.val, by have := pv.hnt; omega⟩) ∧
           (∀ seg ∈ (packA2 s).2, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
         then (1 : ℚ) else 0) ≤
        (listA2.map fun s => indS s td tx tmr ttr g px pmr ptr).sum := by
      intro td tx tmr ttr g px pmr ptr
      split_ifs with hex
      · obtain ⟨s, hs, h1, h2, h3⟩ := hex
        have hval : indS s td tx tmr ttr g px pmr ptr = 1 := if_pos ⟨h1, h2, h3⟩
        rw [← hval]
        exact List.single_le_sum (fun x hx => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; dsimp only [indS]; split_ifs <;> norm_num)
          _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
      · exact List.sum_nonneg fun x hx => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; dsimp [indS]; split_ifs <;> norm_num
    have hsum : ∀ (xs : List (SR2A2 q)),
        avgPi (Fin 17) (Fin 8) (fun td => avgPi Unit (Fin 4) (fun tx => avgPi (Fin 16) (Fin 40) (fun tmr =>
          avgPi Unit (Fin 60) (fun ttr => avgPi (Fin 17 × Fin q) (Fin 8) (fun g => avgPi (Fin q) (Fin 4) (fun px =>
            avgPi (Fin 16) (Fin q → Fin 40) (fun pmr => avgPi (Fin q) (Fin 60) (fun ptr =>
              (xs.map fun s => indS s td tx tmr ttr g px pmr ptr).sum)))))))) ≤
        (xs.map SR2A2.wt).sum * wcSrA2_q q := by
      intro xs
      induction xs with
      | nil => simp [avgPi]
      | cons s tl ih =>
        have pv := hpack_valid s
        have ⟨hE_top, hE_segs⟩ := hE_disj_pack s
        have ⟨h12, h13, h23⟩ := hne_all s
        simp only [List.map_cons, List.sum_cons, add_mul]
        simp_rw [avgPi_add]
        refine add_le_add ?_ ih
        have hok : ∀ seg ∈ (packA2 s).2, seg.okForBars s.we.bs.r s.we.bs.blk := fun seg hsm => by
          have ⟨hiso, hmB, hn1B, hn2B⟩ := pv.hseg_params seg hsm
          refine seg.okForBars_of_total_blocks hiso s.we.bs.r s.we.bs.hr s.we.bs.blk
            (fun a => by
              rcases s.hrow_mem a with ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ <;> rw [hr]
              · exact pv.hseg_rows seg hsm s.base.rStar.val (by simp)
              · exact pv.hseg_rows seg hsm s.r1.val (by simp)
              · exact pv.hseg_rows seg hsm s.r2.val (by simp))
            (fun t => by
              rw [hn2B]
              by_cases ht0 : t = s.base.rStar.val
              · calc (barBlocksAt s.we.bs.r s.we.bs.blk t).card ≤ s.base.bStar.card := Finset.card_le_card fun blk hblk => by
                      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hblk
                      have hta := (Finset.mem_filter.mp ha).2
                      rcases s.hrow_mem a with ⟨_, hm⟩ | ⟨hr1, _⟩ | ⟨hr2, _⟩
                      · exact hm
                      · exfalso; exact h12 (by rw [← ht0, ← hta, hr1])
                      · exfalso; exact h13 (by rw [← ht0, ← hta, hr2])
                  _ = 2 := s.base.hbStar
              · by_cases ht1 : t = s.r1.val
                · calc (barBlocksAt s.we.bs.r s.we.bs.blk t).card ≤ ({s.s1.b1} : Finset (Fin 64)).card := Finset.card_le_card fun blk hblk => by
                        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hblk
                        have hta := (Finset.mem_filter.mp ha).2
                        rcases s.hrow_mem a with ⟨hrS, _⟩ | ⟨_, hb1⟩ | ⟨hr2, _⟩
                        · exfalso; exact ht0 (by rw [← hta, hrS])
                        · exact Finset.mem_singleton.mpr hb1
                        · exfalso; exact h23 (by rw [← ht1, ← hta, hr2])
                    _ ≤ 2 := by simp
                · calc (barBlocksAt s.we.bs.r s.we.bs.blk t).card ≤ ({s.b2} : Finset (Fin 64)).card := Finset.card_le_card fun blk hblk => by
                        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hblk
                        have hta := (Finset.mem_filter.mp ha).2
                        rcases s.hrow_mem a with ⟨hrS, _⟩ | ⟨hr1, _⟩ | ⟨_, hb2⟩
                        · exfalso; exact ht0 (by rw [← hta, hrS])
                        · exfalso; exact ht1 (by rw [← hta, hr1])
                        · exact Finset.mem_singleton.mpr hb2
                    _ ≤ 2 := by simp)
            ?_
          rw [hmB, hn1B]
          let S_all : Finset (Nat × Fin 64) :=
            (s.base.bStar.image fun blk => (s.base.rStar.val, blk)) ∪ {(s.r1.val, s.s1.b1), (s.r2.val, s.b2)}
          calc (Finset.univ.image fun a : Fin s.we.m => ((s.we.bs.r a).val, s.we.bs.blk a)).card
              ≤ S_all.card := Finset.card_le_card fun x hx => by
                  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
                  rcases s.hrow_mem a with ⟨hr, hm⟩ | ⟨hr, hb1⟩ | ⟨hr, hb2⟩
                  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s.we.bs.blk a, hm, Prod.ext (by rw [hr]) rfl⟩)
                  · exact Finset.mem_union_right _ (by simp [hr, hb1])
                  · exact Finset.mem_union_right _ (by simp [hr, hb2])
            _ ≤ (s.base.bStar.image fun blk => (s.base.rStar.val, blk)).card + 2 :=
                  (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_le_two) _)
            _ ≤ s.base.bStar.card + 2 := Nat.add_le_add_right Finset.card_image_le 2
            _ ≤ 4 := by rw [s.base.hbStar]
        have hone := avg_body_bars_extra_segs_le s.we.bs s.we.E s.we.vals s.we.hE_disj (packA2 s).1 pv.hnt
          (fun hne a => by
            rcases s.hrow_mem a with ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ <;> rw [hr]
            · exact pv.htop_rows hne s.base.rStar.val (by simp)
            · exact pv.htop_rows hne s.r1.val (by simp)
            · exact pv.htop_rows hne s.r2.val (by simp))
          hE_top (packA2 s).2 pv.htop_segs pv.hseg_disj pv.hseg_leaf hok hE_segs
        refine (avgPi_mono fun td => avgPi_mono fun tx => avgPi_mono fun tmr => avgPi_mono fun ttr =>
          avgPi_mono fun g => avgPi_mono fun px => avgPi_mono fun pmr => avgPi_mono fun ptr =>
            le_of_eq (if_congr (by simp only [WeightedExtra.hit, and_assoc]) rfl rfl)).trans (hone.trans ?_)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hpack_bnd s) s.wt_nonneg
    have hwt : (listA2.map SR2A2.wt).sum ≤ pSrA_q q * fExt1A_q q * fExt2A_q q := by
      have h1 := sr2_sum_list_wt_bind (baseAList q).attach
        (fun x => (extendA1 x.1 (baseAList_hasTop_false x.2)).flatMap extendA2)
        (fun x => x.1.wt) SR2A2.wt (fExt1A_q q * fExt2A_q q)
        (fun x _ => sum_extendA2_of_base_le hq x.1 (baseAList_hasTop_false x.2))
      have hmap : ((baseAList q).attach.map fun x => x.1.wt) = (baseAList q).map SR2Base.wt := by
        simp only [List.map_attach_eq_pmap, List.pmap_eq_map]
      rw [hmap] at h1
      calc (listA2.map SR2A2.wt).sum ≤ ((baseAList q).map SR2Base.wt).sum * (fExt1A_q q * fExt2A_q q) := h1
        _ ≤ pSrA_q q * (fExt1A_q q * fExt2A_q q) :=
            mul_le_mul_of_nonneg_right (sum_baseAList_wt_le hq) (mul_nonneg (fExt1A_q_nonneg q) (fExt2A_q_nonneg q))
        _ = pSrA_q q * fExt1A_q q * fExt2A_q q := by ring
    exact (avgPi_mono fun td => avgPi_mono fun tx => avgPi_mono fun tmr => avgPi_mono fun ttr =>
      avgPi_mono fun g => avgPi_mono fun px => avgPi_mono fun pmr => avgPi_mono fun ptr =>
        hpt td tx tmr ttr g px pmr ptr).trans
      ((hsum listA2).trans (mul_le_mul_of_nonneg_right hwt (wcSrA2_q_nonneg q)))

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcBridge
