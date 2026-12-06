import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcSR2B

/-!
# `Cubic3S` Upward-Closure Master Bridge (`UcBridge.lean`)

Combines:
* `UcK1.uc_k1_bound`: single closed-block excess `≤ exactUcK1 q`,
* `UcSR3.uc_sr3_bound`: `≥ 3` closed blocks on one row `≤ exactUcSr3 q`,
* `UcSR2Base.uc_sr2_two_bound`, `UcSR2A3.uc_sr2_a_bound`, `UcSR2B.uc_sr2_b_bound`
  → `uc_sr2_bound`: same-row-2 `≤ tSr2_q q`,
* `UcNoSR2.uc_noSR2_bound`: `≥ 2` closed rows with `≤ 1` block/row `≤ exactUcNoSR2 q`,

into `uc_rest_bound`:
`E[ind (E_rest P) * cfun bodyDist bodyCoveredGT P] ≤ ENNReal.ofReal ((exactUcRest q : ℚ) : ℝ)`
for all `q ≤ 84`.

No `sorry`, no `admit`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcBridge

open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Security.CoverGT
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPSound
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UpwardSound
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DirectBridge
open ShrincsGolfCandidate.Lib.VarDecomp
open OracleComp OracleComp.EvalDist
open scoped ENNReal

private theorem exactUcSr2_eq (q : Nat) :
    exactUcSr2 q =
      qAdd (qAdd (pSrA_q q * fSr2A_q q) (pSrB_q q * fSr2B_q q) * qLfRat q)
           (qAdd (tSrA_q q) (tSrB_q q)) := by
  unfold exactUcSr2 tSrA_q tSrB_q pSrA_q pSrB_q fSr2A_q fSr2B_q
    fExt1A_q fExt2A_q fExtB_q wcSrA0_q wcSrA1_q wcSrA2_q wcSrB0_q qLfRat
  rfl

private theorem fSr2A_q_nonneg (q : Nat) : 0 ≤ fSr2A_q q := by
  unfold fSr2A_q
  refine qAdd_nonneg (qAdd_nonneg (qAdd_nonneg (pSrA_q_nonneg q) (pSrB_q_nonneg q))
    (qAdd_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _))
      (by split_ifs; exact mul_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _))
            (qAdd_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _))); norm_num))) ?_
  split_ifs; exact qMulNat_nonneg _ (exactFallPow_nonneg _ _ _); norm_num

private theorem fSr2B_q_nonneg (q : Nat) : 0 ≤ fSr2B_q q := by
  unfold fSr2B_q
  refine qAdd_nonneg (qAdd_nonneg (qAdd_nonneg (pSrA_q_nonneg q) (pSrB_q_nonneg q))
    (qAdd_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _))
      (by split_ifs; exact mul_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _))
            (qAdd_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _))); norm_num))) ?_
  split_ifs; exact qMulNat_nonneg _ (exactFallPow_nonneg _ _ _); norm_num

theorem exactUcSr2_nonneg (q : Nat) : 0 ≤ exactUcSr2 q := by
  rw [exactUcSr2_eq]
  exact qAdd_nonneg
    (mul_nonneg (qAdd_nonneg (mul_nonneg (pSrA_q_nonneg q) (fSr2A_q_nonneg q)) (mul_nonneg (pSrB_q_nonneg q) (fSr2B_q_nonneg q))) (qLfRat_nonneg q))
    (qAdd_nonneg (tSrA_q_nonneg q) (tSrB_q_nonneg q))

theorem exactUcSr3_nonneg (q : Nat) : 0 ≤ exactUcSr3 q := by
  unfold exactUcSr3
  have hwc : 0 ≤ (List.range 14).foldl (fun acc a => max acc (exactTop1D q a * exactSeg1D q (13 - a) true 3 3 3)) 0 :=
    (mul_nonneg (exactTop1D_nonneg q 0) (exactSeg1D_nonneg q 13 true 3 3 3)).trans
      (le_foldl_max_q_elem 14 (fun a => exactTop1D q a * exactSeg1D q (13 - a) true 3 3 3) 0 (k := 0) (by omega))
  have hfext : 0 ≤ qAdd (qMulNat (15 * 64) (exactFallPow q 8 9))
      (if q ≥ 24 then qMulNat (3 * 64 * 56) (exactFallPow (q - 24) 5 9) else 0) :=
    qAdd_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _))
      (by split_ifs; exact qMulNat_nonneg _ (exactFallPow_nonneg _ _ _); norm_num)
  have hqlf : (0 : ℚ) ≤ ((min q 2048 : Nat) : ℚ) / 2048 := by positivity
  refine qAdd_nonneg
    (qAdd_nonneg (mul_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) hqlf)
      (qAdd_nonneg (mul_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) hwc)
        (mul_nonneg (mul_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) hfext) hqlf)))
    (mul_nonneg (qAdd_nonneg
      (by split_ifs
          · exact mul_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _))
              (qAdd_nonneg (qAdd_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)))
                           (qAdd_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _))))
          · norm_num)
      (by split_ifs
          · exact mul_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _))
          · norm_num)) hqlf)

private theorem exactNextOrdNoSR2_nonneg (q kPrev : Nat) : 0 ≤ exactNextOrdNoSR2 q kPrev := by
  unfold exactNextOrdNoSR2
  exact qAdd_nonneg (qAdd_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _))
    (by split_ifs; exact qMulNat_nonneg _ (exactFallPow_nonneg _ _ _); norm_num))
    (qAdd_nonneg (by split_ifs; exact qMulNat_nonneg _ (exactFallPow_nonneg _ _ _); norm_num)
      (by split_ifs; exact qMulNat_nonneg _ (exactFallPow_nonneg _ _ _); norm_num))

theorem exactUcNoSR2_nonneg (q : Nat) : 0 ≤ exactUcNoSR2 q := by
  unfold exactUcNoSR2
  have hc1 : 0 ≤ exactNextOrdNoSR2 q 0 := exactNextOrdNoSR2_nonneg q 0
  have hc2 : 0 ≤ exactNextOrdNoSR2 q 0 * exactNextOrdNoSR2 q 1 := mul_nonneg hc1 (exactNextOrdNoSR2_nonneg q 1)
  have hc3 : 0 ≤ exactNextOrdNoSR2 q 0 * exactNextOrdNoSR2 q 1 * exactNextOrdNoSR2 q 2 := mul_nonneg hc2 (exactNextOrdNoSR2_nonneg q 2)
  have hc4 : 0 ≤ exactNextOrdNoSR2 q 0 * exactNextOrdNoSR2 q 1 * exactNextOrdNoSR2 q 2 * exactNextOrdNoSR2 q 3 := mul_nonneg hc3 (exactNextOrdNoSR2_nonneg q 3)
  have hc5 : 0 ≤ exactNextOrdNoSR2 q 0 * exactNextOrdNoSR2 q 1 * exactNextOrdNoSR2 q 2 * exactNextOrdNoSR2 q 3 * exactNextOrdNoSR2 q 4 :=
    mul_nonneg hc4 (exactNextOrdNoSR2_nonneg q 4)
  have hwc2 : ∀ init, 0 ≤ (List.range 12).foldl (fun acc a => max acc (exactTop1D q a * exactSeg1D q (11 - a) true 2 2 2)) init :=
    fun init => (mul_nonneg (exactTop1D_nonneg q 0) (exactSeg1D_nonneg q 11 true 2 2 2)).trans
      (le_foldl_max_q_elem 12 (fun a => exactTop1D q a * exactSeg1D q (11 - a) true 2 2 2) init (k := 0) (by omega))
  have hwc3 : ∀ init, 0 ≤ (List.range 10).foldl (fun acc a => max acc (exactTop1D q a * exactSeg1D q (9 - a) true 3 3 3)) init :=
    fun init => (mul_nonneg (exactTop1D_nonneg q 0) (exactSeg1D_nonneg q 9 true 3 3 3)).trans
      (le_foldl_max_q_elem 10 (fun a => exactTop1D q a * exactSeg1D q (9 - a) true 3 3 3) init (k := 0) (by omega))
  have hwc4 : ∀ init, 0 ≤ (List.range 8).foldl (fun acc a => max acc (exactTop1D q a * exactSeg1D q (7 - a) true 3 3 3)) init :=
    fun init => (mul_nonneg (exactTop1D_nonneg q 0) (exactSeg1D_nonneg q 7 true 3 3 3)).trans
      (le_foldl_max_q_elem 8 (fun a => exactTop1D q a * exactSeg1D q (7 - a) true 3 3 3) init (k := 0) (by omega))
  have hqlf : (0 : ℚ) ≤ ((min q 2048 : Nat) : ℚ) / 2048 := by positivity
  exact qAdd_nonneg (qAdd_nonneg (mul_nonneg hc2 (hwc2 _)) (mul_nonneg hc3 (hwc3 _)))
                    (qAdd_nonneg (mul_nonneg hc4 (hwc4 _)) (mul_nonneg hc5 hqlf))

/-- Partition of `E_sr2` into `E_sr2_two ∨ (E_sr2_A ∨ E_sr2_B)`. -/
theorem E_sr2_imp_partition {P : List HMsgBody} (h : E_sr2 P) :
    E_sr2_two P ∨ (E_sr2_A P ∨ E_sr2_B P) := by
  classical
  rcases h with ⟨hno3, r0, hr0_ge2⟩
  have hle2 : ∀ r : Fin R_MID, (closedBlocksAt P r).card ≤ 2 := fun r => by
    by_contra hgt; exact hno3 ⟨r, by omega⟩
  have hr0_eq2 : (closedBlocksAt P r0).card = 2 := by have := hle2 r0; omega
  by_cases hother : ∃ r' : Fin R_MID, r' ≠ r0 ∧ (closedBlocksAt P r').card = 2
  · obtain ⟨r', hne, hr'_eq2⟩ := hother
    rcases Nat.lt_or_gt_of_ne (fun heq => hne (Fin.ext heq)) with hlt | hgt
    · exact Or.inl ⟨hle2, r0, r', hlt, hr0_eq2, hr'_eq2⟩
    · exact Or.inl ⟨hle2, r', r0, hgt, hr'_eq2, hr0_eq2⟩
  · push Not at hother
    have hle1 : ∀ r' : Fin R_MID, r' ≠ r0 → (closedBlocksAt P r').card ≤ 1 := fun r' hne => by
      have h1 := hle2 r'; have h2 := hother r' hne; omega
    have hr0_pos : 1 ≤ r0.val := by
      obtain ⟨blk, hblk⟩ := Finset.card_pos.mp (by omega : 0 < (closedBlocksAt P r0).card)
      exact (Finset.mem_filter.mp hblk).2.1
    by_cases htop : ∃ hr1 : r0.val + 1 < R_MID, (closedBlocksAt P ⟨r0.val + 1, hr1⟩).card = 1
    · exact Or.inr (Or.inr ⟨hle2, r0, hr0_pos, hr0_eq2, hle1, htop⟩)
    · refine Or.inr (Or.inl ⟨hle2, r0, hr0_pos, hr0_eq2, hle1, fun hr1 => ?_⟩)
      have hne1 : (⟨r0.val + 1, hr1⟩ : Fin R_MID) ≠ r0 := fun heq => by have := congrArg Fin.val heq; dsimp at this; omega
      have hle := hle1 ⟨r0.val + 1, hr1⟩ hne1
      have hne_one : (closedBlocksAt P ⟨r0.val + 1, hr1⟩).card ≠ 1 := fun hc => htop ⟨hr1, hc⟩
      exact Finset.card_eq_zero.mp (by omega)

/-- **Complete Same-Row-2 Bound (`uc_sr2_bound`)**: `≤ exactUcSr2 q`! -/
theorem uc_sr2_bound (q : Nat) (hq : q ≤ 84) :
    expectedValue (sampleList bodyDist q) (fun P => ind (E_sr2 P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal ((exactUcSr2 q : ℚ) : ℝ) := by
  have htwo_nn : 0 ≤ qAdd (pSrA_q q * fSr2A_q q) (pSrB_q q * fSr2B_q q) * qLfRat q :=
    mul_nonneg (qAdd_nonneg (mul_nonneg (pSrA_q_nonneg q) (fSr2A_q_nonneg q))
      (mul_nonneg (pSrB_q_nonneg q) (fSr2B_q_nonneg q))) (qLfRat_nonneg q)
  have hAB := ev_ind_or_le E_sr2_A E_sr2_B (tSrA_q_nonneg q) (tSrB_q_nonneg q)
    (uc_sr2_a_bound q hq) (uc_sr2_b_bound q hq)
  have hall := ev_ind_or_le E_sr2_two (fun P => E_sr2_A P ∨ E_sr2_B P) htwo_nn
    (qAdd_nonneg (tSrA_q_nonneg q) (tSrB_q_nonneg q)) (uc_sr2_two_bound q hq) hAB
  rw [exactUcSr2_eq]
  exact (ev_ind_mono_cfun fun P hP => E_sr2_imp_partition hP).trans hall

/-- **MASTER `E_rest` UPWARD-CLOSURE BOUND (`uc_rest_bound`)**:
    `E[ind (E_rest P) * cfun bodyDist bodyCoveredGT P] ≤ ENNReal.ofReal ((exactUcRest q : ℚ) : ℝ)` for `q ≤ 84`! -/
theorem uc_rest_bound (q : Nat) (hq : q ≤ 84) :
    expectedValue (sampleList bodyDist q) (fun P => ind (E_rest P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal ((exactUcRest q : ℚ) : ℝ) := by
  have h32 := ev_ind_or_le E_sr3 E_sr2 (exactUcSr3_nonneg q) (exactUcSr2_nonneg q)
    (uc_sr3_bound q hq) (uc_sr2_bound q hq)
  have hall := ev_ind_or_le (fun P => E_sr3 P ∨ E_sr2 P) E_noSR2
    (qAdd_nonneg (exactUcSr3_nonneg q) (exactUcSr2_nonneg q)) (exactUcNoSR2_nonneg q)
    h32 (uc_noSR2_bound q hq)
  have hpart : ∀ P, E_rest P → (E_sr3 P ∨ E_sr2 P) ∨ E_noSR2 P := fun P h => by
    rcases E_rest_imp_partition h with h3 | h2 | hno
    · exact Or.inl (Or.inl h3)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr hno
  refine (ev_ind_mono_cfun hpart).trans (hall.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr ?_)))
  unfold exactUcRest exactUcSr3 exactUcSr2 exactUcNoSR2
  rfl

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcBridge
