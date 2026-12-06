import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcNoSR2

/-!
# `Cubic3S` Upward-Closure `E_sr2` Base & Two-SameRow2 Bound (`UcSR2Base.lean`)

Defines `exactUcSr2`, the `SR2Base` witness structure (`baseAList`, `baseBList`) for the largest
`2`-block row `r*`, and proves the `tSrTwo` bound (a second `2`-block row `r2 < r*`).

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

/-! ### 1. Exact `tSr2` Target Definition (Matches `exactUcRest` Verbatim) -/

def exactUcSr2 (q : Nat) : ℚ :=
  let topS  := fun l => exactTop1D q l
  let botB2 := fun l => exactSeg1D q l true  2 2 2
  let botB3 := fun l => exactSeg1D q l true  3 3 3
  let midB4 := fun l => exactSeg1D q l false 4 4 2
  let botB4 := fun l => exactSeg1D q l true  4 4 2
  let qLf : ℚ := ((min q 2048 : Nat) : ℚ) / 2048
  let pSrA := qMulNat (15 * 2016) (exactFallPow q 16 9)
  let u7 := exactFallPow q 7 9
  let pSrB1 := if q ≥ 7 then qMulNat (14 * 64 * 8) u7 * qMulNat 28 (exactFallPow (q - 7) 14 9) else 0
  let pSrB2 := if q ≥ 7 then qMulNat (14 * 64 * 8) u7 * qMulNat 2016 (exactFallPow (q - 7) 15 9) else 0
  let pSrB := qAdd pSrB1 pSrB2
  let fR3B :=
    if q ≥ 14 then
      qMulNat (64 * 56) (exactFallPow (q - 14) 5 9) *
        qAdd (qMulNat 28  (exactFallPow (q - 5) 14 9))
             (qMulNat 448 (exactFallPow (q - 5) 15 9))
    else 0
  let fR3 := qAdd (qMulNat 2016 (exactFallPow q 16 9)) fR3B
  let fSr2Far := qAdd (qAdd pSrA pSrB) fR3
  let fSr2A := qAdd fSr2Far (if q ≥ 16 then qMulNat (2 * 2016 * 784)  (exactFallPow (q - 16) 12 9) else 0)
  let fSr2B := qAdd fSr2Far (if q ≥ 14 then qMulNat (2 * 2016 * 3136) (exactFallPow (q - 14) 10 9) else 0)
  let tSrTwo := qAdd (pSrA * fSr2A) (pSrB * fSr2B) * qLf
  let fExt1A := qAdd (qMulNat (15 * 64) (exactFallPow q 8 9))
                     (if q ≥ 16 then qMulNat (3 * 64 * 28) (exactFallPow (q - 16) 6 9) else 0)
  let fExt2A := qAdd
    (qAdd fExt1A (if q ≥ 21 then qMulNat (3 * 64 * 56) (exactFallPow (q - 21) 5 9) else 0))
    (qAdd (if q ≥ 6 then qMulNat 72 (exactFallPow (q - 6) 7 9) else 0)
          (if q ≥ 12 then qMulNat 8 (exactFallPow (q - 12) 6 9) else 0))
  let fExtB := qAdd
    (qAdd (qMulNat (15 * 64) (exactFallPow q 8 9))
          (if q ≥ 21 then qMulNat (64 * 56) (exactFallPow (q - 21) 5 9) else 0))
    (qAdd (if q ≥ 14 then qMulNat (64 * 28) (exactFallPow (q - 14) 6 9) else 0)
          (qAdd (if q ≥ 6 then qMulNat 72 (exactFallPow (q - 6) 7 9) else 0)
                (if q ≥ 12 then qMulNat 8 (exactFallPow (q - 12) 6 9) else 0)))
  let wcSrA0 := (List.range 14).foldl (fun acc a => max acc (topS a * botB2 (13 - a))) 0
  let wcSrA1a := (List.range 11).foldl (fun acc a =>
    (List.range (11 - a)).foldl (fun acc2 b => max acc2 ((topS a * midB4 b) * botB4 (10 - a - b))) acc) 0
  let wcSrA1 := (List.range 12).foldl (fun acc a => max acc (topS a * botB4 (11 - a))) wcSrA1a
  let wcSrA2a := (List.range 8).foldl (fun acc a =>
    (List.range (8 - a)).foldl (fun acc2 b =>
      (List.range (8 - a - b)).foldl (fun acc3 c =>
        max acc3 (((topS a * midB4 b) * midB4 c) * botB4 (7 - a - b - c))) acc2) acc) 0
  let wcSrA2b := (List.range 9).foldl (fun acc a =>
    (List.range (9 - a)).foldl (fun acc2 b => max acc2 ((topS a * midB4 b) * botB4 (8 - a - b))) acc) wcSrA2a
  let wcSrA2 := (List.range 10).foldl (fun acc a => max acc (topS a * botB4 (9 - a))) wcSrA2b
  let pSrA1 := pSrA * fExt1A
  let pSrA2 := pSrA1 * fExt2A
  let pSrA3 := pSrA2 * fExt2A
  let tSrA := qAdd (qAdd (pSrA * wcSrA0) (pSrA1 * wcSrA1))
                   (qAdd (pSrA2 * wcSrA2) (pSrA3 * qLf))
  let wcSrB0 := (List.range 13).foldl (fun acc a => max acc (topS a * botB3 (12 - a))) 0
  let pSrB1e := pSrB * fExtB
  let pSrB2e := pSrB1e * fExtB
  let tSrB := qAdd (qAdd (pSrB * wcSrB0) (pSrB1e * wcSrA2)) (pSrB2e * qLf)
  qAdd tSrTwo (qAdd tSrA tSrB)

/-! ### 2. `SR2Base`: Bundled Largest-`2`-Block-Row Witness (`baseAList`, `baseBList`) -/

/-- Exact rational helpers for `pSrA` and `pSrB` (reused in both `UcSR2Base` and `UcSR2`). -/
theorem list_sum_flatMap {α : Type*} (L : List α) (f : α → List ℚ) :
    (L.flatMap f).sum = (L.map fun x => (f x).sum).sum := by
  induction L with
  | nil => rfl
  | cons a tl ih => simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

theorem mul_exactFallPow_le_of_q_le_val {c q qMax k : Nat} {B : ℚ} (hq : q ≤ qMax)
    (hbound : (c : ℚ) * ((qMax : ℚ) / 512) ^ k ≤ B) :
    (c : ℚ) * exactFallPow q k 9 ≤ B := by
  calc (c : ℚ) * exactFallPow q k 9
      ≤ (c : ℚ) * ((q : ℚ) / 512) ^ k := mul_le_mul_of_nonneg_left exactFallPow_le_pow_div (by positivity)
    _ ≤ (c : ℚ) * ((qMax : ℚ) / 512) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right (by exact_mod_cast hq) (by norm_num)) k) (by positivity)
    _ ≤ B := hbound

def pSrA_q (q : Nat) : ℚ := qMulNat (15 * 2016) (exactFallPow q 16 9)

def pSrB_q (q : Nat) : ℚ :=
  let u7 := exactFallPow q 7 9
  let pSrB1 := if q ≥ 7 then qMulNat (14 * 64 * 8) u7 * qMulNat 28 (exactFallPow (q - 7) 14 9) else 0
  let pSrB2 := if q ≥ 7 then qMulNat (14 * 64 * 8) u7 * qMulNat 2016 (exactFallPow (q - 7) 15 9) else 0
  qAdd pSrB1 pSrB2

theorem pSrA_q_nonneg (q : Nat) : 0 ≤ pSrA_q q := qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)

theorem pSrB_q_nonneg (q : Nat) : 0 ≤ pSrB_q q := by
  unfold pSrB_q; exact qAdd_nonneg (by split_ifs; exact mul_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)); norm_num)
    (by split_ifs; exact mul_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)); norm_num)

theorem pSrA_q_eq {q : Nat} (hq : q ≤ 84) : pSrA_q q = ((15 * 2016 : Nat) : ℚ) * exactFallPow q 16 9 :=
  qMulNat_eq_mul_of_le_one (mul_exactFallPow_le_of_q_le hq (by norm_num))

theorem pSrB_q_eq {q : Nat} (hq : q ≤ 84) :
    pSrB_q q =
      (if q ≥ 7 then ((14 * 64 * 8 : Nat) : ℚ) * exactFallPow q 7 9 * (((28 : Nat) : ℚ) * exactFallPow (q - 7) 14 9) else 0) +
      (if q ≥ 7 then ((14 * 64 * 8 : Nat) : ℚ) * exactFallPow q 7 9 * (((2016 : Nat) : ℚ) * exactFallPow (q - 7) 15 9) else 0) := by
  unfold pSrB_q
  by_cases hq7 : q ≥ 7
  · simp only [hq7, ↓reduceIte]
    have e0 := qMulNat_eq_mul_of_le_one (mul_exactFallPow_le_of_q_le (c := 14 * 64 * 8) (k := 7) hq (by norm_num))
    have e1 := qMulNat_eq_mul_of_le_one (mul_exactFallPow_le_of_q_le (c := 28) (k := 14) (show q - 7 ≤ 77 by omega) (by norm_num))
    have e2 := qMulNat_eq_mul_of_le_one (mul_exactFallPow_le_of_q_le (c := 2016) (k := 15) (show q - 7 ≤ 77 by omega) (by norm_num))
    rw [e0, e1, e2]
    refine qAdd_eq_add_of_le_one ?_
    have h0 : ((14 * 64 * 8 : Nat) : ℚ) * exactFallPow q 7 9 ≤ 1 := mul_exactFallPow_le_of_q_le (k := 7) hq (by norm_num)
    have h1 : ((28 : Nat) : ℚ) * exactFallPow (q - 7) 14 9 ≤ 1 / 2 :=
      mul_exactFallPow_le_of_q_le_val (show q - 7 ≤ 77 by omega) (by norm_num)
    have h2 : ((2016 : Nat) : ℚ) * exactFallPow (q - 7) 15 9 ≤ 1 / 2 :=
      mul_exactFallPow_le_of_q_le_val (show q - 7 ≤ 77 by omega) (by norm_num)
    have hsum : ((28 : Nat) : ℚ) * exactFallPow (q - 7) 14 9 + ((2016 : Nat) : ℚ) * exactFallPow (q - 7) 15 9 ≤ 1 :=
      (add_le_add h1 h2).trans (by norm_num)
    have hnn : 0 ≤ ((28 : Nat) : ℚ) * exactFallPow (q - 7) 14 9 + ((2016 : Nat) : ℚ) * exactFallPow (q - 7) 15 9 :=
      add_nonneg (mul_nonneg (by norm_num) (exactFallPow_nonneg _ _ _)) (mul_nonneg (by norm_num) (exactFallPow_nonneg _ _ _))
    calc ((14 * 64 * 8 : Nat) : ℚ) * exactFallPow q 7 9 * (((28 : Nat) : ℚ) * exactFallPow (q - 7) 14 9) +
         ((14 * 64 * 8 : Nat) : ℚ) * exactFallPow q 7 9 * (((2016 : Nat) : ℚ) * exactFallPow (q - 7) 15 9)
        = ((14 * 64 * 8 : Nat) : ℚ) * exactFallPow q 7 9 *
            (((28 : Nat) : ℚ) * exactFallPow (q - 7) 14 9 + ((2016 : Nat) : ℚ) * exactFallPow (q - 7) 15 9) := by ring
      _ ≤ 1 * 1 := mul_le_mul h0 hsum hnn (by norm_num)
      _ = 1 := by norm_num
  · simp [hq7, qAdd]

/-- Bundled witness for the largest `2`-block row `r*` (Case A: `hasTop = false`; Case B: `hasTop = true`). -/
structure SR2Base (q : Nat) where
  rStar : Fin R_MID
  hrStar : 1 ≤ rStar.val
  bStar : Finset (Fin 64)
  hbStar : bStar.card = 2
  hasTop : Bool
  hrTop : hasTop = true → rStar.val + 1 < R_MID
  cTop : Fin 64
  mTot : Nat
  bs : BarSpec q mTot
  hrow_mem : ∀ a : Fin mTot,
    (bs.r a = rStar ∧ bs.blk a ∈ bStar) ∨
    (hasTop = true ∧ (bs.r a).val = rStar.val + 1 ∧ bs.blk a = cTop)
  Wstar : Finset (Fin q)
  Wtop : Finset (Fin q)
  hWstar_card : (hasTop = false → Wstar.card = 16) ∧ (hasTop = true → 14 ≤ Wstar.card ∧ Wstar.card ≤ 15)
  hWtop_card : (hasTop = false → Wtop = ∅) ∧ (hasTop = true → Wtop.card = 7)
  hW_disj : Disjoint Wstar Wtop
  hWstar_bars : ∀ a : Fin mTot, bs.r a = rStar → bs.wi a ∈ Wstar
  hWtop_bars : ∀ a : Fin mTot, (bs.r a).val = rStar.val + 1 → bs.wi a ∈ Wtop

def SR2Base.wt {q : Nat} (b : SR2Base q) : ℚ := ((512 : ℚ) ^ b.mTot)⁻¹

theorem SR2Base.wt_nonneg {q : Nat} (b : SR2Base q) : 0 ≤ b.wt := by unfold SR2Base.wt; positivity

/-- Non-child pairs `(blk, lf)` of a 2-block set `B` avoiding a single child block `c1` at `r + 1`. -/
theorem card_embedding_fin_any {β : Type*} [Fintype β] [DecidableEq β] (k : Nat) :
    Fintype.card (Fin k ↪ β) = ∏ i ∈ Finset.range k, (Fintype.card β - i) := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin]
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih, Nat.mul_comm]

def nonChildPairs1 (c1 : Fin 64) (B : Finset (Fin 64)) : Finset (Fin 64 × Fin 8) :=
  (B ×ˢ (Finset.univ : Finset (Fin 8))).filter fun bl => childBlk bl.1 bl.2 ≠ c1

theorem card_nonChildPairs1_ge14 (c1 : Fin 64) (B : Finset (Fin 64)) (hB : B.card = 2) :
    14 ≤ (nonChildPairs1 c1 B).card := by
  let bad := (B ×ˢ (Finset.univ : Finset (Fin 8))).filter fun bl => childBlk bl.1 bl.2 = c1
  have hbad_sub : bad ⊆ B.image fun blk => (blk, ⟨c1.val % 8, Nat.mod_lt _ (by decide)⟩) := fun ⟨blk, lf⟩ h => by
    have hf := Finset.mem_filter.mp h
    have hv := congrArg Fin.val hf.2; dsimp [childBlk] at hv
    exact Finset.mem_image.mpr ⟨blk, (Finset.mem_product.mp hf.1).1, Prod.ext rfl (Fin.ext (by dsimp; omega))⟩
  have hbad_le : bad.card ≤ 2 := (Finset.card_le_card hbad_sub).trans (Finset.card_image_le.trans (le_of_eq hB))
  have hsum : (nonChildPairs1 c1 B).card + bad.card = 16 := by
    rw [add_comm]
    exact (Finset.card_filter_add_card_filter_not (s := B ×ˢ (Finset.univ : Finset (Fin 8)))
      (p := fun bl : Fin 64 × Fin 8 => childBlk bl.1 bl.2 = c1)).trans
      (by rw [Finset.card_product, hB, Finset.card_univ, Fintype.card_fin])
  omega

theorem card_nonChildPairs1_ge15 (c1 : Fin 64) (B : Finset (Fin 64)) (hB : B.card = 2)
    (hnot2 : ¬ B ⊆ parentBlks c1) : 15 ≤ (nonChildPairs1 c1 B).card := by
  let bad := (B ×ˢ (Finset.univ : Finset (Fin 8))).filter fun bl => childBlk bl.1 bl.2 = c1
  have hbad_sub : bad ⊆ (B ∩ parentBlks c1).image fun blk => (blk, ⟨c1.val % 8, Nat.mod_lt _ (by decide)⟩) := fun ⟨blk, lf⟩ h => by
    have hf := Finset.mem_filter.mp h
    have hv := congrArg Fin.val hf.2; dsimp [childBlk] at hv
    have hp : blk ∈ parentBlks c1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    exact Finset.mem_image.mpr ⟨blk, Finset.mem_inter.mpr ⟨(Finset.mem_product.mp hf.1).1, hp⟩, Prod.ext rfl (Fin.ext (by dsimp; omega))⟩
  have hinter_le1 : (B ∩ parentBlks c1).card ≤ 1 := by
    by_contra hge
    have heq : B ∩ parentBlks c1 = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    exact hnot2 (by rw [← heq]; exact Finset.inter_subset_right)
  have hbad_le : bad.card ≤ 1 := (Finset.card_le_card hbad_sub).trans (Finset.card_image_le.trans hinter_le1)
  have hsum : (nonChildPairs1 c1 B).card + bad.card = 16 := by
    rw [add_comm]
    exact (Finset.card_filter_add_card_filter_not (s := B ×ˢ (Finset.univ : Finset (Fin 8)))
      (p := fun bl : Fin 64 × Fin 8 => childBlk bl.1 bl.2 = c1)).trans
      (by rw [Finset.card_product, hB, Finset.card_univ, Fintype.card_fin])
  omega

/-- Concrete finite list of all Case-A `SR2Base q` witnesses (`∑ wt ≤ pSrA_q q`). -/
noncomputable def baseAList (q : Nat) : List (SR2Base q) :=
  rowsPos.toList.attach.flatMap fun ⟨r, hrM⟩ =>
    have hr : 1 ≤ r.val := (Finset.mem_filter.mp (Finset.mem_toList.mp hrM)).2
    (Finset.powersetCard 2 (Finset.univ : Finset (Fin 64))).toList.attach.flatMap fun ⟨B, hBM⟩ =>
      have hB : B.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hBM)).2
      (Finset.univ : Finset (Fin 16 ↪ Fin q)).toList.map fun w =>
        { rStar := r, hrStar := hr, bStar := B, hbStar := hB,
          hasTop := false, hrTop := fun h => by simp at h, cTop := 0,
          mTot := 16, bs := BarSpec.singleRow r hr (allLeavesEmb 2 B hB) w,
          hrow_mem := fun a => Or.inl ⟨rfl, allLeavesEmb_mem hB a⟩,
          Wstar := Finset.univ.image w, Wtop := ∅,
          hWstar_card := ⟨fun _ => by rw [Finset.card_image_of_injective _ w.injective, Finset.card_univ, Fintype.card_fin],
                          fun h => by simp at h⟩,
          hWtop_card := ⟨fun _ => rfl, fun h => by simp at h⟩,
          hW_disj := Finset.disjoint_empty_right _,
          hWstar_bars := fun a _ => Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩,
          hWtop_bars := fun _ h => by dsimp [BarSpec.singleRow] at h; omega }

theorem sum_baseAList_wt_le {q : Nat} (hq : q ≤ 84) :
    ((baseAList q).map SR2Base.wt).sum ≤ pSrA_q q := by
  unfold baseAList
  rw [List.map_flatMap, list_sum_flatMap, pSrA_q_eq hq]
  rw [list_map_const_sum _ (2016 * ((∏ i ∈ Finset.range 16, ((q - i : Nat) : ℚ)) * ((512 : ℚ) ^ 16)⁻¹))]
  · rw [List.length_attach, Finset.length_toList, card_rowsPos]
    have hfp := fallPow_mul_inv_le_exactFallPow (q := q) (k := 16) (by decide) (by omega)
    calc (15 : ℚ) * (2016 * ((∏ i ∈ Finset.range 16, ((q - i : Nat) : ℚ)) * ((512 : ℚ) ^ 16)⁻¹))
        = ((15 * 2016 : Nat) : ℚ) * ((∏ i ∈ Finset.range 16, ((q - i : Nat) : ℚ)) * ((512 : ℚ) ^ 16)⁻¹) := by push_cast; ring
      _ ≤ ((15 * 2016 : Nat) : ℚ) * exactFallPow q 16 9 := mul_le_mul_of_nonneg_left hfp (by norm_num)
  · intro x _
    rcases x with ⟨r, hrM⟩
    dsimp only
    rw [List.map_flatMap, list_sum_flatMap]
    rw [list_map_const_sum _ ((∏ i ∈ Finset.range 16, ((q - i : Nat) : ℚ)) * ((512 : ℚ) ^ 16)⁻¹)]
    · rw [List.length_attach, Finset.length_toList, card_powersetCard_fin]
      have hc : Nat.choose 64 2 = 2016 := by simp only [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]; try norm_num
      rw [hc]; norm_num
    · intro y _
      rcases y with ⟨B, hBM⟩
      dsimp only
      rw [List.map_map, list_map_const_sum _ ((512 : ℚ) ^ 16)⁻¹]
      · rw [Finset.length_toList, Finset.card_univ, card_embedding_fin_any, Fintype.card_fin, Nat.cast_prod]
      · intro _ _; rfl

/-- Concrete finite list of all Case-B `SR2Base q` witnesses (`∑ wt ≤ pSrB_q q`). -/
noncomputable def baseBList (q : Nat) : List (SR2Base q) :=
  let L7 : Finset (Finset (Fin 8)) := Finset.powersetCard 7 Finset.univ
  rowsInner.toList.attach.flatMap fun ⟨r, hrM⟩ =>
    have hr := (Finset.mem_filter.mp (Finset.mem_toList.mp hrM)).2
    (Finset.univ : Finset (Fin 64)).toList.flatMap fun c1 =>
      L7.toList.attach.flatMap fun ⟨L, hLM⟩ =>
        have hL : L.card = 7 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hLM)).2
        (Finset.univ : Finset (Fin 7 ↪ Fin q)).toList.flatMap fun (wTop : Fin 7 ↪ Fin q) =>
          let Wtop : Finset (Fin q) := Finset.univ.image wTop
          have hWtop_c : Wtop.card = 7 := by rw [Finset.card_image_of_injective _ wTop.injective, Finset.card_univ, Fintype.card_fin]
          let eTop : Fin 7 ↪ Fin 64 × Fin 8 :=
            { toFun := fun j => (c1, finsetEmb L (Fin.cast hL.symm j))
              inj' := fun a b h => by dsimp only at h; exact Fin.cast_injective _ ((finsetEmb L).injective (congrArg Prod.snd h)) }
          let bTop := BarSpec.singleRow ⟨r.val + 1, hr.2⟩ (by dsimp; omega) eTop wTop
          -- Sublist B1: `B ⊆ parentBlks c1` (`28` choices), `14` bars from `univ \ Wtop`
          let listB1 : List (SR2Base q) :=
            (Finset.powersetCard 2 (parentBlks c1)).toList.attach.flatMap fun ⟨B, hBM⟩ =>
              have hB : B.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hBM)).2
              (Finset.univ : Finset (Fin 14 ↪ ↥(Finset.univ \ Wtop : Finset (Fin q)))).toList.map fun (wBot : Fin 14 ↪ ↥(Finset.univ \ Wtop : Finset (Fin q))) =>
                let wBot' : Fin 14 ↪ Fin q := wBot.trans (Function.Embedding.subtype _)
                let eB := takePairsEmb (nonChildPairs1 c1 B) (card_nonChildPairs1_ge14 c1 B hB)
                let bBot := BarSpec.singleRow r hr.1 eB wBot'
                let bs := bTop.append bBot
                  (fun a b => Or.inl fun heq => (Finset.mem_sdiff.mp (wBot b).2).2 (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, heq⟩))
                  (fun _ _ hr_eq _ => by have hv := congrArg Fin.val hr_eq; dsimp [bTop, bBot, BarSpec.singleRow] at hv; omega)
                { rStar := r, hrStar := hr.1, bStar := B, hbStar := hB,
                  hasTop := true, hrTop := fun _ => hr.2, cTop := c1,
                  mTot := 7 + 14, bs := bs,
                  hrow_mem := fun a => Fin.addCases
                    (fun _ => Or.inr ⟨rfl, by dsimp [bs, BarSpec.append, bTop, BarSpec.singleRow]; simp only [Fin.append_left], by dsimp [bs, BarSpec.append, bTop, BarSpec.singleRow, eTop]; simp only [Fin.append_left]; rfl⟩)
                    (fun b => Or.inl ⟨by dsimp [bs, BarSpec.append, bBot, BarSpec.singleRow]; simp only [Fin.append_right], by dsimp [bs, BarSpec.append, bBot, BarSpec.singleRow]; simp only [Fin.append_right]; exact (Finset.mem_product.mp (Finset.mem_filter.mp (takePairsEmb_mem _ b)).1).1⟩) a,
                  Wstar := Finset.univ.image wBot', Wtop := Wtop,
                  hWstar_card := ⟨fun h => by simp at h, fun _ => by rw [Finset.card_image_of_injective _ wBot'.injective, Finset.card_univ, Fintype.card_fin]; omega⟩,
                  hWtop_card := ⟨fun h => by simp at h, fun _ => hWtop_c⟩,
                  hW_disj := Finset.disjoint_left.mpr fun i hi => by
                    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hi; exact (Finset.mem_sdiff.mp (wBot b).2).2,
                  hWstar_bars := fun a => Fin.addCases
                    (fun a1 ha => by exfalso; have hv := congrArg Fin.val ha; dsimp [bs, BarSpec.append, bTop, BarSpec.singleRow] at hv; simp only [Fin.append_left] at hv; omega)
                    (fun a2 _ => Finset.mem_image.mpr ⟨a2, Finset.mem_univ _, by dsimp [bs, BarSpec.append, bBot, BarSpec.singleRow]; simp only [Fin.append_right]⟩) a,
                  hWtop_bars := fun a => Fin.addCases
                    (fun a1 _ => Finset.mem_image.mpr ⟨a1, Finset.mem_univ _, by dsimp [bs, BarSpec.append, bTop, BarSpec.singleRow]; simp only [Fin.append_left]⟩)
                    (fun a2 ha => by exfalso; dsimp [bs, BarSpec.append, bBot, BarSpec.singleRow] at ha; simp only [Fin.append_right] at ha; omega) a }
          -- Sublist B2: `B` not `⊆ parentBlks c1` (`≤ 2016` choices), `15` bars from `univ \ Wtop`
          let B2set := (Finset.powersetCard 2 (Finset.univ : Finset (Fin 64))).filter fun B => ¬ B ⊆ parentBlks c1
          let listB2 : List (SR2Base q) :=
            B2set.toList.attach.flatMap fun ⟨B, hBM⟩ =>
              have hBf := Finset.mem_filter.mp (Finset.mem_toList.mp hBM)
              have hB : B.card = 2 := (Finset.mem_powersetCard.mp hBf.1).2
              (Finset.univ : Finset (Fin 15 ↪ ↥(Finset.univ \ Wtop : Finset (Fin q)))).toList.map fun (wBot : Fin 15 ↪ ↥(Finset.univ \ Wtop : Finset (Fin q))) =>
                let wBot' : Fin 15 ↪ Fin q := wBot.trans (Function.Embedding.subtype _)
                let eB := takePairsEmb (nonChildPairs1 c1 B) (card_nonChildPairs1_ge15 c1 B hB hBf.2)
                let bBot := BarSpec.singleRow r hr.1 eB wBot'
                let bs := bTop.append bBot
                  (fun a b => Or.inl fun heq => (Finset.mem_sdiff.mp (wBot b).2).2 (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, heq⟩))
                  (fun _ _ hr_eq _ => by have hv := congrArg Fin.val hr_eq; dsimp [bTop, bBot, BarSpec.singleRow] at hv; omega)
                { rStar := r, hrStar := hr.1, bStar := B, hbStar := hB,
                  hasTop := true, hrTop := fun _ => hr.2, cTop := c1,
                  mTot := 7 + 15, bs := bs,
                  hrow_mem := fun a => Fin.addCases
                    (fun _ => Or.inr ⟨rfl, by dsimp [bs, BarSpec.append, bTop, BarSpec.singleRow]; simp only [Fin.append_left], by dsimp [bs, BarSpec.append, bTop, BarSpec.singleRow, eTop]; simp only [Fin.append_left]; rfl⟩)
                    (fun b => Or.inl ⟨by dsimp [bs, BarSpec.append, bBot, BarSpec.singleRow]; simp only [Fin.append_right], by dsimp [bs, BarSpec.append, bBot, BarSpec.singleRow]; simp only [Fin.append_right]; exact (Finset.mem_product.mp (Finset.mem_filter.mp (takePairsEmb_mem _ b)).1).1⟩) a,
                  Wstar := Finset.univ.image wBot', Wtop := Wtop,
                  hWstar_card := ⟨fun h => by simp at h, fun _ => by rw [Finset.card_image_of_injective _ wBot'.injective, Finset.card_univ, Fintype.card_fin]; omega⟩,
                  hWtop_card := ⟨fun h => by simp at h, fun _ => hWtop_c⟩,
                  hW_disj := Finset.disjoint_left.mpr fun i hi => by
                    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hi; exact (Finset.mem_sdiff.mp (wBot b).2).2,
                  hWstar_bars := fun a => Fin.addCases
                    (fun a1 ha => by exfalso; have hv := congrArg Fin.val ha; dsimp [bs, BarSpec.append, bTop, BarSpec.singleRow] at hv; simp only [Fin.append_left] at hv; omega)
                    (fun a2 _ => Finset.mem_image.mpr ⟨a2, Finset.mem_univ _, by dsimp [bs, BarSpec.append, bBot, BarSpec.singleRow]; simp only [Fin.append_right]⟩) a,
                  hWtop_bars := fun a => Fin.addCases
                    (fun a1 _ => Finset.mem_image.mpr ⟨a1, Finset.mem_univ _, by dsimp [bs, BarSpec.append, bTop, BarSpec.singleRow]; simp only [Fin.append_left]⟩)
                    (fun a2 ha => by exfalso; dsimp [bs, BarSpec.append, bBot, BarSpec.singleRow] at ha; simp only [Fin.append_right] at ha; omega) a }
          listB1 ++ listB2

theorem sum_baseBList_wt_le {q : Nat} (hq : q ≤ 84) :
    ((baseBList q).map SR2Base.wt).sum ≤ pSrB_q q := by
  rw [pSrB_q_eq hq]
  by_cases hq7 : q ≥ 7
  · simp only [hq7, ↓reduceIte]
    unfold baseBList
    -- Bound each inner `wTop` block by `((512:ℚ)^7)⁻¹ * (28 * exactFallPow (q-7) 14 9 + 2016 * exactFallPow (q-7) 15 9)`!
    set R14 : ℚ := ((28 : Nat) : ℚ) * exactFallPow (q - 7) 14 9
    set R15 : ℚ := ((2016 : Nat) : ℚ) * exactFallPow (q - 7) 15 9
    have hfp7 := fallPow_mul_inv_le_exactFallPow (q := q) (k := 7) (by decide) (by omega)
    have hfp14 := fallPow_mul_inv_le_exactFallPow (q := q - 7) (k := 14) (by decide) (by omega)
    have hfp15 := fallPow_mul_inv_le_exactFallPow (q := q - 7) (k := 15) (by decide) (by omega)
    have hsum_le : ∀ {α : Type} (L : List α) (f : α → ℚ) (B : ℚ), (∀ x ∈ L, f x ≤ B) → (L.map f).sum ≤ (L.length : ℚ) * B := by
      intro α L f B hB; induction L with
      | nil => simp
      | cons a tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]; linarith [hB a (by simp), ih (fun x hx => hB x (by simp [hx]))]
    rw [List.map_flatMap, list_sum_flatMap]
    refine (hsum_le _ _ (64 * 8 * ((∏ i ∈ Finset.range 7, ((q - i : Nat) : ℚ)) * ((512 : ℚ) ^ 7)⁻¹) * (R14 + R15)) ?_).trans ?_
    · intro x _
      rcases x with ⟨r, hrM⟩
      dsimp only
      rw [List.map_flatMap, list_sum_flatMap]
      refine (hsum_le _ _ (8 * ((∏ i ∈ Finset.range 7, ((q - i : Nat) : ℚ)) * ((512 : ℚ) ^ 7)⁻¹) * (R14 + R15)) ?_).trans_eq ?_
      · intro c1 _
        rw [List.map_flatMap, list_sum_flatMap]
        refine (hsum_le _ _ (((∏ i ∈ Finset.range 7, ((q - i : Nat) : ℚ)) * ((512 : ℚ) ^ 7)⁻¹) * (R14 + R15)) ?_).trans_eq ?_
        · intro L _
          rw [List.map_flatMap, list_sum_flatMap]
          refine (hsum_le _ _ (((512 : ℚ) ^ 7)⁻¹ * (R14 + R15)) ?_).trans_eq ?_
          · intro wTop _
            have hWtop_c : (Finset.univ.image wTop : Finset (Fin q)).card = 7 := by
              rw [Finset.card_image_of_injective _ wTop.injective, Finset.card_univ, Fintype.card_fin]
            rw [List.map_append, List.sum_append, mul_add]
            refine add_le_add ?_ ?_
            · rw [List.map_flatMap, list_sum_flatMap]
              rw [list_map_const_sum _ ((∏ i ∈ Finset.range 14, ((q - 7 - i : Nat) : ℚ)) * ((512 : ℚ) ^ (7 + 14))⁻¹)]
              · rw [List.length_attach, Finset.length_toList, Finset.card_powersetCard, card_parentBlks]
                have h28 : Nat.choose 8 2 = 28 := by simp only [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]; try norm_num
                rw [h28, pow_add, mul_inv]
                calc (28 : ℚ) * ((∏ i ∈ Finset.range 14, ((q - 7 - i : Nat) : ℚ)) * (((512 : ℚ) ^ 7)⁻¹ * ((512 : ℚ) ^ 14)⁻¹))
                    = ((512 : ℚ) ^ 7)⁻¹ * (((28 : Nat) : ℚ) * ((∏ i ∈ Finset.range 14, ((q - 7 - i : Nat) : ℚ)) * ((512 : ℚ) ^ 14)⁻¹)) := by push_cast; ring
                  _ ≤ ((512 : ℚ) ^ 7)⁻¹ * R14 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp14 (by positivity)) (by positivity)
              · intro B _
                rw [List.map_map, list_map_const_sum _ ((512 : ℚ) ^ (7 + 14))⁻¹]
                · rw [Finset.length_toList, Finset.card_univ, card_embedding_sdiff, hWtop_c, Nat.cast_prod]
                · intro _ _; rfl
            · rw [List.map_flatMap, list_sum_flatMap]
              rw [list_map_const_sum _ ((∏ i ∈ Finset.range 15, ((q - 7 - i : Nat) : ℚ)) * ((512 : ℚ) ^ (7 + 15))⁻¹)]
              · rw [List.length_attach, Finset.length_toList]
                have hc2 : (((Finset.powersetCard 2 (Finset.univ : Finset (Fin 64))).filter fun B => ¬ B ⊆ parentBlks c1).card : ℚ) ≤ 2016 := by
                  have hle := (Finset.card_filter_le (Finset.powersetCard 2 (Finset.univ : Finset (Fin 64))) (fun B => ¬ B ⊆ parentBlks c1)).trans (by rw [card_powersetCard_fin]; simp only [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]; norm_num : (Finset.powersetCard 2 (Finset.univ : Finset (Fin 64))).card ≤ 2016)
                  exact_mod_cast hle
                rw [pow_add, mul_inv]
                calc _ ≤ (2016 : ℚ) * ((∏ i ∈ Finset.range 15, ((q - 7 - i : Nat) : ℚ)) * (((512 : ℚ) ^ 7)⁻¹ * ((512 : ℚ) ^ 15)⁻¹)) :=
                      mul_le_mul_of_nonneg_right hc2 (by positivity)
                  _ = ((512 : ℚ) ^ 7)⁻¹ * (((2016 : Nat) : ℚ) * ((∏ i ∈ Finset.range 15, ((q - 7 - i : Nat) : ℚ)) * ((512 : ℚ) ^ 15)⁻¹)) := by push_cast; ring
                  _ ≤ ((512 : ℚ) ^ 7)⁻¹ * R15 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp15 (by positivity)) (by positivity)
              · intro B _
                rw [List.map_map, list_map_const_sum _ ((512 : ℚ) ^ (7 + 15))⁻¹]
                · rw [Finset.length_toList, Finset.card_univ, card_embedding_sdiff, hWtop_c, Nat.cast_prod]
                · intro _ _; rfl
          · rw [Finset.length_toList, Finset.card_univ, card_embedding_fin_any, Fintype.card_fin, Nat.cast_prod]; ring
        · rw [List.length_attach, Finset.length_toList, card_powersetCard_fin]
          have h8 : Nat.choose 8 7 = 8 := by simp only [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]; try norm_num
          rw [h8]; norm_num; ring
      · rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin]; norm_num; ring
    · rw [List.length_attach, Finset.length_toList, card_rowsInner]
      have hnn : 0 ≤ R14 + R15 := add_nonneg (mul_nonneg (by positivity) (exactFallPow_nonneg _ _ _)) (mul_nonneg (by positivity) (exactFallPow_nonneg _ _ _))
      calc ((14 : Nat) : ℚ) * (64 * 8 * ((∏ i ∈ Finset.range 7, ((q - i : Nat) : ℚ)) * ((512 : ℚ) ^ 7)⁻¹) * (R14 + R15))
          = (((14 * 64 * 8 : Nat) : ℚ) * ((∏ i ∈ Finset.range 7, ((q - i : Nat) : ℚ)) * ((512 : ℚ) ^ 7)⁻¹)) * (R14 + R15) := by push_cast; ring
        _ ≤ (((14 * 64 * 8 : Nat) : ℚ) * exactFallPow q 7 9) * (R14 + R15) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfp7 (by positivity)) hnn
        _ = _ := by ring
  · -- `q < 7`: `Fin 7 ↪ Fin q` is empty ⇒ `baseBList q = []`!
    simp only [hq7, ↓reduceIte, add_zero]
    have hemp : (Finset.univ : Finset (Fin 7 ↪ Fin q)).toList = [] := by
      rw [Finset.toList_eq_nil, Finset.eq_empty_iff_forall_notMem]
      intro w _; have := Fintype.card_le_of_injective w w.injective; simp only [Fintype.card_fin] at this; omega
    have hnil : baseBList q = [] := by
      unfold baseBList; simp only [hemp, List.flatMap_nil, List.flatMap_eq_nil_iff]
      intro _ _ _ _ _ _; trivial
    rw [hnil]; simp

/-! ### 3. Completeness of `baseAList` / `baseBList` for Any Largest `2`-Block Row -/

theorem exists_baseA_of_row {q : Nat} (pf : Fin q → HMsgBody) (r : Fin R_MID)
    (hr : 1 ≤ r.val) (h2 : (closedBlocksAt (List.ofFn pf) r).card = 2)
    (huncl : ∀ hr1 : r.val + 1 < R_MID, closedBlocksAt (List.ofFn pf) ⟨r.val + 1, hr1⟩ = ∅) :
    ∃ b ∈ baseAList q, b.rStar = r ∧ b.bStar = closedBlocksAt (List.ofFn pf) r ∧
      b.bs.hit (fun ki => (pathToDigits (pf ki.2).path53).1 ki.1) ∧
      (∀ i ∈ b.Wstar, ∃ blk ∈ b.bStar, ∃ lf : Fin 8,
        Hit3 (fun u => (pathToDigits (pf u).path53).1) i r hr blk lf) := by
  classical
  set B := closedBlocksAt (List.ofFn pf) r
  have hdir : ∀ a : Fin 16, ∃ i : Fin q,
      Hit3 (fun u => (pathToDigits (pf u).path53).1) i r hr (allLeavesEmb 2 B h2 a).1 (allLeavesEmb 2 B h2 a).2 := fun a =>
    closedBlock_direct_of_not_child pf r _ (Finset.mem_filter.mp (allLeavesEmb_mem h2 a)).2 _ fun hr1 hch => by
      have hm : childBlk _ _ ∈ closedBlocksAt (List.ofFn pf) ⟨r.val + 1, hr1⟩ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
      rw [huncl hr1] at hm; exact Finset.notMem_empty _ hm
  obtain ⟨w, hw⟩ := closedBlocks_direct_embedding pf r hr (allLeavesEmb 2 B h2) hdir
  have hrM : r ∈ rowsPos.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
  have hBM : B ∈ (Finset.powersetCard 2 (Finset.univ : Finset (Fin 64))).toList :=
    Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h2⟩)
  refine ⟨_, List.mem_flatMap.mpr ⟨⟨r, hrM⟩, List.mem_attach _ _,
    List.mem_flatMap.mpr ⟨⟨B, hBM⟩, List.mem_attach _ _,
      List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩, rfl, rfl,
    fun a => hw a, fun i hi => ?_⟩
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
  exact ⟨(allLeavesEmb 2 B h2 a).1, allLeavesEmb_mem h2 a, (allLeavesEmb 2 B h2 a).2, hw a⟩

theorem exists_baseB_of_row {q : Nat} (pf : Fin q → HMsgBody) (r : Fin R_MID)
    (hr : 1 ≤ r.val) (hr1 : r.val + 1 < R_MID) (h2 : (closedBlocksAt (List.ofFn pf) r).card = 2)
    (c1 : Fin 64) (hc1 : closedBlocksAt (List.ofFn pf) ⟨r.val + 1, hr1⟩ = {c1})
    (hup : ∀ hr2 : r.val + 2 < R_MID, (closedBlocksAt (List.ofFn pf) ⟨r.val + 2, hr2⟩).card ≤ 1) :
    ∃ b ∈ baseBList q, b.rStar = r ∧ b.bStar = closedBlocksAt (List.ofFn pf) r ∧ b.cTop = c1 ∧
      b.bs.hit (fun ki => (pathToDigits (pf ki.2).path53).1 ki.1) ∧
      (∀ i ∈ b.Wstar, ∃ blk ∈ b.bStar, ∃ lf : Fin 8,
        Hit3 (fun u => (pathToDigits (pf u).path53).1) i r hr blk lf) ∧
      (∀ i ∈ b.Wtop, ∃ lf : Fin 8,
        Hit3 (fun u => (pathToDigits (pf u).path53).1) i ⟨r.val + 1, hr1⟩ (by dsimp; omega) c1 lf) := by
  classical
  set B := closedBlocksAt (List.ofFn pf) r
  set C2 : Finset (Fin 64) := if h : r.val + 2 < R_MID then closedBlocksAt (List.ofFn pf) ⟨r.val + 2, h⟩ else ∅
  have hC2_le : C2.card ≤ 1 := by dsimp [C2]; split_ifs with h; exact hup h; simp
  have hcl_c1 : ClosedBlock (List.ofFn pf) ⟨r.val + 1, hr1⟩ c1 := by
    have hm : c1 ∈ closedBlocksAt (List.ofFn pf) ⟨r.val + 1, hr1⟩ := by rw [hc1]; simp
    exact (Finset.mem_filter.mp hm).2
  have hL7_ge : 7 ≤ (Finset.univ \ childLeaves c1 C2 : Finset (Fin 8)).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have := (card_childLeaves_le c1 C2).trans hC2_le; omega
  obtain ⟨L, _, hLsub, hLcard⟩ := exists_subset_card hL7_ge
  let eTop : Fin 7 ↪ Fin 64 × Fin 8 :=
    { toFun := fun j => (c1, finsetEmb L (Fin.cast hLcard.symm j))
      inj' := fun a b h => by dsimp only at h; exact Fin.cast_injective _ ((finsetEmb L).injective (congrArg Prod.snd h)) }
  have hdirTop : ∀ j : Fin 7, ∃ i : Fin q,
      Hit3 (fun u => (pathToDigits (pf u).path53).1) i ⟨r.val + 1, hr1⟩ (by dsimp; omega) (eTop j).1 (eTop j).2 := fun j => by
    have hlm : finsetEmb L (Fin.cast hLcard.symm j) ∉ childLeaves c1 C2 := (Finset.mem_sdiff.mp (hLsub (finsetEmb_mem L _))).2
    exact closedBlock_direct_of_not_child pf ⟨r.val + 1, hr1⟩ c1 hcl_c1 _ fun hr2 hch => by
      apply hlm; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp [C2]; rw [dif_pos hr2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
  obtain ⟨wTop, hwTop⟩ := closedBlocks_direct_embedding pf ⟨r.val + 1, hr1⟩ (by dsimp; omega) eTop hdirTop
  set Wtop : Finset (Fin q) := Finset.univ.image wTop
  have hdirBot_any : ∀ (bl : Fin 64 × Fin 8), bl ∈ nonChildPairs1 c1 B →
      ∃ i : ↥(Finset.univ \ Wtop : Finset (Fin q)),
        Hit3 (fun u => (pathToDigits (pf u).path53).1) i.1 r hr bl.1 bl.2 := by
    intro bl hbl
    have hf := Finset.mem_filter.mp hbl
    have hcl : ClosedBlock (List.ofFn pf) r bl.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hf.1).1).2
    obtain ⟨i, hi⟩ := closedBlock_direct_of_not_child pf r bl.1 hcl bl.2 fun hr1' hch => by
      have he : (⟨r.val + 1, hr1'⟩ : Fin R_MID) = ⟨r.val + 1, hr1⟩ := Fin.ext rfl
      rw [he] at hch
      have hm : childBlk bl.1 bl.2 ∈ closedBlocksAt (List.ofFn pf) ⟨r.val + 1, hr1⟩ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
      rw [hc1, Finset.mem_singleton] at hm; exact hf.2 hm
    refine ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiW => ?_⟩⟩, hi⟩
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hiW
    exact hf.2 (direct_witness_disjoint_from_row_above hi (hwTop a))
  have hrM : r ∈ rowsInner.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, hr1⟩)
  have hLM : L ∈ (Finset.powersetCard 7 (Finset.univ : Finset (Fin 8))).toList :=
    Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hLcard⟩)
  unfold baseBList
  by_cases hsub : B ⊆ parentBlks c1
  · let eB := takePairsEmb (nonChildPairs1 c1 B) (card_nonChildPairs1_ge14 c1 B h2)
    let wBf : Fin 14 → ↥(Finset.univ \ Wtop : Finset (Fin q)) := fun j => (hdirBot_any (eB j) (takePairsEmb_mem _ j)).choose
    have hwBf : ∀ j, Hit3 (fun u => (pathToDigits (pf u).path53).1) (wBf j).1 r hr (eB j).1 (eB j).2 := fun j => (hdirBot_any (eB j) (takePairsEmb_mem _ j)).choose_spec
    let wBot : Fin 14 ↪ ↥(Finset.univ \ Wtop : Finset (Fin q)) := ⟨wBf, fun a b hab =>
      eB.injective (Prod.ext (hit3_inj_same_row (hwBf a) (congrArg Subtype.val hab ▸ hwBf b)).1
        (hit3_inj_same_row (hwBf a) (congrArg Subtype.val hab ▸ hwBf b)).2)⟩
    have hBM : B ∈ (Finset.powersetCard 2 (parentBlks c1)).toList :=
      Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨hsub, h2⟩)
    refine ⟨_, List.mem_flatMap.mpr ⟨⟨r, hrM⟩, List.mem_attach _ _,
      List.mem_flatMap.mpr ⟨c1, (by simp only [Finset.mem_toList, Finset.mem_univ]),
        List.mem_flatMap.mpr ⟨⟨L, hLM⟩, List.mem_attach _ _,
          List.mem_flatMap.mpr ⟨wTop, (by simp only [Finset.mem_toList, Finset.mem_univ]),
            List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨B, hBM⟩, List.mem_attach _ _,
              List.mem_map.mpr ⟨wBot, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩)⟩⟩⟩⟩,
      rfl, rfl, rfl, ?_, ?_, ?_⟩
    · rw [BarSpec.hit_append]; exact ⟨fun a => hwTop a, fun a => hwBf a⟩
    · intro i hi; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact ⟨(eB j).1, (Finset.mem_product.mp (Finset.mem_filter.mp (takePairsEmb_mem _ j)).1).1, (eB j).2, hwBf j⟩
    · intro i hi; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact ⟨(eTop j).2, hwTop j⟩
  · let eB := takePairsEmb (nonChildPairs1 c1 B) (card_nonChildPairs1_ge15 c1 B h2 hsub)
    let wBf : Fin 15 → ↥(Finset.univ \ Wtop : Finset (Fin q)) := fun j => (hdirBot_any (eB j) (takePairsEmb_mem _ j)).choose
    have hwBf : ∀ j, Hit3 (fun u => (pathToDigits (pf u).path53).1) (wBf j).1 r hr (eB j).1 (eB j).2 := fun j => (hdirBot_any (eB j) (takePairsEmb_mem _ j)).choose_spec
    let wBot : Fin 15 ↪ ↥(Finset.univ \ Wtop : Finset (Fin q)) := ⟨wBf, fun a b hab =>
      eB.injective (Prod.ext (hit3_inj_same_row (hwBf a) (congrArg Subtype.val hab ▸ hwBf b)).1
        (hit3_inj_same_row (hwBf a) (congrArg Subtype.val hab ▸ hwBf b)).2)⟩
    have hBM : B ∈ ((Finset.powersetCard 2 (Finset.univ : Finset (Fin 64))).filter fun B' => ¬ B' ⊆ parentBlks c1).toList :=
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h2⟩, hsub⟩)
    refine ⟨_, List.mem_flatMap.mpr ⟨⟨r, hrM⟩, List.mem_attach _ _,
      List.mem_flatMap.mpr ⟨c1, (by simp only [Finset.mem_toList, Finset.mem_univ]),
        List.mem_flatMap.mpr ⟨⟨L, hLM⟩, List.mem_attach _ _,
          List.mem_flatMap.mpr ⟨wTop, (by simp only [Finset.mem_toList, Finset.mem_univ]),
            List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨B, hBM⟩, List.mem_attach _ _,
              List.mem_map.mpr ⟨wBot, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩)⟩⟩⟩⟩,
      rfl, rfl, rfl, ?_, ?_, ?_⟩
    · rw [BarSpec.hit_append]; exact ⟨fun a => hwTop a, fun a => hwBf a⟩
    · intro i hi; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact ⟨(eB j).1, (Finset.mem_product.mp (Finset.mem_filter.mp (takePairsEmb_mem _ j)).1).1, (eB j).2, hwBf j⟩
    · intro i hi; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact ⟨(eTop j).2, hwTop j⟩

/-! ### 4. Second `2`-Block Row `r2 < r*` Bound (`tSrTwo`) -/

def E_sr2_two (P : List HMsgBody) : Prop :=
  (∀ r : Fin R_MID, (closedBlocksAt P r).card ≤ 2) ∧
  ∃ r1 r2 : Fin R_MID, r2.val < r1.val ∧
    (closedBlocksAt P r1).card = 2 ∧ (closedBlocksAt P r2).card = 2

/-- Weighted `BarSpec` entry for `tSrTwo` union bounds. -/
structure WeightedBars (q : Nat) where
  m : Nat
  bs : BarSpec q m

def WeightedBars.wt {q : Nat} (wb : WeightedBars q) : ℚ := ((512 : ℚ) ^ wb.m)⁻¹

theorem avgPi_exists_wb_le {q : Nat} (L : List (WeightedBars q)) :
    avgPi (Fin 17 × Fin q) (Fin 8) (fun g => if ∃ wb ∈ L, wb.bs.hit g then (1 : ℚ) else 0) ≤
      (L.map WeightedBars.wt).sum := by
  classical
  induction L with
  | nil => simp [avgPi_const]
  | cons wb tl ih =>
      have hpt : ∀ g, (if ∃ x ∈ wb :: tl, x.bs.hit g then (1 : ℚ) else 0) ≤
          (if wb.bs.hit g then 1 else 0) + (if ∃ x ∈ tl, x.bs.hit g then 1 else 0) := fun g => by
        by_cases h1 : ∃ x ∈ wb :: tl, x.bs.hit g <;> by_cases h2 : wb.bs.hit g <;> by_cases h3 : ∃ x ∈ tl, x.bs.hit g <;>
          simp only [h1, h2, h3, ↓reduceIte] <;> try norm_num
        exfalso; rcases h1 with ⟨x, hm, hx⟩
        rcases List.mem_cons.mp hm with rfl | htl
        · exact h2 hx
        · exact h3 ⟨x, htl, hx⟩
      refine (avgPi_mono hpt).trans ?_
      rw [avgPi_add, avgPi_barSpec_hit]
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add le_rfl ih

/-- Exact rational non-saturation of `fR3`, `fSr2Far`, `fSr2A`, `fSr2B` for `q ≤ 84`! -/
def fSr2A_q (q : Nat) : ℚ :=
  let pSrA := pSrA_q q
  let pSrB := pSrB_q q
  let fR3B := if q ≥ 14 then qMulNat (64 * 56) (exactFallPow (q - 14) 5 9) *
    qAdd (qMulNat 28 (exactFallPow (q - 5) 14 9)) (qMulNat 448 (exactFallPow (q - 5) 15 9)) else 0
  let fR3 := qAdd (qMulNat 2016 (exactFallPow q 16 9)) fR3B
  let fSr2Far := qAdd (qAdd pSrA pSrB) fR3
  qAdd fSr2Far (if q ≥ 16 then qMulNat (2 * 2016 * 784) (exactFallPow (q - 16) 12 9) else 0)

def fSr2B_q (q : Nat) : ℚ :=
  let pSrA := pSrA_q q
  let pSrB := pSrB_q q
  let fR3B := if q ≥ 14 then qMulNat (64 * 56) (exactFallPow (q - 14) 5 9) *
    qAdd (qMulNat 28 (exactFallPow (q - 5) 14 9)) (qMulNat 448 (exactFallPow (q - 5) 15 9)) else 0
  let fR3 := qAdd (qMulNat 2016 (exactFallPow q 16 9)) fR3B
  let fSr2Far := qAdd (qAdd pSrA pSrB) fR3
  qAdd fSr2Far (if q ≥ 14 then qMulNat (2 * 2016 * 3136) (exactFallPow (q - 14) 10 9) else 0)

/-- Extend any `b : SR2Base q` by a second `2`-block row `r2 < b.rStar` (total weight `≤ b.wt * (if b.hasTop then fSr2B_q q else fSr2A_q q)`). -/
private def nc12Set (bStar B2 : Finset (Fin 64)) : Finset (Fin 64 × Fin 8) :=
  (B2 ×ˢ (Finset.univ : Finset (Fin 8))).filter fun bl => childBlk bl.1 bl.2 ∉ bStar

private theorem card_nc12_ge (bStar B2 : Finset (Fin 64)) (hbStar : bStar.card = 2) (hB2 : B2.card = 2) :
    12 ≤ (nc12Set bStar B2).card := by
  have hbi : nc12Set bStar B2 =
      B2.biUnion fun blk => (Finset.univ \ childLeaves blk bStar).image (fun lf => (blk, lf)) := by
    ext ⟨blk, lf⟩; simp only [nc12Set, childLeaves, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨blk, h1, lf, ⟨trivial, fun h => h2 h.2⟩, rfl, rfl⟩,
           fun ⟨_, h1, _, ⟨_, h2⟩, h3, h4⟩ => ⟨h3 ▸ h1, fun h => h2 ⟨trivial, h3.symm ▸ h4.symm ▸ h⟩⟩⟩
  rw [hbi, Finset.card_biUnion]
  · calc 12 = ∑ _blk ∈ B2, 6 := by rw [Finset.sum_const, hB2]; rfl
      _ ≤ ∑ blk ∈ B2, ((Finset.univ \ childLeaves blk bStar).image (fun lf => (blk, lf))).card := by
          refine Finset.sum_le_sum fun blk _ => ?_
          rw [Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.snd h,
            Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
          have := (card_childLeaves_le blk bStar).trans (le_of_eq hbStar); omega
  · intro x _ y _ hxy; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p hp1 hp2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1; obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
    exact hxy (congrArg Prod.fst heq).symm

private def good10Set (badLf : Finset (Fin 8)) (e1 : Fin 64) (B2 : Finset (Fin 64)) : Finset (Fin 64 × Fin 8) :=
  (B2 ×ˢ (Finset.univ \ badLf : Finset (Fin 8))).filter fun bl => childBlk bl.1 bl.2 ≠ e1

private theorem card_good10_ge (badLf : Finset (Fin 8)) (hbad2 : badLf.card ≤ 2) (e1 : Fin 64)
    (B2 : Finset (Fin 64)) (hB2 : B2.card = 2) :
    10 ≤ (good10Set badLf e1 B2).card := by
  have hbi : good10Set badLf e1 B2 =
      B2.biUnion fun blk => (Finset.univ \ (badLf ∪ childLeaves blk {e1})).image (fun lf => (blk, lf)) := by
    ext ⟨blk, lf⟩; simp only [good10Set, childLeaves, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, not_or, Prod.mk.injEq]
    exact ⟨fun ⟨⟨h1, _, h2⟩, h3⟩ => ⟨blk, h1, lf, ⟨trivial, h2, fun h => h3 h.2⟩, rfl, rfl⟩,
           fun ⟨_, h1, _, ⟨_, h2, h3⟩, h4, h5⟩ => ⟨⟨h4 ▸ h1, trivial, h5 ▸ h2⟩, fun h => h3 ⟨trivial, h4.symm ▸ h5.symm ▸ h⟩⟩⟩
  rw [hbi, Finset.card_biUnion]
  · calc 10 = ∑ _blk ∈ B2, 5 := by rw [Finset.sum_const, hB2]; rfl
      _ ≤ ∑ blk ∈ B2, ((Finset.univ \ (badLf ∪ childLeaves blk {e1})).image (fun lf => (blk, lf))).card := by
          refine Finset.sum_le_sum fun blk _ => ?_
          rw [Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.snd h,
            Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
          have hcl1 : (childLeaves blk {e1}).card ≤ 1 := (card_childLeaves_le blk {e1}).trans (by simp)
          have hu := Finset.card_union_le badLf (childLeaves blk {e1})
          omega
  · intro x _ y _ hxy; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p hp1 hp2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1; obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
    exact hxy (congrArg Prod.fst heq).symm

private def nc10Set (bStar B2 : Finset (Fin 64)) (cTop : Fin 64) : Finset (Fin 64 × Fin 8) :=
  (B2 ×ˢ (Finset.univ : Finset (Fin 8))).filter fun bl => childBlk bl.1 bl.2 ∉ bStar ∧ bl.2 ≠ ⟨cTop.val / 8, by omega⟩

private theorem card_nc10_ge (bStar B2 : Finset (Fin 64)) (cTop : Fin 64) (hbStar : bStar.card = 2) (hB2 : B2.card = 2) :
    10 ≤ (nc10Set bStar B2 cTop).card := by
  let lfBad : Fin 8 := ⟨cTop.val / 8, by omega⟩
  have hbi : nc10Set bStar B2 cTop =
      B2.biUnion fun blk => (Finset.univ \ (childLeaves blk bStar ∪ {lfBad})).image (fun lf => (blk, lf)) := by
    ext ⟨blk, lf⟩; simp only [nc10Set, lfBad, childLeaves, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, not_or, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨blk, h1, lf, ⟨trivial, fun h => h2 h.2, h3⟩, rfl, rfl⟩,
           fun ⟨_, h1, _, ⟨_, h2, h3⟩, h4, h5⟩ => ⟨h4 ▸ h1, fun h => h2 ⟨trivial, h4.symm ▸ h5.symm ▸ h⟩, h5 ▸ h3⟩⟩
  rw [hbi, Finset.card_biUnion]
  · refine le_trans (show 10 = ∑ _blk ∈ B2, 5 by rw [Finset.sum_const, hB2]; rfl).le ?_
    refine Finset.sum_le_sum fun blk _ => ?_
    rw [Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.snd h,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have h1 := (card_childLeaves_le blk bStar).trans (le_of_eq hbStar)
    have hu := Finset.card_union_le (childLeaves blk bStar) {lfBad}
    simp only [Finset.card_singleton] at hu; omega
  · intro x _ y _ hxy; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p hp1 hp2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1; obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
    exact hxy (congrArg Prod.fst heq).symm

noncomputable def extendSrTwo {q : Nat} (b : SR2Base q) : List (WeightedBars q) :=
  -- Helper: bars at row `r2` with `r2.val ≤ b.rStar.val - 4` (or `r2 = b.rStar - 3` unclosed) are AUTOMATICALLY disjoint from `b.bs`!
  -- (1) `r2 ≤ r* - 4` (either Case A `baseAList` or Case B `baseBList` with `r2 + 3 ≤ r* - 1`):
  let brFarA : List (WeightedBars q) :=
    (baseAList q).filterMap fun b2 =>
      if h : b2.rStar.val + 4 ≤ b.rStar.val then
        some ⟨b.mTot + b2.mTot, b.bs.append b2.bs
          (fun a1 a2 => Or.inr (Or.inr (by
            rcases b.hrow_mem a1 with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> rcases b2.hrow_mem a2 with ⟨h2, _⟩ | ⟨_, h2, _⟩ <;>
              (try rw [h1]) <;> (try rw [h2]) <;> omega)))
          (fun a1 a2 hr _ => by
            have hv := congrArg Fin.val hr
            rcases b.hrow_mem a1 with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> rcases b2.hrow_mem a2 with ⟨h2, _⟩ | ⟨_, h2, _⟩ <;>
              (try rw [h1] at hv) <;> (try rw [h2] at hv) <;> omega)⟩
      else none
  let brFarB : List (WeightedBars q) :=
    (baseBList q).filterMap fun b2 =>
      if h : b2.rStar.val + 4 ≤ b.rStar.val then
        some ⟨b.mTot + b2.mTot, b.bs.append b2.bs
          (fun a1 a2 => Or.inr (Or.inr (by
            rcases b.hrow_mem a1 with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> rcases b2.hrow_mem a2 with ⟨h2, _⟩ | ⟨_, h2, _⟩ <;>
              (try rw [h1]) <;> (try rw [h2]) <;> omega)))
          (fun a1 a2 hr _ => by
            have hv := congrArg Fin.val hr
            rcases b.hrow_mem a1 with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> rcases b2.hrow_mem a2 with ⟨h2, _⟩ | ⟨_, h2, _⟩ <;>
              (try rw [h1] at hv) <;> (try rw [h2] at hv) <;> omega)⟩
      else none
  -- (2) `r2 = r* - 3`: either all 16 direct hits (`2016 * (q)_16`), OR `d1` at `r* - 2` (`64 * 56 * (q-14)_5`) + `B2` (`28*(q-5)_14 + 448*(q-5)_15`)!
  let brR3 : List (WeightedBars q) :=
    if hr3 : 4 ≤ b.rStar.val then
      let r2 : Fin R_MID := ⟨b.rStar.val - 3, by have := b.rStar.isLt; unfold R_MID at *; omega⟩
      let r2p1 : Fin R_MID := ⟨b.rStar.val - 2, by have := b.rStar.isLt; unfold R_MID at *; omega⟩
      -- 2a: all 16 direct hits at `r2` (distance 3 from `r*`, automatic bar disjointness from `b.bs`!)
      let br3a : List (WeightedBars q) :=
        (Finset.powersetCard 2 (Finset.univ : Finset (Fin 64))).toList.attach.flatMap fun ⟨B2, hBM⟩ =>
          have hB2 : B2.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hBM)).2
          (Finset.univ : Finset (Fin 16 ↪ Fin q)).toList.map fun w =>
            let b2 := BarSpec.singleRow r2 (by dsimp [r2]; omega) (allLeavesEmb 2 B2 hB2) w
            ⟨b.mTot + 16, b.bs.append b2
              (fun a1 _ => Or.inr (Or.inr (by rcases b.hrow_mem a1 with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> (try rw [h1]) <;> dsimp [b2, BarSpec.singleRow, r2] <;> omega)))
              (fun a1 _ hr _ => by have hv := congrArg Fin.val hr; rcases b.hrow_mem a1 with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> (try rw [h1] at hv) <;> dsimp [b2, BarSpec.singleRow, r2] at hv <;> omega)⟩
      -- 2b: `d1` at `r* - 2`, `L5` (`56`) leaves with `w5 ⊆ univ \ b.Wstar` (`|Wstar| ≥ 14`), + `B2` at `r* - 3` with ≥1 block in `parentBlks d1`!
      let L5 : Finset (Finset (Fin 8)) := Finset.powersetCard 5 Finset.univ
      let br3b : List (WeightedBars q) :=
        (Finset.univ : Finset (Fin 64)).toList.flatMap fun d1 =>
          L5.toList.attach.flatMap fun ⟨L, hLM⟩ =>
            have hL : L.card = 5 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hLM)).2
            let eL : Fin 5 ↪ Fin 64 × Fin 8 :=
              { toFun := fun j => (d1, finsetEmb L (Fin.cast hL.symm j))
                inj' := fun a b h => by dsimp only at h; exact Fin.cast_injective _ ((finsetEmb L).injective (congrArg Prod.snd h)) }
            (Finset.univ : Finset (Fin 5 ↪ ↥(Finset.univ \ b.Wstar : Finset (Fin q)))).toList.flatMap fun w5 =>
              let w5' : Fin 5 ↪ Fin q := w5.trans (Function.Embedding.subtype _)
              let W5 : Finset (Fin q) := Finset.univ.image w5'
              let bMid := BarSpec.singleRow r2p1 (by dsimp [r2p1]; omega) eL w5'
              let bsMid := b.bs.append bMid
                (fun a1 a2 => by
                  rcases b.hrow_mem a1 with ⟨h1, _⟩ | ⟨_, h1, _⟩
                  · left; exact fun heq => by dsimp [bMid, BarSpec.singleRow, w5'] at heq; simp only [Function.Embedding.trans_apply, Function.Embedding.coe_subtype] at heq; exact (Finset.mem_sdiff.mp (w5 a2).2).2 (by rw [← heq]; exact b.hWstar_bars a1 h1)
                  · right; right; dsimp [bMid, BarSpec.singleRow, r2p1]; omega)
                (fun a1 _ hr _ => by have hv := congrArg Fin.val hr; rcases b.hrow_mem a1 with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> (try rw [h1] at hv) <;> dsimp [bMid, BarSpec.singleRow, r2p1] at hv <;> omega)
              -- Both in `parentBlks d1` (`28`), 14 bars from `univ \ W5`:
              let br3b1 : List (WeightedBars q) :=
                (Finset.powersetCard 2 (parentBlks d1)).toList.attach.flatMap fun ⟨B2, hBM⟩ =>
                  have hB2 : B2.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hBM)).2
                  (Finset.univ : Finset (Fin 14 ↪ ↥(Finset.univ \ W5 : Finset (Fin q)))).toList.map fun w14 =>
                    let b2 := BarSpec.singleRow r2 (by dsimp [r2]; omega) (takePairsEmb (nonChildPairs1 d1 B2) (card_nonChildPairs1_ge14 d1 B2 hB2))
                      (w14.trans (Function.Embedding.subtype _))
                    ⟨(b.mTot + 5) + 14, bsMid.append b2
                      (fun a1 a2 => Fin.addCases
                        (fun u1 => Or.inr (Or.inr (by simp only [bsMid, BarSpec.append, Fin.append_left, b2, BarSpec.singleRow, r2]; rcases b.hrow_mem u1 with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> (try rw [h1]) <;> omega)))
                        (fun u2 => Or.inl fun heq => by simp only [bsMid, BarSpec.append, Fin.append_right, bMid, b2, BarSpec.singleRow, Function.Embedding.trans_apply, Function.Embedding.coe_subtype] at heq; exact (Finset.mem_sdiff.mp (w14 a2).2).2 (Finset.mem_image.mpr ⟨u2, Finset.mem_univ _, heq⟩)) a1)
                      (fun a1 _ => Fin.addCases
                        (fun u1 hr _ => by have hv := congrArg Fin.val hr; dsimp [bsMid, BarSpec.append, b2, BarSpec.singleRow, r2] at hv; simp only [Fin.append_left] at hv; rcases b.hrow_mem u1 with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> (try rw [h1] at hv) <;> omega)
                        (fun _ hr _ => by have hv := congrArg Fin.val hr; dsimp [bsMid, BarSpec.append, bMid, b2, BarSpec.singleRow, r2, r2p1] at hv; simp only [Fin.append_right] at hv; omega) a1)⟩
              -- Exactly 1 in `parentBlks d1` and 1 outside (`8 * 56 = 448`), 15 bars from `univ \ W5`:
              let B2mix : Finset (Finset (Fin 64)) :=
                (parentBlks d1 ×ˢ (Finset.univ \ parentBlks d1)).image fun p => {p.1, p.2}
              let br3b2 : List (WeightedBars q) :=
                B2mix.toList.attach.flatMap fun ⟨B2, hBM⟩ =>
                  have hB2_info : B2.card = 2 ∧ ¬ B2 ⊆ parentBlks d1 := by
                    obtain ⟨⟨p1, p2⟩, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hBM)
                    have h1 := (Finset.mem_product.mp hp).1
                    have h2 := (Finset.mem_sdiff.mp (Finset.mem_product.mp hp).2).2
                    have hne : p1 ≠ p2 := fun h => h2 (h ▸ h1)
                    exact ⟨Finset.card_pair hne, fun hs => h2 (hs (by simp))⟩
                  (Finset.univ : Finset (Fin 15 ↪ ↥(Finset.univ \ W5 : Finset (Fin q)))).toList.map fun w15 =>
                    let b2 := BarSpec.singleRow r2 (by dsimp [r2]; omega)
                      (takePairsEmb (nonChildPairs1 d1 B2) (card_nonChildPairs1_ge15 d1 B2 hB2_info.1 hB2_info.2))
                      (w15.trans (Function.Embedding.subtype _))
                    ⟨(b.mTot + 5) + 15, bsMid.append b2
                      (fun a1 a2 => Fin.addCases
                        (fun u1 => Or.inr (Or.inr (by simp only [bsMid, BarSpec.append, Fin.append_left, b2, BarSpec.singleRow, r2]; rcases b.hrow_mem u1 with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> (try rw [h1]) <;> omega)))
                        (fun u2 => Or.inl fun heq => by simp only [bsMid, BarSpec.append, Fin.append_right, bMid, b2, BarSpec.singleRow, Function.Embedding.trans_apply, Function.Embedding.coe_subtype] at heq; exact (Finset.mem_sdiff.mp (w15 a2).2).2 (Finset.mem_image.mpr ⟨u2, Finset.mem_univ _, heq⟩)) a1)
                      (fun a1 _ => Fin.addCases
                        (fun u1 hr _ => by have hv := congrArg Fin.val hr; dsimp [bsMid, BarSpec.append, b2, BarSpec.singleRow, r2] at hv; simp only [Fin.append_left] at hv; rcases b.hrow_mem u1 with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> (try rw [h1] at hv) <;> omega)
                        (fun _ hr _ => by have hv := congrArg Fin.val hr; dsimp [bsMid, BarSpec.append, bMid, b2, BarSpec.singleRow, r2, r2p1] at hv; simp only [Fin.append_right] at hv; omega) a1)⟩
              br3b1 ++ br3b2
      br3a ++ br3b
    else []
  -- (3) Near `r2 ∈ {r* - 2, r* - 1}`:
  let brNear : List (WeightedBars q) :=
    if htop : b.hasTop = false then
      -- Case A (`|b.Wstar| = 16`):
      -- 3A1: `r2 = r* - 1`, `2016` pairs, `12` deterministic non-child-closed leaves from `univ \ b.Wstar`!
      let brA1 : List (WeightedBars q) :=
        if hr1 : 2 ≤ b.rStar.val then
          let r2 : Fin R_MID := ⟨b.rStar.val - 1, by have := b.rStar.isLt; unfold R_MID at *; omega⟩
          (Finset.powersetCard 2 (Finset.univ : Finset (Fin 64))).toList.attach.flatMap fun ⟨B2, hBM⟩ =>
            have hB2 : B2.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hBM)).2
            let nc := nc12Set b.bStar B2
            have hnc12 : 12 ≤ nc.card := card_nc12_ge b.bStar B2 b.hbStar hB2
            (Finset.univ : Finset (Fin 12 ↪ ↥(Finset.univ \ b.Wstar : Finset (Fin q)))).toList.map fun w12 =>
              let b2 := BarSpec.singleRow r2 (by dsimp [r2]; omega) (takePairsEmb nc hnc12) (w12.trans (Function.Embedding.subtype _))
              ⟨b.mTot + 12, b.bs.append b2
                (fun a1 a2 => Or.inl fun heq => by
                  rcases b.hrow_mem a1 with ⟨h1, _⟩ | ⟨ht, _, _⟩
                  · dsimp [b2, BarSpec.singleRow] at heq; simp only [Function.Embedding.trans_apply, Function.Embedding.coe_subtype] at heq; exact (Finset.mem_sdiff.mp (w12 a2).2).2 (by rw [← heq]; exact b.hWstar_bars a1 h1)
                  · simp [htop] at ht)
                (fun a1 _ hr _ => by
                  have hv := congrArg Fin.val hr
                  rcases b.hrow_mem a1 with ⟨h1, _⟩ | ⟨ht, _, _⟩
                  · rw [h1] at hv; dsimp [b2, BarSpec.singleRow, r2] at hv; omega
                  · simp [htop] at ht)⟩
        else []
      -- 3A2: `r2 = r* - 2`, no child-closed leaf into `r* - 1` (`2016` pairs, `12` deterministic leaves avoiding `b.bStar.image (·/8)` from `univ \ b.Wstar`),
      -- PLUS `e1` at `r* - 1` (`64` choices, `6` deterministic leaves) + `B2` with ≥1 parent of `e1` (`≤ 8 * 64 = 512`, `10` deterministic leaves)!
      let brA2 : List (WeightedBars q) :=
        if hr2 : 3 ≤ b.rStar.val then
          let r2 : Fin R_MID := ⟨b.rStar.val - 2, by have := b.rStar.isLt; unfold R_MID at *; omega⟩
          let r2p1 : Fin R_MID := ⟨b.rStar.val - 1, by have := b.rStar.isLt; unfold R_MID at *; omega⟩
          let badLf : Finset (Fin 8) := b.bStar.image fun blk : Fin 64 => (⟨blk.val / 8, by omega⟩ : Fin 8)
          have hbad2 : badLf.card ≤ 2 := Finset.card_image_le.trans (le_of_eq b.hbStar)
          let brA2_free : List (WeightedBars q) :=
            (Finset.powersetCard 2 (Finset.univ : Finset (Fin 64))).toList.attach.flatMap fun ⟨B2, hBM⟩ =>
              have hB2 : B2.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hBM)).2
              let good := B2 ×ˢ (Finset.univ \ badLf : Finset (Fin 8))
              have hgc : 12 ≤ good.card := by
                rw [Finset.card_product, hB2, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
              (Finset.univ : Finset (Fin 12 ↪ ↥(Finset.univ \ b.Wstar : Finset (Fin q)))).toList.map fun w12 =>
                let b2 := BarSpec.singleRow r2 (by dsimp [r2]; omega) (takePairsEmb good hgc) (w12.trans (Function.Embedding.subtype _))
                ⟨b.mTot + 12, b.bs.append b2
                  (fun a1 a2 => Or.inl fun heq => by
                    rcases b.hrow_mem a1 with ⟨h1, _⟩ | ⟨ht, _, _⟩
                    · dsimp [b2, BarSpec.singleRow] at heq; simp only [Function.Embedding.trans_apply, Function.Embedding.coe_subtype] at heq; exact (Finset.mem_sdiff.mp (w12 a2).2).2 (by rw [← heq]; exact b.hWstar_bars a1 h1)
                    · simp [htop] at ht)
                  (fun a1 _ hr _ => by
                    have hv := congrArg Fin.val hr
                    rcases b.hrow_mem a1 with ⟨h1, _⟩ | ⟨ht, _, _⟩
                    · rw [h1] at hv; dsimp [b2, BarSpec.singleRow, r2] at hv; omega
                    · simp [htop] at ht)⟩
          let brA2_e1 : List (WeightedBars q) :=
            (Finset.univ : Finset (Fin 64)).toList.flatMap fun e1 =>
              let e1Good := ({e1} : Finset (Fin 64)) ×ˢ (Finset.univ \ childLeaves e1 b.bStar : Finset (Fin 8))
              have he1c : 6 ≤ e1Good.card := by
                rw [Finset.card_product, Finset.card_singleton, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
                have := (card_childLeaves_le e1 b.bStar).trans (le_of_eq b.hbStar); omega
              (Finset.univ : Finset (Fin 6 ↪ ↥(Finset.univ \ b.Wstar : Finset (Fin q)))).toList.flatMap fun w6 =>
                let w6' : Fin 6 ↪ Fin q := w6.trans (Function.Embedding.subtype _)
                let W6 : Finset (Fin q) := Finset.univ.image w6'
                let bE1 := BarSpec.singleRow r2p1 (by dsimp [r2p1]; omega) (takePairsEmb e1Good he1c) w6'
                let bsE1 := b.bs.append bE1
                  (fun a1 a2 => Or.inl fun heq => by
                    rcases b.hrow_mem a1 with ⟨h1, _⟩ | ⟨ht, _, _⟩
                    · dsimp [bE1, BarSpec.singleRow, w6'] at heq; simp only [Function.Embedding.trans_apply, Function.Embedding.coe_subtype] at heq; exact (Finset.mem_sdiff.mp (w6 a2).2).2 (by rw [← heq]; exact b.hWstar_bars a1 h1)
                    · simp [htop] at ht)
                  (fun a1 _ hr _ => by
                    have hv := congrArg Fin.val hr
                    rcases b.hrow_mem a1 with ⟨h1, _⟩ | ⟨ht, _, _⟩
                    · rw [h1] at hv; dsimp [bE1, BarSpec.singleRow, r2p1] at hv; omega
                    · simp [htop] at ht)
                let B2par := (parentBlks e1 ×ˢ (Finset.univ : Finset (Fin 64))).filter (fun p => p.1 ≠ p.2) |>.image fun p => ({p.1, p.2} : Finset (Fin 64))
                B2par.toList.attach.flatMap fun ⟨B2, hBM⟩ =>
                  have hB2 : B2.card = 2 := by
                    obtain ⟨⟨p1, p2⟩, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hBM)
                    exact Finset.card_pair (Finset.mem_filter.mp hp).2
                  let good10 := good10Set badLf e1 B2
                  have hg10 : 10 ≤ good10.card := card_good10_ge badLf hbad2 e1 B2 hB2
                  (Finset.univ : Finset (Fin 10 ↪ ↥(Finset.univ \ (b.Wstar ∪ W6) : Finset (Fin q)))).toList.map fun w10 =>
                    let b2 := BarSpec.singleRow r2 (by dsimp [r2]; omega) (takePairsEmb good10 hg10) (w10.trans (Function.Embedding.subtype _))
                    ⟨(b.mTot + 6) + 10, bsE1.append b2
                      (fun a1 a2 => Fin.addCases
                        (fun u1 => Or.inl fun heq => by
                          rcases b.hrow_mem u1 with ⟨h1, _⟩ | ⟨ht, _, _⟩
                          · dsimp [bsE1, BarSpec.append, b2, BarSpec.singleRow] at heq; simp only [Fin.append_left, Function.Embedding.trans_apply, Function.Embedding.coe_subtype] at heq; exact (Finset.mem_sdiff.mp (w10 a2).2).2 (Finset.mem_union_left _ (by rw [← heq]; exact b.hWstar_bars u1 h1))
                          · simp [htop] at ht)
                        (fun u2 => Or.inl fun heq => by dsimp [bsE1, BarSpec.append, bE1, b2, BarSpec.singleRow] at heq; simp only [Fin.append_right, Function.Embedding.trans_apply, Function.Embedding.coe_subtype] at heq; exact (Finset.mem_sdiff.mp (w10 a2).2).2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u2, Finset.mem_univ _, heq⟩))) a1)
                      (fun a1 _ => Fin.addCases
                        (fun u1 hr _ => by have hv := congrArg Fin.val hr; dsimp [bsE1, BarSpec.append, b2, BarSpec.singleRow, r2] at hv; simp only [Fin.append_left] at hv; rcases b.hrow_mem u1 with ⟨h1, _⟩ | ⟨ht, _, _⟩; rw [h1] at hv; omega; simp [htop] at ht)
                        (fun _ hr _ => by have hv := congrArg Fin.val hr; dsimp [bsE1, BarSpec.append, bE1, b2, BarSpec.singleRow, r2, r2p1] at hv; simp only [Fin.append_right] at hv; omega) a1)⟩
          brA2_free ++ brA2_e1
        else []
      brA1 ++ brA2
    else
      -- Case B (`b.hasTop = true`, `|b.Wstar| ≥ 14`, `|b.Wtop| = 7`):
      -- 3B1: `r2 = r* - 1`, `2016` pairs, `10` deterministic leaves avoiding `childLeaves _ b.bStar ∪ {b.cTop/8}` from `univ \ (Wstar ∪ Wtop)`!
      let brB1 : List (WeightedBars q) :=
        if hr1 : 2 ≤ b.rStar.val then
          let r2 : Fin R_MID := ⟨b.rStar.val - 1, by have := b.rStar.isLt; unfold R_MID at *; omega⟩
          (Finset.powersetCard 2 (Finset.univ : Finset (Fin 64))).toList.attach.flatMap fun ⟨B2, hBM⟩ =>
            have hB2 : B2.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hBM)).2
            let nc := nc10Set b.bStar B2 b.cTop
            have hnc10 : 10 ≤ nc.card := card_nc10_ge b.bStar B2 b.cTop b.hbStar hB2
            (Finset.univ : Finset (Fin 10 ↪ ↥(Finset.univ \ (b.Wstar ∪ b.Wtop) : Finset (Fin q)))).toList.map fun w10 =>
              let b2 := BarSpec.singleRow r2 (by dsimp [r2]; omega) (takePairsEmb nc hnc10) (w10.trans (Function.Embedding.subtype _))
              ⟨b.mTot + 10, b.bs.append b2
                (fun a1 a2 => Or.inl fun heq => by
                  rcases b.hrow_mem a1 with ⟨h1, _⟩ | ⟨_, h1, _⟩
                  · dsimp [b2, BarSpec.singleRow] at heq; simp only [Function.Embedding.trans_apply, Function.Embedding.coe_subtype] at heq; exact (Finset.mem_sdiff.mp (w10 a2).2).2 (Finset.mem_union_left _ (by rw [← heq]; exact b.hWstar_bars a1 h1))
                  · dsimp [b2, BarSpec.singleRow] at heq; simp only [Function.Embedding.trans_apply, Function.Embedding.coe_subtype] at heq; exact (Finset.mem_sdiff.mp (w10 a2).2).2 (Finset.mem_union_right _ (by rw [← heq]; exact b.hWtop_bars a1 h1)))
                (fun a1 _ hr _ => by
                  have hv := congrArg Fin.val hr
                  rcases b.hrow_mem a1 with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> (try rw [h1] at hv) <;> dsimp [b2, BarSpec.singleRow, r2] at hv <;> omega)⟩
        else []
      -- 3B2: `r2 = r* - 2`, `2016` pairs × `56 * 56 = 3136` leaf 5-subsets (`L5 × L5`), `10` bars from `univ \ b.Wstar` (`|Wstar| ≥ 14`)!
      let L5 : Finset (Finset (Fin 8)) := Finset.powersetCard 5 Finset.univ
      let brB2 : List (WeightedBars q) :=
        if hr2 : 3 ≤ b.rStar.val then
          let r2 : Fin R_MID := ⟨b.rStar.val - 2, by have := b.rStar.isLt; unfold R_MID at *; omega⟩
          (Finset.powersetCard 2 (Finset.univ : Finset (Fin 64))).toList.attach.flatMap fun ⟨B2, hBM⟩ =>
            have hB2 : B2.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hBM)).2
            let b0 := finsetEmb B2 (Fin.cast hB2.symm ⟨0, by decide⟩)
            let b1 := finsetEmb B2 (Fin.cast hB2.symm ⟨1, by decide⟩)
            have hne : b0 ≠ b1 := fun h => by
              have := Fin.cast_injective hB2.symm ((finsetEmb B2).injective h)
              exact absurd (congrArg Fin.val this) (by decide)
            L5.toList.attach.flatMap fun ⟨L1, hL1M⟩ =>
              have hL1 : L1.card = 5 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hL1M)).2
              L5.toList.attach.flatMap fun ⟨L2, hL2M⟩ =>
                have hL2 : L2.card = 5 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hL2M)).2
                let e10 : Fin 10 ↪ Fin 64 × Fin 8 :=
                  { toFun := fun j => if h : j.val < 5 then (b0, finsetEmb L1 (Fin.cast hL1.symm ⟨j.val, h⟩))
                      else (b1, finsetEmb L2 (Fin.cast hL2.symm ⟨j.val - 5, by omega⟩))
                    inj' := fun x y hxy => by
                      by_cases hx : x.val < 5 <;> by_cases hy : y.val < 5
                      · simp only [hx, hy, ↓reduceDIte, Prod.mk.injEq] at hxy
                        have := Fin.cast_injective hL1.symm ((finsetEmb L1).injective hxy.2)
                        exact Fin.ext (by simpa using congrArg Fin.val this)
                      · simp only [hx, hy, ↓reduceDIte, Prod.mk.injEq] at hxy; exact absurd hxy.1 hne
                      · simp only [hx, hy, ↓reduceDIte, Prod.mk.injEq] at hxy; exact absurd hxy.1.symm hne
                      · simp only [hx, hy, ↓reduceDIte, Prod.mk.injEq] at hxy
                        have := Fin.cast_injective hL2.symm ((finsetEmb L2).injective hxy.2)
                        have hv := congrArg Fin.val this; dsimp at hv; exact Fin.ext (by omega) }
                (Finset.univ : Finset (Fin 10 ↪ ↥(Finset.univ \ b.Wstar : Finset (Fin q)))).toList.map fun w10 =>
                  let b2 := BarSpec.singleRow r2 (by dsimp [r2]; omega) e10 (w10.trans (Function.Embedding.subtype _))
                  ⟨b.mTot + 10, b.bs.append b2
                    (fun a1 a2 => by
                      rcases b.hrow_mem a1 with ⟨h1, _⟩ | ⟨_, h1, _⟩
                      · left; exact fun heq => by dsimp [b2, BarSpec.singleRow] at heq; simp only [Function.Embedding.trans_apply, Function.Embedding.coe_subtype] at heq; exact (Finset.mem_sdiff.mp (w10 a2).2).2 (by rw [← heq]; exact b.hWstar_bars a1 h1)
                      · right; right; dsimp [b2, BarSpec.singleRow, r2]; omega)
                    (fun a1 _ hr _ => by
                      have hv := congrArg Fin.val hr
                      rcases b.hrow_mem a1 with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> (try rw [h1] at hv) <;> dsimp [b2, BarSpec.singleRow, r2] at hv <;> omega)⟩
        else []
      brB1 ++ brB2
  brFarA ++ brFarB ++ brR3 ++ brNear

/-- Exact weight bound for `extendSrTwo b` (`≤ b.wt * (if b.hasTop then fSr2B_q q else fSr2A_q q)`). -/
theorem sum_extendSrTwo_wt_le {q : Nat} (hq : q ≤ 84) (b : SR2Base q) :
    ((extendSrTwo b).map WeightedBars.wt).sum ≤ b.wt * (if b.hasTop then fSr2B_q q else fSr2A_q q) := by
  have hbw : 0 ≤ b.wt := b.wt_nonneg
  -- First prove non-saturation of `fR3B`, `fR3`, `fSr2Far`, `fSr2A_q`, `fSr2B_q` for `q ≤ 84`!
  set fR3B : ℚ := if q ≥ 14 then qMulNat (64 * 56) (exactFallPow (q - 14) 5 9) *
    qAdd (qMulNat 28 (exactFallPow (q - 5) 14 9)) (qMulNat 448 (exactFallPow (q - 5) 15 9)) else 0
  set fR3 : ℚ := qAdd (qMulNat 2016 (exactFallPow q 16 9)) fR3B
  set fSr2Far : ℚ := qAdd (qAdd (pSrA_q q) (pSrB_q q)) fR3
  have hfR3B_eq : fR3B = if q ≥ 14 then
      ((64 * 56 : Nat) : ℚ) * exactFallPow (q - 14) 5 9 *
        (((28 : Nat) : ℚ) * exactFallPow (q - 5) 14 9 + ((448 : Nat) : ℚ) * exactFallPow (q - 5) 15 9) else 0 := by
    dsimp [fR3B]; split_ifs with hq14
    · have e0 := qMulNat_eq_mul_of_le_one (mul_exactFallPow_le_of_q_le (c := 64 * 56) (k := 5) (show q - 14 ≤ 70 by omega) (by norm_num))
      have e1 := qMulNat_eq_mul_of_le_one (mul_exactFallPow_le_of_q_le (c := 28) (k := 14) (show q - 5 ≤ 79 by omega) (by norm_num))
      have e2 := qMulNat_eq_mul_of_le_one (mul_exactFallPow_le_of_q_le (c := 448) (k := 15) (show q - 5 ≤ 79 by omega) (by norm_num))
      rw [e0, e1, e2]; congr 1
      refine qAdd_eq_add_of_le_one ?_
      have h1 : ((28 : Nat) : ℚ) * exactFallPow (q - 5) 14 9 ≤ 1 / 2 :=
        mul_exactFallPow_le_of_q_le_val (show q - 5 ≤ 79 by omega) (by norm_num)
      have h2 : ((448 : Nat) : ℚ) * exactFallPow (q - 5) 15 9 ≤ 1 / 2 :=
        mul_exactFallPow_le_of_q_le_val (show q - 5 ≤ 79 by omega) (by norm_num)
      exact (add_le_add h1 h2).trans (by norm_num)
    · rfl
  have hsmall_A : pSrA_q q ≤ 1 / 8 := by
    rw [pSrA_q_eq hq]
    exact mul_exactFallPow_le_of_q_le_val hq (by norm_num)
  have hsmall_B : pSrB_q q ≤ 1 / 8 := by
    rw [pSrB_q_eq hq]; split_ifs with hq7
    · have h0 : ((14 * 64 * 8 : Nat) : ℚ) * exactFallPow q 7 9 ≤ 1 := mul_exactFallPow_le_of_q_le (k := 7) hq (by norm_num)
      have h1 : ((28 : Nat) : ℚ) * exactFallPow (q - 7) 14 9 ≤ 1 / 16 :=
        mul_exactFallPow_le_of_q_le_val (show q - 7 ≤ 77 by omega) (by norm_num)
      have h2 : ((2016 : Nat) : ℚ) * exactFallPow (q - 7) 15 9 ≤ 1 / 16 :=
        mul_exactFallPow_le_of_q_le_val (show q - 7 ≤ 77 by omega) (by norm_num)
      have hsum : ((28 : Nat) : ℚ) * exactFallPow (q - 7) 14 9 + ((2016 : Nat) : ℚ) * exactFallPow (q - 7) 15 9 ≤ 1 / 8 :=
        (add_le_add h1 h2).trans (by norm_num)
      have hnn : 0 ≤ ((28 : Nat) : ℚ) * exactFallPow (q - 7) 14 9 + ((2016 : Nat) : ℚ) * exactFallPow (q - 7) 15 9 :=
        add_nonneg (mul_nonneg (by norm_num) (exactFallPow_nonneg _ _ _)) (mul_nonneg (by norm_num) (exactFallPow_nonneg _ _ _))
      calc ((14 * 64 * 8 : Nat) : ℚ) * exactFallPow q 7 9 * (((28 : Nat) : ℚ) * exactFallPow (q - 7) 14 9) +
           ((14 * 64 * 8 : Nat) : ℚ) * exactFallPow q 7 9 * (((2016 : Nat) : ℚ) * exactFallPow (q - 7) 15 9)
          = ((14 * 64 * 8 : Nat) : ℚ) * exactFallPow q 7 9 *
              (((28 : Nat) : ℚ) * exactFallPow (q - 7) 14 9 + ((2016 : Nat) : ℚ) * exactFallPow (q - 7) 15 9) := by ring
        _ ≤ 1 * (1 / 8) := mul_le_mul h0 hsum hnn (by norm_num)
        _ = 1 / 8 := by norm_num
    · norm_num
  have hsmall_R3a : qMulNat 2016 (exactFallPow q 16 9) ≤ 1 / 8 :=
    (min_le_right _ _).trans (mul_exactFallPow_le_of_q_le_val hq (by norm_num))
  have hsmall_R3b : fR3B ≤ 1 / 8 := by
    rw [hfR3B_eq]; split_ifs with hq14
    · have h0 : ((64 * 56 : Nat) : ℚ) * exactFallPow (q - 14) 5 9 ≤ 1 := mul_exactFallPow_le_of_q_le (k := 5) (show q - 14 ≤ 70 by omega) (by norm_num)
      have h1 : ((28 : Nat) : ℚ) * exactFallPow (q - 5) 14 9 ≤ 1 / 16 :=
        mul_exactFallPow_le_of_q_le_val (show q - 5 ≤ 79 by omega) (by norm_num)
      have h2 : ((448 : Nat) : ℚ) * exactFallPow (q - 5) 15 9 ≤ 1 / 16 :=
        mul_exactFallPow_le_of_q_le_val (show q - 5 ≤ 79 by omega) (by norm_num)
      have hsum : ((28 : Nat) : ℚ) * exactFallPow (q - 5) 14 9 + ((448 : Nat) : ℚ) * exactFallPow (q - 5) 15 9 ≤ 1 / 8 :=
        (add_le_add h1 h2).trans (by norm_num)
      have hnn : 0 ≤ ((28 : Nat) : ℚ) * exactFallPow (q - 5) 14 9 + ((448 : Nat) : ℚ) * exactFallPow (q - 5) 15 9 :=
        add_nonneg (mul_nonneg (by norm_num) (exactFallPow_nonneg _ _ _)) (mul_nonneg (by norm_num) (exactFallPow_nonneg _ _ _))
      calc ((64 * 56 : Nat) : ℚ) * exactFallPow (q - 14) 5 9 *
             (((28 : Nat) : ℚ) * exactFallPow (q - 5) 14 9 + ((448 : Nat) : ℚ) * exactFallPow (q - 5) 15 9)
          ≤ 1 * (1 / 8) := mul_le_mul h0 hsum hnn (by norm_num)
        _ = 1 / 8 := by norm_num
    · norm_num
  have hsmall_nA : (if q ≥ 16 then qMulNat (2 * 2016 * 784) (exactFallPow (q - 16) 12 9) else 0) ≤ 1 / 4 := by
    split_ifs with hq16
    · exact (min_le_right _ _).trans (mul_exactFallPow_le_of_q_le_val (show q - 16 ≤ 68 by omega) (by norm_num))
    · norm_num
  have hsmall_nB : (if q ≥ 14 then qMulNat (2 * 2016 * 3136) (exactFallPow (q - 14) 10 9) else 0) ≤ 1 / 4 := by
    split_ifs with hq14
    · exact (min_le_right _ _).trans (mul_exactFallPow_le_of_q_le_val (show q - 14 ≤ 70 by omega) (by norm_num))
    · norm_num
  have hfFar_eq : fSr2Far = pSrA_q q + pSrB_q q + (((2016 : Nat) : ℚ) * exactFallPow q 16 9 + fR3B) := by
    have eR3a : qMulNat 2016 (exactFallPow q 16 9) = ((2016 : Nat) : ℚ) * exactFallPow q 16 9 :=
      qMulNat_eq_mul_of_le_one (mul_exactFallPow_le_of_q_le hq (by norm_num))
    have eAB : qAdd (pSrA_q q) (pSrB_q q) = pSrA_q q + pSrB_q q := qAdd_eq_add_of_le_one (by linarith)
    have eR3 : fR3 = qMulNat 2016 (exactFallPow q 16 9) + fR3B := qAdd_eq_add_of_le_one (by linarith)
    dsimp [fSr2Far]; rw [eAB, eR3, eR3a]; exact qAdd_eq_add_of_le_one (by rw [← eR3a]; linarith)
  have hfA_eq : fSr2A_q q = fSr2Far + (if q ≥ 16 then ((2 * 2016 * 784 : Nat) : ℚ) * exactFallPow (q - 16) 12 9 else 0) := by
    have eN : (if q ≥ 16 then qMulNat (2 * 2016 * 784) (exactFallPow (q - 16) 12 9) else 0) =
        (if q ≥ 16 then ((2 * 2016 * 784 : Nat) : ℚ) * exactFallPow (q - 16) 12 9 else 0) := by
      split_ifs with hq16; exact qMulNat_eq_mul_of_le_one (mul_exactFallPow_le_of_q_le (show q - 16 ≤ 68 by omega) (by norm_num)); rfl
    unfold fSr2A_q; dsimp only; rw [← eN]; refine qAdd_eq_add_of_le_one ?_
    have hfFar_le : fSr2Far ≤ 1 / 2 := by
      rw [hfFar_eq]; have : ((2016 : Nat) : ℚ) * exactFallPow q 16 9 ≤ 1 / 8 := by
        simpa [qMulNat_eq_mul_of_le_one (mul_exactFallPow_le_of_q_le hq (by norm_num) : ((2016:Nat):ℚ)*exactFallPow q 16 9 ≤ 1)] using hsmall_R3a
      linarith
    linarith
  have hfB_eq : fSr2B_q q = fSr2Far + (if q ≥ 14 then ((2 * 2016 * 3136 : Nat) : ℚ) * exactFallPow (q - 14) 10 9 else 0) := by
    have eN : (if q ≥ 14 then qMulNat (2 * 2016 * 3136) (exactFallPow (q - 14) 10 9) else 0) =
        (if q ≥ 14 then ((2 * 2016 * 3136 : Nat) : ℚ) * exactFallPow (q - 14) 10 9 else 0) := by
      split_ifs with hq14; exact qMulNat_eq_mul_of_le_one (mul_exactFallPow_le_of_q_le (show q - 14 ≤ 70 by omega) (by norm_num)); rfl
    unfold fSr2B_q; dsimp only; rw [← eN]; refine qAdd_eq_add_of_le_one ?_
    have hfFar_le : fSr2Far ≤ 1 / 2 := by
      rw [hfFar_eq]; have : ((2016 : Nat) : ℚ) * exactFallPow q 16 9 ≤ 1 / 8 := by
        simpa [qMulNat_eq_mul_of_le_one (mul_exactFallPow_le_of_q_le hq (by norm_num) : ((2016:Nat):ℚ)*exactFallPow q 16 9 ≤ 1)] using hsmall_R3a
      linarith
    linarith
  -- Helper for `filterMap` weight bound:
  have hfm_le : ∀ (L : List (SR2Base q)) (p : SR2Base q → Prop) [DecidablePred p]
      (f : (x : SR2Base q) → p x → WeightedBars q),
      (∀ x hx, (f x hx).wt = b.wt * x.wt) →
      ((L.filterMap fun x => if h : p x then some (f x h) else none).map WeightedBars.wt).sum ≤
      b.wt * (L.map SR2Base.wt).sum := by
    intro L p _ f hf
    induction L with
    | nil => simp
    | cons x tl ih =>
        simp only [List.filterMap_cons, List.map_cons, List.sum_cons, mul_add]
        split_ifs with h
        · simp only [List.map_cons, List.sum_cons, hf x h]; linarith
        · linarith [mul_nonneg b.wt_nonneg x.wt_nonneg]
  -- Helper for list sum upper bound
  have hsum_le : ∀ {α : Type} (L : List α) (f : α → ℚ) (B : ℚ), (∀ x ∈ L, f x ≤ B) → (L.map f).sum ≤ (L.length : ℚ) * B := by
    intro α L f B hB; induction L with
    | nil => simp
    | cons a tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]; linarith [hB a (by simp), ih (fun x hx => hB x (by simp [hx]))]
  unfold extendSrTwo; dsimp only
  simp only [List.map_append, List.sum_append]
  refine (add_le_add (add_le_add (add_le_add
    (b := b.wt * pSrA_q q)
    (d := b.wt * pSrB_q q) ?_ ?_)
    (d := b.wt * (((2016 : Nat) : ℚ) * exactFallPow q 16 9 + fR3B)) ?_)
    (d := b.wt * (if b.hasTop then (if q ≥ 14 then ((2 * 2016 * 3136 : Nat) : ℚ) * exactFallPow (q - 14) 10 9 else 0)
                  else (if q ≥ 16 then ((2 * 2016 * 784 : Nat) : ℚ) * exactFallPow (q - 16) 12 9 else 0))) ?_).trans ?_
  · exact (hfm_le (baseAList q) _ _ fun x _ => by unfold WeightedBars.wt SR2Base.wt; rw [pow_add, mul_inv]).trans
      (mul_le_mul_of_nonneg_left (sum_baseAList_wt_le hq) b.wt_nonneg)
  · exact (hfm_le (baseBList q) _ _ fun x _ => by unfold WeightedBars.wt SR2Base.wt; rw [pow_add, mul_inv]).trans
      (mul_le_mul_of_nonneg_left (sum_baseBList_wt_le hq) b.wt_nonneg)
  ·
    split_ifs with hr3
    · rw [List.map_append, List.sum_append, mul_add]
      refine add_le_add ?_ ?_
      · -- `br3a ≤ b.wt * (2016 * exactFallPow q 16 9)`
        rw [List.map_flatMap, list_sum_flatMap]
        rw [list_map_const_sum _ ((∏ i ∈ Finset.range 16, ((q - i : Nat) : ℚ)) * (b.wt * ((512 : ℚ) ^ 16)⁻¹))]
        · rw [List.length_attach, Finset.length_toList, card_powersetCard_fin]
          have hc : Nat.choose 64 2 = 2016 := by simp only [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]; try norm_num
          rw [hc]
          have hfp := fallPow_mul_inv_le_exactFallPow (q := q) (k := 16) (by decide) (by omega)
          calc (2016 : ℚ) * ((∏ i ∈ Finset.range 16, ((q - i : Nat) : ℚ)) * (b.wt * ((512 : ℚ) ^ 16)⁻¹))
              = b.wt * (((2016 : Nat) : ℚ) * ((∏ i ∈ Finset.range 16, ((q - i : Nat) : ℚ)) * ((512 : ℚ) ^ 16)⁻¹)) := by push_cast; ring
            _ ≤ b.wt * (((2016 : Nat) : ℚ) * exactFallPow q 16 9) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by positivity)) b.wt_nonneg
        · intro x _
          rw [List.map_map, list_map_const_sum _ (b.wt * ((512 : ℚ) ^ 16)⁻¹)]
          · rw [Finset.length_toList, Finset.card_univ, card_embedding_fin_any, Fintype.card_fin, Nat.cast_prod]
          · intro _ _; dsimp only [Function.comp_apply]; unfold WeightedBars.wt SR2Base.wt; rw [pow_add, mul_inv]
      · -- `br3b ≤ b.wt * fR3B`
        rw [hfR3B_eq]
        have hW_ge14 : 14 ≤ b.Wstar.card := by
          cases ht : b.hasTop
          · have := b.hWstar_card.1 ht; omega
          · exact (b.hWstar_card.2 ht).1
        have hq14 : q ≥ 14 := by have := Finset.card_le_univ b.Wstar; rw [Fintype.card_fin] at this; omega
        rw [if_pos hq14]
        set R14 : ℚ := ((28 : Nat) : ℚ) * exactFallPow (q - 5) 14 9
        set R15 : ℚ := ((448 : Nat) : ℚ) * exactFallPow (q - 5) 15 9
        have hfp5 := fallPow_mul_inv_le_exactFallPow (q := q - 14) (k := 5) (by decide) (by omega)
        have hfp14 := fallPow_mul_inv_le_exactFallPow (q := q - 5) (k := 14) (by decide) (by omega)
        have hfp15 := fallPow_mul_inv_le_exactFallPow (q := q - 5) (k := 15) (by decide) (by omega)
        rw [List.map_flatMap, list_sum_flatMap]
        refine (hsum_le _ _ (56 * ((∏ i ∈ Finset.range 5, ((q - 14 - i : Nat) : ℚ)) * (b.wt * ((512 : ℚ) ^ 5)⁻¹)) * (R14 + R15)) ?_).trans ?_
        · intro d1 _
          rw [List.map_flatMap, list_sum_flatMap]
          refine (hsum_le _ _ (((∏ i ∈ Finset.range 5, ((q - 14 - i : Nat) : ℚ)) * (b.wt * ((512 : ℚ) ^ 5)⁻¹)) * (R14 + R15)) ?_).trans_eq ?_
          · intro L _
            rw [List.map_flatMap, list_sum_flatMap]
            refine (hsum_le _ _ (b.wt * ((512 : ℚ) ^ 5)⁻¹ * (R14 + R15)) ?_).trans ?_
            · intro w5 _
              have hW5_c : (Finset.univ.image (w5.trans (Function.Embedding.subtype _)) : Finset (Fin q)).card = 5 := by
                rw [Finset.card_image_of_injective _ (w5.trans (Function.Embedding.subtype _)).injective, Finset.card_univ, Fintype.card_fin]
              rw [List.map_append, List.sum_append, mul_add]
              refine add_le_add ?_ ?_
              · rw [List.map_flatMap, list_sum_flatMap,
                  list_map_const_sum _ ((∏ i ∈ Finset.range 14, ((q - 5 - i : Nat) : ℚ)) * (b.wt * ((512 : ℚ) ^ 5)⁻¹ * ((512 : ℚ) ^ 14)⁻¹))]
                · rw [List.length_attach, Finset.length_toList, Finset.card_powersetCard, card_parentBlks]
                  have h28 : Nat.choose 8 2 = 28 := by simp only [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]; try norm_num
                  rw [h28]
                  calc (28 : ℚ) * ((∏ i ∈ Finset.range 14, ((q - 5 - i : Nat) : ℚ)) * (b.wt * ((512 : ℚ) ^ 5)⁻¹ * ((512 : ℚ) ^ 14)⁻¹))
                      = b.wt * ((512 : ℚ) ^ 5)⁻¹ * (((28 : Nat) : ℚ) * ((∏ i ∈ Finset.range 14, ((q - 5 - i : Nat) : ℚ)) * ((512 : ℚ) ^ 14)⁻¹)) := by push_cast; ring
                    _ ≤ b.wt * ((512 : ℚ) ^ 5)⁻¹ * R14 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp14 (by positivity)) (by positivity)
                · intro B2 _; rw [List.map_map, list_map_const_sum _ (b.wt * ((512 : ℚ) ^ 5)⁻¹ * ((512 : ℚ) ^ 14)⁻¹)]
                  · rw [Finset.length_toList, Finset.card_univ, card_embedding_sdiff, hW5_c, Nat.cast_prod]
                  · intro _ _; dsimp only [Function.comp_apply]; unfold WeightedBars.wt SR2Base.wt; rw [pow_add, pow_add, mul_inv, mul_inv]
              · rw [List.map_flatMap, list_sum_flatMap,
                  list_map_const_sum _ ((∏ i ∈ Finset.range 15, ((q - 5 - i : Nat) : ℚ)) * (b.wt * ((512 : ℚ) ^ 5)⁻¹ * ((512 : ℚ) ^ 15)⁻¹))]
                · rw [List.length_attach, Finset.length_toList]
                  have h448 : (((parentBlks d1 ×ˢ (Finset.univ \ parentBlks d1)).image fun p => ({p.1, p.2} : Finset (Fin 64))).card : ℚ) ≤ 448 := by
                    have hle : ((parentBlks d1 ×ˢ (Finset.univ \ parentBlks d1)).image fun p => ({p.1, p.2} : Finset (Fin 64))).card ≤ 448 :=
                      Finset.card_image_le.trans (by rw [Finset.card_product, card_parentBlks, card_nonParentBlks])
                    exact_mod_cast hle
                  calc _ ≤ (448 : ℚ) * ((∏ i ∈ Finset.range 15, ((q - 5 - i : Nat) : ℚ)) * (b.wt * ((512 : ℚ) ^ 5)⁻¹ * ((512 : ℚ) ^ 15)⁻¹)) :=
                        mul_le_mul_of_nonneg_right h448 (by positivity)
                    _ = b.wt * ((512 : ℚ) ^ 5)⁻¹ * (((448 : Nat) : ℚ) * ((∏ i ∈ Finset.range 15, ((q - 5 - i : Nat) : ℚ)) * ((512 : ℚ) ^ 15)⁻¹)) := by push_cast; ring
                    _ ≤ b.wt * ((512 : ℚ) ^ 5)⁻¹ * R15 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp15 (by positivity)) (by positivity)
                · intro B2 _; rw [List.map_map, list_map_const_sum _ (b.wt * ((512 : ℚ) ^ 5)⁻¹ * ((512 : ℚ) ^ 15)⁻¹)]
                  · rw [Finset.length_toList, Finset.card_univ, card_embedding_sdiff, hW5_c, Nat.cast_prod]
                  · intro _ _; dsimp only [Function.comp_apply]; unfold WeightedBars.wt SR2Base.wt; rw [pow_add, pow_add, mul_inv, mul_inv]
            · rw [Finset.length_toList, Finset.card_univ, card_embedding_sdiff, Nat.cast_prod]
              have hmono : (∏ i ∈ Finset.range 5, ((q - b.Wstar.card - i : Nat) : ℚ)) ≤ ∏ i ∈ Finset.range 5, ((q - 14 - i : Nat) : ℚ) := by
                exact_mod_cast fallPow_nat_mono (show q - b.Wstar.card ≤ q - 14 by omega) 5
              have hnn : 0 ≤ b.wt * ((512 : ℚ) ^ 5)⁻¹ * (R14 + R15) :=
                mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by positivity) (exactFallPow_nonneg _ _ _)) (mul_nonneg (by positivity) (exactFallPow_nonneg _ _ _)))
              calc _ ≤ (∏ i ∈ Finset.range 5, ((q - 14 - i : Nat) : ℚ)) * (b.wt * ((512 : ℚ) ^ 5)⁻¹ * (R14 + R15)) :=
                    mul_le_mul_of_nonneg_right hmono hnn
                _ = _ := by ring
          · rw [List.length_attach, Finset.length_toList, card_powersetCard_fin]
            have h56 : Nat.choose 8 5 = 56 := by simp only [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]; try norm_num
            rw [h56]; norm_num; ring
        · rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin]
          have hnn : 0 ≤ R14 + R15 := add_nonneg (mul_nonneg (by positivity) (exactFallPow_nonneg _ _ _)) (mul_nonneg (by positivity) (exactFallPow_nonneg _ _ _))
          calc (64 : ℚ) * (56 * ((∏ i ∈ Finset.range 5, ((q - 14 - i : Nat) : ℚ)) * (b.wt * ((512 : ℚ) ^ 5)⁻¹)) * (R14 + R15))
              = b.wt * ((((64 * 56 : Nat) : ℚ) * ((∏ i ∈ Finset.range 5, ((q - 14 - i : Nat) : ℚ)) * ((512 : ℚ) ^ 5)⁻¹)) * (R14 + R15)) := by push_cast; ring
            _ ≤ b.wt * ((((64 * 56 : Nat) : ℚ) * exactFallPow (q - 14) 5 9) * (R14 + R15)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfp5 (by positivity)) hnn) b.wt_nonneg
    · simp; exact mul_nonneg b.wt_nonneg (add_nonneg (mul_nonneg (by positivity) (exactFallPow_nonneg _ _ _))
        (by rw [hfR3B_eq]; split_ifs; exact mul_nonneg (mul_nonneg (by positivity) (exactFallPow_nonneg _ _ _)) (add_nonneg (mul_nonneg (by positivity) (exactFallPow_nonneg _ _ _)) (mul_nonneg (by positivity) (exactFallPow_nonneg _ _ _))); norm_num))
  -- (3) `brNear`: Case A (`hasTop = false`) vs Case B (`hasTop = true`)!
  · by_cases ht : b.hasTop = false
    · -- Case A (`hasTop = false`): `brNear ≤ b.wt * (if q ≥ 16 then 2*2016*784 * exactFallPow (q-16) 12 9 else 0)`!
      simp only [ht, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      have hW16 : b.Wstar.card = 16 := b.hWstar_card.1 ht
      have hq16 : q ≥ 16 := by have := Finset.card_le_univ b.Wstar; rw [Fintype.card_fin] at this; omega
      rw [if_pos hq16]
      have hfp12 := fallPow_mul_inv_le_exactFallPow (q := q - 16) (k := 12) (by decide) (by omega)
      rw [List.map_append, List.sum_append]
      refine (add_le_add
        (b := 2016 * ((∏ i ∈ Finset.range 12, ((q - 16 - i : Nat) : ℚ)) * (b.wt * ((512 : ℚ) ^ 12)⁻¹)))
        (d := 2 * 2016 * ((∏ i ∈ Finset.range 12, ((q - 16 - i : Nat) : ℚ)) * (b.wt * ((512 : ℚ) ^ 12)⁻¹)))
        ?_ ?_).trans ?_
      · split_ifs with hr1
        · rw [List.map_flatMap, list_sum_flatMap,
            list_map_const_sum _ ((∏ i ∈ Finset.range 12, ((q - 16 - i : Nat) : ℚ)) * (b.wt * ((512 : ℚ) ^ 12)⁻¹))]
          · rw [List.length_attach, Finset.length_toList, card_powersetCard_fin]
            have hc : Nat.choose 64 2 = 2016 := by simp only [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]; try norm_num
            rw [hc]; norm_num
          · intro B2 _; rw [List.map_map, list_map_const_sum _ (b.wt * ((512 : ℚ) ^ 12)⁻¹)]
            · rw [Finset.length_toList, Finset.card_univ, card_embedding_sdiff, hW16, Nat.cast_prod]
            · intro _ _; dsimp only [Function.comp_apply]; unfold WeightedBars.wt SR2Base.wt; rw [pow_add, mul_inv]
        · simp; positivity
      · split_ifs with hr2
        · rw [List.map_append, List.sum_append]
          refine (add_le_add
            (b := 2016 * ((∏ i ∈ Finset.range 12, ((q - 16 - i : Nat) : ℚ)) * (b.wt * ((512 : ℚ) ^ 12)⁻¹)))
            (d := 2016 * ((∏ i ∈ Finset.range 12, ((q - 16 - i : Nat) : ℚ)) * (b.wt * ((512 : ℚ) ^ 12)⁻¹)))
            ?_ ?_).trans (by ring_nf; exact le_rfl)
          · rw [List.map_flatMap, list_sum_flatMap,
              list_map_const_sum _ ((∏ i ∈ Finset.range 12, ((q - 16 - i : Nat) : ℚ)) * (b.wt * ((512 : ℚ) ^ 12)⁻¹))]
            · rw [List.length_attach, Finset.length_toList, card_powersetCard_fin]
              have hc : Nat.choose 64 2 = 2016 := by simp only [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]; try norm_num
              rw [hc]; norm_num
            · intro B2 _; rw [List.map_map, list_map_const_sum _ (b.wt * ((512 : ℚ) ^ 12)⁻¹)]
              · rw [Finset.length_toList, Finset.card_univ, card_embedding_sdiff, hW16, Nat.cast_prod]
              · intro _ _; dsimp only [Function.comp_apply]; unfold WeightedBars.wt SR2Base.wt; rw [pow_add, mul_inv]
          ·
            -- `64 * 512 * (q - 16)_16 / 512^16 = 32768 * ((q-28)...(q-31) / 512^4) * (q - 16)_12 / 512^12 ≤ 2016 * (q - 16)_12 / 512^12`!
            have h16_le : (64 : ℚ) * 512 * ((∏ i ∈ Finset.range 16, ((q - 16 - i : Nat) : ℚ)) * (b.wt * ((512 : ℚ) ^ 16)⁻¹)) ≤
                2016 * ((∏ i ∈ Finset.range 12, ((q - 16 - i : Nat) : ℚ)) * (b.wt * ((512 : ℚ) ^ 12)⁻¹)) := by
              have hsplit : (∏ i ∈ Finset.range 16, ((q - 16 - i : Nat) : ℚ)) ≤
                  (∏ i ∈ Finset.range 12, ((q - 16 - i : Nat) : ℚ)) * (68 : ℚ) ^ 4 := by
                have h4 : ∀ j, j ∈ Finset.range 4 → ((q - 16 - (12 + j) : Nat) : ℚ) ≤ 68 := fun j _ => by
                  exact_mod_cast (show q - 16 - (12 + j) ≤ 68 by omega)
                rw [show (16 : Nat) = 12 + 4 by decide, Finset.prod_range_add]
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                calc (∏ j ∈ Finset.range 4, ((q - 16 - (12 + j) : Nat) : ℚ))
                    ≤ ∏ _j ∈ Finset.range 4, (68 : ℚ) := Finset.prod_le_prod (fun _ _ => by positivity) h4
                  _ = (68 : ℚ) ^ 4 := by rw [Finset.prod_const, Finset.card_range]
              rw [show (512 : ℚ) ^ 16 = (512 : ℚ) ^ 12 * (512 : ℚ) ^ 4 by ring, mul_inv]
              have hnum : (64 : ℚ) * 512 * (68 : ℚ) ^ 4 * ((512 : ℚ) ^ 4)⁻¹ ≤ 2016 := by norm_num
              calc (64 : ℚ) * 512 * ((∏ i ∈ Finset.range 16, ((q - 16 - i : Nat) : ℚ)) * (b.wt * (((512 : ℚ) ^ 12)⁻¹ * ((512 : ℚ) ^ 4)⁻¹)))
                  ≤ (64 : ℚ) * 512 * (((∏ i ∈ Finset.range 12, ((q - 16 - i : Nat) : ℚ)) * (68 : ℚ) ^ 4) * (b.wt * (((512 : ℚ) ^ 12)⁻¹ * ((512 : ℚ) ^ 4)⁻¹))) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsplit (by positivity)) (by positivity)
                _ = ((64 : ℚ) * 512 * (68 : ℚ) ^ 4 * ((512 : ℚ) ^ 4)⁻¹) * ((∏ i ∈ Finset.range 12, ((q - 16 - i : Nat) : ℚ)) * (b.wt * ((512 : ℚ) ^ 12)⁻¹)) := by ring
                _ ≤ 2016 * ((∏ i ∈ Finset.range 12, ((q - 16 - i : Nat) : ℚ)) * (b.wt * ((512 : ℚ) ^ 12)⁻¹)) :=
                    mul_le_mul_of_nonneg_right hnum (by positivity)
            refine (le_trans ?_ h16_le)
            rw [List.map_flatMap, list_sum_flatMap]
            refine (hsum_le _ _ (512 * ((∏ i ∈ Finset.range 16, ((q - 16 - i : Nat) : ℚ)) * (b.wt * ((512 : ℚ) ^ 16)⁻¹))) ?_).trans_eq ?_
            · intro e1 _
              rw [List.map_flatMap, list_sum_flatMap]
              refine (hsum_le _ _ (512 * ((∏ i ∈ Finset.range 10, ((q - 22 - i : Nat) : ℚ)) * (b.wt * ((512 : ℚ) ^ 16)⁻¹))) ?_).trans_eq ?_
              · intro w6 _
                have hW6_u : (b.Wstar ∪ Finset.univ.image (w6.trans (Function.Embedding.subtype _))).card = 22 := by
                  have hdisj : Disjoint b.Wstar (Finset.univ.image (w6.trans (Function.Embedding.subtype _))) :=
                    Finset.disjoint_right.mpr fun i hi => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact (Finset.mem_sdiff.mp (w6 j).2).2
                  rw [Finset.card_union_of_disjoint hdisj, hW16, Finset.card_image_of_injective _ (w6.trans (Function.Embedding.subtype _)).injective, Finset.card_univ, Fintype.card_fin]
                rw [List.map_flatMap, list_sum_flatMap,
                  list_map_const_sum _ ((∏ i ∈ Finset.range 10, ((q - 22 - i : Nat) : ℚ)) * (b.wt * ((512 : ℚ) ^ 16)⁻¹))]
                · rw [List.length_attach, Finset.length_toList]
                  have h512 : (((parentBlks e1 ×ˢ (Finset.univ : Finset (Fin 64))).filter (fun p => p.1 ≠ p.2) |>.image fun p => ({p.1, p.2} : Finset (Fin 64))).card : ℚ) ≤ 512 := by
                    have hle : ((parentBlks e1 ×ˢ (Finset.univ : Finset (Fin 64))).filter (fun p => p.1 ≠ p.2) |>.image fun p => ({p.1, p.2} : Finset (Fin 64))).card ≤ 512 :=
                      Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by rw [Finset.card_product, card_parentBlks, Finset.card_univ, Fintype.card_fin]))
                    exact_mod_cast hle
                  exact mul_le_mul_of_nonneg_right h512 (by positivity)
                · intro B2 _; rw [List.map_map, list_map_const_sum _ (b.wt * ((512 : ℚ) ^ 16)⁻¹)]
                  · rw [Finset.length_toList, Finset.card_univ, card_embedding_sdiff, hW6_u, Nat.cast_prod]
                  · intro _ _; dsimp only [Function.comp_apply]; unfold WeightedBars.wt SR2Base.wt; dsimp only; rw [show b.mTot + 6 + 10 = b.mTot + 16 by omega, pow_add, mul_inv]
              · rw [Finset.length_toList, Finset.card_univ, card_embedding_sdiff, hW16, Nat.cast_prod]
                have hprod16 : (∏ i ∈ Finset.range 6, ((q - 16 - i : Nat) : ℚ)) * (∏ i ∈ Finset.range 10, ((q - 22 - i : Nat) : ℚ)) =
                    ∏ i ∈ Finset.range 16, ((q - 16 - i : Nat) : ℚ) := by
                  rw [show (16 : Nat) = 6 + 10 by decide, Finset.prod_range_add]
                  exact congrArg _ (Finset.prod_congr rfl fun j _ => by congr 1; omega)
                calc _ = 512 * (((∏ i ∈ Finset.range 6, ((q - 16 - i : Nat) : ℚ)) * (∏ i ∈ Finset.range 10, ((q - 22 - i : Nat) : ℚ))) * (b.wt * ((512 : ℚ) ^ 16)⁻¹)) := by ring
                  _ = _ := by rw [hprod16]
            · rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin]; norm_num; ring
        · simp; positivity
      · calc _ ≤ 3 * 2016 * ((∏ i ∈ Finset.range 12, ((q - 16 - i : Nat) : ℚ)) * (b.wt * ((512 : ℚ) ^ 12)⁻¹)) := by ring_nf; exact le_rfl
          _ ≤ ((2 * 2016 * 784 : Nat) : ℚ) * ((∏ i ∈ Finset.range 12, ((q - 16 - i : Nat) : ℚ)) * (b.wt * ((512 : ℚ) ^ 12)⁻¹)) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = b.wt * (((2 * 2016 * 784 : Nat) : ℚ) * ((∏ i ∈ Finset.range 12, ((q - 16 - i : Nat) : ℚ)) * ((512 : ℚ) ^ 12)⁻¹)) := by push_cast; ring
          _ ≤ b.wt * (((2 * 2016 * 784 : Nat) : ℚ) * exactFallPow (q - 16) 12 9) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp12 (by norm_num)) b.wt_nonneg
    · -- Case B (`hasTop = true`): `brNear ≤ b.wt * (if q ≥ 14 then 2*2016*3136 * exactFallPow (q-14) 10 9 else 0)`!
      have ht : b.hasTop = true := by cases h : b.hasTop <;> simp_all
      simp only [ht, ↓reduceIte, Bool.true_eq_false, ↓reduceDIte]
      have hW14 : 14 ≤ b.Wstar.card := (b.hWstar_card.2 ht).1
      have hq14 : q ≥ 14 := by have := Finset.card_le_univ b.Wstar; rw [Fintype.card_fin] at this; omega
      rw [if_pos hq14]
      have hfp10 := fallPow_mul_inv_le_exactFallPow (q := q - 14) (k := 10) (by decide) (by omega)
      rw [List.map_append, List.sum_append]
      refine (add_le_add
        (b := 2016 * 3136 * ((∏ i ∈ Finset.range 10, ((q - 14 - i : Nat) : ℚ)) * (b.wt * ((512 : ℚ) ^ 10)⁻¹)))
        (d := 2016 * 3136 * ((∏ i ∈ Finset.range 10, ((q - 14 - i : Nat) : ℚ)) * (b.wt * ((512 : ℚ) ^ 10)⁻¹)))
        ?_ ?_).trans ?_
      · split_ifs with hr1
        · rw [List.map_flatMap, list_sum_flatMap,
            list_map_const_sum _ ((∏ i ∈ Finset.range 10, ((q - (b.Wstar ∪ b.Wtop).card - i : Nat) : ℚ)) * (b.wt * ((512 : ℚ) ^ 10)⁻¹))]
          · rw [List.length_attach, Finset.length_toList, card_powersetCard_fin]
            have hc : Nat.choose 64 2 = 2016 := by simp only [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]; try norm_num
            rw [hc]
            have hge14 : 14 ≤ (b.Wstar ∪ b.Wtop).card := hW14.trans (Finset.card_le_card Finset.subset_union_left)
            have hm : (∏ i ∈ Finset.range 10, ((q - (b.Wstar ∪ b.Wtop).card - i : Nat) : ℚ)) ≤ ∏ i ∈ Finset.range 10, ((q - 14 - i : Nat) : ℚ) := by
              exact_mod_cast fallPow_nat_mono (show q - (b.Wstar ∪ b.Wtop).card ≤ q - 14 by omega) 10
            exact (mul_le_mul (show (2016 : ℚ) ≤ 2016 * 3136 by norm_num)
              (mul_le_mul_of_nonneg_right hm (by positivity)) (by positivity) (by norm_num))
          · intro B2 _; rw [List.map_map, list_map_const_sum _ (b.wt * ((512 : ℚ) ^ 10)⁻¹)]
            · rw [Finset.length_toList, Finset.card_univ, card_embedding_sdiff, Nat.cast_prod]
            · intro _ _; dsimp only [Function.comp_apply]; unfold WeightedBars.wt SR2Base.wt; rw [pow_add, mul_inv]
        · simp; positivity
      · split_ifs with hr2
        · rw [List.map_flatMap, list_sum_flatMap]
          refine (hsum_le _ _ (3136 * ((∏ i ∈ Finset.range 10, ((q - 14 - i : Nat) : ℚ)) * (b.wt * ((512 : ℚ) ^ 10)⁻¹))) ?_).trans_eq ?_
          · intro B2 _
            rw [List.map_flatMap, list_sum_flatMap]
            refine (hsum_le _ _ (56 * ((∏ i ∈ Finset.range 10, ((q - 14 - i : Nat) : ℚ)) * (b.wt * ((512 : ℚ) ^ 10)⁻¹))) ?_).trans_eq ?_
            · intro L1 _
              rw [List.map_flatMap, list_sum_flatMap]
              refine (hsum_le _ _ ((∏ i ∈ Finset.range 10, ((q - 14 - i : Nat) : ℚ)) * (b.wt * ((512 : ℚ) ^ 10)⁻¹)) ?_).trans_eq ?_
              · intro L2 _
                rw [List.map_map, list_map_const_sum _ (b.wt * ((512 : ℚ) ^ 10)⁻¹)]
                · rw [Finset.length_toList, Finset.card_univ, card_embedding_sdiff, Nat.cast_prod]
                  have hm : (∏ i ∈ Finset.range 10, ((q - b.Wstar.card - i : Nat) : ℚ)) ≤ ∏ i ∈ Finset.range 10, ((q - 14 - i : Nat) : ℚ) := by
                    exact_mod_cast fallPow_nat_mono (show q - b.Wstar.card ≤ q - 14 by omega) 10
                  exact mul_le_mul_of_nonneg_right hm (by positivity)
                · intro _ _; dsimp only [Function.comp_apply]; unfold WeightedBars.wt SR2Base.wt; rw [pow_add, mul_inv]
              · rw [List.length_attach, Finset.length_toList, card_powersetCard_fin]
                have h56 : Nat.choose 8 5 = 56 := by simp only [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]; try norm_num
                rw [h56]; norm_num
            · rw [List.length_attach, Finset.length_toList, card_powersetCard_fin]
              have h56 : Nat.choose 8 5 = 56 := by simp only [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]; try norm_num
              rw [h56]; norm_num; ring
          · rw [List.length_attach, Finset.length_toList, card_powersetCard_fin]
            have hc : Nat.choose 64 2 = 2016 := by simp only [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]; try norm_num
            rw [hc]; norm_num; ring
        · simp; positivity
      · calc _ ≤ ((2 * 2016 * 3136 : Nat) : ℚ) * ((∏ i ∈ Finset.range 10, ((q - 14 - i : Nat) : ℚ)) * (b.wt * ((512 : ℚ) ^ 10)⁻¹)) := by
              push_cast; ring_nf; exact le_rfl
          _ = b.wt * (((2 * 2016 * 3136 : Nat) : ℚ) * ((∏ i ∈ Finset.range 10, ((q - 14 - i : Nat) : ℚ)) * ((512 : ℚ) ^ 10)⁻¹)) := by push_cast; ring
          _ ≤ b.wt * (((2 * 2016 * 3136 : Nat) : ℚ) * exactFallPow (q - 14) 10 9) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp10 (by norm_num)) b.wt_nonneg
  · cases ht : b.hasTop <;> simp only [Bool.false_eq_true, ↓reduceIte, hfA_eq, hfB_eq, hfFar_eq] <;> (ring_nf; exact le_rfl)

private theorem sum_list_wt_bind {α β : Type} (L : List α) (f : α → List β)
    (wtA : α → ℚ) (wtB : β → ℚ) (c : ℚ) (_hc : 0 ≤ c)
    (hstep : ∀ a ∈ L, ((f a).map wtB).sum ≤ wtA a * c) :
    ((L.flatMap f).map wtB).sum ≤ (L.map wtA).sum * c := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, add_mul]
    exact add_le_add (hstep a (by simp)) (ih (fun x hx => hstep x (by simp [hx])))

/-- **Complete `tSrTwo` Bound**: `E[ind (E_sr2_two P) * cfun] ≤ qAdd (pSrA * fSr2A) (pSrB * fSr2B) * qLf`! -/
theorem uc_sr2_two_bound (q : Nat) (hq : q ≤ 84) :
    expectedValue (sampleList bodyDist q) (fun P => ind (E_sr2_two P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal ((qAdd (pSrA_q q * fSr2A_q q) (pSrB_q q * fSr2B_q q) * qLfRat q : ℚ) : ℝ) := by
  classical
  -- Split `E_sr2_two` into Case A (`r* + 1` unclosed) and Case B (`r* + 1` has 1 block)!
  let E_two (isB : Bool) : List HMsgBody → Prop := fun P =>
    (∀ r : Fin R_MID, (closedBlocksAt P r).card ≤ 2) ∧
    ∃ rStar : Fin R_MID, 1 ≤ rStar.val ∧ (closedBlocksAt P rStar).card = 2 ∧
      (∀ r' : Fin R_MID, rStar.val < r'.val → (closedBlocksAt P r').card ≤ 1) ∧
      (if isB then ∃ hr1 : rStar.val + 1 < R_MID, (closedBlocksAt P ⟨rStar.val + 1, hr1⟩).card = 1
       else ∀ hr1 : rStar.val + 1 < R_MID, closedBlocksAt P ⟨rStar.val + 1, hr1⟩ = ∅) ∧
      ∃ r2 : Fin R_MID, r2.val < rStar.val ∧ (closedBlocksAt P r2).card = 2
  have hpart : ∀ P, E_sr2_two P → E_two false P ∨ E_two true P := by
    rintro P ⟨hle2, r1, r2, hlt12, hc1, hc2⟩
    let S2 := Finset.univ.filter fun r : Fin R_MID => (closedBlocksAt P r).card = 2
    have hne : S2.Nonempty := ⟨r1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩⟩
    let rStar := S2.max' hne
    have hrS_2 : (closedBlocksAt P rStar).card = 2 := (Finset.mem_filter.mp (Finset.max'_mem S2 hne)).2
    have hrS_pos : 1 ≤ rStar.val := by
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (closedBlocksAt P rStar).card)
      exact (Finset.mem_filter.mp hb).2.1
    have hgt1 : ∀ r' : Fin R_MID, rStar.val < r'.val → (closedBlocksAt P r').card ≤ 1 := fun r' hgt => by
      have h2 := hle2 r'
      have hne2 : (closedBlocksAt P r').card ≠ 2 := fun h => by
        have hle := Finset.le_max' S2 r' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have : r'.val ≤ rStar.val := hle; omega
      omega
    have hr2_lt : r2.val < rStar.val := by
      have h1le : r1.val ≤ rStar.val := Finset.le_max' S2 r1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩)
      omega
    by_cases hB : ∃ hr1 : rStar.val + 1 < R_MID, (closedBlocksAt P ⟨rStar.val + 1, hr1⟩).card = 1
    · exact Or.inr ⟨hle2, rStar, hrS_pos, hrS_2, hgt1, hB, r2, hr2_lt, hc2⟩
    · push Not at hB
      have hA : ∀ hr1 : rStar.val + 1 < R_MID, closedBlocksAt P ⟨rStar.val + 1, hr1⟩ = ∅ := fun hr1 => by
        have h1 := hgt1 ⟨rStar.val + 1, hr1⟩ (by dsimp; omega)
        have hne1 := hB hr1
        exact Finset.card_eq_zero.mp (by omega)
      exact Or.inl ⟨hle2, rStar, hrS_pos, hrS_2, hgt1, hA, r2, hr2_lt, hc2⟩
  -- Completeness helper: for ANY `b` hitting `pf` at `rStar` (largest `2`-block row), if `∃ r2 < rStar` with `2` blocks,
  -- then SOME `wb ∈ extendSrTwo b` hits `pf`!
  have hcompl_step : ∀ (pf : Fin q → HMsgBody) (b : SR2Base q),
      (∀ r : Fin R_MID, (closedBlocksAt (List.ofFn pf) r).card ≤ 2) →
      b.bStar = closedBlocksAt (List.ofFn pf) b.rStar →
      (b.hasTop = true → ∃ hr1 : b.rStar.val + 1 < R_MID, closedBlocksAt (List.ofFn pf) ⟨b.rStar.val + 1, hr1⟩ = {b.cTop}) →
      b.bs.hit (fun ki => (pathToDigits (pf ki.2).path53).1 ki.1) →
      (∀ i ∈ b.Wstar, ∃ blk ∈ b.bStar, ∃ lf : Fin 8, Hit3 (fun u => (pathToDigits (pf u).path53).1) i b.rStar b.hrStar blk lf) →
      (∀ i ∈ b.Wtop, ∀ hr1 : b.rStar.val + 1 < R_MID, ∃ lf : Fin 8, Hit3 (fun u => (pathToDigits (pf u).path53).1) i ⟨b.rStar.val + 1, hr1⟩ (by dsimp; omega) b.cTop lf) →
      (∃ r2 : Fin R_MID, r2.val < b.rStar.val ∧ (closedBlocksAt (List.ofFn pf) r2).card = 2) →
      ∃ wb ∈ extendSrTwo b, wb.bs.hit (fun ki => (pathToDigits (pf ki.2).path53).1 ki.1) := by
    intro pf b hle2 hbStar hTop_eq hb_hit hWstar_wit hWtop_wit ⟨r2_0, hr2_0_lt, hr2_0_c⟩
    set pd : Fin q → Fin 17 → Fin 8 := fun u => (pathToDigits (pf u).path53).1
    -- Pick the LARGEST `2`-block row `r2 < b.rStar`!
    let S2lt := Finset.univ.filter fun r : Fin R_MID => r.val < b.rStar.val ∧ (closedBlocksAt (List.ofFn pf) r).card = 2
    have hne : S2lt.Nonempty := ⟨r2_0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2_0_lt, hr2_0_c⟩⟩
    let r2 := S2lt.max' hne
    have hr2m := Finset.mem_filter.mp (Finset.max'_mem S2lt hne)
    have hr2_lt : r2.val < b.rStar.val := hr2m.2.1
    have hr2_c2 : (closedBlocksAt (List.ofFn pf) r2).card = 2 := hr2m.2.2
    have hr2_pos : 1 ≤ r2.val := by
      obtain ⟨blk, hblk⟩ := Finset.card_pos.mp (by omega : 0 < (closedBlocksAt (List.ofFn pf) r2).card)
      exact (Finset.mem_filter.mp hblk).2.1
    have hmid_le1 : ∀ r' : Fin R_MID, r2.val < r'.val → r'.val < b.rStar.val → (closedBlocksAt (List.ofFn pf) r').card ≤ 1 := by
      intro r' h1 h2
      have hle := hle2 r'
      have hne2 : (closedBlocksAt (List.ofFn pf) r').card ≠ 2 := fun h => by
        have := Finset.le_max' S2lt r' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h⟩)
        have : r'.val ≤ r2.val := this; omega
      omega
    set B2 := closedBlocksAt (List.ofFn pf) r2
    by_cases hfar4 : r2.val + 4 ≤ b.rStar.val
    · -- `r2 ≤ r* - 4`: either `r2 + 1` empty (`brFarA`) or `1` block (`brFarB`)!
      have hr2_1 : r2.val + 1 < R_MID := by have := b.rStar.isLt; unfold R_MID at *; omega
      have hc1_le := hmid_le1 ⟨r2.val + 1, hr2_1⟩ (by dsimp; omega) (by dsimp; omega)
      by_cases hc1_0 : (closedBlocksAt (List.ofFn pf) ⟨r2.val + 1, hr2_1⟩).card = 0
      · obtain ⟨b2, hb2_m, hb2_r, _, hb2_hit, _⟩ := exists_baseA_of_row pf r2 hr2_pos hr2_c2
          (fun _ => Finset.card_eq_zero.mp hc1_0)
        refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_filterMap.mpr ⟨b2, hb2_m, by rw [dif_pos (by rw [hb2_r]; exact hfar4)]⟩))), ?_⟩
        rw [BarSpec.hit_append]; exact ⟨hb_hit, hb2_hit⟩
      · have hc1_1 : (closedBlocksAt (List.ofFn pf) ⟨r2.val + 1, hr2_1⟩).card = 1 := by omega
        obtain ⟨c1, hc1_eq⟩ := Finset.card_eq_one.mp hc1_1
        obtain ⟨b2, hb2_m, hb2_r, _, _, hb2_hit, _, _⟩ := exists_baseB_of_row pf r2 hr2_pos hr2_1 hr2_c2 c1 hc1_eq
          (fun hr2_2 => hmid_le1 ⟨r2.val + 2, hr2_2⟩ (by dsimp; omega) (by dsimp; omega))
        refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_filterMap.mpr ⟨b2, hb2_m, by rw [dif_pos (by rw [hb2_r]; exact hfar4)]⟩))), ?_⟩
        rw [BarSpec.hit_append]; exact ⟨hb_hit, hb2_hit⟩
    · by_cases hr3_eq : r2.val + 3 = b.rStar.val
      · -- `r2 = r* - 3` (`brR3`):
        have hr3_ge : 4 ≤ b.rStar.val := by omega
        have hr2_eq : r2 = ⟨b.rStar.val - 3, by have := b.rStar.isLt; unfold R_MID at *; omega⟩ := Fin.ext (by dsimp; omega)
        have hr2p1_lt : b.rStar.val - 2 < R_MID := by have := b.rStar.isLt; unfold R_MID at *; omega
        have h_all16_case : (∀ (blk : Fin 64), blk ∈ B2 → ∀ lf : Fin 8, ∃ i : Fin q, Hit3 pd i r2 hr2_pos blk lf) →
            ∃ wb ∈ extendSrTwo b, wb.bs.hit (fun ki => pd ki.2 ki.1) := by
          intro hall16
          obtain ⟨w, hw⟩ := closedBlocks_direct_embedding pf r2 hr2_pos (allLeavesEmb 2 B2 hr2_c2)
            (fun a => hall16 _ (allLeavesEmb_mem hr2_c2 a) _)
          have hBM : B2 ∈ (Finset.powersetCard 2 (Finset.univ : Finset (Fin 64))).toList :=
            Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hr2_c2⟩)
          refine ⟨_, List.mem_append_left _ (List.mem_append_right _ (by
            rw [dif_pos hr3_ge]; exact List.mem_append_left _
              (List.mem_flatMap.mpr ⟨⟨B2, hBM⟩, List.mem_attach _ _,
                List.mem_map.mpr ⟨w, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩))), ?_⟩
          rw [BarSpec.hit_append]
          refine ⟨hb_hit, fun a => ?_⟩
          have hwa : Hit3 pd (w a) ⟨b.rStar.val - 3, by have := b.rStar.isLt; unfold R_MID at *; omega⟩ (by dsimp; omega) ((allLeavesEmb 2 B2 hr2_c2) a).1 ((allLeavesEmb 2 B2 hr2_c2) a).2 := by simpa only [hr2_eq] using hw a
          exact hwa
        -- Check whether row `r* - 2` has a block `d1` that is a child of some `blk ∈ B2`!
        by_cases hch_ex : ∃ d1 : Fin 64, closedBlocksAt (List.ofFn pf) ⟨b.rStar.val - 2, hr2p1_lt⟩ = {d1} ∧ (B2 ∩ parentBlks d1).Nonempty
        · obtain ⟨d1, hd1_eq, hB2_int_ne⟩ := hch_ex
          have hcl_d1 : ClosedBlock (List.ofFn pf) ⟨b.rStar.val - 2, hr2p1_lt⟩ d1 := by
            have hm : d1 ∈ closedBlocksAt (List.ofFn pf) ⟨b.rStar.val - 2, hr2p1_lt⟩ := by rw [hd1_eq]; simp
            exact (Finset.mem_filter.mp hm).2
          set C_rm1 : Finset (Fin 64) := closedBlocksAt (List.ofFn pf) ⟨b.rStar.val - 1, by have := b.rStar.isLt; unfold R_MID at *; omega⟩
          have hC_rm1_le : C_rm1.card ≤ 1 := hmid_le1 ⟨b.rStar.val - 1, by have := b.rStar.isLt; unfold R_MID at *; omega⟩ (by dsimp; omega) (by dsimp; omega)
          set badL : Finset (Fin 8) := childLeaves d1 C_rm1 ∪ (b.bStar.image fun blk : Fin 64 => (⟨blk.val / 8, by omega⟩ : Fin 8))
          have hbadL_le : badL.card ≤ 3 := by
            have h1 := (card_childLeaves_le d1 C_rm1).trans hC_rm1_le
            have h2 : (b.bStar.image fun blk : Fin 64 => (⟨blk.val / 8, by omega⟩ : Fin 8)).card ≤ 2 := Finset.card_image_le.trans (le_of_eq b.hbStar)
            exact (Finset.card_union_le _ _).trans (by omega)
          have hgood5_ge : 5 ≤ (Finset.univ \ badL : Finset (Fin 8)).card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
          obtain ⟨L, _, hLsub, hLcard⟩ := exists_subset_card hgood5_ge
          let eL : Fin 5 ↪ Fin 64 × Fin 8 :=
            { toFun := fun j => (d1, finsetEmb L (Fin.cast hLcard.symm j))
              inj' := fun x y h => by dsimp only at h; exact Fin.cast_injective _ ((finsetEmb L).injective (congrArg Prod.snd h)) }
          have hdir5 : ∀ j : Fin 5, ∃ i : ↥(Finset.univ \ b.Wstar : Finset (Fin q)),
              Hit3 pd i.1 ⟨b.rStar.val - 2, hr2p1_lt⟩ (by dsimp; omega) (eL j).1 (eL j).2 := by
            intro j
            have hnb := (Finset.mem_sdiff.mp (hLsub (finsetEmb_mem L (Fin.cast hLcard.symm j)))).2
            obtain ⟨i, hi⟩ := closedBlock_direct_of_not_child pf ⟨b.rStar.val - 2, hr2p1_lt⟩ d1 hcl_d1 _ fun hr1' hch => by
              apply hnb; refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
              have he : (⟨b.rStar.val - 2 + 1, hr1'⟩ : Fin R_MID) = ⟨b.rStar.val - 1, by have := b.rStar.isLt; unfold R_MID at *; omega⟩ := Fin.ext (by dsimp; omega)
              rw [he] at hch; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
            refine ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiW => ?_⟩⟩, hi⟩
            obtain ⟨blk, hblk, lf', hlf'⟩ := hWstar_wit i hiW
            have hr2_lt' : b.rStar.val - 2 + 2 < R_MID := by have := b.rStar.isLt; unfold R_MID at *; omega
            have hlf'' : Hit3 pd i ⟨b.rStar.val - 2 + 2, hr2_lt'⟩ (by dsimp; omega) blk lf' := by
              have he : (⟨b.rStar.val - 2 + 2, hr2_lt'⟩ : Fin R_MID) = b.rStar := Fin.ext (by dsimp; omega)
              simpa only [he] using hlf'
            exact hnb (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨blk, hblk, Fin.ext (hit3_adj2_forces_leaf hi hlf'').symm⟩))
          let w5f : Fin 5 → ↥(Finset.univ \ b.Wstar : Finset (Fin q)) := fun j => (hdir5 j).choose
          have hw5f : ∀ j, Hit3 pd (w5f j).1 ⟨b.rStar.val - 2, hr2p1_lt⟩ (by dsimp; omega) (eL j).1 (eL j).2 := fun j => (hdir5 j).choose_spec
          let w5 : Fin 5 ↪ ↥(Finset.univ \ b.Wstar : Finset (Fin q)) := ⟨w5f, fun x y hxy =>
            eL.injective (Prod.ext (hit3_inj_same_row (hw5f x) (congrArg Subtype.val hxy ▸ hw5f y)).1
              (hit3_inj_same_row (hw5f x) (congrArg Subtype.val hxy ▸ hw5f y)).2)⟩
          set W5 : Finset (Fin q) := Finset.univ.image (w5.trans (Function.Embedding.subtype _))
          have hdirB2 : ∀ bl ∈ nonChildPairs1 d1 B2, ∃ i : ↥(Finset.univ \ W5 : Finset (Fin q)),
              Hit3 pd i.1 ⟨b.rStar.val - 3, by have := b.rStar.isLt; unfold R_MID at *; omega⟩ (by dsimp; omega) bl.1 bl.2 := by
            intro bl hbl
            have hf := Finset.mem_filter.mp hbl
            have hcl : ClosedBlock (List.ofFn pf) ⟨b.rStar.val - 3, by have := b.rStar.isLt; unfold R_MID at *; omega⟩ bl.1 := by
              rw [← hr2_eq]; exact (Finset.mem_filter.mp (Finset.mem_product.mp hf.1).1).2
            obtain ⟨i, hi⟩ := closedBlock_direct_of_not_child pf _ bl.1 hcl bl.2 fun hr1' hch => by
              have he : (⟨b.rStar.val - 3 + 1, hr1'⟩ : Fin R_MID) = ⟨b.rStar.val - 2, hr2p1_lt⟩ := Fin.ext (by dsimp; omega)
              rw [he] at hch
              have hm : childBlk bl.1 bl.2 ∈ closedBlocksAt (List.ofFn pf) ⟨b.rStar.val - 2, hr2p1_lt⟩ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
              rw [hd1_eq, Finset.mem_singleton] at hm; exact hf.2 hm
            refine ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiW => ?_⟩⟩, hi⟩
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hiW
            have hr1' : b.rStar.val - 3 + 1 < R_MID := by have := b.rStar.isLt; unfold R_MID at *; omega
            have hj' : Hit3 pd (w5f j).1 ⟨b.rStar.val - 3 + 1, hr1'⟩ (by dsimp; omega) d1 (eL j).2 := by
              have he : (⟨b.rStar.val - 3 + 1, hr1'⟩ : Fin R_MID) = ⟨b.rStar.val - 2, hr2p1_lt⟩ := Fin.ext (by dsimp; omega)
              have hj0 : Hit3 pd (w5f j).1 ⟨b.rStar.val - 2, hr2p1_lt⟩ (by dsimp; omega) d1 (eL j).2 := hw5f j
              simpa only [he] using hj0
            exact hf.2 (direct_witness_disjoint_from_row_above hi hj')
          have hLM : L ∈ (Finset.powersetCard 5 (Finset.univ : Finset (Fin 8))).toList :=
            Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hLcard⟩)
          by_cases hsub2 : B2 ⊆ parentBlks d1
          · let eB := takePairsEmb (nonChildPairs1 d1 B2) (card_nonChildPairs1_ge14 d1 B2 hr2_c2)
            let wf : Fin 14 → ↥(Finset.univ \ W5 : Finset (Fin q)) := fun j => (hdirB2 (eB j) (takePairsEmb_mem _ j)).choose
            have hwf : ∀ j, Hit3 pd (wf j).1 ⟨b.rStar.val - 3, by have := b.rStar.isLt; unfold R_MID at *; omega⟩ (by dsimp; omega) (eB j).1 (eB j).2 := fun j => (hdirB2 (eB j) (takePairsEmb_mem _ j)).choose_spec
            let w14 : Fin 14 ↪ ↥(Finset.univ \ W5 : Finset (Fin q)) := ⟨wf, fun x y hxy =>
              eB.injective (Prod.ext (hit3_inj_same_row (hwf x) (congrArg Subtype.val hxy ▸ hwf y)).1
                (hit3_inj_same_row (hwf x) (congrArg Subtype.val hxy ▸ hwf y)).2)⟩
            have hBM : B2 ∈ (Finset.powersetCard 2 (parentBlks d1)).toList :=
              Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨hsub2, hr2_c2⟩)
            refine ⟨_, List.mem_append_left _ (List.mem_append_right _ (by
              rw [dif_pos hr3_ge]; exact List.mem_append_right _
                (List.mem_flatMap.mpr ⟨d1, (by simp only [Finset.mem_toList, Finset.mem_univ]),
                  List.mem_flatMap.mpr ⟨⟨L, hLM⟩, List.mem_attach _ _,
                    List.mem_flatMap.mpr ⟨w5, (by simp only [Finset.mem_toList, Finset.mem_univ]),
                      List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨B2, hBM⟩, List.mem_attach _ _,
                        List.mem_map.mpr ⟨w14, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩)⟩⟩⟩))), ?_⟩
            rw [BarSpec.hit_append, BarSpec.hit_append]
            exact ⟨⟨hb_hit, fun j => hw5f j⟩, fun j => hwf j⟩
          · -- Exactly 1 in `parentBlks d1` and 1 outside!
            obtain ⟨p1, hp1⟩ := hB2_int_ne
            have hp1_B2 := (Finset.mem_inter.mp hp1).1
            have hp1_par := (Finset.mem_inter.mp hp1).2
            have hp2_ex : ∃ p2 ∈ B2, p2 ∉ parentBlks d1 := by
              by_contra h; push Not at h; exact hsub2 h
            obtain ⟨p2, hp2_B2, hp2_npar⟩ := hp2_ex
            have hne12 : p1 ≠ p2 := fun h => hp2_npar (h ▸ hp1_par)
            have hB2_pair : B2 = {p1, p2} := by
              refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hr2_c2, Finset.card_pair hne12])).symm
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
            have hBM : B2 ∈ ((parentBlks d1 ×ˢ (Finset.univ \ parentBlks d1)).image fun p => ({p.1, p.2} : Finset (Fin 64))).toList :=
              Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨(p1, p2), Finset.mem_product.mpr ⟨hp1_par, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp2_npar⟩⟩, hB2_pair.symm⟩)
            let eB := takePairsEmb (nonChildPairs1 d1 B2) (card_nonChildPairs1_ge15 d1 B2 hr2_c2 hsub2)
            let wf : Fin 15 → ↥(Finset.univ \ W5 : Finset (Fin q)) := fun j => (hdirB2 (eB j) (takePairsEmb_mem _ j)).choose
            have hwf : ∀ j, Hit3 pd (wf j).1 ⟨b.rStar.val - 3, by have := b.rStar.isLt; unfold R_MID at *; omega⟩ (by dsimp; omega) (eB j).1 (eB j).2 := fun j => (hdirB2 (eB j) (takePairsEmb_mem _ j)).choose_spec
            let w15 : Fin 15 ↪ ↥(Finset.univ \ W5 : Finset (Fin q)) := ⟨wf, fun x y hxy =>
              eB.injective (Prod.ext (hit3_inj_same_row (hwf x) (congrArg Subtype.val hxy ▸ hwf y)).1
                (hit3_inj_same_row (hwf x) (congrArg Subtype.val hxy ▸ hwf y)).2)⟩
            refine ⟨_, List.mem_append_left _ (List.mem_append_right _ (by
              rw [dif_pos hr3_ge]; exact List.mem_append_right _
                (List.mem_flatMap.mpr ⟨d1, (by simp only [Finset.mem_toList, Finset.mem_univ]),
                  List.mem_flatMap.mpr ⟨⟨L, hLM⟩, List.mem_attach _ _,
                    List.mem_flatMap.mpr ⟨w5, (by simp only [Finset.mem_toList, Finset.mem_univ]),
                      List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨B2, hBM⟩, List.mem_attach _ _,
                        List.mem_map.mpr ⟨w15, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩)⟩⟩⟩))), ?_⟩
            rw [BarSpec.hit_append, BarSpec.hit_append]
            exact ⟨⟨hb_hit, fun j => hw5f j⟩, fun j => hwf j⟩
        · -- No block of `B2` has a child closed at `r* - 2` ⇒ ALL 16 leaves of `B2` directly hit!
          refine h_all16_case fun blk hblk lf =>
            closedBlock_direct_of_not_child pf r2 blk (Finset.mem_filter.mp hblk).2 lf fun hr1' hch => by
              have he : (⟨r2.val + 1, hr1'⟩ : Fin R_MID) = ⟨b.rStar.val - 2, hr2p1_lt⟩ := Fin.ext (by dsimp; omega)
              rw [he] at hch
              have hle1 := hmid_le1 ⟨b.rStar.val - 2, hr2p1_lt⟩ (by dsimp; omega) (by dsimp; omega)
              have hm : childBlk blk lf ∈ closedBlocksAt (List.ofFn pf) ⟨b.rStar.val - 2, hr2p1_lt⟩ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
              have hc1 : (closedBlocksAt (List.ofFn pf) ⟨b.rStar.val - 2, hr2p1_lt⟩).card = 1 := le_antisymm hle1 (Finset.card_pos.mpr ⟨_, hm⟩)
              obtain ⟨d1, hd1⟩ := Finset.card_eq_one.mp hc1
              rw [hd1, Finset.mem_singleton] at hm
              have hpar : blk ∈ parentBlks d1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := congrArg Fin.val hm; dsimp [childBlk] at this; omega⟩
              exact hch_ex ⟨d1, hd1, blk, Finset.mem_inter.mpr ⟨hblk, hpar⟩⟩
      · -- `r2 ∈ {r* - 2, r* - 1}` (`brNear`):
        have hcase : r2.val + 1 = b.rStar.val ∨ r2.val + 2 = b.rStar.val := by omega
        cases ht : b.hasTop
        · -- Case A (`b.hasTop = false`):
          rcases hcase with h_m1 | h_m2
          · -- `r2 = r* - 1` (`brA1`):
            have hr1_ge : 2 ≤ b.rStar.val := by omega
            have hr2_eq : r2 = ⟨b.rStar.val - 1, by have := b.rStar.isLt; unfold R_MID at *; omega⟩ := Fin.ext (by dsimp; omega)
            let nc := nc12Set b.bStar B2
            have hnc12 : 12 ≤ nc.card := card_nc12_ge b.bStar B2 b.hbStar hr2_c2
            let e12 := takePairsEmb nc hnc12
            have hdir12 : ∀ j : Fin 12, ∃ i : ↥(Finset.univ \ b.Wstar : Finset (Fin q)),
                Hit3 pd i.1 ⟨b.rStar.val - 1, by have := b.rStar.isLt; unfold R_MID at *; omega⟩ (by dsimp; omega) (e12 j).1 (e12 j).2 := by
              intro j
              have hf := Finset.mem_filter.mp (takePairsEmb_mem hnc12 j)
              have hcl : ClosedBlock (List.ofFn pf) ⟨b.rStar.val - 1, by have := b.rStar.isLt; unfold R_MID at *; omega⟩ (e12 j).1 := by
                rw [← hr2_eq]; exact (Finset.mem_filter.mp (Finset.mem_product.mp hf.1).1).2
              obtain ⟨i, hi⟩ := closedBlock_direct_of_not_child pf _ _ hcl _ fun hr1' hch => by
                have he : (⟨b.rStar.val - 1 + 1, hr1'⟩ : Fin R_MID) = b.rStar := Fin.ext (by dsimp; omega)
                rw [he] at hch; exact hf.2 (by rw [hbStar]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩)
              refine ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiW => ?_⟩⟩, hi⟩
              obtain ⟨blk', hblk', lf', hlf'⟩ := hWstar_wit i hiW
              have hr1' : b.rStar.val - 1 + 1 < R_MID := by have := b.rStar.isLt; unfold R_MID at *; omega
              have hlf'' : Hit3 pd i ⟨b.rStar.val - 1 + 1, hr1'⟩ (by dsimp; omega) blk' lf' := by
                have he : (⟨b.rStar.val - 1 + 1, hr1'⟩ : Fin R_MID) = b.rStar := Fin.ext (by dsimp; omega)
                simpa only [he] using hlf'
              exact hf.2 ((direct_witness_disjoint_from_row_above hi hlf'').symm ▸ hblk')
            let wf : Fin 12 → ↥(Finset.univ \ b.Wstar : Finset (Fin q)) := fun j => (hdir12 j).choose
            have hwf : ∀ j, Hit3 pd (wf j).1 ⟨b.rStar.val - 1, by have := b.rStar.isLt; unfold R_MID at *; omega⟩ (by dsimp; omega) (e12 j).1 (e12 j).2 := fun j => (hdir12 j).choose_spec
            let w12 : Fin 12 ↪ ↥(Finset.univ \ b.Wstar : Finset (Fin q)) := ⟨wf, fun x y hxy =>
              e12.injective (Prod.ext (hit3_inj_same_row (hwf x) (congrArg Subtype.val hxy ▸ hwf y)).1
                (hit3_inj_same_row (hwf x) (congrArg Subtype.val hxy ▸ hwf y)).2)⟩
            have hBM : B2 ∈ (Finset.powersetCard 2 (Finset.univ : Finset (Fin 64))).toList :=
              Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hr2_c2⟩)
            refine ⟨_, List.mem_append_right _ (by
              rw [dif_pos ht]; exact List.mem_append_left _ (by
                rw [dif_pos hr1_ge]; exact List.mem_flatMap.mpr ⟨⟨B2, hBM⟩, List.mem_attach _ _,
                  List.mem_map.mpr ⟨w12, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩)), ?_⟩
            rw [BarSpec.hit_append]; exact ⟨hb_hit, fun j => hwf j⟩
          · -- `r2 = r* - 2` (`brA2`): split on whether `∃ e1` at `r* - 1` with a parent in `B2`!
            have hr2_ge : 3 ≤ b.rStar.val := by omega
            have hr2_eq : r2 = ⟨b.rStar.val - 2, by have := b.rStar.isLt; unfold R_MID at *; omega⟩ := Fin.ext (by dsimp; omega)
            have hr1_lt : b.rStar.val - 1 < R_MID := by have := b.rStar.isLt; unfold R_MID at *; omega
            let badLf : Finset (Fin 8) := b.bStar.image fun blk : Fin 64 => (⟨blk.val / 8, by omega⟩ : Fin 8)
            have hbad2 : badLf.card ≤ 2 := Finset.card_image_le.trans (le_of_eq b.hbStar)
            by_cases he1_ex : ∃ e1 : Fin 64, closedBlocksAt (List.ofFn pf) ⟨b.rStar.val - 1, hr1_lt⟩ = {e1} ∧ (B2 ∩ parentBlks e1).Nonempty
            · obtain ⟨e1, he1_eq, ⟨p1, hp1⟩⟩ := he1_ex
              have hcl_e1 : ClosedBlock (List.ofFn pf) ⟨b.rStar.val - 1, hr1_lt⟩ e1 := by
                have hm : e1 ∈ closedBlocksAt (List.ofFn pf) ⟨b.rStar.val - 1, hr1_lt⟩ := by rw [he1_eq]; simp
                exact (Finset.mem_filter.mp hm).2
              let e1Good := ({e1} : Finset (Fin 64)) ×ˢ (Finset.univ \ childLeaves e1 b.bStar : Finset (Fin 8))
              have he1c : 6 ≤ e1Good.card := by
                rw [Finset.card_product, Finset.card_singleton, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
                have := (card_childLeaves_le e1 b.bStar).trans (le_of_eq b.hbStar); omega
              let e6 := takePairsEmb e1Good he1c
              have hdir6 : ∀ j : Fin 6, ∃ i : ↥(Finset.univ \ b.Wstar : Finset (Fin q)),
                  Hit3 pd i.1 ⟨b.rStar.val - 1, hr1_lt⟩ (by dsimp; omega) (e6 j).1 (e6 j).2 := by
                intro j
                have hm := Finset.mem_product.mp (takePairsEmb_mem he1c j)
                have h1 : (e6 j).1 = e1 := Finset.mem_singleton.mp hm.1
                have hnc : childBlk e1 (e6 j).2 ∉ b.bStar := fun h => (Finset.mem_sdiff.mp hm.2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                obtain ⟨i, hi⟩ := closedBlock_direct_of_not_child pf ⟨b.rStar.val - 1, hr1_lt⟩ e1 hcl_e1 (e6 j).2 fun hr1' hch => by
                  have he : (⟨b.rStar.val - 1 + 1, hr1'⟩ : Fin R_MID) = b.rStar := Fin.ext (by dsimp; omega)
                  rw [he] at hch; exact hnc (by rw [hbStar]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩)
                refine ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiW => ?_⟩⟩, by rw [h1]; exact hi⟩
                obtain ⟨blk', hblk', lf', hlf'⟩ := hWstar_wit i hiW
                have hr1' : b.rStar.val - 1 + 1 < R_MID := by have := b.rStar.isLt; unfold R_MID at *; omega
                have hlf'' : Hit3 pd i ⟨b.rStar.val - 1 + 1, hr1'⟩ (by dsimp; omega) blk' lf' := by
                  have he : (⟨b.rStar.val - 1 + 1, hr1'⟩ : Fin R_MID) = b.rStar := Fin.ext (by dsimp; omega)
                  simpa only [he] using hlf'
                exact hnc ((direct_witness_disjoint_from_row_above hi hlf'').symm ▸ hblk')
              let w6f : Fin 6 → ↥(Finset.univ \ b.Wstar : Finset (Fin q)) := fun j => (hdir6 j).choose
              have hw6f : ∀ j, Hit3 pd (w6f j).1 ⟨b.rStar.val - 1, hr1_lt⟩ (by dsimp; omega) (e6 j).1 (e6 j).2 := fun j => (hdir6 j).choose_spec
              let w6 : Fin 6 ↪ ↥(Finset.univ \ b.Wstar : Finset (Fin q)) := ⟨w6f, fun x y hxy =>
                e6.injective (Prod.ext (hit3_inj_same_row (hw6f x) (congrArg Subtype.val hxy ▸ hw6f y)).1
                  (hit3_inj_same_row (hw6f x) (congrArg Subtype.val hxy ▸ hw6f y)).2)⟩
              set W6 : Finset (Fin q) := Finset.univ.image (w6.trans (Function.Embedding.subtype _))
              let good10 := good10Set badLf e1 B2
              have hg10 : 10 ≤ good10.card := card_good10_ge badLf hbad2 e1 B2 hr2_c2
              let e10 := takePairsEmb good10 hg10
              have hdir10 : ∀ j : Fin 10, ∃ i : ↥(Finset.univ \ (b.Wstar ∪ W6) : Finset (Fin q)),
                  Hit3 pd i.1 ⟨b.rStar.val - 2, by have := b.rStar.isLt; unfold R_MID at *; omega⟩ (by dsimp; omega) (e10 j).1 (e10 j).2 := by
                intro j
                have hf := Finset.mem_filter.mp (takePairsEmb_mem hg10 j)
                have hblkB2 := (Finset.mem_product.mp hf.1).1
                have hnbad := (Finset.mem_sdiff.mp (Finset.mem_product.mp hf.1).2).2
                have hcl : ClosedBlock (List.ofFn pf) ⟨b.rStar.val - 2, by have := b.rStar.isLt; unfold R_MID at *; omega⟩ (e10 j).1 := by
                  rw [← hr2_eq]; exact (Finset.mem_filter.mp hblkB2).2
                obtain ⟨i, hi⟩ := closedBlock_direct_of_not_child pf _ _ hcl _ fun hr1' hch => by
                  have he : (⟨b.rStar.val - 2 + 1, hr1'⟩ : Fin R_MID) = ⟨b.rStar.val - 1, hr1_lt⟩ := Fin.ext (by dsimp; omega)
                  rw [he] at hch
                  have hm : childBlk (e10 j).1 (e10 j).2 ∈ closedBlocksAt (List.ofFn pf) ⟨b.rStar.val - 1, hr1_lt⟩ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
                  rw [he1_eq, Finset.mem_singleton] at hm; exact hf.2 hm
                refine ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiU => ?_⟩⟩, hi⟩
                rcases Finset.mem_union.mp hiU with hiS | hi6
                · obtain ⟨blk', hblk', lf', hlf'⟩ := hWstar_wit i hiS
                  have hr2' : b.rStar.val - 2 + 2 < R_MID := by have := b.rStar.isLt; unfold R_MID at *; omega
                  have hlf'' : Hit3 pd i ⟨b.rStar.val - 2 + 2, hr2'⟩ (by dsimp; omega) blk' lf' := by
                    have he : (⟨b.rStar.val - 2 + 2, hr2'⟩ : Fin R_MID) = b.rStar := Fin.ext (by dsimp; omega)
                    simpa only [he] using hlf'
                  exact hnbad (Finset.mem_image.mpr ⟨blk', hblk', Fin.ext (hit3_adj2_forces_leaf hi hlf'').symm⟩)
                · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi6
                  have hr1' : b.rStar.val - 2 + 1 < R_MID := by have := b.rStar.isLt; unfold R_MID at *; omega
                  have h1 : (e6 u).1 = e1 := Finset.mem_singleton.mp (Finset.mem_product.mp (takePairsEmb_mem he1c u)).1
                  have hu' : Hit3 pd (w6f u).1 ⟨b.rStar.val - 2 + 1, hr1'⟩ (by dsimp; omega) e1 (e6 u).2 := by
                    have he : (⟨b.rStar.val - 2 + 1, hr1'⟩ : Fin R_MID) = ⟨b.rStar.val - 1, hr1_lt⟩ := Fin.ext (by dsimp; omega)
                    simpa only [he, h1] using hw6f u
                  exact hf.2 (direct_witness_disjoint_from_row_above hi hu')
              let w10f : Fin 10 → ↥(Finset.univ \ (b.Wstar ∪ W6) : Finset (Fin q)) := fun j => (hdir10 j).choose
              have hw10f : ∀ j, Hit3 pd (w10f j).1 ⟨b.rStar.val - 2, by have := b.rStar.isLt; unfold R_MID at *; omega⟩ (by dsimp; omega) (e10 j).1 (e10 j).2 := fun j => (hdir10 j).choose_spec
              let w10 : Fin 10 ↪ ↥(Finset.univ \ (b.Wstar ∪ W6) : Finset (Fin q)) := ⟨w10f, fun x y hxy =>
                e10.injective (Prod.ext (hit3_inj_same_row (hw10f x) (congrArg Subtype.val hxy ▸ hw10f y)).1
                  (hit3_inj_same_row (hw10f x) (congrArg Subtype.val hxy ▸ hw10f y)).2)⟩
              have hp1_B := (Finset.mem_inter.mp hp1).1
              have hp1_P := (Finset.mem_inter.mp hp1).2
              have hp2_ex : ∃ p2 ∈ B2, p1 ≠ p2 := by
                obtain ⟨p2, hp2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hp1_B, hr2_c2]; decide : 0 < (B2.erase p1).card)
                exact ⟨p2, (Finset.mem_erase.mp hp2).2, (Finset.mem_erase.mp hp2).1.symm⟩
              obtain ⟨p2, hp2_B, hne12⟩ := hp2_ex
              have hB2_eq : B2 = {p1, p2} := (Finset.eq_of_subset_of_card_le (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
                (by rw [hr2_c2, Finset.card_pair hne12])).symm
              have hBM : B2 ∈ ((parentBlks e1 ×ˢ (Finset.univ : Finset (Fin 64))).filter (fun p => p.1 ≠ p.2) |>.image fun p => ({p.1, p.2} : Finset (Fin 64))).toList :=
                Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨(p1, p2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1_P, Finset.mem_univ _⟩, hne12⟩, hB2_eq.symm⟩)
              refine ⟨_, List.mem_append_right _ (by
                rw [dif_pos ht]; exact List.mem_append_right _ (by
                  rw [dif_pos hr2_ge]; exact List.mem_append_right _
                    (List.mem_flatMap.mpr ⟨e1, (by simp only [Finset.mem_toList, Finset.mem_univ]),
                      List.mem_flatMap.mpr ⟨w6, (by simp only [Finset.mem_toList, Finset.mem_univ]),
                        List.mem_flatMap.mpr ⟨⟨B2, hBM⟩, List.mem_attach _ _,
                          List.mem_map.mpr ⟨w10, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩⟩))), ?_⟩
              rw [BarSpec.hit_append, BarSpec.hit_append]
              exact ⟨⟨hb_hit, fun j => hw6f j⟩, fun j => hw10f j⟩
            · -- No parent in `B2` for any closed block at `r* - 1` ⇒ `brA2_free` (`12` leaves avoiding `badLf` from `univ \ b.Wstar`)!
              let good := B2 ×ˢ (Finset.univ \ badLf : Finset (Fin 8))
              have hgc : 12 ≤ good.card := by
                rw [Finset.card_product, hr2_c2, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
              let e12 := takePairsEmb good hgc
              have hdir12 : ∀ j : Fin 12, ∃ i : ↥(Finset.univ \ b.Wstar : Finset (Fin q)),
                  Hit3 pd i.1 ⟨b.rStar.val - 2, by have := b.rStar.isLt; unfold R_MID at *; omega⟩ (by dsimp; omega) (e12 j).1 (e12 j).2 := by
                intro j
                have hm := Finset.mem_product.mp (takePairsEmb_mem hgc j)
                have hcl : ClosedBlock (List.ofFn pf) ⟨b.rStar.val - 2, by have := b.rStar.isLt; unfold R_MID at *; omega⟩ (e12 j).1 := by
                  rw [← hr2_eq]; exact (Finset.mem_filter.mp hm.1).2
                obtain ⟨i, hi⟩ := closedBlock_direct_of_not_child pf _ _ hcl _ fun hr1' hch => by
                  have he : (⟨b.rStar.val - 2 + 1, hr1'⟩ : Fin R_MID) = ⟨b.rStar.val - 1, hr1_lt⟩ := Fin.ext (by dsimp; omega)
                  rw [he] at hch
                  have hle1 := hmid_le1 ⟨b.rStar.val - 1, hr1_lt⟩ (by dsimp; omega) (by dsimp; omega)
                  have hmem : childBlk (e12 j).1 (e12 j).2 ∈ closedBlocksAt (List.ofFn pf) ⟨b.rStar.val - 1, hr1_lt⟩ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
                  have hc1 : (closedBlocksAt (List.ofFn pf) ⟨b.rStar.val - 1, hr1_lt⟩).card = 1 := le_antisymm hle1 (Finset.card_pos.mpr ⟨_, hmem⟩)
                  obtain ⟨e1, he1⟩ := Finset.card_eq_one.mp hc1
                  rw [he1, Finset.mem_singleton] at hmem
                  have hpar : (e12 j).1 ∈ parentBlks e1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := congrArg Fin.val hmem; dsimp [childBlk] at this; omega⟩
                  exact he1_ex ⟨e1, he1, (e12 j).1, Finset.mem_inter.mpr ⟨hm.1, hpar⟩⟩
                refine ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiW => ?_⟩⟩, hi⟩
                obtain ⟨blk', hblk', lf', hlf'⟩ := hWstar_wit i hiW
                have hr2' : b.rStar.val - 2 + 2 < R_MID := by have := b.rStar.isLt; unfold R_MID at *; omega
                have hlf'' : Hit3 pd i ⟨b.rStar.val - 2 + 2, hr2'⟩ (by dsimp; omega) blk' lf' := by
                  have he : (⟨b.rStar.val - 2 + 2, hr2'⟩ : Fin R_MID) = b.rStar := Fin.ext (by dsimp; omega)
                  simpa only [he] using hlf'
                exact (Finset.mem_sdiff.mp hm.2).2 (Finset.mem_image.mpr ⟨blk', hblk', Fin.ext (hit3_adj2_forces_leaf hi hlf'').symm⟩)
              let wf : Fin 12 → ↥(Finset.univ \ b.Wstar : Finset (Fin q)) := fun j => (hdir12 j).choose
              have hwf : ∀ j, Hit3 pd (wf j).1 ⟨b.rStar.val - 2, by have := b.rStar.isLt; unfold R_MID at *; omega⟩ (by dsimp; omega) (e12 j).1 (e12 j).2 := fun j => (hdir12 j).choose_spec
              let w12 : Fin 12 ↪ ↥(Finset.univ \ b.Wstar : Finset (Fin q)) := ⟨wf, fun x y hxy =>
                e12.injective (Prod.ext (hit3_inj_same_row (hwf x) (congrArg Subtype.val hxy ▸ hwf y)).1
                  (hit3_inj_same_row (hwf x) (congrArg Subtype.val hxy ▸ hwf y)).2)⟩
              have hBM : B2 ∈ (Finset.powersetCard 2 (Finset.univ : Finset (Fin 64))).toList :=
                Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hr2_c2⟩)
              refine ⟨_, List.mem_append_right _ (by
                rw [dif_pos ht]; exact List.mem_append_right _ (by
                  rw [dif_pos hr2_ge]; exact List.mem_append_left _
                    (List.mem_flatMap.mpr ⟨⟨B2, hBM⟩, List.mem_attach _ _,
                      List.mem_map.mpr ⟨w12, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩))), ?_⟩
              rw [BarSpec.hit_append]; exact ⟨hb_hit, fun j => hwf j⟩
        · -- Case B (`b.hasTop = true`):
          rcases hcase with h_m1 | h_m2
          · -- `r2 = r* - 1` (`brB1`):
            have hr1_ge : 2 ≤ b.rStar.val := by omega
            have hr2_eq : r2 = ⟨b.rStar.val - 1, by have := b.rStar.isLt; unfold R_MID at *; omega⟩ := Fin.ext (by dsimp; omega)
            let nc := nc10Set b.bStar B2 b.cTop
            have hnc10 : 10 ≤ nc.card := card_nc10_ge b.bStar B2 b.cTop b.hbStar hr2_c2
            let e10 := takePairsEmb nc hnc10
            have hdir10 : ∀ j : Fin 10, ∃ i : ↥(Finset.univ \ (b.Wstar ∪ b.Wtop) : Finset (Fin q)),
                Hit3 pd i.1 ⟨b.rStar.val - 1, by have := b.rStar.isLt; unfold R_MID at *; omega⟩ (by dsimp; omega) (e10 j).1 (e10 j).2 := by
              intro j
              have hf := Finset.mem_filter.mp (takePairsEmb_mem hnc10 j)
              have hcl : ClosedBlock (List.ofFn pf) ⟨b.rStar.val - 1, by have := b.rStar.isLt; unfold R_MID at *; omega⟩ (e10 j).1 := by
                rw [← hr2_eq]; exact (Finset.mem_filter.mp (Finset.mem_product.mp hf.1).1).2
              obtain ⟨i, hi⟩ := closedBlock_direct_of_not_child pf _ _ hcl _ fun hr1' hch => by
                have he : (⟨b.rStar.val - 1 + 1, hr1'⟩ : Fin R_MID) = b.rStar := Fin.ext (by dsimp; omega)
                rw [he] at hch; exact hf.2.1 (by rw [hbStar]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩)
              refine ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiU => ?_⟩⟩, hi⟩
              rcases Finset.mem_union.mp hiU with hiS | hiT
              · obtain ⟨blk', hblk', lf', hlf'⟩ := hWstar_wit i hiS
                have hr1' : b.rStar.val - 1 + 1 < R_MID := by have := b.rStar.isLt; unfold R_MID at *; omega
                have hlf'' : Hit3 pd i ⟨b.rStar.val - 1 + 1, hr1'⟩ (by dsimp; omega) blk' lf' := by
                  have he : (⟨b.rStar.val - 1 + 1, hr1'⟩ : Fin R_MID) = b.rStar := Fin.ext (by dsimp; omega)
                  simpa only [he] using hlf'
                exact hf.2.1 ((direct_witness_disjoint_from_row_above hi hlf'').symm ▸ hblk')
              · have hrTop := b.hrTop ht
                obtain ⟨lf', hlf'⟩ := hWtop_wit i hiT hrTop
                have hr2' : b.rStar.val - 1 + 2 < R_MID := by omega
                have hlf'' : Hit3 pd i ⟨b.rStar.val - 1 + 2, hr2'⟩ (by dsimp; omega) b.cTop lf' := by
                  have he : (⟨b.rStar.val - 1 + 2, hr2'⟩ : Fin R_MID) = ⟨b.rStar.val + 1, hrTop⟩ := Fin.ext (by dsimp; omega)
                  simpa only [he] using hlf'
                exact hf.2.2 (Fin.ext (hit3_adj2_forces_leaf hi hlf''))
            let wf : Fin 10 → ↥(Finset.univ \ (b.Wstar ∪ b.Wtop) : Finset (Fin q)) := fun j => (hdir10 j).choose
            have hwf : ∀ j, Hit3 pd (wf j).1 ⟨b.rStar.val - 1, by have := b.rStar.isLt; unfold R_MID at *; omega⟩ (by dsimp; omega) (e10 j).1 (e10 j).2 := fun j => (hdir10 j).choose_spec
            let w10 : Fin 10 ↪ ↥(Finset.univ \ (b.Wstar ∪ b.Wtop) : Finset (Fin q)) := ⟨wf, fun x y hxy =>
              e10.injective (Prod.ext (hit3_inj_same_row (hwf x) (congrArg Subtype.val hxy ▸ hwf y)).1
                (hit3_inj_same_row (hwf x) (congrArg Subtype.val hxy ▸ hwf y)).2)⟩
            have hBM : B2 ∈ (Finset.powersetCard 2 (Finset.univ : Finset (Fin 64))).toList :=
              Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hr2_c2⟩)
            refine ⟨_, List.mem_append_right _ (by
              rw [dif_neg (by simp [ht])]; exact List.mem_append_left _ (by
                rw [dif_pos hr1_ge]; exact List.mem_flatMap.mpr ⟨⟨B2, hBM⟩, List.mem_attach _ _,
                  List.mem_map.mpr ⟨w10, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩)), ?_⟩
            rw [BarSpec.hit_append]; exact ⟨hb_hit, fun j => hwf j⟩
          · -- `r2 = r* - 2` (`brB2`):
            have hr2_ge : 3 ≤ b.rStar.val := by omega
            have hr2_eq : r2 = ⟨b.rStar.val - 2, by have := b.rStar.isLt; unfold R_MID at *; omega⟩ := Fin.ext (by dsimp; omega)
            have hr1_lt : b.rStar.val - 1 < R_MID := by have := b.rStar.isLt; unfold R_MID at *; omega
            set C1 : Finset (Fin 64) := closedBlocksAt (List.ofFn pf) ⟨b.rStar.val - 1, hr1_lt⟩
            have hC1_le : C1.card ≤ 1 := hmid_le1 ⟨b.rStar.val - 1, hr1_lt⟩ (by dsimp; omega) (by dsimp; omega)
            let badLf : Finset (Fin 8) := b.bStar.image fun blk : Fin 64 => (⟨blk.val / 8, by omega⟩ : Fin 8)
            have hbad2 : badLf.card ≤ 2 := Finset.card_image_le.trans (le_of_eq b.hbStar)
            let b0 := finsetEmb B2 (Fin.cast hr2_c2.symm ⟨0, by decide⟩)
            let b1 := finsetEmb B2 (Fin.cast hr2_c2.symm ⟨1, by decide⟩)
            have hgood5 : ∀ blk ∈ B2, 5 ≤ (Finset.univ \ (childLeaves blk C1 ∪ badLf) : Finset (Fin 8)).card := fun blk _ => by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
              have h1 := (card_childLeaves_le blk C1).trans hC1_le
              have hu := Finset.card_union_le (childLeaves blk C1) badLf; omega
            obtain ⟨L1, _, hL1sub, hL1card⟩ := exists_subset_card (hgood5 b0 (finsetEmb_mem B2 _))
            obtain ⟨L2, _, hL2sub, hL2card⟩ := exists_subset_card (hgood5 b1 (finsetEmb_mem B2 _))
            have hne01 : b0 ≠ b1 := fun h => absurd (congrArg Fin.val (Fin.cast_injective hr2_c2.symm ((finsetEmb B2).injective h))) (by decide)
            let e10 : Fin 10 ↪ Fin 64 × Fin 8 :=
              { toFun := fun j => if h : j.val < 5 then (b0, finsetEmb L1 (Fin.cast hL1card.symm ⟨j.val, h⟩))
                  else (b1, finsetEmb L2 (Fin.cast hL2card.symm ⟨j.val - 5, by omega⟩))
                inj' := fun x y hxy => by
                  by_cases hx : x.val < 5 <;> by_cases hy : y.val < 5
                  · simp only [hx, hy, ↓reduceDIte, Prod.mk.injEq] at hxy
                    exact Fin.ext (by simpa using congrArg Fin.val (Fin.cast_injective hL1card.symm ((finsetEmb L1).injective hxy.2)))
                  · simp only [hx, hy, ↓reduceDIte, Prod.mk.injEq] at hxy; exact absurd hxy.1 hne01
                  · simp only [hx, hy, ↓reduceDIte, Prod.mk.injEq] at hxy; exact absurd hxy.1.symm hne01
                  · simp only [hx, hy, ↓reduceDIte, Prod.mk.injEq] at hxy
                    have hv := congrArg Fin.val (Fin.cast_injective hL2card.symm ((finsetEmb L2).injective hxy.2)); dsimp at hv; exact Fin.ext (by omega) }
            have hdir10 : ∀ j : Fin 10, ∃ i : ↥(Finset.univ \ b.Wstar : Finset (Fin q)),
                Hit3 pd i.1 ⟨b.rStar.val - 2, by have := b.rStar.isLt; unfold R_MID at *; omega⟩ (by dsimp; omega) (e10 j).1 (e10 j).2 := by
              intro j
              have hinfo : (e10 j).1 ∈ B2 ∧ (e10 j).2 ∉ childLeaves (e10 j).1 C1 ∪ badLf := by
                by_cases hj : j.val < 5
                · have he10 : e10 j = (b0, finsetEmb L1 (Fin.cast hL1card.symm ⟨j.val, hj⟩)) := dif_pos hj
                  rw [he10]
                  exact ⟨finsetEmb_mem B2 _, (Finset.mem_sdiff.mp (hL1sub (finsetEmb_mem L1 _))).2⟩
                · have he10 : e10 j = (b1, finsetEmb L2 (Fin.cast hL2card.symm ⟨j.val - 5, by omega⟩)) := dif_neg hj
                  rw [he10]
                  exact ⟨finsetEmb_mem B2 _, (Finset.mem_sdiff.mp (hL2sub (finsetEmb_mem L2 _))).2⟩
              have hcl : ClosedBlock (List.ofFn pf) ⟨b.rStar.val - 2, by have := b.rStar.isLt; unfold R_MID at *; omega⟩ (e10 j).1 := by
                rw [← hr2_eq]; exact (Finset.mem_filter.mp hinfo.1).2
              obtain ⟨i, hi⟩ := closedBlock_direct_of_not_child pf _ _ hcl _ fun hr1' hch => by
                have he : (⟨b.rStar.val - 2 + 1, hr1'⟩ : Fin R_MID) = ⟨b.rStar.val - 1, hr1_lt⟩ := Fin.ext (by dsimp; omega)
                rw [he] at hch
                exact hinfo.2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩⟩))
              refine ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiW => ?_⟩⟩, hi⟩
              obtain ⟨blk', hblk', lf', hlf'⟩ := hWstar_wit i hiW
              have hr2' : b.rStar.val - 2 + 2 < R_MID := by have := b.rStar.isLt; unfold R_MID at *; omega
              have hlf'' : Hit3 pd i ⟨b.rStar.val - 2 + 2, hr2'⟩ (by dsimp; omega) blk' lf' := by
                have he : (⟨b.rStar.val - 2 + 2, hr2'⟩ : Fin R_MID) = b.rStar := Fin.ext (by dsimp; omega)
                simpa only [he] using hlf'
              exact hinfo.2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨blk', hblk', Fin.ext (hit3_adj2_forces_leaf hi hlf'').symm⟩))
            let wf : Fin 10 → ↥(Finset.univ \ b.Wstar : Finset (Fin q)) := fun j => (hdir10 j).choose
            have hwf : ∀ j, Hit3 pd (wf j).1 ⟨b.rStar.val - 2, by have := b.rStar.isLt; unfold R_MID at *; omega⟩ (by dsimp; omega) (e10 j).1 (e10 j).2 := fun j => (hdir10 j).choose_spec
            let w10 : Fin 10 ↪ ↥(Finset.univ \ b.Wstar : Finset (Fin q)) := ⟨wf, fun x y hxy =>
              e10.injective (Prod.ext (hit3_inj_same_row (hwf x) (congrArg Subtype.val hxy ▸ hwf y)).1
                (hit3_inj_same_row (hwf x) (congrArg Subtype.val hxy ▸ hwf y)).2)⟩
            have hBM : B2 ∈ (Finset.powersetCard 2 (Finset.univ : Finset (Fin 64))).toList :=
              Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hr2_c2⟩)
            have hL1M : L1 ∈ (Finset.powersetCard 5 (Finset.univ : Finset (Fin 8))).toList :=
              Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hL1card⟩)
            have hL2M : L2 ∈ (Finset.powersetCard 5 (Finset.univ : Finset (Fin 8))).toList :=
              Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hL2card⟩)
            refine ⟨_, List.mem_append_right _ (by
              rw [dif_neg (by simp [ht])]; exact List.mem_append_right _ (by
                rw [dif_pos hr2_ge]; exact List.mem_flatMap.mpr ⟨⟨B2, hBM⟩, List.mem_attach _ _,
                  List.mem_flatMap.mpr ⟨⟨L1, hL1M⟩, List.mem_attach _ _,
                    List.mem_flatMap.mpr ⟨⟨L2, hL2M⟩, List.mem_attach _ _,
                      List.mem_map.mpr ⟨w10, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩⟩)), ?_⟩
            rw [BarSpec.hit_append]; exact ⟨hb_hit, fun j => hwf j⟩
  -- Apply `ev_ind_cfun_le_mul_qLf_digits` to `E_two false` (`baseAList`) and `E_two true` (`baseBList`)!
  have hEA : expectedValue (sampleList bodyDist q) (fun P => ind (E_two false P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal (((pSrA_q q * fSr2A_q q) * qLfRat q : ℚ) : ℝ) := by
    let LA := (baseAList q).flatMap extendSrTwo
    have hfA_nn : 0 ≤ fSr2A_q q := by
      unfold fSr2A_q; exact qAdd_nonneg (qAdd_nonneg (qAdd_nonneg (pSrA_q_nonneg q) (pSrB_q_nonneg q))
        (qAdd_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (by split_ifs; exact mul_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (qAdd_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _))); norm_num)))
        (by split_ifs; exact qMulNat_nonneg _ (exactFallPow_nonneg _ _ _); norm_num)
    refine ev_ind_cfun_le_mul_qLf_digits (E_two false) (fun g => ∃ wb ∈ LA, wb.bs.hit g) (mul_nonneg (pSrA_q_nonneg q) hfA_nn) ?_ ?_
    · rintro pf ⟨hle2, rStar, hrStar, h2, _, huncl, r2, hr2_lt, hr2_c2⟩
      obtain ⟨b, hb_m, hb_r, hb_B, hb_hit, hW_wit⟩ := exists_baseA_of_row pf rStar hrStar h2 huncl
      have hhasF : b.hasTop = false := by
        unfold baseAList at hb_m
        simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at hb_m
        rcases hb_m with ⟨_, _, _, _, _, _, rfl⟩; rfl
      obtain ⟨wb, hwb_m, hwb_hit⟩ := hcompl_step pf b hle2 (hb_B.trans (by rw [hb_r]))
        (fun h => by simp [hhasF] at h) hb_hit
        (fun i hi => by have := hW_wit i hi; simpa only [hb_r] using this)
        (fun i hi _ => by exfalso; rw [b.hWtop_card.1 hhasF] at hi; exact Finset.notMem_empty _ hi)
        ⟨r2, by rw [hb_r]; exact hr2_lt, hr2_c2⟩
      exact ⟨wb, List.mem_flatMap.mpr ⟨b, hb_m, hwb_m⟩, hwb_hit⟩
    · refine (avgPi_exists_wb_le LA).trans ?_
      refine (sum_list_wt_bind (baseAList q) extendSrTwo SR2Base.wt WeightedBars.wt (fSr2A_q q) hfA_nn ?_).trans
        (mul_le_mul_of_nonneg_right (sum_baseAList_wt_le hq) hfA_nn)
      intro b hb
      have hhasF : b.hasTop = false := by
        unfold baseAList at hb
        simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at hb
        rcases hb with ⟨_, _, _, _, _, _, rfl⟩; rfl
      simpa [hhasF] using sum_extendSrTwo_wt_le hq b
  have hEB : expectedValue (sampleList bodyDist q) (fun P => ind (E_two true P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal (((pSrB_q q * fSr2B_q q) * qLfRat q : ℚ) : ℝ) := by
    let LB := (baseBList q).flatMap extendSrTwo
    have hfB_nn : 0 ≤ fSr2B_q q := by
      unfold fSr2B_q; exact qAdd_nonneg (qAdd_nonneg (qAdd_nonneg (pSrA_q_nonneg q) (pSrB_q_nonneg q))
        (qAdd_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (by split_ifs; exact mul_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (qAdd_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _))); norm_num)))
        (by split_ifs; exact qMulNat_nonneg _ (exactFallPow_nonneg _ _ _); norm_num)
    refine ev_ind_cfun_le_mul_qLf_digits (E_two true) (fun g => ∃ wb ∈ LB, wb.bs.hit g) (mul_nonneg (pSrB_q_nonneg q) hfB_nn) ?_ ?_
    · rintro pf ⟨hle2, rStar, hrStar, h2, hgt1, ⟨hr1, hc1_1⟩, r2, hr2_lt, hr2_c2⟩
      obtain ⟨c1, hc1_eq⟩ := Finset.card_eq_one.mp hc1_1
      obtain ⟨b, hb_m, hb_r, hb_B, hb_c, hb_hit, hW_wit, hWt_wit⟩ := exists_baseB_of_row pf rStar hrStar hr1 h2 c1 hc1_eq
        (fun hr2 => hgt1 ⟨rStar.val + 2, hr2⟩ (by dsimp; omega))
      have hhasT : b.hasTop = true := by
        unfold baseBList at hb_m
        simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_append, List.mem_map] at hb_m
        rcases hb_m with ⟨_, _, _, _, _, _, _, _, (⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩)⟩ <;> rfl
      obtain ⟨wb, hwb_m, hwb_hit⟩ := hcompl_step pf b hle2 (hb_B.trans (by rw [hb_r]))
        (fun _ => ⟨by rw [hb_r]; exact hr1, by simpa only [hb_r, hb_c] using hc1_eq⟩) hb_hit
        (fun i hi => by have := hW_wit i hi; simpa only [hb_r] using this)
        (fun i hi hr1' => by have := hWt_wit i hi; simpa only [hb_r, hb_c] using this)
        ⟨r2, by rw [hb_r]; exact hr2_lt, hr2_c2⟩
      exact ⟨wb, List.mem_flatMap.mpr ⟨b, hb_m, hwb_m⟩, hwb_hit⟩
    · refine (avgPi_exists_wb_le LB).trans ?_
      refine (sum_list_wt_bind (baseBList q) extendSrTwo SR2Base.wt WeightedBars.wt (fSr2B_q q) hfB_nn ?_).trans
        (mul_le_mul_of_nonneg_right (sum_baseBList_wt_le hq) hfB_nn)
      intro b hb
      have hhasT : b.hasTop = true := by
        unfold baseBList at hb
        simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_append, List.mem_map] at hb
        rcases hb with ⟨_, _, _, _, _, _, _, _, (⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩)⟩ <;> rfl
      simpa [hhasT] using sum_extendSrTwo_wt_le hq b
  -- Combine `hEA` and `hEB`!
  refine (ev_ind_mono_cfun hpart).trans ?_
  have hfA_nn : 0 ≤ fSr2A_q q := by
    unfold fSr2A_q; exact qAdd_nonneg (qAdd_nonneg (qAdd_nonneg (pSrA_q_nonneg q) (pSrB_q_nonneg q))
      (qAdd_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (by split_ifs; exact mul_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (qAdd_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _))); norm_num)))
      (by split_ifs; exact qMulNat_nonneg _ (exactFallPow_nonneg _ _ _); norm_num)
  have hfB_nn : 0 ≤ fSr2B_q q := by
    unfold fSr2B_q; exact qAdd_nonneg (qAdd_nonneg (qAdd_nonneg (pSrA_q_nonneg q) (pSrB_q_nonneg q))
      (qAdd_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (by split_ifs; exact mul_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (qAdd_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _))); norm_num)))
      (by split_ifs; exact qMulNat_nonneg _ (exactFallPow_nonneg _ _ _); norm_num)
  have hcomb := ev_ind_or_le (E_two false) (E_two true)
    (mul_nonneg (mul_nonneg (pSrA_q_nonneg q) hfA_nn) (qLfRat_nonneg q))
    (mul_nonneg (mul_nonneg (pSrB_q_nonneg q) hfB_nn) (qLfRat_nonneg q)) hEA hEB
  refine hcomb.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr ?_))
  have hA1 : pSrA_q q * fSr2A_q q ≤ 1 / 2 := by
    have h1 : pSrA_q q ≤ 1 / 2 := by
      rw [pSrA_q_eq hq]; exact mul_exactFallPow_le_of_q_le_val hq (by norm_num)
    have h2 : fSr2A_q q ≤ 1 := min_le_left _ _
    nlinarith [pSrA_q_nonneg q]
  have hB1 : pSrB_q q * fSr2B_q q ≤ 1 / 2 := by
    have h1 : pSrB_q q ≤ 1 / 2 := by
      rw [pSrB_q_eq hq]; split_ifs with hq7
      · have a : ((14 * 64 * 8 : Nat) : ℚ) * exactFallPow q 7 9 ≤ 1 :=
          mul_exactFallPow_le_of_q_le_val hq (by norm_num)
        have b1 : ((28 : Nat) : ℚ) * exactFallPow (q - 7) 14 9 ≤ 1 / 4 :=
          mul_exactFallPow_le_of_q_le_val (show q - 7 ≤ 77 by omega) (by norm_num)
        have b2 : ((2016 : Nat) : ℚ) * exactFallPow (q - 7) 15 9 ≤ 1 / 4 :=
          mul_exactFallPow_le_of_q_le_val (show q - 7 ≤ 77 by omega) (by norm_num)
        have hnn1 : 0 ≤ ((14 * 64 * 8 : Nat) : ℚ) * exactFallPow q 7 9 :=
          mul_nonneg (by positivity) (exactFallPow_nonneg _ _ _)
        have hnn2 : 0 ≤ ((28 : Nat) : ℚ) * exactFallPow (q - 7) 14 9 + ((2016 : Nat) : ℚ) * exactFallPow (q - 7) 15 9 :=
          add_nonneg (mul_nonneg (by positivity) (exactFallPow_nonneg _ _ _)) (mul_nonneg (by positivity) (exactFallPow_nonneg _ _ _))
        rw [← mul_add]
        calc _ ≤ 1 * (1 / 4 + 1 / 4) := mul_le_mul a (add_le_add b1 b2) hnn2 (by norm_num)
          _ = 1 / 2 := by norm_num
      · norm_num
    have h2 : fSr2B_q q ≤ 1 := min_le_left _ _
    nlinarith [pSrB_q_nonneg q]
  rw [qAdd_eq_add_of_le_one (show pSrA_q q * fSr2A_q q + pSrB_q q * fSr2B_q q ≤ 1 by linarith)]
  exact (min_le_right _ _).trans_eq (by ring)

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcBridge
