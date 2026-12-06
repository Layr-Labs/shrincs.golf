import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcSR2Base

/-!
# `Cubic3S` Upward-Closure `E_sr2` Shared Core (`UcSR2Core.lean`)

Provides reusable target definitions (`fExt1A_q`, `fExt2A_q`, `fExtB_q`, `wcSrA0..2_q`, `wcSrB0_q`,
`tSrA_q`, `tSrB_q`), non-saturation lemmas, `WeightedExtra` list union bounds, `SR2Base.starHitsLeaf` /
`topHitsLeaf` deterministic collision finsets, `GridSeg.okForBars_sr2`, and the 1/2/3-row segment
packing lemmas shared between `UcSR2A` and `UcSR2B`.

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
open OracleComp
open scoped ENNReal BigOperators

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

/-! ### 1. Exact Rational Targets (`fExt1A`, `fExt2A`, `fExtB`, `wcSrA0..2`, `wcSrB0`, `tSrA`, `tSrB`) -/

def fExt1A_q (q : Nat) : ℚ :=
  qAdd (qMulNat (15 * 64) (exactFallPow q 8 9))
       (if q ≥ 16 then qMulNat (3 * 64 * 28) (exactFallPow (q - 16) 6 9) else 0)

def fExt2A_q (q : Nat) : ℚ :=
  qAdd
    (qAdd (fExt1A_q q) (if q ≥ 21 then qMulNat (3 * 64 * 56) (exactFallPow (q - 21) 5 9) else 0))
    (qAdd (if q ≥ 6 then qMulNat 72 (exactFallPow (q - 6) 7 9) else 0)
          (if q ≥ 12 then qMulNat 8 (exactFallPow (q - 12) 6 9) else 0))

def fExtB_q (q : Nat) : ℚ :=
  qAdd
    (qAdd (qMulNat (15 * 64) (exactFallPow q 8 9))
          (if q ≥ 21 then qMulNat (64 * 56) (exactFallPow (q - 21) 5 9) else 0))
    (qAdd (if q ≥ 14 then qMulNat (64 * 28) (exactFallPow (q - 14) 6 9) else 0)
          (qAdd (if q ≥ 6 then qMulNat 72 (exactFallPow (q - 6) 7 9) else 0)
                (if q ≥ 12 then qMulNat 8 (exactFallPow (q - 12) 6 9) else 0)))

def wcSrA0_q (q : Nat) : ℚ :=
  (List.range 14).foldl (fun acc a => max acc (exactTop1D q a * exactSeg1D q (13 - a) true 2 2 2)) 0

def wcSrA1_q (q : Nat) : ℚ :=
  let wcSrA1a := (List.range 11).foldl (fun acc a =>
    (List.range (11 - a)).foldl (fun acc2 b =>
      max acc2 ((exactTop1D q a * exactSeg1D q b false 4 4 2) * exactSeg1D q (10 - a - b) true 4 4 2)) acc) 0
  (List.range 12).foldl (fun acc a => max acc (exactTop1D q a * exactSeg1D q (11 - a) true 4 4 2)) wcSrA1a

def wcSrA2_q (q : Nat) : ℚ :=
  let wcSrA2a := (List.range 8).foldl (fun acc a =>
    (List.range (8 - a)).foldl (fun acc2 b =>
      (List.range (8 - a - b)).foldl (fun acc3 c =>
        max acc3 (((exactTop1D q a * exactSeg1D q b false 4 4 2) * exactSeg1D q c false 4 4 2) *
          exactSeg1D q (7 - a - b - c) true 4 4 2)) acc2) acc) 0
  let wcSrA2b := (List.range 9).foldl (fun acc a =>
    (List.range (9 - a)).foldl (fun acc2 b =>
      max acc2 ((exactTop1D q a * exactSeg1D q b false 4 4 2) * exactSeg1D q (8 - a - b) true 4 4 2)) acc) wcSrA2a
  (List.range 10).foldl (fun acc a => max acc (exactTop1D q a * exactSeg1D q (9 - a) true 4 4 2)) wcSrA2b

def wcSrB0_q (q : Nat) : ℚ :=
  (List.range 13).foldl (fun acc a => max acc (exactTop1D q a * exactSeg1D q (12 - a) true 3 3 3)) 0

def tSrA_q (q : Nat) : ℚ :=
  let pSrA := pSrA_q q
  let pSrA1 := pSrA * fExt1A_q q
  let pSrA2 := pSrA1 * fExt2A_q q
  let pSrA3 := pSrA2 * fExt2A_q q
  qAdd (qAdd (pSrA * wcSrA0_q q) (pSrA1 * wcSrA1_q q))
       (qAdd (pSrA2 * wcSrA2_q q) (pSrA3 * qLfRat q))

def tSrB_q (q : Nat) : ℚ :=
  let pSrB := pSrB_q q
  let pSrB1e := pSrB * fExtB_q q
  let pSrB2e := pSrB1e * fExtB_q q
  qAdd (qAdd (pSrB * wcSrB0_q q) (pSrB1e * wcSrA2_q q)) (pSrB2e * qLfRat q)

theorem fExt1A_q_nonneg (q : Nat) : 0 ≤ fExt1A_q q := by
  unfold fExt1A_q
  exact qAdd_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _))
    (by split_ifs; exact qMulNat_nonneg _ (exactFallPow_nonneg _ _ _); norm_num)

theorem fExt2A_q_nonneg (q : Nat) : 0 ≤ fExt2A_q q := by
  unfold fExt2A_q
  exact qAdd_nonneg
    (qAdd_nonneg (fExt1A_q_nonneg q) (by split_ifs; exact qMulNat_nonneg _ (exactFallPow_nonneg _ _ _); norm_num))
    (qAdd_nonneg (by split_ifs; exact qMulNat_nonneg _ (exactFallPow_nonneg _ _ _); norm_num)
                 (by split_ifs; exact qMulNat_nonneg _ (exactFallPow_nonneg _ _ _); norm_num))

theorem fExtB_q_nonneg (q : Nat) : 0 ≤ fExtB_q q := by
  unfold fExtB_q
  exact qAdd_nonneg
    (qAdd_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _))
                 (by split_ifs; exact qMulNat_nonneg _ (exactFallPow_nonneg _ _ _); norm_num))
    (qAdd_nonneg (by split_ifs; exact qMulNat_nonneg _ (exactFallPow_nonneg _ _ _); norm_num)
                 (qAdd_nonneg (by split_ifs; exact qMulNat_nonneg _ (exactFallPow_nonneg _ _ _); norm_num)
                              (by split_ifs; exact qMulNat_nonneg _ (exactFallPow_nonneg _ _ _); norm_num)))

theorem wcSrA0_q_nonneg (q : Nat) : 0 ≤ wcSrA0_q q := by
  unfold wcSrA0_q
  exact (mul_nonneg (exactTop1D_nonneg q 0) (exactSeg1D_nonneg q 13 true 2 2 2)).trans
    (le_foldl_max_q_elem 14 (fun a => exactTop1D q a * exactSeg1D q (13 - a) true 2 2 2) 0 (k := 0) (by omega))

theorem wcSrA1_q_nonneg (q : Nat) : 0 ≤ wcSrA1_q q := by
  unfold wcSrA1_q
  exact (mul_nonneg (exactTop1D_nonneg q 0) (exactSeg1D_nonneg q 11 true 4 4 2)).trans
    (le_foldl_max_q_elem 12 (fun a => exactTop1D q a * exactSeg1D q (11 - a) true 4 4 2) _ (k := 0) (by omega))

theorem wcSrA2_q_nonneg (q : Nat) : 0 ≤ wcSrA2_q q := by
  unfold wcSrA2_q
  exact (mul_nonneg (exactTop1D_nonneg q 0) (exactSeg1D_nonneg q 9 true 4 4 2)).trans
    (le_foldl_max_q_elem 10 (fun a => exactTop1D q a * exactSeg1D q (9 - a) true 4 4 2) _ (k := 0) (by omega))

theorem wcSrB0_q_nonneg (q : Nat) : 0 ≤ wcSrB0_q q := by
  unfold wcSrB0_q
  exact (mul_nonneg (exactTop1D_nonneg q 0) (exactSeg1D_nonneg q 12 true 3 3 3)).trans
    (le_foldl_max_q_elem 13 (fun a => exactTop1D q a * exactSeg1D q (12 - a) true 3 3 3) 0 (k := 0) (by omega))

theorem tSrA_q_nonneg (q : Nat) : 0 ≤ tSrA_q q := by
  unfold tSrA_q
  exact qAdd_nonneg
    (qAdd_nonneg (mul_nonneg (pSrA_q_nonneg q) (wcSrA0_q_nonneg q))
      (mul_nonneg (mul_nonneg (pSrA_q_nonneg q) (fExt1A_q_nonneg q)) (wcSrA1_q_nonneg q)))
    (qAdd_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pSrA_q_nonneg q) (fExt1A_q_nonneg q)) (fExt2A_q_nonneg q)) (wcSrA2_q_nonneg q))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pSrA_q_nonneg q) (fExt1A_q_nonneg q)) (fExt2A_q_nonneg q)) (fExt2A_q_nonneg q)) (qLfRat_nonneg q)))

theorem tSrB_q_nonneg (q : Nat) : 0 ≤ tSrB_q q := by
  unfold tSrB_q
  exact qAdd_nonneg
    (qAdd_nonneg (mul_nonneg (pSrB_q_nonneg q) (wcSrB0_q_nonneg q))
      (mul_nonneg (mul_nonneg (pSrB_q_nonneg q) (fExtB_q_nonneg q)) (wcSrA2_q_nonneg q)))
    (mul_nonneg (mul_nonneg (mul_nonneg (pSrB_q_nonneg q) (fExtB_q_nonneg q)) (fExtB_q_nonneg q)) (qLfRat_nonneg q))

theorem fExt1A_q_eq {q : Nat} (hq : q ≤ 84) :
    fExt1A_q q =
      ((15 * 64 : Nat) : ℚ) * exactFallPow q 8 9 +
      (if q ≥ 16 then ((3 * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0) := by
  unfold fExt1A_q
  have h1 : ((15 * 64 : Nat) : ℚ) * exactFallPow q 8 9 ≤ 1 / 4 :=
    mul_exactFallPow_le_of_q_le_val hq (by norm_num)
  have h2 : (if q ≥ 16 then ((3 * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0) ≤ 1 / 4 := by
    split_ifs with hq16
    · exact mul_exactFallPow_le_of_q_le_val (show q - 16 ≤ 68 by omega) (by norm_num)
    · norm_num
  have e1 := qMulNat_eq_mul_of_le_one (h1.trans (by norm_num))
  have e2 : (if q ≥ 16 then qMulNat (3 * 64 * 28) (exactFallPow (q - 16) 6 9) else 0) =
      (if q ≥ 16 then ((3 * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0) := by
    split_ifs with hq16
    · exact qMulNat_eq_mul_of_le_one (mul_exactFallPow_le_of_q_le_val (show q - 16 ≤ 68 by omega) (by norm_num))
    · rfl
  rw [e1, e2]
  exact qAdd_eq_add_of_le_one ((add_le_add h1 h2).trans (by norm_num))

theorem fExt2A_q_eq {q : Nat} (hq : q ≤ 84) :
    fExt2A_q q =
      ((15 * 64 : Nat) : ℚ) * exactFallPow q 8 9 +
      (if q ≥ 16 then ((3 * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0) +
      (if q ≥ 21 then ((3 * 64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 else 0) +
      ((if q ≥ 6 then ((72 : Nat) : ℚ) * exactFallPow (q - 6) 7 9 else 0) +
       (if q ≥ 12 then ((8 : Nat) : ℚ) * exactFallPow (q - 12) 6 9 else 0)) := by
  unfold fExt2A_q
  rw [fExt1A_q_eq hq]
  have h1 : ((15 * 64 : Nat) : ℚ) * exactFallPow q 8 9 ≤ 1 / 16 :=
    mul_exactFallPow_le_of_q_le_val hq (by norm_num)
  have h2 : (if q ≥ 16 then ((3 * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9 else 0) ≤ 1 / 16 := by
    split_ifs with hq16
    · exact mul_exactFallPow_le_of_q_le_val (show q - 16 ≤ 68 by omega) (by norm_num)
    · norm_num
  have h3 : (if q ≥ 21 then ((3 * 64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 else 0) ≤ 1 / 2 := by
    split_ifs with hq21
    · exact mul_exactFallPow_le_of_q_le_val (show q - 21 ≤ 63 by omega) (by norm_num)
    · norm_num
  have h4 : (if q ≥ 6 then ((72 : Nat) : ℚ) * exactFallPow (q - 6) 7 9 else 0) ≤ 1 / 16 := by
    split_ifs with hq6
    · exact mul_exactFallPow_le_of_q_le_val (show q - 6 ≤ 78 by omega) (by norm_num)
    · norm_num
  have h5 : (if q ≥ 12 then ((8 : Nat) : ℚ) * exactFallPow (q - 12) 6 9 else 0) ≤ 1 / 16 := by
    split_ifs with hq12
    · exact mul_exactFallPow_le_of_q_le_val (show q - 12 ≤ 72 by omega) (by norm_num)
    · norm_num
  have e3 : (if q ≥ 21 then qMulNat (3 * 64 * 56) (exactFallPow (q - 21) 5 9) else 0) =
      (if q ≥ 21 then ((3 * 64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 else 0) := by
    split_ifs with hq21
    · exact qMulNat_eq_mul_of_le_one (mul_exactFallPow_le_of_q_le_val (show q - 21 ≤ 63 by omega) (by norm_num))
    · rfl
  have e4 : (if q ≥ 6 then qMulNat 72 (exactFallPow (q - 6) 7 9) else 0) =
      (if q ≥ 6 then ((72 : Nat) : ℚ) * exactFallPow (q - 6) 7 9 else 0) := by
    split_ifs with hq6
    · exact qMulNat_eq_mul_of_le_one (mul_exactFallPow_le_of_q_le_val (show q - 6 ≤ 78 by omega) (by norm_num))
    · rfl
  have e5 : (if q ≥ 12 then qMulNat 8 (exactFallPow (q - 12) 6 9) else 0) =
      (if q ≥ 12 then ((8 : Nat) : ℚ) * exactFallPow (q - 12) 6 9 else 0) := by
    split_ifs with hq12
    · exact qMulNat_eq_mul_of_le_one (mul_exactFallPow_le_of_q_le_val (show q - 12 ≤ 72 by omega) (by norm_num))
    · rfl
  rw [e3, e4, e5]
  have qa1 := qAdd_eq_add_of_le_one ((add_le_add (add_le_add h1 h2) h3).trans (by norm_num))
  have qa2 := qAdd_eq_add_of_le_one ((add_le_add h4 h5).trans (by norm_num))
  rw [qa1, qa2]
  exact qAdd_eq_add_of_le_one ((add_le_add (add_le_add (add_le_add h1 h2) h3) (add_le_add h4 h5)).trans (by norm_num))

theorem fExtB_q_eq {q : Nat} (hq : q ≤ 84) :
    fExtB_q q =
      ((15 * 64 : Nat) : ℚ) * exactFallPow q 8 9 +
      (if q ≥ 21 then ((64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 else 0) +
      ((if q ≥ 14 then ((64 * 28 : Nat) : ℚ) * exactFallPow (q - 14) 6 9 else 0) +
       ((if q ≥ 6 then ((72 : Nat) : ℚ) * exactFallPow (q - 6) 7 9 else 0) +
        (if q ≥ 12 then ((8 : Nat) : ℚ) * exactFallPow (q - 12) 6 9 else 0))) := by
  unfold fExtB_q
  have h1 : ((15 * 64 : Nat) : ℚ) * exactFallPow q 8 9 ≤ 1 / 16 :=
    mul_exactFallPow_le_of_q_le_val hq (by norm_num)
  have h2 : (if q ≥ 21 then ((64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 else 0) ≤ 1 / 4 := by
    split_ifs with hq21
    · exact mul_exactFallPow_le_of_q_le_val (show q - 21 ≤ 63 by omega) (by norm_num)
    · norm_num
  have h3 : (if q ≥ 14 then ((64 * 28 : Nat) : ℚ) * exactFallPow (q - 14) 6 9 else 0) ≤ 1 / 16 := by
    split_ifs with hq14
    · exact mul_exactFallPow_le_of_q_le_val (show q - 14 ≤ 70 by omega) (by norm_num)
    · norm_num
  have h4 : (if q ≥ 6 then ((72 : Nat) : ℚ) * exactFallPow (q - 6) 7 9 else 0) ≤ 1 / 16 := by
    split_ifs with hq6
    · exact mul_exactFallPow_le_of_q_le_val (show q - 6 ≤ 78 by omega) (by norm_num)
    · norm_num
  have h5 : (if q ≥ 12 then ((8 : Nat) : ℚ) * exactFallPow (q - 12) 6 9 else 0) ≤ 1 / 16 := by
    split_ifs with hq12
    · exact mul_exactFallPow_le_of_q_le_val (show q - 12 ≤ 72 by omega) (by norm_num)
    · norm_num
  have e1 := qMulNat_eq_mul_of_le_one (h1.trans (by norm_num))
  have e2 : (if q ≥ 21 then qMulNat (64 * 56) (exactFallPow (q - 21) 5 9) else 0) =
      (if q ≥ 21 then ((64 * 56 : Nat) : ℚ) * exactFallPow (q - 21) 5 9 else 0) := by
    split_ifs with hq21
    · exact qMulNat_eq_mul_of_le_one (mul_exactFallPow_le_of_q_le_val (show q - 21 ≤ 63 by omega) (by norm_num))
    · rfl
  have e3 : (if q ≥ 14 then qMulNat (64 * 28) (exactFallPow (q - 14) 6 9) else 0) =
      (if q ≥ 14 then ((64 * 28 : Nat) : ℚ) * exactFallPow (q - 14) 6 9 else 0) := by
    split_ifs with hq14
    · exact qMulNat_eq_mul_of_le_one (mul_exactFallPow_le_of_q_le_val (show q - 14 ≤ 70 by omega) (by norm_num))
    · rfl
  have e4 : (if q ≥ 6 then qMulNat 72 (exactFallPow (q - 6) 7 9) else 0) =
      (if q ≥ 6 then ((72 : Nat) : ℚ) * exactFallPow (q - 6) 7 9 else 0) := by
    split_ifs with hq6
    · exact qMulNat_eq_mul_of_le_one (mul_exactFallPow_le_of_q_le_val (show q - 6 ≤ 78 by omega) (by norm_num))
    · rfl
  have e5 : (if q ≥ 12 then qMulNat 8 (exactFallPow (q - 12) 6 9) else 0) =
      (if q ≥ 12 then ((8 : Nat) : ℚ) * exactFallPow (q - 12) 6 9 else 0) := by
    split_ifs with hq12
    · exact qMulNat_eq_mul_of_le_one (mul_exactFallPow_le_of_q_le_val (show q - 12 ≤ 72 by omega) (by norm_num))
    · rfl
  rw [e1, e2, e3, e4, e5]
  have qa1 := qAdd_eq_add_of_le_one ((add_le_add h1 h2).trans (by norm_num))
  have qa45 := qAdd_eq_add_of_le_one ((add_le_add h4 h5).trans (by norm_num))
  have qa345 := qAdd_eq_add_of_le_one ((add_le_add h3 (add_le_add h4 h5)).trans (by norm_num))
  rw [qa1, qa45, qa345]
  exact qAdd_eq_add_of_le_one ((add_le_add (add_le_add h1 h2) (add_le_add h3 (add_le_add h4 h5))).trans (by norm_num))

/-! ### 2. `WeightedExtra` List Union Bounds & `flatMap` Weight Bound -/

structure WeightedExtra (q : Nat) where
  m : Nat
  bs : BarSpec q m
  E : Finset (Fin 17 × Fin q)
  vals : E → Fin 8
  hE_disj : Disjoint E (Finset.univ.biUnion fun a : Fin m => hit3Bar (bs.r a) (bs.hr a) (bs.wi a))

def WeightedExtra.wt {q : Nat} (w : WeightedExtra q) : ℚ :=
  ((512 : ℚ) ^ w.m)⁻¹ * ((8 : ℚ) ^ w.E.card)⁻¹

theorem WeightedExtra.wt_nonneg {q : Nat} (w : WeightedExtra q) : 0 ≤ w.wt := by
  unfold WeightedExtra.wt; positivity

def WeightedExtra.hit {q : Nat} (w : WeightedExtra q) (g : Fin 17 × Fin q → Fin 8) : Prop :=
  w.bs.hit g ∧ ∀ c : w.E, g c.1 = w.vals c

open Classical in
theorem avgPi_exists_we_le {q : Nat} (L : List (WeightedExtra q)) :
    avgPi (Fin 17 × Fin q) (Fin 8) (fun g => if ∃ w ∈ L, w.hit g then (1 : ℚ) else 0) ≤
      (L.map WeightedExtra.wt).sum := by
  have hpt : ∀ g : Fin 17 × Fin q → Fin 8,
      (if ∃ w ∈ L, w.hit g then (1 : ℚ) else 0) ≤ (L.map fun w => if w.hit g then (1 : ℚ) else 0).sum := by
    intro g
    induction L with
    | nil => simp
    | cons w tl ih =>
      simp only [List.mem_cons, exists_eq_or_imp, List.map_cons, List.sum_cons]
      have hnn : 0 ≤ (tl.map fun w' => if w'.hit g then (1 : ℚ) else 0).sum :=
        List.sum_nonneg fun x hx => by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx; split_ifs <;> norm_num
      split_ifs with h1 h2
      · linarith
      · rcases h1 with h1 | h1
        · exact absurd h1 h2
        · simpa [h1] using ih
      · linarith
      · linarith
  have havg_list : ∀ (xs : List (WeightedExtra q)),
      avgPi (Fin 17 × Fin q) (Fin 8) (fun g => (xs.map fun w => if w.hit g then (1 : ℚ) else 0).sum) =
      (xs.map WeightedExtra.wt).sum := by
    intro xs; induction xs with
    | nil => simp [avgPi]
    | cons w tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 : (fun g => if w.hit g then (1 : ℚ) else 0) = (fun g => if w.bs.hit g ∧ ∀ c : w.E, g c.1 = w.vals c then 1 else 0) := funext fun g => if_congr Iff.rfl rfl rfl
      rw [avgPi_add, h1, avgPi_barSpec_extra_hit w.bs w.E w.vals w.hE_disj, ih]; rfl
  exact (avgPi_mono hpt).trans_eq (havg_list L)

open Classical in
theorem avg_body_exists_we_segs_le {q : Nat} (L : List (WeightedExtra q))
    (nt : WeightedExtra q → Nat) (hnt : ∀ w ∈ L, nt w ≤ 15)
    (htop_bars : ∀ w ∈ L, nt w ≠ 0 → ∀ a : Fin w.m, nt w + 2 ≤ (w.bs.r a).val)
    (hE_top : ∀ w ∈ L, nt w ≠ 0 → ∀ c ∈ w.E, nt w + 1 ≤ c.1.val)
    (segs : WeightedExtra q → List GridSeg)
    (htop_segs : ∀ w ∈ L, nt w ≠ 0 → ∀ seg ∈ segs w, nt w + 3 ≤ seg.s0)
    (hseg_disj : ∀ w ∈ L, (segs w).Pairwise fun s1 s2 => s1.s0 + s1.kMid + 3 ≤ s2.s0)
    (hseg_leaf : ∀ w ∈ L, ∀ seg ∈ segs w, seg.hasLeaf = true → ∀ seg' ∈ segs w, seg' ≠ seg → seg'.hasLeaf = false)
    (hseg_ok : ∀ w ∈ L, ∀ seg ∈ segs w, seg.okForBars w.bs.r w.bs.blk)
    (hE_segs : ∀ w ∈ L, ∀ seg ∈ segs w, ∀ c ∈ w.E, c ∉ seg.cells q)
    (W : ℚ) (hW : ∀ w ∈ L, exactTop1D q (nt w) * ((segs w).map (GridSeg.bound q)).prod ≤ W) :
    avgPi (Fin 17) (Fin 8) (fun td =>
      avgPi Unit (Fin 4) (fun tx =>
        avgPi (Fin 16) (Fin 40) (fun tmr =>
          avgPi Unit (Fin 60) (fun ttr =>
            avgPi (Fin 17 × Fin q) (Fin 8) (fun g =>
              avgPi (Fin q) (Fin 4) (fun px =>
                avgPi (Fin 16) (Fin q → Fin 40) (fun pmr =>
                  avgPi (Fin q) (Fin 60) (fun ptr =>
                    if ∃ w, ∃ hw : w ∈ L, w.hit g ∧
                       topSliceOk (nt w) (hnt w hw)
                         (fun j => td ⟨j.val, by have := hnt w hw; omega⟩)
                         (fun j => tmr ⟨j.val, by have := hnt w hw; omega⟩)
                         (fun j i => g (⟨j.val, by have := hnt w hw; omega⟩, i))
                         (fun j => pmr ⟨j.val, by have := hnt w hw; omega⟩) ∧
                       (∀ seg ∈ segs w, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
                    then (1 : ℚ) else 0)))))))) ≤
    (L.map WeightedExtra.wt).sum * W := by
  let indW : WeightedExtra q → (Fin 17 → Fin 8) → (Unit → Fin 4) → (Fin 16 → Fin 40) → (Unit → Fin 60) →
      (Fin 17 × Fin q → Fin 8) → (Fin q → Fin 4) → (Fin 16 → Fin q → Fin 40) → (Fin q → Fin 60) → ℚ :=
    fun w td tx tmr ttr g px pmr ptr =>
      if h : nt w ≤ 15 then
        if w.hit g ∧
           topSliceOk (nt w) h
             (fun j => td ⟨j.val, by omega⟩) (fun j => tmr ⟨j.val, by omega⟩)
             (fun j i => g (⟨j.val, by omega⟩, i)) (fun j => pmr ⟨j.val, by omega⟩) ∧
           (∀ seg ∈ segs w, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
        then (1 : ℚ) else 0
      else 0
  have hpt : ∀ td tx tmr ttr g px pmr ptr,
      (if ∃ w, ∃ hw : w ∈ L, w.hit g ∧
         topSliceOk (nt w) (hnt w hw)
           (fun j => td ⟨j.val, by have := hnt w hw; omega⟩)
           (fun j => tmr ⟨j.val, by have := hnt w hw; omega⟩)
           (fun j i => g (⟨j.val, by have := hnt w hw; omega⟩, i))
           (fun j => pmr ⟨j.val, by have := hnt w hw; omega⟩) ∧
         (∀ seg ∈ segs w, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
       then (1 : ℚ) else 0) ≤
      (L.map fun w => indW w td tx tmr ttr g px pmr ptr).sum := by
    intro td tx tmr ttr g px pmr ptr
    split_ifs with hex
    · obtain ⟨w, hwL, hwh, hwt, hws⟩ := hex
      have h1 : indW w td tx tmr ttr g px pmr ptr = 1 := by
        dsimp [indW]; rw [dif_pos (hnt w hwL), if_pos ⟨hwh, hwt, hws⟩]
      rw [← h1]
      exact List.single_le_sum (fun x hx => by
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; dsimp only [indW]; split_ifs <;> norm_num)
        _ (List.mem_map.mpr ⟨w, hwL, rfl⟩)
    · exact List.sum_nonneg fun x hx => by
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; dsimp [indW]; split_ifs <;> norm_num
  have hsum_avg : ∀ (xs : List (WeightedExtra q)),
      (∀ w ∈ xs, w ∈ L) →
      avgPi (Fin 17) (Fin 8) (fun td =>
        avgPi Unit (Fin 4) (fun tx =>
          avgPi (Fin 16) (Fin 40) (fun tmr =>
            avgPi Unit (Fin 60) (fun ttr =>
              avgPi (Fin 17 × Fin q) (Fin 8) (fun g =>
                avgPi (Fin q) (Fin 4) (fun px =>
                  avgPi (Fin 16) (Fin q → Fin 40) (fun pmr =>
                    avgPi (Fin q) (Fin 60) (fun ptr =>
                      (xs.map fun w => indW w td tx tmr ttr g px pmr ptr).sum)))))))) ≤
      (xs.map WeightedExtra.wt).sum * W := by
    intro xs hsub
    induction xs with
    | nil => simp [avgPi]
    | cons w tl ih =>
      have hwL : w ∈ L := hsub w (List.mem_cons_self ..)
      have htl : ∀ u ∈ tl, u ∈ L := fun u hu => hsub u (List.mem_cons_of_mem _ hu)
      simp only [List.map_cons, List.sum_cons, add_mul]
      simp_rw [avgPi_add]
      refine add_le_add ?_ (ih htl)
      have hone := avg_body_bars_extra_segs_le w.bs w.E w.vals w.hE_disj (nt w) (hnt w hwL)
        (htop_bars w hwL) (hE_top w hwL) (segs w) (htop_segs w hwL) (hseg_disj w hwL)
        (hseg_leaf w hwL) (hseg_ok w hwL) (hE_segs w hwL)
      have hsimp : ∀ td tx tmr ttr g px pmr ptr, indW w td tx tmr ttr g px pmr ptr =
          if w.bs.hit g ∧ (∀ c : w.E, g c.1 = w.vals c) ∧
             topSliceOk (nt w) (hnt w hwL)
               (fun j => td ⟨j.val, by have := hnt w hwL; omega⟩)
               (fun j => tmr ⟨j.val, by have := hnt w hwL; omega⟩)
               (fun j i => g (⟨j.val, by have := hnt w hwL; omega⟩, i))
               (fun j => pmr ⟨j.val, by have := hnt w hwL; omega⟩) ∧
             (∀ seg ∈ segs w, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
          then (1 : ℚ) else 0 := fun td tx tmr ttr g px pmr ptr => by
        dsimp only [indW]; rw [dif_pos (hnt w hwL)]; exact if_congr (by simp only [WeightedExtra.hit, and_assoc]) rfl rfl
      refine (avgPi_mono fun td => avgPi_mono fun tx => avgPi_mono fun tmr => avgPi_mono fun ttr =>
        avgPi_mono fun g => avgPi_mono fun px => avgPi_mono fun pmr => avgPi_mono fun ptr =>
          le_of_eq (hsimp td tx tmr ttr g px pmr ptr)).trans (hone.trans ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hW w hwL) w.wt_nonneg
  exact (avgPi_mono fun td => avgPi_mono fun tx => avgPi_mono fun tmr => avgPi_mono fun ttr =>
    avgPi_mono fun g => avgPi_mono fun px => avgPi_mono fun pmr => avgPi_mono fun ptr =>
      hpt td tx tmr ttr g px pmr ptr).trans (hsum_avg L fun _ h => h)

theorem sr2_sum_list_wt_bind {α β : Type*} (L : List α) (f : α → List β)
    (wtA : α → ℚ) (wtB : β → ℚ) (factor : ℚ)
    (hstep : ∀ a ∈ L, ((f a).map wtB).sum ≤ wtA a * factor) :
    ((L.flatMap f).map wtB).sum ≤ (L.map wtA).sum * factor := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, add_mul]
    exact add_le_add (hstep a (List.mem_cons_self ..)) (ih fun x hx => hstep x (List.mem_cons_of_mem _ hx))

/-! ### 3. Deterministic Collision Finsets `starHitsLeaf` (`≤ 2`) and `topHitsLeaf` (`≤ 1`) -/

def SR2Base.starHitsLeaf {q : Nat} (b : SR2Base q) (d : Fin 8) : Finset (Fin q) :=
  (Finset.univ.filter fun a : Fin b.mTot => b.bs.r a = b.rStar ∧ b.bs.lf a = d).image b.bs.wi

theorem SR2Base.starHitsLeaf_sub {q : Nat} (b : SR2Base q) (d : Fin 8) :
    b.starHitsLeaf d ⊆ b.Wstar := by
  intro i hi
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
  exact b.hWstar_bars a (Finset.mem_filter.mp ha).2.1

theorem SR2Base.card_starHitsLeaf_le_two {q : Nat} (b : SR2Base q) (d : Fin 8) :
    (b.starHitsLeaf d).card ≤ 2 := by
  classical
  set S := Finset.univ.filter fun a : Fin b.mTot => b.bs.r a = b.rStar ∧ b.bs.lf a = d
  calc (b.starHitsLeaf d).card ≤ S.card := Finset.card_image_le
    _ = (S.image b.bs.blk).card := by
        symm; refine Finset.card_image_of_injOn fun a1 ha1 a2 ha2 heq => ?_
        have h1 := (Finset.mem_filter.mp ha1).2
        have h2 := (Finset.mem_filter.mp ha2).2
        exact b.bs.hleaf_inj a1 a2 (h1.1.trans h2.1.symm) heq (h1.2.trans h2.2.symm)
    _ ≤ b.bStar.card := Finset.card_le_card fun blk hblk => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hblk
        have hr := (Finset.mem_filter.mp ha).2.1
        rcases b.hrow_mem a with ⟨_, hmem⟩ | ⟨_, hgt, _⟩
        · exact hmem
        · rw [hr] at hgt; omega
    _ = 2 := b.hbStar

theorem SR2Base.mem_starHitsLeaf_of_hit {q : Nat} (b : SR2Base q) (g : Fin 17 × Fin q → Fin 8)
    (hsurj : ∀ i ∈ b.Wstar, ∃ a : Fin b.mTot, b.bs.r a = b.rStar ∧ b.bs.wi a = i)
    (hhit : b.bs.hit g) {i : Fin q} {d : Fin 8} (hi : i ∈ b.Wstar)
    (hd : g (⟨b.rStar.val + 1, by have := b.rStar.isLt; unfold R_MID at *; omega⟩, i) = d) :
    i ∈ b.starHitsLeaf d := by
  obtain ⟨a, hra, hwa⟩ := hsurj i hi
  refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hra, ?_⟩, hwa⟩
  have ha := hhit a
  unfold Hit3Grid at ha
  have hlf := ha.2.2
  have h1 : (⟨(b.bs.r a).val + 1, by have := (b.bs.r a).isLt; unfold R_MID at *; omega⟩ : Fin 17) =
      ⟨b.rStar.val + 1, by have := b.rStar.isLt; unfold R_MID at *; omega⟩ := Fin.ext (by simp [hra])
  rw [h1, hwa] at hlf
  exact hlf.symm.trans hd

def SR2Base.topHitsLeaf {q : Nat} (b : SR2Base q) (d : Fin 8) : Finset (Fin q) :=
  (Finset.univ.filter fun a : Fin b.mTot => (b.bs.r a).val = b.rStar.val + 1 ∧ b.bs.lf a = d).image b.bs.wi

theorem SR2Base.topHitsLeaf_sub {q : Nat} (b : SR2Base q) (d : Fin 8) :
    b.topHitsLeaf d ⊆ b.Wtop := by
  intro i hi
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
  exact b.hWtop_bars a (Finset.mem_filter.mp ha).2.1

theorem SR2Base.card_topHitsLeaf_le_one {q : Nat} (b : SR2Base q) (d : Fin 8) :
    (b.topHitsLeaf d).card ≤ 1 := by
  classical
  set S := Finset.univ.filter fun a : Fin b.mTot => (b.bs.r a).val = b.rStar.val + 1 ∧ b.bs.lf a = d
  calc (b.topHitsLeaf d).card ≤ S.card := Finset.card_image_le
    _ = (S.image b.bs.blk).card := by
        symm; refine Finset.card_image_of_injOn fun a1 ha1 a2 ha2 heq => ?_
        have h1 := (Finset.mem_filter.mp ha1).2
        have h2 := (Finset.mem_filter.mp ha2).2
        exact b.bs.hleaf_inj a1 a2 (Fin.ext (h1.1.trans h2.1.symm)) heq (h1.2.trans h2.2.symm)
    _ ≤ ({b.cTop} : Finset (Fin 64)).card := Finset.card_le_card fun blk hblk => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hblk
        have hr := (Finset.mem_filter.mp ha).2.1
        rcases b.hrow_mem a with ⟨heq, _⟩ | ⟨_, _, hc⟩
        · rw [heq] at hr; omega
        · exact Finset.mem_singleton.mpr hc
    _ = 1 := Finset.card_singleton _

/-! ### 4. Universal `GridSeg.okForBars` Helper & 1/2/3-Row Segment Packings -/

/-- For any `GridSeg` with `isoBlk = none`, `okForBars` follows automatically from a row-block upper bound
    where every bar row is outside `[seg.s0, seg.s0 + seg.kMid + 1]`, each row has `≤ n2B` blocks, and
    the total number of distinct `(row, blk)` pairs across all bars is `≤ mB` and `≤ n1B`. -/
theorem GridSeg.okForBars_of_total_blocks {m : Nat} (seg : GridSeg) (hiso : seg.isoBlk = none)
    (r : Fin m → Fin R_MID) (hr : ∀ a, 1 ≤ (r a).val) (blk : Fin m → Fin 64)
    (hrow_out : ∀ a : Fin m, (r a).val ≤ seg.s0 - 1 ∨ seg.s0 + seg.kMid + 2 ≤ (r a).val)
    (hper_row : ∀ t : Nat, (barBlocksAt r blk t).card ≤ seg.n2B)
    (htot : (Finset.univ.image fun a : Fin m => ((r a).val, blk a)).card ≤ min seg.mB seg.n1B) :
    seg.okForBars r blk := by
  classical
  refine ⟨hrow_out, ?_⟩
  rw [hiso]
  set P := Finset.univ.image fun a : Fin m => ((r a).val, blk a)
  have hsub_sum : ∀ (t1 t2 t3 : Nat), t1 ≠ t2 → t1 ≠ t3 → t2 ≠ t3 →
      (barBlocksAt r blk t1).card + (barBlocksAt r blk t2).card + (barBlocksAt r blk t3).card ≤ P.card := by
    intro t1 t2 t3 h12 h13 h23
    let emb : Nat → Fin 64 ↪ Nat × Fin 64 := fun t => ⟨fun b => (t, b), fun _ _ h => (Prod.mk.inj h).2⟩
    let S1 := (barBlocksAt r blk t1).map (emb t1)
    let S2 := (barBlocksAt r blk t2).map (emb t2)
    let S3 := (barBlocksAt r blk t3).map (emb t3)
    have hdisj12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun x h1 h2 => by
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_map.mp h2
      exact h12 (Prod.mk.inj heq).1.symm
    have hdisj13 : Disjoint S1 S3 := Finset.disjoint_left.mpr fun x h1 h3 => by
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_map.mp h3
      exact h13 (Prod.mk.inj heq).1.symm
    have hdisj23 : Disjoint S2 S3 := Finset.disjoint_left.mpr fun x h2 h3 => by
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h2
      obtain ⟨_, _, heq⟩ := Finset.mem_map.mp h3
      exact h23 (Prod.mk.inj heq).1.symm
    have hsub : S1 ∪ S2 ∪ S3 ⊆ P := by
      intro x hx
      rcases Finset.mem_union.mp hx with h12' | h3'
      · rcases Finset.mem_union.mp h12' with h1' | h2'
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp h1'
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
          exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, Prod.ext (Finset.mem_filter.mp ha).2 rfl⟩
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp h2'
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
          exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, Prod.ext (Finset.mem_filter.mp ha).2 rfl⟩
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp h3'
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, Prod.ext (Finset.mem_filter.mp ha).2 rfl⟩
    calc (barBlocksAt r blk t1).card + (barBlocksAt r blk t2).card + (barBlocksAt r blk t3).card
        = S1.card + S2.card + S3.card := by simp [S1, S2, S3]
      _ = (S1 ∪ S2 ∪ S3).card := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
              Finset.card_union_of_disjoint hdisj12]
      _ ≤ P.card := Finset.card_le_card hsub
  have hs2 := seg.hs2
  by_cases hs3 : 3 ≤ seg.s0
  · have h3sum := hsub_sum (seg.s0 - 1) (seg.s0 - 2) (seg.s0 - 3) (by omega) (by omega) (by omega)
    exact ⟨h3sum.trans (htot.trans (Nat.min_le_left _ _)),
           (Nat.le_add_right _ _).trans (h3sum.trans (htot.trans (Nat.min_le_right _ _))),
           hper_row (seg.s0 - 1)⟩
  · have hs0_eq : seg.s0 = 2 := by omega
    have hemp0 : barBlocksAt r blk 0 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro b hb
      obtain ⟨a, ha, _⟩ := Finset.mem_image.mp hb
      have h0 := (Finset.mem_filter.mp ha).2
      have h1 := hr a
      omega
    have h1_le : (barBlocksAt r blk 1).card ≤ P.card := by
      let emb : Fin 64 ↪ Nat × Fin 64 := ⟨fun b => (1, b), fun _ _ h => (Prod.mk.inj h).2⟩
      calc (barBlocksAt r blk 1).card = ((barBlocksAt r blk 1).map emb).card := (Finset.card_map emb).symm
        _ ≤ P.card := Finset.card_le_card fun x hx => by
            obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hx
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
            exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, Prod.ext (Finset.mem_filter.mp ha).2 rfl⟩
    rw [hs0_eq]
    simp only [show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl,
      hemp0, Finset.card_empty, add_zero]
    exact ⟨h1_le.trans (htot.trans (Nat.min_le_left _ _)),
           h1_le.trans (htot.trans (Nat.min_le_right _ _)),
           hper_row 1⟩

/-! ### 5. 1-Row, 2-Row, 3-Row, and `B0` Segment Packings -/

/-- Helper for 3-level nested `foldl max` (`wcSrA2a`). -/
theorem le_foldl_max_q_3 (n : Nat) (f : Nat → Nat → Nat → ℚ) (init : ℚ)
    {a b c : Nat} (ha : a < n) (hb : b < n - a) (hc : c < n - a - b) :
    f a b c ≤ (List.range n).foldl (fun acc x =>
      (List.range (n - x)).foldl (fun acc2 y =>
        (List.range (n - x - y)).foldl (fun acc3 z => max acc3 (f x y z)) acc2) acc) init := by
  have hstep : ∀ (N : Nat) (F : ℚ → Nat → ℚ) (init' : ℚ),
      (∀ acc i, acc ≤ F acc i) →
      ∀ i0 < N, ∀ v, v ≤ F ((List.range i0).foldl F init') i0 →
        v ≤ (List.range N).foldl F init' := by
    intro N F init' hinc i0 hi0 v hv
    induction N with
    | zero => omega
    | succ N' ihN =>
      rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi0) with hlt | rfl
      · exact (ihN hlt).trans (hinc _ _)
      · exact hv
  exact hstep n _ init (fun acc x => le_foldl_max_q_init2 (n - x) (fun y z => f x y z) acc) a ha (f a b c)
    (le_foldl_max_q_2 (n - a) (fun y z => f a y z) _ hb hc)

/-- 1-row packing for `wcSrA0` (`r0 ∈ 1..15`, `botB2`). -/
def sr2Pack1 (r0 : Fin R_MID) : Nat × List GridSeg :=
  let nt := if r0.val ≥ 3 then r0.val - 2 else 0
  let s0 := nt + 3
  (nt, [⟨s0, 16 - s0, true, by dsimp [s0, nt]; split_ifs <;> omega, by have := r0.isLt; unfold R_MID at *; dsimp [s0, nt]; split_ifs <;> omega, 2, 2, 2, none⟩])

theorem sr2Pack1_bound (q : Nat) (r0 : Fin R_MID) (hr0 : 1 ≤ r0.val) :
    exactTop1D q (sr2Pack1 r0).1 * ((sr2Pack1 r0).2.map (GridSeg.bound q)).prod ≤ wcSrA0_q q := by
  have hlt : r0.val < 16 := r0.isLt
  dsimp only [sr2Pack1, wcSrA0_q]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, GridSeg.bound]
  set nt := if r0.val ≥ 3 then r0.val - 2 else 0
  have hnt : nt < 14 := by dsimp [nt]; split_ifs <;> omega
  have hnb : 16 - (nt + 3) = 13 - nt := by omega
  rw [hnb]
  exact le_foldl_max_q_elem 14 (fun a => exactTop1D q a * exactSeg1D q (13 - a) true 2 2 2) 0 hnt

/-- `B0` packing for `wcSrB0` (`rStar, rStar + 1`, `botB3`). -/
def sr2PackB0 (rStar : Fin R_MID) : Nat × List GridSeg :=
  let nt := if rStar.val ≥ 3 then min 12 (rStar.val - 2) else 0
  let s0 := nt + 4
  (nt, [⟨s0, 16 - s0, true, by dsimp [s0, nt]; split_ifs <;> omega, by dsimp [s0, nt]; split_ifs <;> omega, 3, 3, 3, none⟩])

theorem sr2PackB0_bound (q : Nat) (rStar : Fin R_MID) (hrS : 1 ≤ rStar.val) (hr1 : rStar.val + 1 < R_MID) :
    exactTop1D q (sr2PackB0 rStar).1 * ((sr2PackB0 rStar).2.map (GridSeg.bound q)).prod ≤ wcSrB0_q q := by
  dsimp only [sr2PackB0, wcSrB0_q]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, GridSeg.bound]
  set nt := if rStar.val ≥ 3 then min 12 (rStar.val - 2) else 0
  have hnt : nt < 13 := by dsimp [nt]; split_ifs <;> omega
  have hnb : 16 - (nt + 4) = 12 - nt := by omega
  rw [hnb]
  exact le_foldl_max_q_elem 13 (fun a => exactTop1D q a * exactSeg1D q (12 - a) true 3 3 3) 0 hnt

/-- 2-row packing for `wcSrA1` (`a0 < a1` in `1..15`, `midB4` + `botB4`). -/
def sr2Pack2 (a0 a1 : Nat) : Nat × List GridSeg :=
  if hgap : a0 + 3 ≤ a1 ∧ a1 ≤ 15 then
    let nt := if a0 ≥ 3 then a0 - 2 else 0
    let s0_1 := a0 + 1
    let k1 := if a0 = 1 ∧ a1 ≥ 5 then a1 - 5 else a1 - a0 - 3
    let s0_2 := if a0 = 1 ∧ a1 = 4 then 6 else a1 + 1
    let k2 := 16 - s0_2
    if hs : 2 ≤ s0_1 ∧ s0_1 + k1 ≤ 16 ∧ 2 ≤ s0_2 ∧ s0_2 + k2 ≤ 16 then
      (nt, [⟨s0_1, k1, false, hs.1, hs.2.1, 4, 4, 2, none⟩,
            ⟨s0_2, k2, true, hs.2.2.1, hs.2.2.2, 4, 4, 2, none⟩])
    else (0, [])
  else
    let nt := if a0 ≥ 3 then min 11 (a0 - 2) else 0
    let s0 := nt + 5
    (nt, [⟨s0, 16 - s0, true, by dsimp [s0, nt]; split_ifs <;> omega, by dsimp [s0, nt]; split_ifs <;> omega, 4, 4, 2, none⟩])

theorem sr2Pack2_bound (q : Nat) {a0 a1 : Nat} (ha0 : 1 ≤ a0) (h01 : a0 < a1) (ha1 : a1 ≤ 15) :
    exactTop1D q (sr2Pack2 a0 a1).1 * ((sr2Pack2 a0 a1).2.map (GridSeg.bound q)).prod ≤ wcSrA1_q q := by
  unfold sr2Pack2 wcSrA1_q
  by_cases hgap : a0 + 3 ≤ a1 ∧ a1 ≤ 15
  · have hs : 2 ≤ a0 + 1 ∧ a0 + 1 + (if a0 = 1 ∧ a1 ≥ 5 then a1 - 5 else a1 - a0 - 3) ≤ 16 ∧
        2 ≤ (if a0 = 1 ∧ a1 = 4 then 6 else a1 + 1) ∧
        (if a0 = 1 ∧ a1 = 4 then 6 else a1 + 1) + (16 - (if a0 = 1 ∧ a1 = 4 then 6 else a1 + 1)) ≤ 16 := by
      split_ifs <;> omega
    dsimp only; rw [dif_pos hgap, dif_pos hs]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, GridSeg.bound]
    set nt := if a0 ≥ 3 then a0 - 2 else 0
    set k1 := if a0 = 1 ∧ a1 ≥ 5 then a1 - 5 else a1 - a0 - 3
    set s0_2 := if a0 = 1 ∧ a1 = 4 then 6 else a1 + 1
    have hnt : nt < 11 := by dsimp [nt]; split_ifs <;> omega
    have hk1 : k1 < 11 - nt := by dsimp [nt, k1]; split_ifs <;> omega
    have hk2 : 16 - s0_2 = 10 - nt - k1 := by dsimp [nt, k1, s0_2]; split_ifs <;> omega
    rw [← mul_assoc, hk2]
    exact (le_foldl_max_q_2 11 _ 0 hnt hk1).trans (le_foldl_max_q_init 12 _ _)
  · simp only [hgap, ↓reduceDIte, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, GridSeg.bound]
    set nt := if a0 ≥ 3 then min 11 (a0 - 2) else 0
    have hnt : nt < 12 := by dsimp [nt]; split_ifs <;> omega
    have hk : 16 - (nt + 5) = 11 - nt := by omega
    rw [hk]
    exact le_foldl_max_q_elem 12 _ _ hnt

/-- 3-row packing for `wcSrA2` (`a0 < a1 < a2` in `1..15`, `0..2` `midB4` + `botB4`). -/
def sr2Pack3 (a0 a1 a2 : Nat) : Nat × List GridSeg :=
  if hboth : a0 + 3 ≤ a1 ∧ a1 + 3 ≤ a2 ∧ a2 ≤ 15 then
    let nt := if a0 ≥ 3 then a0 - 2 else 0
    let s1 := a0 + 1
    let k1 := if a0 = 1 ∧ a1 ≥ 5 then a1 - 5 else a1 - a0 - 3
    let s2 := a1 + 1
    let k2 := if a0 = 1 ∧ a1 = 4 ∧ a2 ≥ 8 then a2 - 8 else a2 - a1 - 3
    let s3 := if a0 = 1 ∧ a1 = 4 ∧ a2 = 7 then 9 else a2 + 1
    let k3 := 16 - s3
    if hs : 2 ≤ s1 ∧ s1 + k1 ≤ 16 ∧ 2 ≤ s2 ∧ s2 + k2 ≤ 16 ∧ 2 ≤ s3 ∧ s3 + k3 ≤ 16 then
      (nt, [⟨s1, k1, false, hs.1, hs.2.1, 4, 4, 2, none⟩,
            ⟨s2, k2, false, hs.2.2.1, hs.2.2.2.1, 4, 4, 2, none⟩,
            ⟨s3, k3, true, hs.2.2.2.2.1, hs.2.2.2.2.2, 4, 4, 2, none⟩])
    else (0, [])
  else if hg1 : a0 + 3 ≤ a1 ∧ a2 ≤ 15 then
    -- Gap between `a0` and `a1`; cluster `{a1, a2}` (`a2 ≤ a1 + 2`)!
    let nt := if a0 ≥ 3 then min 8 (a0 - 2) else 0
    let s1 := a0 + 1
    let k1 := if a0 = 1 ∧ a1 ≥ 5 then min 8 (a1 - 5) else min (8 - nt) (a1 - a0 - 3)
    let s2 := nt + k1 + 8
    let k2 := 16 - s2
    if hs : 2 ≤ s1 ∧ s1 + k1 ≤ 16 ∧ 2 ≤ s2 ∧ s2 + k2 ≤ 16 then
      (nt, [⟨s1, k1, false, hs.1, hs.2.1, 4, 4, 2, none⟩,
            ⟨s2, k2, true, hs.2.2.1, hs.2.2.2, 4, 4, 2, none⟩])
    else (0, [])
  else if hg2 : a1 + 3 ≤ a2 ∧ a2 ≤ 15 then
    -- Cluster `{a0, a1}` (`a1 ≤ a0 + 2`); gap between `a1` and `a2`!
    let nt := if a0 ≥ 3 then min 8 (a0 - 2) else 0
    let s1 := a1 + 1
    let k1 := min (8 - nt) (a2 - a1 - 3)
    let s2 := nt + k1 + 8
    let k2 := 16 - s2
    if hs : 2 ≤ s1 ∧ s1 + k1 ≤ 16 ∧ 2 ≤ s2 ∧ s2 + k2 ≤ 16 then
      (nt, [⟨s1, k1, false, hs.1, hs.2.1, 4, 4, 2, none⟩,
            ⟨s2, k2, true, hs.2.2.1, hs.2.2.2, 4, 4, 2, none⟩])
    else (0, [])
  else
    -- Single cluster `{a0, a1, a2}` (`a1 ≤ a0 + 2`, `a2 ≤ a1 + 2`, so `a2 ≤ a0 + 4`)!
    let nt := if a0 ≥ 3 then min 9 (a0 - 2) else 0
    let s0 := nt + 7
    (nt, [⟨s0, 16 - s0, true, by dsimp [s0, nt]; split_ifs <;> omega, by dsimp [s0, nt]; split_ifs <;> omega, 4, 4, 2, none⟩])

theorem sr2Pack3_bound (q : Nat) {a0 a1 a2 : Nat}
    (ha0 : 1 ≤ a0) (h01 : a0 < a1) (h12 : a1 < a2) (ha2 : a2 ≤ 15) :
    exactTop1D q (sr2Pack3 a0 a1 a2).1 * ((sr2Pack3 a0 a1 a2).2.map (GridSeg.bound q)).prod ≤ wcSrA2_q q := by
  unfold sr2Pack3 wcSrA2_q
  by_cases hboth : a0 + 3 ≤ a1 ∧ a1 + 3 ≤ a2 ∧ a2 ≤ 15
  · have hs : 2 ≤ a0 + 1 ∧ a0 + 1 + (if a0 = 1 ∧ a1 ≥ 5 then a1 - 5 else a1 - a0 - 3) ≤ 16 ∧
        2 ≤ a1 + 1 ∧ a1 + 1 + (if a0 = 1 ∧ a1 = 4 ∧ a2 ≥ 8 then a2 - 8 else a2 - a1 - 3) ≤ 16 ∧
        2 ≤ (if a0 = 1 ∧ a1 = 4 ∧ a2 = 7 then 9 else a2 + 1) ∧
        (if a0 = 1 ∧ a1 = 4 ∧ a2 = 7 then 9 else a2 + 1) +
          (16 - (if a0 = 1 ∧ a1 = 4 ∧ a2 = 7 then 9 else a2 + 1)) ≤ 16 := by
      split_ifs <;> omega
    dsimp only; rw [dif_pos hboth, dif_pos hs]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, GridSeg.bound]
    set nt := if a0 ≥ 3 then a0 - 2 else 0
    set k1 := if a0 = 1 ∧ a1 ≥ 5 then a1 - 5 else a1 - a0 - 3
    set k2 := if a0 = 1 ∧ a1 = 4 ∧ a2 ≥ 8 then a2 - 8 else a2 - a1 - 3
    set s3 := if a0 = 1 ∧ a1 = 4 ∧ a2 = 7 then 9 else a2 + 1
    have hnt : nt < 8 := by dsimp [nt]; split_ifs <;> omega
    have hk1 : k1 < 8 - nt := by dsimp [nt, k1]; split_ifs <;> omega
    have hk2 : k2 < 8 - nt - k1 := by dsimp [nt, k1, k2]; split_ifs <;> omega
    have hk3 : 16 - s3 = 7 - nt - k1 - k2 := by dsimp [nt, k1, k2, s3]; split_ifs <;> omega
    rw [← mul_assoc, ← mul_assoc, hk3]
    exact ((le_foldl_max_q_3 8 _ 0 hnt hk1 hk2).trans (le_foldl_max_q_init2 9 _ _)).trans (le_foldl_max_q_init 10 _ _)
  · simp only [hboth, ↓reduceDIte]
    by_cases hg1 : a0 + 3 ≤ a1 ∧ a2 ≤ 15
    · set nt := if a0 ≥ 3 then min 8 (a0 - 2) else 0
      set k1 := if a0 = 1 ∧ a1 ≥ 5 then min 8 (a1 - 5) else min (8 - nt) (a1 - a0 - 3)
      have hs : 2 ≤ a0 + 1 ∧ a0 + 1 + k1 ≤ 16 ∧ 2 ≤ nt + k1 + 8 ∧ nt + k1 + 8 + (16 - (nt + k1 + 8)) ≤ 16 := by
        dsimp [nt, k1]; split_ifs <;> omega
      rw [dif_pos hg1, dif_pos hs]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, GridSeg.bound]
      have hnt : nt < 9 := by dsimp [nt]; split_ifs <;> omega
      have hk1 : k1 < 9 - nt := by dsimp [nt, k1]; split_ifs <;> omega
      have hk2 : 16 - (nt + k1 + 8) = 8 - nt - k1 := by omega
      rw [← mul_assoc, hk2]
      exact (le_foldl_max_q_2 9 _ _ hnt hk1).trans (le_foldl_max_q_init 10 _ _)
    · simp only [hg1, ↓reduceDIte]
      by_cases hg2 : a1 + 3 ≤ a2 ∧ a2 ≤ 15
      · set nt := if a0 ≥ 3 then min 8 (a0 - 2) else 0
        set s1 := a1 + 1
        set k1 := min (8 - nt) (a2 - a1 - 3)
        have hs : 2 ≤ s1 ∧ s1 + k1 ≤ 16 ∧ 2 ≤ nt + k1 + 8 ∧ nt + k1 + 8 + (16 - (nt + k1 + 8)) ≤ 16 := by
          dsimp [nt, s1, k1]; split_ifs <;> omega
        rw [dif_pos hg2, dif_pos hs]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, GridSeg.bound]
        have hnt : nt < 9 := by dsimp [nt]; split_ifs <;> omega
        have hk1 : k1 < 9 - nt := by dsimp [nt, s1, k1]; split_ifs <;> omega
        have hk2 : 16 - (nt + k1 + 8) = 8 - nt - k1 := by omega
        rw [← mul_assoc, hk2]
        exact (le_foldl_max_q_2 9 _ _ hnt hk1).trans (le_foldl_max_q_init 10 _ _)
      · simp only [hg2, ↓reduceDIte, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, GridSeg.bound]
        set nt := if a0 ≥ 3 then min 9 (a0 - 2) else 0
        have hnt : nt < 10 := by dsimp [nt]; split_ifs <;> omega
        have hk : 16 - (nt + 7) = 9 - nt := by omega
        rw [hk]
        exact le_foldl_max_q_elem 10 _ _ hnt

/-- Bundle of structural validity conditions for a `(nt, segs)` packing avoiding a row set `R`. -/
structure PackValid (nt : Nat) (segs : List GridSeg) (R : Finset Nat) (mB n1B n2B : Nat) : Prop where
  hnt : nt ≤ 15
  htop_rows : nt ≠ 0 → ∀ r ∈ R, nt + 2 ≤ r
  htop_segs : nt ≠ 0 → ∀ seg ∈ segs, nt + 3 ≤ seg.s0
  hseg_disj : segs.Pairwise fun s1 s2 => s1.s0 + s1.kMid + 3 ≤ s2.s0
  hseg_leaf : ∀ seg ∈ segs, seg.hasLeaf = true → ∀ seg' ∈ segs, seg' ≠ seg → seg'.hasLeaf = false
  hseg_leaf_eq : ∀ seg ∈ segs, seg.hasLeaf = true → seg.s0 + seg.kMid = 16
  hseg_rows : ∀ seg ∈ segs, ∀ r ∈ R, r ≤ seg.s0 - 1 ∨ seg.s0 + seg.kMid + 2 ≤ r
  hseg_params : ∀ seg ∈ segs, seg.isoBlk = none ∧ seg.mB = mB ∧ seg.n1B = n1B ∧ seg.n2B = n2B

theorem sr2Pack1_valid (r0 : Fin R_MID) (hr0 : 1 ≤ r0.val) :
    PackValid (sr2Pack1 r0).1 (sr2Pack1 r0).2 {r0.val} 2 2 2 := by
  have hlt : r0.val < 16 := r0.isLt
  unfold sr2Pack1; dsimp only
  set nt := if r0.val ≥ 3 then r0.val - 2 else 0
  have hnt_le : nt ≤ 13 := by dsimp [nt]; split_ifs <;> omega
  refine ⟨by omega, ?_, ?_, List.pairwise_singleton _ _, ?_, ?_, ?_, ?_⟩
  · intro hne r hr; simp only [Finset.mem_singleton] at hr; subst hr; dsimp [nt] at hne ⊢; split_ifs at hne ⊢ <;> omega
  · intro _ seg hsm; simp only [List.mem_singleton] at hsm; subst hsm; dsimp; omega
  · intro seg h1 _ seg' h2 hne; simp only [List.mem_singleton] at h1 h2; exact absurd (h2.trans h1.symm) hne
  · intro seg hsm _; simp only [List.mem_singleton] at hsm; subst hsm; dsimp [nt]; split_ifs <;> omega
  · intro seg hsm r hr; simp only [List.mem_singleton, Finset.mem_singleton] at hsm hr; subst hsm; rw [hr]; dsimp [nt]; split_ifs <;> left <;> omega
  · intro seg hsm; simp only [List.mem_singleton] at hsm; subst hsm; exact ⟨rfl, rfl, rfl, rfl⟩

theorem sr2PackB0_valid (rStar : Fin R_MID) (hrS : 1 ≤ rStar.val) (hr1 : rStar.val + 1 < R_MID) :
    PackValid (sr2PackB0 rStar).1 (sr2PackB0 rStar).2 {rStar.val, rStar.val + 1} 3 3 3 := by
  have hlt : rStar.val + 1 < 16 := hr1
  unfold sr2PackB0; dsimp only
  set nt := if rStar.val ≥ 3 then min 12 (rStar.val - 2) else 0
  have hnt_le : nt ≤ 12 := by dsimp [nt]; split_ifs <;> omega
  refine ⟨by omega, ?_, ?_, List.pairwise_singleton _ _, ?_, ?_, ?_, ?_⟩
  · intro hne r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> (dsimp [nt] at hne ⊢; split_ifs at hne ⊢ <;> omega)
  · intro _ seg hsm; simp only [List.mem_singleton] at hsm; subst hsm; dsimp; omega
  · intro seg h1 _ seg' h2 hne; simp only [List.mem_singleton] at h1 h2; exact absurd (h2.trans h1.symm) hne
  · intro seg hsm _; simp only [List.mem_singleton] at hsm; subst hsm; dsimp [nt]; split_ifs <;> omega
  · intro seg hsm r hr; simp only [List.mem_singleton] at hsm; subst hsm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> (dsimp [nt]; split_ifs <;> left <;> omega)
  · intro seg hsm; simp only [List.mem_singleton] at hsm; subst hsm; exact ⟨rfl, rfl, rfl, rfl⟩

theorem sr2Pack2_valid {a0 a1 : Nat} (ha0 : 1 ≤ a0) (h01 : a0 < a1) (ha1 : a1 ≤ 15) :
    PackValid (sr2Pack2 a0 a1).1 (sr2Pack2 a0 a1).2 {a0, a1} 4 4 2 := by
  unfold sr2Pack2
  by_cases hgap : a0 + 3 ≤ a1 ∧ a1 ≤ 15
  · set nt := if a0 ≥ 3 then a0 - 2 else 0
    set k1 := if a0 = 1 ∧ a1 ≥ 5 then a1 - 5 else a1 - a0 - 3
    set s0_2 := if a0 = 1 ∧ a1 = 4 then 6 else a1 + 1
    have hs : 2 ≤ a0 + 1 ∧ a0 + 1 + k1 ≤ 16 ∧ 2 ≤ s0_2 ∧ s0_2 + (16 - s0_2) ≤ 16 := by
      try dsimp [k1, s0_2]; split_ifs <;> omega
    dsimp only; rw [dif_pos hgap, dif_pos hs]
    refine ⟨by dsimp [nt]; split_ifs <;> omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hne r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> (dsimp [nt] at hne ⊢; split_ifs at hne ⊢ <;> omega)
    · intro hne seg hsm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
      rcases hsm with rfl | rfl <;> (dsimp [nt, s0_2] at hne ⊢; split_ifs at hne ⊢ <;> omega)
    · exact List.pairwise_pair.mpr (by dsimp only; split_ifs <;> omega)
    · intro seg h1 hlf seg' h2 hne
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl
      · simp at hlf
      · rcases h2 with rfl | rfl; rfl; exact absurd rfl hne
    · intro seg hsm hlf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
      rcases hsm with rfl | rfl; · simp at hlf
      · dsimp [s0_2]; split_ifs <;> omega
    · intro seg hsm r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hsm with rfl | rfl <;> rcases hr with rfl | rfl
      · left; dsimp; omega
      · right; dsimp [k1]; split_ifs <;> omega
      · left; dsimp [s0_2]; split_ifs <;> omega
      · left; dsimp [s0_2]; split_ifs <;> omega
    · intro seg hsm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
      rcases hsm with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [hgap, ↓reduceDIte]
    set nt := if a0 ≥ 3 then min 11 (a0 - 2) else 0
    refine ⟨by split_ifs <;> omega, ?_, ?_, List.pairwise_singleton _ _, ?_, ?_, ?_, ?_⟩
    · intro hne r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> (dsimp [nt] at hne ⊢; split_ifs at hne ⊢ <;> omega)
    · intro _ seg hsm; simp only [List.mem_singleton] at hsm; subst hsm; dsimp; omega
    · intro seg h1 _ seg' h2 hne; simp only [List.mem_singleton] at h1 h2; exact absurd (h2.trans h1.symm) hne
    · intro seg hsm _; simp only [List.mem_singleton] at hsm; subst hsm; dsimp [nt]; split_ifs <;> omega
    · intro seg hsm r hr; simp only [List.mem_singleton] at hsm; subst hsm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> (left; dsimp [nt]; split_ifs <;> omega)
    · intro seg hsm; simp only [List.mem_singleton] at hsm; subst hsm; exact ⟨rfl, rfl, rfl, rfl⟩

theorem sr2Pack3_valid {a0 a1 a2 : Nat} (ha0 : 1 ≤ a0) (h01 : a0 < a1) (h12 : a1 < a2) (ha2 : a2 ≤ 15) :
    PackValid (sr2Pack3 a0 a1 a2).1 (sr2Pack3 a0 a1 a2).2 {a0, a1, a2} 4 4 2 := by
  unfold sr2Pack3
  by_cases hboth : a0 + 3 ≤ a1 ∧ a1 + 3 ≤ a2 ∧ a2 ≤ 15
  · set nt := if a0 ≥ 3 then a0 - 2 else 0
    set k1 := if a0 = 1 ∧ a1 ≥ 5 then a1 - 5 else a1 - a0 - 3
    set k2 := if a0 = 1 ∧ a1 = 4 ∧ a2 ≥ 8 then a2 - 8 else a2 - a1 - 3
    set s3 := if a0 = 1 ∧ a1 = 4 ∧ a2 = 7 then 9 else a2 + 1
    have hs : 2 ≤ a0 + 1 ∧ a0 + 1 + k1 ≤ 16 ∧ 2 ≤ a1 + 1 ∧ a1 + 1 + k2 ≤ 16 ∧ 2 ≤ s3 ∧ s3 + (16 - s3) ≤ 16 := by
      dsimp [k1, k2, s3]; split_ifs <;> omega
    dsimp only; rw [dif_pos hboth, dif_pos hs]
    refine ⟨by dsimp [nt]; split_ifs <;> omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hne r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> (dsimp [nt] at hne ⊢; split_ifs at hne ⊢ <;> omega)
    · intro hne seg hsm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
      rcases hsm with rfl | rfl | rfl <;> (dsimp [nt, s3] at hne ⊢; split_ifs at hne ⊢ <;> omega)
    · refine List.pairwise_cons.mpr ⟨fun x hx => ?_, List.pairwise_pair.mpr (by dsimp only; split_ifs <;> omega)⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> (dsimp only; split_ifs <;> omega)
    · intro seg h1 hlf seg' h2 hne
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl | rfl
      · simp at hlf
      · simp at hlf
      · rcases h2 with rfl | rfl | rfl; rfl; rfl; exact absurd rfl hne
    · intro seg hsm hlf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
      rcases hsm with rfl | rfl | rfl; · simp at hlf
      · simp at hlf
      · dsimp [s3]; split_ifs <;> omega
    · intro seg hsm r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hsm with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl
      · left; dsimp; omega
      · right; dsimp [k1]; split_ifs <;> omega
      · right; dsimp [k1]; split_ifs <;> omega
      · left; dsimp; omega
      · left; dsimp; omega
      · right; dsimp [k2]; split_ifs <;> omega
      · left; dsimp [s3]; split_ifs <;> omega
      · left; dsimp [s3]; split_ifs <;> omega
      · left; dsimp [s3]; split_ifs <;> omega
    · intro seg hsm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
      rcases hsm with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [hboth, ↓reduceDIte]
    by_cases hg1 : a0 + 3 ≤ a1 ∧ a2 ≤ 15
    · set nt := if a0 ≥ 3 then min 8 (a0 - 2) else 0
      set k1 := if a0 = 1 ∧ a1 ≥ 5 then min 8 (a1 - 5) else min (8 - nt) (a1 - a0 - 3)
      set s2 := nt + k1 + 8
      have hs : 2 ≤ a0 + 1 ∧ a0 + 1 + k1 ≤ 16 ∧ 2 ≤ s2 ∧ s2 + (16 - s2) ≤ 16 := by
        try dsimp [nt, k1, s2]; split_ifs <;> omega
      rw [dif_pos hg1, dif_pos hs]
      refine ⟨by dsimp [nt]; split_ifs <;> omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hne r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl <;> (dsimp [nt] at hne ⊢; split_ifs at hne ⊢ <;> omega)
      · intro hne seg hsm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
        rcases hsm with rfl | rfl <;> (dsimp [nt, k1, s2] at hne ⊢; split_ifs at hne ⊢ <;> omega)
      · exact List.pairwise_pair.mpr (by dsimp only; split_ifs <;> omega)
      · intro seg h1 hlf seg' h2 hne
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
        rcases h1 with rfl | rfl; · simp at hlf
        · rcases h2 with rfl | rfl; rfl; exact absurd rfl hne
      · intro seg hsm hlf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
        rcases hsm with rfl | rfl; · simp at hlf
        · dsimp [nt, k1, s2]; split_ifs <;> omega
      · intro seg hsm r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hsm with rfl | rfl <;> rcases hr with rfl | rfl | rfl
        · left; dsimp; omega
        · right; dsimp [nt, k1]; split_ifs <;> omega
        · right; dsimp [nt, k1]; split_ifs <;> omega
        · left; dsimp [nt, k1, s2]; split_ifs <;> omega
        · left; dsimp [nt, k1, s2]; split_ifs <;> omega
        · left; dsimp [nt, k1, s2]; split_ifs <;> omega
      · intro seg hsm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
        rcases hsm with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩
    · simp only [hg1, ↓reduceDIte]
      by_cases hg2 : a1 + 3 ≤ a2 ∧ a2 ≤ 15
      · set nt := if a0 ≥ 3 then min 8 (a0 - 2) else 0
        set s1 := a1 + 1
        set k1 := min (8 - nt) (a2 - a1 - 3)
        set s2 := nt + k1 + 8
        have hs : 2 ≤ s1 ∧ s1 + k1 ≤ 16 ∧ 2 ≤ s2 ∧ s2 + (16 - s2) ≤ 16 := by
          try dsimp [nt, s1, k1, s2]; split_ifs <;> omega
        rw [dif_pos hg2, dif_pos hs]
        refine ⟨by dsimp [nt]; split_ifs <;> omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro hne r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl <;> (dsimp [nt] at hne ⊢; split_ifs at hne ⊢ <;> omega)
        · intro hne seg hsm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
          rcases hsm with rfl | rfl <;> (dsimp [nt, s1, k1, s2] at hne ⊢; split_ifs at hne ⊢ <;> omega)
        · exact List.pairwise_pair.mpr (by dsimp only; split_ifs <;> omega)
        · intro seg h1 hlf seg' h2 hne
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
          rcases h1 with rfl | rfl; · simp at hlf
          · rcases h2 with rfl | rfl; rfl; exact absurd rfl hne
        · intro seg hsm hlf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
          rcases hsm with rfl | rfl; · simp at hlf
          · dsimp [nt, s1, k1, s2]; split_ifs <;> omega
        · intro seg hsm r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hsm with rfl | rfl <;> rcases hr with rfl | rfl | rfl
          · left; dsimp [s1]; omega
          · left; dsimp [s1]; omega
          · right; dsimp [nt, s1, k1]; split_ifs <;> omega
          · left; dsimp [nt, s1, k1, s2]; split_ifs <;> omega
          · left; dsimp [nt, s1, k1, s2]; split_ifs <;> omega
          · left; dsimp [nt, s1, k1, s2]; split_ifs <;> omega
        · intro seg hsm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
          rcases hsm with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩
      · simp only [hg2, ↓reduceDIte]
        set nt := if a0 ≥ 3 then min 9 (a0 - 2) else 0
        refine ⟨by split_ifs <;> omega, ?_, ?_, List.pairwise_singleton _ _, ?_, ?_, ?_, ?_⟩
        · intro hne r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl <;> (dsimp [nt] at hne ⊢; split_ifs at hne ⊢ <;> omega)
        · intro _ seg hsm; simp only [List.mem_singleton] at hsm; subst hsm; dsimp; omega
        · intro seg h1 _ seg' h2 hne; simp only [List.mem_singleton] at h1 h2; exact absurd (h2.trans h1.symm) hne
        · intro seg hsm _; simp only [List.mem_singleton] at hsm; subst hsm; dsimp [nt]; split_ifs <;> omega
        · intro seg hsm r hr; simp only [List.mem_singleton] at hsm; subst hsm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl <;> (left; dsimp [nt]; split_ifs <;> omega)
        · intro seg hsm; simp only [List.mem_singleton] at hsm; subst hsm; exact ⟨rfl, rfl, rfl, rfl⟩

/-- When `a0 ≤ 11`, `a1 = a0 + 2`, and `a2 ≤ a1 + 2`, any extra cell at digit row `a1` is strictly below
    `seg.s0 - 2` (hence outside `seg.cells q`) and strictly above `nt`! -/
theorem sr2Pack3_E_disj {q a0 a1 a2 : Nat} (ha0 : 1 ≤ a0) (ha0_le : a0 ≤ 11)
    (ha1 : a1 = a0 + 2) (h12 : a1 < a2) (ha2_cl : a2 ≤ a1 + 2) (ha2 : a2 ≤ 15) :
    ((sr2Pack3 a0 a1 a2).1 ≠ 0 → (sr2Pack3 a0 a1 a2).1 + 1 ≤ a1) ∧
    (∀ seg ∈ (sr2Pack3 a0 a1 a2).2, ∀ c : Fin 17 × Fin q, c.1.val = a1 → c ∉ seg.cells q) := by
  have hnot1 : ¬ (a0 + 3 ≤ a1 ∧ a1 + 3 ≤ a2 ∧ a2 ≤ 15) := by omega
  have hnot2 : ¬ (a0 + 3 ≤ a1 ∧ a2 ≤ 15) := by omega
  have hnot3 : ¬ (a1 + 3 ≤ a2 ∧ a2 ≤ 15) := by omega
  unfold sr2Pack3
  dsimp only; rw [dif_neg hnot1, dif_neg hnot2, dif_neg hnot3]
  set nt := if a0 ≥ 3 then min 9 (a0 - 2) else 0
  refine ⟨fun _ => by dsimp [nt]; split_ifs <;> omega, ?_⟩
  intro seg hsm c hc hcel
  simp only [List.mem_singleton] at hsm; subst hsm
  have hb := (Finset.mem_filter.mp hcel).2
  dsimp [nt] at hb; split_ifs at hb <;> omega

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcBridge
