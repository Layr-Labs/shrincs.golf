import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcMultiSeg

/-!
# `Cubic3S` Grid Segment & Multi-Segment Factorization Engine (`UcGridSeg.lean`)

Provides the single unified engine used across ALL of `UcSR3`, `UcSR2`, and `UcNoSR2`:
1. `avg_segSliceGridOk_steps` / `avg_segSliceGridOk_steps_false`: exact evaluation of inner
   step digits, segment ranks, and (when `hasLeaf`) terminal coords into `exact3DStateB`.
2. `avg_grid_entry_le_exactSeg1D`: master single-segment grid domination lemma reducing
   `(F0, F1, F1h, F2)` free entry cells to `exactSeg1D q kMid hasLeaf mB n1B n2B`.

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
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 2000000

/-! ### 1. Single-Segment Grid Evaluation & Boost Domination -/

/-- Exact indicator of `sliceDirectOk` on a segment `(s0, kMid, hasLeaf)` (`2 ≤ s0`, `s0 + kMid ≤ 16`)
    using transposed grid coordinates `g : Fin 17 × Fin q → Fin 8`! -/
def segSliceGridOk {q : Nat} (s0 kMid : Nat) (hasLeaf : Bool)
    (hs2 : 2 ≤ s0) (hsk : s0 + kMid ≤ 16)
    (td : Fin 17 → Fin 8) (tx : Unit → Fin 4) (tmr : Fin 16 → Fin 40) (ttr : Unit → Fin 60)
    (g : Fin 17 × Fin q → Fin 8) (px : Fin q → Fin 4) (pmr : Fin 16 → Fin q → Fin 40) (ptr : Fin q → Fin 60) : Prop :=
  sliceDirectOk hasLeaf kMid
    (fun j => td ⟨s0 + 1 + j.val, by omega⟩) (tx ())
    (fun j => tmr ⟨s0 + j.val, by omega⟩) (ttr ())
    (Finset.univ.filter fun i : Fin q =>
      g (⟨s0 - 2, by omega⟩, i) = td ⟨s0 - 2, by omega⟩ ∧
      g (⟨s0 - 1, by omega⟩, i) = td ⟨s0 - 1, by omega⟩ ∧
      g (⟨s0, by omega⟩, i) = td ⟨s0, by omega⟩)
    (Finset.univ.filter fun i : Fin q =>
      g (⟨s0 - 2, by omega⟩, i) ≠ td ⟨s0 - 2, by omega⟩ ∧
      g (⟨s0 - 1, by omega⟩, i) = td ⟨s0 - 1, by omega⟩ ∧
      g (⟨s0, by omega⟩, i) = td ⟨s0, by omega⟩)
    (Finset.univ.filter fun i : Fin q =>
      g (⟨s0 - 1, by omega⟩, i) ≠ td ⟨s0 - 1, by omega⟩ ∧
      g (⟨s0, by omega⟩, i) = td ⟨s0, by omega⟩)
    (Finset.univ.filter fun i : Fin q =>
      g (⟨s0, by omega⟩, i) ≠ td ⟨s0, by omega⟩)
    (fun j i => g (⟨s0 + 1 + j.val, by omega⟩, i)) px
    (fun j => pmr ⟨s0 + j.val, by omega⟩) ptr

open Classical in
/-- Averaging `segSliceGridOk` over step digits `{s0+1..s0+kMid} × Fin q`, segment ranks `{s0..s0+kMid-1}`,
    and (if `hasLeaf`) terminal coords `(ttr, px, ptr)` equals `exact3DStateB hasLeaf kMid R.card N2.card N1.card M.card`! -/
theorem avg_segSliceGridOk_steps {q : Nat} (s0 kMid : Nat) (hasLeaf : Bool)
    (hs2 : 2 ≤ s0) (hsk : s0 + kMid ≤ 16)
    (td : Fin 17 → Fin 8) (tx : Unit → Fin 4)
    (gE : Fin 3 → Fin q → Fin 8) :
    let SR : Finset (Fin 16) := Finset.univ.filter fun s => s0 ≤ s.val ∧ s.val < s0 + kMid
    let SD : Finset (Fin 17 × Fin q) := Finset.univ.filter fun ki => s0 + 1 ≤ ki.1.val ∧ ki.1.val ≤ s0 + kMid
    let patch : (SD → Fin 8) → Fin 17 × Fin q → Fin 8 := fun gS ki =>
      if h : ki ∈ SD then gS ⟨ki, h⟩
      else if ki.1.val = s0 - 2 then gE 0 ki.2
      else if ki.1.val = s0 - 1 then gE 1 ki.2
      else gE 2 ki.2
    let M := Finset.univ.filter fun i : Fin q => gE 0 i = td ⟨s0 - 2, by omega⟩ ∧ gE 1 i = td ⟨s0 - 1, by omega⟩ ∧ gE 2 i = td ⟨s0, by omega⟩
    let N1 := Finset.univ.filter fun i : Fin q => gE 0 i ≠ td ⟨s0 - 2, by omega⟩ ∧ gE 1 i = td ⟨s0 - 1, by omega⟩ ∧ gE 2 i = td ⟨s0, by omega⟩
    let N2 := Finset.univ.filter fun i : Fin q => gE 1 i ≠ td ⟨s0 - 1, by omega⟩ ∧ gE 2 i = td ⟨s0, by omega⟩
    let R := Finset.univ.filter fun i : Fin q => gE 2 i ≠ td ⟨s0, by omega⟩
    (avgPi SR (Fin 40) fun tmrS =>
      avgPi Unit (Fin 60) fun ttr =>
        avgPi SD (Fin 8) fun gS =>
          avgPi (Fin q) (Fin 4) fun px =>
            avgPi SR (Fin q → Fin 40) fun pmrS =>
              avgPi (Fin q) (Fin 60) fun ptr =>
                if sliceDirectOk hasLeaf kMid
                    (fun j => td ⟨s0 + 1 + j.val, by omega⟩) (tx ())
                    (fun j => tmrS ⟨⟨s0 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩)
                    (ttr ()) M N1 N2 R
                    (fun j i => gS ⟨(⟨s0 + 1 + j.val, by omega⟩, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩)
                    px
                    (fun j => pmrS ⟨⟨s0 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩)
                    ptr
                then (1 : ℚ) else 0) =
    exact3DStateB hasLeaf kMid R.card N2.card N1.card M.card := by
  intro SR SD _ M N1 N2 R
  let eSR : Fin kMid ≃ SR :=
    { toFun := fun j => ⟨⟨s0 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩
      invFun := fun s => ⟨s.1.val - s0, by have := (Finset.mem_filter.mp s.2).2; omega⟩
      left_inv := fun j => Fin.ext (by dsimp; omega)
      right_inv := fun s => Subtype.ext (Fin.ext (by have := (Finset.mem_filter.mp s.2).2; dsimp; omega)) }
  let eSD : (Fin kMid × Fin q) ≃ SD :=
    { toFun := fun ji => ⟨(⟨s0 + 1 + ji.1.val, by omega⟩, ji.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩
      invFun := fun x => (⟨x.1.1.val - (s0 + 1), by have := (Finset.mem_filter.mp x.2).2; omega⟩, x.1.2)
      left_inv := fun ⟨j, i⟩ => Prod.ext (Fin.ext (by dsimp; omega)) rfl
      right_inv := fun x => Subtype.ext (Prod.ext (Fin.ext (by have := (Finset.mem_filter.mp x.2).2; dsimp; omega)) rfl) }
  rw [avgPi_reind eSR]
  simp_rw [avgPi_reind eSD, avgPi_reind eSR]
  have havg := avg_sliceDirectOk_eq hasLeaf kMid
    (fun j => td ⟨s0 + 1 + j.val, by omega⟩) (tx ()) M N1 N2 R
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1.1)
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1.2.1)
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1.2.2)
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1.2.1)
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1.2.2)
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1.2)
    (by
      ext i
      simp only [M, N1, N2, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases h2 : gE 2 i = td ⟨s0, by omega⟩
      · by_cases h1 : gE 1 i = td ⟨s0 - 1, by omega⟩
        · by_cases h0 : gE 0 i = td ⟨s0 - 2, by omega⟩
          · exact Or.inl (Or.inl (Or.inl ⟨h0, h1, h2⟩))
          · exact Or.inl (Or.inl (Or.inr ⟨h0, h1, h2⟩))
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr h2)
  rw [← havg]
  simp_rw [avgPi_eq_sum]
  simp_rw [← Finset.mul_sum]
  simp only [Fintype.card_fin, Fintype.card_unit, Fintype.card_fun, Fintype.card_prod, Nat.cast_pow, Nat.cast_ofNat]
  have hcoef : ((40 : ℚ) ^ kMid)⁻¹ * ((60 : ℚ) ^ 1)⁻¹ * ((8 : ℚ) ^ (kMid * q))⁻¹ *
      ((4 : ℚ) ^ q)⁻¹ * (((40 : ℚ) ^ q) ^ kMid)⁻¹ * ((60 : ℚ) ^ q)⁻¹ =
      ((40 : ℚ) ^ kMid * 60 * ((8 * 40 : ℚ) ^ q) ^ kMid * (4 * 60 : ℚ) ^ q)⁻¹ := by
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm q kMid]
    field_simp
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, hcoef]
  congr 1
  refine Finset.sum_congr rfl fun tmrS _ => ?_
  rw [← Equiv.sum_comp (Equiv.funUnique Unit (Fin 60)).symm]
  refine Finset.sum_congr rfl fun ttr _ => ?_
  let eUC : (Fin kMid → Fin q → Fin 8) ≃ (Fin kMid × Fin q → Fin 8) :=
    { toFun := fun f p => f p.1 p.2
      invFun := fun g j i => g (j, i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp eUC]
  refine Finset.sum_congr rfl fun pdS _ => Finset.sum_congr rfl fun px _ =>
    Finset.sum_congr rfl fun pmrS _ => Finset.sum_congr rfl fun ptr _ => ?_
  have htmr : (fun j : Fin kMid => tmrS (eSR.symm ⟨⟨s0 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩)) = tmrS :=
    funext fun j => congrArg tmrS (Fin.ext (by dsimp [eSR]; omega))
  have hpmr : (fun j : Fin kMid => pmrS (eSR.symm ⟨⟨s0 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩)) = pmrS :=
    funext fun j => congrArg pmrS (Fin.ext (by dsimp [eSR]; omega))
  have hpd : (fun (j : Fin kMid) (i : Fin q) => eUC pdS (eSD.symm ⟨(⟨s0 + 1 + j.val, by omega⟩, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩)) = pdS :=
    funext fun j => funext fun i => by dsimp only [eUC, Equiv.coe_fn_mk, eSD, Equiv.coe_fn_symm_mk]; congr 1; exact Fin.ext (by dsimp; omega)
  simp only [htmr, hpmr, hpd]; rfl

open Classical in
/-- When `hasLeaf = false`, `sliceDirectOk false` ignores `(ttr, px, ptr)`, so the same identity holds
    averaging ONLY over `(tmrS, gS, pmrS)`! -/
theorem avg_segSliceGridOk_steps_false {q : Nat} (s0 kMid : Nat)
    (hs2 : 2 ≤ s0) (hsk : s0 + kMid ≤ 16)
    (td : Fin 17 → Fin 8) (gE : Fin 3 → Fin q → Fin 8) :
    let SR : Finset (Fin 16) := Finset.univ.filter fun s => s0 ≤ s.val ∧ s.val < s0 + kMid
    let SD : Finset (Fin 17 × Fin q) := Finset.univ.filter fun ki => s0 + 1 ≤ ki.1.val ∧ ki.1.val ≤ s0 + kMid
    let M := Finset.univ.filter fun i : Fin q => gE 0 i = td ⟨s0 - 2, by omega⟩ ∧ gE 1 i = td ⟨s0 - 1, by omega⟩ ∧ gE 2 i = td ⟨s0, by omega⟩
    let N1 := Finset.univ.filter fun i : Fin q => gE 0 i ≠ td ⟨s0 - 2, by omega⟩ ∧ gE 1 i = td ⟨s0 - 1, by omega⟩ ∧ gE 2 i = td ⟨s0, by omega⟩
    let N2 := Finset.univ.filter fun i : Fin q => gE 1 i ≠ td ⟨s0 - 1, by omega⟩ ∧ gE 2 i = td ⟨s0, by omega⟩
    let R := Finset.univ.filter fun i : Fin q => gE 2 i ≠ td ⟨s0, by omega⟩
    (avgPi SR (Fin 40) fun tmrS =>
      avgPi SD (Fin 8) fun gS =>
        avgPi SR (Fin q → Fin 40) fun pmrS =>
          if sliceDirectOk false kMid
              (fun j => td ⟨s0 + 1 + j.val, by omega⟩) 0
              (fun j => tmrS ⟨⟨s0 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩)
              0 M N1 N2 R
              (fun j i => gS ⟨(⟨s0 + 1 + j.val, by omega⟩, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩)
              (fun _ => 0)
              (fun j => pmrS ⟨⟨s0 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩)
              (fun _ => 0)
          then (1 : ℚ) else 0) =
    exact3DStateB false kMid R.card N2.card N1.card M.card := by
  intro SR SD M N1 N2 R
  have h := avg_segSliceGridOk_steps s0 kMid false hs2 hsk td (fun _ => 0) gE
  have hindep : ∀ (k : Nat) (td' : Fin k → Fin 8) (tx' : Fin 4) (tmr' : Fin k → Fin 40) (ttr' : Fin 60)
      (A B C D : Finset (Fin q)) (pd' : Fin k → Fin q → Fin 8) (px' : Fin q → Fin 4)
      (pmr' : Fin k → Fin q → Fin 40) (ptr' : Fin q → Fin 60),
      sliceDirectOk false k td' tx' tmr' ttr' A B C D pd' px' pmr' ptr' ↔
      sliceDirectOk false k td' 0 tmr' 0 A B C D pd' (fun _ => 0) pmr' (fun _ => 0) := by
    intro k; induction k with
    | zero => intros; rfl
    | succ m ihm =>
        intro td' tx' tmr' ttr' A B C D pd' px' pmr' ptr'
        unfold sliceDirectOk
        exact and_congr_right fun _ => ihm _ _ _ _ _ _ _ _ _ _ _ _
  have heq : ∀ (tmrS : SR → Fin 40) (ttr : Unit → Fin 60) (gS : SD → Fin 8)
      (px : Fin q → Fin 4) (pmrS : SR → Fin q → Fin 40) (ptr : Fin q → Fin 60),
      (if sliceDirectOk false kMid
          (fun j => td ⟨s0 + 1 + j.val, by omega⟩) 0
          (fun j => tmrS ⟨⟨s0 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩)
          (ttr ()) M N1 N2 R
          (fun j i => gS ⟨(⟨s0 + 1 + j.val, by omega⟩, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩)
          px
          (fun j => pmrS ⟨⟨s0 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩)
          ptr
       then (1 : ℚ) else 0) =
      if sliceDirectOk false kMid
          (fun j => td ⟨s0 + 1 + j.val, by omega⟩) 0
          (fun j => tmrS ⟨⟨s0 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩)
          0 M N1 N2 R
          (fun j i => gS ⟨(⟨s0 + 1 + j.val, by omega⟩, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩)
          (fun _ => 0)
          (fun j => pmrS ⟨⟨s0 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩)
          (fun _ => 0)
      then (1 : ℚ) else 0 := fun tmrS ttr gS px pmrS ptr =>
    if_congr (hindep kMid _ 0 _ (ttr ()) M N1 N2 R _ px _ ptr) rfl rfl
  dsimp only at h
  rw [← h]
  refine avgPi_congr fun tmrS => ?_
  refine Eq.symm ?_
  calc avgPi Unit (Fin 60) (fun ttr => avgPi SD (Fin 8) (fun gS => avgPi (Fin q) (Fin 4) (fun px =>
          avgPi SR (Fin q → Fin 40) (fun pmrS => avgPi (Fin q) (Fin 60) (fun ptr =>
            if sliceDirectOk false kMid
                (fun j => td ⟨s0 + 1 + j.val, by omega⟩) 0
                (fun j => tmrS ⟨⟨s0 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩)
                (ttr ()) M N1 N2 R
                (fun j i => gS ⟨(⟨s0 + 1 + j.val, by omega⟩, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩)
                px
                (fun j => pmrS ⟨⟨s0 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩)
                ptr
            then (1 : ℚ) else 0)))))
      = avgPi Unit (Fin 60) (fun _ => avgPi SD (Fin 8) (fun gS => avgPi (Fin q) (Fin 4) (fun _ =>
          avgPi SR (Fin q → Fin 40) (fun pmrS => avgPi (Fin q) (Fin 60) (fun _ =>
            if sliceDirectOk false kMid
                (fun j => td ⟨s0 + 1 + j.val, by omega⟩) 0
                (fun j => tmrS ⟨⟨s0 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩)
                0 M N1 N2 R
                (fun j i => gS ⟨(⟨s0 + 1 + j.val, by omega⟩, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩)
                (fun _ => 0)
                (fun j => pmrS ⟨⟨s0 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩)
                (fun _ => 0)
            then (1 : ℚ) else 0))))) :=
        avgPi_congr fun ttr => avgPi_congr fun gS => avgPi_congr fun px =>
          avgPi_congr fun pmrS => avgPi_congr fun ptr => heq tmrS ttr gS px pmrS ptr
    _ = _ := by
        simp only [avgPi_const]

/-! ### 2. Single-Segment Grid Domination (`avg_grid_entry_le_exactSeg1D`) -/

private theorem card_sum4_le_local {q : Nat} (A B C D : Finset (Fin q))
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) :
    A.card + B.card + C.card + D.card ≤ q := by
  rw [← Finset.card_union_of_disjoint hAB,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hAD, hBD⟩, hCD⟩)]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)

/-- **Master Single-Segment Grid Domination Lemma**:
    Given a fixed pinned cell set `P_W ⊆ Fin 17 × Fin q`, fixed pinned values `gW0 : P_W → Fin 8`,
    fixed target digits `td`, and a segment entry `s0 ≥ 2` (`SE = {s0-2, s0-1, s0} × Fin q`):
    Let `SE_free := SE \ P_W`. Suppose we have pairwise-disjoint prior sets `F0, F1, F1h, F2 ⊆ Fin q`
    whose free cells lie in `SE_free`, and the remaining priors `Rem := univ \ (F0 ∪ F1 ∪ F1h ∪ F2)`
    contribute at most `(mB0, n1B, n2B)` with `mB0 + F1h.card ≤ mB`.
    Then averaging `exact3DStateB hasLeaf kMid R.card N2.card N1.card M.card` over `gU : SE_free → Fin 8`
    is `≤ exactSeg1D q kMid hasLeaf mB n1B n2B`!! -/
theorem avg_grid_entry_le_exactSeg1D {q : Nat} (s0 kMid : Nat) (hasLeaf : Bool) (hs2 : 2 ≤ s0) (hs16 : s0 ≤ 16)
    (P_W : Finset (Fin 17 × Fin q)) (gW0 : P_W → Fin 8)
    (td : Fin 17 → Fin 8)
    (F0 F1 F1h F2 : Finset (Fin q))
    (hd01 : Disjoint F0 F1) (hd0h : Disjoint F0 F1h) (hd02 : Disjoint F0 F2)
    (hd1h : Disjoint F1 F1h) (hd12 : Disjoint F1 F2) (hdh2 : Disjoint F1h F2)
    (hF0 : ∀ i ∈ F0, (⟨s0 - 2, Nat.lt_of_le_of_lt (Nat.sub_le s0 2) (Nat.lt_succ_of_le hs16)⟩, i) ∉ P_W ∧ (⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩, i) ∉ P_W ∧ (⟨s0, Nat.lt_succ_of_le hs16⟩, i) ∉ P_W)
    (hF1 : ∀ i ∈ F1, ∃ h0 : (⟨s0 - 2, Nat.lt_of_le_of_lt (Nat.sub_le s0 2) (Nat.lt_succ_of_le hs16)⟩, i) ∈ P_W, gW0 ⟨_, h0⟩ ≠ td ⟨s0 - 2, Nat.lt_of_le_of_lt (Nat.sub_le s0 2) (Nat.lt_succ_of_le hs16)⟩ ∧
      (⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩, i) ∉ P_W ∧ (⟨s0, Nat.lt_succ_of_le hs16⟩, i) ∉ P_W)
    (hF1h : ∀ i ∈ F1h, ∃ h0 : (⟨s0 - 2, Nat.lt_of_le_of_lt (Nat.sub_le s0 2) (Nat.lt_succ_of_le hs16)⟩, i) ∈ P_W, gW0 ⟨_, h0⟩ = td ⟨s0 - 2, Nat.lt_of_le_of_lt (Nat.sub_le s0 2) (Nat.lt_succ_of_le hs16)⟩ ∧
      (⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩, i) ∉ P_W ∧ (⟨s0, Nat.lt_succ_of_le hs16⟩, i) ∉ P_W)
    (hF2 : ∀ i ∈ F2, ∃ h1 : (⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩, i) ∈ P_W, gW0 ⟨_, h1⟩ ≠ td ⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩ ∧
      (⟨s0, Nat.lt_succ_of_le hs16⟩, i) ∉ P_W)
    (mB0 mB n1B n2B : Nat) (hmB : mB0 + F1h.card ≤ mB)
    (hrem_M : ∀ gU : ↥((Finset.univ.filter fun ki : Fin 17 × Fin q => s0 - 2 ≤ ki.1.val ∧ ki.1.val ≤ s0) \ P_W) → Fin 8,
      let g : Fin 17 × Fin q → Fin 8 := fun ki =>
        if h : ki ∈ P_W then gW0 ⟨ki, h⟩
        else if h2 : ki ∈ (Finset.univ.filter fun ki : Fin 17 × Fin q => s0 - 2 ≤ ki.1.val ∧ ki.1.val ≤ s0) \ P_W then gU ⟨ki, h2⟩
        else 0
      ((Finset.univ \ (F0 ∪ F1 ∪ F1h ∪ F2)).filter fun i : Fin q =>
        g (⟨s0 - 2, Nat.lt_of_le_of_lt (Nat.sub_le s0 2) (Nat.lt_succ_of_le hs16)⟩, i) = td ⟨s0 - 2, Nat.lt_of_le_of_lt (Nat.sub_le s0 2) (Nat.lt_succ_of_le hs16)⟩ ∧
        g (⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩, i) = td ⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩ ∧
        g (⟨s0, Nat.lt_succ_of_le hs16⟩, i) = td ⟨s0, Nat.lt_succ_of_le hs16⟩).card ≤ mB0)
    (hrem_N1 : ∀ gU : ↥((Finset.univ.filter fun ki : Fin 17 × Fin q => s0 - 2 ≤ ki.1.val ∧ ki.1.val ≤ s0) \ P_W) → Fin 8,
      let g : Fin 17 × Fin q → Fin 8 := fun ki =>
        if h : ki ∈ P_W then gW0 ⟨ki, h⟩
        else if h2 : ki ∈ (Finset.univ.filter fun ki : Fin 17 × Fin q => s0 - 2 ≤ ki.1.val ∧ ki.1.val ≤ s0) \ P_W then gU ⟨ki, h2⟩
        else 0
      ((Finset.univ \ (F0 ∪ F1 ∪ F1h ∪ F2)).filter fun i : Fin q =>
        g (⟨s0 - 2, Nat.lt_of_le_of_lt (Nat.sub_le s0 2) (Nat.lt_succ_of_le hs16)⟩, i) ≠ td ⟨s0 - 2, Nat.lt_of_le_of_lt (Nat.sub_le s0 2) (Nat.lt_succ_of_le hs16)⟩ ∧
        g (⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩, i) = td ⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩ ∧
        g (⟨s0, Nat.lt_succ_of_le hs16⟩, i) = td ⟨s0, Nat.lt_succ_of_le hs16⟩).card ≤ n1B)
    (hrem_N2 : ∀ gU : ↥((Finset.univ.filter fun ki : Fin 17 × Fin q => s0 - 2 ≤ ki.1.val ∧ ki.1.val ≤ s0) \ P_W) → Fin 8,
      let g : Fin 17 × Fin q → Fin 8 := fun ki =>
        if h : ki ∈ P_W then gW0 ⟨ki, h⟩
        else if h2 : ki ∈ (Finset.univ.filter fun ki : Fin 17 × Fin q => s0 - 2 ≤ ki.1.val ∧ ki.1.val ≤ s0) \ P_W then gU ⟨ki, h2⟩
        else 0
      ((Finset.univ \ (F0 ∪ F1 ∪ F1h ∪ F2)).filter fun i : Fin q =>
        g (⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩, i) ≠ td ⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩ ∧
        g (⟨s0, Nat.lt_succ_of_le hs16⟩, i) = td ⟨s0, Nat.lt_succ_of_le hs16⟩).card ≤ n2B) :
    let SE := Finset.univ.filter fun ki : Fin 17 × Fin q => s0 - 2 ≤ ki.1.val ∧ ki.1.val ≤ s0
    let SE_free := SE \ P_W
    (avgPi SE_free (Fin 8) fun gU =>
      let g : Fin 17 × Fin q → Fin 8 := fun ki =>
        if h : ki ∈ P_W then gW0 ⟨ki, h⟩ else if h2 : ki ∈ SE_free then gU ⟨ki, h2⟩ else 0
      exact3DStateB hasLeaf kMid
        (Finset.univ.filter fun i : Fin q => g (⟨s0, Nat.lt_succ_of_le hs16⟩, i) ≠ td ⟨s0, Nat.lt_succ_of_le hs16⟩).card
        (Finset.univ.filter fun i : Fin q => g (⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩, i) ≠ td ⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩ ∧ g (⟨s0, Nat.lt_succ_of_le hs16⟩, i) = td ⟨s0, Nat.lt_succ_of_le hs16⟩).card
        (Finset.univ.filter fun i : Fin q => g (⟨s0 - 2, Nat.lt_of_le_of_lt (Nat.sub_le s0 2) (Nat.lt_succ_of_le hs16)⟩, i) ≠ td ⟨s0 - 2, Nat.lt_of_le_of_lt (Nat.sub_le s0 2) (Nat.lt_succ_of_le hs16)⟩ ∧ g (⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩, i) = td ⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩ ∧ g (⟨s0, Nat.lt_succ_of_le hs16⟩, i) = td ⟨s0, Nat.lt_succ_of_le hs16⟩).card
        (Finset.univ.filter fun i : Fin q => g (⟨s0 - 2, Nat.lt_of_le_of_lt (Nat.sub_le s0 2) (Nat.lt_succ_of_le hs16)⟩, i) = td ⟨s0 - 2, Nat.lt_of_le_of_lt (Nat.sub_le s0 2) (Nat.lt_succ_of_le hs16)⟩ ∧ g (⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩, i) = td ⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩ ∧ g (⟨s0, Nat.lt_succ_of_le hs16⟩, i) = td ⟨s0, Nat.lt_succ_of_le hs16⟩).card) ≤
    exactSeg1D q kMid hasLeaf mB n1B n2B := by
  intro SE SE_free
  set k0 : Fin 17 := ⟨s0 - 2, Nat.lt_of_le_of_lt (Nat.sub_le s0 2) (Nat.lt_succ_of_le hs16)⟩
  set k1 : Fin 17 := ⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩
  set k2 : Fin 17 := ⟨s0, Nat.lt_succ_of_le hs16⟩
  have hk01 : k0 ≠ k1 := fun h => by have := congrArg Fin.val h; dsimp [k0, k1] at this; omega
  have hk02 : k0 ≠ k2 := fun h => by have := congrArg Fin.val h; dsimp [k0, k2] at this; omega
  have hk12 : k1 ≠ k2 := fun h => by have := congrArg Fin.val h; dsimp [k1, k2] at this; omega
  let A_free : Finset SE_free := Finset.univ.filter fun x =>
    (x.1.2 ∈ F0) ∨ (x.1.2 ∈ F1 ∧ x.1.1 ≠ k0) ∨ (x.1.2 ∈ F1h ∧ x.1.1 ≠ k0) ∨ (x.1.2 ∈ F2 ∧ x.1.1 = k2)
  have hmem_SE : ∀ (i : Fin q), (k0, i) ∈ SE ∧ (k1, i) ∈ SE ∧ (k2, i) ∈ SE := fun i => by
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [k0]; omega, by dsimp [k0]; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [k1]; omega, by dsimp [k1]; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [k2]; omega, by dsimp [k2]; omega⟩⟩
  let eA : (A_free → Fin 8) ≃
      (F0 → Fin 8 × Fin 8 × Fin 8) × (F1 → Fin 8 × Fin 8) × (F1h → Fin 8 × Fin 8) × (F2 → Fin 8) :=
    { toFun := fun f =>
        (fun i => (f ⟨⟨(k0, i.1), Finset.mem_sdiff.mpr ⟨(hmem_SE i.1).1, (hF0 i.1 i.2).1⟩⟩, by simp [A_free, i.2]⟩,
                   f ⟨⟨(k1, i.1), Finset.mem_sdiff.mpr ⟨(hmem_SE i.1).2.1, (hF0 i.1 i.2).2.1⟩⟩, by simp [A_free, i.2]⟩,
                   f ⟨⟨(k2, i.1), Finset.mem_sdiff.mpr ⟨(hmem_SE i.1).2.2, (hF0 i.1 i.2).2.2⟩⟩, by simp [A_free, i.2]⟩),
         fun i => (f ⟨⟨(k1, i.1), Finset.mem_sdiff.mpr ⟨(hmem_SE i.1).2.1, (hF1 i.1 i.2).choose_spec.2.1⟩⟩, by simp [A_free, i.2, hk01.symm]⟩,
                   f ⟨⟨(k2, i.1), Finset.mem_sdiff.mpr ⟨(hmem_SE i.1).2.2, (hF1 i.1 i.2).choose_spec.2.2⟩⟩, by simp [A_free, i.2, hk02.symm]⟩),
         fun i => (f ⟨⟨(k1, i.1), Finset.mem_sdiff.mpr ⟨(hmem_SE i.1).2.1, (hF1h i.1 i.2).choose_spec.2.1⟩⟩, by simp [A_free, i.2, hk01.symm]⟩,
                   f ⟨⟨(k2, i.1), Finset.mem_sdiff.mpr ⟨(hmem_SE i.1).2.2, (hF1h i.1 i.2).choose_spec.2.2⟩⟩, by simp [A_free, i.2, hk02.symm]⟩),
         fun i => f ⟨⟨(k2, i.1), Finset.mem_sdiff.mpr ⟨(hmem_SE i.1).2.2, (hF2 i.1 i.2).choose_spec.2⟩⟩, by simp [A_free, i.2]⟩)
      invFun := fun ⟨x0, x1, xh, x2⟩ c =>
        if h0 : c.1.1.2 ∈ F0 then
          if c.1.1.1 = k0 then (x0 ⟨c.1.1.2, h0⟩).1
          else if c.1.1.1 = k1 then (x0 ⟨c.1.1.2, h0⟩).2.1
          else (x0 ⟨c.1.1.2, h0⟩).2.2
        else if h1 : c.1.1.2 ∈ F1 then
          if c.1.1.1 = k1 then (x1 ⟨c.1.1.2, h1⟩).1 else (x1 ⟨c.1.1.2, h1⟩).2
        else if hh : c.1.1.2 ∈ F1h then
          if c.1.1.1 = k1 then (xh ⟨c.1.1.2, hh⟩).1 else (xh ⟨c.1.1.2, hh⟩).2
        else
          x2 ⟨c.1.1.2, by
            have hc := (Finset.mem_filter.mp c.2).2
            rcases hc with a | ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, _⟩
            · exact absurd a h0
            · exact absurd a h1
            · exact absurd a hh
            · exact a⟩
      left_inv := fun f => funext fun c => by
        dsimp only
        have hSE := (Finset.mem_filter.mp (Finset.mem_sdiff.mp c.1.2).1).2
        have hcases : c.1.1.1 = k0 ∨ c.1.1.1 = k1 ∨ c.1.1.1 = k2 := by
          rcases (show c.1.1.1.val = s0 - 2 ∨ c.1.1.1.val = s0 - 1 ∨ c.1.1.1.val = s0 by omega) with e | e | e
          · exact Or.inl (Fin.ext e)
          · exact Or.inr (Or.inl (Fin.ext e))
          · exact Or.inr (Or.inr (Fin.ext e))
        by_cases h0 : c.1.1.2 ∈ F0
        · rw [dif_pos h0]
          rcases hcases with e | e | e
          · rw [if_pos e]; congr 1; exact Subtype.ext (Subtype.ext (Prod.ext e.symm rfl))
          · rw [if_neg (by rw [e]; exact hk01.symm), if_pos e]; congr 1; exact Subtype.ext (Subtype.ext (Prod.ext e.symm rfl))
          · rw [if_neg (by rw [e]; exact hk02.symm), if_neg (by rw [e]; exact hk12.symm)]; congr 1; exact Subtype.ext (Subtype.ext (Prod.ext e.symm rfl))
        · rw [dif_neg h0]
          by_cases h1 : c.1.1.2 ∈ F1
          · rw [dif_pos h1]
            have hne0 : c.1.1.1 ≠ k0 := by
              have hc := (Finset.mem_filter.mp c.2).2
              rcases hc with a | ⟨_, b⟩ | ⟨a, _⟩ | ⟨a, _⟩
              · exact absurd a h0
              · exact b
              · exact absurd a (Finset.disjoint_left.mp hd1h h1)
              · exact absurd a (Finset.disjoint_left.mp hd12 h1)
            rcases hcases with e | e | e
            · exact absurd e hne0
            · rw [if_pos e]; congr 1; exact Subtype.ext (Subtype.ext (Prod.ext e.symm rfl))
            · rw [if_neg (by rw [e]; exact hk12.symm)]; congr 1; exact Subtype.ext (Subtype.ext (Prod.ext e.symm rfl))
          · rw [dif_neg h1]
            by_cases hh : c.1.1.2 ∈ F1h
            · rw [dif_pos hh]
              have hne0 : c.1.1.1 ≠ k0 := by
                have hc := (Finset.mem_filter.mp c.2).2
                rcases hc with a | ⟨a, _⟩ | ⟨_, b⟩ | ⟨a, _⟩
                · exact absurd a h0
                · exact absurd a h1
                · exact b
                · exact absurd a (Finset.disjoint_left.mp hdh2 hh)
              rcases hcases with e | e | e
              · exact absurd e hne0
              · rw [if_pos e]; congr 1; exact Subtype.ext (Subtype.ext (Prod.ext e.symm rfl))
              · rw [if_neg (by rw [e]; exact hk12.symm)]; congr 1; exact Subtype.ext (Subtype.ext (Prod.ext e.symm rfl))
            · rw [dif_neg hh]
              have he2 : c.1.1.1 = k2 := by
                have hc := (Finset.mem_filter.mp c.2).2
                rcases hc with a | ⟨a, _⟩ | ⟨a, _⟩ | ⟨_, b⟩
                · exact absurd a h0
                · exact absurd a h1
                · exact absurd a hh
                · exact b
              congr 1; exact Subtype.ext (Subtype.ext (Prod.ext he2.symm rfl))
      right_inv := fun ⟨x0, x1, xh, x2⟩ => by
        refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) (Prod.ext (funext fun ⟨i, hi⟩ => ?_) (Prod.ext (funext fun ⟨i, hi⟩ => ?_) (funext fun ⟨i, hi⟩ => ?_)))
        · simp [hi, hk01.symm, hk02.symm, hk12.symm]
        · have n0 : i ∉ F0 := Finset.disjoint_right.mp hd01 hi
          simp [n0, hi, hk12.symm]
        · have n0 : i ∉ F0 := Finset.disjoint_right.mp hd0h hi
          have n1 : i ∉ F1 := Finset.disjoint_right.mp hd1h hi
          simp [n0, n1, hi, hk12.symm]
        · have n0 : i ∉ F0 := Finset.disjoint_right.mp hd02 hi
          have n1 : i ∉ F1 := Finset.disjoint_right.mp hd12 hi
          have nh : i ∉ F1h := Finset.disjoint_right.mp hdh2 hi
          simp [n0, n1, nh] }
  let domF : (A_free → Fin 8) → ℚ := fun gA =>
    let p := eA gA
    exact3DDomB q hasLeaf kMid
      (n2B + (F0.filter fun i => ∃ hi : i ∈ F0, (p.1 ⟨i, hi⟩).2.1 ≠ td k1 ∧ (p.1 ⟨i, hi⟩).2.2 = td k2).card
           + (F1.filter fun i => ∃ hi : i ∈ F1, (p.2.1 ⟨i, hi⟩).1 ≠ td k1 ∧ (p.2.1 ⟨i, hi⟩).2 = td k2).card
           + (F1h.filter fun i => ∃ hi : i ∈ F1h, (p.2.2.1 ⟨i, hi⟩).1 ≠ td k1 ∧ (p.2.2.1 ⟨i, hi⟩).2 = td k2).card
           + (F2.filter fun i => ∃ hi : i ∈ F2, p.2.2.2 ⟨i, hi⟩ = td k2).card)
      (n1B + (F0.filter fun i => ∃ hi : i ∈ F0, (p.1 ⟨i, hi⟩).1 ≠ td k0 ∧ (p.1 ⟨i, hi⟩).2.1 = td k1 ∧ (p.1 ⟨i, hi⟩).2.2 = td k2).card
           + (F1.filter fun i => ∃ hi : i ∈ F1, (p.2.1 ⟨i, hi⟩).1 = td k1 ∧ (p.2.1 ⟨i, hi⟩).2 = td k2).card)
      (mB0 + (F0.filter fun i => ∃ hi : i ∈ F0, p.1 ⟨i, hi⟩ = (td k0, td k1, td k2)).card
           + (F1h.filter fun i => ∃ hi : i ∈ F1h, (p.2.2.1 ⟨i, hi⟩).1 = td k1 ∧ (p.2.2.1 ⟨i, hi⟩).2 = td k2).card)
  have hpt : ∀ gU : SE_free → Fin 8,
      let g : Fin 17 × Fin q → Fin 8 := fun ki =>
        if h : ki ∈ P_W then gW0 ⟨ki, h⟩ else if h2 : ki ∈ SE_free then gU ⟨ki, h2⟩ else 0
      exact3DStateB hasLeaf kMid
        (Finset.univ.filter fun i : Fin q => g (k2, i) ≠ td k2).card
        (Finset.univ.filter fun i : Fin q => g (k1, i) ≠ td k1 ∧ g (k2, i) = td k2).card
        (Finset.univ.filter fun i : Fin q => g (k0, i) ≠ td k0 ∧ g (k1, i) = td k1 ∧ g (k2, i) = td k2).card
        (Finset.univ.filter fun i : Fin q => g (k0, i) = td k0 ∧ g (k1, i) = td k1 ∧ g (k2, i) = td k2).card ≤
      domF (fun x => gU x.1) := by
    intro gU
    dsimp only [domF]
    set g : Fin 17 × Fin q → Fin 8 := fun ki =>
      if h : ki ∈ P_W then gW0 ⟨ki, h⟩ else if h2 : ki ∈ SE_free then gU ⟨ki, h2⟩ else 0
    have hsum4 :
        (Finset.univ.filter fun i : Fin q => g (k2, i) ≠ td k2).card +
        (Finset.univ.filter fun i : Fin q => g (k1, i) ≠ td k1 ∧ g (k2, i) = td k2).card +
        (Finset.univ.filter fun i : Fin q => g (k0, i) ≠ td k0 ∧ g (k1, i) = td k1 ∧ g (k2, i) = td k2).card +
        (Finset.univ.filter fun i : Fin q => g (k0, i) = td k0 ∧ g (k1, i) = td k1 ∧ g (k2, i) = td k2).card ≤ q :=
      card_sum4_le_local _ _ _ _
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2.2)
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2.2.2)
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2.2.2)
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.1 h2.2.1)
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.1 h2.2.1)
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.1 h2.1)
    refine (exact3DStateB_le_dom q hasLeaf kMid _ _ _ _ hsum4).trans ?_
    set Rem := Finset.univ \ (F0 ∪ F1 ∪ F1h ∪ F2)
    have hsplit_card : ∀ (P : Fin q → Prop) [DecidablePred P],
        (Finset.univ.filter P).card =
        (Rem.filter P).card + (F0.filter P).card + (F1.filter P).card + (F1h.filter P).card + (F2.filter P).card := by
      intro P _
      have hu : Rem ∪ F0 ∪ F1 ∪ F1h ∪ F2 = Finset.univ := by
        ext i
        simp only [Rem, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
        by_cases h2 : i ∈ F2
        · exact Or.inr h2
        · by_cases hh : i ∈ F1h
          · exact Or.inl (Or.inr hh)
          · by_cases h1 : i ∈ F1
            · exact Or.inl (Or.inl (Or.inr h1))
            · by_cases h0 : i ∈ F0
              · exact Or.inl (Or.inl (Or.inl (Or.inr h0)))
              · exact Or.inl (Or.inl (Or.inl (Or.inl (by simp [h0, h1, hh, h2]))))
      have hr0 : Disjoint Rem F0 := Finset.disjoint_left.mpr fun i h1 h2 => (Finset.mem_sdiff.mp h1).2 (by simp [h2])
      have hr1 : Disjoint Rem F1 := Finset.disjoint_left.mpr fun i h1 h2 => (Finset.mem_sdiff.mp h1).2 (by simp [h2])
      have hrh : Disjoint Rem F1h := Finset.disjoint_left.mpr fun i h1 h2 => (Finset.mem_sdiff.mp h1).2 (by simp [h2])
      have hr2 : Disjoint Rem F2 := Finset.disjoint_left.mpr fun i h1 h2 => (Finset.mem_sdiff.mp h1).2 (by simp [h2])
      rw [← hu]
      rw [Finset.filter_union, Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hr2, hd02⟩, hd12⟩, hdh2⟩))]
      rw [Finset.filter_union, Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hrh, hd0h⟩, hd1h⟩))]
      rw [Finset.filter_union, Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            (Finset.disjoint_union_left.mpr ⟨hr1, hd01⟩))]
      rw [Finset.filter_union, Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hr0)]
    have hg_F0 : ∀ i (hi : i ∈ F0),
        g (k0, i) = gU ⟨(k0, i), Finset.mem_sdiff.mpr ⟨(hmem_SE i).1, (hF0 i hi).1⟩⟩ ∧
        g (k1, i) = gU ⟨(k1, i), Finset.mem_sdiff.mpr ⟨(hmem_SE i).2.1, (hF0 i hi).2.1⟩⟩ ∧
        g (k2, i) = gU ⟨(k2, i), Finset.mem_sdiff.mpr ⟨(hmem_SE i).2.2, (hF0 i hi).2.2⟩⟩ := fun i hi => by
      have h := hF0 i hi
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [g]; rw [dif_neg h.1, dif_pos (Finset.mem_sdiff.mpr ⟨(hmem_SE i).1, h.1⟩)]
      · dsimp only [g]; rw [dif_neg h.2.1, dif_pos (Finset.mem_sdiff.mpr ⟨(hmem_SE i).2.1, h.2.1⟩)]
      · dsimp only [g]; rw [dif_neg h.2.2, dif_pos (Finset.mem_sdiff.mpr ⟨(hmem_SE i).2.2, h.2.2⟩)]
    have hg_F1 : ∀ i (hi : i ∈ F1),
        g (k0, i) ≠ td k0 ∧
        g (k1, i) = gU ⟨(k1, i), Finset.mem_sdiff.mpr ⟨(hmem_SE i).2.1, (hF1 i hi).choose_spec.2.1⟩⟩ ∧
        g (k2, i) = gU ⟨(k2, i), Finset.mem_sdiff.mpr ⟨(hmem_SE i).2.2, (hF1 i hi).choose_spec.2.2⟩⟩ := fun i hi => by
      have h := (hF1 i hi).choose_spec
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [g]; rw [dif_pos (hF1 i hi).choose]; exact h.1
      · dsimp only [g]; rw [dif_neg h.2.1, dif_pos (Finset.mem_sdiff.mpr ⟨(hmem_SE i).2.1, h.2.1⟩)]
      · dsimp only [g]; rw [dif_neg h.2.2, dif_pos (Finset.mem_sdiff.mpr ⟨(hmem_SE i).2.2, h.2.2⟩)]
    have hg_F1h : ∀ i (hi : i ∈ F1h),
        g (k0, i) = td k0 ∧
        g (k1, i) = gU ⟨(k1, i), Finset.mem_sdiff.mpr ⟨(hmem_SE i).2.1, (hF1h i hi).choose_spec.2.1⟩⟩ ∧
        g (k2, i) = gU ⟨(k2, i), Finset.mem_sdiff.mpr ⟨(hmem_SE i).2.2, (hF1h i hi).choose_spec.2.2⟩⟩ := fun i hi => by
      have h := (hF1h i hi).choose_spec
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [g]; rw [dif_pos (hF1h i hi).choose]; exact h.1
      · dsimp only [g]; rw [dif_neg h.2.1, dif_pos (Finset.mem_sdiff.mpr ⟨(hmem_SE i).2.1, h.2.1⟩)]
      · dsimp only [g]; rw [dif_neg h.2.2, dif_pos (Finset.mem_sdiff.mpr ⟨(hmem_SE i).2.2, h.2.2⟩)]
    have hg_F2 : ∀ i (hi : i ∈ F2),
        g (k1, i) ≠ td k1 ∧
        g (k2, i) = gU ⟨(k2, i), Finset.mem_sdiff.mpr ⟨(hmem_SE i).2.2, (hF2 i hi).choose_spec.2⟩⟩ := fun i hi => by
      have h := (hF2 i hi).choose_spec
      refine ⟨?_, ?_⟩
      · dsimp only [g]; rw [dif_pos (hF2 i hi).choose]; exact h.1
      · dsimp only [g]; rw [dif_neg h.2, dif_pos (Finset.mem_sdiff.mpr ⟨(hmem_SE i).2.2, h.2⟩)]
    refine exact3DDomB_mono_le q hasLeaf kMid ?_ ?_ ?_
    · rw [hsplit_card]
      have hR : (Rem.filter fun i : Fin q => g (k1, i) ≠ td k1 ∧ g (k2, i) = td k2).card ≤ n2B := hrem_N2 gU
      have e0 : (F0.filter fun i => g (k1, i) ≠ td k1 ∧ g (k2, i) = td k2) =
          F0.filter fun i => ∃ hi : i ∈ F0, ((eA (fun x => gU x.1)).1 ⟨i, hi⟩).2.1 ≠ td k1 ∧ ((eA (fun x => gU x.1)).1 ⟨i, hi⟩).2.2 = td k2 := by
        ext i; simp only [Finset.mem_filter]; refine and_congr_right fun hi => ?_
        have h := hg_F0 i hi; dsimp only [eA, Equiv.coe_fn_mk]; simp [hi, h.2.1, h.2.2]
      have e1 : (F1.filter fun i => g (k1, i) ≠ td k1 ∧ g (k2, i) = td k2) =
          F1.filter fun i => ∃ hi : i ∈ F1, ((eA (fun x => gU x.1)).2.1 ⟨i, hi⟩).1 ≠ td k1 ∧ ((eA (fun x => gU x.1)).2.1 ⟨i, hi⟩).2 = td k2 := by
        ext i; simp only [Finset.mem_filter]; refine and_congr_right fun hi => ?_
        have h := hg_F1 i hi; dsimp only [eA, Equiv.coe_fn_mk]; simp [hi, h.2.1, h.2.2]
      have eh : (F1h.filter fun i => g (k1, i) ≠ td k1 ∧ g (k2, i) = td k2) =
          F1h.filter fun i => ∃ hi : i ∈ F1h, ((eA (fun x => gU x.1)).2.2.1 ⟨i, hi⟩).1 ≠ td k1 ∧ ((eA (fun x => gU x.1)).2.2.1 ⟨i, hi⟩).2 = td k2 := by
        ext i; simp only [Finset.mem_filter]; refine and_congr_right fun hi => ?_
        have h := hg_F1h i hi; dsimp only [eA, Equiv.coe_fn_mk]; simp [hi, h.2.1, h.2.2]
      have e2 : (F2.filter fun i => g (k1, i) ≠ td k1 ∧ g (k2, i) = td k2) =
          F2.filter fun i => ∃ hi : i ∈ F2, (eA (fun x => gU x.1)).2.2.2 ⟨i, hi⟩ = td k2 := by
        ext i; simp only [Finset.mem_filter]; refine and_congr_right fun hi => ?_
        have h := hg_F2 i hi; dsimp only [eA, Equiv.coe_fn_mk]; simp [hi, h.1, h.2]
      rw [e0, e1, eh, e2]; omega
    · rw [hsplit_card]
      have hR : (Rem.filter fun i : Fin q => g (k0, i) ≠ td k0 ∧ g (k1, i) = td k1 ∧ g (k2, i) = td k2).card ≤ n1B := hrem_N1 gU
      have e0 : (F0.filter fun i => g (k0, i) ≠ td k0 ∧ g (k1, i) = td k1 ∧ g (k2, i) = td k2) =
          F0.filter fun i => ∃ hi : i ∈ F0, ((eA (fun x => gU x.1)).1 ⟨i, hi⟩).1 ≠ td k0 ∧ ((eA (fun x => gU x.1)).1 ⟨i, hi⟩).2.1 = td k1 ∧ ((eA (fun x => gU x.1)).1 ⟨i, hi⟩).2.2 = td k2 := by
        ext i; simp only [Finset.mem_filter]; refine and_congr_right fun hi => ?_
        have h := hg_F0 i hi; dsimp only [eA, Equiv.coe_fn_mk]; simp [hi, h.1, h.2.1, h.2.2]
      have e1 : (F1.filter fun i => g (k0, i) ≠ td k0 ∧ g (k1, i) = td k1 ∧ g (k2, i) = td k2) =
          F1.filter fun i => ∃ hi : i ∈ F1, ((eA (fun x => gU x.1)).2.1 ⟨i, hi⟩).1 = td k1 ∧ ((eA (fun x => gU x.1)).2.1 ⟨i, hi⟩).2 = td k2 := by
        ext i; simp only [Finset.mem_filter]; refine and_congr_right fun hi => ?_
        have h := hg_F1 i hi; dsimp only [eA, Equiv.coe_fn_mk]; simp [hi, h.1, h.2.1, h.2.2]
      have eh0 : (F1h.filter fun i => g (k0, i) ≠ td k0 ∧ g (k1, i) = td k1 ∧ g (k2, i) = td k2) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hi h1 _ _; exact h1 (hg_F1h i hi).1
      have e20 : (F2.filter fun i => g (k0, i) ≠ td k0 ∧ g (k1, i) = td k1 ∧ g (k2, i) = td k2) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hi _ h2 _; exact (hg_F2 i hi).1 h2
      rw [e0, e1, eh0, e20, Finset.card_empty]; omega
    · rw [hsplit_card]
      have hR : (Rem.filter fun i : Fin q => g (k0, i) = td k0 ∧ g (k1, i) = td k1 ∧ g (k2, i) = td k2).card ≤ mB0 := hrem_M gU
      have e0 : (F0.filter fun i => g (k0, i) = td k0 ∧ g (k1, i) = td k1 ∧ g (k2, i) = td k2) =
          F0.filter fun i => ∃ hi : i ∈ F0, (eA (fun x => gU x.1)).1 ⟨i, hi⟩ = (td k0, td k1, td k2) := by
        ext i; simp only [Finset.mem_filter]; refine and_congr_right fun hi => ?_
        have h := hg_F0 i hi; dsimp only [eA, Equiv.coe_fn_mk]; simp [hi, h.1, h.2.1, h.2.2]
      have e10 : (F1.filter fun i => g (k0, i) = td k0 ∧ g (k1, i) = td k1 ∧ g (k2, i) = td k2) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hi h1 _ _; exact (hg_F1 i hi).1 h1
      have eh : (F1h.filter fun i => g (k0, i) = td k0 ∧ g (k1, i) = td k1 ∧ g (k2, i) = td k2) =
          F1h.filter fun i => ∃ hi : i ∈ F1h, ((eA (fun x => gU x.1)).2.2.1 ⟨i, hi⟩).1 = td k1 ∧ ((eA (fun x => gU x.1)).2.2.1 ⟨i, hi⟩).2 = td k2 := by
        ext i; simp only [Finset.mem_filter]; refine and_congr_right fun hi => ?_
        have h := hg_F1h i hi; dsimp only [eA, Equiv.coe_fn_mk]; simp [hi, h.1, h.2.1, h.2.2]
      have e20 : (F2.filter fun i => g (k0, i) = td k0 ∧ g (k1, i) = td k1 ∧ g (k2, i) = td k2) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hi _ h2 _; exact (hg_F2 i hi).1 h2
      rw [e0, e10, eh, e20, Finset.card_empty]; omega
  refine (avgPi_mono hpt).trans ?_
  rw [avgPi_restrict (ι := SE_free) (α := Fin 8) A_free domF]
  have hcardA : (8 : ℚ) ^ Fintype.card A_free =
      (512 : ℚ) ^ F0.card * (64 : ℚ) ^ F1.card * (64 : ℚ) ^ F1h.card * (8 : ℚ) ^ F2.card := by
    have hc : Fintype.card (A_free → Fin 8) =
        Fintype.card ((F0 → Fin 8 × Fin 8 × Fin 8) × (F1 → Fin 8 × Fin 8) × (F1h → Fin 8 × Fin 8) × (F2 → Fin 8)) :=
      Fintype.card_congr eA
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at hc
    have hq : ((8 ^ A_free.card : Nat) : ℚ) =
        (((8 * (8 * 8)) ^ F0.card * ((8 * 8) ^ F1.card * ((8 * 8) ^ F1h.card * 8 ^ F2.card)) : Nat) : ℚ) := by
      exact_mod_cast hc
    push_cast at hq
    rw [Fintype.card_coe, hq]; ring
  dsimp only [domF]
  simp_rw [avgPi_eq_sum]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  rw [hcardA, ← Equiv.sum_comp eA.symm, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Equiv.apply_symm_apply]
  exact (avg_entry5_le_exactSeg1D F0 F1 F1h F2 hd01 hd0h hd02 hd1h hd12 hdh2
    (td k0) (td k1) (td k2) kMid hasLeaf mB0 n1B n2B).trans
    (exactSeg1D_mono_boost q kMid hasLeaf hmB le_rfl le_rfl)

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcBridge
