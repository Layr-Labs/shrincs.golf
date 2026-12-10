import ShrincsGolfCandidate.M167_2832.OccLocalCert0
import ShrincsGolfCandidate.M167_2832.OccLocalWCutM

/-!
# `M167_2832` Middle-Rounds Weighted Horner Kernel Certificate (`OccLocalCertM.lean`)

Daisy-chained after `OccLocalCert0` so Lake never runs `row0_chk` and `rowM_chk` concurrently.
-/

namespace ShrincsGolfCandidate.M167_2832.OccLocalCert

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.OccOwner
open ShrincsGolfCandidate.M167_2832.OccLocal
open ShrincsGolfCandidate.M167_2832.OccLocalDataL
open ShrincsGolfCandidate.M167_2832.OccLocalWCutM
open scoped BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 10000

theorem rowM_len : enumCWM.length = wtM.length := by decide +kernel
theorem rowM_sum : wtM.sum = 2048 := by decide +kernel
theorem rowM_small : wtM.sum * ((6 + 1) * (7 + 1) * ((7 + 1) * (4 + 1))) < Coeff.base := by decide +kernel
theorem rowM_radix : wtM.sum ^ 7 * 15 ^ 6 < placeBaseGL := by decide +kernel

theorem rowM_enum : ∀ f : List ℕ → ℕ, ∑ w : ValidCW shapeM, f (digOf hmM w) = (enumCWM.map f).sum :=
  fun f => sum_validCWM_eq_enum f

private theorem rowM_chk_fast :
    let PG := PGL 6 7 7 4 (enumCWM.zip wtM)
    ((enumCWM.zip wtM).map (fun p => p.2 *
      allMasksB placeBaseGL (fun m j => cutK 6 7 7 4 PG m j p.1))).sum =
    (List.range 16).foldr (fun m acc =>
      placeB placeBaseGL schedGL (fun c => sVoVal false m c.1 c.2) + placeBaseGL ^ 28 * acc) 0 := by
  decide +kernel

/-- The packed weighted Horner check, middle rounds (all 16 masks, all 167 target words). -/
theorem rowM_chk : ((enumCWM.zip wtM).map (fun p => p.2 *
      allMasksB placeBaseGL (fun m j => cutK 6 7 7 4 (PGL 6 7 7 4 (enumCWM.zip wtM)) m j p.1))).sum =
    (List.range 16).foldr (fun m acc =>
      placeB placeBaseGL schedGL (fun c => sVoVal false m c.1 c.2) + placeBaseGL ^ 28 * acc) 0 :=
  rowM_chk_fast

theorem rowM_svo_lt : ∀ x ∈ schedAll, sVoVal false x.1 x.2.1 x.2.2 < placeBaseGL := by
  have h : schedAll.all (fun x => decide (sVoVal false x.1 x.2.1 x.2.2 < placeBaseGL)) = true := by
    decide +kernel
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

theorem rowM_T : ∀ v o u, ¬ (v + o ≤ 6 ∧ u ≤ ZC) → locGL160 false v o u = UNIT := by
  intro v o u h; unfold locGL160; rw [if_neg h]

theorem rowM_cert : ∀ v o u, v + o ≤ 6 → u ≤ ZC →
    locNumOf (sVoVal false) v o u * (UNIT : ℤ) ≤
      (locGL160 false v o u : ℤ) * ((wtM.sum ^ (v + o + 1) * 15 ^ (o + u) : ℕ) : ℤ) := by
  intro v o u hvo hu
  have h1 := List.all_eq_true.mp locGL160_cert_M v (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 o (List.mem_range.mpr (by omega))
  have h3 := of_decide_eq_true (List.all_eq_true.mp h2 u (List.mem_range.mpr (by omega)))
  rw [← locGLNum_eq_locNumOf, rowM_sum]
  have hden : (locGLDen false v o u : ℤ) = ((2048 ^ (v + o + 1) * 15 ^ (o + u) : ℕ) : ℤ) := by
    unfold locGLDen; simp
  rw [hden] at h3
  exact h3

end ShrincsGolfCandidate.M167_2832.OccLocalCert
