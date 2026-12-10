import ShrincsGolfCandidate.M167_2832.OccLocalCert0b

/-!
# `M167_2832` Round-0 Weighted Horner Kernel Certificate (`OccLocalCert0.lean`)

Combines the two half-range Horner certificates (`OccLocalCert0a`, `OccLocalCert0b`) into `row0_chk`.
-/

namespace ShrincsGolfCandidate.M167_2832.OccLocalCert

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.OccOwner
open ShrincsGolfCandidate.M167_2832.OccLocal
open ShrincsGolfCandidate.M167_2832.OccLocalDataL
open ShrincsGolfCandidate.M167_2832.OccLocalWCut0
open scoped BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 10000

theorem row0_len : enumCW0.length = wt0.length := by decide +kernel
theorem row0_sum : wt0.sum = 512 := by decide +kernel
theorem row0_small : wt0.sum * ((6 + 1) * (8 + 1) * ((9 + 1) * (9 + 1))) < Coeff.base := by decide +kernel
theorem row0_radix : wt0.sum ^ 7 * 15 ^ 6 < placeBaseGL := by decide +kernel

theorem row0_enum : ∀ f : List ℕ → ℕ, ∑ w : ValidCW shape0, f (digOf hm0 w) = (enumCW0.map f).sum :=
  fun f => sum_validCW0_eq_enum f

private theorem list_sum_take_drop {α : Type*} (n : ℕ) (l : List α) (f : α → ℕ) :
    (l.map f).sum = ((l.take n).map f).sum + ((l.drop n).map f).sum := by
  rw [← List.sum_append, ← List.map_append, List.take_append_drop]

private theorem row0_chk_sum :
    row0_half0_val + row0_half1_val =
      (List.range 16).foldr (fun m acc =>
        placeB placeBaseGL schedGL (fun c => sVoVal true m c.1 c.2) + placeBaseGL ^ 28 * acc) 0 := by
  decide +kernel

/-- The packed weighted Horner check, round 0 (all 16 masks, all 311 target words). -/
theorem row0_chk : ((enumCW0.zip wt0).map (fun p => p.2 *
      allMasksB placeBaseGL (fun m j => cutK 6 8 9 9 (PGL 6 8 9 9 (enumCW0.zip wt0)) m j p.1))).sum =
    (List.range 16).foldr (fun m acc =>
      placeB placeBaseGL schedGL (fun c => sVoVal true m c.1 c.2) + placeBaseGL ^ 28 * acc) 0 :=
  (list_sum_take_drop 156 (enumCW0.zip wt0) _).trans
    ((congrArg₂ (· + ·) row0_chk_a row0_chk_b).trans row0_chk_sum)

theorem row0_svo_lt : ∀ x ∈ schedAll, sVoVal true x.1 x.2.1 x.2.2 < placeBaseGL := by
  have h : schedAll.all (fun x => decide (sVoVal true x.1 x.2.1 x.2.2 < placeBaseGL)) = true := by
    decide +kernel
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

theorem row0_T : ∀ v o u, ¬ (v + o ≤ 6 ∧ u ≤ ZC) → locGL160 true v o u = UNIT := by
  intro v o u h; unfold locGL160; rw [if_neg h]

theorem row0_cert : ∀ v o u, v + o ≤ 6 → u ≤ ZC →
    locNumOf (sVoVal true) v o u * (UNIT : ℤ) ≤
      (locGL160 true v o u : ℤ) * ((wt0.sum ^ (v + o + 1) * 15 ^ (o + u) : ℕ) : ℤ) := by
  intro v o u hvo hu
  have h1 := List.all_eq_true.mp locGL160_cert_0 v (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 o (List.mem_range.mpr (by omega))
  have h3 := of_decide_eq_true (List.all_eq_true.mp h2 u (List.mem_range.mpr (by omega)))
  rw [← locGLNum_eq_locNumOf, row0_sum]
  have hden : (locGLDen true v o u : ℤ) = ((512 ^ (v + o + 1) * 15 ^ (o + u) : ℕ) : ℤ) := by
    unfold locGLDen; simp
  rw [hden] at h3
  exact h3

end ShrincsGolfCandidate.M167_2832.OccLocalCert
