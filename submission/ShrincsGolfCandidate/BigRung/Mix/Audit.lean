/-
MIX stream (mixture bound of the frozen few-time layer): headline statements and axiom audit.

Importing this file checks the whole stream.  Every `#print axioms` line must report
`[propext, Classical.choice, Quot.sound]` and nothing else.
-/
import ShrincsGolfCandidate.BigRung.Mix.InterfaceENNReal
import ShrincsGolfCandidate.BigRung.Mix.Lower

namespace ShrincsGolfCandidate.BigRung.Mix

open Finset Cover

/-- **The mixture bound at the frozen gate, with nothing folded.**

`g = (119008 / 2^32) (118119665664 / 2^37)^4` is the probability that a digest is admissible; the sum is the
expected coverage of a hypertree instance: the instance receives `L` of the `2^40` tape rows with probability
`Bin(2^40, 2^-39; L)`, and a fresh digest landing in it is covered with probability
`(∑_x Bin(L, 1/128; x) cover(x))^4`, `cover` being the cover law of the child (7,3,32,31,5,16,25) as defined in
`Cover/Defs.lean`.  The product is at most `2^-128 · 35/36`. -/
theorem mixture_frozen_unfolded :
    (119008 : ℚ) / 2 ^ 32 * ((118119665664 : ℚ) / 2 ^ 37) ^ 4 *
        ∑ L ∈ range (2 ^ 40 + 1),
          ((2 ^ 40).choose L : ℚ) * (1 / 2 ^ 39) ^ L * (1 - 1 / 2 ^ 39) ^ (2 ^ 40 - L) *
            (∑ x ∈ range (L + 1),
              (L.choose x : ℚ) * (1 / 128) ^ x * (1 - 1 / 128) ^ (L - x) *
                cover ⟨7, 3, 32, 31, 5, 16, 25⟩ x) ^ 4
      ≤ 35 / 36 / 2 ^ 128 := by
  have h := mixture_frozen
  unfold gate tauFrozen cardC expCov binomExp at h
  simp only [instCov, binomExp, binomPMF, Nat.cast_ofNat] at h
  exact h

/-- The same with `delta = 1/32`, for the gate threshold `118,584` instead of `119,008`. -/
theorem mixture_delta32_unfolded :
    (118584 : ℚ) / 2 ^ 32 * ((118119665664 : ℚ) / 2 ^ 37) ^ 4 *
        ∑ L ∈ range (2 ^ 40 + 1),
          ((2 ^ 40).choose L : ℚ) * (1 / 2 ^ 39) ^ L * (1 - 1 / 2 ^ 39) ^ (2 ^ 40 - L) *
            (∑ x ∈ range (L + 1),
              (L.choose x : ℚ) * (1 / 128) ^ x * (1 - 1 / 128) ^ (L - x) *
                cover ⟨7, 3, 32, 31, 5, 16, 25⟩ x) ^ 4
      ≤ 31 / 32 / 2 ^ 128 := by
  have h := mixture_delta32
  unfold gate tauDelta32 cardC expCov binomExp at h
  simp only [instCov, binomExp, binomPMF, Nat.cast_ofNat] at h
  exact h

/-- The interface theorem at the frozen sizes: `2^39` instances, 128 children, 4 trees, the full tape of
`2^40` rows, `tau = 119,008`.  (The hypotheses of `mean_price_le` can be met.) -/
theorem mean_price_frozen
    [Fintype (Fin (2 ^ 40) → Selection (Fin (2 ^ 39)) (Fin 128) (Fin 4))] :
    (∑ T : Fin (2 ^ 40) → Selection (Fin (2 ^ 39)) (Fin 128) (Fin 4), price 119008 T)
        / (Fintype.card (Fin (2 ^ 40) → Selection (Fin (2 ^ 39)) (Fin 128) (Fin 4)) : ℚ)
      ≤ 35 / 36 :=
  mean_price_le (by rw [Nat.card_eq_fintype_card, Fintype.card_fin])
    (by rw [Nat.card_eq_fintype_card, Fintype.card_fin])
    (by rw [Nat.card_eq_fintype_card, Fintype.card_fin])
    (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]) (le_refl _)

/-- **Two-sided certificate.**  The expected coverage under the certificate's cover law (exact for `x ≤ 5`,
`1` beyond) lies in `[18102380465704039995, 18102380468320586563] / 2^176`: relative width `1.5e-10`. -/
theorem expCov_cbar_enclosure :
    (18102380465704039995 : ℚ) / 2 ^ 176 ≤ expCov cbar (1 / 128) 4 (1 / 2 ^ 39) (2 ^ 40) ∧
      expCov cbar (1 / 128) 4 (1 / 2 ^ 39) (2 ^ 40) ≤ (18102380468320586563 : ℚ) / 2 ^ 176 := by
  have h1 := expCov_cbar_ge
  have h2 := expCov_cbar_le
  rw [show (EloNum : ℚ) = 18102380465704039995 by norm_num [EloNum]] at h1
  rw [show (EbarNum : ℚ) = 18102380468320586563 by norm_num [EbarNum]] at h2
  exact ⟨h1, h2⟩

/-! ### The constants are the best ones at their precision

The kernel inequalities fail for the next numerator: nothing was rounded generously, and a constant mistyped in
the favourable direction would not pass. -/

theorem ebarNum_tight : ¬ scale * 2 ^ 96 ≤ (ebarNum - 1) * sumDn scale survNum survDen 41 := by
  decide +kernel

theorem EbarNum_tight :
    ¬ ebarNum * sumUp scale headNum headDen 65 * (65).factorial * 2 ^ 176
          + 2 * 2 ^ 65 * 2 ^ 96 * scale * 2 ^ 176
        ≤ (EbarNum - 1) * 2 ^ 96 * scale * (65).factorial := by
  decide +kernel

theorem EloNum_tight :
    ¬ (EloNum + 1) * (sumUp scale expNum survDen 41 * (2 ^ 39 - 1) ^ 41 * (41).factorial
          + 2 * tapeN ^ 41 * scale)
        ≤ 2 ^ 176 * sumDn scale lowNum lowDen 41 * (2 ^ 39 - 1) ^ 41 * (41).factorial := by
  decide +kernel

end ShrincsGolfCandidate.BigRung.Mix

open ShrincsGolfCandidate.BigRung.Mix in
#print axioms expCov_cbar_le
open ShrincsGolfCandidate.BigRung.Mix in
#print axioms expCov_cbar_ge
open ShrincsGolfCandidate.BigRung.Mix in
#print axioms frozen_price_gt_delta32
open ShrincsGolfCandidate.BigRung.Mix in
#print axioms tauDelta32_optimal
open ShrincsGolfCandidate.BigRung.Mix in
#print axioms expCov_cover_le
open ShrincsGolfCandidate.BigRung.Mix in
#print axioms price_le_frozen
open ShrincsGolfCandidate.BigRung.Mix in
#print axioms price_le_delta32
open ShrincsGolfCandidate.BigRung.Mix in
#print axioms mixture_frozen_unfolded
open ShrincsGolfCandidate.BigRung.Mix in
#print axioms mixture_delta32_unfolded
open ShrincsGolfCandidate.BigRung.Mix in
#print axioms card_covered
open ShrincsGolfCandidate.BigRung.Mix in
#print axioms covered_fraction
open ShrincsGolfCandidate.BigRung.Mix in
#print axioms derivableFrom_range
open ShrincsGolfCandidate.BigRung.Mix in
#print axioms mean_coverage_eq
open ShrincsGolfCandidate.BigRung.Mix in
#print axioms mean_price_le
open ShrincsGolfCandidate.BigRung.Mix in
#print axioms mean_price_le_delta32
open ShrincsGolfCandidate.BigRung.Mix in
#print axioms mean_price_frozen
open ShrincsGolfCandidate.BigRung.Mix in
#print axioms price_le_of_model
open ShrincsGolfCandidate.BigRung.Mix in
#print axioms mean_price_le_ennreal
open ShrincsGolfCandidate.BigRung.Mix in
#print axioms expCov_cbar_enclosure
open ShrincsGolfCandidate.BigRung.Mix in
#print axioms mean_comp_of_card_fiber
open ShrincsGolfCandidate.BigRung.Mix in
#print axioms price_comp_le
