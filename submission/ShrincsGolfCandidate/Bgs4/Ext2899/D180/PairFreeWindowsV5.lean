import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairInitialAverageV5
import ShrincsGolfCandidate.Fable.T1.PairContinuationV5

/-! Fixed-point bounds on the free priors after a local observation. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180

open Occ TransitionAverage
open ShrincsGolfCandidate.RhoB2.DeBruijn
open ShrincsGolfCandidate.Fable.T1.PairDP
open ShrincsGolfCandidate.Fable.T1.PairDP.V5

theorem mixedSingle_exact_le {q s d hot a : ℕ} {p : ℚ}
    (hd : d ≤ 12) (hqh : d + hot ≤ q) (hh : hot ≤ if s = 0 then 0 else min 10 (q - d))
    (ha : a ≤ d) (hp : 0 ≤ p) (hCold : p ≤ if s = 0 then 1 / 160 else 1 / 124)
    (g : ℕ → ℚ) (hg : Monotone g) (V : Values)
    (hV : ∀ a ≤ q, g a ≤ (value1 V.single a : ℚ) / scale) :
    average (1 / 32) hot (fun x => average p (q - d - hot) (fun y => g (a + x + y))) ≤
      ((exactWindows q s V).extraSingle d hot a : ℚ) / scale := by
  let den : ℕ := if s = 0 then 160 else 124
  let r : ℚ := 1 / (den : ℚ)
  have hr : p ≤ r := by simpa only [r, den, apply_ite (Nat.cast : ℕ → ℚ), Nat.cast_ofNat, apply_ite ((1 : ℚ) / ·)] using hCold
  have hr₁ : r ≤ 1 := by unfold r den; split_ifs <;> norm_num
  have hr₀ := hp.trans hr
  refine le_trans (b := average (1 / 32) hot (fun x => average r (q - d - hot) (fun y => g (a + x + y)))) ?_ ?_
  · apply average_mono (by norm_num) (by norm_num) hot
    intro x
    exact average_marginal_mono p r hp hr hr₁ _ _ (fun _ _ h => hg (by omega))
  · refine (average_mono_range (by norm_num : (0 : ℚ) ≤ 1 / 32) (by norm_num) hot
      (fun x hx => average_mono_range hr₀ hr₁ (q - d - hot) (fun y hy => hV (a + x + y) (by omega)))).trans ?_
    have h := mixed_single_window_bounds q s d hot a V.single hd hh
    rw [exact_extraSingle_eq q s V d hot a hd hh]
    simpa only [den, r, mixedWindows_eq _ _ _ _ _ _ _ hd hh,
      iterates_getElem? _ _ _ _ (show q - d - hot ≤ q by omega), Option.getD_some] using h

theorem mixedPair_exact_le {q s d hot a b : ℕ} {p : ℚ}
    (hd : d ≤ 12) (hqh : d + hot ≤ q) (hh : hot ≤ if s = 0 then 0 else min 10 (q - d))
    (hab : a + b ≤ d) (hp : 0 ≤ p) (hCold : p ≤ if s = 0 then 3 / 448 else 1 / 124)
    (f : ℕ → ℕ → ℚ) (hf₁ : ∀ b, Monotone (fun a => f a b)) (hf₂ : ∀ a, Monotone (f a))
    (V : Values) (hSize : V.pair.size = 11)
    (hV : ∀ i j, i + j + (d - (a + b)) ≤ q → f i j ≤ (value2 (V.atHot (d - (a + b))) i j : ℚ) / scale) :
    pairAverage hot (fun _ => 1 / 32) (fun x y => pairAverage (q - d - hot) (fun _ => p)
      (fun i j => f (a + x + i) (b + y + j))) ≤
          ((exactWindows q s V).extraPair (d - (a + b)) d hot a b : ℚ) / scale := by
  let r : ℚ := if s = 0 then 3 / 448 else 1 / 124
  have hr : 0 ≤ r := hp.trans hCold
  have hr₁ : r ≤ 1 / 2 := by unfold r; split_ifs <;> norm_num
  refine le_trans (b := pairAverage hot (fun _ => 1 / 32) (fun x y => pairAverage (q - d - hot)
    (fun _ => r) (fun i j => f (a + x + i) (b + y + j)))) ?_ ?_
  · apply pairAverage_mono _ (fun _ => by norm_num)
    intro x y
    exact pairAverage_marginal_mono p r hp hCold hr₁ _ _
      (fun _ _ _ h => hf₁ _ (by omega)) (fun _ _ _ h => hf₂ _ (by omega))
  · refine (pairAverage_mono_triangle (fun _ => 1 / 32) (fun _ => by norm_num) (fun x y hxy =>
      pairAverage_mono_triangle (fun _ => r) (fun _ => ⟨hr, hr₁⟩)
        (fun i j hij => hV (a + x + i) (b + y + j) (by omega)))).trans ?_
    have h := mixed_pair_window_bounds q s d hot a b (V.atHot (d - (a + b))) hd hh
    rw [exact_extraPair_eq q s V hSize (d - (a + b)) d hot a b hd hh]
    simpa only [r, mixedWindows_eq _ _ _ _ _ _ _ hd hh,
      iterates_getElem? _ _ _ _ (show q - d - hot ≤ q by omega), Option.getD_some] using h

theorem saturatedSingle_exact_le {q s d a : ℕ} (hd : d ≤ q) (ha : a ≤ d)
    (g : ℕ → ℚ) (V : Values) (hV : ∀ a ≤ q, g a ≤ (value1 V.single a : ℚ) / scale) :
    average (1 / 32) (q - d) (fun x => g (a + x)) ≤
      ((exactWindows q s V).saturatedSingle (q - d) a : ℚ) / scale := by
  refine (average_mono_range (by norm_num : (0 : ℚ) ≤ 1 / 32) (by norm_num) (q - d)
    (fun x hx => hV (a + x) (by omega))).trans ?_
  rw [exact_satSingle_eq q s V _ _ (Nat.sub_le _ _)]
  exact iter_addSingle_bounds 32 (q - d) (by decide) V.single a

theorem saturatedPair_exact_le {q s d a b : ℕ} (hd : d ≤ q) (hab : a + b ≤ d)
    (f : ℕ → ℕ → ℚ) (V : Values) (hSize : V.pair.size = 11)
    (hV : ∀ i j, i + j + (d - (a + b)) ≤ q → f i j ≤ (value2 (V.atHot (d - (a + b))) i j : ℚ) / scale) :
    pairAverage (q - d) (fun _ => 1 / 32) (fun x y => f (a + x) (b + y)) ≤
      ((exactWindows q s V).saturatedPair (d - (a + b)) (q - d) a b : ℚ) / scale := by
  refine (pairAverage_mono_triangle (fun _ => 1 / 32) (fun _ => by norm_num)
    (fun x y hxy => hV (a + x) (b + y) (by omega))).trans ?_
  rw [exact_satPair_eq q s V hSize _ _ _ _ (Nat.sub_le _ _)]
  exact iter_addPair_bounds 32 (by decide) (q - d) (V.atHot (d - (a + b))) a b

end ShrincsGolfCandidate.Bgs4.Ext2899.D180
