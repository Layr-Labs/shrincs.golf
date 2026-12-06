import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairLocalV5
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairSaturationV5
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairInitialAverageV5
import ShrincsGolfCandidate.Fable.T1.PairContinuationV5
import ShrincsGolfCandidate.Fable.T1.PairTagMixtureV5

/-! From normalized local expectations to fixed-point continuation rows. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180

open Occ TransitionAverage
open ShrincsGolfCandidate.RhoB2.DeBruijn
open ShrincsGolfCandidate.Fable.T1.PairDP
open ShrincsGolfCandidate.Fable.T1.PairDP.V5
open ShrincsGolfCandidate.Fable.T1.BgsRhoTables (v5LocalTables)
open scoped BigOperators
set_option maxRecDepth 8192

theorem countSum_eq (n : ℕ) (f : ℕ → ℕ) : countSum n f = ∑ i ∈ Finset.Icc 1 n, f i := by
  induction n with
  | zero => simp [countSum]
  | succ n ih =>
    unfold countSum
    rw [List.range'_concat, List.map_append, List.sum_append]
    have he : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    change countSum n f + _ = _
    rw [ih, he, Finset.sum_insert (by simp)]
    simp [Nat.add_comm]

theorem countSumZero_eq (n : ℕ) (f : ℕ → ℕ) : countSumZero n f = ∑ i ∈ Finset.range (n + 1), f i := by
  rw [countSumZero, ← RhoB1.finset_sum_range_list]

theorem ceilDiv_scaled (n d : ℕ) (hd : 0 < d) :
    (n : ℚ) / d / scale ≤ (ceilDiv n d : ℚ) / scale :=
  div_le_div_of_nonneg_right (divCeil_spec n d hd) (by positivity)

set_option maxHeartbeats 800000 in
/-- The shared and split kernels bound the local contribution to a
    nonsaturated common-owner row. -/
theorem commonOwner_local_row_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q n : ℕ) (hn : Fintype.card ι = n) (h0 : 0 < n) (hq : n ≤ q) (hc : n ≤ 10) (W : Windows) :
    let G (v : ℕ) := (W.extraSingle n 0 v : ℚ) / scale
    let H (v w : ℕ) := (W.extraPair (n - v - w) n 0 v w : ℚ) / scale
    (∑ ℓ : Fin 32, ∑ ℓ' : Fin 32, if ℓ = ℓ' then sameOwnerCoverageMean (ι := ι) ℓ ℓ (fun a _ => G a)
      else sameOwnerCoverageMean (ι := ι) ℓ ℓ' H) / (32 * 32) ≤
        (layerSharedEntry v5LocalTables q W n : ℚ) / scale := by
  let G (v : ℕ) := (W.extraSingle n 0 v : ℚ) / scale
  let H (v w : ℕ) := (W.extraPair (n - v - w) n 0 v w : ℚ) / scale
  let A := countSum n (fun v => v5LocalTables.shared n v * W.extraSingle n 0 v)
  let B := countSum n (fun v => countSum (n - v) (fun w => v5LocalTables.split n v w * W.extraPair (n - v - w) n 0 v w))
  let d := v5LocalTables.scale
  have hd : 0 < d := by change 0 < 2 ^ 96; decide
  have h := sameOwnerCoverage_supported_le (ι := ι) n hn hc G H (fun _ => by positivity) (fun _ _ => by positivity)
  refine h.trans ?_
  have heA : (∑ v ∈ Finset.Icc 1 n, G v * ((v5LocalTables.shared n v : ℚ) / d)) = (A : ℚ) / d / scale := by
    simp only [A, countSum_eq, Nat.cast_sum, Nat.cast_mul, Finset.sum_div, G]
    apply Finset.sum_congr rfl
    intro v _
    ring
  have heB : (∑ v ∈ Finset.Icc 1 n, ∑ w ∈ Finset.Icc 1 (n - v), H v w *
      ((v5LocalTables.split n v w : ℚ) / d)) = (B : ℚ) / d / scale := by
    simp only [B, countSum_eq, Nat.cast_sum, Nat.cast_mul, Finset.sum_div, H]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro w _
    ring
  change ((∑ v ∈ Finset.Icc 1 n, G v * ((v5LocalTables.shared n v : ℚ) / d)) +
    31 * (∑ v ∈ Finset.Icc 1 n, ∑ w ∈ Finset.Icc 1 (n - v), H v w * ((v5LocalTables.split n v w : ℚ) / d))) /
      32 ≤ _
  rw [heA, heB, layerSharedEntry, if_neg (by omega : ¬ (n = 0 ∨ q < n)), if_neg (by omega : n ≠ 11)]
  change _ ≤ (ceilDiv (A + 31 * B) (32 * d) : ℚ) / scale
  calc
    _ = ((A + 31 * B : ℕ) : ℚ) / ((32 * d : ℕ) : ℚ) / scale := by push_cast; ring
    _ ≤ _ := ceilDiv_scaled _ _ (by omega)

set_option maxHeartbeats 800000 in
/-- The fully saturated transition is bounded by the fixed-point windows
    at marginal `1/32`, after the next-state tag averaging. -/
theorem saturated_pair_fixed_point_le {q r s : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits)
    (p : Fin q → Owner → ℚ) (hp : ∀ a x, 0 ≤ p a x) (hTotal : ∀ a, ∑ x, p a x = 1)
    (target : Fin 2 → Owner) (V : Values) (hV : V.pair.size = 11)
    (g : ℕ → ℚ) (hg : Monotone g) (A B : ℕ → ℕ → ℚ)
    (hf₁ : ∀ b, Monotone (fun a => max (B a b) ((A a b + 3 * B a b) / 4)))
    (hf₂ : ∀ a, Monotone (fun b => max (B a b) ((A a b + 3 * B a b) / 4)))
    (hSingle : ∀ a ≤ q, g a ≤ (value1 V.single a : ℚ) / scale)
    (hmix : ∀ a b, a + b ≤ q → max (B a b) ((A a b + 3 * B a b) / 4) ≤ (value2 (V.atHot 0) a b : ℚ) / scale)
    (hBound : ∀ (owners : Fin q → Owner), (∀ a, 0 < p a (owners a)) →
      ∀ (fresh : Fin 2 → LeafRank) (seen : Fin q → PairObservation)
      (hs : ∀ a, 0 < observationMass (uniformMass LeafRank) (revealPair (fun _ => false) owners target fresh a) (seen a)),
      productMean (revealedPairLaw (fun _ => false) owners target fresh seen hs).mass (fun ys =>
        run digits r (fun a => (ys a).val) (fun i => (nextOwner (target i) (fresh i).1).val)) ≤
        observedPairValue g
          (fun l r _ => if leafTag (fresh 0).1 = leafTag (fresh 1).1 then A l r else B l r)
          target fresh (pairActive seen 0).card (pairActive seen 1).card 0) :
    let c := (exactWindows q s V).saturatedSingle q 0
    let v := (exactWindows q s V).saturatedPair 0 q 0 0
    productMean p (fun owners => run digits (r + 1) (fun a => (owners a).val) (fun i => (target i).val)) ≤
      if OwnerTransition.tag (target 0).val = OwnerTransition.tag (target 1).val then
        (mixture 32 c v : ℚ) / scale else (v : ℚ) / scale := by
  let f (a b : ℕ) := max (B a b) ((A a b + 3 * B a b) / 4)
  refine (saturated_pair_observed_le digits p hp hTotal target g hg A B hf₁ hf₂ hBound).trans ?_
  let c := value1 (iter (addSingle 32) q V.single) 0
  let v := value2 (iter (addPair 32) q (V.atHot 0)) 0 0
  have hc : average (1 / 32) q g ≤ (c : ℚ) / scale := by
    refine (average_mono_range (by norm_num) (by norm_num) q hSingle).trans ?_
    simpa only [c, zero_add, Nat.cast_ofNat] using iter_addSingle_bounds 32 q (by decide) V.single 0
  have hv : pairAverage q (fun _ => 1 / 32) f ≤ (v : ℚ) / scale := by
    refine (pairAverage_mono_triangle _ (fun _ => by norm_num) hmix).trans ?_
    simpa only [v, zero_add, Nat.cast_ofNat] using iter_addPair_bounds 32 (by decide) q (V.atHot 0) 0 0
  rw [exact_satSingle_eq q s V q 0 le_rfl, exact_satPair_eq q s V hV 0 q 0 0 le_rfl]
  change (if OwnerTransition.tag (target 0).val = OwnerTransition.tag (target 1).val then
    (average (1 / 32) q g + 31 * pairAverage q (fun _ => 1 / 32) f) / 32 else pairAverage q (fun _ => 1 / 32) f) ≤
    if OwnerTransition.tag (target 0).val = OwnerTransition.tag (target 1).val then
      (mixture 32 c v : ℚ) / scale else (v : ℚ) / scale
  split_ifs
  · calc
      _ ≤ ((c : ℚ) / scale + 31 * ((v : ℚ) / scale)) / 32 :=
        div_le_div_of_nonneg_right (add_le_add hc (mul_le_mul_of_nonneg_left hv (by norm_num))) (by norm_num)
      _ = (1 / 32 : ℚ) * ((c : ℚ) / scale) + (1 - 1 / 32) * ((v : ℚ) / scale) := by ring
      _ ≤ _ := mixture_bounds 32 c v (by decide)
  · exact hv

end ShrincsGolfCandidate.Bgs4.Ext2899.D180
