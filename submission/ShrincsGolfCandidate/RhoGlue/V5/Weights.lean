import ShrincsGolfCandidate.RhoGlue.V5.Tables
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccCore_D180

/-! Certified probability weights used in the V5 pair evaluator. -/

namespace ShrincsGolfCandidate.RhoGlue.V5.D180

open ShrincsGolfCandidate.Bgs4.Ext2899.D180
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ (divCeil_spec)
open ShrincsGolfCandidate.RhoB2.V5
open ShrincsGolfCandidate.Fable.T1.BgsRhoTables
open scoped BigOperators

def localMass (n t count : ℕ) : ℚ := count / ((32 : ℚ) ^ n * (BGS_NK : ℚ) ^ (n + t))

private theorem localMass_raw (n t count w : ℕ)
    (h : count * SCALE_96 ≤ w * BGS_NK ^ (n + t)) :
    localMass n t count ≤ ((w : ℚ) / (32 : ℚ) ^ n) / SCALE_96 := by
  have hK : 0 < (BGS_NK : ℚ) ^ (n + t) := by unfold BGS_NK; positivity
  have hS : 0 < (SCALE_96 : ℚ) := by unfold SCALE_96; positivity
  have hq : (count : ℚ) * SCALE_96 ≤ (w : ℚ) * (BGS_NK : ℚ) ^ (n + t) := by
    exact_mod_cast h
  calc
    localMass n t count = ((count : ℚ) / (BGS_NK : ℚ) ^ (n + t)) / (32 : ℚ) ^ n := by
      rw [localMass, div_div, mul_comm ((32 : ℚ) ^ n)]
    _ ≤ ((w : ℚ) / SCALE_96) / (32 : ℚ) ^ n :=
      div_le_div_of_nonneg_right ((div_le_div_iff₀ hK hS).mpr hq) (by positivity)
    _ = ((w : ℚ) / (32 : ℚ) ^ n) / SCALE_96 := by rw [div_div, div_div, mul_comm]

private theorem localMass_round (n t count w : ℕ)
    (h : count * SCALE_96 ≤ w * BGS_NK ^ (n + t)) :
    localMass n t count ≤ (roundedWeight w (32 ^ n) : ℚ) / SCALE_96 := by
  have hr := divCeil_spec w (32 ^ n) (by positivity)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hr
  exact (localMass_raw n t count w h).trans (div_le_div_of_nonneg_right hr (by positivity))

theorem single_mass_le (n v : ℕ) (ℓ : Fin 32) (hn : n ≤ 10) (hv : 1 ≤ v) (hvn : v ≤ n) :
    localMass n 1 (locf digK n ℓ v) ≤ (v5LocalTables.single n v : ℚ) / v5LocalTables.scale := by
  rw [v5_single_eq n v (by omega) (by omega)]
  have ht := tablesSound_D180.f n v ℓ (by omega) hn hv hvn
  have he : KFold.litTab.f n v = tableOne fUbD180 n v 3 := by
    by_cases hc : v ≤ 3 <;> simp [KFold.litTab, tableOne, SCALE_96, hv, hc, hvn, hn]
  rw [card_KC, he] at ht
  exact localMass_round n 1 _ _ (by simpa only [cfg1, SCALE_96, mul_assoc, mul_comm, mul_left_comm] using ht)

theorem shared_mass_le (n v : ℕ) (ℓ : Fin 32) (hn : n ≤ 10) (hv : 1 ≤ v) (hvn : v ≤ n) :
    localMass n 2 (locf2 digK n ℓ v) ≤ (v5LocalTables.shared n v : ℚ) / v5LocalTables.scale := by
  rw [v5_shared_eq n v (by omega) (by omega)]
  have ht := tablesSound_D180.f2 n v ℓ (by omega) hn hv hvn
  have he : KFold.litTab.f2 n v = tableOne f2UbD180 n v 4 := by
    by_cases hc : v ≤ 4 <;> simp [KFold.litTab, tableOne, SCALE_96, hv, hc, hvn, hn]
  rw [card_KC, he] at ht
  exact localMass_round n 2 _ _ (by simpa only [cfg1, SCALE_96, mul_assoc, mul_comm, mul_left_comm] using ht)

private theorem foldl_max_ge (xs : List ℕ) (f : ℕ → ℕ) (x a : ℕ) (h : x ∈ xs) :
    f x ≤ xs.foldl (fun acc d => max acc (f d)) a := by
  have hacc (ys : List ℕ) (b : ℕ) : b ≤ ys.foldl (fun acc d => max acc (f d)) b := by
    induction ys generalizing b with
    | nil => exact le_rfl
    | cons y ys ih => exact (le_max_left _ _).trans (ih _)
  induction xs generalizing a with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · exact (le_max_right _ _).trans (hacc _ _)
    · exact ih _ ht

private def crossTableCheck : Bool :=
  (List.range 11).all fun n => (List.range 4).all fun v => (List.range 3).all fun x =>
    (List.range 5).all fun d =>
      if 1 ≤ v ∧ v + x ≤ 3 ∧ v + x ≤ n then
        decide (tableDepth f3UbD180 n v x d = f3Lit n v x d)
      else true

private theorem crossTable_ok : crossTableCheck = true := by decide +kernel

private theorem crossTable_eq (n v x d : ℕ) (hn : n ≤ 10) (hv : 1 ≤ v) (hx : v + x ≤ 3)
    (hnx : v + x ≤ n) (hd : d < 5) : tableDepth f3UbD180 n v x d = f3Lit n v x d := by
  have h := crossTable_ok
  unfold crossTableCheck at h
  have hn' := List.all_eq_true.mp h n (List.mem_range.mpr (by omega))
  have hv' := List.all_eq_true.mp hn' v (List.mem_range.mpr (by omega))
  have hx' := List.all_eq_true.mp hv' x (List.mem_range.mpr (by omega))
  have hd' := List.all_eq_true.mp hx' d (List.mem_range.mpr hd)
  simpa only [hv, hx, hnx, and_self, ↓reduceIte, decide_eq_true_eq] using hd'

theorem cross_mass_le (n v x : ℕ) (ℓ ℓ' : Fin 32) (d : Fin 5) (hs : divergesAt d ℓ' ℓ)
    (hn : n ≤ 10) (hv : 1 ≤ v) (hvx : v + x ≤ n) :
    localMass n 1 (locF digK n ℓ ℓ' v x) ≤ (v5LocalTables.cross n v x : ℚ) / v5LocalTables.scale := by
  rw [v5_cross_eq n v x (by omega) (by omega) (by omega) hvx]
  let w := if v + x ≤ 3 then
      (List.range 5).foldl (fun acc d => max acc (tableDepth f3UbD180 n v x d)) 0 else SCALE_96
  have ht := tablesSound_D180.F3 n v x ℓ ℓ' d hn hv hvx hs
  have he : KFold.litTab.f3 n v x d.val ≤ w := by
    by_cases hc : v + x ≤ 3
    · have hget := KFold.f3A_get n v x d.val ⟨hv, hc, hvx, hn, d.isLt⟩
      have hfold := foldl_max_ge (List.range 5) (tableDepth f3UbD180 n v x) d.val 0 (List.mem_range.mpr d.isLt)
      unfold w
      rw [if_pos hc]
      simp only [KFold.litTab, hv, hc, hvx, hn, d.isLt, and_self, ↓reduceIte]
      rw [hget, ← crossTable_eq n v x d.val hn hv hc hvx d.isLt]
      exact hfold
    · simp [w, KFold.litTab, hc, SCALE_96]
  rw [card_KC] at ht
  have h := ht.trans (Nat.mul_le_mul_left _ he)
  exact localMass_round n 1 _ _ (by
    simpa only [multinomial, cfg2, SCALE_96, mul_assoc, mul_comm, mul_left_comm, w] using h)

private theorem sum_depths (f : ℕ → ℕ) :
    (∑ d : Fin 5, f d.val) = (List.range 5).foldl (fun acc d => acc + f d) 0 := by
  simp [Fin.sum_univ_succ, List.range_succ, List.foldl_append, add_assoc]

/-- Average the local coverage count over distinct target leaves at
    a common owner, using the number of ordered pairs at each depth. -/
theorem split_mass_le (n v w : ℕ) (hn : n ≤ 10) (hv : 1 ≤ v) (hw : 1 ≤ w) (hvw : v + w ≤ n) :
    ((∑ ℓ : Fin 32, ∑ ℓ' : Fin 32, if ℓ = ℓ' then 0 else
      localMass n 2 (locJ digK n ℓ ℓ' v w)) / (32 * 31)) ≤
      (v5LocalTables.split n v w : ℚ) / v5LocalTables.scale := by
  let U (d : ℕ) := if v + w ≤ 4 then tableDepth jUbD180 n v w d else SCALE_96
  let G (d : Fin 5) := (((cfg2 n v w * U d.val : ℕ) : ℚ) / (32 : ℚ) ^ n) / SCALE_96
  have he (d : Fin 5) : KFold.litTab.j n v w d.val = U d.val := by
    by_cases h : v + w ≤ 4
    · have hget := KFold.jA_get n v w d.val ⟨hv, hw, h, hvw, hn, d.isLt⟩
      simp only [KFold.litTab, U, h, hv, hw, hvw, hn, d.isLt, and_self, ↓reduceIte]
      rw [hget]
      rfl
    · simp [KFold.litTab, U, h, SCALE_96]
  have hF (ℓ ℓ' : Fin 32) (d : Fin 5) (hd : divergesAt d ℓ' ℓ) :
      localMass n 2 (locJ digK n ℓ ℓ' v w) ≤ G d := by
    have ht := tablesSound_D180.J n v w ℓ ℓ' d hn hv hw hvw hd
    rw [card_KC, he] at ht
    exact localMass_raw n 2 _ _ (by
      simpa only [SCALE_96, mul_assoc, mul_comm, mul_left_comm] using ht)
  have hs := off_sum_le _ G hF
  refine (div_le_div_of_nonneg_right hs (by norm_num : (0 : ℚ) ≤ 32 * 31)).trans ?_
  let D := ∑ d : Fin 5, 2 ^ (4 - d.val) * U d.val
  have hD : (∑ d : Fin 5, (2 : ℚ) ^ (4 - d.val) * G d) =
      (((cfg2 n v w * D : ℕ) : ℚ) / (32 : ℚ) ^ n) / SCALE_96 := by
    simp only [D, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat, G, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hD, v5_split_eq n v w (by omega) (by omega) (by omega) hvw]
  have hsum : D = (List.range 5).foldl (fun acc d => acc + 2 ^ (4 - d) * U d) 0 :=
    sum_depths (fun d => 2 ^ (4 - d) * U d)
  change _ ≤ (roundedWeight (cfg2 n v w *
      (List.range 5).foldl (fun acc d => acc + 2 ^ (4 - d) * U d) 0) (31 * 32 ^ n) : ℚ) / SCALE_96
  rw [← hsum]
  have hr := divCeil_spec (cfg2 n v w * D) (31 * 32 ^ n) (by positivity)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hr
  calc
    _ = ((cfg2 n v w : ℚ) * D / (31 * (32 : ℚ) ^ n)) / SCALE_96 := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right hr (by positivity)

end ShrincsGolfCandidate.RhoGlue.V5.D180
