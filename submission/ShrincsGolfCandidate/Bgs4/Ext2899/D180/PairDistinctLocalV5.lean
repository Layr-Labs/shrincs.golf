import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairRowSoundV5

/-! Fixed-point local rows for distinct source owners. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180

open ShrincsGolfCandidate.Fable.T1.PairDP.V5
open ShrincsGolfCandidate.Fable.T1.BgsRhoTables (v5LocalTables)
open ShrincsGolfCandidate.RhoB2.V5 (exists_unique_divergesAt divergesAt_symm)
open scoped BigOperators
set_option maxRecDepth 8192

def distinctLocalTerm (W : Windows) (d hot : ℕ) (tagMatch : Prop) [Decidable tagMatch]
    (l l' : Fin 32) (v x w y : ℕ) : ℚ :=
  if tagMatch then
    if l = l' then (W.extraSingle d hot (v + w) : ℚ) / scale
    else (W.extraPair (d - v - w - x - y) d hot (v + y) (w + x) : ℚ) / scale
  else (W.extraPair (d - v - w) d hot v w : ℚ) / scale

private theorem singleProduct_scaled (n m : ℕ) (W : ℕ → ℕ → ℕ) :
    (∑ v ∈ Finset.Icc 1 n,
      (∑ w ∈ Finset.Icc 1 m, ((W v w : ℚ) / scale) * ((v5LocalTables.single m w : ℚ) / v5LocalTables.scale)) *
        ((v5LocalTables.single n v : ℚ) / v5LocalTables.scale)) =
      (countSum n (fun v => countSum m (fun w => v5LocalTables.single n v * v5LocalTables.single m w * W v w)) : ℚ) /
        (v5LocalTables.scale : ℚ) ^ 2 / scale := by
  simp only [countSum_eq, Nat.cast_sum, Nat.cast_mul, Finset.sum_div, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  ring

private theorem crossProduct_scaled (n m : ℕ) (W : ℕ → ℕ → ℕ → ℕ → ℕ) :
    (∑ v ∈ Finset.Icc 1 n, ∑ x ∈ Finset.range (n - v + 1),
      (∑ w ∈ Finset.Icc 1 m, ∑ y ∈ Finset.range (m - w + 1), ((W v x w y : ℚ) / scale) *
        ((v5LocalTables.cross m w y : ℚ) / v5LocalTables.scale)) *
        ((v5LocalTables.cross n v x : ℚ) / v5LocalTables.scale)) =
      (countSum n (fun v => countSum m (fun w => countSumZero (n - v) (fun x => countSumZero (m - w) (fun y =>
        v5LocalTables.cross n v x * v5LocalTables.cross m w y * W v x w y)))) : ℚ) /
        (v5LocalTables.scale : ℚ) ^ 2 / scale := by
  simp only [countSum_eq, countSumZero_eq, Nat.cast_sum, Nat.cast_mul, Finset.sum_div, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem uniformLeafPair_bound (F : Fin 32 → Fin 32 → ℚ) (A B : ℚ)
    (hA : ∀ l, F l l ≤ A) (hB : ∀ l l', l ≠ l' → F l l' ≤ B) :
    (∑ l : Fin 32, ∑ l' : Fin 32, F l l') / (32 * 32) ≤ (A + 31 * B) / 32 := by
  calc
    _ ≤ (∑ l : Fin 32, ∑ l' : Fin 32, if l' = l then A else B) / (32 * 32) := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun l' _ => ?_
      by_cases h : l' = l
      · subst l'
        simpa only [if_true] using hA l
      · rw [if_neg h]
        exact hB l l' (Ne.symm h)
    _ = _ := by
      have h (l : Fin 32) : (∑ l' : Fin 32, if l' = l then A else B) = A + 31 * B := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ l : l ∈ (Finset.univ : Finset (Fin 32)))]
        simp only [if_pos rfl]
        rw [Finset.sum_congr rfl (g := fun _ => B) (fun l' hl => if_neg (Finset.ne_of_mem_erase hl))]
        simp [Finset.card_erase_of_mem, nsmul_eq_mul, add_comm]
      simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

private theorem mixture_scaled (a b d : ℕ) (hd : 0 < d) :
    ((a : ℚ) / (d : ℚ) ^ 2 / scale + 31 * ((b : ℚ) / (d : ℚ) ^ 2 / scale)) / 32 ≤
      (ceilDiv (a + 31 * b) (32 * d ^ 2) : ℚ) / scale := by
  refine le_trans (b := ((a + 31 * b : ℕ) : ℚ) / ((32 * d ^ 2 : ℕ) : ℚ) / scale) ?_
    (ceilDiv_scaled _ _ (by positivity))
  apply Eq.le
  push_cast
  ring

set_option maxHeartbeats 1200000 in
/-- Bound the local average when both distinct source owners are retained. -/
theorem distinctBoth_local_row_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (q s n m hot : ℕ) (hn : Fintype.card ι = n) (hm : Fintype.card κ = m)
    (hn₀ : 0 < n) (hm₀ : 0 < m) (hnMax : n ≤ 6) (hmMax : m ≤ 6) (hq : n + m ≤ q)
    (W : Windows) (tagMatch : Prop) [Decidable tagMatch] :
    let d := n + m
    let h := if s = 0 then 0 else min hot (q - d)
    let F (l l' : Fin 32) := oneOwnerCoverageMean (ι := ι) l l' (fun v x =>
      oneOwnerCoverageMean (ι := κ) l' l (distinctLocalTerm W d h tagMatch l l' v x))
    let e := layerPairBranches v5LocalTables q s W hot n m
    (∑ l : Fin 32, ∑ l' : Fin 32, F l l') / (32 * 32) ≤
      (if tagMatch then (e.1 : ℚ) else (e.2 : ℚ)) / scale := by
  let d := n + m
  let h := if s = 0 then 0 else min hot (q - d)
  let D := v5LocalTables.scale
  let G (v w : ℕ) := W.extraSingle d h (v + w)
  let H (v x w y : ℕ) := W.extraPair (d - v - w - x - y) d h (v + y) (w + x)
  let J (v w : ℕ) := W.extraPair (d - v - w) d h v w
  let A := countSum n (fun v => countSum m (fun w => v5LocalTables.single n v * v5LocalTables.single m w * G v w))
  let B := countSum n (fun v => countSum m (fun w => countSumZero (n - v) (fun x => countSumZero (m - w) (fun y =>
    v5LocalTables.cross n v x * v5LocalTables.cross m w y * H v x w y))))
  let C := countSum n (fun v => countSum m (fun w => v5LocalTables.single n v * v5LocalTables.single m w * J v w))
  let F (l l' : Fin 32) := oneOwnerCoverageMean (ι := ι) l l' (fun v x =>
    oneOwnerCoverageMean (ι := κ) l' l (distinctLocalTerm W d h tagMatch l l' v x))
  let e := layerPairBranches v5LocalTables q s W hot n m
  have hD : 0 < D := by change 0 < 2 ^ 96; decide
  have hn10 : n ≤ 10 := hnMax.trans (by decide)
  have hm10 : m ≤ 10 := hmMax.trans (by decide)
  change (∑ l : Fin 32, ∑ l' : Fin 32, F l l') / (32 * 32) ≤ (if tagMatch then (e.1 : ℚ) else (e.2 : ℚ)) / scale
  have he : e = (ceilDiv (A + 31 * B) (32 * D ^ 2), ceilDiv C (D ^ 2)) := by
    change layerPairBranches v5LocalTables q s W hot n m = _
    rw [layerPairBranches, if_neg (by omega : ¬ (n = 0 ∨ m = 0 ∨ q < n + m)),
      if_neg (by omega : ¬ (n = 7 ∧ m = 7)), if_neg (by omega : ¬ (n = 7 ∨ m = 7))]
  rw [he]
  by_cases ht : tagMatch
  · rw [if_pos ht]
    refine (uniformLeafPair_bound F ((A : ℚ) / (D : ℚ)^2 / scale) ((B : ℚ) / (D : ℚ)^2 / scale) ?_ ?_).trans ?_
    · intro l
      change F l l ≤ (countSum n (fun v => countSum m (fun w =>
        v5LocalTables.single n v * v5LocalTables.single m w * G v w)) : ℚ) / (v5LocalTables.scale : ℚ)^2 / scale
      rw [← singleProduct_scaled n m G]
      have hTerm (v x : ℕ) : distinctLocalTerm W d h tagMatch l l v x = fun w _ => (G v w : ℚ) / scale := by
        funext w y
        simp only [distinctLocalTerm, if_pos ht, if_true, G]
      simp only [F, hTerm]
      have h := twoOwnerCoverage_single_pos_le n m hn hm l l (fun v w => (G v w : ℚ) / scale)
        (fun v w => div_nonneg (Nat.cast_nonneg (G v w)) (Nat.cast_nonneg scale)) hn10 hm10
      exact h
    · intro l l' hl
      obtain ⟨depth, hDepth, _⟩ := exists_unique_divergesAt l l' (Ne.symm hl)
      have hDepth' := (divergesAt_symm depth l' l).mp hDepth
      change F l l' ≤ (countSum n (fun v => countSum m (fun w => countSumZero (n - v) (fun x => countSumZero (m - w) (fun y =>
        v5LocalTables.cross n v x * v5LocalTables.cross m w y * H v x w y)))) : ℚ) / (v5LocalTables.scale : ℚ)^2 / scale
      rw [← crossProduct_scaled n m H]
      have hTerm (v x : ℕ) : distinctLocalTerm W d h tagMatch l l' v x = fun w y => (H v x w y : ℚ) / scale := by
        funext w y
        simp only [distinctLocalTerm, if_pos ht, if_neg hl, H]
      simp only [F, hTerm]
      have h := twoOwnerCoverage_cross_supported_le n m hn hm l l' depth depth hDepth hDepth' (fun v x w y => (H v x w y : ℚ) / scale)
        (fun v x w y => div_nonneg (Nat.cast_nonneg (H v x w y)) (Nat.cast_nonneg scale)) hn10 hm10
      exact h
    · exact mixture_scaled A B D hD
  · rw [if_neg ht]
    refine le_trans (b := ((C : ℚ) / (D : ℚ)^2 / scale)) ?_ ?_
    · have hF (l l' : Fin 32) : F l l' ≤ (C : ℚ) / (D : ℚ)^2 / scale := by
        change F l l' ≤ (countSum n (fun v => countSum m (fun w =>
          v5LocalTables.single n v * v5LocalTables.single m w * J v w)) : ℚ) / (v5LocalTables.scale : ℚ)^2 / scale
        rw [← singleProduct_scaled n m J]
        have hTerm (v x : ℕ) : distinctLocalTerm W d h tagMatch l l' v x = fun w _ => (J v w : ℚ) / scale := by
          funext w y
          simp only [distinctLocalTerm, if_neg ht, J]
        simp only [F, hTerm]
        have h := twoOwnerCoverage_single_pos_le n m hn hm l l' (fun v w => (J v w : ℚ) / scale)
          (fun v w => div_nonneg (Nat.cast_nonneg (J v w)) (Nat.cast_nonneg scale)) hn10 hm10
        exact h
      have h := uniformLeafPair_bound F _ _ (fun l => hF l l) (fun l l' _ => hF l l')
      generalize ((C : ℚ) / (D : ℚ)^2 / scale) = v at h ⊢
      exact h.trans_eq (by ring)
    · change (C : ℚ) / (D : ℚ)^2 / scale ≤ (ceilDiv C (D ^ 2) : ℚ) / scale
      rw [← Nat.cast_pow]
      exact ceilDiv_scaled C (D ^ 2) (by positivity)

end ShrincsGolfCandidate.Bgs4.Ext2899.D180
