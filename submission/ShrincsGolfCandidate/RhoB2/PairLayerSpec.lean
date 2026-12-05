import ShrincsGolfCandidate.RhoB2.PairListSpec
import ShrincsGolfCandidate.RhoB2.PairKernel

/-!
# RhoB2 · Entrywise specification of `PairDP.stepLayer` and `PairDP.finish3`

Connects every entry of `PairDP.stepLayer` (with `densFor q`) and `PairDP.finish3` to the exact
rational formulas `fSame`, `fTwoTs`, `fTwoTd`, `fTwoTdSat`, `fOneATs`, `fOneATd`, `fSatSame`,
`fSatDiff`, `fTop` from `PairKernel`.
-/

namespace ShrincsGolfCandidate.RhoB2

open scoped BigOperators
open Finset
open ShrincsGolfCandidate.Fable.T1.RhoKernelsD180
open ShrincsGolfCandidate.Fable.T1.PairDP

def MatSize (M : List (List ℕ)) (a b : ℕ) : Prop :=
  M.length = a ∧ ∀ p < a, (M.getD p []).length = b

instance (M : List (List ℕ)) (a b : ℕ) : Decidable (MatSize M a b) := by
  unfold MatSize; infer_instance

/-- Concrete dimensions of `tkD180_*` (verified by `decide` in `TKShapeKernels`). -/
structure TKShape : Prop where
  S1_len : tkD180_S1_1.length = 8
  S1_row : ∀ n, 1 ≤ n → n ≤ 7 → (tkD180_S1_1.getD n []).length = n
  S1a_len : tkD180_S1a_1.length = 8
  S1a_row : ∀ n, 1 ≤ n → n ≤ 7 → (tkD180_S1a_1.getD n []).length = n
  S2_len : tkD180_S2_4.length = 11
  S2_row : ∀ n, 1 ≤ n → n ≤ 10 → (tkD180_S2_4.getD n []).length = n
  SJts_len : tkD180_SJts.length = 11
  SJts_mat : ∀ n, 1 ≤ n → n ≤ 10 →
    MatSize (tkD180_SJts.getD n []) (if n ≤ 1 then 0 else min (n - 1) 8)
      (if n ≤ 1 then 0 else min (n - 1) 8)
  SJtd_len : tkD180_SJtd.length = 11
  SJtd_mat : ∀ n, 1 ≤ n → n ≤ 10 →
    MatSize (tkD180_SJtd.getD n []) (if n ≤ 1 then 0 else min (n - 1) 8)
      (if n ≤ 1 then 0 else min (n - 1) 8)
  M_tri_len : tkD180_M_tri.length = 7
  M_tri_row : ∀ i < 7, (tkD180_M_tri.getD i []).length = 7 - i
  M_tri_cell : ∀ i < 7, ∀ j < 7 - i,
    ((tkD180_M_tri.getD i []).getD j []).length = min (2 * (i + 1) + j) 11
  Xts_tri_len : tkD180_Xts_tri.length = 7
  Xts_tri_row : ∀ i < 7, (tkD180_Xts_tri.getD i []).length = 7 - i
  Xts_tri_cell : ∀ i < 7, ∀ j < 7 - i,
    MatSize ((tkD180_Xts_tri.getD i []).getD j [])
      (min (2 * (i + 1) + j - 1) 8) (min (2 * (i + 1) + j - 1) 8)
  Xtd_tri_len : tkD180_Xtd_tri.length = 7
  Xtd_tri_row : ∀ i < 7, (tkD180_Xtd_tri.getD i []).length = 7 - i
  Xtd_tri_cell : ∀ i < 7, ∀ j < 7 - i,
    MatSize ((tkD180_Xtd_tri.getD i []).getD j [])
      (min (2 * (i + 1) + j - 1) 8) (min (2 * (i + 1) + j - 1) 8)
  P11_tri_len : tkD180_P11_tri.length = 7
  P11_tri_row : ∀ i < 7, (tkD180_P11_tri.getD i []).length = 7 - i
  P11_tri_cell : ∀ i < 7, ∀ j < 7 - i,
    MatSize ((tkD180_P11_tri.getD i []).getD j []) (i + 1) (i + 1 + j)
  XAs_len : tkD180_XAs.length = 8
  XAs_mat : ∀ n, 1 ≤ n → n ≤ 7 → MatSize (tkD180_XAs.getD n []) n n
  XAd_len : tkD180_XAd.length = 8
  XAd_mat : ∀ n, 1 ≤ n → n ≤ 7 → MatSize (tkD180_XAd.getD n []) n n

section Helpers

theorem min_scale_divCeil_ge {a b : ℕ} {x : ℚ} (hb : 0 < b) (hS : x ≤ (SCALE_DP : ℚ))
    (hx : x ≤ (a : ℚ) / (b : ℚ)) :
    x ≤ ((min SCALE_DP (divCeil a b) : ℕ) : ℚ) := by
  by_cases h : divCeil a b ≤ SCALE_DP
  · rw [min_eq_right h]
    exact hx.trans (divCeil_ge a b hb)
  · rw [min_eq_left (by omega)]
    exact hS

theorem length_iter_step1 (w : ℕ) (V : List ℕ) (hV : V.length = 12) :
    ∀ n : ℕ, (iter (step1 w) n V).length = 12
  | 0 => hV
  | n + 1 => by
    have : iter (step1 w) (n + 1) V = iter (step1 w) n (step1 w V) := rfl
    rw [this, length_iter_step1 w (step1 w V) (by rw [length_step1, hV]) n]

theorem Sq_iter_step2 (w : ℕ) {M : List (List ℕ)} (hM : Sq 9 M) :
    ∀ n : ℕ, Sq 9 (iter (step2 w) n M)
  | 0 => hM
  | n + 1 => by
    have : iter (step2 w) (n + 1) M = iter (step2 w) n (step2 w M) := rfl
    rw [this]
    exact Sq_iter_step2 w (Sq_step2 w hM) n

theorem Sq_getD_scanRemTd (q k : ℕ) {V : List (List ℕ)} (hV : Sq 9 V)
    {n : ℕ} (hn : n ≤ min q k) : Sq 9 ((scanRemTd q k V).getD n []) := by
  unfold scanRemTd
  change Sq 9 ((scanRemTd.go k q 0 (tdPrefix V 0) []).getD n [])
  rw [getD_scanRemTd_go V k q 0 [] n, if_pos hn, Nat.zero_add]
  exact Sq_tdPrefix hV _

private theorem getD_map_range {α : Type} (n k : ℕ) (f : ℕ → α) (d : α) (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

private theorem getD_map_range' {α : Type} (s n k : ℕ) (f : ℕ → α) (d : α) (hk : k < n) :
    ((List.range' s n).map f).getD k d = f (s + k) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' hk]
  simp

private theorem sum_range_shift (N : ℕ) (g : ℕ → ℚ) :
    (∑ i ∈ range N, g (i + 1)) = ∑ v ∈ Ico 1 (N + 1), g v := by
  rw [← Nat.Ico_zero_eq_range]
  have h := Finset.sum_Ico_add' g 0 N 1
  simp only [Nat.zero_add] at h
  exact h

private theorem row_len_map_tri (fn : ℕ → ℕ → ℕ) (k : ℕ) (hk : k < 7) :
    (((List.range 7).map fun i => (List.range (7 - i)).map (fn i)).getD k []).length = 7 - k := by
  rw [getD_map_range 7 k _ [] hk]; simp

private theorem B96_pos : 0 < B96 := by unfold B96; norm_num
private theorem B96sq_pos : 0 < B96sq := by unfold B96sq; norm_num

private theorem dot11_eq (row : List ℕ) (hrow : row.length ≤ 11) (W : List ℕ) (hW : W.length = 12)
    (g : ℕ → ℚ) (hg : ∀ v, v ≤ 11 → (W.getD v 0 : ℚ) = g v) :
    ((dot row (W.drop 1) : ℕ) : ℚ) =
      ∑ v ∈ Ico 1 12, ((row.getD (v - 1) 0 : ℕ) : ℚ) * g v := by
  have hd : (W.drop 1).length = 11 := by rw [List.length_drop, hW]
  rw [dot_eq_range row (W.drop 1) 11 (by omega) hrow]
  push_cast
  have hshift : (∑ i ∈ range 11, ((row.getD i 0 : ℕ) : ℚ) * ((W.drop 1).getD i 0 : ℚ)) =
      ∑ v ∈ Ico 1 12, ((row.getD (v - 1) 0 : ℕ) : ℚ) * ((W.getD v 0 : ℕ) : ℚ) := by
    rw [show (12 : ℕ) = 11 + 1 by omega, ← sum_range_shift 11]
    apply Finset.sum_congr rfl; intro i _
    rw [getD_drop, Nat.add_comm 1 i]
    simp
  rw [hshift]
  apply Finset.sum_congr rfl; intro v hv
  have hv' := Finset.mem_Ico.mp hv
  rw [hg v (by omega)]

private theorem dot2_11_Ico (K : List (List ℕ)) (N1 N2 : ℕ)
    (hmat : MatSize K N1 N2) (h1 : N1 ≤ 8) (h2 : N2 ≤ 8)
    (W : List (List ℕ)) (hW : Sq 9 W) (M : ℕ → ℕ → ℚ)
    (hM : ∀ p r, p ≤ 8 → r ≤ 8 → ((W.getD p []).getD r 0 : ℚ) = M p r) :
    ((dot2_11 K W : ℕ) : ℚ) =
      ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9,
        (((K.getD (p - 1) []).getD (r - 1) 0 : ℕ) : ℚ) * M p r := by
  rw [dot2_11_eq K W N1 N2 hmat.1 hmat.2 hW h1 h2]
  push_cast
  have hpad : (∑ p ∈ range N1, ∑ r ∈ range N2,
      ((K.getD p []).getD r 0 : ℚ) * ((W.getD (p + 1) []).getD (r + 1) 0 : ℚ)) =
      ∑ p ∈ range 8, ∑ r ∈ range 8,
        ((K.getD p []).getD r 0 : ℚ) * ((W.getD (p + 1) []).getD (r + 1) 0 : ℚ) := by
    trans ∑ p ∈ range N1, ∑ r ∈ range 8,
        ((K.getD p []).getD r 0 : ℚ) * ((W.getD (p + 1) []).getD (r + 1) 0 : ℚ)
    · apply Finset.sum_congr rfl; intro p hp
      have hp' := Finset.mem_range.mp hp
      apply Finset.sum_subset (Finset.range_subset_range.mpr h2)
      intro r hr hnr
      have hr' := Finset.mem_range.mp hr
      have hge : N2 ≤ r := by by_contra hlt; exact hnr (Finset.mem_range.mpr (by omega))
      have hrlen := hmat.2 p hp'
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp
    · apply Finset.sum_subset (Finset.range_subset_range.mpr h1)
      intro p hp hnp
      have hp' := Finset.mem_range.mp hp
      have hge : N1 ≤ p := by by_contra hlt; exact hnp (Finset.mem_range.mpr (by omega))
      apply Finset.sum_eq_zero; intro r _
      rw [List.getD_eq_getElem?_getD (l := K), List.getElem?_eq_none (by rw [hmat.1]; exact hge)]
      simp
  rw [hpad, show (9 : ℕ) = 8 + 1 by omega, ← sum_range_shift 8]
  apply Finset.sum_congr rfl; intro p hp
  have hp' := Finset.mem_range.mp hp
  rw [← sum_range_shift 8]
  apply Finset.sum_congr rfl; intro r hr
  have hr' := Finset.mem_range.mp hr
  have heq : ((W.getD (p + 1) []).getD (r + 1) 0 : ℚ) = M (p + 1) (r + 1) :=
    hM (p + 1) (r + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel]
  rw [heq]

private theorem dot2_10_Ico (K : List (List ℕ)) (N : ℕ)
    (hmat : MatSize K N N) (hN : N ≤ 8)
    (W : List (List ℕ)) (hW : Sq 9 W) (M : ℕ → ℕ → ℚ)
    (hM : ∀ p r, p ≤ 8 → r ≤ 8 → ((W.getD p []).getD r 0 : ℚ) = M p r) :
    ((dot2_10 K W : ℕ) : ℚ) =
      ∑ p ∈ Ico 1 9, ∑ r ∈ range 9,
        (((K.getD (p - 1) []).getD r 0 : ℕ) : ℚ) * M p r := by
  rw [dot2_10_eq K W N N hmat.1 hmat.2 hW hN (by omega)]
  push_cast
  have hpad : (∑ p ∈ range N, ∑ r ∈ range N,
      ((K.getD p []).getD r 0 : ℚ) * ((W.getD (p + 1) []).getD r 0 : ℚ)) =
      ∑ p ∈ range 8, ∑ r ∈ range 9,
        ((K.getD p []).getD r 0 : ℚ) * ((W.getD (p + 1) []).getD r 0 : ℚ) := by
    trans ∑ p ∈ range N, ∑ r ∈ range 9,
        ((K.getD p []).getD r 0 : ℚ) * ((W.getD (p + 1) []).getD r 0 : ℚ)
    · apply Finset.sum_congr rfl; intro p hp
      have hp' := Finset.mem_range.mp hp
      apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
      intro r hr hnr
      have hr' := Finset.mem_range.mp hr
      have hge : N ≤ r := by by_contra hlt; exact hnr (Finset.mem_range.mpr (by omega))
      have hrlen := hmat.2 p hp'
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp
    · apply Finset.sum_subset (Finset.range_subset_range.mpr hN)
      intro p hp hnp
      have hp' := Finset.mem_range.mp hp
      have hge : N ≤ p := by by_contra hlt; exact hnp (Finset.mem_range.mpr (by omega))
      apply Finset.sum_eq_zero; intro r _
      rw [List.getD_eq_getElem?_getD (l := K), List.getElem?_eq_none (by rw [hmat.1]; exact hge)]
      simp
  rw [hpad, show (9 : ℕ) = 8 + 1 by omega, ← sum_range_shift 8]
  apply Finset.sum_congr rfl; intro p hp
  have hp' := Finset.mem_range.mp hp
  apply Finset.sum_congr rfl; intro r hr
  have hr' := Finset.mem_range.mp hr
  have heq : ((W.getD (p + 1) []).getD r 0 : ℚ) = M (p + 1) r :=
    hM (p + 1) r (by omega) (by omega)
  simp only [Nat.add_sub_cancel]
  rw [heq]

private theorem dotS1Td_Ico (s1 : List ℕ) (N : ℕ) (hs1 : s1.length = N) (hN : N ≤ 7)
    (Wts Wtd : List (List ℕ)) (hWts : Sq 9 Wts) (hWtd : Sq 9 Wtd) (Mts Mtd : ℕ → ℕ → ℚ)
    (hMts : ∀ p r, p ≤ 8 → r ≤ 8 → ((Wts.getD p []).getD r 0 : ℚ) = Mts p r)
    (hMtd : ∀ p r, p ≤ 8 → r ≤ 8 → ((Wtd.getD p []).getD r 0 : ℚ) = Mtd p r) :
    ((dotS1Td s1 Wts Wtd : ℕ) : ℚ) =
      ∑ p ∈ Ico 1 8, ((s1.getD (p - 1) 0 : ℕ) : ℚ) * (Mts p 0 + 3 * Mtd p 0) := by
  rw [dotS1Td_eq s1 Wts Wtd N hs1 hWts.1 hWtd.1 (by omega)]
  push_cast
  have hpad : (∑ j ∈ range N, ((s1.getD j 0 : ℕ) : ℚ) *
      (((Wts.getD (j + 1) []).getD 0 0 : ℚ) + 3 * ((Wtd.getD (j + 1) []).getD 0 0 : ℚ))) =
      ∑ j ∈ range 7, ((s1.getD j 0 : ℕ) : ℚ) *
        (((Wts.getD (j + 1) []).getD 0 0 : ℚ) + 3 * ((Wtd.getD (j + 1) []).getD 0 0 : ℚ)) := by
    apply Finset.sum_subset (Finset.range_subset_range.mpr hN)
    intro j hj hnj
    have hj' := Finset.mem_range.mp hj
    have hge : N ≤ j := by by_contra hlt; exact hnj (Finset.mem_range.mpr (by omega))
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp
  rw [hpad, show (8 : ℕ) = 7 + 1 by omega, ← sum_range_shift 7]
  apply Finset.sum_congr rfl; intro p hp
  have hp' := Finset.mem_range.mp hp
  have e1 := hMts (p + 1) 0 (by omega) (by omega)
  have e2 := hMtd (p + 1) 0 (by omega) (by omega)
  simp only [Nat.add_sub_cancel]
  rw [e1, e2]

end Helpers

section DensSpec

theorem densVs_getD (q n : ℕ) (hn : n ≤ 10) :
    (((densFor q).1.getD n 1 : ℕ) : ℚ) = 128 * 32 ^ n * scB96 * 128 ^ (q - n) := by
  unfold densFor
  dsimp only
  rw [getD_map_range 11 n _ 1 (by omega)]
  unfold scB96
  push_cast
  ring

theorem densTs_getD (q i j : ℕ) (hi : i < 7) (hj : j < 7 - i) (hrem : 2 * (i + 1) + j ≤ q) :
    ((((densFor q).2.1.getD i []).getD j 1 : ℕ) : ℚ) =
      128 * 32 ^ (2 * (i + 1) + j) * scB96 ^ 2 * 128 ^ (q - (2 * (i + 1) + j)) := by
  unfold densFor
  dsimp only
  rw [getD_map_range 7 i _ [] hi, getD_map_range (7 - i) j _ 1 hj, if_pos hrem]
  push_cast; rw [scB96sq_eq]

theorem densTd_getD (q i j : ℕ) (hi : i < 7) (hj : j < 7 - i) (hrem : 2 * (i + 1) + j ≤ q) :
    ((((densFor q).2.2.1.getD i []).getD j 1 : ℕ) : ℚ) =
      4 * 32 ^ (2 * (i + 1) + j) * scB96 ^ 2 *
        (32 ^ min (q - (2 * (i + 1) + j)) 12 * 124 ^ (q - (2 * (i + 1) + j) - min (q - (2 * (i + 1) + j)) 12)) := by
  unfold densFor
  dsimp only
  rw [getD_map_range 7 i _ [] hi, getD_map_range (7 - i) j _ 1 hj, if_pos hrem]
  push_cast; rw [scB96sq_eq]

theorem dens32_getD (q i j : ℕ) (hi : i < 7) (hj : j < 7 - i) (hrem : 2 * (i + 1) + j ≤ q) :
    ((((densFor q).2.2.2.1.getD i []).getD j 1 : ℕ) : ℚ) =
      4 * 32 ^ (2 * (i + 1) + j) * scB96 ^ 2 * 32 ^ (q - (2 * (i + 1) + j)) := by
  unfold densFor
  dsimp only
  rw [getD_map_range 7 i _ [] hi, getD_map_range (7 - i) j _ 1 hj, if_pos hrem]
  push_cast; rw [scB96sq_eq]

theorem densB8_getD (q i : ℕ) (hi : i < 7) :
    (((densFor q).2.2.2.2.1.getD i 1 : ℕ) : ℚ) = 32 ^ (i + 1) * scB96 * 32 ^ (q - (i + 1)) := by
  unfold densFor
  dsimp only
  rw [getD_map_range 7 i _ 1 hi]
  unfold scB96
  push_cast
  ring

theorem denSat_eq (q : ℕ) : (((densFor q).2.2.2.2.2 : ℕ) : ℚ) = 32 ^ q := by
  unfold densFor
  dsimp only
  push_cast
  ring

theorem densVs_pos (q n : ℕ) (hn : n ≤ 10) : 0 < (densFor q).1.getD n 1 := by
  have := B96_pos
  unfold densFor; dsimp only; rw [getD_map_range 11 n _ 1 (by omega)]; positivity

theorem densTs_pos (q i j : ℕ) (hi : i < 7) (hj : j < 7 - i) :
    0 < ((densFor q).2.1.getD i []).getD j 1 := by
  have := B96sq_pos
  unfold densFor; dsimp only; rw [getD_map_range 7 i _ [] hi, getD_map_range (7 - i) j _ 1 hj]
  split_ifs <;> positivity

theorem densTd_pos (q i j : ℕ) (hi : i < 7) (hj : j < 7 - i) :
    0 < ((densFor q).2.2.1.getD i []).getD j 1 := by
  have := B96sq_pos
  unfold densFor; dsimp only; rw [getD_map_range 7 i _ [] hi, getD_map_range (7 - i) j _ 1 hj]
  split_ifs <;> positivity

theorem dens32_pos (q i j : ℕ) (hi : i < 7) (hj : j < 7 - i) :
    0 < ((densFor q).2.2.2.1.getD i []).getD j 1 := by
  have := B96sq_pos
  unfold densFor; dsimp only; rw [getD_map_range 7 i _ [] hi, getD_map_range (7 - i) j _ 1 hj]
  split_ifs <;> positivity

theorem densB8_pos (q i : ℕ) (hi : i < 7) : 0 < (densFor q).2.2.2.2.1.getD i 1 := by
  have := B96_pos
  unfold densFor; dsimp only; rw [getD_map_range 7 i _ 1 hi]; positivity

theorem denSat_pos (q : ℕ) : 0 < (densFor q).2.2.2.2.2 := by
  unfold densFor; dsimp only; positivity

end DensSpec

section StepLayerSpec

/-- Raw numerator components of `stepLayer q ... st` (before `min SCALE_DP (divCeil num den)`). -/
structure StValidShape (Vs : List ℕ) (Vts Vtd VtdSat : List (List ℕ)) : Prop where
  vs_len : Vs.length = 12
  vts_sq : Sq 9 Vts
  vtd_sq : Sq 9 Vtd
  vtdSat_sq : Sq 9 VtdSat

theorem stepLayer_shape (q : ℕ) (dVs : List ℕ) (dTs dTd d32 : List (List ℕ))
    (dB8 : List ℕ) (dSat : ℕ)
    (st : List ℕ × List (List ℕ) × List (List ℕ) × List (List ℕ)) :
    let (nVs, nVts, nVtd, nVtdSat) := stepLayer q dVs dTs dTd d32 dB8 dSat st
    StValidShape nVs nVts nVtd nVtdSat := by
  rcases st with ⟨Vs, Vts, Vtd, VtdSat⟩
  dsimp only [stepLayer]
  exact ⟨by simp,
    Sq_mkSym9 _ _ _ (by simp) (row_len_map_tri _),
    Sq_mkSym9 _ _ _ (by simp) (row_len_map_tri _),
    Sq_mkSym9 _ _ _ (by simp) (row_len_map_tri _)⟩

theorem stepLayer_symm (q : ℕ) (dVs : List ℕ) (dTs dTd d32 : List (List ℕ))
    (dB8 : List ℕ) (dSat : ℕ)
    (st : List ℕ × List (List ℕ) × List (List ℕ) × List (List ℕ)) :
    let (_, nVts, nVtd, nVtdSat) := stepLayer q dVs dTs dTd d32 dB8 dSat st
    Symm2 (mfun8 nVts) ∧ Symm2 (mfun8 nVtd) ∧ Symm2 (mfun8 nVtdSat) := by
  rcases st with ⟨Vs, Vts, Vtd, VtdSat⟩
  dsimp only [stepLayer]
  exact ⟨mfun8_mkSym9_symm _ _ _ (by simp) (row_len_map_tri _),
    mfun8_mkSym9_symm _ _ _ (by simp) (row_len_map_tri _),
    mfun8_mkSym9_symm _ _ _ (by simp) (row_len_map_tri _)⟩

theorem stepLayer_zero_bounds (q : ℕ) (dVs : List ℕ) (dTs dTd d32 : List (List ℕ))
    (dB8 : List ℕ) (dSat : ℕ)
    (st : List ℕ × List (List ℕ) × List (List ℕ) × List (List ℕ)) :
    let (nVs, nVts, nVtd, nVtdSat) := stepLayer q dVs dTs dTd d32 dB8 dSat st
    vfun11 nVs 0 = 0 ∧
    (∀ c, mfun8 nVts 0 c = 0 ∧ mfun8 nVts c 0 = 0) ∧
    (∀ c, mfun8 nVtd 0 c = 0 ∧ mfun8 nVtd c 0 = 0) ∧
    (∀ c, mfun8 nVtdSat 0 c = 0 ∧ mfun8 nVtdSat c 0 = 0) := by
  rcases st with ⟨Vs, Vts, Vtd, VtdSat⟩
  dsimp only [stepLayer]
  have hmk : ∀ rows7 b8 v88 c,
      mfun8 (mkSym9 rows7 b8 v88) 0 c = 0 ∧ mfun8 (mkSym9 rows7 b8 v88) c 0 = 0 := by
    intro rows7 b8 v88 c
    simp only [mfun8, Nat.zero_min]
    rw [getD_mkSym9_zero_left, getD_mkSym9_zero_right rows7 b8 v88 ⟨min c 8, by omega⟩]
    simp
  refine ⟨by simp [vfun11], hmk _ _ _, hmk _ _ _, hmk _ _ _⟩

theorem stepLayer_le_scale (q : ℕ) (dVs : List ℕ) (dTs dTd d32 : List (List ℕ))
    (dB8 : List ℕ) (dSat : ℕ)
    (st : List ℕ × List (List ℕ) × List (List ℕ) × List (List ℕ)) :
    let (nVs, nVts, nVtd, nVtdSat) := stepLayer q dVs dTs dTd d32 dB8 dSat st
    (∀ c, vfun11 nVs c ≤ (SCALE_DP : ℚ)) ∧
    (∀ c1 c2, mfun8 nVts c1 c2 ≤ (SCALE_DP : ℚ)) ∧
    (∀ c1 c2, mfun8 nVtd c1 c2 ≤ (SCALE_DP : ℚ)) ∧
    (∀ c1 c2, mfun8 nVtdSat c1 c2 ≤ (SCALE_DP : ℚ)) := by
  rcases st with ⟨Vs, Vts, Vtd, VtdSat⟩
  have hnat_vs : ∀ c, (stepLayer q dVs dTs dTd d32 dB8 dSat (Vs, Vts, Vtd, VtdSat)).1.getD (min c 11) 0 ≤ SCALE_DP := by
    intro c
    have hc : min c 11 ≤ 11 := Nat.min_le_right c 11
    dsimp only [stepLayer]
    rw [List.cons_append]
    rcases (by omega : min c 11 = 0 ∨ (1 ≤ min c 11 ∧ min c 11 ≤ 10) ∨ min c 11 = 11) with
      h0 | ⟨h1, h10⟩ | h11
    · rw [h0, List.getD_cons_zero]; omega
    · obtain ⟨k, hk⟩ : ∃ k, min c 11 = k + 1 ∧ k < 10 := ⟨min c 11 - 1, by omega, by omega⟩
      rw [hk.1, List.getD_cons_succ, getD_append_lt _ _ _ _ (by simp; omega),
        getD_map_range' 1 10 k _ 0 hk.2]
      split_ifs <;> omega
    · rw [h11, List.getD_cons_succ, getD_append_ge _ _ _ _ (by simp)]
      simp only [List.length_map, List.length_range', show 10 - 10 = 0 by omega, List.getD_cons_zero]
      split_ifs <;> omega
  have hmk_le : ∀ (rows7 : List (List ℕ)) (b8 : List ℕ) (v88 : ℕ),
      (∀ i < 7, (rows7.getD i []).length = 7 - i) → b8.length = 7 →
      (∀ i < 7, ∀ j < 7 - i, (rows7.getD i []).getD j 0 ≤ SCALE_DP) →
      (∀ i < 7, b8.getD i 0 ≤ SCALE_DP) → v88 ≤ SCALE_DP →
      ∀ c1 c2, mfun8 (mkSym9 rows7 b8 v88) c1 c2 ≤ (SCALE_DP : ℚ) := by
    intro rows7 b8 v88 hrow hb8 hrows hb8le hv88 c1 c2
    unfold mfun8
    have hnat : ((mkSym9 rows7 b8 v88).getD (min c1 8) []).getD (min c2 8) 0 ≤ SCALE_DP := by
      set a := min c1 8
      set b := min c2 8
      have ha8 : a ≤ 8 := Nat.min_le_right _ _
      have hb8' : b ≤ 8 := Nat.min_le_right _ _
      by_cases ha0 : a = 0
      · rw [ha0, getD_mkSym9_zero_left]; omega
      by_cases hb0 : b = 0
      · rw [hb0, getD_mkSym9_zero_right rows7 b8 v88 ⟨a, by omega⟩]; omega
      by_cases ha8' : a = 8
      · rw [ha8']
        by_cases hb8'' : b = 8
        · rw [hb8'', getD_mkSym9_88 rows7 b8 v88 hb8]; exact hv88
        · obtain ⟨k, hk⟩ : ∃ k, b = k + 1 ∧ k < 7 := ⟨b - 1, by omega, by omega⟩
          rw [hk.1, getD_mkSym9_b8_left rows7 b8 v88 hb8 ⟨k, hk.2⟩]; exact hb8le k hk.2
      by_cases hb8'' : b = 8
      · rw [hb8'']
        obtain ⟨k, hk⟩ : ∃ k, a = k + 1 ∧ k < 7 := ⟨a - 1, by omega, by omega⟩
        rw [hk.1, getD_mkSym9_b8_right rows7 b8 v88 hrow ⟨k, hk.2⟩]; exact hb8le k hk.2
      by_cases hab : a ≤ b
      · rw [getD_mkSym9_tri rows7 b8 v88 hrow (by omega) hab (by omega)]
        exact hrows (a - 1) (by omega) (b - a) (by omega)
      · have hsym := mfun8_mkSym9_symm rows7 b8 v88 hb8 hrow a b
        simp only [mfun8, min_eq_left ha8, min_eq_left hb8'] at hsym
        have heq : ((mkSym9 rows7 b8 v88).getD a []).getD b 0 =
            ((mkSym9 rows7 b8 v88).getD b []).getD a 0 := by exact_mod_cast hsym
        rw [heq, getD_mkSym9_tri rows7 b8 v88 hrow (by omega) (by omega) (by omega)]
        exact hrows (b - 1) (by omega) (a - b) (by omega)
    exact_mod_cast hnat
  refine ⟨fun c => by
      have h := hnat_vs c
      dsimp only [stepLayer] at h
      unfold vfun11
      exact_mod_cast h, ?_, ?_, ?_⟩
  · dsimp only [stepLayer]
    apply hmk_le _ _ _ (row_len_map_tri _) (by simp)
    · intro i hi j hj; rw [getD_map_range 7 i _ [] hi, getD_map_range (7 - i) j _ 0 hj]
      split_ifs <;> omega
    · intro i hi; rw [getD_map_range 7 i _ 0 hi]; split_ifs <;> omega
    · split_ifs <;> omega
  · dsimp only [stepLayer]
    apply hmk_le _ _ _ (row_len_map_tri _) (by simp)
    · intro i hi j hj; rw [getD_map_range 7 i _ [] hi, getD_map_range (7 - i) j _ 0 hj]
      split_ifs <;> omega
    · intro i hi; rw [getD_map_range 7 i _ 0 hi]; split_ifs <;> omega
    · split_ifs <;> omega
  · dsimp only [stepLayer]
    apply hmk_le _ _ _ (row_len_map_tri _) (by simp)
    · intro i hi j hj; rw [getD_map_range 7 i _ [] hi, getD_map_range (7 - i) j _ 0 hj]
      split_ifs <;> omega
    · intro i hi; rw [getD_map_range 7 i _ 0 hi]; split_ifs <;> omega
    · split_ifs <;> omega

-- Exact per-entry rational lower bounds on `stepLayer q` using `densFor q`.
section EntryBounds

variable (q : ℕ)
variable {Vs : List ℕ} {Vts Vtd VtdSat : List (List ℕ)}

private theorem sat_numerators (hSt : StValidShape Vs Vts Vtd VtdSat) :
    let gs := vfun11 Vs
    let gts := mfun8 Vts
    let gtdSat := mfun8 VtdSat
    let w1sat := wins (step1 31) q 7 Vs
    let w2tss := wins (step2 30) q 7 Vts
    let w2tdss := wins (step2 30) q 7 VtdSat
    (((w1sat.headD []).headD 0 : ℕ) : ℚ) = (op1 31)^[q] gs 0 ∧
    ((((w2tss.headD []).headD []).headD 0 : ℕ) : ℚ) = (op2 30)^[q] gts 0 0 ∧
    ((((w2tdss.headD []).headD []).headD 0 : ℕ) : ℚ) = (op2 30)^[q] gtdSat 0 0 := by
  have hw1 : (wins (step1 31) q 7 Vs).headD [] = iter (step1 31) q Vs := by
    rw [List.headD_eq_getD, getD_wins (step1 31) [] q 7 Vs 0 (by omega)]; rfl
  have hw2 : (wins (step2 30) q 7 Vts).headD [] = iter (step2 30) q Vts := by
    rw [List.headD_eq_getD, getD_wins (step2 30) [] q 7 Vts 0 (by omega)]; rfl
  have hw3 : (wins (step2 30) q 7 VtdSat).headD [] = iter (step2 30) q VtdSat := by
    rw [List.headD_eq_getD, getD_wins (step2 30) [] q 7 VtdSat 0 (by omega)]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hw1, List.headD_eq_getD, ← vfun11_eq _ (by omega : 0 ≤ 11),
      vfun11_iter_step1 31 Vs hSt.vs_len q 0]
    norm_num
  · rw [hw2, List.headD_eq_getD, List.headD_eq_getD, ← mfun8_eq _ (by omega) (by omega),
      mfun8_iter_step2 30 hSt.vts_sq q 0 0]
    norm_num
  · rw [hw3, List.headD_eq_getD, List.headD_eq_getD, ← mfun8_eq _ (by omega) (by omega),
      mfun8_iter_step2 30 hSt.vtdSat_sq q 0 0]
    norm_num

theorem stepLayer_vs_mid_ge (hSh : TKShape) (hSt : StValidShape Vs Vts Vtd VtdSat)
    {n : ℕ} (hn1 : 1 ≤ n) (hn10 : n ≤ 10) (hnq : n ≤ q)
    (hSc : fSame (q - n) n (vfun11 Vs) (mfun8 Vts) (mfun8 Vtd) /
      (128 * 32 ^ n * scB96 * 128 ^ (q - n)) ≤ (SCALE_DP : ℚ)) :
    let (dVs, dTs, dTd, d32, dB8, dSat) := densFor q
    let nVs := (stepLayer q dVs dTs dTd d32 dB8 dSat (Vs, Vts, Vtd, VtdSat)).1
    fSame (q - n) n (vfun11 Vs) (mfun8 Vts) (mfun8 Vtd) /
      (128 * 32 ^ n * scB96 * 128 ^ (q - n)) ≤ vfun11 nVs n := by
  dsimp only [densFor, stepLayer]
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 ∧ k < 10 := ⟨n - 1, by omega, by omega⟩
  rw [vfun11_eq _ (by omega : n ≤ 11), List.cons_append]
  have hcell : (List.map (fun n => if n ≤ min q 10 then
      min SCALE_DP (divCeil
        (dot (tkD180_S2_4.getD n []) (List.drop 1 ((wins (step1 127) q 14 Vs).getD n [])) +
          (dot2_11 (tkD180_SJts.getD n []) ((wins (step2 126) q 14 Vts).getD n []) +
            dot2_11 (tkD180_SJtd.getD n []) ((wins (step2 126) q 14 Vtd).getD n [])))
        ((List.map (fun n => 128 * 32 ^ n * B96 * 128 ^ (q - n)) (List.range 11)).getD n 1))
      else 0) (List.range' 1 10) ++
        [if 11 ≤ q then
          min SCALE_DP (divCeil
            (((wins (step1 31) q 7 Vs).headD []).headD 0 +
              7 * (((wins (step2 30) q 7 Vts).headD []).headD []).headD 0 +
              24 * (((wins (step2 30) q 7 VtdSat).headD []).headD []).headD 0)
            (32 * 32 ^ q))
        else 0]).getD (n - 1) 0 =
      min SCALE_DP (divCeil
        (dot (tkD180_S2_4.getD n []) (List.drop 1 ((wins (step1 127) q 14 Vs).getD n [])) +
          (dot2_11 (tkD180_SJts.getD n []) ((wins (step2 126) q 14 Vts).getD n []) +
            dot2_11 (tkD180_SJtd.getD n []) ((wins (step2 126) q 14 Vtd).getD n [])))
        ((List.map (fun n => 128 * 32 ^ n * B96 * 128 ^ (q - n)) (List.range 11)).getD n 1)) := by
    rw [show n - 1 = k by omega, getD_append_lt _ _ _ _ (by simp; omega),
      getD_map_range' 1 10 k _ 0 hk.2, show 1 + k = n by omega, if_pos (by omega)]
  have hn_lt : n = (n - 1) + 1 := by omega
  conv_rhs => rw [hn_lt, List.getD_cons_succ, hcell]
  have hden : ((((List.range 11).map (fun n => 128 * 32 ^ n * B96 * 128 ^ (q - n))).getD n 1 : ℕ) : ℚ) =
      128 * 32 ^ n * scB96 * 128 ^ (q - n) := by
    rw [getD_map_range 11 n _ 1 (by omega)]; unfold scB96; push_cast; ring
  have hden_pos : 0 < ((List.range 11).map (fun n => 128 * 32 ^ n * B96 * 128 ^ (q - n))).getD n 1 := by
    have := B96_pos
    rw [getD_map_range 11 n _ 1 (by omega)]; positivity
  refine min_scale_divCeil_ge hden_pos hSc ?_
  rw [Nat.cast_add, hden]
  apply le_of_eq
  congr 1
  have hw1 : (wins (step1 127) q 14 Vs).getD n [] = iter (step1 127) (q - n) Vs :=
    getD_wins _ _ _ _ _ n (by omega)
  have hw1_len : ((wins (step1 127) q 14 Vs).getD n []).length = 12 := by
    rw [hw1]; exact length_iter_step1 127 Vs hSt.vs_len (q - n)
  have hS2 : ((dot (tkD180_S2_4.getD n []) (((wins (step1 127) q 14 Vs).getD n []).drop 1) : ℕ) : ℚ) =
      ∑ v ∈ Ico 1 12, kS2_4 n v * (op1 127)^[q - n] (vfun11 Vs) v := by
    refine dot11_eq _ (by rw [hSh.S2_row n hn1 hn10]; omega) _ hw1_len _ (fun v hv => ?_)
    rw [hw1, ← vfun11_eq _ hv, vfun11_iter_step1 127 Vs hSt.vs_len (q - n) v]
    norm_num
  have hmat_ts : MatSize (tkD180_SJts.getD n []) (if n ≤ 1 then 0 else min (n - 1) 8)
      (if n ≤ 1 then 0 else min (n - 1) 8) := hSh.SJts_mat n hn1 hn10
  have hmat_td : MatSize (tkD180_SJtd.getD n []) (if n ≤ 1 then 0 else min (n - 1) 8)
      (if n ≤ 1 then 0 else min (n - 1) 8) := hSh.SJtd_mat n hn1 hn10
  have hws_ts : Sq 9 ((wins (step2 126) q 14 Vts).getD n []) := by
    rw [getD_wins _ _ _ _ _ n (by omega)]; exact Sq_iter_step2 126 hSt.vts_sq (q - n)
  have hws_td : Sq 9 ((wins (step2 126) q 14 Vtd).getD n []) := by
    rw [getD_wins _ _ _ _ _ n (by omega)]; exact Sq_iter_step2 126 hSt.vtd_sq (q - n)
  have hSJts : ((dot2_11 (tkD180_SJts.getD n []) ((wins (step2 126) q 14 Vts).getD n []) : ℕ) : ℚ) =
      ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kSJts n p r * (op2 126)^[q - n] (mfun8 Vts) p r := by
    refine dot2_11_Ico _ _ _ hmat_ts (by split_ifs <;> omega) (by split_ifs <;> omega) _ hws_ts _ ?_
    intro p r hp hr
    rw [getD_wins _ _ _ _ _ n (by omega), ← mfun8_eq _ hp hr,
      mfun8_iter_step2 126 hSt.vts_sq (q - n) p r]
    norm_num
  have hSJtd : ((dot2_11 (tkD180_SJtd.getD n []) ((wins (step2 126) q 14 Vtd).getD n []) : ℕ) : ℚ) =
      ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kSJtd n p r * (op2 126)^[q - n] (mfun8 Vtd) p r := by
    refine dot2_11_Ico _ _ _ hmat_td (by split_ifs <;> omega) (by split_ifs <;> omega) _ hws_td _ ?_
    intro p r hp hr
    rw [getD_wins _ _ _ _ _ n (by omega), ← mfun8_eq _ hp hr,
      mfun8_iter_step2 126 hSt.vtd_sq (q - n) p r]
    norm_num
  rw [hS2, Nat.cast_add, hSJts, hSJtd, fSame]
  simp only [kS2_4, kSJts, kSJtd, ← Finset.sum_add_distrib]

theorem stepLayer_vs_sat_ge (hSt : StValidShape Vs Vts Vtd VtdSat) (hq : 11 ≤ q)
    (hSc : fSatSame q (vfun11 Vs) (mfun8 Vts) (mfun8 VtdSat) / (32 * 32 ^ q) ≤ (SCALE_DP : ℚ)) :
    let (dVs, dTs, dTd, d32, dB8, dSat) := densFor q
    let nVs := (stepLayer q dVs dTs dTd d32 dB8 dSat (Vs, Vts, Vtd, VtdSat)).1
    fSatSame q (vfun11 Vs) (mfun8 Vts) (mfun8 VtdSat) / (32 * 32 ^ q) ≤ vfun11 nVs 11 := by
  dsimp only [densFor, stepLayer]
  rw [vfun11_eq _ (by omega : 11 ≤ 11), List.cons_append, List.getD_cons_succ,
    getD_append_ge _ _ _ _ (by simp), List.length_map, List.length_range',
    show 10 - 10 = 0 by omega, List.getD_cons_zero, if_pos hq]
  refine min_scale_divCeil_ge (by positivity) hSc ?_
  obtain ⟨hs1, hsts, hstd⟩ := sat_numerators q hSt
  rw [fSatSame]
  push_cast
  rw [hs1, hsts, hstd]

theorem stepLayer_vts_tri_ge (hSh : TKShape) (hSt : StValidShape Vs Vts Vtd VtdSat)
    {n1 n2 : ℕ} (h1 : 1 ≤ n1) (h12 : n1 ≤ n2) (h2 : n2 ≤ 7) (hq : n1 + n2 ≤ q)
    (hSc : fTwoTs (q - (n1 + n2)) n1 n2 (vfun11 Vs) (mfun8 Vts) (mfun8 Vtd) /
      (128 * 32 ^ (n1 + n2) * scB96 ^ 2 * 128 ^ (q - (n1 + n2))) ≤ (SCALE_DP : ℚ)) :
    let (dVs, dTs, dTd, d32, dB8, dSat) := densFor q
    let nVts := (stepLayer q dVs dTs dTd d32 dB8 dSat (Vs, Vts, Vtd, VtdSat)).2.1
    fTwoTs (q - (n1 + n2)) n1 n2 (vfun11 Vs) (mfun8 Vts) (mfun8 Vtd) /
      (128 * 32 ^ (n1 + n2) * scB96 ^ 2 * 128 ^ (q - (n1 + n2))) ≤ mfun8 nVts n1 n2 := by
  dsimp only [densFor, stepLayer]
  set i := n1 - 1
  set j := n2 - n1
  have hi : i < 7 := by omega
  have hj : j < 7 - i := by omega
  have hrem : 2 * (i + 1) + j = n1 + n2 := by omega
  rw [mfun8_eq _ (by omega : n1 ≤ 8) (by omega : n2 ≤ 8)]
  rw [getD_mkSym9_tri _ _ _ (row_len_map_tri _) h1 h12 h2, getD_map_range 7 i _ [] hi,
    getD_map_range (7 - i) j _ 0 hj, hrem, if_pos hq]
  have hden : (((((List.range 7).map fun i' => (List.range (7 - i')).map fun j' =>
      if 2 * (i' + 1) + j' ≤ q then 128 * 32 ^ (2 * (i' + 1) + j') * B96sq *
        128 ^ (q - (2 * (i' + 1) + j')) else 1).getD i []).getD j 1 : ℕ) : ℚ) =
      128 * 32 ^ (n1 + n2) * scB96 ^ 2 * 128 ^ (q - (n1 + n2)) := by
    rw [getD_map_range 7 i _ [] hi, getD_map_range (7 - i) j _ 1 hj, hrem, if_pos hq]
    push_cast; rw [scB96sq_eq]
  have hden_pos : 0 < (((List.range 7).map fun i' => (List.range (7 - i')).map fun j' =>
      if 2 * (i' + 1) + j' ≤ q then 128 * 32 ^ (2 * (i' + 1) + j') * B96sq *
        128 ^ (q - (2 * (i' + 1) + j')) else 1).getD i []).getD j 1 := by
    have := B96sq_pos
    rw [getD_map_range 7 i _ [] hi, getD_map_range (7 - i) j _ 1 hj]; split_ifs <;> positivity
  refine min_scale_divCeil_ge hden_pos hSc ?_
  rw [Nat.cast_add, hden]
  apply le_of_eq
  congr 1
  set rem := n1 + n2
  have hw1 : (wins (step1 127) q 14 Vs).getD rem [] = iter (step1 127) (q - rem) Vs :=
    getD_wins _ _ _ _ _ rem (by omega)
  have hw1_len : ((wins (step1 127) q 14 Vs).getD rem []).length = 12 := by
    rw [hw1]; exact length_iter_step1 127 Vs hSt.vs_len (q - rem)
  have hM : ((dot ((tkD180_M_tri.getD i []).getD j [])
      (((wins (step1 127) q 14 Vs).getD rem []).drop 1) : ℕ) : ℚ) =
      ∑ t ∈ Ico 1 12, kM n1 n2 t * (op1 127)^[q - rem] (vfun11 Vs) t := by
    have hmlen : ((tkD180_M_tri.getD i []).getD j []).length ≤ 11 := by
      rw [hSh.M_tri_cell i hi j hj]; omega
    refine (dot11_eq _ hmlen _ hw1_len ((op1 127)^[q - rem] (vfun11 Vs)) (fun t ht => ?_)).trans ?_
    · rw [hw1, ← vfun11_eq _ ht, vfun11_iter_step1 127 Vs hSt.vs_len (q - rem) t]
      norm_num
    · apply Finset.sum_congr rfl; intro t _
      simp only [kM, kM_tri, if_pos h12, i, j]
  have hws_ts : Sq 9 ((wins (step2 126) q 14 Vts).getD rem []) := by
    rw [getD_wins _ _ _ _ _ rem (by omega)]; exact Sq_iter_step2 126 hSt.vts_sq (q - rem)
  have hws_td : Sq 9 ((wins (step2 126) q 14 Vtd).getD rem []) := by
    rw [getD_wins _ _ _ _ _ rem (by omega)]; exact Sq_iter_step2 126 hSt.vtd_sq (q - rem)
  have hmat_xts := hSh.Xts_tri_cell i hi j hj
  have hmat_xtd := hSh.Xtd_tri_cell i hi j hj
  have hXts : ((dot2_11 ((tkD180_Xts_tri.getD i []).getD j [])
      ((wins (step2 126) q 14 Vts).getD rem []) : ℕ) : ℚ) =
      ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kXts n1 n2 p r * (op2 126)^[q - rem] (mfun8 Vts) p r := by
    refine (dot2_11_Ico _ _ _ hmat_xts (Nat.min_le_right _ _) (Nat.min_le_right _ _) _ hws_ts
      ((op2 126)^[q - rem] (mfun8 Vts)) ?_).trans ?_
    · intro p r hp hr
      rw [getD_wins _ _ _ _ _ rem (by omega), ← mfun8_eq _ hp hr,
        mfun8_iter_step2 126 hSt.vts_sq (q - rem) p r]
      norm_num
    · apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro r _
      simp only [kXts, kXts_tri, if_pos h12, i, j]
  have hXtd : ((dot2_11 ((tkD180_Xtd_tri.getD i []).getD j [])
      ((wins (step2 126) q 14 Vtd).getD rem []) : ℕ) : ℚ) =
      ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kXtd n1 n2 p r * (op2 126)^[q - rem] (mfun8 Vtd) p r := by
    refine (dot2_11_Ico _ _ _ hmat_xtd (Nat.min_le_right _ _) (Nat.min_le_right _ _) _ hws_td
      ((op2 126)^[q - rem] (mfun8 Vtd)) ?_).trans ?_
    · intro p r hp hr
      rw [getD_wins _ _ _ _ _ rem (by omega), ← mfun8_eq _ hp hr,
        mfun8_iter_step2 126 hSt.vtd_sq (q - rem) p r]
      norm_num
    · apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro r _
      simp only [kXtd, kXtd_tri, if_pos h12, i, j]
  rw [hM, Nat.cast_add, hXts, hXtd, fTwoTs]
  simp only [← Finset.sum_add_distrib]

theorem stepLayer_vtd_tri_ge (hSh : TKShape) (hSt : StValidShape Vs Vts Vtd VtdSat)
    {n1 n2 : ℕ} (h1 : 1 ≤ n1) (h12 : n1 ≤ n2) (h2 : n2 ≤ 7) (hq : n1 + n2 ≤ q)
    (hSc : fTwoTd (q - (n1 + n2)) n1 n2 (mfun8 Vts) (mfun8 Vtd) /
      (4 * 32 ^ (n1 + n2) * scB96 ^ 2 *
        (32 ^ min (q - (n1 + n2)) 12 * 124 ^ (q - (n1 + n2) - min (q - (n1 + n2)) 12))) ≤ (SCALE_DP : ℚ)) :
    let (dVs, dTs, dTd, d32, dB8, dSat) := densFor q
    let nVtd := (stepLayer q dVs dTs dTd d32 dB8 dSat (Vs, Vts, Vtd, VtdSat)).2.2.1
    fTwoTd (q - (n1 + n2)) n1 n2 (mfun8 Vts) (mfun8 Vtd) /
      (4 * 32 ^ (n1 + n2) * scB96 ^ 2 *
        (32 ^ min (q - (n1 + n2)) 12 * 124 ^ (q - (n1 + n2) - min (q - (n1 + n2)) 12))) ≤ mfun8 nVtd n1 n2 := by
  dsimp only [densFor, stepLayer]
  set i := n1 - 1
  set j := n2 - n1
  have hi : i < 7 := by omega
  have hj : j < 7 - i := by omega
  have hrem : 2 * (i + 1) + j = n1 + n2 := by omega
  rw [mfun8_eq _ (by omega : n1 ≤ 8) (by omega : n2 ≤ 8)]
  rw [getD_mkSym9_tri _ _ _ (row_len_map_tri _) h1 h12 h2, getD_map_range 7 i _ [] hi,
    getD_map_range (7 - i) j _ 0 hj, hrem, if_pos hq]
  have hden : (((((List.range 7).map fun i' => (List.range (7 - i')).map fun j' =>
      if 2 * (i' + 1) + j' ≤ q then 4 * 32 ^ (2 * (i' + 1) + j') * B96sq *
        (32 ^ min (q - (2 * (i' + 1) + j')) 12 * 124 ^ (q - (2 * (i' + 1) + j') - min (q - (2 * (i' + 1) + j')) 12))
      else 1).getD i []).getD j 1 : ℕ) : ℚ) =
      4 * 32 ^ (n1 + n2) * scB96 ^ 2 *
        (32 ^ min (q - (n1 + n2)) 12 * 124 ^ (q - (n1 + n2) - min (q - (n1 + n2)) 12)) := by
    rw [getD_map_range 7 i _ [] hi, getD_map_range (7 - i) j _ 1 hj, hrem, if_pos hq]
    push_cast; rw [scB96sq_eq]
  have hden_pos : 0 < (((List.range 7).map fun i' => (List.range (7 - i')).map fun j' =>
      if 2 * (i' + 1) + j' ≤ q then 4 * 32 ^ (2 * (i' + 1) + j') * B96sq *
        (32 ^ min (q - (2 * (i' + 1) + j')) 12 * 124 ^ (q - (2 * (i' + 1) + j') - min (q - (2 * (i' + 1) + j')) 12))
      else 1).getD i []).getD j 1 := by
    have := B96sq_pos
    rw [getD_map_range 7 i _ [] hi, getD_map_range (7 - i) j _ 1 hj]; split_ifs <;> positivity
  refine min_scale_divCeil_ge hden_pos hSc ?_
  rw [hden]
  apply le_of_eq
  congr 1
  set rem := n1 + n2
  have hW : Sq 9 (addMat3 Vts Vtd) := Sq_addMat3 hSt.vts_sq hSt.vtd_sq
  have hws : Sq 9 ((scanRemTd q 14 (addMat3 Vts Vtd)).getD rem []) :=
    Sq_getD_scanRemTd q 14 hW (by omega)
  have hmat := hSh.P11_tri_cell i hi j hj
  have hP := dot2_11_Ico ((tkD180_P11_tri.getD i []).getD j []) (i + 1) (i + 1 + j) hmat
    (by omega) (by omega) _ hws
    ((op2 30)^[min (q - rem) 12] ((op2 122)^[(q - rem) - min (q - rem) 12]
      (fun x y => mfun8 Vts x y + 3 * mfun8 Vtd x y)))
    (fun p r hp hr => by
      rw [← mfun8_eq _ hp hr, mfun8_getD_scanRemTd q 14 hW (by omega) p r]
      have hadd : mfun8 (addMat3 Vts Vtd) =
          fun x y => mfun8 Vts x y + 3 * mfun8 Vtd x y := by
        funext x y; exact mfun8_addMat3 hSt.vts_sq hSt.vtd_sq x y
      rw [hadd])
  rw [hP, fTwoTd]
  apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro r _
  simp only [kP11, kP11_tri, if_pos h12, i, j]

theorem stepLayer_vtdSat_tri_ge (hSh : TKShape) (hSt : StValidShape Vs Vts Vtd VtdSat)
    {n1 n2 : ℕ} (h1 : 1 ≤ n1) (h12 : n1 ≤ n2) (h2 : n2 ≤ 7) (hq : n1 + n2 ≤ q)
    (hSc : fTwoTdSat (q - (n1 + n2)) n1 n2 (mfun8 Vts) (mfun8 Vtd) /
      (4 * 32 ^ (n1 + n2) * scB96 ^ 2 * 32 ^ (q - (n1 + n2))) ≤ (SCALE_DP : ℚ)) :
    let (dVs, dTs, dTd, d32, dB8, dSat) := densFor q
    let nVtdSat := (stepLayer q dVs dTs dTd d32 dB8 dSat (Vs, Vts, Vtd, VtdSat)).2.2.2
    fTwoTdSat (q - (n1 + n2)) n1 n2 (mfun8 Vts) (mfun8 Vtd) /
      (4 * 32 ^ (n1 + n2) * scB96 ^ 2 * 32 ^ (q - (n1 + n2))) ≤ mfun8 nVtdSat n1 n2 := by
  dsimp only [densFor, stepLayer]
  set i := n1 - 1
  set j := n2 - n1
  have hi : i < 7 := by omega
  have hj : j < 7 - i := by omega
  have hrem : 2 * (i + 1) + j = n1 + n2 := by omega
  rw [mfun8_eq _ (by omega : n1 ≤ 8) (by omega : n2 ≤ 8)]
  rw [getD_mkSym9_tri _ _ _ (row_len_map_tri _) h1 h12 h2, getD_map_range 7 i _ [] hi,
    getD_map_range (7 - i) j _ 0 hj, hrem, if_pos hq]
  have hden : (((((List.range 7).map fun i' => (List.range (7 - i')).map fun j' =>
      if 2 * (i' + 1) + j' ≤ q then 4 * 32 ^ (2 * (i' + 1) + j') * B96sq *
        32 ^ (q - (2 * (i' + 1) + j')) else 1).getD i []).getD j 1 : ℕ) : ℚ) =
      4 * 32 ^ (n1 + n2) * scB96 ^ 2 * 32 ^ (q - (n1 + n2)) := by
    rw [getD_map_range 7 i _ [] hi, getD_map_range (7 - i) j _ 1 hj, hrem, if_pos hq]
    push_cast; rw [scB96sq_eq]
  have hden_pos : 0 < (((List.range 7).map fun i' => (List.range (7 - i')).map fun j' =>
      if 2 * (i' + 1) + j' ≤ q then 4 * 32 ^ (2 * (i' + 1) + j') * B96sq *
        32 ^ (q - (2 * (i' + 1) + j')) else 1).getD i []).getD j 1 := by
    have := B96sq_pos
    rw [getD_map_range 7 i _ [] hi, getD_map_range (7 - i) j _ 1 hj]; split_ifs <;> positivity
  refine min_scale_divCeil_ge hden_pos hSc ?_
  rw [hden]
  apply le_of_eq
  congr 1
  set rem := n1 + n2
  have hW : Sq 9 (addMat3 Vts Vtd) := Sq_addMat3 hSt.vts_sq hSt.vtd_sq
  have hws : Sq 9 ((wins (step2 30) q 14 (addMat3 Vts Vtd)).getD rem []) := by
    rw [getD_wins _ _ _ _ _ rem (by omega)]; exact Sq_iter_step2 30 hW (q - rem)
  have hmat := hSh.P11_tri_cell i hi j hj
  have hP := dot2_11_Ico ((tkD180_P11_tri.getD i []).getD j []) (i + 1) (i + 1 + j) hmat
    (by omega) (by omega) _ hws
    ((op2 30)^[q - rem] (fun x y => mfun8 Vts x y + 3 * mfun8 Vtd x y))
    (fun p r hp hr => by
      rw [getD_wins _ _ _ _ _ rem (by omega), ← mfun8_eq _ hp hr,
        mfun8_iter_step2 30 hW (q - rem) p r]
      have hadd : mfun8 (addMat3 Vts Vtd) =
          fun x y => mfun8 Vts x y + 3 * mfun8 Vtd x y := by
        funext x y; exact mfun8_addMat3 hSt.vts_sq hSt.vtd_sq x y
      rw [hadd]
      norm_num)
  rw [hP, fTwoTdSat]
  apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro r _
  simp only [kP11, kP11_tri, if_pos h12, i, j]

theorem stepLayer_vts_b8_ge (hSh : TKShape) (hSt : StValidShape Vs Vts Vtd VtdSat)
    {n1 : ℕ} (h1 : 1 ≤ n1) (h7 : n1 ≤ 7) (hq : n1 + 8 ≤ q)
    (hSc : fOneATs (q - n1) n1 (vfun11 Vs) (mfun8 Vts) (mfun8 VtdSat) /
      (128 * 32 ^ n1 * scB96 * 32 ^ (q - n1)) ≤ (SCALE_DP : ℚ)) :
    let (dVs, dTs, dTd, d32, dB8, dSat) := densFor q
    let nVts := (stepLayer q dVs dTs dTd d32 dB8 dSat (Vs, Vts, Vtd, VtdSat)).2.1
    fOneATs (q - n1) n1 (vfun11 Vs) (mfun8 Vts) (mfun8 VtdSat) /
      (128 * 32 ^ n1 * scB96 * 32 ^ (q - n1)) ≤ mfun8 nVts n1 8 := by
  dsimp only [densFor, stepLayer]
  set i := n1 - 1
  have hi : i < 7 := by omega
  have hi1 : i + 1 = n1 := by omega
  rw [mfun8_eq _ (by omega : n1 ≤ 8) (by omega : 8 ≤ 8)]
  rw [show n1 = i + 1 from hi1.symm, getD_mkSym9_b8_right _ _ _ (row_len_map_tri _) ⟨i, hi⟩,
    getD_map_range 7 i _ 0 hi, hi1, if_pos hq]
  have hden : (((128 * ((List.range 7).map fun i' => 32 ^ (i' + 1) * B96 * 32 ^ (q - (i' + 1))).getD i 1) : ℕ) : ℚ) =
      128 * 32 ^ n1 * scB96 * 32 ^ (q - n1) := by
    rw [getD_map_range 7 i _ 1 hi, hi1]; unfold scB96; push_cast; ring
  have hden_pos : 0 < 128 * ((List.range 7).map fun i' => 32 ^ (i' + 1) * B96 * 32 ^ (q - (i' + 1))).getD i 1 := by
    have := B96_pos
    rw [getD_map_range 7 i _ 1 hi]; positivity
  refine min_scale_divCeil_ge hden_pos hSc ?_
  rw [Nat.cast_add, hden]
  apply le_of_eq
  congr 1
  have hw1 : (wins (step1 31) q 7 Vs).getD n1 [] = iter (step1 31) (q - n1) Vs :=
    getD_wins _ _ _ _ _ n1 (by omega)
  have hw1_len : ((wins (step1 31) q 7 Vs).getD n1 []).length = 12 := by
    rw [hw1]; exact length_iter_step1 31 Vs hSt.vs_len (q - n1)
  have hS1a : ((dot (tkD180_S1a_1.getD n1 []) (((wins (step1 31) q 7 Vs).getD n1 []).drop 1) : ℕ) : ℚ) =
      ∑ v ∈ Ico 1 12, kS1a_1 n1 v * (op1 31)^[q - n1] (vfun11 Vs) v := by
    refine dot11_eq _ (by rw [hSh.S1a_row n1 h1 h7]; omega) _ hw1_len _ (fun v hv => ?_)
    rw [hw1, ← vfun11_eq _ hv, vfun11_iter_step1 31 Vs hSt.vs_len (q - n1) v]
    norm_num
  have hws_ts : Sq 9 ((wins (step2 30) q 7 Vts).getD n1 []) := by
    rw [getD_wins _ _ _ _ _ n1 (by omega)]; exact Sq_iter_step2 30 hSt.vts_sq (q - n1)
  have hws_td : Sq 9 ((wins (step2 30) q 7 VtdSat).getD n1 []) := by
    rw [getD_wins _ _ _ _ _ n1 (by omega)]; exact Sq_iter_step2 30 hSt.vtdSat_sq (q - n1)
  have hXAs : ((dot2_10 (tkD180_XAs.getD n1 []) ((wins (step2 30) q 7 Vts).getD n1 []) : ℕ) : ℚ) =
      ∑ p ∈ Ico 1 9, ∑ r ∈ range 9, kXAs n1 p r * (op2 30)^[q - n1] (mfun8 Vts) p r := by
    refine dot2_10_Ico _ n1 (hSh.XAs_mat n1 h1 h7) (by omega) _ hws_ts _ ?_
    intro p r hp hr
    rw [getD_wins _ _ _ _ _ n1 (by omega), ← mfun8_eq _ hp hr,
      mfun8_iter_step2 30 hSt.vts_sq (q - n1) p r]
    norm_num
  have hXAd : ((dot2_10 (tkD180_XAd.getD n1 []) ((wins (step2 30) q 7 VtdSat).getD n1 []) : ℕ) : ℚ) =
      ∑ p ∈ Ico 1 9, ∑ r ∈ range 9, kXAd n1 p r * (op2 30)^[q - n1] (mfun8 VtdSat) p r := by
    refine dot2_10_Ico _ n1 (hSh.XAd_mat n1 h1 h7) (by omega) _ hws_td _ ?_
    intro p r hp hr
    rw [getD_wins _ _ _ _ _ n1 (by omega), ← mfun8_eq _ hp hr,
      mfun8_iter_step2 30 hSt.vtdSat_sq (q - n1) p r]
    norm_num
  rw [hS1a, Nat.cast_add, hXAs, hXAd, fOneATs]
  simp only [kS1a_1, kXAs, kXAd, ← Finset.sum_add_distrib]

theorem stepLayer_vtd_b8_ge (hSh : TKShape) (hSt : StValidShape Vs Vts Vtd VtdSat)
    {n1 : ℕ} (h1 : 1 ≤ n1) (h7 : n1 ≤ 7) (hq : n1 + 8 ≤ q)
    (hSc : fOneATd (q - n1) n1 (mfun8 Vts) (mfun8 VtdSat) /
      (4 * 32 ^ n1 * scB96 * 32 ^ (q - n1)) ≤ (SCALE_DP : ℚ)) :
    let (dVs, dTs, dTd, d32, dB8, dSat) := densFor q
    let nVtd := (stepLayer q dVs dTs dTd d32 dB8 dSat (Vs, Vts, Vtd, VtdSat)).2.2.1
    fOneATd (q - n1) n1 (mfun8 Vts) (mfun8 VtdSat) /
      (4 * 32 ^ n1 * scB96 * 32 ^ (q - n1)) ≤ mfun8 nVtd n1 8 := by
  dsimp only [densFor, stepLayer]
  set i := n1 - 1
  have hi : i < 7 := by omega
  have hi1 : i + 1 = n1 := by omega
  rw [mfun8_eq _ (by omega : n1 ≤ 8) (by omega : 8 ≤ 8)]
  rw [show n1 = i + 1 from hi1.symm, getD_mkSym9_b8_right _ _ _ (row_len_map_tri _) ⟨i, hi⟩,
    getD_map_range 7 i _ 0 hi, hi1, if_pos hq]
  have hden : (((4 * ((List.range 7).map fun i' => 32 ^ (i' + 1) * B96 * 32 ^ (q - (i' + 1))).getD i 1) : ℕ) : ℚ) =
      4 * 32 ^ n1 * scB96 * 32 ^ (q - n1) := by
    rw [getD_map_range 7 i _ 1 hi, hi1]; unfold scB96; push_cast; ring
  have hden_pos : 0 < 4 * ((List.range 7).map fun i' => 32 ^ (i' + 1) * B96 * 32 ^ (q - (i' + 1))).getD i 1 := by
    have := B96_pos
    rw [getD_map_range 7 i _ 1 hi]; positivity
  refine min_scale_divCeil_ge hden_pos hSc ?_
  rw [hden]
  apply le_of_eq
  congr 1
  have hws_ts : Sq 9 ((wins (step2 30) q 7 Vts).getD n1 []) := by
    rw [getD_wins _ _ _ _ _ n1 (by omega)]; exact Sq_iter_step2 30 hSt.vts_sq (q - n1)
  have hws_td : Sq 9 ((wins (step2 30) q 7 VtdSat).getD n1 []) := by
    rw [getD_wins _ _ _ _ _ n1 (by omega)]; exact Sq_iter_step2 30 hSt.vtdSat_sq (q - n1)
  have hS := dotS1Td_Ico (tkD180_S1_1.getD n1 []) n1 (hSh.S1_row n1 h1 h7) h7
    ((wins (step2 30) q 7 Vts).getD n1 []) ((wins (step2 30) q 7 VtdSat).getD n1 [])
    hws_ts hws_td ((op2 30)^[q - n1] (mfun8 Vts)) ((op2 30)^[q - n1] (mfun8 VtdSat))
    (fun p r hp hr => by
      rw [getD_wins _ _ _ _ _ n1 (by omega), ← mfun8_eq _ hp hr,
        mfun8_iter_step2 30 hSt.vts_sq (q - n1) p r]
      norm_num)
    (fun p r hp hr => by
      rw [getD_wins _ _ _ _ _ n1 (by omega), ← mfun8_eq _ hp hr,
        mfun8_iter_step2 30 hSt.vtdSat_sq (q - n1) p r]
      norm_num)
  rw [hS, fOneATd]
  apply Finset.sum_congr rfl; intro p _
  simp only [kS1_1]

theorem stepLayer_vtdSat_b8_ge (hSh : TKShape) (hSt : StValidShape Vs Vts Vtd VtdSat)
    {n1 : ℕ} (h1 : 1 ≤ n1) (h7 : n1 ≤ 7) (hq : n1 + 8 ≤ q)
    (hSc : fOneATd (q - n1) n1 (mfun8 Vts) (mfun8 VtdSat) /
      (4 * 32 ^ n1 * scB96 * 32 ^ (q - n1)) ≤ (SCALE_DP : ℚ)) :
    let (dVs, dTs, dTd, d32, dB8, dSat) := densFor q
    let nVtdSat := (stepLayer q dVs dTs dTd d32 dB8 dSat (Vs, Vts, Vtd, VtdSat)).2.2.2
    fOneATd (q - n1) n1 (mfun8 Vts) (mfun8 VtdSat) /
      (4 * 32 ^ n1 * scB96 * 32 ^ (q - n1)) ≤ mfun8 nVtdSat n1 8 := by
  dsimp only [densFor, stepLayer]
  set i := n1 - 1
  have hi : i < 7 := by omega
  have hi1 : i + 1 = n1 := by omega
  rw [mfun8_eq _ (by omega : n1 ≤ 8) (by omega : 8 ≤ 8)]
  rw [show n1 = i + 1 from hi1.symm, getD_mkSym9_b8_right _ _ _ (row_len_map_tri _) ⟨i, hi⟩,
    getD_map_range 7 i _ 0 hi, hi1, if_pos hq]
  have hden : (((4 * ((List.range 7).map fun i' => 32 ^ (i' + 1) * B96 * 32 ^ (q - (i' + 1))).getD i 1) : ℕ) : ℚ) =
      4 * 32 ^ n1 * scB96 * 32 ^ (q - n1) := by
    rw [getD_map_range 7 i _ 1 hi, hi1]; unfold scB96; push_cast; ring
  have hden_pos : 0 < 4 * ((List.range 7).map fun i' => 32 ^ (i' + 1) * B96 * 32 ^ (q - (i' + 1))).getD i 1 := by
    have := B96_pos
    rw [getD_map_range 7 i _ 1 hi]; positivity
  refine min_scale_divCeil_ge hden_pos hSc ?_
  rw [hden]
  apply le_of_eq
  congr 1
  have hws_ts : Sq 9 ((wins (step2 30) q 7 Vts).getD n1 []) := by
    rw [getD_wins _ _ _ _ _ n1 (by omega)]; exact Sq_iter_step2 30 hSt.vts_sq (q - n1)
  have hws_td : Sq 9 ((wins (step2 30) q 7 VtdSat).getD n1 []) := by
    rw [getD_wins _ _ _ _ _ n1 (by omega)]; exact Sq_iter_step2 30 hSt.vtdSat_sq (q - n1)
  have hS := dotS1Td_Ico (tkD180_S1_1.getD n1 []) n1 (hSh.S1_row n1 h1 h7) h7
    ((wins (step2 30) q 7 Vts).getD n1 []) ((wins (step2 30) q 7 VtdSat).getD n1 [])
    hws_ts hws_td ((op2 30)^[q - n1] (mfun8 Vts)) ((op2 30)^[q - n1] (mfun8 VtdSat))
    (fun p r hp hr => by
      rw [getD_wins _ _ _ _ _ n1 (by omega), ← mfun8_eq _ hp hr,
        mfun8_iter_step2 30 hSt.vts_sq (q - n1) p r]
      norm_num)
    (fun p r hp hr => by
      rw [getD_wins _ _ _ _ _ n1 (by omega), ← mfun8_eq _ hp hr,
        mfun8_iter_step2 30 hSt.vtdSat_sq (q - n1) p r]
      norm_num)
  rw [hS, fOneATd]
  apply Finset.sum_congr rfl; intro p _
  simp only [kS1_1]

theorem stepLayer_vts_88_ge (hSt : StValidShape Vs Vts Vtd VtdSat) (hq : 16 ≤ q)
    (hSc : fSatSame q (vfun11 Vs) (mfun8 Vts) (mfun8 VtdSat) / (32 * 32 ^ q) ≤ (SCALE_DP : ℚ)) :
    let (dVs, dTs, dTd, d32, dB8, dSat) := densFor q
    let nVts := (stepLayer q dVs dTs dTd d32 dB8 dSat (Vs, Vts, Vtd, VtdSat)).2.1
    fSatSame q (vfun11 Vs) (mfun8 Vts) (mfun8 VtdSat) / (32 * 32 ^ q) ≤ mfun8 nVts 8 8 := by
  dsimp only [densFor, stepLayer]
  rw [mfun8_eq _ (by omega : 8 ≤ 8) (by omega : 8 ≤ 8),
    getD_mkSym9_88 _ _ _ (by simp), if_pos hq]
  refine min_scale_divCeil_ge (by positivity) hSc ?_
  obtain ⟨hs1, hsts, hstd⟩ := sat_numerators q hSt
  rw [fSatSame]
  push_cast
  rw [hs1, hsts, hstd]

theorem stepLayer_vtd_88_ge (hSt : StValidShape Vs Vts Vtd VtdSat) (hq : 16 ≤ q)
    (hSc : fSatDiff q (mfun8 Vts) (mfun8 VtdSat) / (4 * 32 ^ q) ≤ (SCALE_DP : ℚ)) :
    let (dVs, dTs, dTd, d32, dB8, dSat) := densFor q
    let nVtd := (stepLayer q dVs dTs dTd d32 dB8 dSat (Vs, Vts, Vtd, VtdSat)).2.2.1
    fSatDiff q (mfun8 Vts) (mfun8 VtdSat) / (4 * 32 ^ q) ≤ mfun8 nVtd 8 8 := by
  dsimp only [densFor, stepLayer]
  rw [mfun8_eq _ (by omega : 8 ≤ 8) (by omega : 8 ≤ 8),
    getD_mkSym9_88 _ _ _ (by simp), if_pos hq]
  refine min_scale_divCeil_ge (by positivity) hSc ?_
  obtain ⟨_, hsts, hstd⟩ := sat_numerators q hSt
  rw [fSatDiff]
  push_cast
  rw [hsts, hstd]

theorem stepLayer_vtdSat_88_ge (hSt : StValidShape Vs Vts Vtd VtdSat) (hq : 16 ≤ q)
    (hSc : fSatDiff q (mfun8 Vts) (mfun8 VtdSat) / (4 * 32 ^ q) ≤ (SCALE_DP : ℚ)) :
    let (dVs, dTs, dTd, d32, dB8, dSat) := densFor q
    let nVtdSat := (stepLayer q dVs dTs dTd d32 dB8 dSat (Vs, Vts, Vtd, VtdSat)).2.2.2
    fSatDiff q (mfun8 Vts) (mfun8 VtdSat) / (4 * 32 ^ q) ≤ mfun8 nVtdSat 8 8 := by
  dsimp only [densFor, stepLayer]
  rw [mfun8_eq _ (by omega : 8 ≤ 8) (by omega : 8 ≤ 8),
    getD_mkSym9_88 _ _ _ (by simp), if_pos hq]
  refine min_scale_divCeil_ge (by positivity) hSc ?_
  obtain ⟨_, hsts, hstd⟩ := sat_numerators q hSt
  rw [fSatDiff]
  push_cast
  rw [hsts, hstd]

theorem finish3_ge (q : ℕ)
    (st : List ℕ × List (List ℕ) × List (List ℕ) × List (List ℕ)) :
    let (dVs, dTs, dTd, d32, dB8, dSat) := densFor q
    let (Vs, Vts, Vtd, _) := iter (stepLayer q dVs dTs dTd d32 dB8 dSat) 3 st
    fTop q (vfun11 Vs) (mfun8 Vts) (mfun8 Vtd) / (16 * 16 ^ q) ≤ (finish3 q st : ℚ) := by
  unfold finish3
  dsimp only
  let stepFn := stepLayer q (densFor q).1 (densFor q).2.1 (densFor q).2.2.1
    (densFor q).2.2.2.1 (densFor q).2.2.2.2.1 (densFor q).2.2.2.2.2
  set st3 := iter stepFn 3 st
  have hsh3 : StValidShape st3.1 st3.2.1 st3.2.2.1 st3.2.2.2 := by
    have hiter : ∀ k, ∀ s0 : List ℕ × List (List ℕ) × List (List ℕ) × List (List ℕ),
        1 ≤ k → StValidShape (iter stepFn k s0).1 (iter stepFn k s0).2.1
          (iter stepFn k s0).2.2.1 (iter stepFn k s0).2.2.2 := by
      intro k
      induction k with
      | zero => intro _ h; omega
      | succ m ih =>
        intro s0 _
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · exact stepLayer_shape q _ _ _ _ _ _ s0
        · exact ih _ hm
    exact hiter 3 st (by omega)
  have htop_eq :
      ((((iter (step1 15) q st3.1).headD 0 : ℕ) : ℚ) +
        3 * (((((iter (step2 14) q st3.2.1).headD []).headD 0) : ℕ) : ℚ) +
        12 * (((((iter (step2 14) q st3.2.2.1).headD []).headD 0) : ℕ) : ℚ)) =
      fTop q (vfun11 st3.1) (mfun8 st3.2.1) (mfun8 st3.2.2.1) := by
    rw [List.headD_eq_getD, List.headD_eq_getD, List.headD_eq_getD,
      List.headD_eq_getD, List.headD_eq_getD,
      ← vfun11_eq _ (by omega : 0 ≤ 11),
      ← mfun8_eq _ (by omega) (by omega),
      ← mfun8_eq _ (by omega) (by omega),
      vfun11_iter_step1 15 st3.1 hsh3.vs_len q 0,
      mfun8_iter_step2 14 hsh3.vts_sq q 0 0,
      mfun8_iter_step2 14 hsh3.vtd_sq q 0 0, fTop]
    norm_num
  have hceil := divCeil_ge ((iter (step1 15) q st3.1).headD 0 +
      3 * ((iter (step2 14) q st3.2.1).headD []).headD 0 +
      12 * ((iter (step2 14) q st3.2.2.1).headD []).headD 0)
    (16 * 16 ^ q) (by positivity)
  push_cast at hceil
  rw [← htop_eq]
  exact hceil

end EntryBounds

end StepLayerSpec

end ShrincsGolfCandidate.RhoB2
