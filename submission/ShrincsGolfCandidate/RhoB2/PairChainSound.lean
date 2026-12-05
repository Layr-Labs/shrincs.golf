import ShrincsGolfCandidate.RhoB2.PairBound
import ShrincsGolfCandidate.RhoB2.PairLayerSpec
import ShrincsGolfCandidate.RhoB2.TKShapeKernels
import ShrincsGolfCandidate.RhoB2.CheckQ.All

/-!
# RHO-B2 · End-to-End 9-Layer Soundness of `PairDP` (`9L5` Butterfly)

Proves that `PairDP` (`pairNum q / pairDen q`) upper bounds `exactPairCover dig 16 q` for ALL `q : ℕ`:
- For `q ≤ 37`, by `CheckQ.All.checkQ_le37` (checked non-saturation and finite monotonicity/skew/worst-30).
- For `38 ≤ q`, by inductive `StateInv38` (`StValidShape`, `Symm2`, `≤ SCALE_DP`, `Mono1`, `Mono2`,
  `mfun8 Vtd ≤ mfun8 VtdSat`), proved via `TKShapeKernels` adjoint `step1T`/`step2T` certificates.
-/

namespace ShrincsGolfCandidate.RhoB2

open scoped BigOperators
open Finset
open ShrincsGolfCandidate.Fable.T1.RhoKernelsD180
open ShrincsGolfCandidate.Fable.T1.PairDP
open ShrincsGolfCandidate.RhoB2.CheckQ

section Helpers

private theorem divCeil_mono_of_rat_le {a da b db : ℕ} (hda : 0 < da) (hdb : 0 < db)
    (h : (a : ℚ) / (da : ℚ) ≤ (b : ℚ) / (db : ℚ)) : divCeil a da ≤ divCeil b db := by
  set n := divCeil b db
  have hb : (b : ℚ) / (db : ℚ) ≤ (n : ℚ) := divCeil_ge b db hdb
  have haq : (a : ℚ) ≤ (n : ℚ) * (da : ℚ) :=
    (div_le_iff₀ (by exact_mod_cast hda : (0 : ℚ) < da)).1 (h.trans hb)
  have ha : a ≤ n * da := by exact_mod_cast haq
  calc divCeil a da = (a + da - 1) / da := rfl
    _ ≤ (n * da + da - 1) / da := Nat.div_le_div_right (by omega)
    _ = n := by
        have hmul : n * da = da * n := Nat.mul_comm n da
        rw [show n * da + da - 1 = (da - 1) + da * n by omega,
          Nat.add_mul_div_left _ _ hda, Nat.div_eq_of_lt (by omega), zero_add]

private theorem min_divCeil_mono {a da b db : ℕ} (hda : 0 < da) (hdb : 0 < db)
    (h : (a : ℚ) / (da : ℚ) ≤ (b : ℚ) / (db : ℚ)) :
    ((min SCALE_DP (divCeil a da) : ℕ) : ℚ) ≤ ((min SCALE_DP (divCeil b db) : ℕ) : ℚ) := by
  exact_mod_cast min_le_min le_rfl (divCeil_mono_of_rat_le hda hdb h)

private theorem op1_127_le_4_op1_31 {g : ℕ → ℚ} (hg : Mono1 g) (c : ℕ) :
    op1 127 g c ≤ 4 * op1 31 g c := by
  unfold op1 opA
  linarith [hg c]

private theorem op1_127_iter_le {g : ℕ → ℚ} (hg : Mono1 g) :
    ∀ k c, (op1 127)^[k] g c ≤ 4 ^ k * (op1 31)^[k] g c
  | 0, c => by simp
  | k + 1, c => by
      simp only [Function.iterate_succ_apply']
      have ih := op1_127_iter_le hg k
      have hm : Mono1 ((op1 127)^[k] g) := opA_iter_mono1 (by norm_num) (by norm_num) hg k
      calc op1 127 ((op1 127)^[k] g) c
          ≤ 4 * op1 31 ((op1 127)^[k] g) c := op1_127_le_4_op1_31 hm c
        _ ≤ 4 * op1 31 (fun x => 4 ^ k * (op1 31)^[k] g x) c :=
            mul_le_mul_of_nonneg_left
              (opA_pointwise_le (by norm_num) (by norm_num) ih c) (by norm_num)
        _ = 4 ^ (k + 1) * op1 31 ((op1 31)^[k] g) c := by
            unfold op1; rw [opA_mul_const]; ring

private theorem op2_126_le_4_op2_30 {M : ℕ → ℕ → ℚ} (hM : Mono2 M) (a b : ℕ) :
    op2 126 M a b ≤ 4 * op2 30 M a b := by
  unfold op2 opB
  linarith [hM.1 a b, hM.2 a b]

private theorem op2_126_iter_le {M : ℕ → ℕ → ℚ} (hM : Mono2 M) :
    ∀ k a b, (op2 126)^[k] M a b ≤ 4 ^ k * (op2 30)^[k] M a b
  | 0, a, b => by simp
  | k + 1, a, b => by
      simp only [Function.iterate_succ_apply']
      have ih := op2_126_iter_le hM k
      have hm : Mono2 ((op2 126)^[k] M) :=
        opB_iter_mono2 (by norm_num) (by norm_num) (by norm_num) hM k
      calc op2 126 ((op2 126)^[k] M) a b
          ≤ 4 * op2 30 ((op2 126)^[k] M) a b := op2_126_le_4_op2_30 hm a b
        _ ≤ 4 * op2 30 (fun x y => 4 ^ k * (op2 30)^[k] M x y) a b :=
            mul_le_mul_of_nonneg_left
              (opB_pointwise_le (by norm_num) (by norm_num) (by norm_num) ih a b) (by norm_num)
        _ = 4 ^ (k + 1) * op2 30 ((op2 30)^[k] M) a b := by
            unfold op2; rw [opB_mul_const]; ring

private theorem op2_122_le_ratio {M : ℕ → ℕ → ℚ} (hM : Mono2 M) (a b : ℕ) :
    32 * op2 122 M a b ≤ 124 * op2 30 M a b := by
  unfold op2 opB
  linarith [hM.1 a b, hM.2 a b]

private theorem op2_122_iter_le {M : ℕ → ℕ → ℚ} (hM : Mono2 M) :
    ∀ k a b, (op2 122)^[k] M a b ≤ (124 / 32 : ℚ) ^ k * (op2 30)^[k] M a b
  | 0, a, b => by simp
  | k + 1, a, b => by
      simp only [Function.iterate_succ_apply']
      have ih := op2_122_iter_le hM k
      have hm : Mono2 ((op2 122)^[k] M) :=
        opB_iter_mono2 (by norm_num) (by norm_num) (by norm_num) hM k
      have h1 : op2 122 ((op2 122)^[k] M) a b ≤ (124 / 32 : ℚ) * op2 30 ((op2 122)^[k] M) a b := by
        linarith [op2_122_le_ratio hm a b]
      calc op2 122 ((op2 122)^[k] M) a b
          ≤ (124 / 32 : ℚ) * op2 30 ((op2 122)^[k] M) a b := h1
        _ ≤ (124 / 32 : ℚ) * op2 30 (fun x y => (124 / 32 : ℚ) ^ k * (op2 30)^[k] M x y) a b :=
            mul_le_mul_of_nonneg_left
              (opB_pointwise_le (by norm_num) (by norm_num) (by norm_num) ih a b) (by norm_num)
        _ = (124 / 32 : ℚ) ^ (k + 1) * op2 30 ((op2 30)^[k] M) a b := by
            unfold op2; rw [opB_mul_const]; ring

private theorem getD_replicate_val {α : Type} (n : ℕ) (x d : α) {k : ℕ} (hk : k < n) :
    (List.replicate n x).getD k d = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hk]; rfl

private theorem getD_replicate_zero (n k : ℕ) : (List.replicate n (0 : ℕ)).getD k 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

private theorem map_range7_len (f : ℕ → List ℕ) (hf : ∀ i < 7, (f i).length = 7 - i)
    (k : ℕ) (hk : k < 7) :
    (((List.range 7).map f).getD k []).length = 7 - k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  exact hf k hk

private theorem dot12_pad12 (row : List ℕ) (g : ℕ → ℚ) :
    dot12 (pad12 row) g = ∑ v ∈ Ico 1 12, (row.getD (v - 1) 0 : ℚ) * g v := by
  unfold dot12 pad12
  rw [Finset.sum_range_succ']
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_zero, zero_mul, add_zero]
  rw [← Nat.Ico_zero_eq_range]
  have hshift := Finset.sum_Ico_add' (fun v => (row.getD (v - 1) 0 : ℚ) * g v) 0 11 1
  simp only [Nat.zero_add, Nat.Ico_zero_eq_range] at hshift
  rw [← hshift]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp only [Option.map_some, Option.getD_some, Nat.add_sub_cancel, Nat.add_comm 1 i]

private theorem dot2_9_pad9 (M : List (List ℕ)) (F : ℕ → ℕ → ℚ) :
    dot2_9 (pad9 M) F =
      ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, (((M.getD (p - 1) []).getD (r - 1) 0 : ℕ) : ℚ) * F p r := by
  unfold dot2_9 pad9
  rw [Finset.sum_range_succ', List.getD_cons_zero]
  have hzero : ∑ b ∈ range 9, (((List.replicate 9 0).getD b 0 : ℕ) : ℚ) * F 0 b = 0 :=
    Finset.sum_eq_zero fun b _ => by rw [getD_replicate_zero]; simp
  rw [hzero, add_zero, ← Nat.Ico_zero_eq_range]
  have hsp := Finset.sum_Ico_add'
    (fun p => ∑ r ∈ Ico 1 9, (((M.getD (p - 1) []).getD (r - 1) 0 : ℕ) : ℚ) * F p r) 0 8 1
  simp only [Nat.zero_add, Nat.Ico_zero_eq_range] at hsp
  rw [← hsp]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp only [Option.map_some, Option.getD_some]
  rw [Finset.sum_range_succ', List.getD_cons_zero, Nat.cast_zero, zero_mul, add_zero,
    ← Nat.Ico_zero_eq_range]
  have hsr := Finset.sum_Ico_add'
    (fun r => (((M.getD ((i + 1) - 1) []).getD (r - 1) 0 : ℕ) : ℚ) * F (i + 1) r) 0 8 1
  simp only [Nat.zero_add, Nat.Ico_zero_eq_range] at hsr
  rw [← hsr]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  simp only [Option.map_some, Option.getD_some, Nat.add_sub_cancel, Nat.add_comm 1 i, Nat.add_comm 1 j]

private theorem dot2_9_pad9_10 (M : List (List ℕ)) (F : ℕ → ℕ → ℚ) :
    dot2_9 (pad9_10 M) F =
      ∑ p ∈ Ico 1 9, ∑ r ∈ range 9, (((M.getD (p - 1) []).getD r 0 : ℕ) : ℚ) * F p r := by
  unfold dot2_9 pad9_10
  rw [Finset.sum_range_succ', List.getD_cons_zero]
  have hzero : ∑ b ∈ range 9, (((List.replicate 9 0).getD b 0 : ℕ) : ℚ) * F 0 b = 0 :=
    Finset.sum_eq_zero fun b _ => by rw [getD_replicate_zero]; simp
  rw [hzero, add_zero, ← Nat.Ico_zero_eq_range]
  have hsp := Finset.sum_Ico_add'
    (fun p => ∑ r ∈ range 9, (((M.getD (p - 1) []).getD r 0 : ℕ) : ℚ) * F p r) 0 8 1
  simp only [Nat.zero_add, Nat.Ico_zero_eq_range] at hsp
  rw [← hsp]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp only [Option.map_some, Option.getD_some]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  simp only [Option.map_some, Option.getD_some, Nat.add_sub_cancel, Nat.add_comm 1 i]

private theorem dot2_9_s1Mat {n : ℕ} (h1 : 1 ≤ n) (h7 : n ≤ 7) (F : ℕ → ℕ → ℚ) :
    dot2_9 (s1Mat n) F = ∑ p ∈ Ico 1 8, kS1_1 n p * F p 0 := by
  unfold dot2_9
  rw [Finset.sum_range_succ']
  have hzero : ∑ b ∈ range 9, (((s1Mat n).getD 0 []).getD b 0 : ℚ) * F 0 b = 0 :=
    Finset.sum_eq_zero fun b _ => by
      unfold s1Mat; rw [List.getD_cons_zero, getD_replicate_zero]; simp
  rw [hzero, add_zero, Finset.sum_range_succ]
  have h7_len : (tkD180_S1_1.getD n []).length ≤ 7 := by
    rw [tkShapeD180.S1_row n h1 h7]; exact h7
  have hlast : ∑ b ∈ range 9, (((s1Mat n).getD (7 + 1) []).getD b 0 : ℚ) * F (7 + 1) b = 0 := by
    unfold s1Mat
    rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by decide : 7 < 8)]
    simp only [Option.map_some, Option.getD_some]
    rw [show (tkD180_S1_1.getD n []).getD 7 0 = 0 by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h7_len]; rfl]
    apply Finset.sum_eq_zero; intro b _
    rcases b with _ | b
    · simp
    · rw [List.getD_cons_succ, getD_replicate_zero]; simp
  rw [hlast, add_zero, ← Nat.Ico_zero_eq_range]
  have hsp := Finset.sum_Ico_add'
    (fun p => kS1_1 n p * F p 0) 0 7 1
  simp only [Nat.zero_add, Nat.Ico_zero_eq_range] at hsp
  rw [← hsp]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  unfold s1Mat kS1_1
  rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by omega : i < 8)]
  simp only [Option.map_some, Option.getD_some]
  rw [Finset.sum_range_succ', List.getD_cons_zero]
  have htail : ∑ j ∈ range 8,
      (((((tkD180_S1_1.getD n []).getD i 0 :: List.replicate 8 0).getD (j + 1) 0 : ℕ) : ℚ) *
        F (i + 1) (j + 1)) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [List.getD_cons_succ, getD_replicate_zero]; simp
  rw [htail, zero_add, Nat.add_sub_cancel]

private theorem dot12_e0_12 (g : ℕ → ℚ) : dot12 e0_12 g = g 0 := by
  unfold dot12 e0_12
  rw [Finset.sum_range_succ']
  have htail : ∑ i ∈ range 11,
      (((1 :: List.replicate 11 0).getD (i + 1) 0 : ℕ) : ℚ) * g (i + 1) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [List.getD_cons_succ, getD_replicate_zero]; simp
  rw [htail, List.getD_cons_zero, zero_add]; norm_num

private theorem dot2_9_e00_9 (F : ℕ → ℕ → ℚ) : dot2_9 e00_9 F = F 0 0 := by
  unfold dot2_9 e00_9
  rw [Finset.sum_range_succ']
  have htailRows : ∑ i ∈ range 8, ∑ b ∈ range 9,
      ((((((1 :: List.replicate 8 0) :: List.replicate 8 (List.replicate 9 0)).getD (i + 1) []).getD b 0 : ℕ) : ℚ) *
        F (i + 1) b) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun b _ => by
      rw [List.getD_cons_succ, getD_replicate_val 8 _ [] (Finset.mem_range.1 ‹_›),
        getD_replicate_zero]
      simp
  rw [htailRows, zero_add, List.getD_cons_zero, Finset.sum_range_succ']
  have htailCols : ∑ j ∈ range 8,
      (((1 :: List.replicate 8 0).getD (j + 1) 0 : ℕ) : ℚ) * F 0 (j + 1) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [List.getD_cons_succ, getD_replicate_zero]; simp
  rw [htailCols, List.getD_cons_zero, zero_add]; norm_num

private theorem fSame_eq_dots (m n : ℕ) (gs : ℕ → ℚ) (gts gtd : ℕ → ℕ → ℚ) :
    fSame m n gs gts gtd =
      dot12 (pad12 (tkD180_S2_4.getD n [])) ((op1 127)^[m] gs) +
        dot2_9 (pad9 (tkD180_SJts.getD n [])) ((op2 126)^[m] gts) +
        dot2_9 (pad9 (tkD180_SJtd.getD n [])) ((op2 126)^[m] gtd) := by
  unfold fSame
  rw [dot12_pad12, dot2_9_pad9, dot2_9_pad9]
  simp only [kS2_4, kSJts, kSJtd, Finset.sum_add_distrib]
  ring

private theorem fTwoTs_eq_dots (m : ℕ) {n1 n2 : ℕ} (h12 : n1 ≤ n2) (gs : ℕ → ℚ) (gts gtd : ℕ → ℕ → ℚ) :
    fTwoTs m n1 n2 gs gts gtd =
      dot12 (pad12 ((tkD180_M_tri.getD (n1 - 1) []).getD (n2 - n1) [])) ((op1 127)^[m] gs) +
        dot2_9 (pad9 ((tkD180_Xts_tri.getD (n1 - 1) []).getD (n2 - n1) [])) ((op2 126)^[m] gts) +
        dot2_9 (pad9 ((tkD180_Xtd_tri.getD (n1 - 1) []).getD (n2 - n1) [])) ((op2 126)^[m] gtd) := by
  unfold fTwoTs
  rw [dot12_pad12, dot2_9_pad9, dot2_9_pad9]
  simp only [kM, kM_tri, kXts, kXts_tri, kXtd, kXtd_tri, if_pos h12, Finset.sum_add_distrib]
  ring

private theorem fTwoTd_eq_dot (m : ℕ) {n1 n2 : ℕ} (h12 : n1 ≤ n2) (gts gtd : ℕ → ℕ → ℚ) :
    fTwoTd m n1 n2 gts gtd =
      dot2_9 (pad9 ((tkD180_P11_tri.getD (n1 - 1) []).getD (n2 - n1) []))
        ((op2 30)^[min m 12] ((op2 122)^[m - min m 12] (fun x y => gts x y + 3 * gtd x y))) := by
  unfold fTwoTd
  rw [dot2_9_pad9]
  simp only [kP11, kP11_tri, if_pos h12]

private theorem fTwoTdSat_eq_dot (m : ℕ) {n1 n2 : ℕ} (h12 : n1 ≤ n2) (gts gtd : ℕ → ℕ → ℚ) :
    fTwoTdSat m n1 n2 gts gtd =
      dot2_9 (pad9 ((tkD180_P11_tri.getD (n1 - 1) []).getD (n2 - n1) []))
        ((op2 30)^[m] (fun x y => gts x y + 3 * gtd x y)) := by
  unfold fTwoTdSat
  rw [dot2_9_pad9]
  simp only [kP11, kP11_tri, if_pos h12]

private theorem fOneATs_eq_dots (m n1 : ℕ) (gs : ℕ → ℚ) (gts gtdSat : ℕ → ℕ → ℚ) :
    fOneATs m n1 gs gts gtdSat =
      dot12 (pad12 (tkD180_S1a_1.getD n1 [])) ((op1 31)^[m] gs) +
        dot2_9 (pad9_10 (tkD180_XAs.getD n1 [])) ((op2 30)^[m] gts) +
        dot2_9 (pad9_10 (tkD180_XAd.getD n1 [])) ((op2 30)^[m] gtdSat) := by
  unfold fOneATs
  rw [dot12_pad12, dot2_9_pad9_10, dot2_9_pad9_10]
  simp only [kS1a_1, kXAs, kXAd, Finset.sum_add_distrib]
  ring

private theorem fOneATd_eq_dot (m : ℕ) {n1 : ℕ} (h1 : 1 ≤ n1) (h7 : n1 ≤ 7)
    (gts gtdSat : ℕ → ℕ → ℚ) :
    fOneATd m n1 gts gtdSat =
      dot2_9 (s1Mat n1) ((op2 30)^[m] (fun x y => gts x y + 3 * gtdSat x y)) := by
  unfold fOneATd
  rw [dot2_9_s1Mat h1 h7]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [opB_iter_linear_add_smul 30 1 1 3 gts gtdSat m p 0]

private theorem dot12_mono_fn {k : List ℕ} {g g' : ℕ → ℚ} (h : ∀ c, g c ≤ g' c) :
    dot12 k g ≤ dot12 k g' := by
  unfold dot12
  exact Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (h c) (Nat.cast_nonneg _)

private theorem dot2_9_mono_fn {K : List (List ℕ)} {M M' : ℕ → ℕ → ℚ} (h : ∀ a b, M a b ≤ M' a b) :
    dot2_9 K M ≤ dot2_9 K M' := by
  unfold dot2_9
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (h a b) (Nat.cast_nonneg _)

private theorem pad12_length (row : List ℕ) : (pad12 row).length = 12 := by
  unfold pad12; simp

private theorem Sq_pad9 (M : List (List ℕ)) : Sq 9 (pad9 M) := by
  refine ⟨by unfold pad9; simp, fun r hr => ?_⟩
  unfold pad9 at hr
  simp only [List.mem_cons, List.mem_map, List.mem_range] at hr
  rcases hr with rfl | ⟨k, _, rfl⟩ <;> simp

private theorem Sq_pad9_10 (M : List (List ℕ)) : Sq 9 (pad9_10 M) := by
  refine ⟨by unfold pad9_10; simp, fun r hr => ?_⟩
  unfold pad9_10 at hr
  simp only [List.mem_cons, List.mem_map, List.mem_range] at hr
  rcases hr with rfl | ⟨k, _, rfl⟩ <;> simp

private theorem Sq_s1Mat (n : ℕ) : Sq 9 (s1Mat n) := by
  refine ⟨by unfold s1Mat; simp, fun r hr => ?_⟩
  unfold s1Mat at hr
  simp only [List.mem_cons, List.mem_map, List.mem_range] at hr
  rcases hr with rfl | ⟨k, _, rfl⟩ <;> simp

private theorem length_e0_12 : e0_12.length = 12 := by unfold e0_12; simp

private theorem Sq_e00_9 : Sq 9 e00_9 := by
  refine ⟨by unfold e00_9; simp, fun r hr => ?_⟩
  unfold e00_9 at hr
  simp only [List.mem_cons, List.mem_replicate] at hr
  rcases hr with rfl | ⟨_, rfl⟩ <;> simp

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
  rw [hpad, ← Nat.Ico_zero_eq_range]
  have hsh1 := Finset.sum_Ico_add' (fun p => ∑ r ∈ Ico 1 9,
    (((K.getD (p - 1) []).getD (r - 1) 0 : ℕ) : ℚ) * M p r) 0 8 1
  simp only [Nat.zero_add, Nat.Ico_zero_eq_range] at hsh1
  rw [← hsh1]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_range] at hp
  have hsh2 := Finset.sum_Ico_add' (fun r =>
    (((K.getD ((p + 1) - 1) []).getD (r - 1) 0 : ℕ) : ℚ) * M (p + 1) r) 0 8 1
  simp only [Nat.zero_add, Nat.Ico_zero_eq_range] at hsh2
  rw [← hsh2]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_range] at hr
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, hM (p + 1) (r + 1) (by omega) (by omega)]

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
  rw [hpad, ← Nat.Ico_zero_eq_range]
  have hsh := Finset.sum_Ico_add' (fun p => ∑ r ∈ range 9,
    (((K.getD (p - 1) []).getD r 0 : ℕ) : ℚ) * M p r) 0 8 1
  simp only [Nat.zero_add, Nat.Ico_zero_eq_range] at hsh
  rw [← hsh]
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_range] at hp hr
  rw [Nat.add_sub_cancel, hM (p + 1) r (by omega) (by omega)]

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
  rw [hpad, ← Nat.Ico_zero_eq_range]
  have hsh := Finset.sum_Ico_add' (fun p =>
    ((s1.getD (p - 1) 0 : ℕ) : ℚ) * (Mts p 0 + 3 * Mtd p 0)) 0 7 1
  simp only [Nat.zero_add, Nat.Ico_zero_eq_range] at hsh
  rw [← hsh]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [Nat.add_sub_cancel, hMts (j + 1) 0 (by omega) (by omega), hMtd (j + 1) 0 (by omega) (by omega)]

end Helpers

/-! ### Exact `stepDP` cell formulas and `initSt` properties -/

section StepCells

private theorem initSt_shape :
    StValidShape initSt.1 initSt.2.1 initSt.2.2.1 initSt.2.2.2 := by
  refine ⟨by simp [initSt], ?_, ?_, ?_⟩ <;>
  · refine ⟨by simp [initSt], fun r hr => ?_⟩
    simp only [initSt, List.mem_replicate] at hr
    rcases hr with ⟨_, rfl⟩
    simp

private theorem initSt_vfun11 (c : ℕ) : vfun11 initSt.1 c = (SCALE_DP : ℚ) := by
  unfold vfun11 initSt
  rw [getD_replicate_val 12 SCALE_DP 0 (by omega)]

private theorem initSt_mfun8_ts (a b : ℕ) : mfun8 initSt.2.1 a b = (SCALE_DP : ℚ) := by
  unfold mfun8 initSt
  rw [getD_replicate_val 9 _ [] (by omega), getD_replicate_val 9 SCALE_DP 0 (by omega)]

private theorem initSt_mfun8_td (a b : ℕ) : mfun8 initSt.2.2.1 a b = (SCALE_DP : ℚ) := by
  unfold mfun8 initSt
  rw [getD_replicate_val 9 _ [] (by omega), getD_replicate_val 9 SCALE_DP 0 (by omega)]

private theorem initSt_mfun8_tdSat (a b : ℕ) : mfun8 initSt.2.2.2 a b = (SCALE_DP : ℚ) := by
  unfold mfun8 initSt
  rw [getD_replicate_val 9 _ [] (by omega), getD_replicate_val 9 SCALE_DP 0 (by omega)]

private theorem dot12_step1T_127 {k : List ℕ} (hk : k.length = 12) {g : ℕ → ℚ} (hg : Clamped1 11 g) :
    dot12 (step1T 127 k) g = dot12 k (op1 127 g) := by
  simpa using dot12_step1T 127 hk hg

private theorem dot12_step1T_31 {k : List ℕ} (hk : k.length = 12) {g : ℕ → ℚ} (hg : Clamped1 11 g) :
    dot12 (step1T 31 k) g = dot12 k (op1 31 g) := by
  simpa using dot12_step1T 31 hk hg

private theorem dot2_9_step2T_126 {K : List (List ℕ)} (hK : Sq 9 K) {M : ℕ → ℕ → ℚ} (hM : Clamped2 8 M) :
    dot2_9 (step2T 126 K) M = dot2_9 K (op2 126 M) := by
  simpa using dot2_9_step2T 126 hK hM

private theorem dot2_9_step2T_122 {K : List (List ℕ)} (hK : Sq 9 K) {M : ℕ → ℕ → ℚ} (hM : Clamped2 8 M) :
    dot2_9 (step2T 122 K) M = dot2_9 K (op2 122 M) := by
  simpa using dot2_9_step2T 122 hK hM

private theorem dot2_9_step2T_30 {K : List (List ℕ)} (hK : Sq 9 K) {M : ℕ → ℕ → ℚ} (hM : Clamped2 8 M) :
    dot2_9 (step2T 30 K) M = dot2_9 K (op2 30 M) := by
  simpa using dot2_9_step2T 30 hK hM

private theorem dot12_iter_step1T_31 {k : List ℕ} (hk : k.length = 12) {g : ℕ → ℚ} (hg : Clamped1 11 g)
    (m : ℕ) : dot12 (iter (step1T 31) m k) g = dot12 k ((op1 31)^[m] g) := by
  simpa using dot12_iter_step1T 31 hk hg m

private theorem dot2_9_iter_step2T_30 {K : List (List ℕ)} (hK : Sq 9 K) {M : ℕ → ℕ → ℚ} (hM : Clamped2 8 M)
    (m : ℕ) : dot2_9 (iter (step2T 30) m K) M = dot2_9 K ((op2 30)^[m] M) := by
  simpa using dot2_9_iter_step2T 30 hK hM m

private abbrev op1_iter_clamped {L : ℕ} {w : ℚ} {g : ℕ → ℚ} (h : Clamped1 L g) (n : ℕ) :
    Clamped1 L ((op1 w)^[n] g) := opA_iter_clamped h n

private abbrev op2_iter_clamped {L : ℕ} {w : ℚ} {M : ℕ → ℕ → ℚ} (h : Clamped2 L M) (n : ℕ) :
    Clamped2 L ((op2 w)^[n] M) := opB_iter_clamped h n

private theorem getD_cons_append_lt {α : Type} (x : α) (l t : List α) (d : α)
    {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ l.length) :
    (x :: l ++ t).getD n d = l.getD (n - 1) d := by
  rw [List.cons_append, show n = (n - 1) + 1 by omega, List.getD_cons_succ,
    getD_append_lt _ _ _ _ (by omega), Nat.add_sub_cancel]

private theorem getD_map_range0 {α : Type} (n k : ℕ) (f : ℕ → α) (d : α) (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

private theorem getD_map_range1 {α : Type} (s n k : ℕ) (f : ℕ → α) (d : α) (hk : k < n) :
    ((List.range' s n).map f).getD k d = f (s + k) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' hk]
  simp

private theorem stepDP_vs_mid_eq (q n : ℕ) {Vs : List ℕ} {Vts Vtd VtdSat : List (List ℕ)}
    (hSt : StValidShape Vs Vts Vtd VtdSat) (hn1 : 1 ≤ n) (hn10 : n ≤ 10) (hnq : n ≤ q) :
    ∃ a b : ℕ, 0 < b ∧
      vfun11 (stepDP q (Vs, Vts, Vtd, VtdSat)).1 n = ((min SCALE_DP (divCeil a b) : ℕ) : ℚ) ∧
      (a : ℚ) = fSame (q - n) n (vfun11 Vs) (mfun8 Vts) (mfun8 Vtd) ∧
      (b : ℚ) = 128 * 32 ^ n * scB96 * 128 ^ (q - n) := by
  dsimp only [stepDP, densFor, stepLayer]
  obtain ⟨k, hk, hk10⟩ : ∃ k, n = k + 1 ∧ k < 10 := ⟨n - 1, by omega, by omega⟩
  let rows := (List.range' 1 10).map fun n =>
    if n ≤ min q 10 then
      min SCALE_DP (divCeil
        (dot (tkD180_S2_4.getD n []) (List.drop 1 ((wins (step1 127) q 14 Vs).getD n [])) +
          (dot2_11 (tkD180_SJts.getD n []) ((wins (step2 126) q 14 Vts).getD n []) +
            dot2_11 (tkD180_SJtd.getD n []) ((wins (step2 126) q 14 Vtd).getD n [])))
        ((List.map (fun n => 128 * 32 ^ n * B96 * 128 ^ (q - n)) (List.range 11)).getD n 1))
    else 0
  have hcell : (0 :: rows ++ [if 11 ≤ q then
      min SCALE_DP (divCeil
        (((wins (step1 31) q 7 Vs).headD []).headD 0 +
          7 * (((wins (step2 30) q 7 Vts).headD []).headD []).headD 0 +
          24 * (((wins (step2 30) q 7 VtdSat).headD []).headD []).headD 0)
        (32 * 32 ^ q))
      else 0]).getD n 0 = rows.getD (n - 1) 0 :=
    getD_cons_append_lt 0 rows _ 0 hn1 (by dsimp only [rows]; simp; omega)
  have hget : rows.getD (n - 1) 0 =
      min SCALE_DP (divCeil
        (dot (tkD180_S2_4.getD n []) (List.drop 1 ((wins (step1 127) q 14 Vs).getD n [])) +
          (dot2_11 (tkD180_SJts.getD n []) ((wins (step2 126) q 14 Vts).getD n []) +
            dot2_11 (tkD180_SJtd.getD n []) ((wins (step2 126) q 14 Vtd).getD n [])))
        ((List.map (fun n => 128 * 32 ^ n * B96 * 128 ^ (q - n)) (List.range 11)).getD n 1)) := by
    dsimp only [rows]
    rw [getD_map_range1 1 10 (n - 1) _ 0 (by omega),
      show 1 + (n - 1) = n by omega, if_pos (by omega)]
  have hden_pos : 0 < (List.map (fun n => 128 * 32 ^ n * B96 * 128 ^ (q - n)) (List.range 11)).getD n 1 :=
    densVs_pos q n hn10
  have hden : (((List.map (fun n => 128 * 32 ^ n * B96 * 128 ^ (q - n)) (List.range 11)).getD n 1 : ℕ) : ℚ) =
      128 * 32 ^ n * scB96 * 128 ^ (q - n) := by
    have := densVs_getD q n hn10
    dsimp only [densFor] at this
    exact this
  refine ⟨dot (tkD180_S2_4.getD n []) (List.drop 1 ((wins (step1 127) q 14 Vs).getD n [])) +
      (dot2_11 (tkD180_SJts.getD n []) ((wins (step2 126) q 14 Vts).getD n []) +
        dot2_11 (tkD180_SJtd.getD n []) ((wins (step2 126) q 14 Vtd).getD n [])),
    (List.map (fun n => 128 * 32 ^ n * B96 * 128 ^ (q - n)) (List.range 11)).getD n 1,
    hden_pos, ?_, ?_, hden⟩
  · rw [vfun11_eq _ (by omega : n ≤ 11), hcell, hget]
  · have hw1 : (wins (step1 127) q 14 Vs).getD n [] = iter (step1 127) (q - n) Vs :=
      getD_wins _ _ _ _ _ n (by omega)
    have hw1_len : ((wins (step1 127) q 14 Vs).getD n []).length = 12 := by
      rw [hw1]; exact length_iter_step1 127 Vs hSt.vs_len (q - n)
    have hs2_len : (tkD180_S2_4.getD n []).length ≤ 11 := by
      rw [tkShapeD180.S2_row n hn1 hn10]; omega
    have hS2 : ((dot (tkD180_S2_4.getD n []) (((wins (step1 127) q 14 Vs).getD n []).drop 1) : ℕ) : ℚ) =
        ∑ v ∈ Ico 1 12, kS2_4 n v * (op1 127)^[q - n] (vfun11 Vs) v := by
      rw [dot_eq_range _ _ 11 (by rw [List.length_drop, hw1_len]) hs2_len]
      push_cast
      rw [show (12 : ℕ) = 11 + 1 by rfl, ← Nat.Ico_zero_eq_range]
      have hsh := Finset.sum_Ico_add' (fun v => kS2_4 n v * (op1 127)^[q - n] (vfun11 Vs) v) 0 11 1
      simp only [Nat.zero_add, Nat.Ico_zero_eq_range] at hsh
      rw [← hsh]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [getD_drop, Nat.add_comm 1 i, hw1, ← vfun11_eq _ (by omega : i + 1 ≤ 11),
        vfun11_iter_step1 127 Vs hSt.vs_len (q - n) (i + 1)]
      norm_num [kS2_4]
    have hws_ts : Sq 9 ((wins (step2 126) q 14 Vts).getD n []) := by
      rw [getD_wins _ _ _ _ _ n (by omega)]; exact Sq_iter_step2 126 hSt.vts_sq (q - n)
    have hws_td : Sq 9 ((wins (step2 126) q 14 Vtd).getD n []) := by
      rw [getD_wins _ _ _ _ _ n (by omega)]; exact Sq_iter_step2 126 hSt.vtd_sq (q - n)
    have hSJts : ((dot2_11 (tkD180_SJts.getD n []) ((wins (step2 126) q 14 Vts).getD n []) : ℕ) : ℚ) =
        ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kSJts n p r * (op2 126)^[q - n] (mfun8 Vts) p r := by
      refine dot2_11_Ico _ _ _ (tkShapeD180.SJts_mat n hn1 hn10)
        (by split_ifs <;> omega) (by split_ifs <;> omega) _ hws_ts _ fun p r hp hr => ?_
      rw [getD_wins _ _ _ _ _ n (by omega), ← mfun8_eq _ hp hr,
        mfun8_iter_step2 126 hSt.vts_sq (q - n) p r]
      norm_num
    have hSJtd : ((dot2_11 (tkD180_SJtd.getD n []) ((wins (step2 126) q 14 Vtd).getD n []) : ℕ) : ℚ) =
        ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kSJtd n p r * (op2 126)^[q - n] (mfun8 Vtd) p r := by
      refine dot2_11_Ico _ _ _ (tkShapeD180.SJtd_mat n hn1 hn10)
        (by split_ifs <;> omega) (by split_ifs <;> omega) _ hws_td _ fun p r hp hr => ?_
      rw [getD_wins _ _ _ _ _ n (by omega), ← mfun8_eq _ hp hr,
        mfun8_iter_step2 126 hSt.vtd_sq (q - n) p r]
      norm_num
    rw [Nat.cast_add, Nat.cast_add, hS2, hSJts, hSJtd, fSame]
    simp only [← Finset.sum_add_distrib]

private theorem stepDP_sat_eq (q : ℕ) {Vs : List ℕ} {Vts Vtd VtdSat : List (List ℕ)}
    (hSt : StValidShape Vs Vts Vtd VtdSat) :
    ∃ a b c d : ℕ, 0 < d ∧
      vfun11 (stepDP q (Vs, Vts, Vtd, VtdSat)).1 11 =
        (if 11 ≤ q then ((min SCALE_DP (divCeil (a + 7 * b + 24 * c) (32 * d)) : ℕ) : ℚ) else 0) ∧
      mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.1 8 8 =
        (if 16 ≤ q then ((min SCALE_DP (divCeil (a + 7 * b + 24 * c) (32 * d)) : ℕ) : ℚ) else 0) ∧
      mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.2.1 8 8 =
        (if 16 ≤ q then ((min SCALE_DP (divCeil (b + 3 * c) (4 * d)) : ℕ) : ℚ) else 0) ∧
      mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.2.2 8 8 =
        (if 16 ≤ q then ((min SCALE_DP (divCeil (b + 3 * c) (4 * d)) : ℕ) : ℚ) else 0) ∧
      (a : ℚ) = (op1 31)^[q] (vfun11 Vs) 0 ∧
      (b : ℚ) = (op2 30)^[q] (mfun8 Vts) 0 0 ∧
      (c : ℚ) = (op2 30)^[q] (mfun8 VtdSat) 0 0 ∧
      (d : ℚ) = 32 ^ q := by
  dsimp only [stepDP, densFor, stepLayer]
  refine ⟨((wins (step1 31) q 7 Vs).headD []).headD 0,
    (((wins (step2 30) q 7 Vts).headD []).headD []).headD 0,
    (((wins (step2 30) q 7 VtdSat).headD []).headD []).headD 0,
    32 ^ q, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by push_cast; rfl⟩
  · rw [vfun11_eq _ (by omega : 11 ≤ 11), List.cons_append, List.getD_cons_succ,
      getD_append_ge _ _ _ _ (by simp), List.length_map, List.length_range',
      show 10 - 10 = 0 by omega, List.getD_cons_zero]
    split_ifs <;> simp
  · rw [mfun8_eq _ (by omega : 8 ≤ 8) (by omega : 8 ≤ 8), getD_mkSym9_88 _ _ _ (by simp)]
    split_ifs <;> simp
  · rw [mfun8_eq _ (by omega : 8 ≤ 8) (by omega : 8 ≤ 8), getD_mkSym9_88 _ _ _ (by simp)]
    split_ifs <;> simp
  · rw [mfun8_eq _ (by omega : 8 ≤ 8) (by omega : 8 ≤ 8), getD_mkSym9_88 _ _ _ (by simp)]
    split_ifs <;> simp
  · have h0 := getD_wins (step1 31) [] q 7 Vs 0 (Nat.zero_le _)
    simp_rw [List.headD_eq_getD]
    rw [h0, Nat.sub_zero, ← vfun11_eq _ (by omega : 0 ≤ 11),
      vfun11_iter_step1 31 Vs hSt.vs_len q 0]
    norm_num
  · have h0 := getD_wins (step2 30) [] q 7 Vts 0 (Nat.zero_le _)
    simp_rw [List.headD_eq_getD]
    rw [h0, Nat.sub_zero, ← mfun8_eq _ (by omega : 0 ≤ 8) (by omega : 0 ≤ 8),
      mfun8_iter_step2 30 hSt.vts_sq q 0 0]
    norm_num
  · have h0 := getD_wins (step2 30) [] q 7 VtdSat 0 (Nat.zero_le _)
    simp_rw [List.headD_eq_getD]
    rw [h0, Nat.sub_zero, ← mfun8_eq _ (by omega : 0 ≤ 8) (by omega : 0 ≤ 8),
      mfun8_iter_step2 30 hSt.vtdSat_sq q 0 0]
    norm_num

private theorem stepDP_vts_tri_eq (q n1 n2 : ℕ) {Vs : List ℕ} {Vts Vtd VtdSat : List (List ℕ)}
    (hSt : StValidShape Vs Vts Vtd VtdSat) (h1 : 1 ≤ n1) (h12 : n1 ≤ n2) (h2 : n2 ≤ 7)
    (hq : n1 + n2 ≤ q) :
    ∃ a b : ℕ, 0 < b ∧
      mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.1 n1 n2 =
        ((min SCALE_DP (divCeil a b) : ℕ) : ℚ) ∧
      (a : ℚ) = fTwoTs (q - (n1 + n2)) n1 n2 (vfun11 Vs) (mfun8 Vts) (mfun8 Vtd) ∧
      (b : ℚ) = 128 * 32 ^ (n1 + n2) * scB96 ^ 2 * 128 ^ (q - (n1 + n2)) := by
  dsimp only [stepDP, densFor, stepLayer]
  set i := n1 - 1; set j := n2 - n1; set rem := n1 + n2
  have hi : i < 7 := by omega
  have hj : j < 7 - i := by omega
  have hrem : 2 * (i + 1) + j = rem := by omega
  set dRow := (List.map (fun i =>
    let n1 := i + 1
    (List.range (7 - i)).map fun j =>
      let rem := 2 * n1 + j
      if rem ≤ q then 128 * 32 ^ rem * B96sq * 128 ^ (q - rem) else 1) (List.range 7)).getD i []
  have hden_pos : 0 < dRow.getD j 1 := densTs_pos q i j hi hj
  have hden : ((dRow.getD j 1 : ℕ) : ℚ) = 128 * 32 ^ rem * scB96 ^ 2 * 128 ^ (q - rem) := by
    have h := densTs_getD q i j hi hj (by rw [hrem]; exact hq)
    dsimp only [densFor] at h
    rw [hrem] at h
    exact h
  let num :=
    dot ((tkD180_M_tri.getD i []).getD j []) (List.drop 1 ((wins (step1 127) q 14 Vs).getD rem [])) +
      (dot2_11 ((tkD180_Xts_tri.getD i []).getD j []) ((wins (step2 126) q 14 Vts).getD rem []) +
        dot2_11 ((tkD180_Xtd_tri.getD i []).getD j []) ((wins (step2 126) q 14 Vtd).getD rem []))
  refine ⟨num, dRow.getD j 1, hden_pos, ?_, ?_, hden⟩
  · rw [mfun8_eq _ (by omega : n1 ≤ 8) (by omega : n2 ≤ 8),
      getD_mkSym9_tri _ _ _ (map_range7_len _ fun k hk => by simp) h1 h12 h2,
      getD_map_range0 7 i _ [] hi, getD_map_range0 (7 - i) j _ 0 hj]
    simp only [hrem, hq, ↓reduceIte]
    rfl
  · have hw1 : (wins (step1 127) q 14 Vs).getD rem [] = iter (step1 127) (q - rem) Vs :=
      getD_wins _ _ _ _ _ rem (by omega)
    have hw1_len : ((wins (step1 127) q 14 Vs).getD rem []).length = 12 := by
      rw [hw1]; exact length_iter_step1 127 Vs hSt.vs_len (q - rem)
    have hm_len : ((tkD180_M_tri.getD i []).getD j []).length ≤ 11 := by
      rw [tkShapeD180.M_tri_cell i hi j hj]; omega
    have hM : ((dot ((tkD180_M_tri.getD i []).getD j [])
        (List.drop 1 ((wins (step1 127) q 14 Vs).getD rem [])) : ℕ) : ℚ) =
        ∑ t ∈ Ico 1 12, kM n1 n2 t * (op1 127)^[q - rem] (vfun11 Vs) t := by
      rw [dot_eq_range _ _ 11 (by rw [List.length_drop, hw1_len]) hm_len]
      push_cast
      have hsh := Finset.sum_Ico_add' (fun t => kM n1 n2 t * (op1 127)^[q - rem] (vfun11 Vs) t) 0 11 1
      simp only [Nat.zero_add, Nat.Ico_zero_eq_range] at hsh
      rw [← hsh]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_range] at ht
      rw [getD_drop, Nat.add_comm 1 t, hw1, ← vfun11_eq _ (by omega : t + 1 ≤ 11),
        vfun11_iter_step1 127 Vs hSt.vs_len (q - rem) (t + 1)]
      norm_num [kM, kM_tri, if_pos h12, i, j]
    have hws_ts : Sq 9 ((wins (step2 126) q 14 Vts).getD rem []) := by
      rw [getD_wins _ _ _ _ _ rem (by omega)]; exact Sq_iter_step2 126 hSt.vts_sq (q - rem)
    have hws_td : Sq 9 ((wins (step2 126) q 14 Vtd).getD rem []) := by
      rw [getD_wins _ _ _ _ _ rem (by omega)]; exact Sq_iter_step2 126 hSt.vtd_sq (q - rem)
    have hXts : ((dot2_11 ((tkD180_Xts_tri.getD i []).getD j [])
        ((wins (step2 126) q 14 Vts).getD rem []) : ℕ) : ℚ) =
        ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kXts n1 n2 p r * (op2 126)^[q - rem] (mfun8 Vts) p r := by
      refine (dot2_11_Ico _ _ _ (tkShapeD180.Xts_tri_cell i hi j hj) (Nat.min_le_right _ _)
        (Nat.min_le_right _ _) _ hws_ts ((op2 126)^[q - rem] (mfun8 Vts)) fun p r hp hr => ?_).trans ?_
      · rw [getD_wins _ _ _ _ _ rem (by omega), ← mfun8_eq _ hp hr,
          mfun8_iter_step2 126 hSt.vts_sq (q - rem) p r]
        norm_num
      · simp only [kXts, kXts_tri, if_pos h12, i, j]
    have hXtd : ((dot2_11 ((tkD180_Xtd_tri.getD i []).getD j [])
        ((wins (step2 126) q 14 Vtd).getD rem []) : ℕ) : ℚ) =
        ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kXtd n1 n2 p r * (op2 126)^[q - rem] (mfun8 Vtd) p r := by
      refine (dot2_11_Ico _ _ _ (tkShapeD180.Xtd_tri_cell i hi j hj) (Nat.min_le_right _ _)
        (Nat.min_le_right _ _) _ hws_td ((op2 126)^[q - rem] (mfun8 Vtd)) fun p r hp hr => ?_).trans ?_
      · rw [getD_wins _ _ _ _ _ rem (by omega), ← mfun8_eq _ hp hr,
          mfun8_iter_step2 126 hSt.vtd_sq (q - rem) p r]
        norm_num
      · simp only [kXtd, kXtd_tri, if_pos h12, i, j]
    dsimp only [num]
    rw [Nat.cast_add, Nat.cast_add, hM, hXts, hXtd, fTwoTs]
    simp only [← Finset.sum_add_distrib]

private theorem stepDP_vtd_tri_eq (q n1 n2 : ℕ) {Vs : List ℕ} {Vts Vtd VtdSat : List (List ℕ)}
    (hSt : StValidShape Vs Vts Vtd VtdSat) (h1 : 1 ≤ n1) (h12 : n1 ≤ n2) (h2 : n2 ≤ 7)
    (hq : n1 + n2 ≤ q) :
    ∃ a b : ℕ, 0 < b ∧
      mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.2.1 n1 n2 =
        ((min SCALE_DP (divCeil a b) : ℕ) : ℚ) ∧
      (a : ℚ) = fTwoTd (q - (n1 + n2)) n1 n2 (mfun8 Vts) (mfun8 Vtd) ∧
      (b : ℚ) = 4 * 32 ^ (n1 + n2) * scB96 ^ 2 *
        (32 ^ min (q - (n1 + n2)) 12 * 124 ^ (q - (n1 + n2) - min (q - (n1 + n2)) 12)) := by
  dsimp only [stepDP, densFor, stepLayer]
  set i := n1 - 1; set j := n2 - n1; set rem := n1 + n2
  have hi : i < 7 := by omega
  have hj : j < 7 - i := by omega
  have hrem : 2 * (i + 1) + j = rem := by omega
  set dRow := (List.map (fun i =>
    let n1 := i + 1
    (List.range (7 - i)).map fun j =>
      let rem := 2 * n1 + j
      if rem ≤ q then
        let r := q - rem
        4 * 32 ^ rem * B96sq * (32 ^ min r 12 * 124 ^ (r - min r 12))
      else 1) (List.range 7)).getD i []
  have hden_pos : 0 < dRow.getD j 1 := densTd_pos q i j hi hj
  have hden : ((dRow.getD j 1 : ℕ) : ℚ) =
      4 * 32 ^ rem * scB96 ^ 2 * (32 ^ min (q - rem) 12 * 124 ^ (q - rem - min (q - rem) 12)) := by
    have h := densTd_getD q i j hi hj (by rw [hrem]; exact hq)
    dsimp only [densFor] at h
    rw [hrem] at h
    exact h
  let Wunsat := addMat3 Vts Vtd
  let wtdKE := scanRemTd q 14 Wunsat
  let num := dot2_11 ((tkD180_P11_tri.getD i []).getD j []) (wtdKE.getD rem [])
  refine ⟨num, dRow.getD j 1, hden_pos, ?_, ?_, hden⟩
  · rw [mfun8_eq _ (by omega : n1 ≤ 8) (by omega : n2 ≤ 8),
      getD_mkSym9_tri _ _ _ (map_range7_len _ fun k hk => by simp) h1 h12 h2,
      getD_map_range0 7 i _ [] hi, getD_map_range0 (7 - i) j _ 0 hj]
    simp only [hrem, hq, ↓reduceIte]
    rfl
  · have hW : Sq 9 Wunsat := Sq_addMat3 hSt.vts_sq hSt.vtd_sq
    have hws : Sq 9 (wtdKE.getD rem []) := Sq_getD_scanRemTd q 14 hW (by omega)
    have hadd : mfun8 Wunsat = fun x y => mfun8 Vts x y + 3 * mfun8 Vtd x y :=
      funext fun x => funext fun y => mfun8_addMat3 hSt.vts_sq hSt.vtd_sq x y
    have hIco := dot2_11_Ico ((tkD180_P11_tri.getD i []).getD j []) (i + 1) (i + 1 + j)
      (tkShapeD180.P11_tri_cell i hi j hj) (by omega) (by omega) (wtdKE.getD rem []) hws
      ((op2 30)^[min (q - rem) 12] ((op2 122)^[q - rem - min (q - rem) 12]
        (fun x y => mfun8 Vts x y + 3 * mfun8 Vtd x y)))
      (fun p r hp hr => by
        rw [← mfun8_eq _ hp hr, mfun8_getD_scanRemTd q 14 hW (by omega) p r, hadd])
    dsimp only [num]
    rw [hIco, fTwoTd]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
    simp only [kP11, kP11_tri, if_pos h12, i, j]

private theorem stepDP_vtdSat_tri_eq (q n1 n2 : ℕ) {Vs : List ℕ} {Vts Vtd VtdSat : List (List ℕ)}
    (hSt : StValidShape Vs Vts Vtd VtdSat) (h1 : 1 ≤ n1) (h12 : n1 ≤ n2) (h2 : n2 ≤ 7)
    (hq : n1 + n2 ≤ q) :
    ∃ a b : ℕ, 0 < b ∧
      mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.2.2 n1 n2 =
        ((min SCALE_DP (divCeil a b) : ℕ) : ℚ) ∧
      (a : ℚ) = fTwoTdSat (q - (n1 + n2)) n1 n2 (mfun8 Vts) (mfun8 Vtd) ∧
      (b : ℚ) = 4 * 32 ^ (n1 + n2) * scB96 ^ 2 * 32 ^ (q - (n1 + n2)) := by
  dsimp only [stepDP, densFor, stepLayer]
  set i := n1 - 1; set j := n2 - n1; set rem := n1 + n2
  have hi : i < 7 := by omega
  have hj : j < 7 - i := by omega
  have hrem : 2 * (i + 1) + j = rem := by omega
  set dRow := (List.map (fun i =>
    let n1 := i + 1
    (List.range (7 - i)).map fun j =>
      let rem := 2 * n1 + j
      if rem ≤ q then 4 * 32 ^ rem * B96sq * 32 ^ (q - rem) else 1) (List.range 7)).getD i []
  have hden_pos : 0 < dRow.getD j 1 := dens32_pos q i j hi hj
  have hden : ((dRow.getD j 1 : ℕ) : ℚ) = 4 * 32 ^ rem * scB96 ^ 2 * 32 ^ (q - rem) := by
    have h := dens32_getD q i j hi hj (by rw [hrem]; exact hq)
    dsimp only [densFor] at h
    rw [hrem] at h
    exact h
  let Wunsat := addMat3 Vts Vtd
  let wtd32 := wins (step2 30) q 14 Wunsat
  let num := dot2_11 ((tkD180_P11_tri.getD i []).getD j []) (wtd32.getD rem [])
  refine ⟨num, dRow.getD j 1, hden_pos, ?_, ?_, hden⟩
  · rw [mfun8_eq _ (by omega : n1 ≤ 8) (by omega : n2 ≤ 8),
      getD_mkSym9_tri _ _ _ (map_range7_len _ fun k hk => by simp) h1 h12 h2,
      getD_map_range0 7 i _ [] hi, getD_map_range0 (7 - i) j _ 0 hj]
    simp only [hrem, hq, ↓reduceIte]
    rfl
  · have hW : Sq 9 Wunsat := Sq_addMat3 hSt.vts_sq hSt.vtd_sq
    have hws : Sq 9 (wtd32.getD rem []) := by
      dsimp only [wtd32]
      rw [getD_wins _ _ _ _ _ rem (by omega)]; exact Sq_iter_step2 30 hW (q - rem)
    have hadd : mfun8 Wunsat = fun x y => mfun8 Vts x y + 3 * mfun8 Vtd x y :=
      funext fun x => funext fun y => mfun8_addMat3 hSt.vts_sq hSt.vtd_sq x y
    have hIco := dot2_11_Ico ((tkD180_P11_tri.getD i []).getD j []) (i + 1) (i + 1 + j)
      (tkShapeD180.P11_tri_cell i hi j hj) (by omega) (by omega) (wtd32.getD rem []) hws
      ((op2 30)^[q - rem] (fun x y => mfun8 Vts x y + 3 * mfun8 Vtd x y))
      (fun p r hp hr => by
        dsimp only [wtd32]
        rw [getD_wins _ _ _ _ _ rem (by omega), ← mfun8_eq _ hp hr,
          mfun8_iter_step2 30 hW (q - rem) p r, hadd]
        norm_num)
    dsimp only [num]
    rw [hIco, fTwoTdSat]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
    simp only [kP11, kP11_tri, if_pos h12, i, j]

private theorem stepDP_vts_b8_eq (q n1 : ℕ) {Vs : List ℕ} {Vts Vtd VtdSat : List (List ℕ)}
    (hSt : StValidShape Vs Vts Vtd VtdSat) (h1 : 1 ≤ n1) (h7 : n1 ≤ 7) (hq : n1 + 8 ≤ q) :
    ∃ a b : ℕ, 0 < b ∧
      mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.1 n1 8 =
        ((min SCALE_DP (divCeil a b) : ℕ) : ℚ) ∧
      (a : ℚ) = fOneATs (q - n1) n1 (vfun11 Vs) (mfun8 Vts) (mfun8 VtdSat) ∧
      (b : ℚ) = 128 * 32 ^ n1 * scB96 * 32 ^ (q - n1) := by
  dsimp only [stepDP, densFor, stepLayer]
  set i := n1 - 1
  have hi : i < 7 := by omega
  have hi1 : i + 1 = n1 := by omega
  set dB8 := List.map (fun i => let n1 := i + 1; 32 ^ n1 * B96 * 32 ^ (q - n1)) (List.range 7)
  have hden_pos : 0 < 128 * dB8.getD i 1 := Nat.mul_pos (by decide) (densB8_pos q i hi)
  have hden : ((128 * dB8.getD i 1 : ℕ) : ℚ) = 128 * 32 ^ n1 * scB96 * 32 ^ (q - n1) := by
    have h := densB8_getD q i hi
    dsimp only [densFor] at h
    rw [Nat.cast_mul, h, hi1]; norm_num; ring
  let w1sat := wins (step1 31) q 7 Vs
  let w2tss := wins (step2 30) q 7 Vts
  let w2tdss := wins (step2 30) q 7 VtdSat
  let num :=
    dot (tkD180_S1a_1.getD n1 []) (List.drop 1 (w1sat.getD n1 [])) +
      (dot2_10 (tkD180_XAs.getD n1 []) (w2tss.getD n1 []) +
        dot2_10 (tkD180_XAd.getD n1 []) (w2tdss.getD n1 []))
  refine ⟨num, 128 * dB8.getD i 1, hden_pos, ?_, ?_, hden⟩
  · rw [mfun8_eq _ (by omega : n1 ≤ 8) (by omega : 8 ≤ 8), ← hi1,
      getD_mkSym9_b8_right _ _ _ (map_range7_len _ fun k hk => by simp) ⟨i, hi⟩]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    simp only [Option.map_some, Option.getD_some, hi1, hq, ↓reduceIte]
    rfl
  · have hw1 : w1sat.getD n1 [] = iter (step1 31) (q - n1) Vs := getD_wins _ _ _ _ _ n1 (by omega)
    have hw1_len : (w1sat.getD n1 []).length = 12 := by
      rw [hw1]; exact length_iter_step1 31 Vs hSt.vs_len (q - n1)
    have hs1a_len : (tkD180_S1a_1.getD n1 []).length ≤ 11 := by
      rw [tkShapeD180.S1a_row n1 h1 h7]; omega
    have hS1a : ((dot (tkD180_S1a_1.getD n1 []) (List.drop 1 (w1sat.getD n1 [])) : ℕ) : ℚ) =
        ∑ v ∈ Ico 1 12, kS1a_1 n1 v * (op1 31)^[q - n1] (vfun11 Vs) v := by
      rw [dot_eq_range _ _ 11 (by rw [List.length_drop, hw1_len]) hs1a_len]
      push_cast
      have hsh := Finset.sum_Ico_add' (fun v => kS1a_1 n1 v * (op1 31)^[q - n1] (vfun11 Vs) v) 0 11 1
      simp only [Nat.zero_add, Nat.Ico_zero_eq_range] at hsh
      rw [← hsh]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [Finset.mem_range] at hv
      rw [getD_drop, Nat.add_comm 1 v, hw1, ← vfun11_eq _ (by omega : v + 1 ≤ 11),
        vfun11_iter_step1 31 Vs hSt.vs_len (q - n1) (v + 1)]
      norm_num [kS1a_1]
    have hws_ts : Sq 9 (w2tss.getD n1 []) := by
      dsimp only [w2tss]; rw [getD_wins _ _ _ _ _ n1 (by omega)]; exact Sq_iter_step2 30 hSt.vts_sq (q - n1)
    have hws_td : Sq 9 (w2tdss.getD n1 []) := by
      dsimp only [w2tdss]; rw [getD_wins _ _ _ _ _ n1 (by omega)]; exact Sq_iter_step2 30 hSt.vtdSat_sq (q - n1)
    have hXAs : ((dot2_10 (tkD180_XAs.getD n1 []) (w2tss.getD n1 []) : ℕ) : ℚ) =
        ∑ p ∈ Ico 1 9, ∑ r ∈ range 9, kXAs n1 p r * (op2 30)^[q - n1] (mfun8 Vts) p r := by
      refine dot2_10_Ico _ _ (tkShapeD180.XAs_mat n1 h1 h7) (by omega) _ hws_ts _ fun p r hp hr => ?_
      dsimp only [w2tss]
      rw [getD_wins _ _ _ _ _ n1 (by omega), ← mfun8_eq _ hp hr,
        mfun8_iter_step2 30 hSt.vts_sq (q - n1) p r]
      norm_num
    have hXAd : ((dot2_10 (tkD180_XAd.getD n1 []) (w2tdss.getD n1 []) : ℕ) : ℚ) =
        ∑ p ∈ Ico 1 9, ∑ r ∈ range 9, kXAd n1 p r * (op2 30)^[q - n1] (mfun8 VtdSat) p r := by
      refine dot2_10_Ico _ _ (tkShapeD180.XAd_mat n1 h1 h7) (by omega) _ hws_td _ fun p r hp hr => ?_
      dsimp only [w2tdss]
      rw [getD_wins _ _ _ _ _ n1 (by omega), ← mfun8_eq _ hp hr,
        mfun8_iter_step2 30 hSt.vtdSat_sq (q - n1) p r]
      norm_num
    dsimp only [num]
    rw [Nat.cast_add, Nat.cast_add, hS1a, hXAs, hXAd, fOneATs]
    simp only [← Finset.sum_add_distrib]

private theorem stepDP_vtd_b8_eq (q n1 : ℕ) {Vs : List ℕ} {Vts Vtd VtdSat : List (List ℕ)}
    (hSt : StValidShape Vs Vts Vtd VtdSat) (h1 : 1 ≤ n1) (h7 : n1 ≤ 7) (hq : n1 + 8 ≤ q) :
    ∃ a b : ℕ, 0 < b ∧
      mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.2.1 n1 8 =
        ((min SCALE_DP (divCeil a b) : ℕ) : ℚ) ∧
      mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.2.2 n1 8 =
        ((min SCALE_DP (divCeil a b) : ℕ) : ℚ) ∧
      (a : ℚ) = fOneATd (q - n1) n1 (mfun8 Vts) (mfun8 VtdSat) ∧
      (b : ℚ) = 4 * 32 ^ n1 * scB96 * 32 ^ (q - n1) := by
  dsimp only [stepDP, densFor, stepLayer]
  set i := n1 - 1
  have hi : i < 7 := by omega
  have hi1 : i + 1 = n1 := by omega
  set dB8 := List.map (fun i => let n1 := i + 1; 32 ^ n1 * B96 * 32 ^ (q - n1)) (List.range 7)
  have hden_pos : 0 < 4 * dB8.getD i 1 := Nat.mul_pos (by decide) (densB8_pos q i hi)
  have hden : ((4 * dB8.getD i 1 : ℕ) : ℚ) = 4 * 32 ^ n1 * scB96 * 32 ^ (q - n1) := by
    have h := densB8_getD q i hi
    dsimp only [densFor] at h
    rw [Nat.cast_mul, h, hi1]; norm_num; ring
  let w2tss := wins (step2 30) q 7 Vts
  let w2tdss := wins (step2 30) q 7 VtdSat
  let num := dotS1Td (tkD180_S1_1.getD n1 []) (w2tss.getD n1 []) (w2tdss.getD n1 [])
  refine ⟨num, 4 * dB8.getD i 1, hden_pos, ?_, ?_, ?_, hden⟩
  · rw [mfun8_eq _ (by omega : n1 ≤ 8) (by omega : 8 ≤ 8), ← hi1,
      getD_mkSym9_b8_right _ _ _ (map_range7_len _ fun k hk => by simp) ⟨i, hi⟩]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    simp only [Option.map_some, Option.getD_some, hi1, hq, ↓reduceIte]
    rfl
  · rw [mfun8_eq _ (by omega : n1 ≤ 8) (by omega : 8 ≤ 8), ← hi1,
      getD_mkSym9_b8_right _ _ _ (map_range7_len _ fun k hk => by simp) ⟨i, hi⟩]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    simp only [Option.map_some, Option.getD_some, hi1, hq, ↓reduceIte]
    rfl
  · have hws_ts : Sq 9 (w2tss.getD n1 []) := by
      dsimp only [w2tss]; rw [getD_wins _ _ _ _ _ n1 (by omega)]; exact Sq_iter_step2 30 hSt.vts_sq (q - n1)
    have hws_td : Sq 9 (w2tdss.getD n1 []) := by
      dsimp only [w2tdss]; rw [getD_wins _ _ _ _ _ n1 (by omega)]; exact Sq_iter_step2 30 hSt.vtdSat_sq (q - n1)
    have hIco := dotS1Td_Ico (tkD180_S1_1.getD n1 []) n1 (tkShapeD180.S1_row n1 h1 h7) h7
      (w2tss.getD n1 []) (w2tdss.getD n1 []) hws_ts hws_td
      ((op2 30)^[q - n1] (mfun8 Vts)) ((op2 30)^[q - n1] (mfun8 VtdSat))
      (fun p r hp hr => by
        dsimp only [w2tss]
        rw [getD_wins _ _ _ _ _ n1 (by omega), ← mfun8_eq _ hp hr,
          mfun8_iter_step2 30 hSt.vts_sq (q - n1) p r]
        norm_num)
      (fun p r hp hr => by
        dsimp only [w2tdss]
        rw [getD_wins _ _ _ _ _ n1 (by omega), ← mfun8_eq _ hp hr,
          mfun8_iter_step2 30 hSt.vtdSat_sq (q - n1) p r]
        norm_num)
    dsimp only [num]
    rw [hIco, fOneATd]
    rfl

private theorem mfun8_clamp_right (M : List (List ℕ)) (a b : ℕ) (hb : 8 ≤ b) :
    mfun8 M a b = mfun8 M a 8 := by
  unfold mfun8
  rw [Nat.min_eq_right hb, Nat.min_eq_right le_rfl]

private theorem mfun8_eq_min (M : List (List ℕ)) (a b : ℕ) :
    mfun8 M a b = (((M.getD (min a 8) []).getD (min b 8) 0 : ℕ) : ℚ) := rfl

private theorem stepDP_vtd_b8_eq_vtdSat (q a : ℕ) (st : DPState) :
    mfun8 (stepDP q st).2.2.1 a 8 = mfun8 (stepDP q st).2.2.2 a 8 := by
  rcases st with ⟨Vs, Vts, Vtd, VtdSat⟩
  rw [mfun8_eq_min, mfun8_eq_min, min_self]
  dsimp only [stepDP, densFor, stepLayer]
  by_cases ha0 : min a 8 = 0
  · rw [ha0, getD_mkSym9_zero_left, getD_mkSym9_zero_left]
  · by_cases ha8 : min a 8 = 8
    · rw [ha8, getD_mkSym9_88, getD_mkSym9_88] <;> simp
    · have ha17 : 1 ≤ min a 8 ∧ min a 8 ≤ 7 := by omega
      set i := min a 8 - 1
      have hi : i < 7 := by omega
      have hi1 : i + 1 = min a 8 := by omega
      rw [← hi1, getD_mkSym9_b8_right (rows7 := _) (b8 := _) (v88 := _) (i := ⟨i, hi⟩),
        getD_mkSym9_b8_right (rows7 := _) (b8 := _) (v88 := _) (i := ⟨i, hi⟩)]
      · intro k hk; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]; simp
      · intro k hk; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]; simp

private theorem kS1B8_getD_eq (n1 : ℕ) (h1 : 1 ≤ n1) (h6 : n1 ≤ 6) :
    kS1B8.getD n1 0 = kS1B8.getD n1 99 := by
  revert n1; decide

private theorem kTdsV_getD_eq (i j : ℕ) (hi : i < 7) (hj : j < 7 - i) :
    (kTdsV.getD i []).getD j 0 = (kTdsV.getD i []).getD j 99 := by
  have hall : ((List.range 7).all fun i => (List.range (7 - i)).all fun j =>
      decide ((kTdsV.getD i []).getD j 0 = (kTdsV.getD i []).getD j 99)) = true := by decide
  exact of_decide_eq_true
    (List.all_eq_true.1 (List.all_eq_true.1 hall i (List.mem_range.2 hi)) j (List.mem_range.2 hj))

private theorem kTdsH_getD_eq (i j : ℕ) (hi : i < 7) (hj : j < 7 - i) :
    (kTdsH.getD i []).getD j 0 = (kTdsH.getD i []).getD j 99 := by
  have hall : ((List.range 7).all fun i => (List.range (7 - i)).all fun j =>
      decide ((kTdsH.getD i []).getD j 0 = (kTdsH.getD i []).getD j 99)) = true := by decide
  exact of_decide_eq_true
    (List.all_eq_true.1 (List.all_eq_true.1 hall i (List.mem_range.2 hi)) j (List.mem_range.2 hj))

end StepCells

/-! ### `38 ≤ q` invariant (`StateInv38`) and non-saturation -/

section LargeQ

private structure StateInv38 (st : DPState) : Prop where
  shape : StValidShape st.1 st.2.1 st.2.2.1 st.2.2.2
  symm : Symm2 (mfun8 st.2.1) ∧ Symm2 (mfun8 st.2.2.1) ∧ Symm2 (mfun8 st.2.2.2)
  le_scale :
    (∀ c, vfun11 st.1 c ≤ (SCALE_DP : ℚ)) ∧
    (∀ a b, mfun8 st.2.1 a b ≤ (SCALE_DP : ℚ)) ∧
    (∀ a b, mfun8 st.2.2.1 a b ≤ (SCALE_DP : ℚ)) ∧
    (∀ a b, mfun8 st.2.2.2 a b ≤ (SCALE_DP : ℚ))
  mono1 : Mono1 (vfun11 st.1)
  mono_ts : Mono2 (mfun8 st.2.1)
  mono_td : Mono2 (mfun8 st.2.2.1)
  mono_tdSat : Mono2 (mfun8 st.2.2.2)
  td_le_tdSat : ∀ a b, mfun8 st.2.2.1 a b ≤ mfun8 st.2.2.2 a b

private theorem initSt_inv38 : StateInv38 initSt :=
  { shape := initSt_shape
    symm := ⟨fun a b => by simp [initSt_mfun8_ts],
             fun a b => by simp [initSt_mfun8_td],
             fun a b => by simp [initSt_mfun8_tdSat]⟩
    le_scale := ⟨fun c => by rw [initSt_vfun11],
                 fun a b => by rw [initSt_mfun8_ts],
                 fun a b => by rw [initSt_mfun8_td],
                 fun a b => by rw [initSt_mfun8_tdSat]⟩
    mono1 := fun c => by simp [initSt_vfun11]
    mono_ts := ⟨fun a b => by simp [initSt_mfun8_ts], fun a b => by simp [initSt_mfun8_ts]⟩
    mono_td := ⟨fun a b => by simp [initSt_mfun8_td], fun a b => by simp [initSt_mfun8_td]⟩
    mono_tdSat := ⟨fun a b => by simp [initSt_mfun8_tdSat], fun a b => by simp [initSt_mfun8_tdSat]⟩
    td_le_tdSat := fun a b => by simp [initSt_mfun8_td, initSt_mfun8_tdSat] }

private theorem stepDP_vs_mono1 {q : ℕ} (hq : 38 ≤ q) {st : DPState} (hInv : StateInv38 st) :
    Mono1 (vfun11 (stepDP q st).1) := by
  rcases st with ⟨Vs, Vts, Vtd, VtdSat⟩
  have hSt : StValidShape Vs Vts Vtd VtdSat := hInv.shape
  have hm1 : Mono1 (vfun11 Vs) := hInv.mono1
  have hsymTs : Symm2 (mfun8 Vts) := hInv.symm.1
  have hsymTd : Symm2 (mfun8 Vtd) := hInv.symm.2.1
  have hsymTdSat : Symm2 (mfun8 VtdSat) := hInv.symm.2.2
  have hmTs : Mono2 (mfun8 Vts) := hInv.mono_ts
  have hmTd : Mono2 (mfun8 Vtd) := hInv.mono_td
  have htdSat_le : ∀ a b, mfun8 Vtd a b ≤ mfun8 VtdSat a b := hInv.td_le_tdSat
  have hzero : vfun11 (stepDP q (Vs, Vts, Vtd, VtdSat)).1 0 = 0 :=
    (stepLayer_zero_bounds q (densFor q).1 (densFor q).2.1 (densFor q).2.2.1
      (densFor q).2.2.2.1 (densFor q).2.2.2.2.1 (densFor q).2.2.2.2.2 (Vs, Vts, Vtd, VtdSat)).1
  have hsB := scB96_pos
  have hs1 : (128 * 32 ^ 10 * scB96 * 128 ^ (q - 10) : ℚ) =
      4 * scB96 * 4 ^ (q - 10) * (32 * 32 ^ q) := by
    have hq10 : q = (q - 10) + 10 := by omega
    conv_lhs => rhs; rw [show (128 : ℚ) = 4 * 32 by norm_num, mul_pow]
    calc (128 : ℚ) * 32 ^ 10 * scB96 * (4 ^ (q - 10) * 32 ^ (q - 10))
        = 4 * scB96 * 4 ^ (q - 10) * (32 * (32 ^ (q - 10) * 32 ^ 10)) := by ring
      _ = 4 * scB96 * 4 ^ (q - 10) * (32 * 32 ^ ((q - 10) + 10)) := by
          rw [← pow_add]
      _ = _ := by rw [← hq10]
  intro c
  rcases Nat.eq_zero_or_pos c with rfl | hc1
  · change vfun11 (stepDP q (Vs, Vts, Vtd, VtdSat)).1 0 ≤ _
    rw [hzero]
    exact vfun11_nonneg _ _
  by_cases hc9 : c ≤ 9
  · obtain ⟨aL, bL, hbL, hvL, haL, hbL_eq⟩ := stepDP_vs_mid_eq q c hSt hc1 (by omega) (by omega)
    obtain ⟨aR, bR, hbR, hvR, haR, hbR_eq⟩ := stepDP_vs_mid_eq q (c + 1) hSt (by omega) (by omega) (by omega)
    rw [hvL, hvR]
    refine min_divCeil_mono hbL hbR ?_
    have hden_rel : (bL : ℚ) = 4 * (bR : ℚ) := by
      rw [hbL_eq, hbR_eq, show q - c = (q - (c + 1)) + 1 by omega, pow_succ, pow_succ]
      ring
    have hrat_num : (aL : ℚ) ≤ 4 * (aR : ℚ) := by
      rw [haL, haR, fSame_eq_dots, fSame_eq_dots]
      have hqm : q - c = 1 + (q - (c + 1)) := by omega
      have h127 : (op1 127)^[q - c] (vfun11 Vs) =
          op1 127 ((op1 127)^[q - (c + 1)] (vfun11 Vs)) := by
        rw [hqm, Function.iterate_add_apply, Function.iterate_one]
      have h126_ts : (op2 126)^[q - c] (mfun8 Vts) =
          op2 126 ((op2 126)^[q - (c + 1)] (mfun8 Vts)) := by
        rw [hqm, Function.iterate_add_apply, Function.iterate_one]
      have h126_td : (op2 126)^[q - c] (mfun8 Vtd) =
          op2 126 ((op2 126)^[q - (c + 1)] (mfun8 Vtd)) := by
        rw [hqm, Function.iterate_add_apply, Function.iterate_one]
      rw [h127, h126_ts, h126_td,
        ← dot12_step1T_127 (pad12_length _) (op1_iter_clamped (vfun11_clamped Vs) _),
        ← dot2_9_step2T_126 (Sq_pad9 _) (op2_iter_clamped (mfun8_clamped Vts) _),
        ← dot2_9_step2T_126 (Sq_pad9 _) (op2_iter_clamped (mfun8_clamped Vtd) _)]
      have hmem : c ∈ List.range' 1 9 := List.mem_range'.2 ⟨c - 1, by omega, by omega⟩
      have hok := List.all_eq_true.1 tk_vs_mono_ok.1 c hmem
      rw [Bool.and_eq_true, Bool.and_eq_true] at hok
      have c1 := chk1D_le_of_mono1 hok.1.1 (g := (op1 127)^[q - (c + 1)] (vfun11 Vs))
        (fun x => opA_iter_nonneg (by norm_num) (by norm_num) (vfun11_nonneg Vs) (q - (c + 1)) x)
        (opA_iter_mono1 (by norm_num) (by norm_num) hm1 (q - (c + 1)))
      have c2 := chk2D_all_le_of_symm hok.1.2 (M := (op2 126)^[q - (c + 1)] (mfun8 Vts))
        (fun x y => opB_iter_nonneg (by norm_num) (by norm_num) (by norm_num) (mfun8_nonneg Vts) (q - (c + 1)) x y)
        (opB_iter_symm2 hsymTs (q - (c + 1)))
      have c3 := chk2D_all_le_of_symm hok.2 (M := (op2 126)^[q - (c + 1)] (mfun8 Vtd))
        (fun x y => opB_iter_nonneg (by norm_num) (by norm_num) (by norm_num) (mfun8_nonneg Vtd) (q - (c + 1)) x y)
        (opB_iter_symm2 hsymTd (q - (c + 1)))
      simp only [Nat.cast_one, Nat.cast_ofNat, one_mul] at c1 c2 c3
      linarith
    rw [hden_rel, div_le_div_iff₀ (by positivity) (by exact_mod_cast hbR)]
    nlinarith [show (0 : ℚ) < (bR : ℚ) by exact_mod_cast hbR]
  · by_cases hc10 : c = 10
    · subst hc10
      obtain ⟨aL, bL, hbL, hvL, haL, hbL_eq⟩ := stepDP_vs_mid_eq q 10 hSt (by omega) le_rfl (by omega)
      obtain ⟨a1, b1, c1, d1, hd1, hvR, _, _, _, ha1, hb1, hc1, hd1_eq⟩ := stepDP_sat_eq q hSt
      rw [hvL, hvR, if_pos (by omega)]
      refine min_divCeil_mono hbL (Nat.mul_pos (by decide) hd1) ?_
      have hs1' : (bL : ℚ) = 4 * scB96 * 4 ^ (q - 10) * (32 * 32 ^ q) := by
        rw [hbL_eq]; exact hs1
      have hm_127 := op1_127_iter_le hm1 (q - 10)
      have hm_126_ts := op2_126_iter_le hmTs (q - 10)
      have hm_126_td := op2_126_iter_le hmTd (q - 10)
      have htd_sat : ∀ x y, (op2 30)^[q - 10] (mfun8 Vtd) x y ≤ (op2 30)^[q - 10] (mfun8 VtdSat) x y :=
        fun x y => opB_iter_pointwise_le (by norm_num) (by norm_num) (by norm_num)
          htdSat_le (q - 10) x y
      have hL1 : dot12 (pad12 (tkD180_S2_4.getD 10 [])) ((op1 127)^[q - 10] (vfun11 Vs)) ≤
          4 ^ (q - 10) * (4 * scB96 * (a1 : ℚ)) := by
        have hstep1 := dot12_mono_fn (k := pad12 (tkD180_S2_4.getD 10 [])) hm_127
        have hpull : dot12 (pad12 (tkD180_S2_4.getD 10 [])) (fun x => 4 ^ (q - 10) * (op1 31)^[q - 10] (vfun11 Vs) x) =
            4 ^ (q - 10) * dot12 (pad12 (tkD180_S2_4.getD 10 [])) ((op1 31)^[q - 10] (vfun11 Vs)) := by
          unfold dot12; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        have hchk := chk1D_le_of_mono1 tk_vs_mono_ok.2.1 (g := (op1 31)^[q - 10] (vfun11 Vs))
          (fun x => opA_iter_nonneg (by norm_num) (by norm_num) (vfun11_nonneg Vs) (q - 10) x)
          (opA_iter_mono1 (by norm_num) (by norm_num) hm1 (q - 10))
        rw [dot12_iter_step1T_31 length_e0_12 (op1_iter_clamped (vfun11_clamped Vs) _) 10,
          ← Function.iterate_add_apply, show 10 + (q - 10) = q by omega, dot12_e0_12, ← ha1] at hchk
        simp only [Nat.cast_one, one_mul, Nat.cast_mul, Nat.cast_ofNat] at hchk
        change dot12 (pad12 (tkD180_S2_4.getD 10 [])) ((op1 31)^[q - 10] (vfun11 Vs)) ≤
          4 * scB96 * (a1 : ℚ) at hchk
        have hchk' := mul_le_mul_of_nonneg_left hchk (show (0 : ℚ) ≤ 4 ^ (q - 10) by positivity)
        linarith [hpull ▸ hstep1, hchk']
      have hL2 : dot2_9 (pad9 (tkD180_SJts.getD 10 [])) ((op2 126)^[q - 10] (mfun8 Vts)) ≤
          4 ^ (q - 10) * (4 * scB96 * (7 * (b1 : ℚ))) := by
        have hstep := dot2_9_mono_fn (K := pad9 (tkD180_SJts.getD 10 [])) hm_126_ts
        have hpull : dot2_9 (pad9 (tkD180_SJts.getD 10 [])) (fun x y => 4 ^ (q - 10) * (op2 30)^[q - 10] (mfun8 Vts) x y) =
            4 ^ (q - 10) * dot2_9 (pad9 (tkD180_SJts.getD 10 [])) ((op2 30)^[q - 10] (mfun8 Vts)) := by
          unfold dot2_9; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        have hchk := chk2D_all_le_of_symm tk_vs_mono_ok.2.2.1 (M := (op2 30)^[q - 10] (mfun8 Vts))
          (fun x y => opB_iter_nonneg (by norm_num) (by norm_num) (by norm_num) (mfun8_nonneg Vts) (q - 10) x y)
          (opB_iter_symm2 hsymTs (q - 10))
        rw [dot2_9_iter_step2T_30 Sq_e00_9 (op2_iter_clamped (mfun8_clamped Vts) _) 10,
          ← Function.iterate_add_apply, show 10 + (q - 10) = q by omega, dot2_9_e00_9, ← hb1] at hchk
        simp only [Nat.cast_one, one_mul, Nat.cast_mul, Nat.cast_ofNat] at hchk
        rw [show ((B96 : ℕ) : ℚ) = scB96 from rfl] at hchk
        have hchk' := mul_le_mul_of_nonneg_left hchk (show (0 : ℚ) ≤ 4 ^ (q - 10) by positivity)
        linarith [hpull ▸ hstep, hchk']
      have hL3 : dot2_9 (pad9 (tkD180_SJtd.getD 10 [])) ((op2 126)^[q - 10] (mfun8 Vtd)) ≤
          4 ^ (q - 10) * (4 * scB96 * (24 * (c1 : ℚ))) := by
        have hm_td' : ∀ x y, (op2 126)^[q - 10] (mfun8 Vtd) x y ≤
            4 ^ (q - 10) * (op2 30)^[q - 10] (mfun8 VtdSat) x y := fun x y =>
          (hm_126_td x y).trans (mul_le_mul_of_nonneg_left (htd_sat x y) (by positivity))
        have hstep := dot2_9_mono_fn (K := pad9 (tkD180_SJtd.getD 10 [])) hm_td'
        have hpull : dot2_9 (pad9 (tkD180_SJtd.getD 10 [])) (fun x y => 4 ^ (q - 10) * (op2 30)^[q - 10] (mfun8 VtdSat) x y) =
            4 ^ (q - 10) * dot2_9 (pad9 (tkD180_SJtd.getD 10 [])) ((op2 30)^[q - 10] (mfun8 VtdSat)) := by
          unfold dot2_9; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        have hchk := chk2D_all_le_of_symm tk_vs_mono_ok.2.2.2 (M := (op2 30)^[q - 10] (mfun8 VtdSat))
          (fun x y => opB_iter_nonneg (by norm_num) (by norm_num) (by norm_num) (mfun8_nonneg VtdSat) (q - 10) x y)
          (opB_iter_symm2 hsymTdSat (q - 10))
        rw [dot2_9_iter_step2T_30 Sq_e00_9 (op2_iter_clamped (mfun8_clamped VtdSat) _) 10,
          ← Function.iterate_add_apply, show 10 + (q - 10) = q by omega, dot2_9_e00_9, ← hc1] at hchk
        simp only [Nat.cast_one, one_mul, Nat.cast_mul, Nat.cast_ofNat] at hchk
        rw [show ((B96 : ℕ) : ℚ) = scB96 from rfl] at hchk
        have hchk' := mul_le_mul_of_nonneg_left hchk (show (0 : ℚ) ≤ 4 ^ (q - 10) by positivity)
        linarith [hpull ▸ hstep, hchk']
      have haL_le : (aL : ℚ) ≤ 4 ^ (q - 10) * (4 * scB96) * ((a1 : ℚ) + 7 * b1 + 24 * c1) := by
        rw [haL, fSame_eq_dots]; linarith
      rw [hs1', show ((32 * d1 : ℕ) : ℚ) = 32 * 32 ^ q by push_cast; rw [hd1_eq]]
      calc (aL : ℚ) / (4 * scB96 * 4 ^ (q - 10) * (32 * 32 ^ q))
          ≤ (4 ^ (q - 10) * (4 * scB96) * ((a1 : ℚ) + 7 * b1 + 24 * c1)) /
              (4 * scB96 * 4 ^ (q - 10) * (32 * 32 ^ q)) :=
              div_le_div_of_nonneg_right haL_le (by positivity)
        _ = ((a1 + 7 * b1 + 24 * c1 : ℕ) : ℚ) / (32 * 32 ^ q) := by
            push_cast; field_simp
    · unfold vfun11
      rw [show min c 11 = 11 by omega, show min (c + 1) 11 = 11 by omega]

private theorem stepDP_vts_mono2 {q : ℕ} (hq : 38 ≤ q) {st : DPState} (hInv : StateInv38 st) :
    Mono2 (mfun8 (stepDP q st).2.1) := by
  rcases st with ⟨Vs, Vts, Vtd, VtdSat⟩
  have hSt : StValidShape Vs Vts Vtd VtdSat := hInv.shape
  have hm1 : Mono1 (vfun11 Vs) := hInv.mono1
  have hsymTs : Symm2 (mfun8 Vts) := hInv.symm.1
  have hsymTd : Symm2 (mfun8 Vtd) := hInv.symm.2.1
  have hsymTdSat : Symm2 (mfun8 VtdSat) := hInv.symm.2.2
  have hmTs : Mono2 (mfun8 Vts) := hInv.mono_ts
  have hmTd : Mono2 (mfun8 Vtd) := hInv.mono_td
  have htdSat_le : ∀ a b, mfun8 Vtd a b ≤ mfun8 VtdSat a b := hInv.td_le_tdSat
  have hSym : Symm2 (mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.1) :=
    (stepLayer_symm q (densFor q).1 (densFor q).2.1 (densFor q).2.2.1
      (densFor q).2.2.2.1 (densFor q).2.2.2.2.1 (densFor q).2.2.2.2.2 (Vs, Vts, Vtd, VtdSat)).1
  have hzero : (∀ c, mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.1 0 c = 0 ∧
      mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.1 c 0 = 0) :=
    (stepLayer_zero_bounds q (densFor q).1 (densFor q).2.1 (densFor q).2.2.1
      (densFor q).2.2.2.1 (densFor q).2.2.2.2.1 (densFor q).2.2.2.2.2 (Vs, Vts, Vtd, VtdSat)).2.1
  have hrow : ∀ a b, mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.1 a b ≤
      mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.1 (a + 1) b := by
    intro a b
    rcases Nat.eq_zero_or_pos a with rfl | ha1
    · rw [(hzero b).1]; exact mfun8_nonneg _ _ _
    by_cases ha7 : a ≤ 7
    · rcases Nat.eq_zero_or_pos b with rfl | hb1
      · rw [(hzero a).2, (hzero (a + 1)).2]
      by_cases hb7 : b ≤ 7
      · by_cases ha6 : a ≤ 6
        · have tri_step_left : ∀ {p r : ℕ}, 1 ≤ p → p < r → r ≤ 7 →
              mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.1 p r ≤
                mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.1 (p + 1) r := by
            intro p r hp1 hlt hr7
            have hpr : p ≤ r := le_of_lt hlt
            set i := p - 1; set j := r - p
            have hi : i < 7 := by omega
            have hj : j < 7 - i := by omega
            have hcell := List.all_eq_true.1
              (List.all_eq_true.1 tk_vts_tri_ok i (List.mem_range.2 hi)) j (List.mem_range.2 hj)
            rw [Bool.and_eq_true] at hcell
            obtain ⟨aL, bL, hbL, hmL, haL, hbL_eq⟩ :=
              stepDP_vts_tri_eq q p r hSt hp1 hpr hr7 (by omega)
            obtain ⟨aR, bR, hbR, hmR, haR, hbR_eq⟩ :=
              stepDP_vts_tri_eq q (p + 1) r hSt (by omega) (by omega) hr7 (by omega)
            rw [hmL, hmR]
            refine min_divCeil_mono hbL hbR ?_
            have hden_rel : (bL : ℚ) = 4 * (bR : ℚ) := by
              rw [hbL_eq, hbR_eq, show p + 1 + r = (p + r) + 1 by omega,
                show q - (p + r) = (q - (p + r + 1)) + 1 by omega, pow_succ, pow_succ]
              ring
            have hok := hcell.2
            have hcond : (decide (i + 1 < 7) && decide (0 < j)) = true := by simp [i, j]; omega
            rw [if_pos hcond, Bool.and_eq_true, Bool.and_eq_true] at hok
            have hqm : q - (p + r) = 1 + (q - (p + 1 + r)) := by omega
            have hrat_num : (aL : ℚ) ≤ 4 * (aR : ℚ) := by
              rw [haL, haR, fTwoTs_eq_dots _ hpr, fTwoTs_eq_dots _ (by omega : p + 1 ≤ r)]
              simp_rw [hqm, Function.iterate_add_apply, Function.iterate_one]
              rw [← dot12_step1T_127 (pad12_length _) (op1_iter_clamped (vfun11_clamped Vs) _),
                ← dot2_9_step2T_126 (Sq_pad9 _) (op2_iter_clamped (mfun8_clamped Vts) _),
                ← dot2_9_step2T_126 (Sq_pad9 _) (op2_iter_clamped (mfun8_clamped Vtd) _)]
              have c1 := chk1D_le_of_mono1 hok.1.1 (g := (op1 127)^[q - (p + 1 + r)] (vfun11 Vs))
                (fun x => opA_iter_nonneg (by norm_num) (by norm_num) (vfun11_nonneg Vs) (q - (p + 1 + r)) x)
                (opA_iter_mono1 (by norm_num) (by norm_num) hm1 (q - (p + 1 + r)))
              have c2 := chk2D_all_le_of_symm hok.1.2 (M := (op2 126)^[q - (p + 1 + r)] (mfun8 Vts))
                (fun x y => opB_iter_nonneg (by norm_num) (by norm_num) (by norm_num) (mfun8_nonneg Vts) (q - (p + 1 + r)) x y)
                (opB_iter_symm2 hsymTs (q - (p + 1 + r)))
              have c3 := chk2D_all_le_of_symm hok.2 (M := (op2 126)^[q - (p + 1 + r)] (mfun8 Vtd))
                (fun x y => opB_iter_nonneg (by norm_num) (by norm_num) (by norm_num) (mfun8_nonneg Vtd) (q - (p + 1 + r)) x y)
                (opB_iter_symm2 hsymTd (q - (p + 1 + r)))
              rw [show p - 1 = i by rfl, show r - p = j by rfl,
                show p + 1 - 1 = i + 1 by omega, show r - (p + 1) = j - 1 by omega]
              simp only [Nat.cast_one, Nat.cast_ofNat, one_mul] at c1 c2 c3
              linarith
            rw [hden_rel, div_le_div_iff₀ (by positivity) (by exact_mod_cast hbR)]
            nlinarith [show (0 : ℚ) < (bR : ℚ) by exact_mod_cast hbR]
          have tri_step_right : ∀ {p r : ℕ}, 1 ≤ p → p ≤ r → r ≤ 6 →
              mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.1 p r ≤
                mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.1 p (r + 1) := by
            intro p r hp1 hpr hr6
            have hr7 : r ≤ 7 := by omega
            set i := p - 1; set j := r - p
            have hi : i < 7 := by omega
            have hj : j < 7 - i := by omega
            have hcell := List.all_eq_true.1
              (List.all_eq_true.1 tk_vts_tri_ok i (List.mem_range.2 hi)) j (List.mem_range.2 hj)
            rw [Bool.and_eq_true] at hcell
            obtain ⟨aL, bL, hbL, hmL, haL, hbL_eq⟩ :=
              stepDP_vts_tri_eq q p r hSt hp1 hpr hr7 (by omega)
            obtain ⟨aR, bR, hbR, hmR, haR, hbR_eq⟩ :=
              stepDP_vts_tri_eq q p (r + 1) hSt hp1 (by omega) (by omega) (by omega)
            rw [hmL, hmR]
            refine min_divCeil_mono hbL hbR ?_
            have hden_rel : (bL : ℚ) = 4 * (bR : ℚ) := by
              rw [hbL_eq, hbR_eq, show p + (r + 1) = (p + r) + 1 by omega,
                show q - (p + r) = (q - (p + r + 1)) + 1 by omega, pow_succ, pow_succ]
              ring
            have hok := hcell.1
            have hcond : j + 1 < 7 - i := by omega
            simp only [hcond, ↓reduceIte, Bool.and_eq_true] at hok
            have hqm : q - (p + r) = 1 + (q - (p + (r + 1))) := by omega
            have hrat_num : (aL : ℚ) ≤ 4 * (aR : ℚ) := by
              rw [haL, haR, fTwoTs_eq_dots _ hpr, fTwoTs_eq_dots _ (by omega : p ≤ r + 1)]
              simp_rw [hqm, Function.iterate_add_apply, Function.iterate_one]
              rw [← dot12_step1T_127 (pad12_length _) (op1_iter_clamped (vfun11_clamped Vs) _),
                ← dot2_9_step2T_126 (Sq_pad9 _) (op2_iter_clamped (mfun8_clamped Vts) _),
                ← dot2_9_step2T_126 (Sq_pad9 _) (op2_iter_clamped (mfun8_clamped Vtd) _)]
              have c1 := chk1D_le_of_mono1 hok.1.1 (g := (op1 127)^[q - (p + (r + 1))] (vfun11 Vs))
                (fun x => opA_iter_nonneg (by norm_num) (by norm_num) (vfun11_nonneg Vs) (q - (p + (r + 1))) x)
                (opA_iter_mono1 (by norm_num) (by norm_num) hm1 (q - (p + (r + 1))))
              have c2 := chk2D_all_le_of_symm hok.1.2 (M := (op2 126)^[q - (p + (r + 1))] (mfun8 Vts))
                (fun x y => opB_iter_nonneg (by norm_num) (by norm_num) (by norm_num) (mfun8_nonneg Vts) (q - (p + (r + 1))) x y)
                (opB_iter_symm2 hsymTs (q - (p + (r + 1))))
              have c3 := chk2D_all_le_of_symm hok.2 (M := (op2 126)^[q - (p + (r + 1))] (mfun8 Vtd))
                (fun x y => opB_iter_nonneg (by norm_num) (by norm_num) (by norm_num) (mfun8_nonneg Vtd) (q - (p + (r + 1))) x y)
                (opB_iter_symm2 hsymTd (q - (p + (r + 1))))
              rw [show p - 1 = i by rfl, show r - p = j by rfl, show r + 1 - p = j + 1 by omega]
              simp only [Nat.cast_one, Nat.cast_ofNat, one_mul] at c1 c2 c3
              linarith
            rw [hden_rel, div_le_div_iff₀ (by positivity) (by exact_mod_cast hbR)]
            nlinarith [show (0 : ℚ) < (bR : ℚ) by exact_mod_cast hbR]
          by_cases hab : a < b
          · exact tri_step_left ha1 hab hb7
          · rw [hSym a b, hSym (a + 1) b]
            exact tri_step_right hb1 (by omega) ha6
        · -- `a = 7, 1 ≤ b ≤ 7`: flip `(7, b) -> (8, b)` to `(b, 7) -> (b, 8)` via `Symm2`.
          have haeq : a = 7 := by omega
          subst haeq
          rw [hSym 7 b, hSym 8 b]
          obtain ⟨aL, bL, hbL, hmL, haL, hbL_eq⟩ := stepDP_vts_tri_eq q b 7 hSt hb1 hb7 le_rfl (by omega)
          obtain ⟨aR, bR, hbR, hmR, haR, hbR_eq⟩ := stepDP_vts_b8_eq q b hSt hb1 hb7 (by omega)
          rw [hmL, hmR]
          refine min_divCeil_mono hbL hbR ?_
          have hm127 := op1_127_iter_le hm1 (q - (b + 7))
          have hm126_ts := op2_126_iter_le hmTs (q - (b + 7))
          have hm126_td := op2_126_iter_le hmTd (q - (b + 7))
          have htd_sat : ∀ x y, (op2 30)^[q - (b + 7)] (mfun8 Vtd) x y ≤
              (op2 30)^[q - (b + 7)] (mfun8 VtdSat) x y :=
            fun x y => opB_iter_pointwise_le (by norm_num) (by norm_num) (by norm_num)
              htdSat_le (q - (b + 7)) x y
          have hmem : b - 1 ∈ List.range 7 := List.mem_range.2 (by omega)
          have hok := List.all_eq_true.1 tk_vts_b8_ok.1 (b - 1) hmem
          simp only [show b - 1 + 1 = b by omega, Bool.and_eq_true] at hok
          have hsh_add : 7 + (q - (b + 7)) = q - b := by omega
          have hL1 : dot12 (pad12 ((tkD180_M_tri.getD (b - 1) []).getD (7 - b) []))
              ((op1 127)^[q - (b + 7)] (vfun11 Vs)) ≤
              4 ^ (q - (b + 7)) * (scB96 * dot12 (pad12 (tkD180_S1a_1.getD b []))
                ((op1 31)^[q - b] (vfun11 Vs))) := by
            have hs := dot12_mono_fn (k := pad12 ((tkD180_M_tri.getD (b - 1) []).getD (7 - b) [])) hm127
            have hp : dot12 (pad12 ((tkD180_M_tri.getD (b - 1) []).getD (7 - b) []))
                (fun x => 4 ^ (q - (b + 7)) * (op1 31)^[q - (b + 7)] (vfun11 Vs) x) =
                4 ^ (q - (b + 7)) * dot12 (pad12 ((tkD180_M_tri.getD (b - 1) []).getD (7 - b) []))
                  ((op1 31)^[q - (b + 7)] (vfun11 Vs)) := by
              unfold dot12; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            have hchk := chk1D_le_of_mono1 hok.1.1 (g := (op1 31)^[q - (b + 7)] (vfun11 Vs))
              (fun x => opA_iter_nonneg (by norm_num) (by norm_num) (vfun11_nonneg Vs) (q - (b + 7)) x)
              (opA_iter_mono1 (by norm_num) (by norm_num) hm1 (q - (b + 7)))
            rw [dot12_iter_step1T_31 (pad12_length _) (op1_iter_clamped (vfun11_clamped Vs) _) 7,
              ← Function.iterate_add_apply, hsh_add] at hchk
            change _ * dot12 _ _ ≤ (scB96 : ℚ) * dot12 _ _ at hchk
            rw [Nat.cast_one, one_mul] at hchk
            calc _ ≤ _ := hs
              _ = _ := hp
              _ ≤ 4 ^ (q - (b + 7)) * (scB96 * _) :=
                  mul_le_mul_of_nonneg_left hchk (by positivity)
          have hL2 : dot2_9 (pad9 ((tkD180_Xts_tri.getD (b - 1) []).getD (7 - b) []))
              ((op2 126)^[q - (b + 7)] (mfun8 Vts)) ≤
              4 ^ (q - (b + 7)) * (scB96 * dot2_9 (pad9_10 (tkD180_XAs.getD b []))
                ((op2 30)^[q - b] (mfun8 Vts))) := by
            have hs := dot2_9_mono_fn (K := pad9 ((tkD180_Xts_tri.getD (b - 1) []).getD (7 - b) [])) hm126_ts
            have hp : dot2_9 (pad9 ((tkD180_Xts_tri.getD (b - 1) []).getD (7 - b) []))
                (fun x y => 4 ^ (q - (b + 7)) * (op2 30)^[q - (b + 7)] (mfun8 Vts) x y) =
                4 ^ (q - (b + 7)) * dot2_9 (pad9 ((tkD180_Xts_tri.getD (b - 1) []).getD (7 - b) []))
                  ((op2 30)^[q - (b + 7)] (mfun8 Vts)) := by
              unfold dot2_9; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            have hchk := chk2D_all_le_of_symm hok.1.2 (M := (op2 30)^[q - (b + 7)] (mfun8 Vts))
              (fun x y => opB_iter_nonneg (by norm_num) (by norm_num) (by norm_num) (mfun8_nonneg Vts) (q - (b + 7)) x y)
              (opB_iter_symm2 hsymTs (q - (b + 7)))
            rw [dot2_9_iter_step2T_30 (Sq_pad9_10 _) (op2_iter_clamped (mfun8_clamped Vts) _) 7,
              ← Function.iterate_add_apply, hsh_add] at hchk
            change _ * dot2_9 _ _ ≤ (scB96 : ℚ) * dot2_9 _ _ at hchk
            rw [Nat.cast_one, one_mul] at hchk
            calc _ ≤ _ := hs
              _ = _ := hp
              _ ≤ 4 ^ (q - (b + 7)) * (scB96 * _) :=
                  mul_le_mul_of_nonneg_left hchk (by positivity)
          have hL3 : dot2_9 (pad9 ((tkD180_Xtd_tri.getD (b - 1) []).getD (7 - b) []))
              ((op2 126)^[q - (b + 7)] (mfun8 Vtd)) ≤
              4 ^ (q - (b + 7)) * (scB96 * dot2_9 (pad9_10 (tkD180_XAd.getD b []))
                ((op2 30)^[q - b] (mfun8 VtdSat))) := by
            have hm' : ∀ x y, (op2 126)^[q - (b + 7)] (mfun8 Vtd) x y ≤
                4 ^ (q - (b + 7)) * (op2 30)^[q - (b + 7)] (mfun8 VtdSat) x y := fun x y =>
              (hm126_td x y).trans (mul_le_mul_of_nonneg_left (htd_sat x y) (by positivity))
            have hs := dot2_9_mono_fn (K := pad9 ((tkD180_Xtd_tri.getD (b - 1) []).getD (7 - b) [])) hm'
            have hp : dot2_9 (pad9 ((tkD180_Xtd_tri.getD (b - 1) []).getD (7 - b) []))
                (fun x y => 4 ^ (q - (b + 7)) * (op2 30)^[q - (b + 7)] (mfun8 VtdSat) x y) =
                4 ^ (q - (b + 7)) * dot2_9 (pad9 ((tkD180_Xtd_tri.getD (b - 1) []).getD (7 - b) []))
                  ((op2 30)^[q - (b + 7)] (mfun8 VtdSat)) := by
              unfold dot2_9; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            have hchk := chk2D_all_le_of_symm hok.2 (M := (op2 30)^[q - (b + 7)] (mfun8 VtdSat))
              (fun x y => opB_iter_nonneg (by norm_num) (by norm_num) (by norm_num) (mfun8_nonneg VtdSat) (q - (b + 7)) x y)
              (opB_iter_symm2 hsymTdSat (q - (b + 7)))
            rw [dot2_9_iter_step2T_30 (Sq_pad9_10 _) (op2_iter_clamped (mfun8_clamped VtdSat) _) 7,
              ← Function.iterate_add_apply, hsh_add] at hchk
            change _ * dot2_9 _ _ ≤ (scB96 : ℚ) * dot2_9 _ _ at hchk
            rw [Nat.cast_one, one_mul] at hchk
            calc _ ≤ _ := hs
              _ = _ := hp
              _ ≤ 4 ^ (q - (b + 7)) * (scB96 * _) :=
                  mul_le_mul_of_nonneg_left hchk (by positivity)
          have haL_le : (aL : ℚ) ≤ 4 ^ (q - (b + 7)) * scB96 * (aR : ℚ) := by
            rw [haL, haR, fTwoTs_eq_dots _ hb7, fOneATs_eq_dots]; linarith
          have hden_rel : (bL : ℚ) = 4 ^ (q - (b + 7)) * scB96 * (bR : ℚ) := by
            rw [hbL_eq, hbR_eq]
            have hq7 : q - b = 7 + (q - (b + 7)) := by omega
            have h128 : (128 : ℚ) ^ (q - (b + 7)) = 4 ^ (q - (b + 7)) * 32 ^ (q - (b + 7)) := by
              rw [show (128 : ℚ) = 4 * 32 by norm_num, mul_pow]
            rw [hq7, pow_add 32 7 (q - (b + 7)), pow_add 32 b 7, h128]
            ring
          have hsB := scB96_pos
          rw [hden_rel]
          calc (aL : ℚ) / (4 ^ (q - (b + 7)) * scB96 * (bR : ℚ))
              ≤ (4 ^ (q - (b + 7)) * scB96 * (aR : ℚ)) / (4 ^ (q - (b + 7)) * scB96 * (bR : ℚ)) :=
                div_le_div_of_nonneg_right haL_le (by positivity)
            _ = (aR : ℚ) / (bR : ℚ) := by
                have hbR0 : (bR : ℚ) ≠ 0 := ne_of_gt (by exact_mod_cast hbR)
                field_simp
      · -- `1 ≤ a ≤ 7, 8 ≤ b`: clamp `b` to `8`.
        rw [mfun8_clamp_right _ a b (by omega), mfun8_clamp_right _ (a + 1) b (by omega)]
        by_cases ha6 : a ≤ 6
        · obtain ⟨aL, bL, hbL, hmL, haL, hbL_eq⟩ := stepDP_vts_b8_eq q a hSt ha1 (by omega) (by omega)
          obtain ⟨aR, bR, hbR, hmR, haR, hbR_eq⟩ := stepDP_vts_b8_eq q (a + 1) hSt (by omega) (by omega) (by omega)
          rw [hmL, hmR]
          refine min_divCeil_mono hbL hbR ?_
          have hmem : a ∈ List.range' 1 6 := List.mem_range'.2 ⟨a - 1, by omega, by omega⟩
          have hok := List.all_eq_true.1 tk_vts_b8_ok.2.1 a hmem
          rw [Bool.and_eq_true, Bool.and_eq_true] at hok
          have hqm : q - a = 1 + (q - (a + 1)) := by omega
          have hrat : (aL : ℚ) ≤ (aR : ℚ) := by
            rw [haL, haR, fOneATs_eq_dots, fOneATs_eq_dots]
            simp_rw [hqm, Function.iterate_add_apply, Function.iterate_one]
            rw [← dot12_step1T_31 (pad12_length _) (op1_iter_clamped (vfun11_clamped Vs) _),
              ← dot2_9_step2T_30 (Sq_pad9_10 _) (op2_iter_clamped (mfun8_clamped Vts) _),
              ← dot2_9_step2T_30 (Sq_pad9_10 _) (op2_iter_clamped (mfun8_clamped VtdSat) _)]
            have c1 := chk1D_le_of_mono1 hok.1.1 (g := (op1 31)^[q - (a + 1)] (vfun11 Vs))
              (fun x => opA_iter_nonneg (by norm_num) (by norm_num) (vfun11_nonneg Vs) (q - (a + 1)) x)
              (opA_iter_mono1 (by norm_num) (by norm_num) hm1 (q - (a + 1)))
            have c2 := chk2D_all_le_of_symm hok.1.2 (M := (op2 30)^[q - (a + 1)] (mfun8 Vts))
              (fun x y => opB_iter_nonneg (by norm_num) (by norm_num) (by norm_num) (mfun8_nonneg Vts) (q - (a + 1)) x y)
              (opB_iter_symm2 hsymTs (q - (a + 1)))
            have c3 := chk2D_all_le_of_symm hok.2 (M := (op2 30)^[q - (a + 1)] (mfun8 VtdSat))
              (fun x y => opB_iter_nonneg (by norm_num) (by norm_num) (by norm_num) (mfun8_nonneg VtdSat) (q - (a + 1)) x y)
              (opB_iter_symm2 hsymTdSat (q - (a + 1)))
            simp only [Nat.cast_one, Nat.cast_ofNat, one_mul] at c1 c2 c3
            linarith
          have hden_eq : (bL : ℚ) = (bR : ℚ) := by
            rw [hbL_eq, hbR_eq, show q - a = (q - (a + 1)) + 1 by omega, pow_succ, pow_succ]
            ring
          rw [hden_eq]
          exact div_le_div_of_nonneg_right hrat (by exact_mod_cast hbR.le)
        · -- `a = 7`: `(7, 8) -> (8, 8)`.
          have haeq : a = 7 := by omega
          subst haeq
          obtain ⟨aL, bL, hbL, hmL, haL, hbL_eq⟩ := stepDP_vts_b8_eq q 7 hSt (by omega) le_rfl (by omega)
          obtain ⟨a1, b1, c1, d1, hd1, _, hmR, _, _, ha1, hb1, hc1, hd1_eq⟩ := stepDP_sat_eq q hSt
          rw [hmL, hmR, if_pos (by omega)]
          refine min_divCeil_mono hbL (Nat.mul_pos (by decide) hd1) ?_
          have hok := tk_vts_b8_ok.2.2
          rw [Bool.and_eq_true, Bool.and_eq_true] at hok
          have hchk1 := chk1D_le_of_mono1 hok.1.1 (g := (op1 31)^[q - 7] (vfun11 Vs))
            (fun x => opA_iter_nonneg (by norm_num) (by norm_num) (vfun11_nonneg Vs) (q - 7) x)
            (opA_iter_mono1 (by norm_num) (by norm_num) hm1 (q - 7))
          have hchk2 := chk2D_all_le_of_symm hok.1.2 (M := (op2 30)^[q - 7] (mfun8 Vts))
            (fun x y => opB_iter_nonneg (by norm_num) (by norm_num) (by norm_num) (mfun8_nonneg Vts) (q - 7) x y)
            (opB_iter_symm2 hsymTs (q - 7))
          have hchk3 := chk2D_all_le_of_symm hok.2 (M := (op2 30)^[q - 7] (mfun8 VtdSat))
            (fun x y => opB_iter_nonneg (by norm_num) (by norm_num) (by norm_num) (mfun8_nonneg VtdSat) (q - 7) x y)
            (opB_iter_symm2 hsymTdSat (q - 7))
          rw [dot12_iter_step1T_31 length_e0_12 (op1_iter_clamped (vfun11_clamped Vs) _) 7,
            ← Function.iterate_add_apply, show 7 + (q - 7) = q by omega, dot12_e0_12, ← ha1] at hchk1
          rw [dot2_9_iter_step2T_30 Sq_e00_9 (op2_iter_clamped (mfun8_clamped Vts) _) 7,
            ← Function.iterate_add_apply, show 7 + (q - 7) = q by omega, dot2_9_e00_9, ← hb1] at hchk2
          rw [dot2_9_iter_step2T_30 Sq_e00_9 (op2_iter_clamped (mfun8_clamped VtdSat) _) 7,
            ← Function.iterate_add_apply, show 7 + (q - 7) = q by omega, dot2_9_e00_9, ← hc1] at hchk3
          simp only [Nat.cast_one, one_mul, Nat.cast_mul, Nat.cast_ofNat] at hchk1 hchk2 hchk3
          rw [show ((B96 : ℕ) : ℚ) = scB96 from rfl] at hchk1 hchk2 hchk3
          have haL_le : (aL : ℚ) ≤ 4 * scB96 * ((a1 : ℚ) + 7 * b1 + 24 * c1) := by
            rw [haL, fOneATs_eq_dots]; linarith
          have hsB := scB96_pos
          have hbL_eq' : (bL : ℚ) = 4 * scB96 * (32 * 32 ^ q) := by
            rw [hbL_eq, show q = 7 + (q - 7) by omega, pow_add 32 7 (q - 7)]
            simp only [Nat.add_sub_cancel_left]
            ring
          rw [hbL_eq', show ((32 * d1 : ℕ) : ℚ) = 32 * 32 ^ q by push_cast; rw [hd1_eq]]
          calc (aL : ℚ) / (4 * scB96 * (32 * 32 ^ q))
              ≤ (4 * scB96 * ((a1 : ℚ) + 7 * b1 + 24 * c1)) / (4 * scB96 * (32 * 32 ^ q)) :=
                div_le_div_of_nonneg_right haL_le (by positivity)
            _ = ((a1 + 7 * b1 + 24 * c1 : ℕ) : ℚ) / (32 * 32 ^ q) := by
                push_cast; field_simp
    · unfold mfun8
      rw [show min a 8 = 8 by omega, show min (a + 1) 8 = 8 by omega]
  exact ⟨hrow, fun a b => by rw [hSym a b, hSym a (b + 1)]; exact hrow b a⟩

private theorem stepDP_vtd_mono2 {q : ℕ} (hq : 38 ≤ q) {st : DPState} (hInv : StateInv38 st) :
    Mono2 (mfun8 (stepDP q st).2.2.1) := by
  rcases st with ⟨Vs, Vts, Vtd, VtdSat⟩
  have hSt : StValidShape Vs Vts Vtd VtdSat := hInv.shape
  have hSym : Symm2 (mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.2.1) :=
    (stepLayer_symm q (densFor q).1 (densFor q).2.1 (densFor q).2.2.1
      (densFor q).2.2.2.1 (densFor q).2.2.2.2.1 (densFor q).2.2.2.2.2 (Vs, Vts, Vtd, VtdSat)).2.1
  have hzero : (∀ c, mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.2.1 0 c = 0 ∧
      mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.2.1 c 0 = 0) :=
    (stepLayer_zero_bounds q (densFor q).1 (densFor q).2.1 (densFor q).2.2.1
      (densFor q).2.2.2.1 (densFor q).2.2.2.2.1 (densFor q).2.2.2.2.2 (Vs, Vts, Vtd, VtdSat)).2.2.1
  let comb := fun x y => mfun8 Vts x y + 3 * mfun8 Vtd x y
  have hcomb_def : (fun x y => mfun8 Vts x y + 3 * mfun8 Vtd x y) = comb := rfl
  have hcomb_nn : ∀ x y, 0 ≤ comb x y := fun x y => by
    dsimp only [comb]; have := mfun8_nonneg Vts x y; have := mfun8_nonneg Vtd x y; positivity
  have hcomb_cl : Clamped2 8 comb := fun x y => by
    dsimp only [comb]; rw [mfun8_clamped Vts x y, mfun8_clamped Vtd x y]
  have hcomb_sym : Symm2 comb := fun x y => by
    dsimp only [comb]; rw [hInv.symm.1 x y, hInv.symm.2.1 x y]
  have hcomb_mono : Mono2 comb :=
    ⟨fun x y => by dsimp only [comb]; linarith [hInv.mono_ts.1 x y, hInv.mono_td.1 x y],
     fun x y => by dsimp only [comb]; linarith [hInv.mono_ts.2 x y, hInv.mono_td.2 x y]⟩
  let combSat := fun x y => mfun8 Vts x y + 3 * mfun8 VtdSat x y
  have hcs_def : (fun x y => mfun8 Vts x y + 3 * mfun8 VtdSat x y) = combSat := rfl
  have hcs_nn : ∀ x y, 0 ≤ combSat x y := fun x y => by
    dsimp only [combSat]; have := mfun8_nonneg Vts x y; have := mfun8_nonneg VtdSat x y; positivity
  have hcs_cl : Clamped2 8 combSat := fun x y => by
    dsimp only [combSat]; rw [mfun8_clamped Vts x y, mfun8_clamped VtdSat x y]
  have hcs_sym : Symm2 combSat := fun x y => by
    dsimp only [combSat]; rw [hInv.symm.1 x y, hInv.symm.2.2 x y]
  have hcomb_le_cs : ∀ x y, comb x y ≤ combSat x y := fun x y => by
    dsimp only [comb, combSat]; linarith [hInv.td_le_tdSat x y]
  have hrow : ∀ a b, mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.2.1 a b ≤
      mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.2.1 (a + 1) b := by
    intro a b
    rcases Nat.eq_zero_or_pos a with rfl | ha1
    · rw [(hzero b).1]; exact mfun8_nonneg _ _ _
    by_cases ha7 : a ≤ 7
    · rcases Nat.eq_zero_or_pos b with rfl | hb1
      · rw [(hzero a).2, (hzero (a + 1)).2]
      by_cases hb7 : b ≤ 7
      · by_cases ha6 : a ≤ 6
        · have tri_step_left : ∀ {p r : ℕ}, 1 ≤ p → p < r → r ≤ 7 →
              mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.2.1 p r ≤
                mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.2.1 (p + 1) r := by
            intro p r hp1 hlt hr7
            have hpr : p ≤ r := le_of_lt hlt
            set i := p - 1; set j := r - p
            have hi : i < 7 := by omega
            have hj : j < 7 - i := by omega
            have hcell := List.all_eq_true.1
              (List.all_eq_true.1 tk_vtd_tri_12_ok i (List.mem_range.2 hi)) j (List.mem_range.2 hj)
            rw [Bool.and_eq_true] at hcell
            have hm12L : min (q - (p + r)) 12 = 12 := Nat.min_eq_right (by omega)
            have hm12R : min (q - (p + r + 1)) 12 = 12 := Nat.min_eq_right (by omega)
            have hs_rel : q - (p + r) - 12 = 1 + (q - (p + r + 1) - 12) := by omega
            have op_rewrite : ∀ M : ℕ → ℕ → ℚ, Clamped2 8 M →
                ∀ K, Sq 9 K →
                dot2_9 K ((op2 30)^[12] ((op2 122)^[q - (p + r) - 12] M)) =
                  dot2_9 (step2T 122 (iter (step2T 30) 12 K)) ((op2 122)^[q - (p + r + 1) - 12] M) := by
              intro M hM K hK
              rw [hs_rel, Function.iterate_add_apply, Function.iterate_one]
              symm
              rw [dot2_9_step2T_122 (Sq_iter_step2T 30 hK 12) (op2_iter_clamped hM _),
                dot2_9_iter_step2T_30 hK (opB_clamped (op2_iter_clamped hM _)) 12]
            obtain ⟨aL, bL, hbL, hmL, haL, hbL_eq⟩ := stepDP_vtd_tri_eq q p r hSt hp1 hpr hr7 (by omega)
            obtain ⟨aR, bR, hbR, hmR, haR, hbR_eq⟩ :=
              stepDP_vtd_tri_eq q (p + 1) r hSt (by omega) (by omega) hr7 (by omega)
            rw [hmL, hmR]
            refine min_divCeil_mono hbL hbR ?_
            have hok := hcell.2
            have hcond : i + 1 < 7 ∧ 0 < j := ⟨by omega, by omega⟩
            simp only [hcond, and_self, ↓reduceIte] at hok
            have hchk := chk2D_all_le_of_symm hok (M := (op2 122)^[q - (p + r + 1) - 12] comb)
              (fun x y => opB_iter_nonneg (by norm_num) (by norm_num) (by norm_num) hcomb_nn (q - (p + r + 1) - 12) x y)
              (opB_iter_symm2 hcomb_sym (q - (p + r + 1) - 12))
            have hL_eq : (aL : ℚ) = dot2_9 (step2T 122 (iter (step2T 30) 12 (pad9 ((tkD180_P11_tri.getD i []).getD j []))))
                ((op2 122)^[q - (p + r + 1) - 12] comb) := by
              rw [haL, fTwoTd_eq_dot _ hpr, hcomb_def, hm12L]
              exact op_rewrite comb hcomb_cl _ (Sq_pad9 _)
            have hR_eq : (aR : ℚ) = dot2_9 (iter (step2T 30) 12 (pad9 ((tkD180_P11_tri.getD (i + 1) []).getD (j - 1) [])))
                ((op2 122)^[q - (p + r + 1) - 12] comb) := by
              rw [haR, fTwoTd_eq_dot _ (by omega : p + 1 ≤ r), hcomb_def,
                show p + 1 + r = p + r + 1 by omega, hm12R,
                dot2_9_iter_step2T_30 (Sq_pad9 _) (op2_iter_clamped hcomb_cl _) 12]
              simp only [i, j, show p + 1 - 1 = i + 1 by omega, show r - (p + 1) = j - 1 by omega]
            rw [← hL_eq, ← hR_eq] at hchk
            simp only [Nat.cast_ofNat] at hchk
            have hden_rel : 8 * (bL : ℚ) = 31 * (bR : ℚ) := by
              rw [hbL_eq, hbR_eq, show p + 1 + r = p + r + 1 by omega, hm12L, hm12R,
                show q - (p + r) - 12 = (q - (p + r + 1) - 12) + 1 by omega, pow_succ, pow_succ]
              ring
            rw [div_le_div_iff₀ (by exact_mod_cast hbL) (by exact_mod_cast hbR)]
            have hbL0 : (0 : ℚ) < bL := by exact_mod_cast hbL
            have hbR0 : (0 : ℚ) < bR := by exact_mod_cast hbR
            nlinarith
          have tri_step_right : ∀ {p r : ℕ}, 1 ≤ p → p ≤ r → r ≤ 6 →
              mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.2.1 p r ≤
                mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.2.1 p (r + 1) := by
            intro p r hp1 hpr hr6
            have hr7 : r ≤ 7 := by omega
            set i := p - 1; set j := r - p
            have hi : i < 7 := by omega
            have hj : j < 7 - i := by omega
            have hcell := List.all_eq_true.1
              (List.all_eq_true.1 tk_vtd_tri_12_ok i (List.mem_range.2 hi)) j (List.mem_range.2 hj)
            rw [Bool.and_eq_true] at hcell
            have hm12L : min (q - (p + r)) 12 = 12 := Nat.min_eq_right (by omega)
            have hm12R : min (q - (p + r + 1)) 12 = 12 := Nat.min_eq_right (by omega)
            have hs_rel : q - (p + r) - 12 = 1 + (q - (p + r + 1) - 12) := by omega
            have op_rewrite : ∀ M : ℕ → ℕ → ℚ, Clamped2 8 M →
                ∀ K, Sq 9 K →
                dot2_9 K ((op2 30)^[12] ((op2 122)^[q - (p + r) - 12] M)) =
                  dot2_9 (step2T 122 (iter (step2T 30) 12 K)) ((op2 122)^[q - (p + r + 1) - 12] M) := by
              intro M hM K hK
              rw [hs_rel, Function.iterate_add_apply, Function.iterate_one]
              symm
              rw [dot2_9_step2T_122 (Sq_iter_step2T 30 hK 12) (op2_iter_clamped hM _),
                dot2_9_iter_step2T_30 hK (opB_clamped (op2_iter_clamped hM _)) 12]
            obtain ⟨aL, bL, hbL, hmL, haL, hbL_eq⟩ := stepDP_vtd_tri_eq q p r hSt hp1 hpr hr7 (by omega)
            obtain ⟨aR, bR, hbR, hmR, haR, hbR_eq⟩ :=
              stepDP_vtd_tri_eq q p (r + 1) hSt hp1 (by omega) (by omega) (by omega)
            rw [hmL, hmR]
            refine min_divCeil_mono hbL hbR ?_
            have hok := hcell.1
            have hcond : j + 1 < 7 - i := by omega
            simp only [hcond, ↓reduceIte] at hok
            have hchk := chk2D_all_le_of_symm hok (M := (op2 122)^[q - (p + r + 1) - 12] comb)
              (fun x y => opB_iter_nonneg (by norm_num) (by norm_num) (by norm_num) hcomb_nn (q - (p + r + 1) - 12) x y)
              (opB_iter_symm2 hcomb_sym (q - (p + r + 1) - 12))
            have hL_eq : (aL : ℚ) = dot2_9 (step2T 122 (iter (step2T 30) 12 (pad9 ((tkD180_P11_tri.getD i []).getD j []))))
                ((op2 122)^[q - (p + r + 1) - 12] comb) := by
              rw [haL, fTwoTd_eq_dot _ hpr, hcomb_def, hm12L]
              exact op_rewrite comb hcomb_cl _ (Sq_pad9 _)
            have hR_eq : (aR : ℚ) = dot2_9 (iter (step2T 30) 12 (pad9 ((tkD180_P11_tri.getD i []).getD (j + 1) [])))
                ((op2 122)^[q - (p + r + 1) - 12] comb) := by
              rw [haR, fTwoTd_eq_dot _ (by omega : p ≤ r + 1), hcomb_def,
                show p + (r + 1) = p + r + 1 by omega, hm12R,
                dot2_9_iter_step2T_30 (Sq_pad9 _) (op2_iter_clamped hcomb_cl _) 12]
              simp only [i, j, show r + 1 - p = j + 1 by omega]
            rw [← hL_eq, ← hR_eq] at hchk
            simp only [Nat.cast_ofNat] at hchk
            have hden_rel : 8 * (bL : ℚ) = 31 * (bR : ℚ) := by
              rw [hbL_eq, hbR_eq, show p + (r + 1) = p + r + 1 by omega, hm12L, hm12R,
                show q - (p + r) - 12 = (q - (p + r + 1) - 12) + 1 by omega, pow_succ, pow_succ]
              ring
            rw [div_le_div_iff₀ (by exact_mod_cast hbL) (by exact_mod_cast hbR)]
            have hbL0 : (0 : ℚ) < bL := by exact_mod_cast hbL
            have hbR0 : (0 : ℚ) < bR := by exact_mod_cast hbR
            nlinarith
          by_cases hab : a < b
          · exact tri_step_left ha1 hab hb7
          · rw [hSym a b, hSym (a + 1) b]
            exact tri_step_right hb1 (by omega) ha6
        · -- `a = 7, 1 ≤ b ≤ 7`: flip `(7, b) -> (8, b)` to `(b, 7) -> (b, 8)`.
          have haeq : a = 7 := by omega
          subst haeq
          rw [hSym 7 b, hSym 8 b]
          obtain ⟨aL, bL, hbL, hmL, haL, hbL_eq⟩ := stepDP_vtd_tri_eq q b 7 hSt hb1 hb7 le_rfl (by omega)
          obtain ⟨aR, bR, hbR, hmR, _, haR, hbR_eq⟩ := stepDP_vtd_b8_eq q b hSt hb1 hb7 (by omega)
          rw [hmL, hmR]
          refine min_divCeil_mono hbL hbR ?_
          have hm12 : min (q - (b + 7)) 12 = 12 := Nat.min_eq_right (by omega)
          have hm122 := op2_122_iter_le hcomb_mono (q - (b + 7) - 12)
          have hstep1 : ∀ x y, (op2 30)^[12] ((op2 122)^[q - (b + 7) - 12] comb) x y ≤
              (124 / 32 : ℚ) ^ (q - (b + 7) - 12) * (op2 30)^[q - (b + 7)] combSat x y := by
            intro x y
            have hinner : ∀ u v, (op2 122)^[q - (b + 7) - 12] comb u v ≤
                (124 / 32 : ℚ) ^ (q - (b + 7) - 12) * (op2 30)^[q - (b + 7) - 12] combSat u v := fun u v =>
              (hm122 u v).trans (mul_le_mul_of_nonneg_left
                (opB_iter_pointwise_le (by norm_num) (by norm_num) (by norm_num) hcomb_le_cs _ u v)
                (by positivity))
            have houter := opB_iter_pointwise_le (a := 30) (b1 := 1) (b2 := 1)
              (by norm_num) (by norm_num) (by norm_num) hinner 12 x y
            rw [opB_iter_mul_const, ← Function.iterate_add_apply,
              show 12 + (q - (b + 7) - 12) = q - (b + 7) by omega] at houter
            exact houter
          have hdot1 : (aL : ℚ) ≤ (124 / 32 : ℚ) ^ (q - (b + 7) - 12) *
              dot2_9 (pad9 ((tkD180_P11_tri.getD (b - 1) []).getD (7 - b) []))
                ((op2 30)^[q - (b + 7)] combSat) := by
            rw [haL, fTwoTd_eq_dot _ hb7, hcomb_def, hm12]
            have h1 := dot2_9_mono_fn (K := pad9 ((tkD180_P11_tri.getD (b - 1) []).getD (7 - b) [])) hstep1
            refine h1.trans_eq ?_
            unfold dot2_9; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          have hmem : b - 1 ∈ List.range 7 := List.mem_range.2 (by omega)
          have hok := List.all_eq_true.1 tk_vtd_b8_ok.1 (b - 1) hmem
          dsimp only at hok
          rw [show b - 1 + 1 = b by omega] at hok
          have hchk := chk2D_all_le_of_symm hok (M := (op2 30)^[q - (b + 7)] combSat)
            (fun x y => opB_iter_nonneg (by norm_num) (by norm_num) (by norm_num) hcs_nn (q - (b + 7)) x y)
            (opB_iter_symm2 hcs_sym (q - (b + 7)))
          rw [dot2_9_iter_step2T_30 (Sq_s1Mat b) (op2_iter_clamped hcs_cl _) 7,
            ← Function.iterate_add_apply, show 7 + (q - (b + 7)) = q - b by omega,
            ← hcs_def, ← fOneATd_eq_dot _ hb1 hb7, ← haR, hcs_def] at hchk
          change _ * dot2_9 _ _ ≤ (scB96 : ℚ) * (aR : ℚ) at hchk
          rw [Nat.cast_one, one_mul] at hchk
          have haL_le : (aL : ℚ) ≤ (124 / 32 : ℚ) ^ (q - (b + 7) - 12) * scB96 * (aR : ℚ) := by
            nlinarith [hdot1, hchk, show (0 : ℚ) ≤ (124 / 32 : ℚ) ^ (q - (b + 7) - 12) by positivity]
          have hden_rel : (bL : ℚ) = (124 / 32 : ℚ) ^ (q - (b + 7) - 12) * scB96 * (bR : ℚ) := by
            rw [hbL_eq, hbR_eq, hm12]
            have hqb : q - b = 7 + 12 + (q - (b + 7) - 12) := by omega
            have hpb : 32 ^ (b + 7) = (32 : ℚ) ^ b * 32 ^ 7 := pow_add 32 b 7
            have hqpow : (32 : ℚ) ^ (q - b) = 32 ^ 7 * 32 ^ 12 * 32 ^ (q - (b + 7) - 12) := by
              rw [hqb, pow_add, pow_add]
            rw [hpb, hqpow, div_pow]
            field_simp
          have hsB := scB96_pos
          have hbR0 : (bR : ℚ) ≠ 0 := ne_of_gt (by exact_mod_cast hbR)
          rw [hden_rel]
          calc (aL : ℚ) / ((124 / 32 : ℚ) ^ (q - (b + 7) - 12) * scB96 * (bR : ℚ))
              ≤ ((124 / 32 : ℚ) ^ (q - (b + 7) - 12) * scB96 * (aR : ℚ)) /
                  ((124 / 32 : ℚ) ^ (q - (b + 7) - 12) * scB96 * (bR : ℚ)) :=
                div_le_div_of_nonneg_right haL_le (by positivity)
            _ = (aR : ℚ) / (bR : ℚ) := by field_simp
      · -- `1 ≤ a ≤ 7, 8 ≤ b`.
        rw [mfun8_clamp_right _ a b (by omega), mfun8_clamp_right _ (a + 1) b (by omega)]
        by_cases ha6 : a ≤ 6
        · obtain ⟨aL, bL, hbL, hmL, _, haL, hbL_eq⟩ := stepDP_vtd_b8_eq q a hSt ha1 (by omega) (by omega)
          obtain ⟨aR, bR, hbR, hmR, _, haR, hbR_eq⟩ := stepDP_vtd_b8_eq q (a + 1) hSt (by omega) (by omega) (by omega)
          rw [hmL, hmR]
          refine min_divCeil_mono hbL hbR ?_
          have hmem : a ∈ List.range' 1 6 := List.mem_range'.2 ⟨a - 1, by omega, by omega⟩
          set k := kS1B8.getD a 0
          have hk_bnd : a + 1 + k ≤ 38 := by
            have hb := of_decide_eq_true (List.all_eq_true.1 tk_s1b8_bounds_ok a hmem)
            have hk_eq : k = kS1B8.getD a 99 := kS1B8_getD_eq a ha1 ha6
            omega
          have hok := List.all_eq_true.1 tk_vtd_b8_ok.2.1 a hmem
          have hchk := chk2D_all_le_of_symm hok (M := (op2 30)^[q - (a + 1) - k] combSat)
            (fun x y => opB_iter_nonneg (by norm_num) (by norm_num) (by norm_num) hcs_nn (q - (a + 1) - k) x y)
            (opB_iter_symm2 hcs_sym (q - (a + 1) - k))
          have hL_eq : (aL : ℚ) = dot2_9 (iter (step2T 30) (k + 1) (s1Mat a))
              ((op2 30)^[q - (a + 1) - k] combSat) := by
            rw [haL, fOneATd_eq_dot _ ha1 (by omega), hcs_def,
              dot2_9_iter_step2T_30 (Sq_s1Mat a) (op2_iter_clamped hcs_cl _) (k + 1),
              ← Function.iterate_add_apply, show (k + 1) + (q - (a + 1) - k) = q - a by omega]
          have hR_eq : (aR : ℚ) = dot2_9 (iter (step2T 30) k (s1Mat (a + 1)))
              ((op2 30)^[q - (a + 1) - k] combSat) := by
            rw [haR, fOneATd_eq_dot _ (by omega : 1 ≤ a + 1) (by omega : a + 1 ≤ 7), hcs_def,
              dot2_9_iter_step2T_30 (Sq_s1Mat (a + 1)) (op2_iter_clamped hcs_cl _) k,
              ← Function.iterate_add_apply, show k + (q - (a + 1) - k) = q - (a + 1) by omega]
          dsimp only [k] at hL_eq hR_eq hchk
          rw [← hL_eq, ← hR_eq] at hchk
          simp only [Nat.cast_one, one_mul] at hchk
          have hden_eq : (bL : ℚ) = (bR : ℚ) := by
            rw [hbL_eq, hbR_eq, show q - a = (q - (a + 1)) + 1 by omega, pow_succ, pow_succ]
            ring
          rw [hden_eq]
          exact div_le_div_of_nonneg_right hchk (by exact_mod_cast hbR.le)
        · -- `a = 7`: `(7, 8) -> (8, 8)`.
          have haeq : a = 7 := by omega
          subst haeq
          obtain ⟨aL, bL, hbL, hmL, _, haL, hbL_eq⟩ := stepDP_vtd_b8_eq q 7 hSt (by omega) le_rfl (by omega)
          obtain ⟨_, b1, c1, d1, hd1, _, _, hmR, _, _, hb1, hc1, hd1_eq⟩ := stepDP_sat_eq q hSt
          rw [hmL, hmR, if_pos (by omega)]
          refine min_divCeil_mono hbL (Nat.mul_pos (by decide) hd1) ?_
          have hchk := chk2D_all_le_of_symm tk_vtd_b8_ok.2.2 (M := (op2 30)^[q - 7] combSat)
            (fun x y => opB_iter_nonneg (by norm_num) (by norm_num) (by norm_num) hcs_nn (q - 7) x y)
            (opB_iter_symm2 hcs_sym (q - 7))
          rw [dot2_9_iter_step2T_30 Sq_e00_9 (op2_iter_clamped hcs_cl _) 7,
            ← Function.iterate_add_apply, show 7 + (q - 7) = q by omega, dot2_9_e00_9] at hchk
          have hcombSat0 : ((op2 30)^[q] combSat 0 0) = (b1 : ℚ) + 3 * c1 := by
            dsimp only [combSat]
            rw [opB_iter_linear_add_smul 30 1 1 3, ← hb1, ← hc1]
          rw [Nat.cast_one, one_mul, ← hcs_def, ← fOneATd_eq_dot _ (by omega) le_rfl, ← haL, hcs_def,
            hcombSat0, show ((B96 : ℕ) : ℚ) = scB96 from rfl] at hchk
          have hsB := scB96_pos
          have hbL_eq' : (bL : ℚ) = scB96 * (4 * 32 ^ q) := by
            rw [hbL_eq, show q = 7 + (q - 7) by omega, pow_add 32 7 (q - 7)]
            simp only [Nat.add_sub_cancel_left]
            ring
          rw [hbL_eq', show ((4 * d1 : ℕ) : ℚ) = 4 * 32 ^ q by push_cast; rw [hd1_eq]]
          calc (aL : ℚ) / (scB96 * (4 * 32 ^ q))
              ≤ (scB96 * ((b1 : ℚ) + 3 * c1)) / (scB96 * (4 * 32 ^ q)) :=
                div_le_div_of_nonneg_right hchk (by positivity)
            _ = ((b1 + 3 * c1 : ℕ) : ℚ) / (4 * 32 ^ q) := by
                push_cast; field_simp
    · unfold mfun8
      rw [show min a 8 = 8 by omega, show min (a + 1) 8 = 8 by omega]
  exact ⟨hrow, fun a b => by rw [hSym a b, hSym a (b + 1)]; exact hrow b a⟩

private theorem stepDP_vtdSat_mono2 {q : ℕ} (hq : 38 ≤ q) {st : DPState} (hInv : StateInv38 st) :
    Mono2 (mfun8 (stepDP q st).2.2.2) := by
  rcases st with ⟨Vs, Vts, Vtd, VtdSat⟩
  have hSt : StValidShape Vs Vts Vtd VtdSat := hInv.shape
  have hSym : Symm2 (mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.2.2) :=
    (stepLayer_symm q (densFor q).1 (densFor q).2.1 (densFor q).2.2.1
      (densFor q).2.2.2.1 (densFor q).2.2.2.2.1 (densFor q).2.2.2.2.2 (Vs, Vts, Vtd, VtdSat)).2.2
  have hzero : (∀ c, mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.2.2 0 c = 0 ∧
      mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.2.2 c 0 = 0) :=
    (stepLayer_zero_bounds q (densFor q).1 (densFor q).2.1 (densFor q).2.2.1
      (densFor q).2.2.2.1 (densFor q).2.2.2.2.1 (densFor q).2.2.2.2.2 (Vs, Vts, Vtd, VtdSat)).2.2.2
  let comb := fun x y => mfun8 Vts x y + 3 * mfun8 Vtd x y
  have hcomb_def : (fun x y => mfun8 Vts x y + 3 * mfun8 Vtd x y) = comb := rfl
  have hcomb_nn : ∀ x y, 0 ≤ comb x y := fun x y => by
    dsimp only [comb]; have := mfun8_nonneg Vts x y; have := mfun8_nonneg Vtd x y; positivity
  have hcomb_cl : Clamped2 8 comb := fun x y => by
    dsimp only [comb]; rw [mfun8_clamped Vts x y, mfun8_clamped Vtd x y]
  have hcomb_sym : Symm2 comb := fun x y => by
    dsimp only [comb]; rw [hInv.symm.1 x y, hInv.symm.2.1 x y]
  let combSat := fun x y => mfun8 Vts x y + 3 * mfun8 VtdSat x y
  have hcs_def : (fun x y => mfun8 Vts x y + 3 * mfun8 VtdSat x y) = combSat := rfl
  have hcs_nn : ∀ x y, 0 ≤ combSat x y := fun x y => by
    dsimp only [combSat]; have := mfun8_nonneg Vts x y; have := mfun8_nonneg VtdSat x y; positivity
  have hcs_cl : Clamped2 8 combSat := fun x y => by
    dsimp only [combSat]; rw [mfun8_clamped Vts x y, mfun8_clamped VtdSat x y]
  have hcs_sym : Symm2 combSat := fun x y => by
    dsimp only [combSat]; rw [hInv.symm.1 x y, hInv.symm.2.2 x y]
  have hcomb_le_cs : ∀ x y, comb x y ≤ combSat x y := fun x y => by
    dsimp only [comb, combSat]; linarith [hInv.td_le_tdSat x y]
  have hrow : ∀ a b, mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.2.2 a b ≤
      mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.2.2 (a + 1) b := by
    intro a b
    rcases Nat.eq_zero_or_pos a with rfl | ha1
    · rw [(hzero b).1]; exact mfun8_nonneg _ _ _
    by_cases ha7 : a ≤ 7
    · rcases Nat.eq_zero_or_pos b with rfl | hb1
      · rw [(hzero a).2, (hzero (a + 1)).2]
      by_cases hb7 : b ≤ 7
      · by_cases ha6 : a ≤ 6
        · have tri_step_left : ∀ {p r : ℕ}, 1 ≤ p → p < r → r ≤ 7 →
              mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.2.2 p r ≤
                mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.2.2 (p + 1) r := by
            intro p r hp1 hlt hr7
            have hpr : p ≤ r := le_of_lt hlt
            set i := p - 1; set j := r - p
            have hi : i < 7 := by omega
            have hj : j < 7 - i := by omega
            have hrem : 2 * (i + 1) + j = p + r := by omega
            have hbnd := List.all_eq_true.1
              (List.all_eq_true.1 tk_tds_bounds_ok i (List.mem_range.2 hi)) j (List.mem_range.2 hj)
            rw [Bool.and_eq_true] at hbnd
            have hcell := List.all_eq_true.1
              (List.all_eq_true.1 tk_tds_tri_ok i (List.mem_range.2 hi)) j (List.mem_range.2 hj)
            rw [Bool.and_eq_true] at hcell
            obtain ⟨aL, bL, hbL, hmL, haL, hbL_eq⟩ := stepDP_vtdSat_tri_eq q p r hSt hp1 hpr hr7 (by omega)
            obtain ⟨aR, bR, hbR, hmR, haR, hbR_eq⟩ :=
              stepDP_vtdSat_tri_eq q (p + 1) r hSt (by omega) (by omega) hr7 (by omega)
            rw [hmL, hmR]
            refine min_divCeil_mono hbL hbR ?_
            have hcond : i + 1 < 7 ∧ 0 < j := ⟨by omega, by omega⟩
            have hbndV := hbnd.2
            have hok := hcell.2
            simp only [hcond, and_self, ↓reduceIte] at hbndV hok
            set kv := (kTdsV.getD i []).getD j 0
            have hkv_le : kv ≤ q - (p + r + 1) := by
              have hk_nat := of_decide_eq_true hbndV
              have hkeq : kv = (kTdsV.getD i []).getD j 99 := kTdsV_getD_eq i j hi hj
              omega
            have hchk := chk2D_all_le_of_symm hok (M := (op2 30)^[q - (p + r + 1) - kv] comb)
              (fun x y => opB_iter_nonneg (by norm_num) (by norm_num) (by norm_num) hcomb_nn (q - (p + r + 1) - kv) x y)
              (opB_iter_symm2 hcomb_sym (q - (p + r + 1) - kv))
            rw [dot2_9_iter_step2T_30 (Sq_pad9 _) (op2_iter_clamped hcomb_cl _) (kv + 1),
              dot2_9_iter_step2T_30 (Sq_pad9 _) (op2_iter_clamped hcomb_cl _) kv,
              ← Function.iterate_add_apply, ← Function.iterate_add_apply,
              show (kv + 1) + (q - (p + r + 1) - kv) = q - (p + r) by omega,
              show kv + (q - (p + r + 1) - kv) = q - (p + 1 + r) by omega,
              ← hcomb_def, ← fTwoTdSat_eq_dot _ hpr, ← haL] at hchk
            have hR_eq : (aR : ℚ) = dot2_9 (pad9 ((tkD180_P11_tri.getD (i + 1) []).getD (j - 1) []))
                ((op2 30)^[q - (p + 1 + r)] comb) := by
              rw [haR, fTwoTdSat_eq_dot _ (by omega : p + 1 ≤ r), hcomb_def]
              simp only [i, j, show p + 1 - 1 = i + 1 by omega, show r - (p + 1) = j - 1 by omega]
            rw [← hR_eq] at hchk
            simp_rw [Nat.cast_one, one_mul] at hchk
            have hden_eq : (bL : ℚ) = (bR : ℚ) := by
              rw [hbL_eq, hbR_eq, show p + 1 + r = p + r + 1 by omega,
                show q - (p + r) = (q - (p + r + 1)) + 1 by omega, pow_succ, pow_succ]
              ring
            rw [hden_eq]
            exact div_le_div_of_nonneg_right hchk (by exact_mod_cast hbR.le)
          have tri_step_right : ∀ {p r : ℕ}, 1 ≤ p → p ≤ r → r ≤ 6 →
              mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.2.2 p r ≤
                mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.2.2 p (r + 1) := by
            intro p r hp1 hpr hr6
            have hr7 : r ≤ 7 := by omega
            set i := p - 1; set j := r - p
            have hi : i < 7 := by omega
            have hj : j < 7 - i := by omega
            have hrem : 2 * (i + 1) + j = p + r := by omega
            have hbnd := List.all_eq_true.1
              (List.all_eq_true.1 tk_tds_bounds_ok i (List.mem_range.2 hi)) j (List.mem_range.2 hj)
            rw [Bool.and_eq_true] at hbnd
            have hcell := List.all_eq_true.1
              (List.all_eq_true.1 tk_tds_tri_ok i (List.mem_range.2 hi)) j (List.mem_range.2 hj)
            rw [Bool.and_eq_true] at hcell
            obtain ⟨aL, bL, hbL, hmL, haL, hbL_eq⟩ := stepDP_vtdSat_tri_eq q p r hSt hp1 hpr hr7 (by omega)
            obtain ⟨aR, bR, hbR, hmR, haR, hbR_eq⟩ :=
              stepDP_vtdSat_tri_eq q p (r + 1) hSt hp1 (by omega) (by omega) (by omega)
            rw [hmL, hmR]
            refine min_divCeil_mono hbL hbR ?_
            have hcond : j + 1 < 7 - i := by omega
            have hbndH := hbnd.1
            have hok := hcell.1
            simp only [hcond, ↓reduceIte] at hbndH hok
            set kh := (kTdsH.getD i []).getD j 0
            have hkh_le : kh ≤ q - (p + r + 1) := by
              have hk_nat := of_decide_eq_true hbndH
              have hkeq : kh = (kTdsH.getD i []).getD j 99 := kTdsH_getD_eq i j hi hj
              omega
            have hchk := chk2D_all_le_of_symm hok (M := (op2 30)^[q - (p + r + 1) - kh] comb)
              (fun x y => opB_iter_nonneg (by norm_num) (by norm_num) (by norm_num) hcomb_nn (q - (p + r + 1) - kh) x y)
              (opB_iter_symm2 hcomb_sym (q - (p + r + 1) - kh))
            rw [dot2_9_iter_step2T_30 (Sq_pad9 _) (op2_iter_clamped hcomb_cl _) (kh + 1),
              dot2_9_iter_step2T_30 (Sq_pad9 _) (op2_iter_clamped hcomb_cl _) kh,
              ← Function.iterate_add_apply, ← Function.iterate_add_apply,
              show (kh + 1) + (q - (p + r + 1) - kh) = q - (p + r) by omega,
              show kh + (q - (p + r + 1) - kh) = q - (p + (r + 1)) by omega,
              ← hcomb_def, ← fTwoTdSat_eq_dot _ hpr, ← haL] at hchk
            have hR_eq : (aR : ℚ) = dot2_9 (pad9 ((tkD180_P11_tri.getD i []).getD (j + 1) []))
                ((op2 30)^[q - (p + (r + 1))] comb) := by
              rw [haR, fTwoTdSat_eq_dot _ (by omega : p ≤ r + 1), hcomb_def]
              simp only [i, j, show r + 1 - p = j + 1 by omega]
            rw [← hR_eq] at hchk
            simp_rw [Nat.cast_one, one_mul] at hchk
            have hden_eq : (bL : ℚ) = (bR : ℚ) := by
              rw [hbL_eq, hbR_eq, show p + (r + 1) = p + r + 1 by omega,
                show q - (p + r) = (q - (p + r + 1)) + 1 by omega, pow_succ, pow_succ]
              ring
            rw [hden_eq]
            exact div_le_div_of_nonneg_right hchk (by exact_mod_cast hbR.le)
          by_cases hab : a < b
          · exact tri_step_left ha1 hab hb7
          · rw [hSym a b, hSym (a + 1) b]
            exact tri_step_right hb1 (by omega) ha6
        · -- `a = 7, 1 ≤ b ≤ 7`: flip `(7, b) -> (8, b)` to `(b, 7) -> (b, 8)`.
          have haeq : a = 7 := by omega
          subst haeq
          rw [hSym 7 b, hSym 8 b]
          obtain ⟨aL, bL, hbL, hmL, haL, hbL_eq⟩ := stepDP_vtdSat_tri_eq q b 7 hSt hb1 hb7 le_rfl (by omega)
          obtain ⟨aR, bR, hbR, _, hmR, haR, hbR_eq⟩ := stepDP_vtd_b8_eq q b hSt hb1 hb7 (by omega)
          rw [hmL, hmR]
          refine min_divCeil_mono hbL hbR ?_
          have hmem : b - 1 ∈ List.range 7 := List.mem_range.2 (by omega)
          have hok := List.all_eq_true.1 tk_vtd_b8_ok.1 (b - 1) hmem
          dsimp only at hok
          rw [show b - 1 + 1 = b by omega] at hok
          have hchk := chk2D_all_le_of_symm hok (M := (op2 30)^[q - (b + 7)] combSat)
            (fun x y => opB_iter_nonneg (by norm_num) (by norm_num) (by norm_num) hcs_nn (q - (b + 7)) x y)
            (opB_iter_symm2 hcs_sym (q - (b + 7)))
          rw [dot2_9_iter_step2T_30 (Sq_s1Mat b) (op2_iter_clamped hcs_cl _) 7,
            ← Function.iterate_add_apply, show 7 + (q - (b + 7)) = q - b by omega,
            ← hcs_def, ← fOneATd_eq_dot _ hb1 hb7, ← haR, hcs_def] at hchk
          have hcomb_mono_op := opB_iter_pointwise_le (a := 30) (b1 := 1) (b2 := 1)
            (by norm_num) (by norm_num) (by norm_num) hcomb_le_cs (q - (b + 7))
          have haL_le_cs : (aL : ℚ) ≤ dot2_9 (pad9 ((tkD180_P11_tri.getD (b - 1) []).getD (7 - b) []))
              ((op2 30)^[q - (b + 7)] combSat) := by
            rw [haL, fTwoTdSat_eq_dot _ hb7, hcomb_def]
            exact dot2_9_mono_fn hcomb_mono_op
          change _ * dot2_9 _ _ ≤ (scB96 : ℚ) * (aR : ℚ) at hchk
          rw [Nat.cast_one, one_mul] at hchk
          have haL_le : (aL : ℚ) ≤ scB96 * (aR : ℚ) := haL_le_cs.trans hchk
          have hden_rel : (bL : ℚ) = scB96 * (bR : ℚ) := by
            rw [hbL_eq, hbR_eq, show q - b = 7 + (q - (b + 7)) by omega, pow_add 32 7 (q - (b + 7)),
              pow_add 32 b 7]
            ring
          have hsB := scB96_pos
          rw [hden_rel]
          calc (aL : ℚ) / (scB96 * (bR : ℚ))
              ≤ (scB96 * (aR : ℚ)) / (scB96 * (bR : ℚ)) := div_le_div_of_nonneg_right haL_le (by positivity)
            _ = (aR : ℚ) / (bR : ℚ) := by
                have hbR0 : (bR : ℚ) ≠ 0 := ne_of_gt (by exact_mod_cast hbR)
                field_simp
      · -- `1 ≤ a ≤ 7, 8 ≤ b`: reuse `b8Td` / `v88td` equality with `nVtd`.
        rw [mfun8_clamp_right _ a b (by omega), mfun8_clamp_right _ (a + 1) b (by omega),
          ← stepDP_vtd_b8_eq_vtdSat q a _, ← stepDP_vtd_b8_eq_vtdSat q (a + 1) _]
        exact (stepDP_vtd_mono2 hq hInv).1 a 8
    · unfold mfun8
      rw [show min a 8 = 8 by omega, show min (a + 1) 8 = 8 by omega]
  exact ⟨hrow, fun a b => by rw [hSym a b, hSym a (b + 1)]; exact hrow b a⟩

private theorem stepDP_td_le_tdSat {q : ℕ} (hq : 38 ≤ q) {st : DPState} (hInv : StateInv38 st)
    (a b : ℕ) :
    mfun8 (stepDP q st).2.2.1 a b ≤ mfun8 (stepDP q st).2.2.2 a b := by
  rcases st with ⟨Vs, Vts, Vtd, VtdSat⟩
  have hSt := hInv.shape
  have hSymTd : Symm2 (mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.2.1) :=
    (stepLayer_symm q (densFor q).1 (densFor q).2.1 (densFor q).2.2.1
      (densFor q).2.2.2.1 (densFor q).2.2.2.2.1 (densFor q).2.2.2.2.2 (Vs, Vts, Vtd, VtdSat)).2.1
  have hSymSat : Symm2 (mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.2.2) :=
    (stepLayer_symm q (densFor q).1 (densFor q).2.1 (densFor q).2.2.1
      (densFor q).2.2.2.1 (densFor q).2.2.2.2.1 (densFor q).2.2.2.2.2 (Vs, Vts, Vtd, VtdSat)).2.2
  have hcore : ∀ p r, p ≤ r →
      mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.2.1 p r ≤
        mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.2.2 p r := by
    intro p r hpr
    rcases Nat.eq_zero_or_pos p with rfl | hp1
    · have hz : (∀ c, mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.2.1 0 c = 0 ∧
          mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.2.1 c 0 = 0) ∧
          (∀ c, mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.2.2 0 c = 0 ∧
          mfun8 (stepDP q (Vs, Vts, Vtd, VtdSat)).2.2.2 c 0 = 0) :=
        (stepLayer_zero_bounds q (densFor q).1 (densFor q).2.1 (densFor q).2.2.1
          (densFor q).2.2.2.1 (densFor q).2.2.2.2.1 (densFor q).2.2.2.2.2 (Vs, Vts, Vtd, VtdSat)).2.2
      rw [(hz.1 r).1, (hz.2 r).1]
    by_cases hr7 : r ≤ 7
    · obtain ⟨aL, bL, hbL, hmL, haL, hbL_eq⟩ := stepDP_vtd_tri_eq q p r hSt hp1 hpr hr7 (by omega)
      obtain ⟨aR, bR, hbR, hmR, haR, hbR_eq⟩ := stepDP_vtdSat_tri_eq q p r hSt hp1 hpr hr7 (by omega)
      rw [hmL, hmR]
      refine min_divCeil_mono hbL hbR ?_
      set comb := fun x y => mfun8 Vts x y + 3 * mfun8 Vtd x y
      have hcomb_mono : Mono2 comb :=
        ⟨fun x y => by dsimp only [comb]; linarith [hInv.mono_ts.1 x y, hInv.mono_td.1 x y],
         fun x y => by dsimp only [comb]; linarith [hInv.mono_ts.2 x y, hInv.mono_td.2 x y]⟩
      have hm12 : min (q - (p + r)) 12 = 12 := Nat.min_eq_right (by omega)
      have h122 := op2_122_iter_le hcomb_mono (q - (p + r) - 12)
      have houter := fun x y =>
        opB_iter_pointwise_le (a := 30) (b1 := 1) (b2 := 1) (by norm_num) (by norm_num) (by norm_num)
          h122 12 x y
      have hstep : ∀ x y, (op2 30)^[12] ((op2 122)^[q - (p + r) - 12] comb) x y ≤
          (124 / 32 : ℚ) ^ (q - (p + r) - 12) * (op2 30)^[q - (p + r)] comb x y := by
        intro x y
        have h := houter x y
        rw [opB_iter_mul_const, ← Function.iterate_add_apply,
          show 12 + (q - (p + r) - 12) = q - (p + r) by omega] at h
        exact h
      have hdot : (aL : ℚ) ≤ (124 / 32 : ℚ) ^ (q - (p + r) - 12) * (aR : ℚ) := by
        rw [haL, haR, fTwoTd_eq_dot _ hpr, fTwoTdSat_eq_dot _ hpr, hm12]
        refine (dot2_9_mono_fn hstep).trans_eq ?_
        unfold dot2_9; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      have hden : (bL : ℚ) = (124 / 32 : ℚ) ^ (q - (p + r) - 12) * (bR : ℚ) := by
        rw [hbL_eq, hbR_eq, hm12]
        have hqpow : (32 : ℚ) ^ (q - (p + r)) = 32 ^ 12 * 32 ^ (q - (p + r) - 12) := by
          rw [← pow_add, show 12 + (q - (p + r) - 12) = q - (p + r) by omega]
        rw [hqpow, div_pow]
        field_simp
      have hbR0 : (bR : ℚ) ≠ 0 := ne_of_gt (by exact_mod_cast hbR)
      rw [hden]
      calc (aL : ℚ) / ((124 / 32 : ℚ) ^ (q - (p + r) - 12) * (bR : ℚ))
          ≤ ((124 / 32 : ℚ) ^ (q - (p + r) - 12) * (aR : ℚ)) /
              ((124 / 32 : ℚ) ^ (q - (p + r) - 12) * (bR : ℚ)) :=
            div_le_div_of_nonneg_right hdot (by positivity)
        _ = (aR : ℚ) / (bR : ℚ) := by field_simp
    · -- `8 ≤ r`: `mfun8` clamps `r` to `8`, where `nVtd` and `nVtdSat` are identical.
      rw [mfun8_clamp_right _ p r (by omega), mfun8_clamp_right _ p r (by omega)]
      exact le_of_eq (stepDP_vtd_b8_eq_vtdSat q p (Vs, Vts, Vtd, VtdSat))
  by_cases hab : a ≤ b
  · exact hcore a b hab
  · rw [hSymTd a b, hSymSat a b]
    exact hcore b a (by omega)

private theorem stepDP_inv38 {q : ℕ} (hq : 38 ≤ q) {st : DPState} (hInv : StateInv38 st) :
    StateInv38 (stepDP q st) := by
  have hSh := stepLayer_shape q (densFor q).1 (densFor q).2.1 (densFor q).2.2.1
    (densFor q).2.2.2.1 (densFor q).2.2.2.2.1 (densFor q).2.2.2.2.2 st
  have hSym := stepLayer_symm q (densFor q).1 (densFor q).2.1 (densFor q).2.2.1
    (densFor q).2.2.2.1 (densFor q).2.2.2.2.1 (densFor q).2.2.2.2.2 st
  have hLe := stepLayer_le_scale q (densFor q).1 (densFor q).2.1 (densFor q).2.2.1
    (densFor q).2.2.2.1 (densFor q).2.2.2.2.1 (densFor q).2.2.2.2.2 st
  exact
    { shape := hSh
      symm := hSym
      le_scale := hLe
      mono1 := stepDP_vs_mono1 hq hInv
      mono_ts := stepDP_vts_mono2 hq hInv
      mono_td := stepDP_vtd_mono2 hq hInv
      mono_tdSat := stepDP_vtdSat_mono2 hq hInv
      td_le_tdSat := stepDP_td_le_tdSat hq hInv }

end LargeQ

/-! ### Unified 9-step DP soundness (`q ≤ 37` and `38 ≤ q`) -/

section Chain

private theorem symm2_initSt_ts : Symm2 (mfun8 initSt.2.1) := fun _ _ => by simp [initSt_mfun8_ts]
private theorem symm2_initSt_td : Symm2 (mfun8 initSt.2.2.1) := fun _ _ => by simp [initSt_mfun8_td]
private theorem symm2_initSt_tdSat : Symm2 (mfun8 initSt.2.2.2) := fun _ _ => by simp [initSt_mfun8_tdSat]

private theorem state_step_symm (q m : ℕ) :
    Symm2 (mfun8 ((stepDP q)^[m] initSt).2.1) ∧
    Symm2 (mfun8 ((stepDP q)^[m] initSt).2.2.1) ∧
    Symm2 (mfun8 ((stepDP q)^[m] initSt).2.2.2) := by
  cases m with
  | zero => exact ⟨symm2_initSt_ts, symm2_initSt_td, symm2_initSt_tdSat⟩
  | succ k =>
      rw [Function.iterate_succ_apply']
      dsimp only [stepDP]
      exact stepLayer_symm q (densFor q).1 (densFor q).2.1 (densFor q).2.2.1
        (densFor q).2.2.2.1 (densFor q).2.2.2.2.1 (densFor q).2.2.2.2.2 _

private theorem state_step_shape (q m : ℕ) :
    StValidShape ((stepDP q)^[m] initSt).1 ((stepDP q)^[m] initSt).2.1
      ((stepDP q)^[m] initSt).2.2.1 ((stepDP q)^[m] initSt).2.2.2 := by
  cases m with
  | zero => exact initSt_shape
  | succ k =>
      rw [Function.iterate_succ_apply']
      dsimp only [stepDP]
      exact stepLayer_shape q (densFor q).1 (densFor q).2.1 (densFor q).2.2.1
        (densFor q).2.2.2.1 (densFor q).2.2.2.2.1 (densFor q).2.2.2.2.2 _

private theorem dp_step_nextLayer {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    (hTK : TKSound dig) (q r : ℕ) (K : ℚ) (hK : 0 ≤ K) (st : DPState)
    (hSt : StValidShape st.1 st.2.1 st.2.2.1 st.2.2.2)
    (hSym : Symm2 (mfun8 st.2.1) ∧ Symm2 (mfun8 st.2.2.1) ∧ Symm2 (mfun8 st.2.2.2))
    (hSc :
      (∀ n, 1 ≤ n → n ≤ 10 → n ≤ q →
        fSame (q - n) n (vfun11 st.1) (mfun8 st.2.1) (mfun8 st.2.2.1) /
          (128 * 32 ^ n * scB96 * 128 ^ (q - n)) ≤ (SCALE_DP : ℚ)) ∧
      (11 ≤ q →
        fSatSame q (vfun11 st.1) (mfun8 st.2.1) (mfun8 st.2.2.2) / (32 * 32 ^ q) ≤ (SCALE_DP : ℚ)) ∧
      (∀ n1 n2, 1 ≤ n1 → n1 ≤ n2 → n2 ≤ 7 → n1 + n2 ≤ q →
        fTwoTs (q - (n1 + n2)) n1 n2 (vfun11 st.1) (mfun8 st.2.1) (mfun8 st.2.2.1) /
          (128 * 32 ^ (n1 + n2) * scB96 ^ 2 * 128 ^ (q - (n1 + n2))) ≤ (SCALE_DP : ℚ)) ∧
      (∀ n1 n2, 1 ≤ n1 → n1 ≤ n2 → n2 ≤ 7 → n1 + n2 ≤ q →
        fTwoTd (q - (n1 + n2)) n1 n2 (mfun8 st.2.1) (mfun8 st.2.2.1) /
          (4 * 32 ^ (n1 + n2) * scB96 ^ 2 *
            (32 ^ min (q - (n1 + n2)) 12 * 124 ^ (q - (n1 + n2) - min (q - (n1 + n2)) 12))) ≤ (SCALE_DP : ℚ)) ∧
      (∀ n1 n2, 1 ≤ n1 → n1 ≤ n2 → n2 ≤ 7 → n1 + n2 ≤ q →
        fTwoTdSat (q - (n1 + n2)) n1 n2 (mfun8 st.2.1) (mfun8 st.2.2.1) /
          (4 * 32 ^ (n1 + n2) * scB96 ^ 2 * 32 ^ (q - (n1 + n2))) ≤ (SCALE_DP : ℚ)) ∧
      (∀ n1, 1 ≤ n1 → n1 ≤ 7 → n1 + 8 ≤ q →
        fOneATs (q - n1) n1 (vfun11 st.1) (mfun8 st.2.1) (mfun8 st.2.2.2) /
          (128 * 32 ^ n1 * scB96 * 32 ^ (q - n1)) ≤ (SCALE_DP : ℚ)) ∧
      (∀ n1, 1 ≤ n1 → n1 ≤ 7 → n1 + 8 ≤ q →
        fOneATd (q - n1) n1 (mfun8 st.2.1) (mfun8 st.2.2.2) /
          (4 * 32 ^ n1 * scB96 * 32 ^ (q - n1)) ≤ (SCALE_DP : ℚ)) ∧
      (16 ≤ q →
        fSatDiff q (mfun8 st.2.1) (mfun8 st.2.2.2) / (4 * 32 ^ q) ≤ (SCALE_DP : ℚ)))
    (hm1 : Mono1Upto q (vfun11 st.1))
    (hm2_ts : Mono2Upto q (mfun8 st.2.1))
    (hsk_td : Skew2Upto q (mfun8 st.2.2.1))
    (hSmallOrMono :
      (5 ≤ q ∧ q ≤ 10 ∧
        (∀ n1 n2, 1 ≤ n1 → n1 ≤ 7 → 1 ≤ n2 → n2 ≤ 7 → n1 + n2 ≤ q →
          ∀ p r, 1 ≤ p → p ≤ min n1 n2 → 1 ≤ r → r ≤ max n1 n2 →
          (worst30Op^[q - (n1 + n2)] (mfun8 st.2.1)) p r +
            3 * (worst30Op^[q - (n1 + n2)] (mfun8 st.2.2.1)) p r ≤
          ((op2 30)^[q - (n1 + n2)] (fun x y => mfun8 st.2.1 x y + 3 * mfun8 st.2.2.1 x y)) p r) ∧
        (∀ n1, 1 ≤ n1 → n1 ≤ 7 → n1 + 8 ≤ q →
          ∀ p, 1 ≤ p → p ≤ n1 →
          (worst30Op^[q - n1] (mfun8 st.2.1)) p 0 + 3 * (worst30Op^[q - n1] (mfun8 st.2.2.2)) p 0 ≤
            ((op2 30)^[q - n1] (mfun8 st.2.1)) p 0 + 3 * ((op2 30)^[q - n1] (mfun8 st.2.2.2)) p 0) ∧
        (q = 10 → 32 * (op2 30)^[8] (mfun8 st.2.2.2) 1 0 ≤ (op2 30)^[9] (mfun8 st.2.2.2) 1 0)) ∨
      ((q ≤ 4 ∨ 11 ≤ q) ∧ Mono2Upto q (mfun8 st.2.2.1) ∧ Mono2Upto q (mfun8 st.2.2.2)))
    (hNextS : NextLayerVs dig q r K (vfun11 st.1))
    (hNextTs : NextLayerVts dig q r K (mfun8 st.2.1))
    (hNextTd : NextLayerVtd dig q r K (mfun8 st.2.2.1))
    (hNextTdSat : NextLayerVtdSat dig q r K (mfun8 st.2.2.2)) :
    let K' := (32 * (Fintype.card C : ℚ)) ^ (q + 2) * K
    let st' := stepDP q st
    NextLayerVs dig q (r + 1) K' (vfun11 st'.1) ∧
    NextLayerVts dig q (r + 1) K' (mfun8 st'.2.1) ∧
    NextLayerVtd dig q (r + 1) K' (mfun8 st'.2.2.1) ∧
    NextLayerVtdSat dig q (r + 1) K' (mfun8 st'.2.2.2) := by
  rcases st with ⟨Vs, Vts, Vtd, VtdSat⟩
  dsimp only at hSt hSym hSc hm1 hm2_ts hsk_td hSmallOrMono hNextS hNextTs hNextTd hNextTdSat
  dsimp only [stepDP]
  have hK' : 0 ≤ (32 * (Fintype.card C : ℚ)) ^ (q + 2) * K := by positivity
  have hC0_or : IsEmpty C ∨ Nonempty C := isEmpty_or_nonempty C
  have hSym' :
      Symm2 (mfun8 (stepLayer q (densFor q).1 (densFor q).2.1 (densFor q).2.2.1
        (densFor q).2.2.2.1 (densFor q).2.2.2.2.1 (densFor q).2.2.2.2.2 (Vs, Vts, Vtd, VtdSat)).2.1) ∧
      Symm2 (mfun8 (stepLayer q (densFor q).1 (densFor q).2.1 (densFor q).2.2.1
        (densFor q).2.2.2.1 (densFor q).2.2.2.2.1 (densFor q).2.2.2.2.2 (Vs, Vts, Vtd, VtdSat)).2.2.1) ∧
      Symm2 (mfun8 (stepLayer q (densFor q).1 (densFor q).2.1 (densFor q).2.2.1
        (densFor q).2.2.2.1 (densFor q).2.2.2.2.1 (densFor q).2.2.2.2.2 (Vs, Vts, Vtd, VtdSat)).2.2.2) :=
    stepLayer_symm q (densFor q).1 (densFor q).2.1 (densFor q).2.2.1
      (densFor q).2.2.2.1 (densFor q).2.2.2.2.1 (densFor q).2.2.2.2.2 (Vs, Vts, Vtd, VtdSat)
  have hcl1 := vfun11_clamped Vs
  have hcl2_ts := mfun8_clamped Vts
  have hcl2_td := mfun8_clamped Vtd
  have hcl2_tds := mfun8_clamped VtdSat
  have hnn1 := vfun11_nonneg Vs
  have hnn2_ts := mfun8_nonneg Vts
  have hnn2_td := mfun8_nonneg Vtd
  have hnn2_tds := mfun8_nonneg VtdSat
  have hsk_ts : Skew2Upto q (mfun8 Vts) := hm2_ts.skew2Upto
  have h_oneATs : ∀ {A1 A2 : Finset (Fin q)}, 1 ≤ A1.card → A1.card ≤ 7 → 8 ≤ A2.card →
      ∀ g {dist : Fin q → Fin 4 → ℚ}, ValidTs q A1 A2 g dist →
      EPV dig q (r + 1) g g A1 A2 dist ≤
        (32 * (Fintype.card C : ℚ)) ^ (q + 2) * K *
          mfun8 (stepLayer q (densFor q).1 (densFor q).2.1 (densFor q).2.2.1
            (densFor q).2.2.2.1 (densFor q).2.2.2.2.1 (densFor q).2.2.2.2.2 (Vs, Vts, Vtd, VtdSat)).2.1
            A1.card 8 := by
    intro A1 A2 hn1 h71 hn2 g dist hV
    have hsumq : A1.card + A2.card ≤ q := by
      rw [← Finset.card_union_of_disjoint hV.1]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)
    have hq8 : A1.card + 8 ≤ q := by omega
    have hge := stepLayer_vts_b8_ge q tkShapeD180 hSt hn1 h71 hq8 (hSc.2.2.2.2.2.1 A1.card hn1 h71 hq8)
    have hepv : EPV dig q (r + 1) g g A1 A2 dist ≤
        (32 * (Fintype.card C : ℚ)) ^ (q + 2) * K / (128 * 32 ^ A1.card * scB96 * 32 ^ (q - A1.card)) *
          fOneATs (q - A1.card) A1.card (vfun11 Vs) (mfun8 Vts) (mfun8 VtdSat) := by
      rcases hSmallOrMono with ⟨_, hq10, _, _, h10⟩ | ⟨_, _, hm2_tds⟩
      · exact epv_oneATs_le_q9_10 dig (by omega : q = 9 ∨ q = 10) hTK hK hnn1 hcl1 hm1
          hnn2_ts hcl2_ts hm2_ts hnn2_tds hcl2_tds h10 hNextS hNextTs hNextTdSat hn1 h71 hn2 g hV
      · exact epv_oneATs_le dig hTK hK hnn1 hcl1 hm1 hnn2_ts hcl2_ts hm2_ts hnn2_tds hcl2_tds hm2_tds
          hNextS hNextTs hNextTdSat hn1 h71 g hV
    refine hepv.trans ?_
    rw [div_mul_eq_mul_div, ← mul_div_assoc']
    exact mul_le_mul_of_nonneg_left hge hK'
  have h_oneATd : ∀ {A1 A2 : Finset (Fin q)}, 1 ≤ A1.card → A1.card ≤ 7 → 8 ≤ A2.card →
      ∀ {g1 g2} {dist : Fin q → Fin 4 → ℚ}, ValidTdSat q A1 A2 g1 g2 dist →
      EPV dig q (r + 1) g1 g2 A1 A2 dist ≤
        (32 * (Fintype.card C : ℚ)) ^ (q + 2) * K /
          (4 * 32 ^ A1.card * scB96 * 32 ^ (q - A1.card)) *
          fOneATd (q - A1.card) A1.card (mfun8 Vts) (mfun8 VtdSat) := by
    intro A1 A2 hn1 h71 hn2 g1 g2 dist hV
    rcases hSmallOrMono with ⟨_, _, _, hw1d, _⟩ | ⟨_, _, hm2_tds⟩
    · have hsumq : A1.card + A2.card ≤ q := by
        rw [← Finset.card_union_of_disjoint hV.2.1]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)
      exact epv_oneATd_le_of_worst30 dig hTK hK hnn2_ts hcl2_ts hnn2_tds hcl2_tds hNextTs hNextTdSat
        hn1 h71 (hw1d A1.card hn1 h71 (by omega)) g1 g2 hV
    · exact epv_oneATd_le dig hTK hK hnn2_ts hcl2_ts hm2_ts hnn2_tds hcl2_tds hm2_tds
        hNextTs hNextTdSat hn1 h71 g1 g2 hV
  have h_satSame_88 : ∀ {A1 A2 : Finset (Fin q)}, 8 ≤ A1.card → 8 ≤ A2.card →
      ∀ g {dist : Fin q → Fin 4 → ℚ}, Disjoint A1 A2 → DistValid dist →
      EPV dig q (r + 1) g g A1 A2 dist ≤
        (32 * (Fintype.card C : ℚ)) ^ (q + 2) * K / (32 * 32 ^ q) *
          fSatSame q (vfun11 Vs) (mfun8 Vts) (mfun8 VtdSat) := by
    intro A1 A2 hn1 hn2 g dist hdisj hd
    have h16 : 16 ≤ q := by
      have hle := (Finset.card_union_of_disjoint hdisj).symm.le.trans
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin q))
      omega
    rcases hSmallOrMono with ⟨_, hq10, _⟩ | ⟨_, _, hm2_tds⟩
    · omega
    · exact epv_satSame_le dig hK hnn1 hcl1 hm1 hnn2_ts hcl2_ts hm2_ts hnn2_tds hcl2_tds hm2_tds
        hNextS hNextTs hNextTdSat A1 A2 g hd
  have h_satDiff_88 : ∀ {A1 A2 : Finset (Fin q)}, 8 ≤ A1.card → 8 ≤ A2.card →
      ∀ {g1 g2} {dist : Fin q → Fin 4 → ℚ}, g1 ≠ g2 → Disjoint A1 A2 → DistValid dist →
      EPV dig q (r + 1) g1 g2 A1 A2 dist ≤
        (32 * (Fintype.card C : ℚ)) ^ (q + 2) * K / (4 * 32 ^ q) *
          fSatDiff q (mfun8 Vts) (mfun8 VtdSat) := by
    intro A1 A2 hn1 hn2 g1 g2 dist hg hdisj hd
    have h16 : 16 ≤ q := by
      have hle := (Finset.card_union_of_disjoint hdisj).symm.le.trans
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin q))
      omega
    rcases hSmallOrMono with ⟨_, hq10, _⟩ | ⟨_, _, hm2_tds⟩
    · omega
    · exact epv_satDiff_le dig hK hnn2_ts hcl2_ts hm2_ts hnn2_tds hcl2_tds hm2_tds
        hNextTs hNextTdSat A1 A2 hg hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `NextLayerVs`
    intro g A dist hV
    by_cases h0 : A.card = 0
    · rw [Finset.card_eq_zero.mp h0, EPV_empty_left]
      exact mul_nonneg hK' (vfun11_nonneg _ _)
    · by_cases h10 : A.card ≤ 10
      · have hnq : A.card ≤ q := (Finset.card_le_univ A).trans_eq (Fintype.card_fin q)
        have hmin : min A.card 11 = A.card := Nat.min_eq_left (by omega)
        rw [hmin]
        have hepv := epv_same_le dig hTK hK hnn1 hcl1 hm1 hnn2_ts hcl2_ts hsk_ts hnn2_td hcl2_td hsk_td
          hNextS hNextTs hNextTd (Nat.pos_of_ne_zero h0) h10 g hV
        have hge := stepLayer_vs_mid_ge q tkShapeD180 hSt (Nat.pos_of_ne_zero h0) h10 hnq
          (hSc.1 A.card (Nat.pos_of_ne_zero h0) h10 hnq)
        refine hepv.trans ?_
        rw [div_mul_eq_mul_div, ← mul_div_assoc']
        exact mul_le_mul_of_nonneg_left hge hK'
      · have h11 : 11 ≤ A.card := by omega
        have h11q : 11 ≤ q := h11.trans ((Finset.card_le_univ A).trans_eq (Fintype.card_fin q))
        have hmin : min A.card 11 = 11 := Nat.min_eq_right h11
        rw [hmin]
        rcases hSmallOrMono with ⟨_, hq10, _⟩ | ⟨_, _, hm2_tds⟩
        · omega
        · have hepv := epv_satSame_le dig hK hnn1 hcl1 hm1 hnn2_ts hcl2_ts hm2_ts hnn2_tds hcl2_tds hm2_tds
            hNextS hNextTs hNextTdSat A A g hV.1
          have hge := stepLayer_vs_sat_ge q hSt h11q (hSc.2.1 h11q)
          refine hepv.trans ?_
          rw [div_mul_eq_mul_div, ← mul_div_assoc']
          exact mul_le_mul_of_nonneg_left hge hK'
  · -- `NextLayerVts`
    intro g A1 A2 dist hV
    have hsumq : A1.card + A2.card ≤ q := by
      rw [← Finset.card_union_of_disjoint hV.1]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)
    by_cases h01 : A1.card = 0
    · rw [Finset.card_eq_zero.mp h01, EPV_empty_left]
      exact mul_nonneg hK' (mfun8_nonneg _ _ _)
    by_cases h02 : A2.card = 0
    · rw [Finset.card_eq_zero.mp h02, EPV_empty_right]
      exact mul_nonneg hK' (mfun8_nonneg _ _ _)
    by_cases h71 : A1.card ≤ 7 <;> by_cases h72 : A2.card ≤ 7
    · rw [Nat.min_eq_left (by omega : A1.card ≤ 8), Nat.min_eq_left (by omega : A2.card ≤ 8)]
      have hepv := epv_twoTs_le dig hTK hK hnn1 hcl1 hm1 hnn2_ts hcl2_ts hsk_ts hSym.1
        hnn2_td hcl2_td hsk_td hSym.2.1 hNextS hNextTs hNextTd
        (Nat.pos_of_ne_zero h01) h71 (Nat.pos_of_ne_zero h02) h72 g hV
      refine hepv.trans ?_
      rw [div_mul_eq_mul_div, ← mul_div_assoc']
      refine mul_le_mul_of_nonneg_left ?_ hK'
      by_cases h12 : A1.card ≤ A2.card
      · exact stepLayer_vts_tri_ge q tkShapeD180 hSt (Nat.pos_of_ne_zero h01) h12 h72 hsumq
          (hSc.2.2.1 A1.card A2.card (Nat.pos_of_ne_zero h01) h12 h72 hsumq)
      · have hlt : A2.card < A1.card := Nat.lt_of_not_le h12
        rw [add_comm A1.card A2.card, ← fTwoTs_symm_of_lt hlt hSym.1 hSym.2.1,
          hSym'.1 A1.card A2.card]
        exact stepLayer_vts_tri_ge q tkShapeD180 hSt (Nat.pos_of_ne_zero h02) hlt.le h71 (by omega)
          (hSc.2.2.1 A2.card A1.card (Nat.pos_of_ne_zero h02) hlt.le h71 (by omega))
    · rw [Nat.min_eq_left (by omega : A1.card ≤ 8), Nat.min_eq_right (by omega : 8 ≤ A2.card)]
      exact h_oneATs (Nat.pos_of_ne_zero h01) h71 (by omega) g hV
    · rw [Nat.min_eq_right (by omega : 8 ≤ A1.card), Nat.min_eq_left (by omega : A2.card ≤ 8),
        EPV_symm, hSym'.1 8 A2.card]
      exact h_oneATs (Nat.pos_of_ne_zero h02) h72 (by omega) g hV.symm
    · rw [Nat.min_eq_right (by omega : 8 ≤ A1.card), Nat.min_eq_right (by omega : 8 ≤ A2.card)]
      have h16 : 16 ≤ q := by omega
      have hepv := h_satSame_88 (by omega) (by omega) g hV.1 hV.2.1
      have hge := stepLayer_vts_88_ge q hSt h16 (hSc.2.1 (by omega))
      refine hepv.trans ?_
      rw [div_mul_eq_mul_div, ← mul_div_assoc']
      exact mul_le_mul_of_nonneg_left hge hK'
  · -- `NextLayerVtd`
    intro g1 g2 A1 A2 dist hV
    have hsumq : A1.card + A2.card ≤ q := by
      rw [← Finset.card_union_of_disjoint hV.2.1]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)
    have hVSat : ValidTdSat q A1 A2 g1 g2 dist := ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1⟩
    by_cases h01 : A1.card = 0
    · rw [Finset.card_eq_zero.mp h01, EPV_empty_left]
      exact mul_nonneg hK' (mfun8_nonneg _ _ _)
    by_cases h02 : A2.card = 0
    · rw [Finset.card_eq_zero.mp h02, EPV_empty_right]
      exact mul_nonneg hK' (mfun8_nonneg _ _ _)
    by_cases h71 : A1.card ≤ 7 <;> by_cases h72 : A2.card ≤ 7
    · rw [Nat.min_eq_left (by omega : A1.card ≤ 8), Nat.min_eq_left (by omega : A2.card ≤ 8)]
      have hepv : EPV dig q (r + 1) g1 g2 A1 A2 dist ≤
          (32 * (Fintype.card C : ℚ)) ^ (q + 2) * K /
            (4 * 32 ^ (A1.card + A2.card) * scB96 ^ 2 *
              (32 ^ min (q - (A1.card + A2.card)) 12 *
                124 ^ (q - (A1.card + A2.card) - min (q - (A1.card + A2.card)) 12))) *
            fTwoTd (q - (A1.card + A2.card)) A1.card A2.card (mfun8 Vts) (mfun8 Vtd) := by
        rcases hSmallOrMono with ⟨_, hq10, hw2, _, _⟩ | ⟨_, hm2_td, _⟩
        · exact epv_twoTd_le_of_worst30 dig hTK hK hnn2_ts hcl2_ts hSym.1 hnn2_td hcl2_td hSym.2.1
            hNextTs hNextTd (Nat.pos_of_ne_zero h01) h71 (Nat.pos_of_ne_zero h02) h72
            (by omega) (hw2 A1.card A2.card (Nat.pos_of_ne_zero h01) h71 (Nat.pos_of_ne_zero h02) h72 hsumq)
            g1 g2 hV
        · exact epv_twoTd_le dig hTK hK hnn2_ts hcl2_ts hm2_ts hSym.1 hnn2_td hcl2_td hm2_td hSym.2.1
            hNextTs hNextTd (Nat.pos_of_ne_zero h01) h71 (Nat.pos_of_ne_zero h02) h72 g1 g2 hV
      refine hepv.trans ?_
      rw [div_mul_eq_mul_div, ← mul_div_assoc']
      refine mul_le_mul_of_nonneg_left ?_ hK'
      by_cases h12 : A1.card ≤ A2.card
      · exact stepLayer_vtd_tri_ge q tkShapeD180 hSt (Nat.pos_of_ne_zero h01) h12 h72 hsumq
          (hSc.2.2.2.1 A1.card A2.card (Nat.pos_of_ne_zero h01) h12 h72 hsumq)
      · have hlt : A2.card < A1.card := Nat.lt_of_not_le h12
        rw [add_comm A1.card A2.card, ← fTwoTd_symm_of_lt hlt hSym.1 hSym.2.1,
          hSym'.2.1 A1.card A2.card]
        exact stepLayer_vtd_tri_ge q tkShapeD180 hSt (Nat.pos_of_ne_zero h02) hlt.le h71 (by omega)
          (hSc.2.2.2.1 A2.card A1.card (Nat.pos_of_ne_zero h02) hlt.le h71 (by omega))
    · rw [Nat.min_eq_left (by omega : A1.card ≤ 8), Nat.min_eq_right (by omega : 8 ≤ A2.card)]
      have hq8 : A1.card + 8 ≤ q := by omega
      have hepv := h_oneATd (Nat.pos_of_ne_zero h01) h71 (by omega) hVSat
      have hge := stepLayer_vtd_b8_ge q tkShapeD180 hSt (Nat.pos_of_ne_zero h01) h71 hq8
        (hSc.2.2.2.2.2.2.1 A1.card (Nat.pos_of_ne_zero h01) h71 hq8)
      refine hepv.trans ?_
      rw [div_mul_eq_mul_div, ← mul_div_assoc']
      exact mul_le_mul_of_nonneg_left hge hK'
    · rw [Nat.min_eq_right (by omega : 8 ≤ A1.card), Nat.min_eq_left (by omega : A2.card ≤ 8),
        EPV_symm, hSym'.2.1 8 A2.card]
      have hq8 : A2.card + 8 ≤ q := by omega
      have hepv := h_oneATd (Nat.pos_of_ne_zero h02) h72 (by omega) hVSat.symm
      have hge := stepLayer_vtd_b8_ge q tkShapeD180 hSt (Nat.pos_of_ne_zero h02) h72 hq8
        (hSc.2.2.2.2.2.2.1 A2.card (Nat.pos_of_ne_zero h02) h72 hq8)
      refine hepv.trans ?_
      rw [div_mul_eq_mul_div, ← mul_div_assoc']
      exact mul_le_mul_of_nonneg_left hge hK'
    · rw [Nat.min_eq_right (by omega : 8 ≤ A1.card), Nat.min_eq_right (by omega : 8 ≤ A2.card)]
      have h16 : 16 ≤ q := by omega
      have hepv := h_satDiff_88 (by omega) (by omega) hV.1 hV.2.1 hV.2.2.1
      have hge := stepLayer_vtd_88_ge q hSt h16 (hSc.2.2.2.2.2.2.2 h16)
      refine hepv.trans ?_
      rw [div_mul_eq_mul_div, ← mul_div_assoc']
      exact mul_le_mul_of_nonneg_left hge hK'
  · -- `NextLayerVtdSat`
    intro g1 g2 A1 A2 dist hV
    have hsumq : A1.card + A2.card ≤ q := by
      rw [← Finset.card_union_of_disjoint hV.2.1]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)
    by_cases h01 : A1.card = 0
    · rw [Finset.card_eq_zero.mp h01, EPV_empty_left]
      exact mul_nonneg hK' (mfun8_nonneg _ _ _)
    by_cases h02 : A2.card = 0
    · rw [Finset.card_eq_zero.mp h02, EPV_empty_right]
      exact mul_nonneg hK' (mfun8_nonneg _ _ _)
    by_cases h71 : A1.card ≤ 7 <;> by_cases h72 : A2.card ≤ 7
    · rw [Nat.min_eq_left (by omega : A1.card ≤ 8), Nat.min_eq_left (by omega : A2.card ≤ 8)]
      have hepv : EPV dig q (r + 1) g1 g2 A1 A2 dist ≤
          (32 * (Fintype.card C : ℚ)) ^ (q + 2) * K /
            (4 * 32 ^ (A1.card + A2.card) * scB96 ^ 2 * 32 ^ (q - (A1.card + A2.card))) *
            fTwoTdSat (q - (A1.card + A2.card)) A1.card A2.card (mfun8 Vts) (mfun8 Vtd) := by
        rcases hSmallOrMono with ⟨_, _, hw2, _, _⟩ | ⟨_, hm2_td, _⟩
        · exact epv_twoTdSat_le_of_worst30 dig hTK hK hnn2_ts hcl2_ts hSym.1 hnn2_td hcl2_td hSym.2.1
            hNextTs hNextTd (Nat.pos_of_ne_zero h01) h71 (Nat.pos_of_ne_zero h02) h72
            (hw2 A1.card A2.card (Nat.pos_of_ne_zero h01) h71 (Nat.pos_of_ne_zero h02) h72 hsumq)
            g1 g2 hV
        · exact epv_twoTdSat_le dig hTK hK hnn2_ts hcl2_ts hm2_ts hSym.1 hnn2_td hcl2_td hm2_td hSym.2.1
            hNextTs hNextTd (Nat.pos_of_ne_zero h01) h71 (Nat.pos_of_ne_zero h02) h72 g1 g2 hV
      refine hepv.trans ?_
      rw [div_mul_eq_mul_div, ← mul_div_assoc']
      refine mul_le_mul_of_nonneg_left ?_ hK'
      by_cases h12 : A1.card ≤ A2.card
      · exact stepLayer_vtdSat_tri_ge q tkShapeD180 hSt (Nat.pos_of_ne_zero h01) h12 h72 hsumq
          (hSc.2.2.2.2.1 A1.card A2.card (Nat.pos_of_ne_zero h01) h12 h72 hsumq)
      · have hlt : A2.card < A1.card := Nat.lt_of_not_le h12
        rw [add_comm A1.card A2.card, ← fTwoTdSat_symm_of_lt hlt hSym.1 hSym.2.1,
          hSym'.2.2 A1.card A2.card]
        exact stepLayer_vtdSat_tri_ge q tkShapeD180 hSt (Nat.pos_of_ne_zero h02) hlt.le h71 (by omega)
          (hSc.2.2.2.2.1 A2.card A1.card (Nat.pos_of_ne_zero h02) hlt.le h71 (by omega))
    · rw [Nat.min_eq_left (by omega : A1.card ≤ 8), Nat.min_eq_right (by omega : 8 ≤ A2.card)]
      have hq8 : A1.card + 8 ≤ q := by omega
      have hepv := h_oneATd (Nat.pos_of_ne_zero h01) h71 (by omega) hV
      have hge := stepLayer_vtdSat_b8_ge q tkShapeD180 hSt (Nat.pos_of_ne_zero h01) h71 hq8
        (hSc.2.2.2.2.2.2.1 A1.card (Nat.pos_of_ne_zero h01) h71 hq8)
      refine hepv.trans ?_
      rw [div_mul_eq_mul_div, ← mul_div_assoc']
      exact mul_le_mul_of_nonneg_left hge hK'
    · rw [Nat.min_eq_right (by omega : 8 ≤ A1.card), Nat.min_eq_left (by omega : A2.card ≤ 8),
        EPV_symm, hSym'.2.2 8 A2.card]
      have hq8 : A2.card + 8 ≤ q := by omega
      have hepv := h_oneATd (Nat.pos_of_ne_zero h02) h72 (by omega) hV.symm
      have hge := stepLayer_vtdSat_b8_ge q tkShapeD180 hSt (Nat.pos_of_ne_zero h02) h72 hq8
        (hSc.2.2.2.2.2.2.1 A2.card (Nat.pos_of_ne_zero h02) h72 hq8)
      refine hepv.trans ?_
      rw [div_mul_eq_mul_div, ← mul_div_assoc']
      exact mul_le_mul_of_nonneg_left hge hK'
    · rw [Nat.min_eq_right (by omega : 8 ≤ A1.card), Nat.min_eq_right (by omega : 8 ≤ A2.card)]
      have h16 : 16 ≤ q := by omega
      have hepv := h_satDiff_88 (by omega) (by omega) hV.1 hV.2.1 hV.2.2.1
      have hge := stepLayer_vtdSat_88_ge q hSt h16 (hSc.2.2.2.2.2.2.2 h16)
      refine hepv.trans ?_
      rw [div_mul_eq_mul_div, ← mul_div_assoc']
      exact mul_le_mul_of_nonneg_left hge hK'

private theorem init_nextLayer {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ) (q : ℕ) :
    let K0 : ℚ := 1 / (SCALE_DP : ℚ)
    NextLayerVs dig q 0 K0 (vfun11 initSt.1) ∧
    NextLayerVts dig q 0 K0 (mfun8 initSt.2.1) ∧
    NextLayerVtd dig q 0 K0 (mfun8 initSt.2.2.1) ∧
    NextLayerVtdSat dig q 0 K0 (mfun8 initSt.2.2.2) := by
  have hS0 : (SCALE_DP : ℚ) ≠ 0 := by unfold SCALE_DP; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g A dist hV
    rw [EPV_zero dig q g g A A hV.1, initSt_vfun11, one_div, inv_mul_cancel₀ hS0]
  · intro g A1 A2 dist hV
    rw [EPV_zero dig q g g A1 A2 hV.2.1, initSt_mfun8_ts, one_div, inv_mul_cancel₀ hS0]
  · intro g1 g2 A1 A2 dist hV
    rw [EPV_zero dig q g1 g2 A1 A2 hV.2.2.1, initSt_mfun8_td, one_div, inv_mul_cancel₀ hS0]
  · intro g1 g2 A1 A2 dist hV
    rw [EPV_zero dig q g1 g2 A1 A2 hV.2.2.1, initSt_mfun8_tdSat, one_div, inv_mul_cancel₀ hS0]

private theorem inv38_iter {q : ℕ} (hq : 38 ≤ q) :
    ∀ r, StateInv38 ((stepDP q)^[r] initSt)
  | 0 => initSt_inv38
  | r + 1 => by
      rw [Function.iterate_succ_apply']
      exact stepDP_inv38 hq (inv38_iter hq r)

private theorem dp_nextLayer_all {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    (hTK : TKSound dig) (q : ℕ) :
    ∀ r ≤ 9,
      let K := (32 * (Fintype.card C : ℚ)) ^ (r * (q + 2)) * (1 / (SCALE_DP : ℚ))
      let st := (stepDP q)^[r] initSt
      NextLayerVs dig q r K (vfun11 st.1) ∧
      NextLayerVts dig q r K (mfun8 st.2.1) ∧
      NextLayerVtd dig q r K (mfun8 st.2.2.1) ∧
      NextLayerVtdSat dig q r K (mfun8 st.2.2.2)
  | 0, _ => by
      dsimp only
      simpa using init_nextLayer dig q
  | r + 1, hr => by
      dsimp only
      have ih := dp_nextLayer_all dig hTK q r (by omega)
      dsimp only at ih
      set st := (stepDP q)^[r] initSt
      set K := (32 * (Fintype.card C : ℚ)) ^ (r * (q + 2)) * (1 / (SCALE_DP : ℚ))
      have hK : 0 ≤ K := by dsimp only [K]; unfold SCALE_DP; positivity
      have hK_eq : (32 * (Fintype.card C : ℚ)) ^ ((r + 1) * (q + 2)) * (1 / (SCALE_DP : ℚ)) =
          (32 * (Fintype.card C : ℚ)) ^ (q + 2) * K := by
        dsimp only [K]
        rw [Nat.succ_mul, pow_add]
        ring
      have hSt := state_step_shape q r
      have hSym := state_step_symm q r
      rw [Function.iterate_succ_apply', hK_eq]
      by_cases hq37 : q ≤ 37
      · have hchk := checkQ_step_ok (checkQ_le37 hq37) (m := r) (by omega)
        rcases hchk with ⟨hSc_chk, hSt_chk⟩
        have hSc :
            (∀ n, 1 ≤ n → n ≤ 10 → n ≤ q →
              fSame (q - n) n (vfun11 st.1) (mfun8 st.2.1) (mfun8 st.2.2.1) /
                (128 * 32 ^ n * scB96 * 128 ^ (q - n)) ≤ (SCALE_DP : ℚ)) ∧
            (11 ≤ q →
              fSatSame q (vfun11 st.1) (mfun8 st.2.1) (mfun8 st.2.2.2) / (32 * 32 ^ q) ≤ (SCALE_DP : ℚ)) ∧
            (∀ n1 n2, 1 ≤ n1 → n1 ≤ n2 → n2 ≤ 7 → n1 + n2 ≤ q →
              fTwoTs (q - (n1 + n2)) n1 n2 (vfun11 st.1) (mfun8 st.2.1) (mfun8 st.2.2.1) /
                (128 * 32 ^ (n1 + n2) * scB96 ^ 2 * 128 ^ (q - (n1 + n2))) ≤ (SCALE_DP : ℚ)) ∧
            (∀ n1 n2, 1 ≤ n1 → n1 ≤ n2 → n2 ≤ 7 → n1 + n2 ≤ q →
              fTwoTd (q - (n1 + n2)) n1 n2 (mfun8 st.2.1) (mfun8 st.2.2.1) /
                (4 * 32 ^ (n1 + n2) * scB96 ^ 2 *
                  (32 ^ min (q - (n1 + n2)) 12 * 124 ^ (q - (n1 + n2) - min (q - (n1 + n2)) 12))) ≤ (SCALE_DP : ℚ)) ∧
            (∀ n1 n2, 1 ≤ n1 → n1 ≤ n2 → n2 ≤ 7 → n1 + n2 ≤ q →
              fTwoTdSat (q - (n1 + n2)) n1 n2 (mfun8 st.2.1) (mfun8 st.2.2.1) /
                (4 * 32 ^ (n1 + n2) * scB96 ^ 2 * 32 ^ (q - (n1 + n2))) ≤ (SCALE_DP : ℚ)) ∧
            (∀ n1, 1 ≤ n1 → n1 ≤ 7 → n1 + 8 ≤ q →
              fOneATs (q - n1) n1 (vfun11 st.1) (mfun8 st.2.1) (mfun8 st.2.2.2) /
                (128 * 32 ^ n1 * scB96 * 32 ^ (q - n1)) ≤ (SCALE_DP : ℚ)) ∧
            (∀ n1, 1 ≤ n1 → n1 ≤ 7 → n1 + 8 ≤ q →
              fOneATd (q - n1) n1 (mfun8 st.2.1) (mfun8 st.2.2.2) /
                (4 * 32 ^ n1 * scB96 * 32 ^ (q - n1)) ≤ (SCALE_DP : ℚ)) ∧
            (16 ≤ q →
              fSatDiff q (mfun8 st.2.1) (mfun8 st.2.2.2) / (4 * 32 ^ q) ≤ (SCALE_DP : ℚ)) :=
          ⟨fun n hn1 hn10 hnq => fSame_le_scale_of_chk tkShapeD180 hSt hSc_chk hn1 hn10 hnq,
           fun h11 => fSatSame_le_scale_of_chk hSt hSc_chk h11,
           fun n1 n2 h1 h12 h2 hnq => fTwoTs_le_scale_of_chk tkShapeD180 hSt hSc_chk h1 h12 h2 hnq,
           fun n1 n2 h1 h12 h2 hnq => fTwoTd_le_scale_of_chk tkShapeD180 hSt hSc_chk h1 h12 h2 hnq,
           fun n1 n2 h1 h12 h2 hnq => fTwoTdSat_le_scale_of_chk tkShapeD180 hSt hSc_chk h1 h12 h2 hnq,
           fun n1 h1 h7 hq8 => fOneATs_le_scale_of_chk tkShapeD180 hSt hSc_chk h1 h7 hq8,
           fun n1 h1 h7 hq8 => fOneATd_le_scale_of_chk tkShapeD180 hSt hSc_chk h1 h7 hq8,
           fun h16 => fSatDiff_le_scale_of_chk hSt hSc_chk h16⟩
        unfold chkState at hSt_chk
        simp only [Bool.and_eq_true] at hSt_chk
        obtain ⟨⟨⟨⟨hm1_c, hm2_c⟩, hsk_ts_c⟩, hsk_td_c⟩, hExtra⟩ := hSt_chk
        have hm1 := mono1Upto_of_chkM1 hm1_c
        have hm2_ts := mono2Upto_of_chkM2 hSym.1 hm2_c
        have hsk_td := skew2Upto_of_chkSkew2 hsk_td_c
        simp only [decide_eq_true_eq] at hExtra
        by_cases hsmall : 5 ≤ q ∧ q ≤ 10
        · rw [if_pos hsmall] at hExtra
          simp only [Bool.and_eq_true] at hExtra
          obtain ⟨⟨⟨hwTd, hwTds⟩, hw1d⟩, hw10⟩ := hExtra
          refine dp_step_nextLayer dig hTK q r K hK st hSt hSym hSc hm1 hm2_ts hsk_td
            (Or.inl ⟨hsmall.1, hsmall.2,
              fun n1 n2 h1 h71 h2 h72 hnq =>
                worst30_of_chkWorst30Pair hSt.vtd_sq hSt.vts_sq hwTd h1 h71 h2 h72 hnq,
              fun n1 h1 h7 hq8 =>
                oneATdW30_of_chk hSt.vts_sq hSt.vtdSat_sq hw1d h1 h7 hq8,
              fun hq10 => by
                subst hq10
                exact oneATs10_of_chk hSt.vtdSat_sq (by simpa using hw10)⟩)
            ih.1 ih.2.1 ih.2.2.1 ih.2.2.2
        · have hor : q ≤ 4 ∨ 11 ≤ q := by omega
          rw [if_neg hsmall] at hExtra
          simp only [Bool.and_eq_true] at hExtra
          refine dp_step_nextLayer dig hTK q r K hK st hSt hSym hSc hm1 hm2_ts hsk_td
            (Or.inr ⟨hor, mono2Upto_of_chkM2 hSym.2.1 hExtra.1,
              mono2Upto_of_chkM2 hSym.2.2 hExtra.2⟩)
            ih.1 ih.2.1 ih.2.2.1 ih.2.2.2
      · have hq38 : 38 ≤ q := by omega
        have hInv := inv38_iter hq38 r
        change StateInv38 st at hInv
        have hSc :
            (∀ n, 1 ≤ n → n ≤ 10 → n ≤ q →
              fSame (q - n) n (vfun11 st.1) (mfun8 st.2.1) (mfun8 st.2.2.1) /
                (128 * 32 ^ n * scB96 * 128 ^ (q - n)) ≤ (SCALE_DP : ℚ)) ∧
            (11 ≤ q →
              fSatSame q (vfun11 st.1) (mfun8 st.2.1) (mfun8 st.2.2.2) / (32 * 32 ^ q) ≤ (SCALE_DP : ℚ)) ∧
            (∀ n1 n2, 1 ≤ n1 → n1 ≤ n2 → n2 ≤ 7 → n1 + n2 ≤ q →
              fTwoTs (q - (n1 + n2)) n1 n2 (vfun11 st.1) (mfun8 st.2.1) (mfun8 st.2.2.1) /
                (128 * 32 ^ (n1 + n2) * scB96 ^ 2 * 128 ^ (q - (n1 + n2))) ≤ (SCALE_DP : ℚ)) ∧
            (∀ n1 n2, 1 ≤ n1 → n1 ≤ n2 → n2 ≤ 7 → n1 + n2 ≤ q →
              fTwoTd (q - (n1 + n2)) n1 n2 (mfun8 st.2.1) (mfun8 st.2.2.1) /
                (4 * 32 ^ (n1 + n2) * scB96 ^ 2 *
                  (32 ^ min (q - (n1 + n2)) 12 * 124 ^ (q - (n1 + n2) - min (q - (n1 + n2)) 12))) ≤ (SCALE_DP : ℚ)) ∧
            (∀ n1 n2, 1 ≤ n1 → n1 ≤ n2 → n2 ≤ 7 → n1 + n2 ≤ q →
              fTwoTdSat (q - (n1 + n2)) n1 n2 (mfun8 st.2.1) (mfun8 st.2.2.1) /
                (4 * 32 ^ (n1 + n2) * scB96 ^ 2 * 32 ^ (q - (n1 + n2))) ≤ (SCALE_DP : ℚ)) ∧
            (∀ n1, 1 ≤ n1 → n1 ≤ 7 → n1 + 8 ≤ q →
              fOneATs (q - n1) n1 (vfun11 st.1) (mfun8 st.2.1) (mfun8 st.2.2.2) /
                (128 * 32 ^ n1 * scB96 * 32 ^ (q - n1)) ≤ (SCALE_DP : ℚ)) ∧
            (∀ n1, 1 ≤ n1 → n1 ≤ 7 → n1 + 8 ≤ q →
              fOneATd (q - n1) n1 (mfun8 st.2.1) (mfun8 st.2.2.2) /
                (4 * 32 ^ n1 * scB96 * 32 ^ (q - n1)) ≤ (SCALE_DP : ℚ)) ∧
            (16 ≤ q →
              fSatDiff q (mfun8 st.2.1) (mfun8 st.2.2.2) / (4 * 32 ^ q) ≤ (SCALE_DP : ℚ)) :=
          ⟨fun n hn1 hn10 _ => fSame_le_scale tkShapeD180 hn1 hn10
              hInv.le_scale.1 hInv.le_scale.2.1 hInv.le_scale.2.2.1,
           fun _ => fSatSame_le_scale
              hInv.le_scale.1 hInv.le_scale.2.1 hInv.le_scale.2.2.2,
           fun n1 n2 h1 h12 h2 _ => fTwoTs_le_scale tkShapeD180 h1 h12 h2
              hInv.le_scale.1 hInv.le_scale.2.1 hInv.le_scale.2.2.1,
           fun n1 n2 h1 h12 h2 _ => fTwoTd_le_scale tkShapeD180 h1 h12 h2
              hInv.le_scale.2.1 hInv.le_scale.2.2.1,
           fun n1 n2 h1 h12 h2 _ => fTwoTdSat_le_scale tkShapeD180 h1 h12 h2
              hInv.le_scale.2.1 hInv.le_scale.2.2.1,
           fun n1 h1 h7 _ => fOneATs_le_scale tkShapeD180 h1 h7
              hInv.le_scale.1 hInv.le_scale.2.1 hInv.le_scale.2.2.2,
           fun n1 h1 h7 _ => fOneATd_le_scale tkShapeD180 h1 h7
              hInv.le_scale.2.1 hInv.le_scale.2.2.2,
           fun _ => fSatDiff_le_scale
              hInv.le_scale.2.1 hInv.le_scale.2.2.2⟩
        refine dp_step_nextLayer dig hTK q r K hK st hSt hSym hSc
          (hInv.mono1.mono1Upto q) (hInv.mono_ts.mono2Upto q) (hInv.mono_td.mono2Upto q).skew2Upto
          (Or.inr ⟨Or.inr (by omega), hInv.mono_td.mono2Upto q, hInv.mono_tdSat.mono2Upto q⟩)
          ih.1 ih.2.1 ih.2.2.1 ih.2.2.2

/-- **Main PairDP Soundness Theorem**: for any kernel-sound `dig : C → Fin 6 → ℕ` and any `q : ℕ`,
the exact 9-layer Butterfly pair cover probability `exactPairCover dig 16 q` is bounded by
`pairNum q / pairDen q`. -/
theorem exactPairCover_le_dp {C : Type} [Fintype C] [DecidableEq C]
    (dig : C → Fin 6 → ℕ) (hTK : TKSound dig) (q : ℕ) :
    exactPairCover dig 16 q ≤ (pairNum q : ℝ) / (pairDen q : ℝ) := by
  let K0 : ℚ := 1 / (SCALE_DP : ℚ)
  have hK0 : 0 ≤ K0 := by dsimp only [K0]; unfold SCALE_DP; positivity
  have h9 := dp_nextLayer_all dig hTK q 9 le_rfl
  dsimp only at h9
  let stepFn : DPState → DPState :=
    stepLayer q (densFor q).1 (densFor q).2.1 (densFor q).2.2.1
      (densFor q).2.2.2.1 (densFor q).2.2.2.2.1 (densFor q).2.2.2.2.2
  have hstepFn : stepFn = stepDP q := rfl
  have h9_eq : (stepDP q)^[9] initSt = iter stepFn 3 (step3 q (step3 q initSt)) := by
    rw [← hstepFn, iter_eq_iterate]
    unfold step3
    simp only [iter_eq_iterate, stepFn]
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
  have hfin := finish3_ge q (step3 q (step3 q initSt))
  dsimp only at hfin
  rw [← h9_eq] at hfin
  have hcov := exactPairCover_le_top dig q hK0 (vfun11_clamped _) (mfun8_clamped _) (mfun8_clamped _)
    h9.1 h9.2.1 h9.2.2.1 (Nat.cast_nonneg _) hfin
  refine hcov.trans_eq ?_
  unfold pairNum pairDen K0
  push_cast
  ring

end Chain

end ShrincsGolfCandidate.RhoB2
