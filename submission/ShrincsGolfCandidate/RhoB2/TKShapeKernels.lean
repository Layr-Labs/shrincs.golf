import ShrincsGolfCandidate.RhoB2.PairLayerSpec

/-!
# RhoB2 · Concrete shapes and kernel identities for `tkD180_*` (verified by `decide`)
-/

namespace ShrincsGolfCandidate.RhoB2

open ShrincsGolfCandidate.Fable.T1.RhoKernelsD180

theorem tkShapeD180 : TKShape where
  S1_len := by decide
  S1_row := by decide
  S1a_len := by decide
  S1a_row := by decide
  S2_len := by decide
  S2_row := by decide
  SJts_len := by decide
  SJts_mat := by decide
  SJtd_len := by decide
  SJtd_mat := by decide
  M_tri_len := by decide
  M_tri_row := by decide
  M_tri_cell := by decide
  Xts_tri_len := by decide
  Xts_tri_row := by decide
  Xts_tri_cell := by decide
  Xtd_tri_len := by decide
  Xtd_tri_row := by decide
  Xtd_tri_cell := by decide
  P11_tri_len := by decide
  P11_tri_row := by decide
  P11_tri_cell := by decide
  XAs_len := by decide
  XAs_mat := by decide
  XAd_len := by decide
  XAd_mat := by decide

theorem kS1a_1_eq :
    ∀ n, n ≤ 7 → ∀ v, v ≤ 7 → kS1a_1 n v = 4 * kS1_1 n v := by
  intro n hn v hv
  unfold kS1a_1 kS1_1
  have hnat : (tkD180_S1a_1.getD n []).getD (v - 1) 0 =
      4 * (tkD180_S1_1.getD n []).getD (v - 1) 0 := by
    revert n v
    decide
  exact_mod_cast hnat

theorem kP11_tri_eq :
    ∀ n1, 1 ≤ n1 → n1 ≤ 7 → ∀ n2, n1 ≤ n2 → n2 ≤ 7 →
    ∀ p, 1 ≤ p → p ≤ n1 → ∀ r, 1 ≤ r → r ≤ n2 →
      kP11_tri n1 n2 p r = kS1_1 n1 p * kS1_1 n2 r := by
  intro n1 h1 h17 n2 h12 h27 p hp1 hpn1 r hr1 hrn2
  unfold kP11_tri kS1_1
  have hnat : (((tkD180_P11_tri.getD (n1 - 1) []).getD (n2 - n1) []).getD (p - 1) []).getD (r - 1) 0 =
      (tkD180_S1_1.getD n1 []).getD (p - 1) 0 * (tkD180_S1_1.getD n2 []).getD (r - 1) 0 := by
    revert n1 n2 p r
    decide
  exact_mod_cast hnat

/-! ### Kernel sum helpers and `≤ SCALE_DP` bounds -/

open scoped BigOperators
open Finset
open ShrincsGolfCandidate.Fable.T1.PairDP

private theorem foldl_add_init (f : ℕ → ℕ) :
    ∀ (l : List ℕ) (a : ℕ), l.foldl (fun x y => x + y) a = a + l.foldl (· + ·) 0
  | [], _ => by simp
  | x :: xs, a => by
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_init f xs (a + x), foldl_add_init f xs x]
      omega

def sum1 (l : List ℕ) : ℕ := l.foldl (· + ·) 0
def sum2 (m : List (List ℕ)) : ℕ := m.foldl (fun a r => a + sum1 r) 0

private theorem sum1_eq_sum_range : ∀ (l : List ℕ) (N : ℕ), l.length ≤ N →
    (sum1 l : ℚ) = ∑ i ∈ range N, (l.getD i 0 : ℚ)
  | [], N, _ => by simp [sum1]
  | x :: xs, 0, h => by simp at h
  | x :: xs, N + 1, h => by
      have hx : xs.length ≤ N := by simp at h; omega
      have ih := sum1_eq_sum_range xs N hx
      unfold sum1 at ih ⊢
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_init id xs x, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_add]
      rw [ih, add_comm]

private theorem sum1_eq_sum_Ico1 (l : List ℕ) (N : ℕ) (h : l.length ≤ N) :
    (sum1 l : ℚ) = ∑ v ∈ Ico 1 (N + 1), (l.getD (v - 1) 0 : ℚ) := by
  rw [sum1_eq_sum_range l N h, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  apply Finset.sum_congr rfl; intro i _; simp

private theorem foldl_sum1_init :
    ∀ (m : List (List ℕ)) (a : ℕ),
      m.foldl (fun acc r => acc + sum1 r) a = a + m.foldl (fun acc r => acc + sum1 r) 0
  | [], _ => by simp
  | r :: rs, a => by
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_sum1_init rs (a + sum1 r), foldl_sum1_init rs (sum1 r)]
      omega

private theorem sum2_eq_sum_range : ∀ (m : List (List ℕ)) (A B : ℕ),
    m.length ≤ A → (∀ i < m.length, (m.getD i []).length ≤ B) →
    (sum2 m : ℚ) = ∑ i ∈ range A, ∑ j ∈ range B, ((m.getD i []).getD j 0 : ℚ)
  | [], A, B, _, _ => by simp [sum2]
  | r :: rs, 0, B, hA, _ => by simp at hA
  | r :: rs, A + 1, B, hA, hB => by
      have hAlen : rs.length ≤ A := by simp at hA; omega
      have hr : r.length ≤ B := by simpa using hB 0 (by simp)
      have hrs : ∀ i < rs.length, (rs.getD i []).length ≤ B := fun i hi => by
        simpa using hB (i + 1) (by simp; omega)
      have ih := sum2_eq_sum_range rs A B hAlen hrs
      unfold sum2 at ih ⊢
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_sum1_init rs (sum1 r), Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_add]
      rw [ih, sum1_eq_sum_range r B hr, add_comm]

private theorem sum2_eq_sum_Ico1 (m : List (List ℕ)) (A B : ℕ)
    (hA : m.length ≤ A) (hB : ∀ i < m.length, (m.getD i []).length ≤ B) :
    (sum2 m : ℚ) = ∑ p ∈ Ico 1 (A + 1), ∑ r ∈ Ico 1 (B + 1), ((m.getD (p - 1) []).getD (r - 1) 0 : ℚ) := by
  rw [sum2_eq_sum_range m A B hA hB, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  apply Finset.sum_congr rfl; intro j _
  simp [add_comm]

private theorem sum2_eq_sum_Ico1_range (m : List (List ℕ)) (A B : ℕ)
    (hA : m.length ≤ A) (hB : ∀ i < m.length, (m.getD i []).length ≤ B) :
    (sum2 m : ℚ) = ∑ p ∈ Ico 1 (A + 1), ∑ r ∈ range B, ((m.getD (p - 1) []).getD r 0 : ℚ) := by
  rw [sum2_eq_sum_range m A B hA hB, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  apply Finset.sum_congr rfl; intro i _; simp [add_comm]

theorem tk_sums_ok :
    ((List.range' 1 10).all fun n =>
      sum1 (tkD180_S2_4.getD n []) + sum2 (tkD180_SJts.getD n []) + sum2 (tkD180_SJtd.getD n []) ≤ 128 * 32^n * B96) = true ∧
    ((List.range 7).all fun i =>
      let n1 := i + 1
      (List.range (7 - i)).all fun j =>
        let rem := 2 * n1 + j
        sum1 ((tkD180_M_tri.getD i []).getD j []) + sum2 ((tkD180_Xts_tri.getD i []).getD j []) +
          sum2 ((tkD180_Xtd_tri.getD i []).getD j []) ≤ 128 * 32^rem * B96sq) = true ∧
    ((List.range 7).all fun i =>
      let n1 := i + 1
      (List.range (7 - i)).all fun j =>
        let rem := 2 * n1 + j
        sum2 ((tkD180_P11_tri.getD i []).getD j []) ≤ 32^rem * B96sq) = true ∧
    ((List.range' 1 7).all fun n1 =>
      sum1 (tkD180_S1a_1.getD n1 []) + sum2 (tkD180_XAs.getD n1 []) + sum2 (tkD180_XAd.getD n1 []) ≤ 128 * 32^n1 * B96) = true ∧
    ((List.range' 1 7).all fun n1 =>
      sum1 (tkD180_S1_1.getD n1 []) ≤ 32^n1 * B96) = true := by decide +kernel

private theorem op1_iter_const (w K : ℚ) : ∀ m c, (op1 w)^[m] (fun _ => K) c = (w + 1) ^ m * K
  | 0, c => by simp
  | m + 1, c => by
      simp only [Function.iterate_succ_apply', op1, opA_def]
      rw [op1_iter_const w K m c, op1_iter_const w K m (c + 1), pow_succ]; ring

private theorem op2_iter_const (w K : ℚ) : ∀ m c1 c2, (op2 w)^[m] (fun _ _ => K) c1 c2 = (w + 2) ^ m * K
  | 0, c1, c2 => by simp
  | m + 1, c1, c2 => by
      simp only [Function.iterate_succ_apply', op2, opB_def]
      rw [op2_iter_const w K m c1 c2, op2_iter_const w K m (c1 + 1) c2, op2_iter_const w K m c1 (c2 + 1), pow_succ]
      ring

private theorem op1_iter_le_const (w K : ℚ) (hw : 0 ≤ w) {g : ℕ → ℚ} (hg : ∀ c, g c ≤ K) (m c : ℕ) :
    (op1 w)^[m] g c ≤ (w + 1) ^ m * K :=
  (opA_iter_pointwise_le hw (by norm_num) hg m c).trans_eq (op1_iter_const w K m c)

private theorem op2_iter_le_const (w K : ℚ) (hw : 0 ≤ w) {M : ℕ → ℕ → ℚ} (hM : ∀ c1 c2, M c1 c2 ≤ K)
    (m c1 c2 : ℕ) : (op2 w)^[m] M c1 c2 ≤ (w + 2) ^ m * K :=
  (opB_iter_pointwise_le hw (by norm_num) (by norm_num) hM m c1 c2).trans_eq (op2_iter_const w K m c1 c2)

theorem fSame_le_scale (hSh : TKShape) {m n : ℕ} (hn1 : 1 ≤ n) (hn10 : n ≤ 10)
    {gs : ℕ → ℚ} {gts gtd : ℕ → ℕ → ℚ}
    (hs : ∀ c, gs c ≤ (SCALE_DP : ℚ)) (hts : ∀ a b, gts a b ≤ (SCALE_DP : ℚ))
    (htd : ∀ a b, gtd a b ≤ (SCALE_DP : ℚ)) :
    fSame m n gs gts gtd / (128 * 32 ^ n * scB96 * 128 ^ m) ≤ (SCALE_DP : ℚ) := by
  have hmem : n ∈ List.range' 1 10 := List.mem_range'.2 ⟨n - 1, by omega, by omega⟩
  have hnat := of_decide_eq_true (List.all_eq_true.1 tk_sums_ok.1 n hmem)
  have hqnat : (sum1 (tkD180_S2_4.getD n []) : ℚ) + sum2 (tkD180_SJts.getD n []) +
      sum2 (tkD180_SJtd.getD n []) ≤ 128 * 32 ^ n * scB96 := by
    unfold scB96; exact_mod_cast hnat
  have h1 : sum1 (tkD180_S2_4.getD n []) = ∑ v ∈ Ico 1 12, kS2_4 n v := by
    unfold kS2_4; exact sum1_eq_sum_Ico1 _ 11 (by rw [hSh.S2_row n hn1 hn10]; omega)
  have hts_mat := hSh.SJts_mat n hn1 hn10
  have h2 : (sum2 (tkD180_SJts.getD n []) : ℚ) = ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kSJts n p r := by
    unfold kSJts
    refine sum2_eq_sum_Ico1 _ 8 8 (by rw [hts_mat.1]; split_ifs <;> omega) (fun i hi => ?_)
    rw [hts_mat.2 i (by rw [hts_mat.1] at hi; exact hi)]; split_ifs <;> omega
  have htd_mat := hSh.SJtd_mat n hn1 hn10
  have h3 : (sum2 (tkD180_SJtd.getD n []) : ℚ) = ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kSJtd n p r := by
    unfold kSJtd
    refine sum2_eq_sum_Ico1 _ 8 8 (by rw [htd_mat.1]; split_ifs <;> omega) (fun i hi => ?_)
    rw [htd_mat.2 i (by rw [htd_mat.1] at hi; exact hi)]; split_ifs <;> omega
  rw [h1, h2, h3] at hqnat
  have hs_ub := fun v => op1_iter_le_const 127 (SCALE_DP : ℚ) (by norm_num) hs m v
  have hts_ub := fun p r => op2_iter_le_const 126 (SCALE_DP : ℚ) (by norm_num) hts m p r
  have htd_ub := fun p r => op2_iter_le_const 126 (SCALE_DP : ℚ) (by norm_num) htd m p r
  have hsum : fSame m n gs gts gtd ≤
      ((∑ v ∈ Ico 1 12, kS2_4 n v) + ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kSJts n p r +
        ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kSJtd n p r) * (128 ^ m * (SCALE_DP : ℚ)) := by
    unfold fSame
    have t1 : ∑ v ∈ Ico 1 12, kS2_4 n v * (op1 127)^[m] gs v ≤
        (∑ v ∈ Ico 1 12, kS2_4 n v) * (128 ^ m * (SCALE_DP : ℚ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (by norm_num at hs_ub; exact hs_ub v) (kS2_4_nonneg n v)
    have t2 : ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, (kSJts n p r * (op2 126)^[m] gts p r +
          kSJtd n p r * (op2 126)^[m] gtd p r) ≤
        (∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kSJts n p r +
          ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kSJtd n p r) * (128 ^ m * (SCALE_DP : ℚ)) := by
      simp_rw [Finset.sum_add_distrib, add_mul, Finset.sum_mul]
      refine add_le_add
        (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_left (by norm_num at hts_ub; exact hts_ub p r) (kSJts_nonneg n p r))
        (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_left (by norm_num at htd_ub; exact htd_ub p r) (kSJtd_nonneg n p r))
    linarith
  have hden_pos : (0 : ℚ) < 128 * 32 ^ n * scB96 * 128 ^ m := by have := scB96_pos; positivity
  rw [div_le_iff₀ hden_pos]
  calc fSame m n gs gts gtd
      ≤ ((∑ v ∈ Ico 1 12, kS2_4 n v) + ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kSJts n p r +
          ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kSJtd n p r) * (128 ^ m * (SCALE_DP : ℚ)) := hsum
    _ ≤ (128 * 32 ^ n * scB96) * (128 ^ m * (SCALE_DP : ℚ)) :=
        mul_le_mul_of_nonneg_right hqnat (by positivity)
    _ = (SCALE_DP : ℚ) * (128 * 32 ^ n * scB96 * 128 ^ m) := by ring

theorem fTwoTs_le_scale (hSh : TKShape) {m n1 n2 : ℕ} (h1 : 1 ≤ n1) (h12 : n1 ≤ n2) (h2 : n2 ≤ 7)
    {gs : ℕ → ℚ} {gts gtd : ℕ → ℕ → ℚ}
    (hs : ∀ c, gs c ≤ (SCALE_DP : ℚ)) (hts : ∀ a b, gts a b ≤ (SCALE_DP : ℚ))
    (htd : ∀ a b, gtd a b ≤ (SCALE_DP : ℚ)) :
    fTwoTs m n1 n2 gs gts gtd / (128 * 32 ^ (n1 + n2) * scB96 ^ 2 * 128 ^ m) ≤ (SCALE_DP : ℚ) := by
  set i := n1 - 1; set j := n2 - n1
  have hi : i < 7 := by omega
  have hj : j < 7 - i := by omega
  have hrem : 2 * (i + 1) + j = n1 + n2 := by omega
  have hnat0 := List.all_eq_true.1 (List.all_eq_true.1 tk_sums_ok.2.1 i (List.mem_range.2 hi)) j (List.mem_range.2 hj)
  have hnat := of_decide_eq_true hnat0
  rw [hrem] at hnat
  have hqnat : (sum1 ((tkD180_M_tri.getD i []).getD j []) : ℚ) +
      sum2 ((tkD180_Xts_tri.getD i []).getD j []) +
      sum2 ((tkD180_Xtd_tri.getD i []).getD j []) ≤ 128 * 32 ^ (n1 + n2) * scB96 ^ 2 := by
    rw [← scB96sq_eq]; exact_mod_cast hnat
  have hkM : (sum1 ((tkD180_M_tri.getD i []).getD j []) : ℚ) = ∑ t ∈ Ico 1 12, kM n1 n2 t := by
    have hlen : ((tkD180_M_tri.getD i []).getD j []).length ≤ 11 := by rw [hSh.M_tri_cell i hi j hj]; omega
    rw [sum1_eq_sum_Ico1 _ 11 hlen]
    apply Finset.sum_congr rfl; intro t _; simp [kM, h12, kM_tri, i, j]
  have hxt_mat := hSh.Xts_tri_cell i hi j hj
  have hkXts : (sum2 ((tkD180_Xts_tri.getD i []).getD j []) : ℚ) =
      ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kXts n1 n2 p r := by
    rw [sum2_eq_sum_Ico1 _ 8 8 (by rw [hxt_mat.1]; omega) (fun a ha => by
      rw [hxt_mat.2 a (by rw [hxt_mat.1] at ha; exact ha)]; omega)]
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro r _
    simp [kXts, h12, kXts_tri, i, j]
  have hxd_mat := hSh.Xtd_tri_cell i hi j hj
  have hkXtd : (sum2 ((tkD180_Xtd_tri.getD i []).getD j []) : ℚ) =
      ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kXtd n1 n2 p r := by
    rw [sum2_eq_sum_Ico1 _ 8 8 (by rw [hxd_mat.1]; omega) (fun a ha => by
      rw [hxd_mat.2 a (by rw [hxd_mat.1] at ha; exact ha)]; omega)]
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro r _
    simp [kXtd, h12, kXtd_tri, i, j]
  rw [hkM, hkXts, hkXtd] at hqnat
  have hkM_nn : ∀ t, 0 ≤ kM n1 n2 t := fun t => kM_nonneg n1 n2 t
  have hkTs_nn : ∀ p r, 0 ≤ kXts n1 n2 p r := fun p r => kXts_nonneg n1 n2 p r
  have hkTd_nn : ∀ p r, 0 ≤ kXtd n1 n2 p r := fun p r => kXtd_nonneg n1 n2 p r
  have hsum : fTwoTs m n1 n2 gs gts gtd ≤
      ((∑ t ∈ Ico 1 12, kM n1 n2 t) + ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kXts n1 n2 p r +
        ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kXtd n1 n2 p r) * (128 ^ m * (SCALE_DP : ℚ)) := by
    unfold fTwoTs
    have t1 : ∑ t ∈ Ico 1 12, kM n1 n2 t * (op1 127)^[m] gs t ≤
        (∑ t ∈ Ico 1 12, kM n1 n2 t) * (128 ^ m * (SCALE_DP : ℚ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left
          (by have h := op1_iter_le_const 127 (SCALE_DP : ℚ) (by norm_num) hs m t; norm_num at h; exact h)
          (hkM_nn t)
    have t2 : ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, (kXts n1 n2 p r * (op2 126)^[m] gts p r +
          kXtd n1 n2 p r * (op2 126)^[m] gtd p r) ≤
        (∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kXts n1 n2 p r +
          ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kXtd n1 n2 p r) * (128 ^ m * (SCALE_DP : ℚ)) := by
      simp_rw [Finset.sum_add_distrib, add_mul, Finset.sum_mul]
      refine add_le_add
        (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_left
            (by have h := op2_iter_le_const 126 (SCALE_DP : ℚ) (by norm_num) hts m p r; norm_num at h; exact h)
            (hkTs_nn p r))
        (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_left
            (by have h := op2_iter_le_const 126 (SCALE_DP : ℚ) (by norm_num) htd m p r; norm_num at h; exact h)
            (hkTd_nn p r))
    linarith
  have hden_pos : (0 : ℚ) < 128 * 32 ^ (n1 + n2) * scB96 ^ 2 * 128 ^ m := by have := scB96_pos; positivity
  rw [div_le_iff₀ hden_pos]
  calc fTwoTs m n1 n2 gs gts gtd
      ≤ _ * (128 ^ m * (SCALE_DP : ℚ)) := hsum
    _ ≤ (128 * 32 ^ (n1 + n2) * scB96 ^ 2) * (128 ^ m * (SCALE_DP : ℚ)) :=
        mul_le_mul_of_nonneg_right hqnat (by positivity)
    _ = (SCALE_DP : ℚ) * (128 * 32 ^ (n1 + n2) * scB96 ^ 2 * 128 ^ m) := by ring

theorem fTwoTd_le_scale (hSh : TKShape) {m n1 n2 : ℕ} (h1 : 1 ≤ n1) (h12 : n1 ≤ n2) (h2 : n2 ≤ 7)
    {gts gtd : ℕ → ℕ → ℚ}
    (hts : ∀ a b, gts a b ≤ (SCALE_DP : ℚ)) (htd : ∀ a b, gtd a b ≤ (SCALE_DP : ℚ)) :
    fTwoTd m n1 n2 gts gtd /
      (4 * 32 ^ (n1 + n2) * scB96 ^ 2 * (32 ^ min m 12 * 124 ^ (m - min m 12))) ≤ (SCALE_DP : ℚ) := by
  set i := n1 - 1; set j := n2 - n1
  have hi : i < 7 := by omega
  have hj : j < 7 - i := by omega
  have hrem : 2 * (i + 1) + j = n1 + n2 := by omega
  have hnat0 := List.all_eq_true.1 (List.all_eq_true.1 tk_sums_ok.2.2.1 i (List.mem_range.2 hi)) j (List.mem_range.2 hj)
  have hnat := of_decide_eq_true hnat0
  rw [hrem] at hnat
  have hqnat : (sum2 ((tkD180_P11_tri.getD i []).getD j []) : ℚ) ≤ 32 ^ (n1 + n2) * scB96 ^ 2 := by
    rw [← scB96sq_eq]; exact_mod_cast hnat
  have hp_mat := hSh.P11_tri_cell i hi j hj
  have hkP : (sum2 ((tkD180_P11_tri.getD i []).getD j []) : ℚ) =
      ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kP11 n1 n2 p r := by
    rw [sum2_eq_sum_Ico1 _ 8 8 (by rw [hp_mat.1]; omega) (fun a ha => by
      rw [hp_mat.2 a (by rw [hp_mat.1] at ha; exact ha)]; omega)]
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro r _
    simp [kP11, h12, kP11_tri, i, j]
  rw [hkP] at hqnat
  have hcomb : ∀ x y, gts x y + 3 * gtd x y ≤ 4 * (SCALE_DP : ℚ) := fun x y => by linarith [hts x y, htd x y]
  have hop : ∀ p r, ((op2 30)^[min m 12] ((op2 122)^[m - min m 12] (fun x y => gts x y + 3 * gtd x y))) p r ≤
      32 ^ min m 12 * (124 ^ (m - min m 12) * (4 * (SCALE_DP : ℚ))) := fun p r => by
    have h1 := op2_iter_le_const 30 (124 ^ (m - min m 12) * (4 * (SCALE_DP : ℚ))) (by norm_num) (fun x y => by
      have h0 := op2_iter_le_const 122 (4 * (SCALE_DP : ℚ)) (by norm_num) hcomb (m - min m 12) x y
      norm_num at h0; exact h0) (min m 12) p r
    norm_num at h1; exact h1
  have hsum : fTwoTd m n1 n2 gts gtd ≤
      (∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kP11 n1 n2 p r) *
        (32 ^ min m 12 * (124 ^ (m - min m 12) * (4 * (SCALE_DP : ℚ)))) := by
    unfold fTwoTd
    simp_rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun r _ =>
      mul_le_mul_of_nonneg_left (hop p r) (kP11_nonneg n1 n2 p r)
  have hden_pos : (0 : ℚ) < 4 * 32 ^ (n1 + n2) * scB96 ^ 2 * (32 ^ min m 12 * 124 ^ (m - min m 12)) := by
    have := scB96_pos; positivity
  rw [div_le_iff₀ hden_pos]
  calc fTwoTd m n1 n2 gts gtd
      ≤ _ := hsum
    _ ≤ (32 ^ (n1 + n2) * scB96 ^ 2) * (32 ^ min m 12 * (124 ^ (m - min m 12) * (4 * (SCALE_DP : ℚ)))) :=
        mul_le_mul_of_nonneg_right hqnat (by positivity)
    _ = (SCALE_DP : ℚ) * (4 * 32 ^ (n1 + n2) * scB96 ^ 2 * (32 ^ min m 12 * 124 ^ (m - min m 12))) := by ring

theorem fTwoTdSat_le_scale (hSh : TKShape) {m n1 n2 : ℕ} (h1 : 1 ≤ n1) (h12 : n1 ≤ n2) (h2 : n2 ≤ 7)
    {gts gtdSat : ℕ → ℕ → ℚ}
    (hts : ∀ a b, gts a b ≤ (SCALE_DP : ℚ)) (htd : ∀ a b, gtdSat a b ≤ (SCALE_DP : ℚ)) :
    fTwoTdSat m n1 n2 gts gtdSat / (4 * 32 ^ (n1 + n2) * scB96 ^ 2 * 32 ^ m) ≤ (SCALE_DP : ℚ) := by
  set i := n1 - 1; set j := n2 - n1
  have hi : i < 7 := by omega
  have hj : j < 7 - i := by omega
  have hrem : 2 * (i + 1) + j = n1 + n2 := by omega
  have hnat0 := List.all_eq_true.1 (List.all_eq_true.1 tk_sums_ok.2.2.1 i (List.mem_range.2 hi)) j (List.mem_range.2 hj)
  have hnat := of_decide_eq_true hnat0
  rw [hrem] at hnat
  have hqnat : (sum2 ((tkD180_P11_tri.getD i []).getD j []) : ℚ) ≤ 32 ^ (n1 + n2) * scB96 ^ 2 := by
    rw [← scB96sq_eq]; exact_mod_cast hnat
  have hp_mat := hSh.P11_tri_cell i hi j hj
  have hkP : (sum2 ((tkD180_P11_tri.getD i []).getD j []) : ℚ) =
      ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kP11 n1 n2 p r := by
    rw [sum2_eq_sum_Ico1 _ 8 8 (by rw [hp_mat.1]; omega) (fun a ha => by
      rw [hp_mat.2 a (by rw [hp_mat.1] at ha; exact ha)]; omega)]
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro r _
    simp [kP11, h12, kP11_tri, i, j]
  rw [hkP] at hqnat
  have hcomb : ∀ x y, gts x y + 3 * gtdSat x y ≤ 4 * (SCALE_DP : ℚ) := fun x y => by linarith [hts x y, htd x y]
  have hop : ∀ p r, ((op2 30)^[m] (fun x y => gts x y + 3 * gtdSat x y)) p r ≤ 32 ^ m * (4 * (SCALE_DP : ℚ)) :=
    fun p r => by
      have h := op2_iter_le_const 30 (4 * (SCALE_DP : ℚ)) (by norm_num) hcomb m p r
      norm_num at h; exact h
  have hsum : fTwoTdSat m n1 n2 gts gtdSat ≤
      (∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kP11 n1 n2 p r) * (32 ^ m * (4 * (SCALE_DP : ℚ))) := by
    unfold fTwoTdSat
    simp_rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun r _ =>
      mul_le_mul_of_nonneg_left (hop p r) (kP11_nonneg n1 n2 p r)
  have hden_pos : (0 : ℚ) < 4 * 32 ^ (n1 + n2) * scB96 ^ 2 * 32 ^ m := by have := scB96_pos; positivity
  rw [div_le_iff₀ hden_pos]
  calc fTwoTdSat m n1 n2 gts gtdSat
      ≤ _ := hsum
    _ ≤ (32 ^ (n1 + n2) * scB96 ^ 2) * (32 ^ m * (4 * (SCALE_DP : ℚ))) :=
        mul_le_mul_of_nonneg_right hqnat (by positivity)
    _ = (SCALE_DP : ℚ) * (4 * 32 ^ (n1 + n2) * scB96 ^ 2 * 32 ^ m) := by ring

theorem fOneATs_le_scale (hSh : TKShape) {m n1 : ℕ} (h1 : 1 ≤ n1) (h7 : n1 ≤ 7)
    {gs : ℕ → ℚ} {gts gtdSat : ℕ → ℕ → ℚ}
    (hs : ∀ c, gs c ≤ (SCALE_DP : ℚ)) (hts : ∀ a b, gts a b ≤ (SCALE_DP : ℚ))
    (htd : ∀ a b, gtdSat a b ≤ (SCALE_DP : ℚ)) :
    fOneATs m n1 gs gts gtdSat / (128 * 32 ^ n1 * scB96 * 32 ^ m) ≤ (SCALE_DP : ℚ) := by
  have hmem : n1 ∈ List.range' 1 7 := List.mem_range'.2 ⟨n1 - 1, by omega, by omega⟩
  have hnat := of_decide_eq_true (List.all_eq_true.1 tk_sums_ok.2.2.2.1 n1 hmem)
  have hqnat : (sum1 (tkD180_S1a_1.getD n1 []) : ℚ) + sum2 (tkD180_XAs.getD n1 []) +
      sum2 (tkD180_XAd.getD n1 []) ≤ 128 * 32 ^ n1 * scB96 := by
    unfold scB96; exact_mod_cast hnat
  have h1s : (sum1 (tkD180_S1a_1.getD n1 []) : ℚ) = ∑ v ∈ Ico 1 12, kS1a_1 n1 v := by
    unfold kS1a_1; exact sum1_eq_sum_Ico1 _ 11 (by rw [hSh.S1a_row n1 h1 h7]; omega)
  have has_mat := hSh.XAs_mat n1 h1 h7
  have h2s : (sum2 (tkD180_XAs.getD n1 []) : ℚ) = ∑ p ∈ Ico 1 9, ∑ r ∈ range 9, kXAs n1 p r := by
    unfold kXAs
    exact sum2_eq_sum_Ico1_range _ 8 9 (by rw [has_mat.1]; omega) (fun i hi => by
      rw [has_mat.2 i (by rw [has_mat.1] at hi; exact hi)]; omega)
  have had_mat := hSh.XAd_mat n1 h1 h7
  have h3s : (sum2 (tkD180_XAd.getD n1 []) : ℚ) = ∑ p ∈ Ico 1 9, ∑ r ∈ range 9, kXAd n1 p r := by
    unfold kXAd
    exact sum2_eq_sum_Ico1_range _ 8 9 (by rw [had_mat.1]; omega) (fun i hi => by
      rw [had_mat.2 i (by rw [had_mat.1] at hi; exact hi)]; omega)
  rw [h1s, h2s, h3s] at hqnat
  have hsum : fOneATs m n1 gs gts gtdSat ≤
      ((∑ v ∈ Ico 1 12, kS1a_1 n1 v) + ∑ p ∈ Ico 1 9, ∑ r ∈ range 9, kXAs n1 p r +
        ∑ p ∈ Ico 1 9, ∑ r ∈ range 9, kXAd n1 p r) * (32 ^ m * (SCALE_DP : ℚ)) := by
    unfold fOneATs
    have t1 : ∑ v ∈ Ico 1 12, kS1a_1 n1 v * (op1 31)^[m] gs v ≤
        (∑ v ∈ Ico 1 12, kS1a_1 n1 v) * (32 ^ m * (SCALE_DP : ℚ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left
          (by have h := op1_iter_le_const 31 (SCALE_DP : ℚ) (by norm_num) hs m v; norm_num at h; exact h)
          (kS1a_1_nonneg n1 v)
    have t2 : ∑ p ∈ Ico 1 9, ∑ r ∈ range 9, (kXAs n1 p r * (op2 30)^[m] gts p r +
          kXAd n1 p r * (op2 30)^[m] gtdSat p r) ≤
        (∑ p ∈ Ico 1 9, ∑ r ∈ range 9, kXAs n1 p r +
          ∑ p ∈ Ico 1 9, ∑ r ∈ range 9, kXAd n1 p r) * (32 ^ m * (SCALE_DP : ℚ)) := by
      simp_rw [Finset.sum_add_distrib, add_mul, Finset.sum_mul]
      refine add_le_add
        (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_left
            (by have h := op2_iter_le_const 30 (SCALE_DP : ℚ) (by norm_num) hts m p r; norm_num at h; exact h)
            (kXAs_nonneg n1 p r))
        (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_left
            (by have h := op2_iter_le_const 30 (SCALE_DP : ℚ) (by norm_num) htd m p r; norm_num at h; exact h)
            (kXAd_nonneg n1 p r))
    linarith
  have hden_pos : (0 : ℚ) < 128 * 32 ^ n1 * scB96 * 32 ^ m := by have := scB96_pos; positivity
  rw [div_le_iff₀ hden_pos]
  calc fOneATs m n1 gs gts gtdSat
      ≤ _ := hsum
    _ ≤ (128 * 32 ^ n1 * scB96) * (32 ^ m * (SCALE_DP : ℚ)) := mul_le_mul_of_nonneg_right hqnat (by positivity)
    _ = (SCALE_DP : ℚ) * (128 * 32 ^ n1 * scB96 * 32 ^ m) := by ring

theorem fOneATd_le_scale (hSh : TKShape) {m n1 : ℕ} (h1 : 1 ≤ n1) (h7 : n1 ≤ 7)
    {gts gtdSat : ℕ → ℕ → ℚ}
    (hts : ∀ a b, gts a b ≤ (SCALE_DP : ℚ)) (htd : ∀ a b, gtdSat a b ≤ (SCALE_DP : ℚ)) :
    fOneATd m n1 gts gtdSat / (4 * 32 ^ n1 * scB96 * 32 ^ m) ≤ (SCALE_DP : ℚ) := by
  have hmem : n1 ∈ List.range' 1 7 := List.mem_range'.2 ⟨n1 - 1, by omega, by omega⟩
  have hnat := of_decide_eq_true (List.all_eq_true.1 tk_sums_ok.2.2.2.2 n1 hmem)
  have hqnat : (sum1 (tkD180_S1_1.getD n1 []) : ℚ) ≤ 32 ^ n1 * scB96 := by
    unfold scB96; exact_mod_cast hnat
  have h1s : (sum1 (tkD180_S1_1.getD n1 []) : ℚ) = ∑ p ∈ Ico 1 8, kS1_1 n1 p := by
    unfold kS1_1; exact sum1_eq_sum_Ico1 _ 7 (hSh.S1_row n1 h1 h7 |>.trans_le h7)
  rw [h1s] at hqnat
  have hop : ∀ p, (op2 30)^[m] gts p 0 + 3 * (op2 30)^[m] gtdSat p 0 ≤ 32 ^ m * (4 * (SCALE_DP : ℚ)) := by
    intro p
    have a := op2_iter_le_const 30 (SCALE_DP : ℚ) (by norm_num) hts m p 0
    have b := op2_iter_le_const 30 (SCALE_DP : ℚ) (by norm_num) htd m p 0
    norm_num at a b
    linarith
  have hsum : fOneATd m n1 gts gtdSat ≤ (∑ p ∈ Ico 1 8, kS1_1 n1 p) * (32 ^ m * (4 * (SCALE_DP : ℚ))) := by
    unfold fOneATd; rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hop p) (kS1_1_nonneg n1 p)
  have hden_pos : (0 : ℚ) < 4 * 32 ^ n1 * scB96 * 32 ^ m := by have := scB96_pos; positivity
  rw [div_le_iff₀ hden_pos]
  calc fOneATd m n1 gts gtdSat
      ≤ _ := hsum
    _ ≤ (32 ^ n1 * scB96) * (32 ^ m * (4 * (SCALE_DP : ℚ))) := mul_le_mul_of_nonneg_right hqnat (by positivity)
    _ = (SCALE_DP : ℚ) * (4 * 32 ^ n1 * scB96 * 32 ^ m) := by ring

theorem fSatSame_le_scale {m : ℕ} {gs : ℕ → ℚ} {gts gtdSat : ℕ → ℕ → ℚ}
    (hs : ∀ c, gs c ≤ (SCALE_DP : ℚ)) (hts : ∀ a b, gts a b ≤ (SCALE_DP : ℚ))
    (htd : ∀ a b, gtdSat a b ≤ (SCALE_DP : ℚ)) :
    fSatSame m gs gts gtdSat / (32 * 32 ^ m) ≤ (SCALE_DP : ℚ) := by
  unfold fSatSame
  have h1 := op1_iter_le_const 31 (SCALE_DP : ℚ) (by norm_num) hs m 0
  have h2 := op2_iter_le_const 30 (SCALE_DP : ℚ) (by norm_num) hts m 0 0
  have h3 := op2_iter_le_const 30 (SCALE_DP : ℚ) (by norm_num) htd m 0 0
  norm_num at h1 h2 h3
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem fSatDiff_le_scale {m : ℕ} {gts gtdSat : ℕ → ℕ → ℚ}
    (hts : ∀ a b, gts a b ≤ (SCALE_DP : ℚ)) (htd : ∀ a b, gtdSat a b ≤ (SCALE_DP : ℚ)) :
    fSatDiff m gts gtdSat / (4 * 32 ^ m) ≤ (SCALE_DP : ℚ) := by
  unfold fSatDiff
  have h2 := op2_iter_le_const 30 (SCALE_DP : ℚ) (by norm_num) hts m 0 0
  have h3 := op2_iter_le_const 30 (SCALE_DP : ℚ) (by norm_num) htd m 0 0
  norm_num at h2 h3
  rw [div_le_iff₀ (by positivity)]
  linarith

/-! ### Adjoint shift operators (`step1T`, `step2T`) and algebraic monotonicity for `q ≥ 38` -/

def pad12 (l : List ℕ) : List ℕ := 0 :: (List.range 11).map fun i => l.getD i 0

def pad9 (m : List (List ℕ)) : List (List ℕ) :=
  List.replicate 9 0 :: (List.range 8).map fun i =>
    let row := m.getD i []
    0 :: (List.range 8).map fun j => row.getD j 0

def pad9_10 (m : List (List ℕ)) : List (List ℕ) :=
  List.replicate 9 0 :: (List.range 8).map fun i =>
    let row := m.getD i []
    (List.range 9).map fun j => row.getD j 0

def s1Mat (n : ℕ) : List (List ℕ) :=
  List.replicate 9 0 :: (List.range 8).map fun p0 =>
    ((tkD180_S1_1.getD n []).getD p0 0) :: List.replicate 8 0

def addZip : List ℕ → List ℕ → List ℕ
  | a :: as, b :: bs => (a + b) :: addZip as bs
  | [], bs => bs
  | as, [] => as

def stepLineT (w : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | prev, [last] => [(w + 1) * last + prev]
  | prev, a :: rest => (w * a + prev) :: stepLineT w a rest

def stepMatT (w : ℕ) : List ℕ → List (List ℕ) → List (List ℕ)
  | _, [] => []
  | prev, [last] => [addZip (stepLineT w 0 last) (addZip last prev)]
  | prev, r :: rest => addZip (stepLineT w 0 r) prev :: stepMatT w r rest

def step1T (w : ℕ) (k : List ℕ) : List ℕ := stepLineT w 0 k
def step2T (w : ℕ) (K : List (List ℕ)) : List (List ℕ) := stepMatT w [] K

def e0_12 : List ℕ := 1 :: List.replicate 11 0
def e00_9 : List (List ℕ) := (1 :: List.replicate 8 0) :: List.replicate 8 (List.replicate 9 0)

def dot12 (k : List ℕ) (g : ℕ → ℚ) : ℚ :=
  ∑ c ∈ range 12, (k.getD c 0 : ℚ) * g c

def dot2_9 (K : List (List ℕ)) (M : ℕ → ℕ → ℚ) : ℚ :=
  ∑ a ∈ range 9, ∑ b ∈ range 9, ((K.getD a []).getD b 0 : ℚ) * M a b

private theorem addZip_length : ∀ a b : List ℕ, (addZip a b).length = max a.length b.length
  | _ :: as, _ :: bs => by simp [addZip, addZip_length as bs, Nat.succ_max_succ]
  | [], bs => by simp [addZip]
  | _ :: as, [] => by simp [addZip]

private theorem addZip_getD : ∀ (a b : List ℕ) (i : ℕ),
    (addZip a b).getD i 0 = a.getD i 0 + b.getD i 0
  | a :: as, b :: bs, 0 => by simp [addZip]
  | _ :: as, _ :: bs, i + 1 => by simp only [addZip, List.getD_cons_succ, addZip_getD as bs i]
  | [], bs, i => by simp [addZip]
  | _ :: as, [], i => by simp [addZip]

private theorem stepLineT_length (w : ℕ) : ∀ prev (l : List ℕ), (stepLineT w prev l).length = l.length
  | _, [] => rfl
  | _, [_] => rfl
  | prev, a :: b :: rest => by
      simpa [stepLineT] using stepLineT_length w a (b :: rest)

private theorem step2T_Sq (w : ℕ) {K : List (List ℕ)} (hK : Sq 9 K) : Sq 9 (step2T w K) := by
  have go : ∀ prev (M : List (List ℕ)), (prev.length = 0 ∨ prev.length = 9) →
      (∀ r ∈ M, r.length = 9) →
      (stepMatT w prev M).length = M.length ∧ ∀ r ∈ stepMatT w prev M, r.length = 9 := by
    intro prev M hprev hM
    induction M generalizing prev with
    | nil => simp [stepMatT]
    | cons r rs ih =>
        have hr : r.length = 9 := hM r (by simp)
        cases rs with
        | nil =>
            refine ⟨rfl, fun x hx => ?_⟩
            simp only [stepMatT, List.mem_singleton] at hx
            subst hx
            rw [addZip_length, stepLineT_length, hr, addZip_length, hr]
            rcases hprev with h0 | h9
            · simp [h0]
            · simp [h9]
        | cons r2 rs2 =>
            have ih' := ih r (Or.inr hr) (fun x hx => hM x (by simp [hx]))
            refine ⟨by simp [stepMatT, ih'.1], fun x hx => ?_⟩
            simp only [stepMatT, List.mem_cons] at hx
            rcases hx with rfl | hx
            · rw [addZip_length, stepLineT_length, hr]
              rcases hprev with h0 | h9
              · simp [h0]
              · simp [h9]
            · exact ih'.2 x hx
  have res := go [] K (Or.inl rfl) hK.2
  exact ⟨res.1.trans hK.1, res.2⟩

theorem length_step1T (w : ℕ) (k : List ℕ) : (step1T w k).length = k.length :=
  stepLineT_length w 0 k

theorem length_iter_step1T (w : ℕ) (k : List ℕ) (hk : k.length = 12) :
    ∀ m, (iter (step1T w) m k).length = 12
  | 0 => hk
  | m + 1 => by
      rw [iter_eq_iterate, Function.iterate_succ_apply', ← iter_eq_iterate]
      exact (length_step1T w _).trans (length_iter_step1T w k hk m)

theorem Sq_iter_step2T (w : ℕ) {K : List (List ℕ)} (hK : Sq 9 K) :
    ∀ m, Sq 9 (iter (step2T w) m K)
  | 0 => hK
  | m + 1 => by
      rw [iter_eq_iterate, Function.iterate_succ_apply', ← iter_eq_iterate]
      exact step2T_Sq w (Sq_iter_step2T w hK m)

private theorem sum_stepLineT (N w : ℕ) (g : ℕ → ℚ) (hg : Clamped1 N g) :
    ∀ (s prev : ℕ) (l : List ℕ), s + l.length = N + 1 →
      (∑ i ∈ range l.length, ((stepLineT w prev l).getD i 0 : ℚ) * g (s + i)) =
        (if l.length = 0 then 0 else (prev : ℚ) * g s) +
          ∑ i ∈ range l.length, (l.getD i 0 : ℚ) * op1 (w : ℚ) g (s + i)
  | s, prev, [], _ => by simp [stepLineT]
  | s, prev, [a], hs => by
      have hsN : s = N := by simp at hs; omega
      have hclamp : g (N + 1) = g N := by
        have := hg (N + 1)
        simpa [show min (N + 1) N = N by omega] using this.symm
      simp only [List.length_singleton, Nat.one_ne_zero, ↓reduceIte, Finset.sum_range_one,
        stepLineT, List.getD_cons_zero, Nat.add_zero, op1, opA_def, hsN, hclamp]
      push_cast; ring
  | s, prev, a :: b :: rest, hs => by
      have hs' : (s + 1) + (b :: rest).length = N + 1 := by simp at hs ⊢; omega
      have ih := sum_stepLineT N w g hg (s + 1) a (b :: rest) hs'
      have hl : (b :: rest).length ≠ 0 := by simp
      rw [if_neg hl] at ih
      simp only [stepLineT, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hlen : (a :: b :: rest).length = (b :: rest).length + 1 := rfl
      rw [hlen, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
      have hshiftL : ∑ i ∈ range (b :: rest).length,
            ((stepLineT w a (b :: rest)).getD i 0 : ℚ) * g (s + (i + 1)) =
          ∑ i ∈ range (b :: rest).length,
            ((stepLineT w a (b :: rest)).getD i 0 : ℚ) * g (s + 1 + i) :=
        Finset.sum_congr rfl fun i _ => by rw [show s + (i + 1) = s + 1 + i by omega]
      have hshiftR : ∑ i ∈ range (b :: rest).length,
            ((b :: rest).getD i 0 : ℚ) * op1 (w : ℚ) g (s + (i + 1)) =
          ∑ i ∈ range (b :: rest).length,
            ((b :: rest).getD i 0 : ℚ) * op1 (w : ℚ) g (s + 1 + i) :=
        Finset.sum_congr rfl fun i _ => by rw [show s + (i + 1) = s + 1 + i by omega]
      rw [hshiftL, hshiftR, ih]
      simp only [op1, opA_def]
      push_cast; ring

theorem dot12_step1T (w : ℕ) {k : List ℕ} (hk : k.length = 12) {g : ℕ → ℚ} (hg : Clamped1 11 g) :
    dot12 (step1T w k) g = dot12 k (op1 (w : ℚ) g) := by
  have h := sum_stepLineT 11 w g hg 0 0 k (by omega)
  simp only [hk, Nat.cast_zero, zero_mul, zero_add] at h
  rw [if_neg (by omega), zero_add] at h
  have hlen : (step1T w k).length = 12 := (length_step1T w k).trans hk
  unfold dot12
  simpa [step1T, hk, hlen] using h

theorem dot12_iter_step1T (w : ℕ) {k : List ℕ} (hk : k.length = 12) {g : ℕ → ℚ} (hg : Clamped1 11 g) :
    ∀ m, dot12 (iter (step1T w) m k) g = dot12 k ((op1 (w : ℚ))^[m] g)
  | 0 => rfl
  | m + 1 => by
      rw [iter_eq_iterate, Function.iterate_succ_apply', ← iter_eq_iterate,
        dot12_step1T w (length_iter_step1T w k hk m) hg,
        dot12_iter_step1T w hk (opA_clamped hg) m, ← Function.iterate_succ_apply]

private theorem clamped_row {M : ℕ → ℕ → ℚ} (hM : Clamped2 8 M) (s : ℕ) : Clamped1 8 (fun b => M s b) := by
  intro b
  calc M s (min b 8) = M (min s 8) (min (min b 8) 8) := (hM s (min b 8)).symm
    _ = M (min s 8) (min b 8) := by simp
    _ = M s b := hM s b

private theorem sum_stepMatT (w : ℕ) (M : ℕ → ℕ → ℚ) (hM : Clamped2 8 M) :
    ∀ (s : ℕ) (prev : List ℕ) (K : List (List ℕ)),
      (prev.length = 0 ∨ prev.length = 9) → (∀ r ∈ K, r.length = 9) → s + K.length = 9 →
      (∑ a ∈ range K.length, ∑ b ∈ range 9, (((stepMatT w prev K).getD a []).getD b 0 : ℚ) * M (s + a) b) =
        (if K.length = 0 then 0 else ∑ b ∈ range 9, (prev.getD b 0 : ℚ) * M s b) +
          ∑ a ∈ range K.length, ∑ b ∈ range 9, ((K.getD a []).getD b 0 : ℚ) * op2 (w : ℚ) M (s + a) b
  | s, prev, [], _, _, _ => by simp [stepMatT]
  | s, prev, [r], hprev, hK, hs => by
      have hs8 : s = 8 := by simp at hs; omega
      have hr : r.length = 9 := hK r (by simp)
      have hclamp8 : ∀ b, M 9 b = M 8 b := fun b => by
        have := hM 9 b
        simpa [show min 9 8 = 8 by omega, ← hM 8 b] using this.symm
      have hg8 : Clamped1 8 (fun b => M 8 b) := clamped_row hM 8
      have hrow := sum_stepLineT 8 w (fun b => M 8 b) hg8 0 0 r (by omega)
      simp only [hr, Nat.cast_zero, zero_mul, zero_add] at hrow
      rw [if_neg (by omega), zero_add] at hrow
      simp only [List.length_singleton, Nat.one_ne_zero, ↓reduceIte, Finset.sum_range_one,
        stepMatT, List.getD_cons_zero, hs8, Nat.add_zero]
      have hlhs : ∑ b ∈ range 9, (((addZip (stepLineT w 0 r) (addZip r prev)).getD b 0 : ℕ) : ℚ) * M 8 b =
          (∑ b ∈ range 9, ((stepLineT w 0 r).getD b 0 : ℚ) * M 8 b) +
            (∑ b ∈ range 9, (r.getD b 0 : ℚ) * M 8 b) +
            (∑ b ∈ range 9, (prev.getD b 0 : ℚ) * M 8 b) := by
        simp_rw [addZip_getD, Nat.cast_add, add_mul, Finset.sum_add_distrib]
        ring
      rw [hlhs, hrow]
      have hop2 : ∑ b ∈ range 9, (r.getD b 0 : ℚ) * op1 (w : ℚ) (fun b => M 8 b) b +
          ∑ b ∈ range 9, (r.getD b 0 : ℚ) * M 8 b =
          ∑ b ∈ range 9, (r.getD b 0 : ℚ) * op2 (w : ℚ) M 8 b := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [op1, op2, opA_def, opB_def, hclamp8 b]; ring
      linarith [hop2]
  | s, prev, r :: r2 :: rest, hprev, hK, hs => by
      have hr : r.length = 9 := hK r (by simp)
      have hs' : (s + 1) + (r2 :: rest).length = 9 := by simp at hs ⊢; omega
      have ih := sum_stepMatT w M hM (s + 1) r (r2 :: rest) (Or.inr hr)
        (fun x hx => hK x (by simp [hx])) hs'
      have hne : (r2 :: rest).length ≠ 0 := by simp
      rw [if_neg hne] at ih
      have hgs : Clamped1 8 (fun b => M s b) := clamped_row hM s
      have hrow := sum_stepLineT 8 w (fun b => M s b) hgs 0 0 r (by omega)
      simp only [hr, Nat.cast_zero, zero_mul, zero_add] at hrow
      rw [if_neg (by omega), zero_add] at hrow
      have hlen : (r :: r2 :: rest).length = (r2 :: rest).length + 1 := rfl
      conv_lhs => rw [hlen, Finset.sum_range_succ']
      conv_rhs =>
        rw [hlen, if_neg (by omega)]
        arg 2; rw [Finset.sum_range_succ']
      simp only [stepMatT, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
      have hshiftL : ∑ a ∈ range (r2 :: rest).length, ∑ b ∈ range 9,
            (((stepMatT w r (r2 :: rest)).getD a []).getD b 0 : ℚ) * M (s + (a + 1)) b =
          ∑ a ∈ range (r2 :: rest).length, ∑ b ∈ range 9,
            (((stepMatT w r (r2 :: rest)).getD a []).getD b 0 : ℚ) * M (s + 1 + a) b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
          rw [show s + (a + 1) = s + 1 + a by omega]
      have hshiftR : ∑ a ∈ range (r2 :: rest).length, ∑ b ∈ range 9,
            (((r2 :: rest).getD a []).getD b 0 : ℚ) * op2 (w : ℚ) M (s + (a + 1)) b =
          ∑ a ∈ range (r2 :: rest).length, ∑ b ∈ range 9,
            (((r2 :: rest).getD a []).getD b 0 : ℚ) * op2 (w : ℚ) M (s + 1 + a) b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
          rw [show s + (a + 1) = s + 1 + a by omega]
      rw [hshiftL, hshiftR, ih]
      have hlhs0 : ∑ b ∈ range 9, (((addZip (stepLineT w 0 r) prev).getD b 0 : ℕ) : ℚ) * M s b =
          (∑ b ∈ range 9, ((stepLineT w 0 r).getD b 0 : ℚ) * M s b) +
            ∑ b ∈ range 9, (prev.getD b 0 : ℚ) * M s b := by
        simp_rw [addZip_getD, Nat.cast_add, add_mul, Finset.sum_add_distrib]
      rw [hlhs0, hrow]
      have hmerge : (∑ b ∈ range 9, (r.getD b 0 : ℚ) * op1 (w : ℚ) (fun b => M s b) b) +
          (∑ b ∈ range 9, (r.getD b 0 : ℚ) * M (s + 1) b) =
          ∑ b ∈ range 9, (r.getD b 0 : ℚ) * op2 (w : ℚ) M s b := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [op1, op2, opA_def, opB_def]; ring
      linarith [hmerge]

theorem dot2_9_step2T (w : ℕ) {K : List (List ℕ)} (hK : Sq 9 K) {M : ℕ → ℕ → ℚ} (hM : Clamped2 8 M) :
    dot2_9 (step2T w K) M = dot2_9 K (op2 (w : ℚ) M) := by
  have h := sum_stepMatT w M hM 0 [] K (Or.inl rfl) hK.2 (by rw [hK.1])
  simp only [hK.1, List.getD_nil, Nat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add] at h
  unfold dot2_9 step2T
  simpa [hK.1] using h

theorem dot2_9_iter_step2T (w : ℕ) {K : List (List ℕ)} (hK : Sq 9 K) {M : ℕ → ℕ → ℚ} (hM : Clamped2 8 M) :
    ∀ m, dot2_9 (iter (step2T w) m K) M = dot2_9 K ((op2 (w : ℚ))^[m] M)
  | 0 => rfl
  | m + 1 => by
      rw [iter_eq_iterate, Function.iterate_succ_apply', ← iter_eq_iterate,
        dot2_9_step2T w (Sq_iter_step2T w hK m) hM,
        dot2_9_iter_step2T w hK (opB_clamped hM) m, ← Function.iterate_succ_apply]

def chk1D (cL : ℕ) (L : List ℕ) (cR : ℕ) (R : List ℕ) : Bool :=
  (List.range 12).all fun k =>
    let sL := cL * ((List.range (12 - k)).foldl (fun a j => a + L.getD (k + j) 0) 0)
    let sR := cR * ((List.range (12 - k)).foldl (fun a j => a + R.getD (k + j) 0) 0)
    sL ≤ sR

def chk2D_all (cL : ℕ) (L : List (List ℕ)) (cR : ℕ) (R : List (List ℕ)) : Bool :=
  (List.range 9).all fun a =>
    (List.range (9 - a)).all fun j =>
      let b := a + j
      let lval := if a == b then (L.getD a []).getD a 0 else (L.getD a []).getD b 0 + (L.getD b []).getD a 0
      let rval := if a == b then (R.getD a []).getD a 0 else (R.getD a []).getD b 0 + (R.getD b []).getD a 0
      cL * lval ≤ cR * rval

private theorem abel_sum12 (K : List ℕ) (g : ℕ → ℚ) :
    dot12 K g =
      (∑ j ∈ range 12, (K.getD j 0 : ℚ)) * g 0 +
        ∑ k ∈ Ico 1 12, (∑ j ∈ range (12 - k), (K.getD (k + j) 0 : ℚ)) * (g k - g (k - 1)) := by
  have hg : ∀ c ∈ range 12, g c = g 0 + ∑ k ∈ Ico 1 12, (if k ≤ c then g k - g (k - 1) else 0) := by
    intro c hc
    have hc12 := Finset.mem_range.1 hc
    have htele : ∑ k ∈ Ico 1 (c + 1), (g k - g (k - 1)) = g c - g 0 := by
      clear hc hc12
      induction c with
      | zero => simp
      | succ c ih =>
          rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ c + 1), ih, Nat.add_sub_cancel]; ring
    have hsplit : ∑ k ∈ Ico 1 12, (if k ≤ c then g k - g (k - 1) else 0) =
        ∑ k ∈ Ico 1 (c + 1), (g k - g (k - 1)) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [hsplit, htele]; ring
  unfold dot12
  calc ∑ c ∈ range 12, (K.getD c 0 : ℚ) * g c
      = ∑ c ∈ range 12, ((K.getD c 0 : ℚ) * g 0 +
          ∑ k ∈ Ico 1 12, if k ≤ c then (K.getD c 0 : ℚ) * (g k - g (k - 1)) else 0) := by
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [hg c hc, mul_add, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    _ = (∑ c ∈ range 12, (K.getD c 0 : ℚ)) * g 0 +
          ∑ k ∈ Ico 1 12, ∑ c ∈ range 12, if k ≤ c then (K.getD c 0 : ℚ) * (g k - g (k - 1)) else 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_comm]
    _ = _ := by
        congr 1; refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : 1 ≤ k ∧ k < 12 := Finset.mem_Ico.1 hk
        rw [← Finset.sum_filter, ← Finset.sum_mul]
        congr 1
        have hflt : (range 12).filter (fun c => k ≤ c) = Ico k 12 := by
          ext c; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [hflt, Finset.sum_Ico_eq_sum_range]

private theorem foldl_tail_sum (K : List ℕ) (k : ℕ) :
    ∀ n : ℕ, (((List.range n).foldl (fun (acc : ℕ) j => acc + K.getD (k + j) 0) 0 : ℕ) : ℚ) =
      ∑ j ∈ range n, (K.getD (k + j) 0 : ℚ)
  | 0 => by simp
  | n + 1 => by
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Nat.cast_add, Finset.sum_range_succ, foldl_tail_sum K k n]

theorem chk1D_le_of_mono1 {cL cR : ℕ} {L R : List ℕ} (h : chk1D cL L cR R = true)
    {g : ℕ → ℚ} (hg0 : ∀ c, 0 ≤ g c) (hgM : Mono1 g) :
    (cL : ℚ) * dot12 L g ≤ (cR : ℚ) * dot12 R g := by
  have htail : ∀ k < 12,
      (cL : ℚ) * (∑ j ∈ range (12 - k), (L.getD (k + j) 0 : ℚ)) ≤
        (cR : ℚ) * (∑ j ∈ range (12 - k), (R.getD (k + j) 0 : ℚ)) := by
    intro k hk
    have hnat := of_decide_eq_true (List.all_eq_true.1 h k (List.mem_range.2 hk))
    have hq : ((cL * (List.range (12 - k)).foldl (fun a j => a + L.getD (k + j) 0) 0 : ℕ) : ℚ) ≤
        ((cR * (List.range (12 - k)).foldl (fun a j => a + R.getD (k + j) 0) 0 : ℕ) : ℚ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_mul, foldl_tail_sum, foldl_tail_sum] at hq
    exact hq
  rw [abel_sum12 L g, abel_sum12 R g, mul_add, mul_add, ← mul_assoc, ← mul_assoc]
  conv_lhs => rhs; rw [Finset.mul_sum]
  conv_rhs => rhs; rw [Finset.mul_sum]
  refine add_le_add ?_ (Finset.sum_le_sum fun k hk => ?_)
  · have h0 := htail 0 (by omega)
    simp only [Nat.sub_zero, Nat.zero_add] at h0
    exact mul_le_mul_of_nonneg_right h0 (hg0 0)
  · have hk' : 1 ≤ k ∧ k < 12 := Finset.mem_Ico.1 hk
    have hk_le := htail k hk'.2
    have hdiff : 0 ≤ g k - g (k - 1) := sub_nonneg.2 (by
      have := hgM (k - 1); rwa [show k - 1 + 1 = k by omega] at this)
    calc (cL : ℚ) * ((∑ j ∈ range (12 - k), (L.getD (k + j) 0 : ℚ)) * (g k - g (k - 1)))
        = ((cL : ℚ) * ∑ j ∈ range (12 - k), (L.getD (k + j) 0 : ℚ)) * (g k - g (k - 1)) := by ring
      _ ≤ ((cR : ℚ) * ∑ j ∈ range (12 - k), (R.getD (k + j) 0 : ℚ)) * (g k - g (k - 1)) :=
          mul_le_mul_of_nonneg_right hk_le hdiff
      _ = _ := by ring

private theorem dot2_9_symm_eq (K : List (List ℕ)) {M : ℕ → ℕ → ℚ} (hM : Symm2 M) :
    dot2_9 K M = ∑ a ∈ range 9, (((K.getD a []).getD a 0 : ℚ) * M a a +
      ∑ b ∈ Ico (a + 1) 9, (((K.getD a []).getD b 0 : ℚ) + ((K.getD b []).getD a 0 : ℚ)) * M a b) := by
  have hsplit : ∀ a ∈ range 9, (∑ b ∈ range 9, ((K.getD a []).getD b 0 : ℚ) * M a b) =
      (∑ b ∈ range a, ((K.getD a []).getD b 0 : ℚ) * M a b) +
        ((K.getD a []).getD a 0 : ℚ) * M a a +
        ∑ b ∈ Ico (a + 1) 9, ((K.getD a []).getD b 0 : ℚ) * M a b := by
    intro a ha
    have ha9 := Finset.mem_range.1 ha
    have e1 : range 9 = range (a + 1) ∪ Ico (a + 1) 9 := by
      ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (range (a + 1)) (Ico (a + 1) 9) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
    rw [e1, Finset.sum_union hdisj, Finset.sum_range_succ]
  have hlow : (∑ a ∈ range 9, ∑ b ∈ range a, ((K.getD a []).getD b 0 : ℚ) * M a b) =
      ∑ a ∈ range 9, ∑ b ∈ Ico (a + 1) 9, ((K.getD b []).getD a 0 : ℚ) * M a b := by
    have hs1 : (∑ a ∈ range 9, ∑ b ∈ range a, ((K.getD a []).getD b 0 : ℚ) * M a b) =
        ∑ p ∈ (range 9 ×ˢ range 9).filter (fun p => p.2 < p.1), ((K.getD p.1 []).getD p.2 0 : ℚ) * M p.1 p.2 := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext b; simp only [Finset.mem_filter, Finset.mem_range]; have := Finset.mem_range.1 ha; omega
    have hs2 : (∑ a ∈ range 9, ∑ b ∈ Ico (a + 1) 9, ((K.getD b []).getD a 0 : ℚ) * M a b) =
        ∑ p ∈ (range 9 ×ˢ range 9).filter (fun p => p.1 < p.2), ((K.getD p.2 []).getD p.1 0 : ℚ) * M p.1 p.2 := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext b; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hs1, hs2]
    refine Finset.sum_bij (fun p _ => (p.2, p.1))
      (fun p hp => by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢; tauto)
      (fun p1 _ p2 _ h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
      (fun q hq => ⟨(q.2, q.1), by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢; tauto, rfl⟩)
      (fun p _ => by simp [hM p.1 p.2])
  unfold dot2_9
  calc ∑ a ∈ range 9, ∑ b ∈ range 9, ((K.getD a []).getD b 0 : ℚ) * M a b
      = ∑ a ∈ range 9, ((∑ b ∈ range a, ((K.getD a []).getD b 0 : ℚ) * M a b) +
          ((K.getD a []).getD a 0 : ℚ) * M a a +
          ∑ b ∈ Ico (a + 1) 9, ((K.getD a []).getD b 0 : ℚ) * M a b) :=
        Finset.sum_congr rfl hsplit
    _ = (∑ a ∈ range 9, ∑ b ∈ range a, ((K.getD a []).getD b 0 : ℚ) * M a b) +
          (∑ a ∈ range 9, ((K.getD a []).getD a 0 : ℚ) * M a a) +
          ∑ a ∈ range 9, ∑ b ∈ Ico (a + 1) 9, ((K.getD a []).getD b 0 : ℚ) * M a b := by
        simp only [Finset.sum_add_distrib]
    _ = (∑ a ∈ range 9, ((K.getD a []).getD a 0 : ℚ) * M a a) +
          ((∑ a ∈ range 9, ∑ b ∈ Ico (a + 1) 9, ((K.getD a []).getD b 0 : ℚ) * M a b) +
           ∑ a ∈ range 9, ∑ b ∈ Ico (a + 1) 9, ((K.getD b []).getD a 0 : ℚ) * M a b) := by
        rw [hlow]; ring
    _ = (∑ a ∈ range 9, ((K.getD a []).getD a 0 : ℚ) * M a a) +
          ∑ a ∈ range 9, ∑ b ∈ Ico (a + 1) 9,
            (((K.getD a []).getD b 0 : ℚ) + ((K.getD b []).getD a 0 : ℚ)) * M a b := by
        congr 1; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ => by ring
    _ = _ := by rw [← Finset.sum_add_distrib]

theorem chk2D_all_le_of_symm {cL cR : ℕ} {L R : List (List ℕ)} (h : chk2D_all cL L cR R = true)
    {M : ℕ → ℕ → ℚ} (hM0 : ∀ a b, 0 ≤ M a b) (hMS : Symm2 M) :
    (cL : ℚ) * dot2_9 L M ≤ (cR : ℚ) * dot2_9 R M := by
  have hcell : ∀ a < 9, ∀ j < 9 - a,
      (cL : ℚ) * (if a = a + j then ((L.getD a []).getD a 0 : ℚ)
          else ((L.getD a []).getD (a + j) 0 : ℚ) + ((L.getD (a + j) []).getD a 0 : ℚ)) ≤
        (cR : ℚ) * (if a = a + j then ((R.getD a []).getD a 0 : ℚ)
          else ((R.getD a []).getD (a + j) 0 : ℚ) + ((R.getD (a + j) []).getD a 0 : ℚ)) := by
    intro a ha j hj
    have hnat0 := List.all_eq_true.1 (List.all_eq_true.1 h a (List.mem_range.2 ha)) j (List.mem_range.2 hj)
    have hnat := of_decide_eq_true hnat0
    by_cases heq : a = a + j
    · have hj0 : j = 0 := by omega
      subst hj0
      simp only [Nat.add_zero, beq_self_eq_true, ↓reduceIte] at hnat ⊢
      exact_mod_cast hnat
    · have hbeq : (a == a + j) = false := beq_false_of_ne heq
      simp only [heq, hbeq, ↓reduceIte] at hnat ⊢
      exact_mod_cast hnat
  rw [dot2_9_symm_eq L hMS, dot2_9_symm_eq R hMS, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  have ha9 := Finset.mem_range.1 ha
  rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add ?_ (Finset.sum_le_sum fun b hb => ?_)
  · have h0 := hcell a ha9 0 (by omega)
    simp only [Nat.add_zero, ↓reduceIte] at h0
    exact mul_le_mul_of_nonneg_right h0 (hM0 a a)
  · have hb' : a + 1 ≤ b ∧ b < 9 := Finset.mem_Ico.1 hb
    have hj := hcell a ha9 (b - a) (by omega)
    rw [show a + (b - a) = b by omega] at hj
    simp only [if_neg (by omega : a ≠ b)] at hj
    calc (cL : ℚ) * ((((L.getD a []).getD b 0 : ℚ) + ((L.getD b []).getD a 0 : ℚ)) * M a b)
        = ((cL : ℚ) * (((L.getD a []).getD b 0 : ℚ) + ((L.getD b []).getD a 0 : ℚ))) * M a b := by ring
      _ ≤ ((cR : ℚ) * (((R.getD a []).getD b 0 : ℚ) + ((R.getD b []).getD a 0 : ℚ))) * M a b :=
          mul_le_mul_of_nonneg_right hj (hM0 a b)
      _ = _ := by ring

/-! ### Verified `q ≥ 38` kernel domination inequalities (`decide +kernel`) -/

def kTdsH : List (List ℕ) :=
  [[0, 1, 3, 15, 20, 25, 0],
   [0, 2, 13, 18, 24, 0],
   [0, 12, 17, 22, 0],
   [10, 15, 21, 0],
   [14, 19, 0],
   [18, 0],
   [0]]

def kTdsV : List (List ℕ) :=
  [[0, 6, 5, 4, 3, 2, 1],
   [0, 6, 5, 4, 4, 3],
   [0, 5, 6, 6, 6],
   [0, 9, 8, 8],
   [0, 13, 12],
   [0, 17],
   [0]]

theorem tk_vs_mono_ok :
    ((List.range' 1 9).all fun n =>
      chk1D 1 (step1T 127 (pad12 (tkD180_S2_4.getD n []))) 4 (pad12 (tkD180_S2_4.getD (n + 1) [])) &&
      chk2D_all 1 (step2T 126 (pad9 (tkD180_SJts.getD n []))) 4 (pad9 (tkD180_SJts.getD (n + 1) [])) &&
      chk2D_all 1 (step2T 126 (pad9 (tkD180_SJtd.getD n []))) 4 (pad9 (tkD180_SJtd.getD (n + 1) []))) = true ∧
    chk1D 1 (pad12 (tkD180_S2_4.getD 10 [])) (4 * B96) (iter (step1T 31) 10 e0_12) = true ∧
    chk2D_all 1 (pad9 (tkD180_SJts.getD 10 [])) (28 * B96) (iter (step2T 30) 10 e00_9) = true ∧
    chk2D_all 1 (pad9 (tkD180_SJtd.getD 10 [])) (96 * B96) (iter (step2T 30) 10 e00_9) = true := by decide +kernel

theorem tk_vts_tri_ok :
    ((List.range 7).all fun i => (List.range (7 - i)).all fun j =>
      (if j + 1 < 7 - i then
        chk1D 1 (step1T 127 (pad12 ((tkD180_M_tri.getD i []).getD j []))) 4 (pad12 ((tkD180_M_tri.getD i []).getD (j + 1) [])) &&
        chk2D_all 1 (step2T 126 (pad9 ((tkD180_Xts_tri.getD i []).getD j []))) 4 (pad9 ((tkD180_Xts_tri.getD i []).getD (j + 1) [])) &&
        chk2D_all 1 (step2T 126 (pad9 ((tkD180_Xtd_tri.getD i []).getD j []))) 4 (pad9 ((tkD180_Xtd_tri.getD i []).getD (j + 1) []))
      else true) &&
      (if i + 1 < 7 && 0 < j then
        chk1D 1 (step1T 127 (pad12 ((tkD180_M_tri.getD i []).getD j []))) 4 (pad12 ((tkD180_M_tri.getD (i + 1) []).getD (j - 1) [])) &&
        chk2D_all 1 (step2T 126 (pad9 ((tkD180_Xts_tri.getD i []).getD j []))) 4 (pad9 ((tkD180_Xts_tri.getD (i + 1) []).getD (j - 1) [])) &&
        chk2D_all 1 (step2T 126 (pad9 ((tkD180_Xtd_tri.getD i []).getD j []))) 4 (pad9 ((tkD180_Xtd_tri.getD (i + 1) []).getD (j - 1) []))
      else true)) = true := by decide +kernel

theorem tk_vts_b8_ok :
    ((List.range 7).all fun i =>
      let n1 := i + 1; let j := 7 - n1
      chk1D 1 (pad12 ((tkD180_M_tri.getD i []).getD j [])) B96 (iter (step1T 31) 7 (pad12 (tkD180_S1a_1.getD n1 []))) &&
      chk2D_all 1 (pad9 ((tkD180_Xts_tri.getD i []).getD j [])) B96 (iter (step2T 30) 7 (pad9_10 (tkD180_XAs.getD n1 []))) &&
      chk2D_all 1 (pad9 ((tkD180_Xtd_tri.getD i []).getD j [])) B96 (iter (step2T 30) 7 (pad9_10 (tkD180_XAd.getD n1 [])))) = true ∧
    ((List.range' 1 6).all fun n1 =>
      chk1D 1 (step1T 31 (pad12 (tkD180_S1a_1.getD n1 []))) 1 (pad12 (tkD180_S1a_1.getD (n1 + 1) [])) &&
      chk2D_all 1 (step2T 30 (pad9_10 (tkD180_XAs.getD n1 []))) 1 (pad9_10 (tkD180_XAs.getD (n1 + 1) [])) &&
      chk2D_all 1 (step2T 30 (pad9_10 (tkD180_XAd.getD n1 []))) 1 (pad9_10 (tkD180_XAd.getD (n1 + 1) []))) = true ∧
    (chk1D 1 (pad12 (tkD180_S1a_1.getD 7 [])) (4 * B96) (iter (step1T 31) 7 e0_12) &&
     chk2D_all 1 (pad9_10 (tkD180_XAs.getD 7 [])) (28 * B96) (iter (step2T 30) 7 e00_9) &&
     chk2D_all 1 (pad9_10 (tkD180_XAd.getD 7 [])) (96 * B96) (iter (step2T 30) 7 e00_9)) = true := by decide +kernel

theorem tk_vtd_tri_12_ok :
    ((List.range 7).all fun i => (List.range (7 - i)).all fun j =>
      let pL := iter (step2T 30) 12 (pad9 ((tkD180_P11_tri.getD i []).getD j []))
      let pR_h := iter (step2T 30) 12 (pad9 ((tkD180_P11_tri.getD i []).getD (j + 1) []))
      let pR_v := iter (step2T 30) 12 (pad9 ((tkD180_P11_tri.getD (i + 1) []).getD (j - 1) []))
      (if j + 1 < 7 - i then chk2D_all 8 (step2T 122 pL) 31 pR_h else true) &&
      (if i + 1 < 7 && 0 < j then chk2D_all 8 (step2T 122 pL) 31 pR_v else true)) = true := by decide +kernel

theorem tk_tds_bounds_ok :
    ((List.range 7).all fun i => (List.range (7 - i)).all fun j =>
      let rem := 2 * (i + 1) + j
      let m := 38 - (rem + 1)
      (if j + 1 < 7 - i then (kTdsH.getD i []).getD j 99 ≤ m else true) &&
      (if i + 1 < 7 && 0 < j then (kTdsV.getD i []).getD j 99 ≤ m else true)) = true := by decide

theorem tk_tds_tri_ok :
    ((List.range 7).all fun i => (List.range (7 - i)).all fun j =>
      let kh := (kTdsH.getD i []).getD j 0
      let kv := (kTdsV.getD i []).getD j 0
      let okH := if j + 1 < 7 - i then
        chk2D_all 1 (iter (step2T 30) (kh + 1) (pad9 ((tkD180_P11_tri.getD i []).getD j [])))
          1 (iter (step2T 30) kh (pad9 ((tkD180_P11_tri.getD i []).getD (j + 1) [])))
      else true
      let okV := if i + 1 < 7 && 0 < j then
        chk2D_all 1 (iter (step2T 30) (kv + 1) (pad9 ((tkD180_P11_tri.getD i []).getD j [])))
          1 (iter (step2T 30) kv (pad9 ((tkD180_P11_tri.getD (i + 1) []).getD (j - 1) [])))
      else true
      okH && okV) = true := by decide +kernel

def kS1B8 : List ℕ := [0, 1, 4, 6, 17, 23, 29]

theorem tk_s1b8_bounds_ok :
    ((List.range' 1 6).all fun n1 => n1 + 1 + kS1B8.getD n1 99 ≤ 38) = true := by decide

theorem tk_vtd_b8_ok :
    ((List.range 7).all fun i =>
      let n1 := i + 1; let j := 7 - n1
      chk2D_all 1 (pad9 ((tkD180_P11_tri.getD i []).getD j [])) B96 (iter (step2T 30) 7 (s1Mat n1))) = true ∧
    ((List.range' 1 6).all fun n1 =>
      let k := kS1B8.getD n1 0
      chk2D_all 1 (iter (step2T 30) (k + 1) (s1Mat n1)) 1 (iter (step2T 30) k (s1Mat (n1 + 1)))) = true ∧
    chk2D_all 1 (s1Mat 7) B96 (iter (step2T 30) 7 e00_9) = true := by decide +kernel

end ShrincsGolfCandidate.RhoB2
