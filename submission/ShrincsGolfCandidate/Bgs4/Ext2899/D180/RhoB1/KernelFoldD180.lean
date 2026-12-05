import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFoldEvalA
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFoldEvalM
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFoldEvalK
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFoldEvalX1
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFoldEvalX2
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.F2Cert
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.F3Cert
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.JCert
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal_D180

/-!
# RHO-B1 · `9L5` Butterfly transition kernels are sound for the certified codebook tables

`certTab : Tab ℚ` holds the exact local tables at scale `2^96`, read off the codebook
(`ieLocalSum`, `ieF2Sum`, `ieJSum`, `ieF3Sum` over `BGS_NK = 2300`, non-target factor `31`/`30`) inside the
certified ranges (`f`: `v ≤ 3`; `f2`: `v ≤ 4`; `J`: `v1 + v2 ≤ 4`; `F3`: `v + x ≤ 3`; `n ≤ 10`), and
the clamp `2^96` (`= 1`) outside them.

`tkD180_sound` certifies all 11 arrays of `RhoKernelsD180` (`tkD180_S1_1`, `tkD180_S1a_1`, `tkD180_S2_4`,
`tkD180_SJts`, `tkD180_SJtd`, `tkD180_M_tri`, `tkD180_P11_tri`, `tkD180_Xts_tri`, `tkD180_Xtd_tri`,
`tkD180_XAs`, `tkD180_XAd`). Kernel-checked, standard axioms only.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFold

open ShrincsGolfCandidate.Bgs4.Ext2899.D180 ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
open ShrincsGolfCandidate.Fable.T1.BgsRhoTables ShrincsGolfCandidate.Fable.T1.RhoKernelsD180

/-! ### 1. Certified local table inequalities (`f`, `f2`, `J`, `F3` at `BGS_NK = 2300`, `31`/`30`) -/

theorem pairs_index' (m v : Nat) (hm : 1 ≤ m) (hm10 : m ≤ 10) (hv : 1 ≤ v) (hv3 : v ≤ 3) (hvm : v ≤ m) :
    ∃ i, i < 27 ∧ PAIRS.getD i (0, 0) = (m, v) := by
  refine ⟨if m = 1 then 0 else if m = 2 then v else 3 * (m - 3) + 2 + v, ?_, ?_⟩ <;>
    interval_cases m <;> interval_cases v <;> first | omega | decide

theorem exactNum_le_fLit (i : Nat) (hi : i < 27) :
    exactNum.getD i 0 * 2 ^ 96 ≤
      (fLit (PAIRS.getD i (0, 0)).1 (PAIRS.getD i (0, 0)).2 : Int) *
        ((BGS_NK : Int) ^ ((PAIRS.getD i (0, 0)).1 + 1) * 31 ^ ((PAIRS.getD i (0, 0)).1 - (PAIRS.getD i (0, 0)).2)) := by
  interval_cases i <;> decide +kernel

theorem exactNum_nonneg (i : Nat) (hi : i < 27) : 0 ≤ exactNum.getD i 0 := by
  interval_cases i <;> decide +kernel

theorem ieLocalSum_le_fLit (m v : Nat) (hm : 1 ≤ m) (hm10 : m ≤ 10) (hv : 1 ≤ v) (hv3 : v ≤ 3) (hvm : v ≤ m) :
    (ieLocalSum m v : ℚ) / ((BGS_NK : ℚ) ^ (m + 1) * (31 : ℚ) ^ (m - v)) ≤ (fLit m v : ℚ) / 2 ^ 96 := by
  obtain ⟨i, hi, hpi⟩ := pairs_index' m v hm hm10 hv hv3 hvm
  have he := ieLocalSum_eq_exactNum i hi
  have hb := exactNum_le_fLit i hi
  rw [hpi] at he hb
  simp only at he hb
  rw [he]
  have hden1 : (0 : ℚ) < (BGS_NK : ℚ) ^ (m + 1) * (31 : ℚ) ^ (m - v) := by unfold BGS_NK; positivity
  rw [div_le_div_iff₀ hden1 (by positivity)]
  have hq : ((exactNum.getD i 0 * 2 ^ 96 : Int) : ℚ) ≤
      (((fLit m v : Int) * ((BGS_NK : Int) ^ (m + 1) * 31 ^ (m - v)) : Int) : ℚ) := by exact_mod_cast hb
  push_cast at hq ⊢
  linarith

theorem ieLocalSum_nonneg (m v : Nat) (hm : 1 ≤ m) (hm10 : m ≤ 10) (hv : 1 ≤ v) (hv3 : v ≤ 3) (hvm : v ≤ m) :
    0 ≤ ieLocalSum m v := by
  obtain ⟨i, hi, hpi⟩ := pairs_index' m v hm hm10 hv hv3 hvm
  have he := ieLocalSum_eq_exactNum i hi
  rw [hpi] at he; simp only at he
  rw [he]; exact exactNum_nonneg i hi

theorem f2Num_le_all :
    ∀ (m : Fin 11) (v : Fin 5), 1 ≤ m.val → 1 ≤ v.val → v.val ≤ m.val →
      f2Num m.val v.val * 2 ^ 96 ≤
        (f2Lit m.val v.val : Int) * ((BGS_NK : Int) ^ (m.val + 2) * 31 ^ (m.val - v.val)) := by
  decide +kernel

theorem f2Num_nonneg_all :
    ∀ (m : Fin 11) (v : Fin 5), 1 ≤ m.val → 1 ≤ v.val → v.val ≤ m.val → 0 ≤ f2Num m.val v.val := by
  decide +kernel

theorem ieF2Sum_le_f2Lit (m v : Nat) (hv : 1 ≤ v) (hv4 : v ≤ 4) (hvm : v ≤ m) (hm10 : m ≤ 10) :
    (ieF2Sum m v : ℚ) / ((BGS_NK : ℚ) ^ (m + 2) * (31 : ℚ) ^ (m - v)) ≤ (f2Lit m v : ℚ) / 2 ^ 96 := by
  have hm1 : 1 ≤ m := by omega
  have hveq : f2Num m v = ieF2Sum m v := f2Num_eq_ieF2Sum hm1 hm10 hv (by omega)
  have hb := f2Num_le_all ⟨m, by omega⟩ ⟨v, by omega⟩ hm1 hv hvm
  dsimp only at hb
  rw [← hveq]
  have hden1 : (0 : ℚ) < (BGS_NK : ℚ) ^ (m + 2) * (31 : ℚ) ^ (m - v) := by unfold BGS_NK; positivity
  rw [div_le_div_iff₀ hden1 (by positivity)]
  have hq : ((f2Num m v * 2 ^ 96 : Int) : ℚ) ≤
      (((f2Lit m v : Int) * ((BGS_NK : Int) ^ (m + 2) * 31 ^ (m - v)) : Int) : ℚ) := by exact_mod_cast hb
  push_cast at hq ⊢
  linarith

theorem ieF2Sum_nonneg (m v : Nat) (hv : 1 ≤ v) (hv4 : v ≤ 4) (hvm : v ≤ m) (hm10 : m ≤ 10) :
    0 ≤ ieF2Sum m v := by
  have hm1 : 1 ≤ m := by omega
  have hveq : f2Num m v = ieF2Sum m v := f2Num_eq_ieF2Sum hm1 hm10 hv (by omega)
  rw [← hveq]
  exact f2Num_nonneg_all ⟨m, by omega⟩ ⟨v, by omega⟩ hm1 hv hvm

theorem jNum_le_all :
    ∀ (d : Fin 5) (m : Fin 11) (v1 v2 : Fin 4),
      1 ≤ v1.val → 1 ≤ v2.val → v1.val + v2.val ≤ 4 → v1.val + v2.val ≤ m.val →
      jNum m.val v1.val v2.val d * 2 ^ 96 ≤
        (jLit m.val v1.val v2.val d.val : Int) *
          ((BGS_NK : Int) ^ (m.val + 2) * 30 ^ (m.val - v1.val - v2.val)) := by
  decide +kernel

theorem jNum_nonneg_all :
    ∀ (d : Fin 5) (m : Fin 11) (v1 v2 : Fin 4),
      1 ≤ v1.val → 1 ≤ v2.val → v1.val + v2.val ≤ 4 → v1.val + v2.val ≤ m.val →
      0 ≤ jNum m.val v1.val v2.val d := by
  decide +kernel

theorem ieJSum_le_jLit (m v1 v2 : Nat) (d : Fin 5)
    (hv1 : 1 ≤ v1) (hv2 : 1 ≤ v2) (hv : v1 + v2 ≤ 4) (hvm : v1 + v2 ≤ m) (hm10 : m ≤ 10) :
    (ieJSum m v1 v2 d : ℚ) / ((BGS_NK : ℚ) ^ (m + 2) * (30 : ℚ) ^ (m - v1 - v2)) ≤
      (jLit m v1 v2 d.val : ℚ) / 2 ^ 96 := by
  have hveq : jNum m v1 v2 d = ieJSum m v1 v2 d := jNum_eq_ieJSum hv1 hv2 hv hvm hm10
  have hb := jNum_le_all d ⟨m, by omega⟩ ⟨v1, by omega⟩ ⟨v2, by omega⟩ hv1 hv2 hv hvm
  dsimp only at hb
  rw [← hveq]
  have hden1 : (0 : ℚ) < (BGS_NK : ℚ) ^ (m + 2) * (30 : ℚ) ^ (m - v1 - v2) := by unfold BGS_NK; positivity
  rw [div_le_div_iff₀ hden1 (by positivity)]
  have hq : ((jNum m v1 v2 d * 2 ^ 96 : Int) : ℚ) ≤
      (((jLit m v1 v2 d.val : Int) * ((BGS_NK : Int) ^ (m + 2) * 30 ^ (m - v1 - v2)) : Int) : ℚ) := by
    exact_mod_cast hb
  push_cast at hq ⊢
  linarith

theorem ieJSum_nonneg (m v1 v2 : Nat) (d : Fin 5)
    (hv1 : 1 ≤ v1) (hv2 : 1 ≤ v2) (hv : v1 + v2 ≤ 4) (hvm : v1 + v2 ≤ m) (hm10 : m ≤ 10) :
    0 ≤ ieJSum m v1 v2 d := by
  have hveq : jNum m v1 v2 d = ieJSum m v1 v2 d := jNum_eq_ieJSum hv1 hv2 hv hvm hm10
  rw [← hveq]
  exact jNum_nonneg_all d ⟨m, by omega⟩ ⟨v1, by omega⟩ ⟨v2, by omega⟩ hv1 hv2 hv hvm

theorem f3Num_le_all :
    ∀ (d : Fin 5) (m : Fin 11) (v : Fin 4) (x : Fin 3),
      1 ≤ v.val → v.val + x.val ≤ 3 → v.val + x.val ≤ m.val →
      f3Num m.val v.val x.val d * 2 ^ 96 ≤
        (f3Lit m.val v.val x.val d.val : Int) *
          ((BGS_NK : Int) ^ (m.val + 1) * 30 ^ (m.val - v.val - x.val)) := by
  decide +kernel

theorem f3Num_nonneg_all :
    ∀ (d : Fin 5) (m : Fin 11) (v : Fin 4) (x : Fin 3),
      1 ≤ v.val → v.val + x.val ≤ 3 → v.val + x.val ≤ m.val →
      0 ≤ f3Num m.val v.val x.val d := by
  decide +kernel

theorem ieF3Sum_le_f3Lit (m v x : Nat) (d : Fin 5)
    (hv : 1 ≤ v) (hvx : v + x ≤ 3) (hvm : v + x ≤ m) (hm10 : m ≤ 10) :
    (ieF3Sum m v x d : ℚ) / ((BGS_NK : ℚ) ^ (m + 1) * (30 : ℚ) ^ (m - v - x)) ≤
      (f3Lit m v x d.val : ℚ) / 2 ^ 96 := by
  have hveq : f3Num m v x d = ieF3Sum m v x d := f3Num_eq_ieF3Sum hm10 hv hvm hvx
  have hb := f3Num_le_all d ⟨m, by omega⟩ ⟨v, by omega⟩ ⟨x, by omega⟩ hv hvx hvm
  dsimp only at hb
  rw [← hveq]
  have hden1 : (0 : ℚ) < (BGS_NK : ℚ) ^ (m + 1) * (30 : ℚ) ^ (m - v - x) := by unfold BGS_NK; positivity
  rw [div_le_div_iff₀ hden1 (by positivity)]
  have hq : ((f3Num m v x d * 2 ^ 96 : Int) : ℚ) ≤
      (((f3Lit m v x d.val : Int) * ((BGS_NK : Int) ^ (m + 1) * 30 ^ (m - v - x)) : Int) : ℚ) := by
    exact_mod_cast hb
  push_cast at hq ⊢
  linarith

theorem ieF3Sum_nonneg (m v x : Nat) (d : Fin 5)
    (hv : 1 ≤ v) (hvx : v + x ≤ 3) (hvm : v + x ≤ m) (hm10 : m ≤ 10) :
    0 ≤ ieF3Sum m v x d := by
  have hveq : f3Num m v x d = ieF3Sum m v x d := f3Num_eq_ieF3Sum hm10 hv hvm hvx
  rw [← hveq]
  exact f3Num_nonneg_all d ⟨m, by omega⟩ ⟨v, by omega⟩ ⟨x, by omega⟩ hv hvx hvm

/-! ### 2. Dense literal copies `jA` and `f3A` -/

set_option maxRecDepth 100000 in
theorem jA_ok : (List.range 11).all (fun n => (List.range 4).all fun v1 => (List.range 4).all fun v2 =>
    (List.range 5).all fun d => !(decide (1 ≤ v1 ∧ 1 ≤ v2 ∧ v1 + v2 ≤ 4 ∧ v1 + v2 ≤ n)) ||
      decide ((((jA.getD n []).getD v1 []).getD v2 []).getD d 0 = jLit n v1 v2 d)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem f3A_ok : (List.range 11).all (fun n => (List.range 4).all fun v => (List.range 3).all fun x =>
    (List.range 5).all fun d => !(decide (1 ≤ v ∧ v + x ≤ 3 ∧ v + x ≤ n)) ||
      decide ((((f3A.getD n []).getD v []).getD x []).getD d 0 = f3Lit n v x d)) = true := by
  decide +kernel

theorem jA_get (n v1 v2 d : Nat) (h : 1 ≤ v1 ∧ 1 ≤ v2 ∧ v1 + v2 ≤ 4 ∧ v1 + v2 ≤ n ∧ n ≤ 10 ∧ d < 5) :
    (((jA.getD n []).getD v1 []).getD v2 []).getD d 0 = jLit n v1 v2 d := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hc := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp jA_ok n
    (List.mem_range.mpr (by omega))) v1 (List.mem_range.mpr (by omega))) v2 (List.mem_range.mpr (by omega)))
    d (List.mem_range.mpr h6)
  have hin : decide (1 ≤ v1 ∧ 1 ≤ v2 ∧ v1 + v2 ≤ 4 ∧ v1 + v2 ≤ n) = true := by
    simp only [decide_eq_true_eq]; exact ⟨h1, h2, h3, h4⟩
  simp only [hin, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc
  exact hc

theorem f3A_get (n v x d : Nat) (h : 1 ≤ v ∧ v + x ≤ 3 ∧ v + x ≤ n ∧ n ≤ 10 ∧ d < 5) :
    (((f3A.getD n []).getD v []).getD x []).getD d 0 = f3Lit n v x d := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hc := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp f3A_ok n
    (List.mem_range.mpr (by omega))) v (List.mem_range.mpr (by omega))) x (List.mem_range.mpr (by omega)))
    d (List.mem_range.mpr h5)
  have hin : decide (1 ≤ v ∧ v + x ≤ 3 ∧ v + x ≤ n) = true := by
    simp only [decide_eq_true_eq]; exact ⟨h1, h2, h3⟩
  simp only [hin, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc
  exact hc

/-! ### 3. Exact semantic `certTab` and `tabRel` -/

noncomputable def certTab : Tab ℚ where
  f n v := if 1 ≤ v ∧ v ≤ 3 ∧ v ≤ n ∧ n ≤ 10 then
    2 ^ 96 * ((ieLocalSum n v : ℚ) / ((BGS_NK : ℚ) ^ (n + 1) * 31 ^ (n - v))) else 2 ^ 96
  f2 n v := if 1 ≤ v ∧ v ≤ 4 ∧ v ≤ n ∧ n ≤ 10 then
    2 ^ 96 * ((ieF2Sum n v : ℚ) / ((BGS_NK : ℚ) ^ (n + 2) * 31 ^ (n - v))) else 2 ^ 96
  j n v1 v2 d := if h : 1 ≤ v1 ∧ 1 ≤ v2 ∧ v1 + v2 ≤ 4 ∧ v1 + v2 ≤ n ∧ n ≤ 10 ∧ d < 5 then
    2 ^ 96 * ((ieJSum n v1 v2 ⟨d, h.2.2.2.2.2⟩ : ℚ) / ((BGS_NK : ℚ) ^ (n + 2) * 30 ^ (n - v1 - v2))) else 2 ^ 96
  f3 n v x d := if h : 1 ≤ v ∧ v + x ≤ 3 ∧ v + x ≤ n ∧ n ≤ 10 ∧ d < 5 then
    2 ^ 96 * ((ieF3Sum n v x ⟨d, h.2.2.2.2⟩ : ℚ) / ((BGS_NK : ℚ) ^ (n + 1) * 30 ^ (n - v - x))) else 2 ^ 96

theorem ql_of (S : Int) (den : ℚ) (L : Nat) (hden : 0 < den) (hS : 0 ≤ S) (hb : (S : ℚ) / den ≤ (L : ℚ) / 2 ^ 96) :
    QL (2 ^ 96 * ((S : ℚ) / den)) L := by
  have h2 : (0 : ℚ) < 2 ^ 96 := by positivity
  refine ⟨mul_nonneg h2.le (div_nonneg (by exact_mod_cast hS) hden.le), ?_⟩
  calc 2 ^ 96 * ((S : ℚ) / den) ≤ 2 ^ 96 * ((L : ℚ) / 2 ^ 96) := mul_le_mul_of_nonneg_left hb h2.le
    _ = (L : ℚ) := by field_simp

theorem ql_clamp : QL (2 ^ 96) (2 ^ 96) := ⟨by positivity, by push_cast; exact le_refl _⟩

theorem tabRel : TabRel QL certTab litTab where
  f n v := by
    show QL (if 1 ≤ v ∧ v ≤ 3 ∧ v ≤ n ∧ n ≤ 10 then _ else _) (if 1 ≤ v ∧ v ≤ 3 ∧ v ≤ n ∧ n ≤ 10 then _ else _)
    split_ifs with h
    · obtain ⟨h1, h2, h3, h4⟩ := h
      exact ql_of _ _ (fLit n v) (by unfold BGS_NK; positivity) (ieLocalSum_nonneg n v (by omega) h4 h1 h2 h3)
        (ieLocalSum_le_fLit n v (by omega) h4 h1 h2 h3)
    · exact ql_clamp
  f2 n v := by
    show QL (if 1 ≤ v ∧ v ≤ 4 ∧ v ≤ n ∧ n ≤ 10 then _ else _) (if 1 ≤ v ∧ v ≤ 4 ∧ v ≤ n ∧ n ≤ 10 then _ else _)
    split_ifs with h
    · obtain ⟨h1, h2, h3, h4⟩ := h
      exact ql_of _ _ (f2Lit n v) (by unfold BGS_NK; positivity) (ieF2Sum_nonneg n v h1 h2 h3 h4)
        (ieF2Sum_le_f2Lit n v h1 h2 h3 h4)
    · exact ql_clamp
  j n v1 v2 d := by
    show QL (dite (1 ≤ v1 ∧ 1 ≤ v2 ∧ v1 + v2 ≤ 4 ∧ v1 + v2 ≤ n ∧ n ≤ 10 ∧ d < 5) _ _)
      (if 1 ≤ v1 ∧ 1 ≤ v2 ∧ v1 + v2 ≤ 4 ∧ v1 + v2 ≤ n ∧ n ≤ 10 ∧ d < 5 then _ else _)
    split_ifs with h
    · rw [jA_get n v1 v2 d h]
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      exact ql_of _ _ (jLit n v1 v2 d) (by unfold BGS_NK; positivity)
        (ieJSum_nonneg n v1 v2 ⟨d, h6⟩ h1 h2 h3 h4 h5) (ieJSum_le_jLit n v1 v2 ⟨d, h6⟩ h1 h2 h3 h4 h5)
    · exact ql_clamp
  f3 n v x d := by
    show QL (dite (1 ≤ v ∧ v + x ≤ 3 ∧ v + x ≤ n ∧ n ≤ 10 ∧ d < 5) _ _)
      (if 1 ≤ v ∧ v + x ≤ 3 ∧ v + x ≤ n ∧ n ≤ 10 ∧ d < 5 then _ else _)
    split_ifs with h
    · rw [f3A_get n v x d h]
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      exact ql_of _ _ (f3Lit n v x d) (by unfold BGS_NK; positivity)
        (ieF3Sum_nonneg n v x ⟨d, h5⟩ h1 h2 h3 h4) (ieF3Sum_le_f3Lit n v x ⟨d, h5⟩ h1 h2 h3 h4)
    · exact ql_clamp

/-! ### 4. Assembling the full `tkD180_sound` certificate across all 11 kernel arrays -/

theorem kXL_eq (d : Nat) (_hd : d < 5) (n : Nat) (_h1 : 1 ≤ n) (_h2 : n ≤ 7) :
    ∀ (_hd' : d ∈ List.range 5) (_hn' : 1 ≤ n ∧ n ≤ 7), kXL natOps litTab d n = kXF d n := by
  intro _hd' _hn'
  have hc := List.all_eq_true.mp (List.all_eq_true.mp kXT_ok d _hd') n (List.mem_range'_1.mpr ⟨_hn'.1, by omega⟩)
  simpa only [decide_eq_true_eq] using hc

theorem eXtsRow (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 7) :
    bXtsRowL natOps (kXL natOps litTab) n = bXtsRowL natOps kXF n :=
  bXrowGenL_congr natOps (List.range 3) (fun d => 2 ^ (4 - d)) _ _
    (fun d hd m hm1 hm2 => kXL_eq d (by rw [List.mem_range] at hd; omega) m hm1 hm2 (List.mem_range.mpr (by rw [List.mem_range] at hd; omega)) ⟨hm1, hm2⟩) n h1 h2

theorem eXtdRow (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 7) :
    bXtdRowL natOps (kXL natOps litTab) n = bXtdRowL natOps kXF n :=
  bXrowGenL_congr natOps (List.range 5) (fun d => wTd d * 2 ^ (4 - d)) _ _
    (fun d hd m hm1 hm2 => kXL_eq d (by rw [List.mem_range] at hd; omega) m hm1 hm2 hd ⟨hm1, hm2⟩) n h1 h2

theorem f2_eq {α β : Type} {Q : α → β → Prop} {a : List α} {b c : List β} (h : List.Forall₂ Q a b) (e : b = c) :
    List.Forall₂ Q a c := e ▸ h

private theorem tkXts_unfold :
    [tkD180_Xts_tri.getD 0 [], tkD180_Xts_tri.getD 1 [], tkD180_Xts_tri.getD 2 [], tkD180_Xts_tri.getD 3 [],
     tkD180_Xts_tri.getD 4 [], tkD180_Xts_tri.getD 5 [], tkD180_Xts_tri.getD 6 []] = tkD180_Xts_tri := rfl

private theorem tkXtd_unfold :
    [tkD180_Xtd_tri.getD 0 [], tkD180_Xtd_tri.getD 1 [], tkD180_Xtd_tri.getD 2 [], tkD180_Xtd_tri.getD 3 [],
     tkD180_Xtd_tri.getD 4 [], tkD180_Xtd_tri.getD 5 [], tkD180_Xtd_tri.getD 6 []] = tkD180_Xtd_tri := rfl

/-- **Soundness of the `9L5` Butterfly transition kernels** (`every entry, all 11 arrays`). -/
theorem tkD180_sound :
    List.Forall₂ (List.Forall₂ QL) (bS1_1 qOps certTab) tkD180_S1_1 ∧
    List.Forall₂ (List.Forall₂ QL) (bS1a_1 qOps certTab) tkD180_S1a_1 ∧
    List.Forall₂ (List.Forall₂ QL) (bS2_4 qOps certTab) tkD180_S2_4 ∧
    List.Forall₂ (List.Forall₂ (List.Forall₂ QL)) (bSJts qOps certTab) tkD180_SJts ∧
    List.Forall₂ (List.Forall₂ (List.Forall₂ QL)) (bSJtd qOps certTab) tkD180_SJtd ∧
    List.Forall₂ (List.Forall₂ (List.Forall₂ QL)) (bMtri qOps certTab) tkD180_M_tri ∧
    List.Forall₂ (List.Forall₂ (List.Forall₂ (List.Forall₂ QL))) (bP11tri qOps certTab) tkD180_P11_tri ∧
    List.Forall₂ (List.Forall₂ (List.Forall₂ (List.Forall₂ QL))) (bXtsTri qOps certTab) tkD180_Xts_tri ∧
    List.Forall₂ (List.Forall₂ (List.Forall₂ (List.Forall₂ QL))) (bXtdTri qOps certTab) tkD180_Xtd_tri ∧
    List.Forall₂ (List.Forall₂ (List.Forall₂ QL)) (bXAs qOps certTab) tkD180_XAs ∧
    List.Forall₂ (List.Forall₂ (List.Forall₂ QL)) (bXAd qOps certTab) tkD180_XAd := by
  have hO := qnat_rel
  have hT := tabRel
  refine ⟨f2_eq (bS1_1_rel hO hT) eS1_1, f2_eq (bS1a_1_rel hO hT) eS1a_1, f2_eq (bS2_4_rel hO hT) eS2_4,
    f2_eq (bSJts_rel hO hT) eSJts, f2_eq (bSJtd_rel hO hT) eSJtd, f2_eq (bMtri_rel hO hT) eMtri,
    f2_eq (bP11tri_rel hO hT) eP11tri, ?_, ?_, f2_eq (bXAs_rel hO hT) eXAs, f2_eq (bXAd_rel hO hT) eXAd⟩
  · have hXts : bXtsTri natOps litTab = tkD180_Xts_tri := by
      change (List.range' 1 7).map (fun n1 => bXtsRowL natOps (kXL natOps litTab) n1) = tkD180_Xts_tri
      rw [show List.range' 1 7 = [1, 2, 3, 4, 5, 6, 7] from rfl]
      simp only [List.map_cons, List.map_nil]
      rw [eXtsRow 1 (by omega) (by omega), eXtsRow 2 (by omega) (by omega), eXtsRow 3 (by omega) (by omega),
          eXtsRow 4 (by omega) (by omega), eXtsRow 5 (by omega) (by omega), eXtsRow 6 (by omega) (by omega),
          eXtsRow 7 (by omega) (by omega), eXtsRow_1, eXtsRow_2, eXtsRow_3, eXtsRow_4, eXtsRow_5, eXtsRow_6, eXtsRow_7]
      exact tkXts_unfold
    exact f2_eq (bXtsTri_rel hO hT) hXts
  · have hXtd : bXtdTri natOps litTab = tkD180_Xtd_tri := by
      change (List.range' 1 7).map (fun n1 => bXtdRowL natOps (kXL natOps litTab) n1) = tkD180_Xtd_tri
      rw [show List.range' 1 7 = [1, 2, 3, 4, 5, 6, 7] from rfl]
      simp only [List.map_cons, List.map_nil]
      rw [eXtdRow 1 (by omega) (by omega), eXtdRow 2 (by omega) (by omega), eXtdRow 3 (by omega) (by omega),
          eXtdRow 4 (by omega) (by omega), eXtdRow 5 (by omega) (by omega), eXtdRow 6 (by omega) (by omega),
          eXtdRow 7 (by omega) (by omega), eXtdRow_1, eXtdRow_2, eXtdRow_3, eXtdRow_4, eXtdRow_5, eXtdRow_6, eXtdRow_7]
      exact tkXtd_unfold
    exact f2_eq (bXtdTri_rel hO hT) hXtd

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFold
