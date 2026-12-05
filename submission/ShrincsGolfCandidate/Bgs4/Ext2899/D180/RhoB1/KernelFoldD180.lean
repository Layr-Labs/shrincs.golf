import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFoldEvalA
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFoldEvalM
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFoldEvalK
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFoldEvalX1
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFoldEvalX2
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFoldEvalX3
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFoldEvalX4
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFoldEvalX5
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.F2Cert
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.F3Cert
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.JCert
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal_D180

/-!
# RHO-B1 · the `d180` transition kernels are sound for the certified tables

`certTab : Tab ℚ` holds the exact local tables at scale `2^96`, read off the codebook
(`ieLocalSum`, `ieF2Sum`, `ieJSum`, `ieF3Sum` over their denominators) inside the certified ranges
(`f`: `v ≤ 3`; `f2`: `v ≤ 4`; `J`: `v1 + v2 ≤ 4`; `F3`: `v + x ≤ 3`; all with `n ≤ 10`), and the clamp
`2^96` (`= 1`) outside them, the convention `RhoKernelsD180` was folded with.

* `tabRel`: every entry of `certTab` is a nonnegative rational below the matching entry of the Fable T1
  literal tables `litTab` (`BgsRhoTables`).  Inputs: `ieF2Sum_le`, `ieF3Sum_le`, `ieJSum_le` (this package),
  `ieLocalSum_eq_exactNum` (EXT-4) and the `*_nonneg` lemmas.
* `fold_eq_*`: the fold of `litTab` (`KFold.lean`, the Lean mirror of `pair_exact.build_kernels` +
  `build_tkernels`) is exactly `tkD180`, field by field (`KFoldEval*.lean`, `decide +kernel`).
* `tkD180_sound`: hence every entry of every `tkD180` kernel list dominates the corresponding entry of the
  same fold applied to `certTab` (`KFold.fold_rel` with `QL x y := 0 ≤ x ∧ x ≤ y`).

Kernel-checked, standard axioms only.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFold

open ShrincsGolfCandidate.Bgs4.Ext2899.D180 ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
open ShrincsGolfCandidate.Fable.T1.BgsRhoTables ShrincsGolfCandidate.Fable.T1.PairDP

/-! ### 1. The `f` table against `fUbD180` (EXT-4 numerators) -/

/-- Fable T1 `f` literal (`2^96` scale). -/
def fLit (m v : Nat) : Nat := (fUbD180.getD m []).getD v 0

theorem pairs_index' (m v : Nat) (hm : 1 ≤ m) (hm8 : m ≤ 10) (hv : 1 ≤ v) (hv3 : v ≤ 3) (hvm : v ≤ m) :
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

/-- **Certified `f` table** against the Fable T1 literal: `f[m][v] ≤ fUbD180[m][v] / 2^96`. -/
theorem ieLocalSum_le_fLit (m v : Nat) (hm : 1 ≤ m) (hm8 : m ≤ 10) (hv : 1 ≤ v) (hv3 : v ≤ 3) (hvm : v ≤ m) :
    (ieLocalSum m v : ℚ) / ((BGS_NK : ℚ) ^ (m + 1) * (31 : ℚ) ^ (m - v)) ≤ (fLit m v : ℚ) / 2 ^ 96 := by
  obtain ⟨i, hi, hpi⟩ := pairs_index' m v hm hm8 hv hv3 hvm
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

theorem ieLocalSum_nonneg (m v : Nat) (hm : 1 ≤ m) (hm8 : m ≤ 10) (hv : 1 ≤ v) (hv3 : v ≤ 3) (hvm : v ≤ m) :
    0 ≤ ieLocalSum m v := by
  obtain ⟨i, hi, hpi⟩ := pairs_index' m v hm hm8 hv hv3 hvm
  have he := ieLocalSum_eq_exactNum i hi
  rw [hpi] at he
  simp only at he
  rw [he]; exact exactNum_nonneg i hi

/-! ### 2. The dense literal copies -/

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

/-! ### 3. The certified tables and the entrywise relation -/

/-- The certified local tables (scale `2^96`), clamped to `2^96` outside the certified ranges. -/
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
        (ieF2Sum_le n v h1 h2 h3 h4)
    · exact ql_clamp
  j n v1 v2 d := by
    show QL (dite (1 ≤ v1 ∧ 1 ≤ v2 ∧ v1 + v2 ≤ 4 ∧ v1 + v2 ≤ n ∧ n ≤ 10 ∧ d < 5) _ _)
      (if 1 ≤ v1 ∧ 1 ≤ v2 ∧ v1 + v2 ≤ 4 ∧ v1 + v2 ≤ n ∧ n ≤ 10 ∧ d < 5 then _ else _)
    split_ifs with h
    · rw [jA_get n v1 v2 d h]
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      exact ql_of _ _ (jLit n v1 v2 d) (by unfold BGS_NK; positivity)
        (ieJSum_nonneg n v1 v2 ⟨d, h6⟩ h1 h2 h3 h4 h5) (ieJSum_le n v1 v2 ⟨d, h6⟩ h1 h2 h3 h4 h5)
    · exact ql_clamp
  f3 n v x d := by
    show QL (dite (1 ≤ v ∧ v + x ≤ 3 ∧ v + x ≤ n ∧ n ≤ 10 ∧ d < 5) _ _)
      (if 1 ≤ v ∧ v + x ≤ 3 ∧ v + x ≤ n ∧ n ≤ 10 ∧ d < 5 then _ else _)
    split_ifs with h
    · rw [f3A_get n v x d h]
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      exact ql_of _ _ (f3Lit n v x d) (by unfold BGS_NK; positivity)
        (ieF3Sum_nonneg n v x ⟨d, h5⟩ h1 h2 h3 h4) (ieF3Sum_le n v x ⟨d, h5⟩ h1 h2 h3 h4)
    · exact ql_clamp

/-! ### 4. The fold of the literals is `tkD180` -/

theorem kXL_eq (d : Nat) (hd : d < 5) (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 10) : kXL natOps litTab d n = kXF d n := by
  have hc := List.all_eq_true.mp (List.all_eq_true.mp kXT_ok d (List.mem_range.mpr hd)) n
    (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simpa only [decide_eq_true_eq] using hc

theorem eXrow (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 10) : bXrow natOps litTab n = bXrowL natOps kXF n :=
  bXrowL_congr natOps _ _ kXL_eq n h1 h2

theorem f2_eq {β γ : Type} {Q : β → γ → Prop} {a : List β} {b c : List γ} (h : List.Forall₂ Q a b) (e : b = c) :
    List.Forall₂ Q a c := e ▸ h

/-- **Soundness of the `d180` transition kernels** (every entry, every kernel). -/
theorem tkD180_sound :
    List.Forall₂ (List.Forall₂ QL) (bS1 qOps certTab) tkD180.S1 ∧
    List.Forall₂ (List.Forall₂ QL) (bS2 qOps certTab) tkD180.S2 ∧
    List.Forall₂ (List.Forall₂ (List.Forall₂ QL)) (bSJ qOps certTab) tkD180.SJ ∧
    List.Forall₂ (List.Forall₂ (List.Forall₂ QL)) (bM qOps certTab) tkD180.M ∧
    List.Forall₂ (List.Forall₂ (List.Forall₂ (List.Forall₂ QL))) (bX qOps certTab) tkD180.X ∧
    List.Forall₂ (List.Forall₂ (List.Forall₂ QL)) (bXA qOps certTab) tkD180.XA ∧
    List.Forall₂ (List.Forall₂ (List.Forall₂ QL)) (bXB qOps certTab) tkD180.XB := by
  have hO := qnat_rel
  have hT := tabRel
  refine ⟨f2_eq (bS1_rel hO hT) eS1, f2_eq (bS2_rel hO hT) eS2, f2_eq (bSJ_rel hO hT) eSJ, ?_, ?_,
    f2_eq (bXA_rel hO hT) eXA, f2_eq (bXB_rel hO hT) eXB⟩
  · have hM : bM natOps litTab = tkD180.M := by
      unfold bM; rw [eM1, eM2, eM3, eM4, eM5, eM6, eM7, eM8, eM9, eM10]; rfl
    exact f2_eq (bM_rel hO hT) hM
  · have hX : bX natOps litTab = tkD180.X := by
      unfold bX
      rw [eXrow 1 (by omega) (by omega), eXrow 2 (by omega) (by omega), eXrow 3 (by omega) (by omega),
        eXrow 4 (by omega) (by omega), eXrow 5 (by omega) (by omega), eXrow 6 (by omega) (by omega),
        eXrow 7 (by omega) (by omega), eXrow 8 (by omega) (by omega), eXrow 9 (by omega) (by omega),
        eXrow 10 (by omega) (by omega), eXL1, eXL2, eXL3, eXL4, eXL5, eXL6, eXL7, eXL8, eXL9, eXL10]
      rfl
    exact f2_eq (bX_rel hO hT) hX

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFold
