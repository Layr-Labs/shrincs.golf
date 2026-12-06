import ShrincsGolfCandidate.RhoB2.PairStep
import ShrincsGolfCandidate.Fable.T1.PairDP

/-!
# RHO-B2 · kernel soundness interface (`TKSound`) and the per-case layer bounds

`TKSound dig T` says that every transition-kernel entry of `T : PairDP.TK` dominates the exact folded
local counts (`locf`, `locf2`, `locJ`, `locF`) of the codebook `dig`, after summing over the leaf
positions of the targets and grouping by the clamped next-tree seeds.  These are exactly the folds of
`py/pair_exact.py` (`build_kernels` + `build_tkernels`) applied to the TRUE local counts.

From `TKSound` each case of `PairStep` is bounded by the corresponding PairDP formula
(`fSame`, `fTwo`, `fOneA`, `fOneB`, `fSat`).
-/

namespace ShrincsGolfCandidate.RhoB2

open scoped BigOperators
open Finset
open ShrincsGolfCandidate.Fable.T1.PairDP

set_option linter.unusedSectionVars false

/-! ### Kernel accessors (as rationals) -/

def kS1 (T : TK) (n v : ℕ) : ℚ := ((T.S1.getD n []).getD v 0 : ℕ)
def kS2 (T : TK) (n v : ℕ) : ℚ := ((T.S2.getD n []).getD v 0 : ℕ)
def kSJ (T : TK) (n p r : ℕ) : ℚ := (((T.SJ.getD n []).getD p []).getD r 0 : ℕ)
def kM (T : TK) (n1 n2 t : ℕ) : ℚ := (((T.M.getD n1 []).getD n2 []).getD t 0 : ℕ)
def kX (T : TK) (n1 n2 p r : ℕ) : ℚ := ((((T.X.getD n1 []).getD n2 []).getD p []).getD r 0 : ℕ)
def kXA (T : TK) (n p r : ℕ) : ℚ := (((T.XA.getD n []).getD p []).getD r 0 : ℕ)
def kXB (T : TK) (n p r : ℕ) : ℚ := (((T.XB.getD n []).getD p []).getD r 0 : ℕ)

theorem kS1_nonneg (T : TK) (n v : ℕ) : 0 ≤ kS1 T n v := by unfold kS1; positivity
theorem kS2_nonneg (T : TK) (n v : ℕ) : 0 ≤ kS2 T n v := by unfold kS2; positivity
theorem kSJ_nonneg (T : TK) (n p r : ℕ) : 0 ≤ kSJ T n p r := by unfold kSJ; positivity
theorem kM_nonneg (T : TK) (n1 n2 t : ℕ) : 0 ≤ kM T n1 n2 t := by unfold kM; positivity
theorem kX_nonneg (T : TK) (n1 n2 p r : ℕ) : 0 ≤ kX T n1 n2 p r := by unfold kX; positivity
theorem kXA_nonneg (T : TK) (n p r : ℕ) : 0 ≤ kXA T n p r := by unfold kXA; positivity
theorem kXB_nonneg (T : TK) (n p r : ℕ) : 0 ≤ kXB T n p r := by unfold kXB; positivity

/-- Table scale `B = 2^K` as a rational. -/
def scB (T : TK) : ℚ := (2 : ℚ) ^ T.K

theorem scB_pos (T : TK) : 0 < scB T := by unfold scB; positivity

/-! ### The PairDP per-state formulas (functions of the next-layer weights) -/

def fSame (T : TK) (m n : ℕ) (gs : ℕ → ℚ) (gt : ℕ → ℕ → ℚ) : ℚ :=
  (∑ v ∈ range 12, kS2 T n v * (op1 63)^[m] gs v) +
    ∑ p ∈ range (T.mc2 + 2), ∑ r ∈ range (T.mc2 + 2), kSJ T n p r * (op2 62)^[m] gt p r

def fTwo (T : TK) (m n1 n2 : ℕ) (gs : ℕ → ℚ) (gt : ℕ → ℕ → ℚ) : ℚ :=
  (∑ t ∈ range 12, kM T n1 n2 t * (op1 63)^[m] gs t) +
    ∑ p ∈ range (T.mc2 + 2), ∑ r ∈ range (T.mc2 + 2), kX T n1 n2 p r * (op2 62)^[m] gt p r

def fOneA (T : TK) (m n : ℕ) (gs : ℕ → ℚ) (gt : ℕ → ℕ → ℚ) : ℚ :=
  (∑ v ∈ range 12, kS1 T n v * (op1 63)^[m] gs v) +
    ∑ p ∈ range (T.mc2 + 2), ∑ r ∈ range (T.mc2 + 2), kXA T n p r * (op2 62)^[m] gt p r

def fOneB (T : TK) (m n : ℕ) (gs : ℕ → ℚ) (gt : ℕ → ℕ → ℚ) : ℚ :=
  (∑ v ∈ range 12, kS1 T n v * (op1 63)^[m] gs v) +
    ∑ p ∈ range (T.mc2 + 2), ∑ r ∈ range (T.mc2 + 2), kXB T n p r * (op2 62)^[m] gt p r

def fSat (m : ℕ) (gs : ℕ → ℚ) (gt : ℕ → ℕ → ℚ) : ℚ :=
  (op1 63)^[m] gs 0 + 63 * (op2 62)^[m] gt 0 0

/-! ### Off-diagonal (two distinct target leaves) aggregates -/

section Agg

variable {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 7 → ℕ)

/-- `J`: both targets in one tree with `n` priors, distinct leaves, summed over ordered leaf pairs. -/
def offJ (n v x : ℕ) : ℚ :=
  ∑ ℓ1 : Fin 64, ∑ ℓ2 : Fin 64, if ℓ1 = ℓ2 then 0 else (locJ dig n ℓ1 ℓ2 v x : ℚ)

/-- `F3 × F3`: two trees, distinct target leaves. -/
def offF2 (n1 n2 v1 x1 v2 x2 : ℕ) : ℚ :=
  ∑ ℓ1 : Fin 64, ∑ ℓ2 : Fin 64,
    if ℓ1 = ℓ2 then 0 else (locF dig n1 ℓ1 ℓ2 v1 x1 : ℚ) * (locF dig n2 ℓ2 ℓ1 v2 x2 : ℚ)

/-- `F3`: one tree, distinct target leaves. -/
def offF1 (n v x : ℕ) : ℚ :=
  ∑ ℓ1 : Fin 64, ∑ ℓ2 : Fin 64, if ℓ1 = ℓ2 then 0 else (locF dig n ℓ1 ℓ2 v x : ℚ)

/-- `f × f`: two trees, shared target leaf. -/
def diagF2 (n1 n2 v1 v2 : ℕ) : ℚ :=
  ∑ ℓ : Fin 64, (locf dig n1 ℓ v1 : ℚ) * (locf dig n2 ℓ v2 : ℚ)

end Agg

/-- **Kernel soundness** of `T` for the codebook `dig` (`Kc = mc2 + 1` is the two-tree seed clamp). -/
structure TKSound {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 7 → ℕ) (T : TK) : Prop where
  hS1 : ∀ n, 1 ≤ n → n ≤ 10 → ∀ v, v ≤ 11 →
    (∑ ℓ : Fin 64, (locf dig n ℓ v : ℚ)) * scB T ≤ 64 * (Fintype.card C : ℚ) ^ (n + 1) * kS1 T n v
  hS2 : ∀ n, 1 ≤ n → n ≤ 10 → ∀ v, v ≤ 11 →
    (∑ ℓ : Fin 64, (locf2 dig n ℓ v : ℚ)) * scB T ≤ 64 * (Fintype.card C : ℚ) ^ (n + 2) * kS2 T n v
  hSJ : ∀ n, 1 ≤ n → n ≤ 10 → ∀ p, p ≤ T.mc2 + 1 → ∀ r, r ≤ T.mc2 + 1 →
    (∑ v ∈ range (n + 1), ∑ x ∈ range (n + 1),
      if min v (T.mc2 + 1) = p ∧ min x (T.mc2 + 1) = r then offJ dig n v x else 0) * scB T ≤
      64 * (Fintype.card C : ℚ) ^ (n + 2) * kSJ T n p r
  hM : ∀ n1, 1 ≤ n1 → n1 ≤ 10 → ∀ n2, 1 ≤ n2 → n2 ≤ 10 → ∀ t, t ≤ 11 →
    (∑ v1 ∈ range (n1 + 1), ∑ v2 ∈ range (n2 + 1),
      if min (v1 + v2) 11 = t then diagF2 dig n1 n2 v1 v2 else 0) * scB T ^ 2 ≤
      64 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) * kM T n1 n2 t
  hX : ∀ n1, 1 ≤ n1 → n1 ≤ 10 → ∀ n2, 1 ≤ n2 → n2 ≤ 10 →
    ∀ p, p ≤ T.mc2 + 1 → ∀ r, r ≤ T.mc2 + 1 →
    (∑ v1 ∈ range (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ range (n2 + 1), ∑ x2 ∈ range (n2 + 1),
      if min (v1 + x2) (T.mc2 + 1) = p ∧ min (x1 + v2) (T.mc2 + 1) = r then
        offF2 dig n1 n2 v1 x1 v2 x2 else 0) * scB T ^ 2 ≤
      64 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) * kX T n1 n2 p r
  hXA : ∀ n, 1 ≤ n → n ≤ 10 → ∀ p, p ≤ T.mc2 + 1 → ∀ r, r ≤ T.mc2 + 1 →
    (∑ v ∈ range (n + 1), ∑ x ∈ range (n + 1),
      if min v (T.mc2 + 1) = p ∧ min x (T.mc2 + 1) = r then offF1 dig n v x else 0) * scB T ≤
      64 * (Fintype.card C : ℚ) ^ (n + 1) * kXA T n p r
  hXB : ∀ n, 1 ≤ n → n ≤ 10 → ∀ p, p ≤ T.mc2 + 1 → ∀ r, r ≤ T.mc2 + 1 →
    (∑ v ∈ range (n + 1), ∑ x ∈ range (n + 1),
      if min x (T.mc2 + 1) = p ∧ min v (T.mc2 + 1) = r then offF1 dig n v x else 0) * scB T ≤
      64 * (Fintype.card C : ℚ) ^ (n + 1) * kXB T n p r

/-! ### Generic sum manipulations -/

theorem diag_split (F : Fin 64 → Fin 64 → ℚ) :
    ∑ ℓ1 : Fin 64, ∑ ℓ2 : Fin 64, F ℓ1 ℓ2 =
      ∑ ℓ : Fin 64, F ℓ ℓ + ∑ ℓ1 : Fin 64, ∑ ℓ2 : Fin 64, (if ℓ1 = ℓ2 then 0 else F ℓ1 ℓ2) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro ℓ1 _
  have h : ∀ ℓ2, F ℓ1 ℓ2 = (if ℓ1 = ℓ2 then F ℓ1 ℓ2 else 0) + (if ℓ1 = ℓ2 then 0 else F ℓ1 ℓ2) := by
    intro ℓ2; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun ℓ2 _ => h ℓ2), Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

/-- Regroup a double finite sum by clamped indices. -/
theorem sum_clamp2 (s t : Finset ℕ) (K : ℕ) (F : ℕ → ℕ → ℚ) (G : ℕ → ℕ → ℚ) :
    ∑ v ∈ s, ∑ x ∈ t, G (min v K) (min x K) * F v x =
      ∑ p ∈ range (K + 1), ∑ r ∈ range (K + 1),
        G p r * ∑ v ∈ s, ∑ x ∈ t, (if min v K = p ∧ min x K = r then F v x else 0) := by
  have h : ∀ v x, G (min v K) (min x K) * F v x =
      ∑ p ∈ range (K + 1), ∑ r ∈ range (K + 1), if min v K = p ∧ min x K = r then G p r * F v x else 0 := by
    intro v x
    have e1 : ∀ p, (∑ r ∈ range (K + 1), if min v K = p ∧ min x K = r then G p r * F v x else 0) =
        if min v K = p then G p (min x K) * F v x else 0 := by
      intro p
      by_cases hp : min v K = p
      · rw [if_pos hp]
        rw [Finset.sum_eq_single (min x K)]
        · rw [if_pos ⟨hp, rfl⟩]
        · intro r _ hr; rw [if_neg]; rintro ⟨_, h⟩; exact hr h.symm
        · intro hr; exact absurd (Finset.mem_range.mpr (by omega)) hr
      · rw [if_neg hp]
        apply Finset.sum_eq_zero; intro r _; rw [if_neg]; rintro ⟨h, _⟩; exact hp h
    simp_rw [e1]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega))]
  calc ∑ v ∈ s, ∑ x ∈ t, G (min v K) (min x K) * F v x
      = ∑ v ∈ s, ∑ x ∈ t, ∑ p ∈ range (K + 1), ∑ r ∈ range (K + 1),
          (if min v K = p ∧ min x K = r then G p r * F v x else 0) := by
        apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro x _; exact h v x
    _ = ∑ v ∈ s, ∑ p ∈ range (K + 1), ∑ x ∈ t, ∑ r ∈ range (K + 1),
          (if min v K = p ∧ min x K = r then G p r * F v x else 0) := by
        apply Finset.sum_congr rfl; intro v _; exact Finset.sum_comm
    _ = ∑ p ∈ range (K + 1), ∑ v ∈ s, ∑ x ∈ t, ∑ r ∈ range (K + 1),
          (if min v K = p ∧ min x K = r then G p r * F v x else 0) := Finset.sum_comm
    _ = ∑ p ∈ range (K + 1), ∑ v ∈ s, ∑ r ∈ range (K + 1), ∑ x ∈ t,
          (if min v K = p ∧ min x K = r then G p r * F v x else 0) := by
        apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro v _
        exact Finset.sum_comm
    _ = ∑ p ∈ range (K + 1), ∑ r ∈ range (K + 1), ∑ v ∈ s, ∑ x ∈ t,
          (if min v K = p ∧ min x K = r then G p r * F v x else 0) := by
        apply Finset.sum_congr rfl; intro p _; exact Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro r _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
        split_ifs <;> simp

/-- Regroup a single finite sum by a clamped index. -/
theorem sum_clamp1 (s : Finset ℕ) (K : ℕ) (φ : ℕ → ℕ) (F : ℕ → ℚ) (G : ℕ → ℚ) :
    ∑ v ∈ s, G (min (φ v) K) * F v =
      ∑ t ∈ range (K + 1), G t * ∑ v ∈ s, (if min (φ v) K = t then F v else 0) := by
  have h : ∀ v, G (min (φ v) K) * F v =
      ∑ t ∈ range (K + 1), if min (φ v) K = t then G t * F v else 0 := by
    intro v
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega))]
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro t _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro v _
  split_ifs <;> simp

theorem sum_range_le_range {n N : ℕ} (h : n ≤ N) (F : ℕ → ℚ) (hF : ∀ v, 0 ≤ F v) :
    ∑ v ∈ range (n + 1), F v ≤ ∑ v ∈ range (N + 1), F v :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega)) (fun v _ _ => hF v)

section Diag

variable {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 7 → ℕ)

theorem locJ_diag (n : ℕ) (ℓ : Fin 64) (v x : ℕ) :
    locJ dig n ℓ ℓ v x = if v = x then locf2 dig n ℓ v else 0 := by
  unfold locf2
  split_ifs with h
  · subst h; rfl
  · unfold locJ
    apply Finset.sum_eq_zero; intro y _
    rw [if_neg]
    rintro ⟨h1, h2, _⟩
    exact h (h1.symm.trans h2)

theorem locF_diag (n : ℕ) (ℓ : Fin 64) (v x : ℕ) :
    locF dig n ℓ ℓ v x = if v = x then locf dig n ℓ v else 0 := by
  split_ifs with h
  · subst h
    unfold locF locf
    apply Finset.sum_congr rfl; intro y _
    by_cases h1 : hitL y.2 ℓ = v <;> by_cases h3 : covAll dig (ℓ, y.1) y.2 <;> simp [h1, h3]
  · unfold locF
    apply Finset.sum_eq_zero; intro y _
    rw [if_neg]
    rintro ⟨h1, h2, _⟩
    exact h (h1.symm.trans h2)

theorem locJ_nonneg' (n : ℕ) (ℓ1 ℓ2 : Fin 64) (v x : ℕ) : (0 : ℚ) ≤ (locJ dig n ℓ1 ℓ2 v x : ℚ) := by
  positivity

end Diag

end ShrincsGolfCandidate.RhoB2
