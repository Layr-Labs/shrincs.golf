import ShrincsGolfCandidate.RhoB2.PairKernel

/-!
# RHO-B2 · per-case layer bounds: `layerSum ≤ (64 |C|^(q+2) / B^k) · f*`

Under `TKSound dig T`, for nonnegative clamped next-layer weights `gs` (clamp `11`) and `gt`
(clamp `mc2 + 1`), each case of the exact decomposition (`PairStep`) is bounded by the corresponding
PairDP formula (`fSame`, `fTwo`, `fOneA`, `fOneB`, `fSat`).
-/

namespace ShrincsGolfCandidate.RhoB2

open scoped BigOperators
open Finset
open ShrincsGolfCandidate.Fable.T1.PairDP

set_option linter.unusedSectionVars false

/-! ### Sum interchange helpers -/

theorem sum_comm3 {α β γ M : Type*} [AddCommMonoid M] (A : Finset α) (B : Finset β) (Cs : Finset γ)
    (f : α → β → γ → M) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ Cs, f a b c = ∑ c ∈ Cs, ∑ a ∈ A, ∑ b ∈ B, f a b c := by
  calc ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ Cs, f a b c = ∑ a ∈ A, ∑ c ∈ Cs, ∑ b ∈ B, f a b c :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

theorem sum_comm22 {α β γ δ M : Type*} [AddCommMonoid M] (A : Finset α) (B : Finset β) (Cs : Finset γ)
    (D : Finset δ) (f : α → β → γ → δ → M) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ Cs, ∑ d ∈ D, f a b c d = ∑ c ∈ Cs, ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, f a b c d := by
  calc ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ Cs, ∑ d ∈ D, f a b c d
      = ∑ a ∈ A, ∑ c ∈ Cs, ∑ b ∈ B, ∑ d ∈ D, f a b c d :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ a ∈ A, ∑ c ∈ Cs, ∑ d ∈ D, ∑ b ∈ B, f a b c d :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun c _ => Finset.sum_comm))
    _ = ∑ c ∈ Cs, ∑ a ∈ A, ∑ d ∈ D, ∑ b ∈ B, f a b c d := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun c _ => Finset.sum_comm)

theorem clamp_point2 (K a b : ℕ) (G : ℕ → ℕ → ℚ) (f : ℚ) :
    G (min a K) (min b K) * f =
      ∑ p ∈ range (K + 1), ∑ r ∈ range (K + 1), if min a K = p ∧ min b K = r then G p r * f else 0 := by
  have e1 : ∀ p, (∑ r ∈ range (K + 1), if min a K = p ∧ min b K = r then G p r * f else 0) =
      if min a K = p then G p (min b K) * f else 0 := by
    intro p
    by_cases hp : min a K = p
    · rw [if_pos hp]
      rw [Finset.sum_eq_single (min b K)]
      · rw [if_pos ⟨hp, rfl⟩]
      · intro r _ hr; rw [if_neg]; rintro ⟨_, h⟩; exact hr h.symm
      · intro hr; exact absurd (Finset.mem_range.mpr (by omega)) hr
    · rw [if_neg hp]
      apply Finset.sum_eq_zero; intro r _; rw [if_neg]; rintro ⟨h, _⟩; exact hp h
  simp_rw [e1]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega))]

theorem clamp_point1 (K a : ℕ) (G : ℕ → ℚ) (f : ℚ) :
    G (min a K) * f = ∑ t ∈ range (K + 1), if min a K = t then G t * f else 0 := by
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega))]

theorem diag_pick {M : Type*} [AddCommMonoid M] (g : Fin 64 → Fin 64 → M) :
    ∑ ℓ1 : Fin 64, ∑ ℓ2 : Fin 64, (if ℓ1 = ℓ2 then g ℓ1 ℓ2 else 0) = ∑ ℓ : Fin 64, g ℓ ℓ := by
  apply Finset.sum_congr rfl; intro ℓ1 _
  rw [Finset.sum_ite_eq]; simp

section Bounds

variable {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 7 → ℕ) (T : TK)

/-- Weights after `m` free visitors. -/
abbrev W1 (m : ℕ) (gs : ℕ → ℚ) : ℕ → ℚ := (op1 63)^[m] gs
abbrev W2 (m : ℕ) (gt : ℕ → ℕ → ℚ) : ℕ → ℕ → ℚ := (op2 62)^[m] gt

theorem W1_nonneg {gs : ℕ → ℚ} (hgs : ∀ c, 0 ≤ gs c) (m c : ℕ) : 0 ≤ W1 m gs c := by
  unfold W1 op1
  exact opA_iter_nonneg (by norm_num) (by norm_num) hgs m c

theorem W2_nonneg {gt : ℕ → ℕ → ℚ} (hgt : ∀ c1 c2, 0 ≤ gt c1 c2) (m c1 c2 : ℕ) : 0 ≤ W2 m gt c1 c2 := by
  unfold W2 op2
  exact opB_iter_nonneg (by norm_num) (by norm_num) (by norm_num) hgt m c1 c2

theorem W1_clamped {gs : ℕ → ℚ} {K : ℕ} (h : Clamped1 K gs) (m : ℕ) : Clamped1 K (W1 m gs) := by
  unfold W1 op1; exact clamped1_opA_iter h 63 1 m

theorem W2_clamped {gt : ℕ → ℕ → ℚ} {K : ℕ} (h : Clamped2 K gt) (m : ℕ) : Clamped2 K (W2 m gt) := by
  unfold W2 op2; exact clamped2_opB_iter h 62 1 1 m

/-- Shared tree with `1 ≤ n ≤ 10` priors. -/
theorem bound_same (hT : TKSound dig T) {q : ℕ} (A : Finset (Fin q)) (hn1 : 1 ≤ A.card)
    (hn10 : A.card ≤ 10) (gs : ℕ → ℚ) (gt : ℕ → ℕ → ℚ) (hgs : ∀ c, 0 ≤ gs c)
    (hgt : ∀ c1 c2, 0 ≤ gt c1 c2) (hct : Clamped2 (T.mc2 + 1) gt) :
    layerSum dig A A gs gt ≤
      64 * (Fintype.card C : ℚ) ^ (q + 2) / scB T * fSame T (q - A.card) A.card gs gt := by
  set n := A.card with hn
  set m := q - n with hm
  have hnq : n ≤ q := by simpa [hn] using Finset.card_le_univ A
  have hB := scB_pos T
  have hCpow : (Fintype.card C : ℚ) ^ m * (Fintype.card C : ℚ) ^ (n + 2) = (Fintype.card C : ℚ) ^ (q + 2) := by
    rw [← pow_add]; congr 1; omega
  rw [layerSum_same]
  -- split diagonal / off-diagonal and swap sums
  have hsplit : (∑ ℓ1 : Fin 64, ∑ ℓ2 : Fin 64, ∑ v ∈ range (n + 1), ∑ x ∈ range (n + 1),
        Wf m gs gt ℓ1 ℓ2 v x * (locJ dig n ℓ1 ℓ2 v x : ℚ)) =
      ∑ v ∈ range (n + 1), ∑ x ∈ range (n + 1),
        (W1 m gs v * ∑ ℓ : Fin 64, (locJ dig n ℓ ℓ v x : ℚ) + W2 m gt v x * offJ dig n v x) := by
    rw [sum_comm22]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro x _
    unfold offJ
    rw [Finset.mul_sum, Finset.mul_sum, ← diag_pick (fun ℓ1 ℓ2 => W1 m gs v * (locJ dig n ℓ1 ℓ2 v x : ℚ)),
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro ℓ1 _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro ℓ2 _
    unfold Wf W1 W2
    split_ifs <;> simp
  rw [hsplit]
  simp_rw [Finset.sum_add_distrib]
  -- diagonal term
  have hdiag : (∑ v ∈ range (n + 1), ∑ x ∈ range (n + 1), W1 m gs v * ∑ ℓ : Fin 64, (locJ dig n ℓ ℓ v x : ℚ)) =
      ∑ v ∈ range (n + 1), W1 m gs v * ∑ ℓ : Fin 64, (locf2 dig n ℓ v : ℚ) := by
    apply Finset.sum_congr rfl; intro v hv
    simp_rw [locJ_diag]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    have : ∀ ℓ : Fin 64, (∑ x ∈ range (n + 1), ((if v = x then locf2 dig n ℓ v else 0 : ℕ) : ℚ)) =
        (locf2 dig n ℓ v : ℚ) := by
      intro ℓ
      simp_rw [Nat.cast_ite, Nat.cast_zero]
      rw [Finset.sum_ite_eq, if_pos hv]
    exact Finset.sum_congr rfl (fun ℓ _ => this ℓ)
  rw [hdiag]
  have hD : (∑ v ∈ range (n + 1), W1 m gs v * ∑ ℓ : Fin 64, (locf2 dig n ℓ v : ℚ)) ≤
      64 * (Fintype.card C : ℚ) ^ (n + 2) / scB T * ∑ v ∈ range 12, kS2 T n v * W1 m gs v := by
    rw [Finset.mul_sum]
    calc (∑ v ∈ range (n + 1), W1 m gs v * ∑ ℓ : Fin 64, (locf2 dig n ℓ v : ℚ))
        ≤ ∑ v ∈ range (n + 1), 64 * (Fintype.card C : ℚ) ^ (n + 2) / scB T * (kS2 T n v * W1 m gs v) := by
          apply Finset.sum_le_sum; intro v hv
          have hv' : v ≤ 11 := by have := Finset.mem_range.mp hv; omega
          have h := hT.hS2 n hn1 hn10 v hv'
          have hW := W1_nonneg hgs m v
          rw [← le_div_iff₀ hB] at h
          calc W1 m gs v * ∑ ℓ : Fin 64, (locf2 dig n ℓ v : ℚ)
              ≤ W1 m gs v * (64 * (Fintype.card C : ℚ) ^ (n + 2) * kS2 T n v / scB T) :=
                mul_le_mul_of_nonneg_left h hW
            _ = _ := by ring
      _ ≤ _ := sum_range_le_range (by omega : n ≤ 11) _ (fun v => by
          have := W1_nonneg hgs m v; have := kS2_nonneg T n v; positivity)
  -- off-diagonal term
  have hO : (∑ v ∈ range (n + 1), ∑ x ∈ range (n + 1), W2 m gt v x * offJ dig n v x) ≤
      64 * (Fintype.card C : ℚ) ^ (n + 2) / scB T *
        ∑ p ∈ range (T.mc2 + 2), ∑ r ∈ range (T.mc2 + 2), kSJ T n p r * W2 m gt p r := by
    have hcl := W2_clamped hct m
    have e : (∑ v ∈ range (n + 1), ∑ x ∈ range (n + 1), W2 m gt v x * offJ dig n v x) =
        ∑ v ∈ range (n + 1), ∑ x ∈ range (n + 1),
          W2 m gt (min v (T.mc2 + 1)) (min x (T.mc2 + 1)) * offJ dig n v x := by
      apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro x _
      rw [← hcl v x]
    rw [e, sum_clamp2, Finset.mul_sum]
    apply Finset.sum_le_sum; intro p hp
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro r hr
    have hp' : p ≤ T.mc2 + 1 := by have := Finset.mem_range.mp hp; omega
    have hr' : r ≤ T.mc2 + 1 := by have := Finset.mem_range.mp hr; omega
    have h := hT.hSJ n hn1 hn10 p hp' r hr'
    rw [← le_div_iff₀ hB] at h
    have hW := W2_nonneg hgt m p r
    calc W2 m gt p r * (∑ v ∈ range (n + 1), ∑ x ∈ range (n + 1),
          if min v (T.mc2 + 1) = p ∧ min x (T.mc2 + 1) = r then offJ dig n v x else 0)
        ≤ W2 m gt p r * (64 * (Fintype.card C : ℚ) ^ (n + 2) * kSJ T n p r / scB T) :=
          mul_le_mul_of_nonneg_left h hW
      _ = _ := by ring
  have hCm : (0 : ℚ) ≤ (Fintype.card C : ℚ) ^ m := by positivity
  calc (Fintype.card C : ℚ) ^ m *
        ((∑ v ∈ range (n + 1), W1 m gs v * ∑ ℓ : Fin 64, (locf2 dig n ℓ v : ℚ)) +
          ∑ v ∈ range (n + 1), ∑ x ∈ range (n + 1), W2 m gt v x * offJ dig n v x)
      ≤ (Fintype.card C : ℚ) ^ m *
        (64 * (Fintype.card C : ℚ) ^ (n + 2) / scB T * ∑ v ∈ range 12, kS2 T n v * W1 m gs v +
          64 * (Fintype.card C : ℚ) ^ (n + 2) / scB T *
            ∑ p ∈ range (T.mc2 + 2), ∑ r ∈ range (T.mc2 + 2), kSJ T n p r * W2 m gt p r) :=
        mul_le_mul_of_nonneg_left (add_le_add hD hO) hCm
    _ = 64 * (Fintype.card C : ℚ) ^ (q + 2) / scB T * fSame T m n gs gt := by
        rw [← hCpow]; unfold fSame W1 W2; ring

/-- Two disjoint trees with `1 ≤ n1, n2 ≤ 10` priors. -/
theorem bound_two (hT : TKSound dig T) {q : ℕ} (A1 A2 : Finset (Fin q)) (hd : Disjoint A1 A2)
    (hn1 : 1 ≤ A1.card) (hn10 : A1.card ≤ 10) (hm1 : 1 ≤ A2.card) (hm10 : A2.card ≤ 10)
    (gs : ℕ → ℚ) (gt : ℕ → ℕ → ℚ) (hgs : ∀ c, 0 ≤ gs c) (hgt : ∀ c1 c2, 0 ≤ gt c1 c2)
    (hcs : Clamped1 11 gs) (hct : Clamped2 (T.mc2 + 1) gt) :
    layerSum dig A1 A2 gs gt ≤
      64 * (Fintype.card C : ℚ) ^ (q + 2) / scB T ^ 2 *
        fTwo T (q - A1.card - A2.card) A1.card A2.card gs gt := by
  set n1 := A1.card with hn1d
  set n2 := A2.card with hn2d
  set m := q - n1 - n2 with hm
  have hnq : n1 + n2 ≤ q := by
    have := Finset.card_union_of_disjoint hd
    have h2 := Finset.card_le_univ (A1 ∪ A2)
    simp at h2; omega
  have hB := scB_pos T
  have hB2 : 0 < scB T ^ 2 := by positivity
  have hCpow : (Fintype.card C : ℚ) ^ m * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) =
      (Fintype.card C : ℚ) ^ (q + 2) := by
    rw [← pow_add]; congr 1; omega
  rw [layerSum_two dig A1 A2 hd]
  have hsplit : (∑ ℓ1 : Fin 64, ∑ ℓ2 : Fin 64,
        ∑ v1 ∈ range (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ range (n2 + 1), ∑ x2 ∈ range (n2 + 1),
          Wf m gs gt ℓ1 ℓ2 (v1 + x2) (x1 + v2) *
            ((locF dig n1 ℓ1 ℓ2 v1 x1 : ℚ) * (locF dig n2 ℓ2 ℓ1 v2 x2 : ℚ))) =
      ∑ v1 ∈ range (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ range (n2 + 1), ∑ x2 ∈ range (n2 + 1),
        (W1 m gs (v1 + x2) * ∑ ℓ : Fin 64, (locF dig n1 ℓ ℓ v1 x1 : ℚ) * (locF dig n2 ℓ ℓ v2 x2 : ℚ) +
          W2 m gt (v1 + x2) (x1 + v2) * offF2 dig n1 n2 v1 x1 v2 x2) := by
    rw [sum_comm22]
    apply Finset.sum_congr rfl; intro v1 _
    apply Finset.sum_congr rfl; intro x1 _
    rw [sum_comm22]
    apply Finset.sum_congr rfl; intro v2 _
    apply Finset.sum_congr rfl; intro x2 _
    unfold offF2
    rw [Finset.mul_sum, Finset.mul_sum,
      ← diag_pick (fun ℓ1 ℓ2 => W1 m gs (v1 + x2) *
        ((locF dig n1 ℓ1 ℓ2 v1 x1 : ℚ) * (locF dig n2 ℓ2 ℓ1 v2 x2 : ℚ))),
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro ℓ1 _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro ℓ2 _
    unfold Wf W1 W2
    split_ifs with h <;> simp [h]
  rw [hsplit]
  simp_rw [Finset.sum_add_distrib]
  -- diagonal: collapse `x1 = v1`, `x2 = v2`
  have hdiag : (∑ v1 ∈ range (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ range (n2 + 1), ∑ x2 ∈ range (n2 + 1),
        W1 m gs (v1 + x2) * ∑ ℓ : Fin 64, (locF dig n1 ℓ ℓ v1 x1 : ℚ) * (locF dig n2 ℓ ℓ v2 x2 : ℚ)) =
      ∑ v1 ∈ range (n1 + 1), ∑ v2 ∈ range (n2 + 1), W1 m gs (v1 + v2) * diagF2 dig n1 n2 v1 v2 := by
    apply Finset.sum_congr rfl; intro v1 hv1
    have e1 : ∀ x1, (∑ v2 ∈ range (n2 + 1), ∑ x2 ∈ range (n2 + 1),
        W1 m gs (v1 + x2) * ∑ ℓ : Fin 64, (locF dig n1 ℓ ℓ v1 x1 : ℚ) * (locF dig n2 ℓ ℓ v2 x2 : ℚ)) =
        if v1 = x1 then ∑ v2 ∈ range (n2 + 1), W1 m gs (v1 + v2) * diagF2 dig n1 n2 v1 v2 else 0 := by
      intro x1
      split_ifs with hx
      · subst hx
        apply Finset.sum_congr rfl; intro v2 hv2
        rw [Finset.sum_eq_single v2]
        · unfold diagF2
          congr 1
          apply Finset.sum_congr rfl; intro ℓ _
          rw [locF_diag, locF_diag, if_pos rfl, if_pos rfl]
        · intro x2 _ hx2
          rw [show (∑ ℓ : Fin 64, (locF dig n1 ℓ ℓ v1 v1 : ℚ) * (locF dig n2 ℓ ℓ v2 x2 : ℚ)) = 0 by
            apply Finset.sum_eq_zero; intro ℓ _
            rw [locF_diag dig n2 ℓ v2 x2, if_neg (Ne.symm hx2)]; simp]
          simp
        · intro h; exact absurd hv2 h
      · apply Finset.sum_eq_zero; intro v2 _
        apply Finset.sum_eq_zero; intro x2 _
        rw [show (∑ ℓ : Fin 64, (locF dig n1 ℓ ℓ v1 x1 : ℚ) * (locF dig n2 ℓ ℓ v2 x2 : ℚ)) = 0 by
          apply Finset.sum_eq_zero; intro ℓ _
          rw [locF_diag dig n1 ℓ v1 x1, if_neg hx]; simp]
        simp
    rw [Finset.sum_congr rfl (fun x1 _ => e1 x1), Finset.sum_ite_eq, if_pos hv1]
  rw [hdiag]
  have hcs' := W1_clamped hcs m
  have hct' := W2_clamped hct m
  have hD : (∑ v1 ∈ range (n1 + 1), ∑ v2 ∈ range (n2 + 1), W1 m gs (v1 + v2) * diagF2 dig n1 n2 v1 v2) ≤
      64 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) / scB T ^ 2 * ∑ t ∈ range 12, kM T n1 n2 t * W1 m gs t := by
    have e : (∑ v1 ∈ range (n1 + 1), ∑ v2 ∈ range (n2 + 1), W1 m gs (v1 + v2) * diagF2 dig n1 n2 v1 v2) =
        ∑ t ∈ range (11 + 1), W1 m gs t * ∑ v1 ∈ range (n1 + 1), ∑ v2 ∈ range (n2 + 1),
          (if min (v1 + v2) 11 = t then diagF2 dig n1 n2 v1 v2 else 0) := by
      have hpt : ∀ v1 v2, W1 m gs (v1 + v2) * diagF2 dig n1 n2 v1 v2 =
          ∑ t ∈ range (11 + 1), if min (v1 + v2) 11 = t then W1 m gs t * diagF2 dig n1 n2 v1 v2 else 0 := by
        intro v1 v2; rw [hcs' (v1 + v2)]; exact clamp_point1 11 (v1 + v2) (W1 m gs) _
      simp_rw [hpt]
      rw [sum_comm3]
      apply Finset.sum_congr rfl; intro t _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v1 _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v2 _
      split_ifs <;> simp
    rw [e, Finset.mul_sum]
    apply Finset.sum_le_sum; intro t ht
    have ht' : t ≤ 11 := by have := Finset.mem_range.mp ht; omega
    have h := hT.hM n1 hn1 hn10 n2 hm1 hm10 t ht'
    rw [← le_div_iff₀ hB2] at h
    have hW := W1_nonneg hgs m t
    calc W1 m gs t * (∑ v1 ∈ range (n1 + 1), ∑ v2 ∈ range (n2 + 1),
          if min (v1 + v2) 11 = t then diagF2 dig n1 n2 v1 v2 else 0)
        ≤ W1 m gs t * (64 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) * kM T n1 n2 t / scB T ^ 2) :=
          mul_le_mul_of_nonneg_left h hW
      _ = _ := by ring
  have hO : (∑ v1 ∈ range (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ range (n2 + 1), ∑ x2 ∈ range (n2 + 1),
        W2 m gt (v1 + x2) (x1 + v2) * offF2 dig n1 n2 v1 x1 v2 x2) ≤
      64 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) / scB T ^ 2 *
        ∑ p ∈ range (T.mc2 + 2), ∑ r ∈ range (T.mc2 + 2), kX T n1 n2 p r * W2 m gt p r := by
    set K := T.mc2 + 1 with hK
    have hpt : ∀ v1 x1 v2 x2, W2 m gt (v1 + x2) (x1 + v2) * offF2 dig n1 n2 v1 x1 v2 x2 =
        ∑ p ∈ range (K + 1), ∑ r ∈ range (K + 1),
          if min (v1 + x2) K = p ∧ min (x1 + v2) K = r then W2 m gt p r * offF2 dig n1 n2 v1 x1 v2 x2 else 0 := by
      intro v1 x1 v2 x2; rw [hct' (v1 + x2) (x1 + v2)]; exact clamp_point2 K _ _ (W2 m gt) _
    simp_rw [hpt]
    have hswap : (∑ v1 ∈ range (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ range (n2 + 1), ∑ x2 ∈ range (n2 + 1),
        ∑ p ∈ range (K + 1), ∑ r ∈ range (K + 1),
          if min (v1 + x2) K = p ∧ min (x1 + v2) K = r then W2 m gt p r * offF2 dig n1 n2 v1 x1 v2 x2 else 0) =
        ∑ p ∈ range (K + 1), ∑ r ∈ range (K + 1),
          ∑ v1 ∈ range (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ range (n2 + 1), ∑ x2 ∈ range (n2 + 1),
            if min (v1 + x2) K = p ∧ min (x1 + v2) K = r then W2 m gt p r * offF2 dig n1 n2 v1 x1 v2 x2 else 0 := by
      rw [show (∑ v1 ∈ range (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ range (n2 + 1), ∑ x2 ∈ range (n2 + 1),
          ∑ p ∈ range (K + 1), ∑ r ∈ range (K + 1),
            if min (v1 + x2) K = p ∧ min (x1 + v2) K = r then W2 m gt p r * offF2 dig n1 n2 v1 x1 v2 x2 else 0) =
          ∑ v1 ∈ range (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ p ∈ range (K + 1), ∑ r ∈ range (K + 1),
            ∑ v2 ∈ range (n2 + 1), ∑ x2 ∈ range (n2 + 1),
            if min (v1 + x2) K = p ∧ min (x1 + v2) K = r then W2 m gt p r * offF2 dig n1 n2 v1 x1 v2 x2 else 0 from
        Finset.sum_congr rfl (fun v1 _ => Finset.sum_congr rfl (fun x1 _ => sum_comm22 _ _ _ _ _))]
      exact sum_comm22 _ _ _ _ _
    rw [hswap, Finset.mul_sum]
    apply Finset.sum_le_sum; intro p hp
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro r hr
    have hp' : p ≤ T.mc2 + 1 := by have := Finset.mem_range.mp hp; omega
    have hr' : r ≤ T.mc2 + 1 := by have := Finset.mem_range.mp hr; omega
    have h := hT.hX n1 hn1 hn10 n2 hm1 hm10 p hp' r hr'
    rw [← le_div_iff₀ hB2] at h
    have hW := W2_nonneg hgt m p r
    have efac : (∑ v1 ∈ range (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ range (n2 + 1), ∑ x2 ∈ range (n2 + 1),
        if min (v1 + x2) K = p ∧ min (x1 + v2) K = r then W2 m gt p r * offF2 dig n1 n2 v1 x1 v2 x2 else 0) =
        W2 m gt p r * (∑ v1 ∈ range (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ range (n2 + 1), ∑ x2 ∈ range (n2 + 1),
          if min (v1 + x2) K = p ∧ min (x1 + v2) K = r then offF2 dig n1 n2 v1 x1 v2 x2 else 0) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v1 _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x1 _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v2 _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x2 _
      split_ifs <;> simp
    rw [efac]
    calc W2 m gt p r * (∑ v1 ∈ range (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ range (n2 + 1),
          ∑ x2 ∈ range (n2 + 1),
          if min (v1 + x2) K = p ∧ min (x1 + v2) K = r then offF2 dig n1 n2 v1 x1 v2 x2 else 0)
        ≤ W2 m gt p r * (64 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) * kX T n1 n2 p r / scB T ^ 2) :=
          mul_le_mul_of_nonneg_left h hW
      _ = _ := by ring
  have hCm : (0 : ℚ) ≤ (Fintype.card C : ℚ) ^ m := by positivity
  calc (Fintype.card C : ℚ) ^ m *
        ((∑ v1 ∈ range (n1 + 1), ∑ v2 ∈ range (n2 + 1), W1 m gs (v1 + v2) * diagF2 dig n1 n2 v1 v2) +
          ∑ v1 ∈ range (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ range (n2 + 1), ∑ x2 ∈ range (n2 + 1),
            W2 m gt (v1 + x2) (x1 + v2) * offF2 dig n1 n2 v1 x1 v2 x2)
      ≤ (Fintype.card C : ℚ) ^ m *
        (64 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) / scB T ^ 2 * ∑ t ∈ range 12, kM T n1 n2 t * W1 m gs t +
          64 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) / scB T ^ 2 *
            ∑ p ∈ range (T.mc2 + 2), ∑ r ∈ range (T.mc2 + 2), kX T n1 n2 p r * W2 m gt p r) :=
        mul_le_mul_of_nonneg_left (add_le_add hD hO) hCm
    _ = 64 * (Fintype.card C : ℚ) ^ (q + 2) / scB T ^ 2 * fTwo T m n1 n2 gs gt := by
        rw [← hCpow]; unfold fTwo W1 W2; ring

theorem offF1_swap (n v x : ℕ) :
    (∑ ℓ1 : Fin 64, ∑ ℓ2 : Fin 64, if ℓ1 = ℓ2 then 0 else (locF dig n ℓ2 ℓ1 v x : ℚ)) = offF1 dig n v x := by
  unfold offF1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro ℓ1 _
  apply Finset.sum_congr rfl; intro ℓ2 _
  by_cases h : ℓ1 = ℓ2
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]

/-- Shared part of the one-sided bounds: `∑ (diag + off)` with `F3` of one tree. -/
theorem one_core (hT : TKSound dig T) (n : ℕ) (hn1 : 1 ≤ n) (hn10 : n ≤ 10) (m : ℕ)
    (gs : ℕ → ℚ) (gt : ℕ → ℕ → ℚ) (hgs : ∀ c, 0 ≤ gs c) (hgt : ∀ c1 c2, 0 ≤ gt c1 c2)
    (hct : Clamped2 (T.mc2 + 1) gt) (swap : Bool) :
    (∑ v ∈ range (n + 1), ∑ x ∈ range (n + 1),
      (W1 m gs v * ∑ ℓ : Fin 64, (locF dig n ℓ ℓ v x : ℚ) +
        (if swap then W2 m gt x v else W2 m gt v x) * offF1 dig n v x)) ≤
      64 * (Fintype.card C : ℚ) ^ (n + 1) / scB T *
        (if swap then fOneB T m n gs gt else fOneA T m n gs gt) := by
  have hB := scB_pos T
  have hct' := W2_clamped hct m
  simp_rw [Finset.sum_add_distrib]
  have hdiag : (∑ v ∈ range (n + 1), ∑ x ∈ range (n + 1), W1 m gs v * ∑ ℓ : Fin 64, (locF dig n ℓ ℓ v x : ℚ)) =
      ∑ v ∈ range (n + 1), W1 m gs v * ∑ ℓ : Fin 64, (locf dig n ℓ v : ℚ) := by
    apply Finset.sum_congr rfl; intro v hv
    simp_rw [locF_diag]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ℓ _
    simp_rw [Nat.cast_ite, Nat.cast_zero]
    rw [Finset.sum_ite_eq, if_pos hv]
  rw [hdiag]
  have hD : (∑ v ∈ range (n + 1), W1 m gs v * ∑ ℓ : Fin 64, (locf dig n ℓ v : ℚ)) ≤
      64 * (Fintype.card C : ℚ) ^ (n + 1) / scB T * ∑ v ∈ range 12, kS1 T n v * W1 m gs v := by
    rw [Finset.mul_sum]
    calc (∑ v ∈ range (n + 1), W1 m gs v * ∑ ℓ : Fin 64, (locf dig n ℓ v : ℚ))
        ≤ ∑ v ∈ range (n + 1), 64 * (Fintype.card C : ℚ) ^ (n + 1) / scB T * (kS1 T n v * W1 m gs v) := by
          apply Finset.sum_le_sum; intro v hv
          have hv' : v ≤ 11 := by have := Finset.mem_range.mp hv; omega
          have h := hT.hS1 n hn1 hn10 v hv'
          have hW := W1_nonneg hgs m v
          rw [← le_div_iff₀ hB] at h
          calc W1 m gs v * ∑ ℓ : Fin 64, (locf dig n ℓ v : ℚ)
              ≤ W1 m gs v * (64 * (Fintype.card C : ℚ) ^ (n + 1) * kS1 T n v / scB T) :=
                mul_le_mul_of_nonneg_left h hW
            _ = _ := by ring
      _ ≤ _ := sum_range_le_range (by omega : n ≤ 11) _ (fun v => by
          have := W1_nonneg hgs m v; have := kS1_nonneg T n v; positivity)
  set K := T.mc2 + 1 with hK
  have hO : (∑ v ∈ range (n + 1), ∑ x ∈ range (n + 1),
        (if swap then W2 m gt x v else W2 m gt v x) * offF1 dig n v x) ≤
      64 * (Fintype.card C : ℚ) ^ (n + 1) / scB T *
        ∑ p ∈ range (T.mc2 + 2), ∑ r ∈ range (T.mc2 + 2),
          (if swap then kXB T n p r else kXA T n p r) * W2 m gt p r := by
    have hpt : ∀ v x, (if swap then W2 m gt x v else W2 m gt v x) * offF1 dig n v x =
        ∑ p ∈ range (K + 1), ∑ r ∈ range (K + 1),
          if (if swap then min x K = p ∧ min v K = r else min v K = p ∧ min x K = r) then
            W2 m gt p r * offF1 dig n v x else 0 := by
      intro v x
      cases swap
      · simp only [Bool.false_eq_true, if_false]
        rw [hct' v x]; exact clamp_point2 K v x (W2 m gt) _
      · simp only [if_true]
        rw [hct' x v]; exact clamp_point2 K x v (W2 m gt) _
    simp_rw [hpt]
    rw [sum_comm22, Finset.mul_sum]
    apply Finset.sum_le_sum; intro p hp
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro r hr
    have hp' : p ≤ T.mc2 + 1 := by have := Finset.mem_range.mp hp; omega
    have hr' : r ≤ T.mc2 + 1 := by have := Finset.mem_range.mp hr; omega
    have hW := W2_nonneg hgt m p r
    have efac : (∑ v ∈ range (n + 1), ∑ x ∈ range (n + 1),
        if (if swap then min x K = p ∧ min v K = r else min v K = p ∧ min x K = r) then
          W2 m gt p r * offF1 dig n v x else 0) =
        W2 m gt p r * (∑ v ∈ range (n + 1), ∑ x ∈ range (n + 1),
          if (if swap then min x K = p ∧ min v K = r else min v K = p ∧ min x K = r) then
            offF1 dig n v x else 0) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
      split_ifs <;> simp
    rw [efac]
    cases swap
    · have h := hT.hXA n hn1 hn10 p hp' r hr'
      rw [← le_div_iff₀ hB] at h
      simp only [Bool.false_eq_true, if_false] at h ⊢
      calc W2 m gt p r * (∑ v ∈ range (n + 1), ∑ x ∈ range (n + 1),
            if min v K = p ∧ min x K = r then offF1 dig n v x else 0)
          ≤ W2 m gt p r * (64 * (Fintype.card C : ℚ) ^ (n + 1) * kXA T n p r / scB T) :=
            mul_le_mul_of_nonneg_left h hW
        _ = _ := by ring
    · have h := hT.hXB n hn1 hn10 p hp' r hr'
      rw [← le_div_iff₀ hB] at h
      simp only [if_true] at h ⊢
      calc W2 m gt p r * (∑ v ∈ range (n + 1), ∑ x ∈ range (n + 1),
            if min x K = p ∧ min v K = r then offF1 dig n v x else 0)
          ≤ W2 m gt p r * (64 * (Fintype.card C : ℚ) ^ (n + 1) * kXB T n p r / scB T) :=
            mul_le_mul_of_nonneg_left h hW
        _ = _ := by ring
  calc _ ≤ 64 * (Fintype.card C : ℚ) ^ (n + 1) / scB T * ∑ v ∈ range 12, kS1 T n v * W1 m gs v +
        64 * (Fintype.card C : ℚ) ^ (n + 1) / scB T *
          ∑ p ∈ range (T.mc2 + 2), ∑ r ∈ range (T.mc2 + 2),
            (if swap then kXB T n p r else kXA T n p r) * W2 m gt p r := add_le_add hD hO
    _ = _ := by
        cases swap
        · simp only [Bool.false_eq_true, if_false]; unfold fOneA W1 W2; ring
        · simp only [if_true]; unfold fOneB W1 W2; ring

/-- Target-1 tree saturated (coverage factor `≤ 1`), target-2 tree holds `1 ≤ n2 ≤ 10` priors. -/
theorem bound_sat1 (hT : TKSound dig T) {q : ℕ} (A1 A2 : Finset (Fin q)) (hm1 : 1 ≤ A2.card)
    (hm10 : A2.card ≤ 10) (gs : ℕ → ℚ) (gt : ℕ → ℕ → ℚ) (hgs : ∀ c, 0 ≤ gs c)
    (hgt : ∀ c1 c2, 0 ≤ gt c1 c2) (hct : Clamped2 (T.mc2 + 1) gt) :
    layerSum dig A1 A2 gs gt ≤
      64 * (Fintype.card C : ℚ) ^ (q + 2) / scB T * fOneB T (q - A2.card) A2.card gs gt := by
  set n := A2.card with hn
  set m := q - n with hm
  have hnq : n ≤ q := by simpa [hn] using Finset.card_le_univ A2
  refine (layerSum_le_sat1 dig A1 A2 gs gt hgs hgt).trans ?_
  have hsplit : (∑ ℓ1 : Fin 64, ∑ ℓ2 : Fin 64, ∑ v2 ∈ range (n + 1), ∑ x2 ∈ range (n + 1),
        Wf m gs gt ℓ1 ℓ2 x2 v2 * (locF dig n ℓ2 ℓ1 v2 x2 : ℚ)) =
      ∑ v ∈ range (n + 1), ∑ x ∈ range (n + 1),
        (W1 m gs v * ∑ ℓ : Fin 64, (locF dig n ℓ ℓ v x : ℚ) +
          (if true then W2 m gt x v else W2 m gt v x) * offF1 dig n v x) := by
    rw [sum_comm22]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro x _
    simp only [if_true]
    rw [← offF1_swap, Finset.mul_sum, Finset.mul_sum,
      ← diag_pick (fun ℓ1 ℓ2 => W1 m gs v * (locF dig n ℓ2 ℓ1 v x : ℚ)), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro ℓ1 _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro ℓ2 _
    unfold Wf W1 W2
    by_cases h : ℓ1 = ℓ2
    · subst h
      simp only [if_true, locF_diag]
      split_ifs with hvx
      · subst hvx; ring
      · simp
    · simp [h]
  rw [hsplit]
  have hc := one_core dig T hT n hm1 hm10 m gs gt hgs hgt hct true
  simp only [if_true] at hc ⊢
  have hCpow : (Fintype.card C : ℚ) ^ m * (Fintype.card C : ℚ) * (Fintype.card C : ℚ) ^ (n + 1) =
      (Fintype.card C : ℚ) ^ (q + 2) := by
    rw [mul_assoc, ← pow_succ', ← pow_add]; congr 1; omega
  have hCm : (0 : ℚ) ≤ (Fintype.card C : ℚ) ^ m * (Fintype.card C : ℚ) := by positivity
  calc (Fintype.card C : ℚ) ^ m * (Fintype.card C : ℚ) * _
      ≤ (Fintype.card C : ℚ) ^ m * (Fintype.card C : ℚ) *
          (64 * (Fintype.card C : ℚ) ^ (n + 1) / scB T * fOneB T m n gs gt) :=
        mul_le_mul_of_nonneg_left hc hCm
    _ = _ := by rw [← hCpow]; ring

/-- Target-2 tree saturated, target-1 tree holds `1 ≤ n1 ≤ 10` priors. -/
theorem bound_sat2 (hT : TKSound dig T) {q : ℕ} (A1 A2 : Finset (Fin q)) (hn1 : 1 ≤ A1.card)
    (hn10 : A1.card ≤ 10) (gs : ℕ → ℚ) (gt : ℕ → ℕ → ℚ) (hgs : ∀ c, 0 ≤ gs c)
    (hgt : ∀ c1 c2, 0 ≤ gt c1 c2) (hct : Clamped2 (T.mc2 + 1) gt) :
    layerSum dig A1 A2 gs gt ≤
      64 * (Fintype.card C : ℚ) ^ (q + 2) / scB T * fOneA T (q - A1.card) A1.card gs gt := by
  set n := A1.card with hn
  set m := q - n with hm
  have hnq : n ≤ q := by simpa [hn] using Finset.card_le_univ A1
  refine (layerSum_le_sat2 dig A1 A2 gs gt hgs hgt).trans ?_
  have hsplit : (∑ ℓ1 : Fin 64, ∑ ℓ2 : Fin 64, ∑ v1 ∈ range (n + 1), ∑ x1 ∈ range (n + 1),
        Wf m gs gt ℓ1 ℓ2 v1 x1 * (locF dig n ℓ1 ℓ2 v1 x1 : ℚ)) =
      ∑ v ∈ range (n + 1), ∑ x ∈ range (n + 1),
        (W1 m gs v * ∑ ℓ : Fin 64, (locF dig n ℓ ℓ v x : ℚ) +
          (if false then W2 m gt x v else W2 m gt v x) * offF1 dig n v x) := by
    rw [sum_comm22]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro x _
    simp only [Bool.false_eq_true, if_false]
    unfold offF1
    rw [Finset.mul_sum, Finset.mul_sum,
      ← diag_pick (fun ℓ1 ℓ2 => W1 m gs v * (locF dig n ℓ1 ℓ2 v x : ℚ)), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro ℓ1 _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro ℓ2 _
    unfold Wf W1 W2
    by_cases h : ℓ1 = ℓ2
    · subst h
      simp only [if_true, locF_diag]
      split_ifs with hvx
      · subst hvx; ring
      · simp
    · simp [h]
  rw [hsplit]
  have hc := one_core dig T hT n hn1 hn10 m gs gt hgs hgt hct false
  simp only [Bool.false_eq_true, if_false] at hc ⊢
  have hCpow : (Fintype.card C : ℚ) ^ m * (Fintype.card C : ℚ) * (Fintype.card C : ℚ) ^ (n + 1) =
      (Fintype.card C : ℚ) ^ (q + 2) := by
    rw [mul_assoc, ← pow_succ', ← pow_add]; congr 1; omega
  have hCm : (0 : ℚ) ≤ (Fintype.card C : ℚ) ^ m * (Fintype.card C : ℚ) := by positivity
  calc (Fintype.card C : ℚ) ^ m * (Fintype.card C : ℚ) * _
      ≤ (Fintype.card C : ℚ) ^ m * (Fintype.card C : ℚ) *
          (64 * (Fintype.card C : ℚ) ^ (n + 1) / scB T * fOneA T m n gs gt) :=
        mul_le_mul_of_nonneg_left hc hCm
    _ = _ := by rw [← hCpow]; ring

/-- Every tree saturated: all coverage factors bounded by `1`. -/
theorem bound_sat {q : ℕ} (A1 A2 : Finset (Fin q)) (gs : ℕ → ℚ) (gt : ℕ → ℕ → ℚ)
    (hgs : ∀ c, 0 ≤ gs c) (hgt : ∀ c1 c2, 0 ≤ gt c1 c2) :
    layerSum dig A1 A2 gs gt ≤ 64 * (Fintype.card C : ℚ) ^ (q + 2) * fSat q gs gt := by
  refine (layerSum_le_sat dig A1 A2 gs gt hgs hgt).trans (le_of_eq ?_)
  rw [diag_split]
  have h1 : ∀ ℓ : Fin 64, Wf q gs gt ℓ ℓ 0 0 = W1 q gs 0 := by intro ℓ; simp [Wf, W1]
  have h2 : ∀ ℓ1 : Fin 64, (∑ ℓ2 : Fin 64, if ℓ1 = ℓ2 then (0 : ℚ) else Wf q gs gt ℓ1 ℓ2 0 0) =
      63 * W2 q gt 0 0 := by
    intro ℓ1
    have : ∀ ℓ2 : Fin 64, (if ℓ1 = ℓ2 then (0 : ℚ) else Wf q gs gt ℓ1 ℓ2 0 0) =
        W2 q gt 0 0 - if ℓ1 = ℓ2 then W2 q gt 0 0 else 0 := by
      intro ℓ2; unfold Wf W2; split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun ℓ2 _ => this ℓ2), Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp; ring
  simp_rw [h1, h2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold fSat W1 W2
  rw [pow_add]; push_cast; ring

end Bounds

end ShrincsGolfCandidate.RhoB2
