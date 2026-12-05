import ShrincsGolfCandidate.RhoB2.PairModel
import ShrincsGolfCandidate.RhoB2.PairLocalIdentities
import ShrincsGolfCandidate.RhoB2.PairStep
import ShrincsGolfCandidate.RhoB2.PairKernel

/-!
# RHO-B2 · Exact Butterfly `EPV` per-case layer bounds

Proves all layer-transition bounds for the 4-state Butterfly `PairDP` (`Vs`, `Vts`, `Vtd`,
`VtdSat`, and layer-`0` `fTop`) under `TKSound dig`:
* `epv_same_le` (`Vs` unsaturated `1 ≤ n ≤ 10`)
* `epv_twoTs_le` (`Vts` unsaturated `1 ≤ n1, n2 ≤ 7`)
* `epv_twoTd_le` / `epv_twoTd_le_of_worst30` (`Vtd` unsaturated `1 ≤ n1, n2 ≤ 7`)
* `epv_twoTdSat_le` (`VtdSat` unsaturated `1 ≤ n1, n2 ≤ 7`)
* `epv_oneATs_le` / `epv_oneATs_le_q9_10` (`Vts` one-sided)
* `epv_oneATd_le` / `epv_oneATd_le_of_worst30` (`Vtd`/`VtdSat` one-sided)
* `epv_satSame_le` (`Vs` saturated / `Vts` both-sided)
* `epv_satDiff_le` (`Vtd`/`VtdSat` both-sided)
* `epv_top_le` (layer `0` `Fin 16` top transition)
-/

namespace ShrincsGolfCandidate.RhoB2

open scoped BigOperators
open Finset
open ShrincsGolfCandidate.Fable.T1.PairDP

set_option linter.unusedSectionVars false

/-! ### 1. Expected `PV` (`EPV`) over prior group distributions -/

section EPV

variable {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ)

/-- Expected `r`-layer pair covering count over independent prior group distributions `dist`. -/
noncomputable def EPV (q r : ℕ) (g1 g2 : Fin 4) (A1 A2 : Finset (Fin q))
    (dist : Fin q → Fin 4 → ℚ) : ℚ :=
  ∑ ga : Fin q → Fin 4, (∏ a : Fin q, dist a (ga a)) * (PV dig q r g1 g2 A1 A2 ga : ℚ)

theorem EPV_zero (q : ℕ) (g1 g2 : Fin 4) (A1 A2 : Finset (Fin q))
    {dist : Fin q → Fin 4 → ℚ} (hd : DistValid dist) :
    EPV dig q 0 g1 g2 A1 A2 dist = 1 := by
  unfold EPV
  simp only [PV_zero, Nat.cast_one, mul_one]
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun a _ => hd.2 a

theorem EPV_nonneg (q r : ℕ) (g1 g2 : Fin 4) (A1 A2 : Finset (Fin q))
    {dist : Fin q → Fin 4 → ℚ} (hd : ∀ a g, 0 ≤ dist a g) :
    0 ≤ EPV dig q r g1 g2 A1 A2 dist := by
  unfold EPV
  exact Finset.sum_nonneg fun ga _ =>
    mul_nonneg (Finset.prod_nonneg fun a _ => hd a (ga a)) (Nat.cast_nonneg _)

theorem EPV_symm (q r : ℕ) (g1 g2 : Fin 4) (A1 A2 : Finset (Fin q))
    (dist : Fin q → Fin 4 → ℚ) :
    EPV dig q r g1 g2 A1 A2 dist = EPV dig q r g2 g1 A2 A1 dist := by
  unfold EPV
  apply Finset.sum_congr rfl; intro ga _
  rw [PV_symm]

theorem EPV_eq_PV_det (q r : ℕ) (g1 g2 : Fin 4) (A1 A2 : Finset (Fin q))
    (ga0 : Fin q → Fin 4) :
    EPV dig q r g1 g2 A1 A2 (fun a => detDist (ga0 a)) = (PV dig q r g1 g2 A1 A2 ga0 : ℚ) := by
  unfold EPV
  rw [Finset.sum_eq_single ga0]
  · have h1 : (∏ a : Fin q, detDist (ga0 a) (ga0 a)) = 1 :=
      Finset.prod_eq_one fun a _ => by simp [detDist]
    rw [h1, one_mul]
  · intro ga _ hne
    obtain ⟨a0, ha0⟩ : ∃ a : Fin q, ga a ≠ ga0 a := by
      by_contra h
      push Not at h
      exact hne (funext h)
    have h0 : detDist (ga0 a0) (ga a0) = 0 := if_neg ha0
    have hprod : (∏ a : Fin q, detDist (ga0 a) (ga a)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a0) h0
    rw [hprod, zero_mul]
  · intro h; exact absurd (Finset.mem_univ ga0) h

private theorem prod_update_split {q : ℕ} (a0 : Fin q) (f : Fin q → ℚ) (v : ℚ) :
    (∏ x : Fin q, if x = a0 then v else f x) =
      v * ∏ x ∈ Finset.univ.erase a0, f x := by
  rw [← Finset.mul_prod_erase Finset.univ (fun x => if x = a0 then v else f x) (Finset.mem_univ a0)]
  rw [if_pos rfl]
  congr 1
  apply Finset.prod_congr rfl
  intro x hx
  rw [if_neg (Finset.ne_of_mem_erase hx)]

theorem EPV_linear (q r : ℕ) (g1 g2 : Fin 4) (A1 A2 : Finset (Fin q))
    (d : Fin q → Fin 4 → ℚ) (a0 : Fin q) (p : Fin 4 → ℚ) :
    (∑ g' : Fin 4, p g' * EPV dig q r g1 g2 A1 A2 (fun x => if x = a0 then detDist g' else d x)) =
      EPV dig q r g1 g2 A1 A2 (fun x => if x = a0 then p else d x) := by
  unfold EPV
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro ga _
  have hL :
      (∑ g' : Fin 4,
        p g' * ((∏ x : Fin q, (if x = a0 then detDist g' else d x) (ga x)) *
          (PV dig q r g1 g2 A1 A2 ga : ℚ))) =
      (∑ g' : Fin 4, p g' * (if ga a0 = g' then (1 : ℚ) else 0)) *
        ((∏ x ∈ Finset.univ.erase a0, d x (ga x)) * (PV dig q r g1 g2 A1 A2 ga : ℚ)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro g' _
    have hsplit :
        (∏ x : Fin q, (if x = a0 then detDist g' else d x) (ga x)) =
          detDist g' (ga a0) * ∏ x ∈ Finset.univ.erase a0, d x (ga x) := by
      have hh : (fun x : Fin q => (if x = a0 then detDist g' else d x) (ga x)) =
          (fun x : Fin q => if x = a0 then detDist g' (ga a0) else d x (ga x)) := by
        funext x; split_ifs with hx <;> simp [hx]
      rw [hh]
      exact prod_update_split a0 (fun x => d x (ga x)) (detDist g' (ga a0))
    rw [hsplit]
    unfold detDist
    ring
  have hsum1 : (∑ g' : Fin 4, p g' * (if ga a0 = g' then (1 : ℚ) else 0)) = p (ga a0) := by
    rw [Finset.sum_eq_single (ga a0)]
    · simp
    · intro g' _ hg'; simp [hg'.symm]
    · intro hg'; exact absurd (Finset.mem_univ (ga a0)) hg'
  rw [hL, hsum1]
  have hR :
      (∏ x : Fin q, (if x = a0 then p else d x) (ga x)) =
        p (ga a0) * ∏ x ∈ Finset.univ.erase a0, d x (ga x) := by
    have hh : (fun x : Fin q => (if x = a0 then p else d x) (ga x)) =
        (fun x : Fin q => if x = a0 then p (ga a0) else d x (ga x)) := by
      funext x; split_ifs with hx <;> simp [hx]
    rw [hh]
    exact prod_update_split a0 (fun x => d x (ga x)) (p (ga a0))
  rw [hR]; ring

theorem EPV_linear_masked (q r : ℕ) (g1 g2 : Fin 4) (s : Finset (Fin q))
    (d0 : Fin q → Fin 4 → ℚ) (A1 A2 : Finset (Fin q))
    (d : Fin q → Fin 4 → ℚ) (a0 : Fin q) {p : Fin 4 → ℚ} (hp : Prob4 p) :
    (∑ g' : Fin 4, p g' * EPV dig q r g1 g2 A1 A2
        (fun x => if x ∈ s then (if x = a0 then detDist g' else d x) else d0 x)) =
      EPV dig q r g1 g2 A1 A2
        (fun x => if x ∈ s then (if x = a0 then p else d x) else d0 x) := by
  by_cases ha : a0 ∈ s
  · have e1 : ∀ g', (fun x : Fin q => if x ∈ s then (if x = a0 then detDist g' else d x) else d0 x) =
        (fun x : Fin q => if x = a0 then detDist g' else (if x ∈ s then d x else d0 x)) := by
      intro g'; funext x
      by_cases hx : x = a0
      · subst hx; simp [ha]
      · by_cases hs : x ∈ s <;> simp [hx, hs]
    have e2 : (fun x : Fin q => if x ∈ s then (if x = a0 then p else d x) else d0 x) =
        (fun x : Fin q => if x = a0 then p else (if x ∈ s then d x else d0 x)) := by
      funext x
      by_cases hx : x = a0
      · subst hx; simp [ha]
      · by_cases hs : x ∈ s <;> simp [hx, hs]
    simp_rw [e1, e2]
    exact EPV_linear dig q r g1 g2 A1 A2 (fun x => if x ∈ s then d x else d0 x) a0 p
  · have e1 : ∀ g', (fun x : Fin q => if x ∈ s then (if x = a0 then detDist g' else d x) else d0 x) =
        (fun x : Fin q => if x ∈ s then d x else d0 x) := by
      intro g'; funext x
      by_cases hs : x ∈ s
      · have hne : x ≠ a0 := fun h => ha (h ▸ hs)
        simp [hs, hne]
      · simp [hs]
    have e2 : (fun x : Fin q => if x ∈ s then (if x = a0 then p else d x) else d0 x) =
        (fun x : Fin q => if x ∈ s then d x else d0 x) := by
      funext x
      by_cases hs : x ∈ s
      · have hne : x ≠ a0 := fun h => ha (h ▸ hs)
        simp [hs, hne]
      · simp [hs]
    simp_rw [e1, e2, ← Finset.sum_mul, hp.2, one_mul]

private theorem covAll_false_of_empty {ι : Type*} [Fintype ι] (h0 : IsEmpty ι)
    (t : LR C) (p : ι → LR C) : ¬ covAll dig t p := by
  intro hc
  obtain ⟨a, _⟩ := hc ⟨0, by decide⟩
  exact h0.false a

theorem PV_empty_left (q r : ℕ) (g1 g2 : Fin 4) (A2 : Finset (Fin q)) (ga : Fin q → Fin 4) :
    PV dig q (r + 1) g1 g2 ∅ A2 ga = 0 := by
  simp only [PV]
  apply Finset.sum_eq_zero; intro ℓc1 _
  apply Finset.sum_eq_zero; intro ℓc2 _
  apply Finset.sum_eq_zero; intro y _
  rw [if_neg]
  rintro ⟨h1, _⟩
  exact covAll_false_of_empty dig inferInstance ℓc1 _ h1

theorem PV_empty_right (q r : ℕ) (g1 g2 : Fin 4) (A1 : Finset (Fin q)) (ga : Fin q → Fin 4) :
    PV dig q (r + 1) g1 g2 A1 ∅ ga = 0 := by
  rw [PV_symm]
  exact PV_empty_left dig q r g2 g1 A1 ga

theorem EPV_empty_left (q r : ℕ) (g1 g2 : Fin 4) (A2 : Finset (Fin q))
    (dist : Fin q → Fin 4 → ℚ) :
    EPV dig q (r + 1) g1 g2 ∅ A2 dist = 0 := by
  unfold EPV
  simp [PV_empty_left]

theorem EPV_empty_right (q r : ℕ) (g1 g2 : Fin 4) (A1 : Finset (Fin q))
    (dist : Fin q → Fin 4 → ℚ) :
    EPV dig q (r + 1) g1 g2 A1 ∅ dist = 0 := by
  unfold EPV
  simp [PV_empty_right]

end EPV

/-! ### 2. Splitting `Fin q → α` across `U` and `Uᶜ`, and `rot4` averaging -/

section SplitAndRot

def splitPi {q : ℕ} (U : Finset (Fin q)) (α : Type*) :
    (Fin q → α) ≃ (↥U → α) × (↥Uᶜ → α) where
  toFun f := (fun a => f a.1, fun a => f a.1)
  invFun p x := if hx : x ∈ U then p.1 ⟨x, hx⟩ else p.2 ⟨x, Finset.mem_compl.mpr hx⟩
  left_inv f := funext fun x => by
    by_cases hx : x ∈ U <;> simp [hx]
  right_inv p := Prod.ext
    (funext fun ⟨x, hx⟩ => by simp [hx])
    (funext fun ⟨x, hx⟩ => by simp [Finset.mem_compl.mp hx])

def splitSub {q : ℕ} {A1 A2 : Finset (Fin q)} (hd : Disjoint A1 A2) (α : Type*) :
    (↥(A1 ∪ A2) → α) ≃ (↥A1 → α) × (↥A2 → α) where
  toFun f := (fun a => f ⟨a.1, Finset.mem_union_left A2 a.2⟩,
              fun a => f ⟨a.1, Finset.mem_union_right A1 a.2⟩)
  invFun p x := if hx : x.1 ∈ A1 then p.1 ⟨x.1, hx⟩ else
    p.2 ⟨x.1, (Finset.mem_union.1 x.2).resolve_left hx⟩
  left_inv f := funext fun ⟨x, hx⟩ => by
    by_cases h1 : x ∈ A1 <;> simp [h1]
  right_inv p := Prod.ext
    (funext fun ⟨x, hx⟩ => by simp [hx])
    (funext fun ⟨x, hx⟩ => by
      have hne : x ∉ A1 := fun h1 => Finset.disjoint_left.1 hd h1 hx
      simp [hne])

theorem prod_split {q : ℕ} (U : Finset (Fin q)) (f : Fin q → ℚ) :
    (∏ a : Fin q, f a) = (∏ a : U, f a.1) * (∏ a : ↥Uᶜ, f a.1) := by
  have hu : (Finset.univ : Finset (Fin q)) = U ∪ Uᶜ := (Finset.union_compl U).symm
  rw [hu, Finset.prod_union disjoint_compl_right]
  congr 1
  · rw [← Finset.prod_subtype U (fun _ => Iff.rfl)]
  · rw [← Finset.prod_subtype Uᶜ (fun _ => Iff.rfl)]

theorem prod_detDist_collapse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g_fn : ι → Fin 4) {f : (ι → Fin 4) → ℚ} :
    (∑ ga : ι → Fin 4, (∏ a : ι, detDist (g_fn a) (ga a)) * f ga) = f g_fn := by
  rw [Finset.sum_eq_single g_fn]
  · have h1 : (∏ a : ι, detDist (g_fn a) (g_fn a)) = 1 :=
      Finset.prod_eq_one fun a _ => by simp [detDist]
    rw [h1, one_mul]
  · intro ga _ hne
    obtain ⟨a0, ha0⟩ : ∃ a, ga a ≠ g_fn a := by
      by_contra h; push Not at h; exact hne (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ a0) (if_neg ha0), zero_mul]
  · intro h; exact absurd (Finset.mem_univ g_fn) h

theorem EPV_avg_sub {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ) {q r : ℕ}
    (g1' g2' : Fin 4) (A1' A2' : Finset (Fin q))
    (U s : Finset (Fin q)) (hds : Disjoint U s)
    (d_s : ↥s → Fin 4 → ℚ) (d0 : Fin q → Fin 4 → ℚ) (φ : ↥U → Fin 4 → Fin 4) :
    (∑ k : ↥U → Fin 4, (1 / 4 : ℚ) ^ U.card *
      EPV dig q r g1' g2' A1' A2' (fun a =>
        if h : a ∈ s then d_s ⟨a, h⟩
        else if hU : a ∈ U then detDist (φ ⟨a, hU⟩ (k ⟨a, hU⟩))
        else d0 a)) =
      EPV dig q r g1' g2' A1' A2' (fun a =>
        if h : a ∈ s then d_s ⟨a, h⟩
        else if hU : a ∈ U then (fun g' => (1 / 4 : ℚ) * ∑ k0 : Fin 4, detDist (φ ⟨a, hU⟩ k0) g')
        else d0 a) := by
  unfold EPV
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro ga _
  set qfn : ↥U → Fin 4 → ℚ := fun u g' => (1 / 4 : ℚ) * ∑ k0 : Fin 4, detDist (φ u k0) g'
  set restProd : ℚ := ∏ a ∈ Uᶜ, (if h : a ∈ s then d_s ⟨a, h⟩ else d0 a) (ga a)
  have h1 :
      (∑ k : ↥U → Fin 4, (1 / 4 : ℚ) ^ U.card *
        ((∏ a : Fin q,
          (if h : a ∈ s then d_s ⟨a, h⟩
           else if hU : a ∈ U then detDist (φ ⟨a, hU⟩ (k ⟨a, hU⟩))
           else d0 a) (ga a)) * (PV dig q r g1' g2' A1' A2' ga : ℚ))) =
      ((1 / 4 : ℚ) ^ U.card *
        ∑ k : ↥U → Fin 4, ∏ u : ↥U, detDist (φ u (k u)) (ga u.1)) *
        (restProd * (PV dig q r g1' g2' A1' A2' ga : ℚ)) := by
    have hsplitK : ∀ k : ↥U → Fin 4,
        (1 / 4 : ℚ) ^ U.card *
          ((∏ a : Fin q,
            (if h : a ∈ s then d_s ⟨a, h⟩
             else if hU : a ∈ U then detDist (φ ⟨a, hU⟩ (k ⟨a, hU⟩))
             else d0 a) (ga a)) * (PV dig q r g1' g2' A1' A2' ga : ℚ)) =
          (∏ u : ↥U, detDist (φ u (k u)) (ga u.1)) *
            ((1 / 4 : ℚ) ^ U.card * (restProd * (PV dig q r g1' g2' A1' A2' ga : ℚ))) := by
      intro k
      have hp := prod_split U (fun a =>
        (if h : a ∈ s then d_s ⟨a, h⟩
         else if hU : a ∈ U then detDist (φ ⟨a, hU⟩ (k ⟨a, hU⟩))
         else d0 a) (ga a))
      have hUeq :
          (∏ a : ↥U,
            (if h : a.1 ∈ s then d_s ⟨a.1, h⟩
             else if hU : a.1 ∈ U then detDist (φ ⟨a.1, hU⟩ (k ⟨a.1, hU⟩))
             else d0 a.1) (ga a.1)) =
            ∏ u : ↥U, detDist (φ u (k u)) (ga u.1) := by
        apply Finset.prod_congr rfl; intro u _
        have hns : u.1 ∉ s := Finset.disjoint_left.1 hds u.2
        simp [hns, u.2]
      have hCeq :
          (∏ a : ↥Uᶜ,
            (if h : a.1 ∈ s then d_s ⟨a.1, h⟩
             else if hU : a.1 ∈ U then detDist (φ ⟨a.1, hU⟩ (k ⟨a.1, hU⟩))
             else d0 a.1) (ga a.1)) = restProd := by
        dsimp only [restProd]
        have heq :
            (∏ a : ↥Uᶜ,
              (if h : a.1 ∈ s then d_s ⟨a.1, h⟩
               else if hU : a.1 ∈ U then detDist (φ ⟨a.1, hU⟩ (k ⟨a.1, hU⟩))
               else d0 a.1) (ga a.1)) =
              ∏ a : ↥Uᶜ, (if h : a.1 ∈ s then d_s ⟨a.1, h⟩ else d0 a.1) (ga a.1) := by
          apply Finset.prod_congr rfl; intro a _
          have hnU : a.1 ∉ U := Finset.mem_compl.mp a.2
          simp [hnU]
        rw [heq]
        exact Finset.prod_coe_sort Uᶜ (fun a => (if h : a ∈ s then d_s ⟨a, h⟩ else d0 a) (ga a))
      rw [hp, hUeq, hCeq]; ring
    simp_rw [hsplitK, ← Finset.sum_mul]
    ring
  have h2 :
      (1 / 4 : ℚ) ^ U.card * ∑ k : ↥U → Fin 4, ∏ u : ↥U, detDist (φ u (k u)) (ga u.1) =
        ∏ u : ↥U, qfn u (ga u.1) := by
    rw [← Fintype.prod_sum (fun u k0 => detDist (φ u k0) (ga u.1))]
    have hcard : (1 / 4 : ℚ) ^ U.card = ∏ _u : ↥U, (1 / 4 : ℚ) := by
      simp [Finset.prod_const]
    rw [hcard, ← Finset.prod_mul_distrib]
  rw [h1, h2]
  have hpR := prod_split U (fun a =>
    (if h : a ∈ s then d_s ⟨a, h⟩
     else if hU : a ∈ U then qfn ⟨a, hU⟩
     else d0 a) (ga a))
  have hUeqR :
      (∏ a : ↥U,
        (if h : a.1 ∈ s then d_s ⟨a.1, h⟩
         else if hU : a.1 ∈ U then qfn ⟨a.1, hU⟩
         else d0 a.1) (ga a.1)) =
        ∏ u : ↥U, qfn u (ga u.1) := by
    apply Finset.prod_congr rfl; intro u _
    have hns : u.1 ∉ s := Finset.disjoint_left.1 hds u.2
    simp [hns, u.2]
  have hCeqR :
      (∏ a : ↥Uᶜ,
        (if h : a.1 ∈ s then d_s ⟨a.1, h⟩
         else if hU : a.1 ∈ U then qfn ⟨a.1, hU⟩
         else d0 a.1) (ga a.1)) = restProd := by
    dsimp only [restProd]
    have heq :
        (∏ a : ↥Uᶜ,
          (if h : a.1 ∈ s then d_s ⟨a.1, h⟩
           else if hU : a.1 ∈ U then qfn ⟨a.1, hU⟩
           else d0 a.1) (ga a.1)) =
          ∏ a : ↥Uᶜ, (if h : a.1 ∈ s then d_s ⟨a.1, h⟩ else d0 a.1) (ga a.1) := by
      apply Finset.prod_congr rfl; intro a _
      have hnU : a.1 ∉ U := Finset.mem_compl.mp a.2
      simp [hnU]
    rw [heq]
    exact Finset.prod_coe_sort Uᶜ (fun a => (if h : a ∈ s then d_s ⟨a, h⟩ else d0 a) (ga a))
  have hprodEq :
      (∏ u : ↥U, qfn u (ga u.1)) * (restProd * (PV dig q r g1' g2' A1' A2' ga : ℚ)) =
        (∏ a : Fin q,
          (if h : a ∈ s then d_s ⟨a, h⟩
           else if hU : a ∈ U then qfn ⟨a, hU⟩
           else d0 a) (ga a)) * (PV dig q r g1' g2' A1' A2' ga : ℚ) := by
    rw [hpR, hUeqR, hCeqR]; ring
  rw [hprodEq]
  congr 1
  congr 1
  funext x
  split_ifs with hs hx
  · rfl
  · simp only [qfn, Finset.mul_sum]
  · rfl

/-- Low-2-bit XOR on `Fin 32`. -/
def xorLow2 (x : Fin 32) (k : Fin 4) : Fin 32 :=
  ⟨x.val ^^^ k.val, Nat.xor_lt_two_pow (n := 5) x.isLt (by omega)⟩

theorem xorLow2_invol (x : Fin 32) (k : Fin 4) : xorLow2 (xorLow2 x k) k = x := by
  revert x k; decide

theorem xorLow2_eq_iff (a b : Fin 32) (k : Fin 4) : xorLow2 a k = xorLow2 b k ↔ a = b := by
  revert a b k; decide

theorem sharesPrefix_xorLow2_both (a b : Fin 32) (k : Fin 4) (j : ℕ) (hj : j ≤ 5) :
    sharesPrefix j (xorLow2 a k) (xorLow2 b k) ↔ sharesPrefix j a b := by
  revert a b k j hj; decide

theorem sharesPrefix3_xorLow2 (x ℓ : Fin 32) (k : Fin 4) :
    sharesPrefix 3 (xorLow2 x k) ℓ ↔ sharesPrefix 3 x ℓ := by
  revert x ℓ k; decide

theorem sharesPrefix3_self (ℓ : Fin 32) : sharesPrefix 3 ℓ ℓ := by
  revert ℓ; decide

theorem sum_detDist_xorLow2 (x : Fin 32) (g' : Fin 4) :
    (∑ k : Fin 4, detDist (grp (xorLow2 x k).val) g') = 1 := by
  have hnat : (∑ k : Fin 4, if grp (xorLow2 x k).val = g' then (1 : ℕ) else 0) = 1 := by
    revert x g'; decide
  rw [← Nat.cast_one (R := ℚ), ← hnat, Nat.cast_sum]
  apply Finset.sum_congr rfl; intro k _
  by_cases h : grp (xorLow2 x k).val = g'
  · simp [detDist, h]
  · simp [detDist, h, Ne.symm h]

theorem divergesAt_xorLow2_both (d : Fin 5) (a b : Fin 32) (k : Fin 4) :
    divergesAt d (xorLow2 a k) (xorLow2 b k) ↔ divergesAt d a b := by
  revert d a b k; decide

theorem reqV_xorLow2_both (x : Fin 6 → ℕ) (ℓ ℓa : Fin 32) (c : Fin 6 → ℕ) (k : Fin 4) (i : Fin 6) :
    reqV (xorLow2 ℓ k, x) (xorLow2 ℓa k, c) i ↔ reqV (ℓ, x) (ℓa, c) i := by
  unfold reqV
  by_cases hi : i.val < 5
  · simp only [hi, ↓reduceDIte]
    rw [divergesAt_xorLow2_both ⟨i.val, hi⟩ ℓa ℓ k,
        sharesPrefix_xorLow2_both ℓa ℓ k (i.val + 1) (by omega)]
  · simp only [hi, ↓reduceDIte]
    rw [xorLow2_eq_iff]

theorem locf_xorLow2 {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ)
    (n : ℕ) (ℓ : Fin 32) (k : Fin 4) (v : ℕ) :
    locf dig n (xorLow2 ℓ k) v = locf dig n ℓ v := by
  unfold locf
  let e : C × (Fin n → LR C) ≃ C × (Fin n → LR C) :=
    { toFun := fun (e0, p) => (e0, fun i => (xorLow2 (p i).1 k, (p i).2))
      invFun := fun (e0, p) => (e0, fun i => (xorLow2 (p i).1 k, (p i).2))
      left_inv := fun (e0, p) => Prod.ext rfl (funext fun i => Prod.ext (xorLow2_invol _ k) rfl)
      right_inv := fun (e0, p) => Prod.ext rfl (funext fun i => Prod.ext (xorLow2_invol _ k) rfl) }
  refine (Fintype.sum_equiv e _ _ fun (e0, p) => ?_).symm
  have hhit : hitL (fun i => (xorLow2 (p i).1 k, (p i).2)) (xorLow2 ℓ k) = hitL p ℓ := by
    unfold hitL
    apply Finset.sum_congr rfl; intro i _
    simp [xorLow2_eq_iff]
  have hcov : covAll dig (xorLow2 ℓ k, e0) (fun i => (xorLow2 (p i).1 k, (p i).2)) ↔
      covAll dig (ℓ, e0) p := by
    unfold covAll req
    constructor
    · intro h i
      obtain ⟨a, ha⟩ := h i
      exact ⟨a, (reqV_xorLow2_both (dig e0) ℓ (p a).1 (dig (p a).2) k i).mp ha⟩
    · intro h i
      obtain ⟨a, ha⟩ := h i
      exact ⟨a, (reqV_xorLow2_both (dig e0) ℓ (p a).1 (dig (p a).2) k i).mpr ha⟩
  dsimp only [e]
  have hcov2 : covAll dig (ℓ, e0) p ↔
      covAll dig (xorLow2 ℓ k, e0) (fun i => (xorLow2 (p i).1 k, (p i).2)) := hcov.symm
  by_cases hh : hitL p ℓ = v <;> by_cases hc : covAll dig (ℓ, e0) p
  · simp [hh, hhit, hc, hcov.mpr hc]
  · simp [hh, hhit, hc, mt hcov.mp hc]
  · simp [hh, hhit]
  · simp [hh, hhit]

theorem sum_locf_grp_eq {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ)
    (n : ℕ) (g : Fin 4) (v : ℕ) :
    (∑ ℓ : Fin 32, if grp ℓ.val = g then (locf dig n ℓ v : ℚ) else 0) =
      (1 / 4 : ℚ) * ∑ ℓ : Fin 32, (locf dig n ℓ v : ℚ) := by
  have hcard : ∀ ℓ : Fin 32, (∑ k : Fin 4, if grp (xorLow2 ℓ k).val = g then (1 : ℚ) else 0) = 1 := by
    intro ℓ
    have hnat : (∑ k : Fin 4, if grp (xorLow2 ℓ k).val = g then (1 : ℕ) else 0) = 1 := by
      revert ℓ g; decide
    have hq : (∑ k : Fin 4, ((if grp (xorLow2 ℓ k).val = g then (1 : ℕ) else 0 : ℕ) : ℚ)) = 1 := by
      rw [← Nat.cast_sum]
      exact_mod_cast hnat
    calc (∑ k : Fin 4, if grp (xorLow2 ℓ k).val = g then (1 : ℚ) else 0)
        = ∑ k : Fin 4, ((if grp (xorLow2 ℓ k).val = g then (1 : ℕ) else 0 : ℕ) : ℚ) :=
          Finset.sum_congr rfl fun k _ => by by_cases h : grp (xorLow2 ℓ k).val = g <;> simp [h]
      _ = 1 := hq
  have hLHS :
      (∑ k : Fin 4, ∑ ℓ : Fin 32, if grp (xorLow2 ℓ k).val = g then (locf dig n ℓ v : ℚ) else 0) =
        4 * (∑ ℓ : Fin 32, if grp ℓ.val = g then (locf dig n ℓ v : ℚ) else 0) := by
    have heach : ∀ k : Fin 4,
        (∑ ℓ : Fin 32, if grp (xorLow2 ℓ k).val = g then (locf dig n ℓ v : ℚ) else 0) =
          ∑ ℓ : Fin 32, if grp ℓ.val = g then (locf dig n ℓ v : ℚ) else 0 := by
      intro k
      let e : Fin 32 ≃ Fin 32 :=
        { toFun := fun ℓ => xorLow2 ℓ k
          invFun := fun ℓ => xorLow2 ℓ k
          left_inv := fun ℓ => xorLow2_invol ℓ k
          right_inv := fun ℓ => xorLow2_invol ℓ k }
      refine Fintype.sum_equiv e _ _ fun ℓ => ?_
      change (if grp (xorLow2 ℓ k).val = g then (locf dig n ℓ v : ℚ) else 0) =
        if grp (xorLow2 ℓ k).val = g then (locf dig n (xorLow2 ℓ k) v : ℚ) else 0
      rw [locf_xorLow2 dig n ℓ k v]
    simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hRHS :
      (∑ k : Fin 4, ∑ ℓ : Fin 32, if grp (xorLow2 ℓ k).val = g then (locf dig n ℓ v : ℚ) else 0) =
        ∑ ℓ : Fin 32, (locf dig n ℓ v : ℚ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ℓ _
    have hs :
        (∑ k : Fin 4, if grp (xorLow2 ℓ k).val = g then (locf dig n ℓ v : ℚ) else 0) =
          (locf dig n ℓ v : ℚ) * ∑ k : Fin 4, if grp (xorLow2 ℓ k).val = g then (1 : ℚ) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      by_cases hc : grp (xorLow2 ℓ k).val = g <;> simp [hc]
    rw [hs, hcard ℓ, mul_one]
  linarith

theorem sum_locf_pair_same_grp {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ)
    (n1 n2 v1 v2 : ℕ) :
    (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
      if grp ℓ1.val = grp ℓ2.val then (locf dig n1 ℓ1 v1 : ℚ) * (locf dig n2 ℓ2 v2 : ℚ) else 0) =
      (1 / 4 : ℚ) * (∑ ℓ1 : Fin 32, (locf dig n1 ℓ1 v1 : ℚ)) *
        (∑ ℓ2 : Fin 32, (locf dig n2 ℓ2 v2 : ℚ)) := by
  have h1 : ∀ ℓ1 : Fin 32,
      (∑ ℓ2 : Fin 32, if grp ℓ1.val = grp ℓ2.val then
          (locf dig n1 ℓ1 v1 : ℚ) * (locf dig n2 ℓ2 v2 : ℚ) else 0) =
        (locf dig n1 ℓ1 v1 : ℚ) *
          ∑ ℓ2 : Fin 32, if grp ℓ2.val = grp ℓ1.val then (locf dig n2 ℓ2 v2 : ℚ) else 0 := by
    intro ℓ1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ℓ2 _
    by_cases h : grp ℓ1.val = grp ℓ2.val
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
  simp_rw [h1, sum_locf_grp_eq]
  rw [← Finset.sum_mul]
  ring

theorem sum_locf_pair_diff_grp {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ)
    (n1 n2 v1 v2 : ℕ) :
    (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
      if grp ℓ1.val ≠ grp ℓ2.val then (locf dig n1 ℓ1 v1 : ℚ) * (locf dig n2 ℓ2 v2 : ℚ) else 0) =
      (3 / 4 : ℚ) * (∑ ℓ1 : Fin 32, (locf dig n1 ℓ1 v1 : ℚ)) *
        (∑ ℓ2 : Fin 32, (locf dig n2 ℓ2 v2 : ℚ)) := by
  have hsplit :
      (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, (locf dig n1 ℓ1 v1 : ℚ) * (locf dig n2 ℓ2 v2 : ℚ)) =
        (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
          if grp ℓ1.val = grp ℓ2.val then (locf dig n1 ℓ1 v1 : ℚ) * (locf dig n2 ℓ2 v2 : ℚ) else 0) +
        (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
          if grp ℓ1.val ≠ grp ℓ2.val then (locf dig n1 ℓ1 v1 : ℚ) * (locf dig n2 ℓ2 v2 : ℚ) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro ℓ1 _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro ℓ2 _
    by_cases h : grp ℓ1.val = grp ℓ2.val <;> simp [h]
  have htot :
      (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, (locf dig n1 ℓ1 v1 : ℚ) * (locf dig n2 ℓ2 v2 : ℚ)) =
        (∑ ℓ1 : Fin 32, (locf dig n1 ℓ1 v1 : ℚ)) * (∑ ℓ2 : Fin 32, (locf dig n2 ℓ2 v2 : ℚ)) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [htot, sum_locf_pair_same_grp] at hsplit
  linarith

/-- Outside the depth-3 blocks of `ℓ1` and `ℓ2`, XORing low 2 bits preserves `covAll` and hits. -/
def rotLR {C : Type} (ℓ1 ℓ2 : Fin 32) (k : Fin 4) (y : LR C) : LR C :=
  if ¬ sharesPrefix 3 y.1 ℓ1 ∧ ¬ sharesPrefix 3 y.1 ℓ2 then (xorLow2 y.1 k, y.2) else y

theorem rotLR_invol {C : Type} (ℓ1 ℓ2 : Fin 32) (k : Fin 4) (y : LR C) :
    rotLR ℓ1 ℓ2 k (rotLR ℓ1 ℓ2 k y) = y := by
  unfold rotLR
  by_cases h : ¬ sharesPrefix 3 y.1 ℓ1 ∧ ¬ sharesPrefix 3 y.1 ℓ2
  · rw [if_pos h]
    dsimp only
    rw [if_pos ⟨(sharesPrefix3_xorLow2 y.1 ℓ1 k).not.mpr h.1,
               (sharesPrefix3_xorLow2 y.1 ℓ2 k).not.mpr h.2⟩]
    exact Prod.ext (xorLow2_invol y.1 k) rfl
  · rw [if_neg h, if_neg h]

def rotLREquiv {C : Type} {q : ℕ} {U : Finset (Fin q)} (ℓ1 ℓ2 : Fin 32) (k : ↥U → Fin 4) :
    (↥U → LR C) ≃ (↥U → LR C) where
  toFun p u := rotLR ℓ1 ℓ2 (k u) (p u)
  invFun p u := rotLR ℓ1 ℓ2 (k u) (p u)
  left_inv p := funext fun u => rotLR_invol ℓ1 ℓ2 (k u) (p u)
  right_inv p := funext fun u => rotLR_invol ℓ1 ℓ2 (k u) (p u)

theorem rotLR_eq_left {C : Type} (ℓ1 ℓ2 : Fin 32) (k : Fin 4) (y : LR C) :
    (rotLR ℓ1 ℓ2 k y).1 = ℓ1 ↔ y.1 = ℓ1 := by
  unfold rotLR
  by_cases h : ¬ sharesPrefix 3 y.1 ℓ1 ∧ ¬ sharesPrefix 3 y.1 ℓ2
  · rw [if_pos h]
    have hn1 : xorLow2 y.1 k ≠ ℓ1 := by
      intro heq
      apply (sharesPrefix3_xorLow2 y.1 ℓ1 k).not.mpr h.1
      rw [heq]; exact sharesPrefix3_self ℓ1
    have hn2 : y.1 ≠ ℓ1 := by
      intro heq; apply h.1; rw [heq]; exact sharesPrefix3_self ℓ1
    simp [hn1, hn2]
  · rw [if_neg h]

theorem rotLR_eq_right {C : Type} (ℓ1 ℓ2 : Fin 32) (k : Fin 4) (y : LR C) :
    (rotLR ℓ1 ℓ2 k y).1 = ℓ2 ↔ y.1 = ℓ2 := by
  unfold rotLR
  by_cases h : ¬ sharesPrefix 3 y.1 ℓ1 ∧ ¬ sharesPrefix 3 y.1 ℓ2
  · rw [if_pos h]
    have hn1 : xorLow2 y.1 k ≠ ℓ2 := by
      intro heq
      apply (sharesPrefix3_xorLow2 y.1 ℓ2 k).not.mpr h.2
      rw [heq]; exact sharesPrefix3_self ℓ2
    have hn2 : y.1 ≠ ℓ2 := by
      intro heq; apply h.2; rw [heq]; exact sharesPrefix3_self ℓ2
    simp [hn1, hn2]
  · rw [if_neg h]

theorem rotLR_cov1 {C : Type} (dig : C → Fin 6 → ℕ) {ι : Type*}
    (ℓ1 ℓ2 : Fin 32) (e1 : C) (k : ι → Fin 4) (p : ι → LR C) :
    covAll dig (ℓ1, e1) (fun u => rotLR ℓ1 ℓ2 (k u) (p u)) ↔ covAll dig (ℓ1, e1) p := by
  unfold covAll req
  have hreq : ∀ u (i : Fin 6),
      reqV (ℓ1, dig e1) ((rotLR ℓ1 ℓ2 (k u) (p u)).1, dig (rotLR ℓ1 ℓ2 (k u) (p u)).2) i ↔
        reqV (ℓ1, dig e1) ((p u).1, dig (p u).2) i := by
    intro u i
    unfold rotLR
    by_cases h : ¬ sharesPrefix 3 (p u).1 ℓ1 ∧ ¬ sharesPrefix 3 (p u).1 ℓ2
    · rw [if_pos h]
      exact reqV_xor_low2 (dig e1) ℓ1 (p u).1 (dig (p u).2) h.1 (k u) i
    · rw [if_neg h]
  constructor
  · intro hc i; obtain ⟨u, hu⟩ := hc i; exact ⟨u, (hreq u i).mp hu⟩
  · intro hc i; obtain ⟨u, hu⟩ := hc i; exact ⟨u, (hreq u i).mpr hu⟩

theorem rotLR_cov2 {C : Type} (dig : C → Fin 6 → ℕ) {ι : Type*}
    (ℓ1 ℓ2 : Fin 32) (e2 : C) (k : ι → Fin 4) (p : ι → LR C) :
    covAll dig (ℓ2, e2) (fun u => rotLR ℓ1 ℓ2 (k u) (p u)) ↔ covAll dig (ℓ2, e2) p := by
  unfold covAll req
  have hreq : ∀ u (i : Fin 6),
      reqV (ℓ2, dig e2) ((rotLR ℓ1 ℓ2 (k u) (p u)).1, dig (rotLR ℓ1 ℓ2 (k u) (p u)).2) i ↔
        reqV (ℓ2, dig e2) ((p u).1, dig (p u).2) i := by
    intro u i
    unfold rotLR
    by_cases h : ¬ sharesPrefix 3 (p u).1 ℓ1 ∧ ¬ sharesPrefix 3 (p u).1 ℓ2
    · rw [if_pos h]
      exact reqV_xor_low2 (dig e2) ℓ2 (p u).1 (dig (p u).2) h.2 (k u) i
    · rw [if_neg h]
  constructor
  · intro hc i; obtain ⟨u, hu⟩ := hc i; exact ⟨u, (hreq u i).mp hu⟩
  · intro hc i; obtain ⟨u, hu⟩ := hc i; exact ⟨u, (hreq u i).mpr hu⟩

theorem rotLR_hitL1 {C : Type} {ι : Type*} [Fintype ι]
    (ℓ1 ℓ2 : Fin 32) (k : ι → Fin 4) (p : ι → LR C) :
    hitL (fun u => rotLR ℓ1 ℓ2 (k u) (p u)) ℓ1 = hitL p ℓ1 := by
  unfold hitL
  apply Finset.sum_congr rfl; intro u _
  simp [rotLR_eq_left]

theorem rotLR_hitL2 {C : Type} {ι : Type*} [Fintype ι]
    (ℓ1 ℓ2 : Fin 32) (k : ι → Fin 4) (p : ι → LR C) :
    hitL (fun u => rotLR ℓ1 ℓ2 (k u) (p u)) ℓ2 = hitL p ℓ2 := by
  unfold hitL
  apply Finset.sum_congr rfl; intro u _
  simp [rotLR_eq_right]

theorem rotLR_avg_prob4 {C : Type} (ℓ1 ℓ2 : Fin 32) (y : LR C) :
    Prob4 (fun g' => (1 / 4 : ℚ) * ∑ k : Fin 4, detDist (grp (rotLR ℓ1 ℓ2 k y).1.val) g') := by
  constructor
  · intro g'
    apply mul_nonneg (by norm_num)
    exact Finset.sum_nonneg fun k _ => (prob4_detDist _).1 g'
  · rw [← Finset.mul_sum, Finset.sum_comm]
    have h1 : ∀ k : Fin 4, (∑ g' : Fin 4, detDist (grp (rotLR ℓ1 ℓ2 k y).1.val) g') = 1 :=
      fun k => (prob4_detDist _).2
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num

theorem rotLR_avg_eq_detDist_of_eq {C : Type} (ℓ1 ℓ2 : Fin 32) (y : LR C)
    (hy : y.1 = ℓ1 ∨ y.1 = ℓ2) :
    (fun g' => (1 / 4 : ℚ) * ∑ k : Fin 4, detDist (grp (rotLR ℓ1 ℓ2 k y).1.val) g') =
      detDist (grp y.1.val) := by
  funext g'
  have heq : ∀ k : Fin 4, rotLR ℓ1 ℓ2 k y = y := by
    intro k; unfold rotLR
    rcases hy with h1 | h2
    · rw [if_neg]; rintro ⟨hs, _⟩; apply hs; rw [h1]; exact sharesPrefix3_self ℓ1
    · rw [if_neg]; rintro ⟨_, hs⟩; apply hs; rw [h2]; exact sharesPrefix3_self ℓ2
  simp_rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem rotLR_avg_le_quarter {C : Type} {ℓ1 ℓ2 : Fin 32} (hmod : grp ℓ1.val = grp ℓ2.val)
    (y : LR C) (hy1 : y.1 ≠ ℓ1) (hy2 : y.1 ≠ ℓ2) :
    (1 / 4 : ℚ) * ∑ k : Fin 4, detDist (grp (rotLR ℓ1 ℓ2 k y).1.val) (grp ℓ1.val) ≤ 1 / 4 := by
  by_cases h : ¬ sharesPrefix 3 y.1 ℓ1 ∧ ¬ sharesPrefix 3 y.1 ℓ2
  · have hr : ∀ k : Fin 4, rotLR ℓ1 ℓ2 k y = (xorLow2 y.1 k, y.2) := fun k => by
      unfold rotLR; rw [if_pos h]
    simp_rw [hr]
    rw [sum_detDist_xorLow2 y.1 (grp ℓ1.val), mul_one]
  · have hr : ∀ k : Fin 4, rotLR ℓ1 ℓ2 k y = y := fun k => by
      unfold rotLR; rw [if_neg h]
    simp_rw [hr]
    have hne_grp : grp y.1.val ≠ grp ℓ1.val := by
      rw [not_and_or, not_not, not_not] at h
      rcases h with hs1 | hs2
      · intro heq
        apply not_sharesPrefix3_of_mod4_eq hy1 ?_ hs1
        exact Fin.ext_iff.mp heq
      · intro heq
        apply not_sharesPrefix3_of_mod4_eq hy2 ?_ hs2
        have heq2 : grp y.1.val = grp ℓ2.val := heq.trans hmod
        exact Fin.ext_iff.mp heq2
    have hd0 : detDist (grp y.1.val) (grp ℓ1.val) = 0 := by unfold detDist; rw [if_neg hne_grp.symm]
    simp [hd0]

end SplitAndRot

/-! ### 3. Bounded monotonicity, `worst30Op`, and bounded `outFold` theorems -/

section BoundedOutFold

def Mono1Upto (B : ℕ) (g : ℕ → ℚ) : Prop := ∀ c, c < B → g c ≤ g (c + 1)

def Mono2Upto (B : ℕ) (M : ℕ → ℕ → ℚ) : Prop :=
  (∀ a b, a + b < B → M a b ≤ M (a + 1) b) ∧
  (∀ a b, a + b < B → M a b ≤ M a (b + 1))

def Skew2Upto (B : ℕ) (M : ℕ → ℕ → ℚ) : Prop :=
  ∀ a b, a + b < B → 2 * M a b ≤ M (a + 1) b + M a (b + 1)

theorem Mono1.mono1Upto {g : ℕ → ℚ} (h : Mono1 g) (B : ℕ) : Mono1Upto B g := fun c _ => h c
theorem Mono2.mono2Upto {M : ℕ → ℕ → ℚ} (h : Mono2 M) (B : ℕ) : Mono2Upto B M :=
  ⟨fun a b _ => h.1 a b, fun a b _ => h.2 a b⟩
theorem Skew2.skew2Upto {M : ℕ → ℕ → ℚ} (h : Skew2 M) (B : ℕ) : Skew2Upto B M :=
  fun a b _ => h a b
theorem Mono2.skew2 {M : ℕ → ℕ → ℚ} (h : Mono2 M) : Skew2 M := fun a b => by
  linarith [h.1 a b, h.2 a b]
theorem Mono2Upto.skew2Upto {B : ℕ} {M : ℕ → ℕ → ℚ} (h : Mono2Upto B M) : Skew2Upto B M :=
  fun a b hab => by linarith [h.1 a b hab, h.2 a b hab]

theorem opA_iter_mul_const (K a b : ℚ) (g : ℕ → ℚ) :
    ∀ n c, (opA a b)^[n] (fun x => K * g x) c = K * (opA a b)^[n] g c
  | 0, _ => rfl
  | n + 1, c => by
    simp only [Function.iterate_succ_apply']
    have hfn : (opA a b)^[n] (fun x => K * g x) = fun x => K * (opA a b)^[n] g x :=
      funext (opA_iter_mul_const K a b g n)
    rw [hfn, opA_mul_const]

theorem opB_iter_mul_const (K a b1 b2 : ℚ) (M : ℕ → ℕ → ℚ) :
    ∀ n c1 c2, (opB a b1 b2)^[n] (fun x y => K * M x y) c1 c2 = K * (opB a b1 b2)^[n] M c1 c2
  | 0, _, _ => rfl
  | n + 1, c1, c2 => by
    simp only [Function.iterate_succ_apply']
    have hfn : (opB a b1 b2)^[n] (fun x y => K * M x y) = fun x y => K * (opB a b1 b2)^[n] M x y :=
      funext fun x => funext (opB_iter_mul_const K a b1 b2 M n x)
    rw [hfn, opB_mul_const]

theorem opB_iter_linear_add_smul (a b1 b2 k : ℚ) (M1 M2 : ℕ → ℕ → ℚ) :
    ∀ n c1 c2, (opB a b1 b2)^[n] (fun x y => M1 x y + k * M2 x y) c1 c2 =
      (opB a b1 b2)^[n] M1 c1 c2 + k * (opB a b1 b2)^[n] M2 c1 c2
  | 0, _, _ => rfl
  | n + 1, c1, c2 => by
    simp only [Function.iterate_succ_apply', opB_def]
    rw [opB_iter_linear_add_smul a b1 b2 k M1 M2 n c1 c2,
        opB_iter_linear_add_smul a b1 b2 k M1 M2 n (c1 + 1) c2,
        opB_iter_linear_add_smul a b1 b2 k M1 M2 n c1 (c2 + 1)]
    ring

theorem opA_mono1Upto {B : ℕ} {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) {g : ℕ → ℚ}
    (hg : Mono1Upto (B + 1) g) : Mono1Upto B (opA a b g) := fun c hc => by
  simp only [opA_def]
  exact add_le_add (mul_le_mul_of_nonneg_left (hg c (by omega)) ha)
    (mul_le_mul_of_nonneg_left (hg (c + 1) (by omega)) hb)

theorem opA_iter_mono1Upto {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) {B m : ℕ} {g : ℕ → ℚ}
    (hg : Mono1Upto (B + m) g) : Mono1Upto B ((opA a b)^[m] g) := by
  induction m generalizing B with
  | zero => simpa using hg
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact opA_mono1Upto ha hb (ih (B := B + 1) (by rw [show B + 1 + m = B + (m + 1) by omega]; exact hg))

theorem opB_mono2Upto {B : ℕ} {a b1 b2 : ℚ} (ha : 0 ≤ a) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2)
    {M : ℕ → ℕ → ℚ} (hM : Mono2Upto (B + 1) M) : Mono2Upto B (opB a b1 b2 M) :=
  ⟨fun x y hxy => by
    simp only [opB_def]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · exact mul_le_mul_of_nonneg_left (hM.1 x y (by omega)) ha
    · exact mul_le_mul_of_nonneg_left (hM.1 (x + 1) y (by omega)) hb1
    · exact mul_le_mul_of_nonneg_left (hM.1 x (y + 1) (by omega)) hb2,
   fun x y hxy => by
    simp only [opB_def]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · exact mul_le_mul_of_nonneg_left (hM.2 x y (by omega)) ha
    · exact mul_le_mul_of_nonneg_left (hM.2 (x + 1) y (by omega)) hb1
    · exact mul_le_mul_of_nonneg_left (hM.2 x (y + 1) (by omega)) hb2⟩

theorem opB_iter_mono2Upto {a b1 b2 : ℚ} (ha : 0 ≤ a) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2)
    {B m : ℕ} {M : ℕ → ℕ → ℚ} (hM : Mono2Upto (B + m) M) :
    Mono2Upto B ((opB a b1 b2)^[m] M) := by
  induction m generalizing B with
  | zero => simpa using hM
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact opB_mono2Upto ha hb1 hb2 (ih (B := B + 1) (by rw [show B + 1 + m = B + (m + 1) by omega]; exact hM))

theorem opB_skew2Upto {B : ℕ} {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) {M : ℕ → ℕ → ℚ}
    (hM : Skew2Upto (B + 1) M) : Skew2Upto B (opB a b b M) := fun x y hxy => by
  simp only [opB_def]
  have h0 := hM x y (by omega)
  have h1 := hM (x + 1) y (by omega)
  have h2 := hM x (y + 1) (by omega)
  nlinarith

theorem opB_iter_skew2Upto {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) {B m : ℕ} {M : ℕ → ℕ → ℚ}
    (hM : Skew2Upto (B + m) M) : Skew2Upto B ((opB a b b)^[m] M) := by
  induction m generalizing B with
  | zero => simpa using hM
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact opB_skew2Upto ha hb (ih (B := B + 1) (by rw [show B + 1 + m = B + (m + 1) by omega]; exact hM))

theorem Mono2Upto.add_smul {B : ℕ} {M1 M2 : ℕ → ℕ → ℚ} (h1 : Mono2Upto B M1) (h2 : Mono2Upto B M2)
    {c : ℚ} (hc : 0 ≤ c) : Mono2Upto B (fun x y => M1 x y + c * M2 x y) :=
  ⟨fun a b hab => add_le_add (h1.1 a b hab) (mul_le_mul_of_nonneg_left (h2.1 a b hab) hc),
   fun a b hab => add_le_add (h1.2 a b hab) (mul_le_mul_of_nonneg_left (h2.2 a b hab) hc)⟩

theorem outFold_same_le_upto {q : ℕ} (g : Fin 4) (ℓ : Fin 32) {dist : Fin q → Fin 4 → ℚ}
    (hd : DistValid dist) (s : Finset (Fin q)) (hclean : ∀ a ∈ s, dist a g ≤ 1 / 4)
    {B : ℕ} {gs : ℕ → ℚ} (hgs : Mono1Upto B gs) (c : ℕ) (hcB : c + s.card ≤ B) :
    outFold g g ℓ ℓ dist s (fun a _ => gs a) c c ≤
      (1 / 4 : ℚ) ^ s.card * (op1 127)^[s.card] gs c := by
  suffices h : ∀ (S : Finset (Fin q)), S ⊆ s → ∀ (c' : ℕ), c' + S.card ≤ B →
      outFold g g ℓ ℓ dist S (fun a _ => gs a) c' c' ≤
        (1 / 4 : ℚ) ^ S.card * (op1 127)^[S.card] gs c' from
    h s Subset.rfl c hcB
  intro S
  induction S using Finset.induction_on with
  | empty => intro _ c' _; simp [outFold_empty]
  | @insert a S ha ih =>
    intro hsub c' hc'
    rw [card_insert_of_notMem ha] at hc'
    have hsubS : S ⊆ s := Subset.trans (subset_insert a S) hsub
    have hdiag : ∀ k, k + S.card ≤ B → outFold g g ℓ ℓ dist S (fun a _ => gs a) k k ≤
        (1 / 4 : ℚ) ^ S.card * (op1 127)^[S.card] gs k := fun k hk => ih hsubS k hk
    have ha_clean := hclean a (hsub (mem_insert_self a S))
    rw [card_insert_of_notMem ha, outFold_insert g g ℓ ℓ dist ha, stepOut1_same]
    have h1 := hd.1 a g
    have h2 := prob4_le_one (hd.prob4 a) g
    have hle1 : dist a g * outFold g g ℓ ℓ dist S (fun a _ => gs a) (c' + 1) (c' + 1) +
        (32 - dist a g) * outFold g g ℓ ℓ dist S (fun a _ => gs a) c' c' ≤
        dist a g * ((1 / 4 : ℚ) ^ S.card * (op1 127)^[S.card] gs (c' + 1)) +
        (32 - dist a g) * ((1 / 4 : ℚ) ^ S.card * (op1 127)^[S.card] gs c') := by
      refine add_le_add ?_ ?_
      · exact mul_le_mul_of_nonneg_left (hdiag (c' + 1) (by omega)) h1
      · exact mul_le_mul_of_nonneg_left (hdiag c' (by omega)) (by linarith)
    refine hle1.trans ?_
    have hmono' : ((op1 127)^[S.card] gs) c' ≤ ((op1 127)^[S.card] gs) (c' + 1) := by
      have hm := opA_iter_mono1Upto (a := (127 : ℚ)) (b := 1) (by norm_num) (by norm_num)
        (B := B - S.card) (m := S.card) (fun x hx => hgs x (by omega))
      exact hm c' (by omega)
    have hle2 :
        dist a g * ((1 / 4 : ℚ) ^ S.card * (op1 127)^[S.card] gs (c' + 1)) +
        (32 - dist a g) * ((1 / 4 : ℚ) ^ S.card * (op1 127)^[S.card] gs c') ≤
        (1 / 4 : ℚ) * ((1 / 4 : ℚ) ^ S.card * (op1 127)^[S.card] gs (c' + 1)) +
        (127 / 4 : ℚ) * ((1 / 4 : ℚ) ^ S.card * (op1 127)^[S.card] gs c') := by
      have hc0 : (0 : ℚ) ≤ (1 / 4 : ℚ) ^ S.card := by positivity
      have hdiff : 0 ≤ (1 / 4 - dist a g) * ((1 / 4 : ℚ) ^ S.card *
          ((op1 127)^[S.card] gs (c' + 1) - (op1 127)^[S.card] gs c')) :=
        mul_nonneg (by linarith) (mul_nonneg hc0 (sub_nonneg.2 hmono'))
      linarith
    refine hle2.trans (le_of_eq ?_)
    rw [Function.iterate_succ_apply']
    simp only [op1, opA_def, pow_succ]
    ring

theorem outFold_same_31_le_upto {q : ℕ} (g : Fin 4) (ℓ : Fin 32) {dist : Fin q → Fin 4 → ℚ}
    (hd : DistValid dist) (s : Finset (Fin q))
    {B : ℕ} {gs : ℕ → ℚ} (hgs : Mono1Upto B gs) (c : ℕ) (hcB : c + s.card ≤ B) :
    outFold g g ℓ ℓ dist s (fun a _ => gs a) c c ≤ (op1 31)^[s.card] gs c := by
  suffices h : ∀ (S : Finset (Fin q)), S ⊆ s → ∀ (c' : ℕ), c' + S.card ≤ B →
      outFold g g ℓ ℓ dist S (fun a _ => gs a) c' c' ≤ (op1 31)^[S.card] gs c' from
    h s Subset.rfl c hcB
  intro S
  induction S using Finset.induction_on with
  | empty => intro _ c' _; simp [outFold_empty]
  | @insert a S ha ih =>
    intro hsub c' hc'
    rw [card_insert_of_notMem ha] at hc'
    have hsubS : S ⊆ s := Subset.trans (subset_insert a S) hsub
    have hdiag : ∀ k, k + S.card ≤ B → outFold g g ℓ ℓ dist S (fun a _ => gs a) k k ≤
        (op1 31)^[S.card] gs k := fun k hk => ih hsubS k hk
    rw [card_insert_of_notMem ha, outFold_insert g g ℓ ℓ dist ha, stepOut1_same]
    have h1 := hd.1 a g
    have h2 := prob4_le_one (hd.prob4 a) g
    have hle1 : dist a g * outFold g g ℓ ℓ dist S (fun a _ => gs a) (c' + 1) (c' + 1) +
        (32 - dist a g) * outFold g g ℓ ℓ dist S (fun a _ => gs a) c' c' ≤
        dist a g * ((op1 31)^[S.card] gs (c' + 1)) +
        (32 - dist a g) * ((op1 31)^[S.card] gs c') :=
      add_le_add (mul_le_mul_of_nonneg_left (hdiag (c' + 1) (by omega)) h1)
        (mul_le_mul_of_nonneg_left (hdiag c' (by omega)) (by linarith))
    refine hle1.trans ?_
    have hmono' : ((op1 31)^[S.card] gs) c' ≤ ((op1 31)^[S.card] gs) (c' + 1) := by
      have hm := opA_iter_mono1Upto (a := (31 : ℚ)) (b := 1) (by norm_num) (by norm_num)
        (B := B - S.card) (m := S.card) (fun x hx => hgs x (by omega))
      exact hm c' (by omega)
    have hdiff : 0 ≤ (1 - dist a g) * ((op1 31)^[S.card] gs (c' + 1) - (op1 31)^[S.card] gs c') :=
      mul_nonneg (by linarith) (sub_nonneg.2 hmono')
    rw [Function.iterate_succ_apply']
    simp only [op1, opA_def]
    linarith

theorem outFold_ts_le_upto {q : ℕ} (g : Fin 4) {ℓ1 ℓ2 : Fin 32} (hne : ℓ1 ≠ ℓ2)
    {dist : Fin q → Fin 4 → ℚ} (hd : DistValid dist) (s : Finset (Fin q))
    (hclean : ∀ a ∈ s, dist a g ≤ 1 / 4) {B : ℕ} {M : ℕ → ℕ → ℚ} (hM : Skew2Upto B M)
    (c1 c2 : ℕ) (hcB : c1 + c2 + s.card ≤ B) :
    outFold g g ℓ1 ℓ2 dist s M c1 c2 ≤
      (1 / 4 : ℚ) ^ s.card * (op2 126)^[s.card] M c1 c2 := by
  suffices h : ∀ (S : Finset (Fin q)), S ⊆ s → ∀ (c1' c2' : ℕ), c1' + c2' + S.card ≤ B →
      outFold g g ℓ1 ℓ2 dist S M c1' c2' ≤
        (1 / 4 : ℚ) ^ S.card * (op2 126)^[S.card] M c1' c2' from
    h s Subset.rfl c1 c2 hcB
  intro S
  induction S using Finset.induction_on with
  | empty => intro _ c1' c2' _; simp [outFold_empty]
  | @insert a S ha ih =>
    intro hsub c1' c2' hc'
    rw [card_insert_of_notMem ha] at hc'
    have hsubS : S ⊆ s := Subset.trans (subset_insert a S) hsub
    have ha_clean := hclean a (hsub (mem_insert_self a S))
    rw [card_insert_of_notMem ha, outFold_insert g g ℓ1 ℓ2 dist ha, stepOut1_ts g hne]
    have h1 := hd.1 a g
    have hmw : 0 ≤ 32 - 2 * dist a g := by linarith
    have ih0 := ih hsubS c1' c2' (by omega)
    have ih1 := ih hsubS (c1' + 1) c2' (by omega)
    have ih2 := ih hsubS c1' (c2' + 1) (by omega)
    have hstep1 :
        opB (32 - 2 * dist a g) (dist a g) (dist a g) (outFold g g ℓ1 ℓ2 dist S M) c1' c2' ≤
          opB (32 - 2 * dist a g) (dist a g) (dist a g)
            (fun x y => (1 / 4 : ℚ) ^ S.card * (op2 126)^[S.card] M x y) c1' c2' := by
      simp only [opB_def]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ih0 hmw)
        (mul_le_mul_of_nonneg_left ih1 h1)) (mul_le_mul_of_nonneg_left ih2 h1)
    refine hstep1.trans ?_
    have hskew' : Skew2Upto (B - S.card) ((op2 126)^[S.card] M) :=
      opB_iter_skew2Upto (a := 126) (b := 1) (by norm_num) (by norm_num)
        (fun x y hxy => hM x y (by omega))
    have hsk := hskew' c1' c2' (by omega)
    have hc0 : (0 : ℚ) ≤ (1 / 4 : ℚ) ^ S.card := by positivity
    have hdiff : 0 ≤ (1 / 4 - dist a g) * ((1 / 4 : ℚ) ^ S.card *
        (((op2 126)^[S.card] M) (c1' + 1) c2' + ((op2 126)^[S.card] M) c1' (c2' + 1) -
          2 * ((op2 126)^[S.card] M) c1' c2')) :=
      mul_nonneg (by linarith) (mul_nonneg hc0 (sub_nonneg.2 hsk))
    have htarget :
        (1 / 4 : ℚ) ^ (S.card + 1) * (op2 126)^[S.card + 1] M c1' c2' =
          opB (126 / 4) (1 / 4) (1 / 4)
            (fun x y => (1 / 4 : ℚ) ^ S.card * (op2 126)^[S.card] M x y) c1' c2' := by
      rw [Function.iterate_succ_apply']
      simp only [op2, opB_def, pow_succ]; ring
    rw [htarget]
    simp only [opB_def]
    linarith

theorem outFold_ts_30_le_upto {q : ℕ} (g : Fin 4) {ℓ1 ℓ2 : Fin 32} (hne : ℓ1 ≠ ℓ2)
    {dist : Fin q → Fin 4 → ℚ} (hd : DistValid dist) (s : Finset (Fin q))
    {B : ℕ} {M : ℕ → ℕ → ℚ} (hM : Mono2Upto B M)
    (c1 c2 : ℕ) (hcB : c1 + c2 + s.card ≤ B) :
    outFold g g ℓ1 ℓ2 dist s M c1 c2 ≤ (op2 30)^[s.card] M c1 c2 := by
  suffices h : ∀ (S : Finset (Fin q)), S ⊆ s → ∀ (c1' c2' : ℕ), c1' + c2' + S.card ≤ B →
      outFold g g ℓ1 ℓ2 dist S M c1' c2' ≤ (op2 30)^[S.card] M c1' c2' from
    h s Subset.rfl c1 c2 hcB
  intro S
  induction S using Finset.induction_on with
  | empty => intro _ c1' c2' _; simp [outFold_empty]
  | @insert a S ha ih =>
    intro hsub c1' c2' hc'
    rw [card_insert_of_notMem ha] at hc'
    have hsubS : S ⊆ s := Subset.trans (subset_insert a S) hsub
    rw [card_insert_of_notMem ha, outFold_insert g g ℓ1 ℓ2 dist ha, stepOut1_ts g hne]
    have h1 := hd.1 a g
    have hp1 := prob4_le_one (hd.prob4 a) g
    have hmw : 0 ≤ 32 - 2 * dist a g := by linarith
    have ih0 := ih hsubS c1' c2' (by omega)
    have ih1 := ih hsubS (c1' + 1) c2' (by omega)
    have ih2 := ih hsubS c1' (c2' + 1) (by omega)
    have hstep1 :
        opB (32 - 2 * dist a g) (dist a g) (dist a g) (outFold g g ℓ1 ℓ2 dist S M) c1' c2' ≤
          opB (32 - 2 * dist a g) (dist a g) (dist a g) ((op2 30)^[S.card] M) c1' c2' := by
      simp only [opB_def]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ih0 hmw)
        (mul_le_mul_of_nonneg_left ih1 h1)) (mul_le_mul_of_nonneg_left ih2 h1)
    refine hstep1.trans ?_
    have hmono' : Mono2Upto (B - S.card) ((op2 30)^[S.card] M) :=
      opB_iter_mono2Upto (a := 30) (b1 := 1) (b2 := 1) (by norm_num) (by norm_num) (by norm_num)
        (⟨fun x y hxy => hM.1 x y (by omega), fun x y hxy => hM.2 x y (by omega)⟩)
    have hx := hmono'.1 c1' c2' (by omega)
    have hy := hmono'.2 c1' c2' (by omega)
    rw [Function.iterate_succ_apply']
    simp only [op2, opB_def]
    have d1 : (1 - dist a g) * ((op2 30)^[S.card] M c1' c2') ≤
        (1 - dist a g) * ((op2 30)^[S.card] M (c1' + 1) c2') :=
      mul_le_mul_of_nonneg_left hx (by linarith)
    have d2 : (1 - dist a g) * ((op2 30)^[S.card] M c1' c2') ≤
        (1 - dist a g) * ((op2 30)^[S.card] M c1' (c2' + 1)) :=
      mul_le_mul_of_nonneg_left hy (by linarith)
    linarith

theorem outFold_td_30_le_upto {q : ℕ} {g1 g2 : Fin 4} (hne : g1 ≠ g2) (ℓ1 ℓ2 : Fin 32)
    {dist : Fin q → Fin 4 → ℚ} (hd : DistValid dist) (s : Finset (Fin q))
    {B : ℕ} {M : ℕ → ℕ → ℚ} (hM : Mono2Upto B M)
    (c1 c2 : ℕ) (hcB : c1 + c2 + s.card ≤ B) :
    outFold g1 g2 ℓ1 ℓ2 dist s M c1 c2 ≤ (op2 30)^[s.card] M c1 c2 := by
  suffices h : ∀ (S : Finset (Fin q)), S ⊆ s → ∀ (c1' c2' : ℕ), c1' + c2' + S.card ≤ B →
      outFold g1 g2 ℓ1 ℓ2 dist S M c1' c2' ≤ (op2 30)^[S.card] M c1' c2' from
    h s Subset.rfl c1 c2 hcB
  intro S
  induction S using Finset.induction_on with
  | empty => intro _ c1' c2' _; simp [outFold_empty]
  | @insert a S ha ih =>
    intro hsub c1' c2' hc'
    rw [card_insert_of_notMem ha] at hc'
    have hsubS : S ⊆ s := Subset.trans (subset_insert a S) hsub
    rw [card_insert_of_notMem ha, outFold_insert g1 g2 ℓ1 ℓ2 dist ha, stepOut1_td hne]
    have h1 := hd.1 a g1
    have h2 := hd.1 a g2
    have hadd := prob4_add_le_one (hd.prob4 a) hne
    have hmw : 0 ≤ 32 - dist a g1 - dist a g2 := by linarith
    have ih0 := ih hsubS c1' c2' (by omega)
    have ih1 := ih hsubS (c1' + 1) c2' (by omega)
    have ih2 := ih hsubS c1' (c2' + 1) (by omega)
    have hstep1 :
        opB (32 - dist a g1 - dist a g2) (dist a g1) (dist a g2)
            (outFold g1 g2 ℓ1 ℓ2 dist S M) c1' c2' ≤
          opB (32 - dist a g1 - dist a g2) (dist a g1) (dist a g2)
            ((op2 30)^[S.card] M) c1' c2' := by
      simp only [opB_def]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ih0 hmw)
        (mul_le_mul_of_nonneg_left ih1 h1)) (mul_le_mul_of_nonneg_left ih2 h2)
    refine hstep1.trans ?_
    have hmono' : Mono2Upto (B - S.card) ((op2 30)^[S.card] M) :=
      opB_iter_mono2Upto (a := 30) (b1 := 1) (b2 := 1) (by norm_num) (by norm_num) (by norm_num)
        (⟨fun x y hxy => hM.1 x y (by omega), fun x y hxy => hM.2 x y (by omega)⟩)
    have hx := hmono'.1 c1' c2' (by omega)
    have hy := hmono'.2 c1' c2' (by omega)
    rw [Function.iterate_succ_apply']
    simp only [op2, opB_def]
    have d1 : (1 - dist a g1) * ((op2 30)^[S.card] M c1' c2') ≤
        (1 - dist a g1) * ((op2 30)^[S.card] M (c1' + 1) c2') :=
      mul_le_mul_of_nonneg_left hx (by linarith [prob4_le_one (hd.prob4 a) g1])
    have d2 : (1 - dist a g2) * ((op2 30)^[S.card] M c1' c2') ≤
        (1 - dist a g2) * ((op2 30)^[S.card] M c1' (c2' + 1)) :=
      mul_le_mul_of_nonneg_left hy (by linarith [prob4_le_one (hd.prob4 a) g2])
    linarith

private theorem stepOut1_td_le_op2_30_at {g1 g2 : Fin 4} (hne : g1 ≠ g2) (ℓ1 ℓ2 : Fin 32)
    {p : Fin 4 → ℚ} (hp : Prob4 p) {M : ℕ → ℕ → ℚ} (c1 c2 : ℕ)
    (hm1 : M c1 c2 ≤ M (c1 + 1) c2) (hm2 : M c1 c2 ≤ M c1 (c2 + 1)) :
    stepOut1 g1 g2 ℓ1 ℓ2 p M c1 c2 ≤ op2 30 M c1 c2 := by
  rw [stepOut1_td hne]
  simp only [op2, opB_def]
  have hp1 := prob4_le_one hp g1
  have hp2 := prob4_le_one hp g2
  have h1 : (1 - p g1) * M c1 c2 ≤ (1 - p g1) * M (c1 + 1) c2 :=
    mul_le_mul_of_nonneg_left hm1 (by linarith)
  have h2 : (1 - p g2) * M c1 c2 ≤ (1 - p g2) * M c1 (c2 + 1) :=
    mul_le_mul_of_nonneg_left hm2 (by linarith)
  linarith

private theorem stepOut1_td_le_op2_122_at {g1 g2 : Fin 4} (hne : g1 ≠ g2) (ℓ1 ℓ2 : Fin 32)
    {p : Fin 4 → ℚ} (_hp : Prob4 p) (hp1 : p g1 ≤ 8 / 31) (hp2 : p g2 ≤ 8 / 31)
    {M : ℕ → ℕ → ℚ} (c1 c2 : ℕ)
    (hm1 : M c1 c2 ≤ M (c1 + 1) c2) (hm2 : M c1 c2 ≤ M c1 (c2 + 1)) :
    stepOut1 g1 g2 ℓ1 ℓ2 p M c1 c2 ≤ (8 / 31 : ℚ) * op2 122 M c1 c2 := by
  rw [stepOut1_td hne]
  simp only [op2, opB_def]
  have h1 : (8 / 31 - p g1) * M c1 c2 ≤ (8 / 31 - p g1) * M (c1 + 1) c2 :=
    mul_le_mul_of_nonneg_left hm1 (by linarith)
  have h2 : (8 / 31 - p g2) * M c1 c2 ≤ (8 / 31 - p g2) * M c1 (c2 + 1) :=
    mul_le_mul_of_nonneg_left hm2 (by linarith)
  linarith

private theorem opB_dirty_clean_le_upto (K : ℕ) {B : ℕ} {M : ℕ → ℕ → ℚ} (hM : Mono2Upto B M) :
    ∀ k r c1 c2, k ≤ r → k ≤ K → c1 + c2 + r ≤ B →
      ((opB (30 / 32) (1 / 32) (1 / 32))^[k] ((opB (122 / 124) (1 / 124) (1 / 124))^[r - k] M)) c1 c2 ≤
        ((opB (30 / 32) (1 / 32) (1 / 32))^[min r K]
          ((opB (122 / 124) (1 / 124) (1 / 124))^[r - min r K] M)) c1 c2 := by
  intro k r c1 c2 hkr hkK hcB
  set d := min r K - k
  have h1 : k + d = min r K := by omega
  have h2 : r - k = d + (r - min r K) := by omega
  let A : (ℕ → ℕ → ℚ) → (ℕ → ℕ → ℚ) := opB (30 / 32) (1 / 32) (1 / 32)
  let Bm : (ℕ → ℕ → ℚ) → (ℕ → ℕ → ℚ) := opB (122 / 124) (1 / 124) (1 / 124)
  have hStep : ∀ (N : ℕ → ℕ → ℚ) (B' : ℕ), Mono2Upto B' N →
      ∀ x y, x + y < B' → Bm N x y ≤ A N x y := by
    intro N B' hN x y hxy
    simp only [A, Bm, opB_def]
    have hx := hN.1 x y hxy
    have hy := hN.2 x y hxy
    linarith
  have hMono : ∀ (N : ℕ → ℕ → ℚ) (B' m : ℕ), Mono2Upto (B' + m) N →
      ∀ x y, x + y ≤ B' → (Bm^[m] N) x y ≤ (A^[m] N) x y := by
    intro N B' m
    induction m generalizing B' with
    | zero => intro _ x y _; exact le_rfl
    | succ m ih =>
      intro hN x y hxy
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hN' : Mono2Upto ((B' + 1) + m) N := by rw [show B' + 1 + m = B' + (m + 1) by omega]; exact hN
      have h1' : A (Bm^[m] N) x y ≤ A (A^[m] N) x y := by
        simp only [A, opB_def]
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_le_mul_of_nonneg_left (ih (B' + 1) hN' x y (by omega)) (by norm_num)
        · exact mul_le_mul_of_nonneg_left (ih (B' + 1) hN' (x + 1) y (by omega)) (by norm_num)
        · exact mul_le_mul_of_nonneg_left (ih (B' + 1) hN' x (y + 1) (by omega)) (by norm_num)
      have hBmMono : Mono2Upto (B' + 1) (Bm^[m] N) :=
        opB_iter_mono2Upto (by norm_num) (by norm_num) (by norm_num) hN'
      have h2' : Bm (Bm^[m] N) x y ≤ A (Bm^[m] N) x y := hStep _ (B' + 1) hBmMono x y (by omega)
      exact h2'.trans h1'
  have houter : ∀ (N1 N2 : ℕ → ℕ → ℚ) (B' m : ℕ),
      (∀ x y, x + y ≤ B' + m → N1 x y ≤ N2 x y) →
      ∀ x y, x + y ≤ B' → (A^[m] N1) x y ≤ (A^[m] N2) x y := by
    intro N1 N2 B' m
    induction m generalizing B' with
    | zero => intro hxy x y hle; exact hxy x y (by simpa using hle)
    | succ m ih =>
      intro hxy x y hle
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hxy' : ∀ x y, x + y ≤ (B' + 1) + m → N1 x y ≤ N2 x y := by
        intro u v huv; exact hxy u v (by omega)
      simp only [A, opB_def]
      refine add_le_add (add_le_add ?_ ?_) ?_
      · exact mul_le_mul_of_nonneg_left (ih (B' + 1) hxy' x y (by omega)) (by norm_num)
      · exact mul_le_mul_of_nonneg_left (ih (B' + 1) hxy' (x + 1) y (by omega)) (by norm_num)
      · exact mul_le_mul_of_nonneg_left (ih (B' + 1) hxy' x (y + 1) (by omega)) (by norm_num)
  let baseN := Bm^[r - min r K] M
  have hmin_r : min r K ≤ r := Nat.min_le_left r K
  have hBaseMono : Mono2Upto (B - (r - min r K)) baseN :=
    opB_iter_mono2Upto (by norm_num) (by norm_num) (by norm_num)
      ⟨fun x y hxy => hM.1 x y (by omega), fun x y hxy => hM.2 x y (by omega)⟩
  calc
    (A^[k] (Bm^[r - k] M)) c1 c2
        = (A^[k] (Bm^[d] baseN)) c1 c2 := by rw [h2, Function.iterate_add_apply]
    _ ≤ (A^[k] (A^[d] baseN)) c1 c2 := by
        refine houter (Bm^[d] baseN) (A^[d] baseN) (c1 + c2) k ?_ c1 c2 (le_refl _)
        intro x y hxy
        refine hMono baseN (c1 + c2 + k) d ?_ x y hxy
        exact ⟨fun a b hab => hBaseMono.1 a b (by omega),
               fun a b hab => hBaseMono.2 a b (by omega)⟩
    _ = (A^[min r K] baseN) c1 c2 := by rw [← Function.iterate_add_apply, h1]

private theorem opB_iter_mul_const' (K a b1 b2 : ℚ) (M : ℕ → ℕ → ℚ) :
    ∀ n c1 c2, (opB a b1 b2)^[n] (fun u v => K * M u v) c1 c2 = K * (opB a b1 b2)^[n] M c1 c2
  | 0, _, _ => rfl
  | n + 1, c1, c2 => by
    simp only [Function.iterate_succ_apply']
    have hfn : (opB a b1 b2)^[n] (fun u v => K * M u v) = fun u v => K * (opB a b1 b2)^[n] M u v :=
      funext fun u => funext (opB_iter_mul_const' K a b1 b2 M n u)
    rw [hfn, opB_mul_const]

theorem outFold_td_le_upto {q : ℕ} {g1 g2 : Fin 4} (hne : g1 ≠ g2) (ℓ1 ℓ2 : Fin 32)
    {dist : Fin q → Fin 4 → ℚ} (hd : DistValid dist) (s D : Finset (Fin q))
    (hD : D ⊆ s) (hDK : D.card ≤ 12)
    (hclean : ∀ a ∈ s, a ∉ D → dist a g1 ≤ 8 / 31 ∧ dist a g2 ≤ 8 / 31)
    {B : ℕ} {M : ℕ → ℕ → ℚ} (hM : Mono2Upto B M) (c1 c2 : ℕ) (hcB : c1 + c2 + s.card ≤ B) :
    outFold g1 g2 ℓ1 ℓ2 dist s M c1 c2 ≤
      ((32 : ℚ) ^ s.card / ((32 : ℚ) ^ min s.card 12 * (124 : ℚ) ^ (s.card - min s.card 12))) *
        ((op2 30)^[min s.card 12] ((op2 122)^[s.card - min s.card 12] M)) c1 c2 := by
  have hclean_dirty : ∀ (S D0 : Finset (Fin q)), D0 ⊆ S →
      (∀ a ∈ S, a ∉ D0 → dist a g1 ≤ 8 / 31 ∧ dist a g2 ≤ 8 / 31) →
      ∀ x y, x + y + S.card ≤ B → outFold g1 g2 ℓ1 ℓ2 dist S M x y ≤
        (8 / 31 : ℚ) ^ (S.card - D0.card) *
          ((op2 30)^[D0.card] ((op2 122)^[S.card - D0.card] M)) x y := by
    intro S D0 hD0 hc0
    induction S using Finset.induction_on generalizing D0 with
    | empty =>
      have : D0 = ∅ := Finset.subset_empty.1 hD0
      subst this
      intro x y _; simp [outFold_empty]
    | @insert a S' ha ih =>
      by_cases haD : a ∈ D0
      · set D' := D0.erase a
        have hsub' : D' ⊆ S' := fun z hz => by
          obtain ⟨hza, hz0⟩ := mem_erase.1 hz
          exact (mem_insert.1 (hD0 hz0)).resolve_left hza
        have hc' : ∀ z ∈ S', z ∉ D' → dist z g1 ≤ 8 / 31 ∧ dist z g2 ≤ 8 / 31 :=
          fun z hz hnz => hc0 z (mem_insert_of_mem hz) fun hz0 =>
            hnz (mem_erase.2 ⟨fun hza => ha (hza ▸ hz), hz0⟩)
        have ih' := ih D' hsub' hc'
        have hcardS : (insert a S').card = S'.card + 1 := card_insert_of_notMem ha
        have hcardD : D0.card = D'.card + 1 := (card_erase_add_one haD).symm
        have hleD : D'.card ≤ S'.card := card_le_card hsub'
        intro x y hxy
        rw [outFold_insert g1 g2 ℓ1 ℓ2 dist ha]
        have hle1 : stepOut1 g1 g2 ℓ1 ℓ2 (dist a) (outFold g1 g2 ℓ1 ℓ2 dist S' M) x y ≤
            stepOut1 g1 g2 ℓ1 ℓ2 (dist a) (fun u v => (8 / 31 : ℚ) ^ (S'.card - D'.card) *
              ((op2 30)^[D'.card] ((op2 122)^[S'.card - D'.card] M)) u v) x y := by
          rw [stepOut1_td hne, stepOut1_td hne]
          simp only [opB_def]
          have h1 := hd.1 a g1
          have h2 := hd.1 a g2
          have hmw : 0 ≤ 32 - dist a g1 - dist a g2 := by linarith [prob4_add_le_one (hd.prob4 a) hne]
          exact add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left (ih' x y (by omega)) hmw)
            (mul_le_mul_of_nonneg_left (ih' (x + 1) y (by omega)) h1))
            (mul_le_mul_of_nonneg_left (ih' x (y + 1) (by omega)) h2)
        refine hle1.trans ?_
        have hmono' : Mono2Upto (B - S'.card) (fun u v => (8 / 31 : ℚ) ^ (S'.card - D'.card) *
            ((op2 30)^[D'.card] ((op2 122)^[S'.card - D'.card] M)) u v) := by
          have h122 := opB_iter_mono2Upto (a := 122) (b1 := 1) (b2 := 1) (by norm_num) (by norm_num) (by norm_num)
            (B := B - S'.card + D'.card) (m := S'.card - D'.card)
            ⟨fun u v huv => hM.1 u v (by omega), fun u v huv => hM.2 u v (by omega)⟩
          have h30 := opB_iter_mono2Upto (a := 30) (b1 := 1) (b2 := 1) (by norm_num) (by norm_num) (by norm_num)
            (B := B - S'.card) (m := D'.card) h122
          have hc : (0 : ℚ) ≤ (8 / 31 : ℚ) ^ (S'.card - D'.card) := by positivity
          exact ⟨fun u v huv => mul_le_mul_of_nonneg_left (h30.1 u v huv) hc,
                 fun u v huv => mul_le_mul_of_nonneg_left (h30.2 u v huv) hc⟩
        have hlt : x + y < B - S'.card := by rw [hcardS] at hxy; omega
        refine (stepOut1_td_le_op2_30_at hne ℓ1 ℓ2 (hd.prob4 a) x y
          (hmono'.1 x y hlt) (hmono'.2 x y hlt)).trans (le_of_eq ?_)
        rw [hcardS, hcardD, show (S'.card + 1) - (D'.card + 1) = S'.card - D'.card by omega,
          Function.iterate_succ_apply']
        simp only [op2, opB_def]; ring
      · have hsub' : D0 ⊆ S' := fun z hz => (mem_insert.1 (hD0 hz)).resolve_left (fun h => haD (h ▸ hz))
        have hc' : ∀ z ∈ S', z ∉ D0 → dist z g1 ≤ 8 / 31 ∧ dist z g2 ≤ 8 / 31 :=
          fun z hz hn => hc0 z (mem_insert_of_mem hz) hn
        have ih' := ih D0 hsub' hc'
        have hcardS : (insert a S').card = S'.card + 1 := card_insert_of_notMem ha
        have hleD : D0.card ≤ S'.card := card_le_card hsub'
        intro x y hxy
        rw [outFold_insert g1 g2 ℓ1 ℓ2 dist ha]
        have hle1 : stepOut1 g1 g2 ℓ1 ℓ2 (dist a) (outFold g1 g2 ℓ1 ℓ2 dist S' M) x y ≤
            stepOut1 g1 g2 ℓ1 ℓ2 (dist a) (fun u v => (8 / 31 : ℚ) ^ (S'.card - D0.card) *
              ((op2 30)^[D0.card] ((op2 122)^[S'.card - D0.card] M)) u v) x y := by
          rw [stepOut1_td hne, stepOut1_td hne]
          simp only [opB_def]
          have h1 := hd.1 a g1
          have h2 := hd.1 a g2
          have hmw : 0 ≤ 32 - dist a g1 - dist a g2 := by linarith [prob4_add_le_one (hd.prob4 a) hne]
          exact add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left (ih' x y (by omega)) hmw)
            (mul_le_mul_of_nonneg_left (ih' (x + 1) y (by omega)) h1))
            (mul_le_mul_of_nonneg_left (ih' x (y + 1) (by omega)) h2)
        refine hle1.trans ?_
        have hmono' : Mono2Upto (B - S'.card) (fun u v => (8 / 31 : ℚ) ^ (S'.card - D0.card) *
            ((op2 30)^[D0.card] ((op2 122)^[S'.card - D0.card] M)) u v) := by
          have h122 := opB_iter_mono2Upto (a := 122) (b1 := 1) (b2 := 1) (by norm_num) (by norm_num) (by norm_num)
            (B := B - S'.card + D0.card) (m := S'.card - D0.card)
            ⟨fun u v huv => hM.1 u v (by omega), fun u v huv => hM.2 u v (by omega)⟩
          have h30 := opB_iter_mono2Upto (a := 30) (b1 := 1) (b2 := 1) (by norm_num) (by norm_num) (by norm_num)
            (B := B - S'.card) (m := D0.card) h122
          have hc : (0 : ℚ) ≤ (8 / 31 : ℚ) ^ (S'.card - D0.card) := by positivity
          exact ⟨fun u v huv => mul_le_mul_of_nonneg_left (h30.1 u v huv) hc,
                 fun u v huv => mul_le_mul_of_nonneg_left (h30.2 u v huv) hc⟩
        have hca := hc0 a (mem_insert_self a S') haD
        have hlt : x + y < B - S'.card := by rw [hcardS] at hxy; omega
        refine (stepOut1_td_le_op2_122_at hne ℓ1 ℓ2 (hd.prob4 a) hca.1 hca.2 x y
          (hmono'.1 x y hlt) (hmono'.2 x y hlt)).trans (le_of_eq ?_)
        rw [hcardS, show S'.card + 1 - D0.card = (S'.card - D0.card) + 1 by omega]
        have hpull : (8 / 31 : ℚ) * op2 122 (fun u v => (8 / 31 : ℚ) ^ (S'.card - D0.card) *
            ((op2 30)^[D0.card] ((op2 122)^[S'.card - D0.card] M)) u v) x y =
            (8 / 31 : ℚ) ^ (S'.card - D0.card + 1) *
              (op2 122 ((op2 30)^[D0.card] ((op2 122)^[S'.card - D0.card] M))) x y := by
          simp only [op2, opB_def, pow_succ]; ring
        rw [hpull]
        congr 1
        have hcmm := opB_iter_comm 122 1 1 30 1 1 ((op2 122)^[S'.card - D0.card] M) D0.card
        have heq := congrFun (congrFun hcmm x) y
        simpa [op2, Function.iterate_succ_apply'] using heq
  have h1 := hclean_dirty s D hD hclean c1 c2 hcB
  have hle_s : D.card ≤ s.card := card_le_card hD
  have hdc := opB_dirty_clean_le_upto 12 hM D.card s.card c1 c2 hle_s hDK hcB
  have hnorm1 : ∀ (k m : ℕ) (u v : ℕ),
      ((opB (30 / 32) (1 / 32) (1 / 32))^[k] ((opB (122 / 124) (1 / 124) (1 / 124))^[m] M)) u v =
        (1 / 32 : ℚ) ^ k * (1 / 124 : ℚ) ^ m *
          ((op2 30)^[k] ((op2 122)^[m] M)) u v := by
    intro k m u v
    have hinner : ((opB (122 / 124) (1 / 124) (1 / 124))^[m] M) =
        fun x y => (1 / 124 : ℚ) ^ m * ((op2 122)^[m] M) x y := by
      funext x y
      have hs := opB_iter_scale (1 / 124 : ℚ) 122 1 1 M m x y
      rw [show (1 / 124 : ℚ) * 122 = 122 / 124 by ring, show (1 / 124 : ℚ) * 1 = 1 / 124 by ring] at hs
      simpa [op2] using hs
    rw [hinner, opB_iter_mul_const']
    have houter := opB_iter_scale (1 / 32 : ℚ) 30 1 1 ((op2 122)^[m] M) k u v
    rw [show (1 / 32 : ℚ) * 30 = 30 / 32 by ring, show (1 / 32 : ℚ) * 1 = 1 / 32 by ring] at houter
    rw [houter]; simp only [op2]; ring
  rw [hnorm1 D.card (s.card - D.card) c1 c2,
      hnorm1 (min s.card 12) (s.card - min s.card 12) c1 c2] at hdc
  have hmul32 := mul_le_mul_of_nonneg_left hdc (by positivity : (0 : ℚ) ≤ (32 : ℚ) ^ s.card)
  have hlhs : (32 : ℚ) ^ s.card * ((1 / 32 : ℚ) ^ D.card * (1 / 124 : ℚ) ^ (s.card - D.card) *
      ((op2 30)^[D.card] ((op2 122)^[s.card - D.card] M)) c1 c2) =
      (8 / 31 : ℚ) ^ (s.card - D.card) *
        ((op2 30)^[D.card] ((op2 122)^[s.card - D.card] M)) c1 c2 := by
    have hpow : (32 : ℚ) ^ s.card = (32 : ℚ) ^ D.card * (32 : ℚ) ^ (s.card - D.card) := by
      rw [← pow_add, Nat.add_sub_cancel' hle_s]
    rw [hpow, show (8 / 31 : ℚ) = (32 : ℚ) * (1 / 124 : ℚ) by norm_num, mul_pow]
    have hc32 : (32 : ℚ) ^ D.card * (1 / 32 : ℚ) ^ D.card = 1 := by
      rw [← mul_pow]; norm_num
    calc (32 : ℚ) ^ D.card * (32 : ℚ) ^ (s.card - D.card) *
          ((1 / 32 : ℚ) ^ D.card * (1 / 124 : ℚ) ^ (s.card - D.card) *
            ((op2 30)^[D.card] ((op2 122)^[s.card - D.card] M)) c1 c2)
        = ((32 : ℚ) ^ D.card * (1 / 32 : ℚ) ^ D.card) *
            ((32 : ℚ) ^ (s.card - D.card) * (1 / 124 : ℚ) ^ (s.card - D.card)) *
            ((op2 30)^[D.card] ((op2 122)^[s.card - D.card] M)) c1 c2 := by ring
      _ = _ := by rw [hc32, one_mul]
  have hrhs : (32 : ℚ) ^ s.card * ((1 / 32 : ℚ) ^ min s.card 12 * (1 / 124 : ℚ) ^ (s.card - min s.card 12) *
      ((op2 30)^[min s.card 12] ((op2 122)^[s.card - min s.card 12] M)) c1 c2) =
      ((32 : ℚ) ^ s.card / ((32 : ℚ) ^ min s.card 12 * (124 : ℚ) ^ (s.card - min s.card 12))) *
        ((op2 30)^[min s.card 12] ((op2 122)^[s.card - min s.card 12] M)) c1 c2 := by
    simp only [one_div, inv_pow]; ring
  rw [hlhs, hrhs] at hmul32
  exact h1.trans hmul32

/-- Worst-case 1-step operator for `g1 ≠ g2` without requiring monotonicity. -/
def worst30Op (M : ℕ → ℕ → ℚ) (c1 c2 : ℕ) : ℚ :=
  max (max (M (c1 + 1) c2 + 31 * M c1 c2) (M c1 (c2 + 1) + 31 * M c1 c2)) (32 * M c1 c2)

theorem worst30Op_mono {M1 M2 : ℕ → ℕ → ℚ} (h : ∀ x y, M1 x y ≤ M2 x y) (c1 c2 : ℕ) :
    worst30Op M1 c1 c2 ≤ worst30Op M2 c1 c2 := by
  unfold worst30Op
  refine max_le_max (max_le_max ?_ ?_) ?_
  · linarith [h (c1 + 1) c2, h c1 c2]
  · linarith [h c1 (c2 + 1), h c1 c2]
  · linarith [h c1 c2]

theorem worst30Op_iter_mul_const {K : ℚ} (hK : 0 ≤ K) (M : ℕ → ℕ → ℚ) :
    ∀ n c1 c2, worst30Op^[n] (fun x y => K * M x y) c1 c2 = K * worst30Op^[n] M c1 c2
  | 0, _, _ => rfl
  | n + 1, c1, c2 => by
    simp only [Function.iterate_succ_apply']
    have hfn : worst30Op^[n] (fun x y => K * M x y) = fun x y => K * worst30Op^[n] M x y :=
      funext fun x => funext (worst30Op_iter_mul_const hK M n x)
    rw [hfn, worst30Op, worst30Op]
    rw [show K * worst30Op^[n] M (c1 + 1) c2 + 31 * (K * worst30Op^[n] M c1 c2) =
          K * (worst30Op^[n] M (c1 + 1) c2 + 31 * worst30Op^[n] M c1 c2) by ring,
        show K * worst30Op^[n] M c1 (c2 + 1) + 31 * (K * worst30Op^[n] M c1 c2) =
          K * (worst30Op^[n] M c1 (c2 + 1) + 31 * worst30Op^[n] M c1 c2) by ring,
        show 32 * (K * worst30Op^[n] M c1 c2) = K * (32 * worst30Op^[n] M c1 c2) by ring,
        ← mul_max_of_nonneg _ _ hK, ← mul_max_of_nonneg _ _ hK]

theorem stepOut1_td_le_worst30 {g1 g2 : Fin 4} (hne : g1 ≠ g2) (ℓ1 ℓ2 : Fin 32)
    {p : Fin 4 → ℚ} (hp : Prob4 p) (M : ℕ → ℕ → ℚ) (c1 c2 : ℕ) :
    stepOut1 g1 g2 ℓ1 ℓ2 p M c1 c2 ≤ worst30Op M c1 c2 := by
  rw [stepOut1_td hne]
  simp only [opB_def]
  set A := M (c1 + 1) c2 + 31 * M c1 c2
  set Bm := M c1 (c2 + 1) + 31 * M c1 c2
  set C0 := 32 * M c1 c2
  have hp1 := hp.1 g1
  have hp2 := hp.1 g2
  have hadd := prob4_add_le_one hp hne
  have hid : (32 - p g1 - p g2) * M c1 c2 + p g1 * M (c1 + 1) c2 + p g2 * M c1 (c2 + 1) =
      p g1 * A + p g2 * Bm + (1 - p g1 - p g2) * C0 := by
    dsimp only [A, Bm, C0]; ring
  rw [hid]
  have hA : A ≤ worst30Op M c1 c2 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hB : Bm ≤ worst30Op M c1 c2 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC : C0 ≤ worst30Op M c1 c2 := le_max_right _ _
  calc p g1 * A + p g2 * Bm + (1 - p g1 - p g2) * C0
      ≤ p g1 * worst30Op M c1 c2 + p g2 * worst30Op M c1 c2 + (1 - p g1 - p g2) * worst30Op M c1 c2 :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hA hp1)
          (mul_le_mul_of_nonneg_left hB hp2))
          (mul_le_mul_of_nonneg_left hC (by linarith))
    _ = worst30Op M c1 c2 := by ring

theorem outFold_td_worst30_le {q : ℕ} {g1 g2 : Fin 4} (hne : g1 ≠ g2) (ℓ1 ℓ2 : Fin 32)
    {dist : Fin q → Fin 4 → ℚ} (hd : DistValid dist) (s : Finset (Fin q))
    (M : ℕ → ℕ → ℚ) (c1 c2 : ℕ) :
    outFold g1 g2 ℓ1 ℓ2 dist s M c1 c2 ≤ worst30Op^[s.card] M c1 c2 := by
  induction s using Finset.induction_on generalizing c1 c2 with
  | empty => simp [outFold_empty]
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha, outFold_insert g1 g2 ℓ1 ℓ2 dist ha]
    refine (stepOut1_pointwise_le g1 g2 ℓ1 ℓ2 (hd.prob4 a) ih c1 c2).trans ?_
    rw [Function.iterate_succ_apply']
    exact stepOut1_td_le_worst30 hne ℓ1 ℓ2 (hd.prob4 a) (worst30Op^[s.card] M) c1 c2

theorem stepOut1_outFold_comm {q : ℕ} (g1 g2 : Fin 4) (ℓ1 ℓ2 : Fin 32)
    (dist : Fin q → Fin 4 → ℚ) (s : Finset (Fin q)) (p : Fin 4 → ℚ) (M : ℕ → ℕ → ℚ) :
    ∀ c1 c2, stepOut1 g1 g2 ℓ1 ℓ2 p (outFold g1 g2 ℓ1 ℓ2 dist s M) c1 c2 =
      outFold g1 g2 ℓ1 ℓ2 dist s (stepOut1 g1 g2 ℓ1 ℓ2 p M) c1 c2 := by
  induction s using Finset.induction_on with
  | empty => intro c1 c2; simp [outFold_empty]
  | @insert a s ha ih =>
    intro c1 c2
    rw [outFold_insert g1 g2 ℓ1 ℓ2 dist ha, outFold_insert g1 g2 ℓ1 ℓ2 dist ha]
    rw [stepOut1_comm g1 g2 ℓ1 ℓ2 p (dist a)]
    have hfn : outFold g1 g2 ℓ1 ℓ2 dist s (stepOut1 g1 g2 ℓ1 ℓ2 p M) =
        fun x y => stepOut1 g1 g2 ℓ1 ℓ2 p (outFold g1 g2 ℓ1 ℓ2 dist s M) x y :=
      funext fun x => funext fun y => (ih x y).symm
    rw [hfn]

theorem outFold_union {q : ℕ} (g1 g2 : Fin 4) (ℓ1 ℓ2 : Fin 32) (dist : Fin q → Fin 4 → ℚ)
    {s1 s2 : Finset (Fin q)} (hd : Disjoint s1 s2) (M : ℕ → ℕ → ℚ) (c1 c2 : ℕ) :
    outFold g1 g2 ℓ1 ℓ2 dist (s1 ∪ s2) M c1 c2 =
      outFold g1 g2 ℓ1 ℓ2 dist s1 (outFold g1 g2 ℓ1 ℓ2 dist s2 M) c1 c2 := by
  induction s1 using Finset.induction_on generalizing c1 c2 with
  | empty => simp [outFold_empty]
  | @insert a s1' ha ih =>
    have ha2 : a ∉ s2 := Finset.disjoint_left.1 hd (mem_insert_self a s1')
    have hau : a ∉ s1' ∪ s2 := by simp [ha, ha2]
    have hd' : Disjoint s1' s2 := Finset.disjoint_of_subset_left (subset_insert a s1') hd
    rw [Finset.insert_union, outFold_insert g1 g2 ℓ1 ℓ2 dist hau,
        outFold_insert g1 g2 ℓ1 ℓ2 dist ha]
    have hfn : outFold g1 g2 ℓ1 ℓ2 dist (s1' ∪ s2) M =
        outFold g1 g2 ℓ1 ℓ2 dist s1' (outFold g1 g2 ℓ1 ℓ2 dist s2 M) :=
      funext fun x => funext fun y => ih hd' x y
    rw [hfn]

theorem outFold_det_ts {q : ℕ} (g : Fin 4) {ℓ1 ℓ2 : Fin 32} (hne : ℓ1 ≠ ℓ2)
    {dist : Fin q → Fin 4 → ℚ} (S : Finset (Fin q)) (hd : ∀ a ∈ S, dist a = detDist g)
    (M : ℕ → ℕ → ℚ) (c1 c2 : ℕ) :
    outFold g g ℓ1 ℓ2 dist S M c1 c2 = (op2 30)^[S.card] M c1 c2 := by
  induction S using Finset.induction_on generalizing c1 c2 with
  | empty => simp [outFold_empty]
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha, outFold_insert g g ℓ1 ℓ2 dist ha,
        hd a (mem_insert_self a S), stepOut1_ts g hne]
    have hfn : outFold g g ℓ1 ℓ2 dist S M = (op2 30)^[S.card] M :=
      funext fun x => funext fun y => ih (fun z hz => hd z (mem_insert_of_mem hz)) x y
    rw [hfn, Function.iterate_succ_apply']
    simp only [op2, opB_def, detDist, ↓reduceIte]
    ring

theorem outFold_td_indep_leaf {q : ℕ} {g1 g2 : Fin 4} (hne : g1 ≠ g2) (ℓ1 ℓ2 ℓ0 : Fin 32)
    (dist : Fin q → Fin 4 → ℚ) (s : Finset (Fin q)) (M : ℕ → ℕ → ℚ) (c1 c2 : ℕ) :
    outFold g1 g2 ℓ1 ℓ2 dist s M c1 c2 = outFold g1 g2 ℓ0 ℓ0 dist s M c1 c2 := by
  induction s using Finset.induction_on generalizing c1 c2 with
  | empty => simp [outFold_empty]
  | @insert a s ha ih =>
    rw [outFold_insert g1 g2 ℓ1 ℓ2 dist ha, outFold_insert g1 g2 ℓ0 ℓ0 dist ha,
        stepOut1_td hne, stepOut1_td hne]
    have hfn : outFold g1 g2 ℓ1 ℓ2 dist s M = outFold g1 g2 ℓ0 ℓ0 dist s M :=
      funext fun x => funext fun y => ih x y
    rw [hfn]

theorem stepOut1_ts_le_max32 (g : Fin 4) {ℓ1 ℓ2 : Fin 32} (hne : ℓ1 ≠ ℓ2)
    {p : Fin 4 → ℚ} (hp : Prob4 p) (M : ℕ → ℕ → ℚ) (c1 c2 : ℕ) :
    stepOut1 g g ℓ1 ℓ2 p M c1 c2 ≤ max (32 * M c1 c2) (op2 30 M c1 c2) := by
  rw [stepOut1_ts g hne]
  simp only [op2, opB_def, one_mul]
  have h0 := hp.1 g
  have h1 := prob4_le_one hp g
  have hid : (32 - 2 * p g) * M c1 c2 + p g * M (c1 + 1) c2 + p g * M c1 (c2 + 1) =
      (1 - p g) * (32 * M c1 c2) + p g * (30 * M c1 c2 + M (c1 + 1) c2 + M c1 (c2 + 1)) := by ring
  rw [hid]
  set mx := max (32 * M c1 c2) (30 * M c1 c2 + M (c1 + 1) c2 + M c1 (c2 + 1))
  calc (1 - p g) * (32 * M c1 c2) + p g * (30 * M c1 c2 + M (c1 + 1) c2 + M c1 (c2 + 1))
      ≤ (1 - p g) * mx + p g * mx :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) h0)
    _ = mx := by ring

end BoundedOutFold

/-! ### 4. Sum grouping and 32-leaf splitting helpers -/

section Grouping

private theorem sum_pull2 {α β γ : Type*} (s : Finset α) (P : Finset β) (R : Finset γ)
    (f : α → β → γ → ℚ) :
    (∑ x ∈ s, ∑ p ∈ P, ∑ r ∈ R, f x p r) = ∑ p ∈ P, ∑ r ∈ R, ∑ x ∈ s, f x p r := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p _
  exact Finset.sum_comm

theorem sum_clamp4_Ico (s1 t1 s2 t2 : Finset ℕ) (a1 b1 a2 b2 : ℕ) (φ ψ : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hφ : ∀ v1 ∈ s1, ∀ x1 ∈ t1, ∀ v2 ∈ s2, ∀ x2 ∈ t2, φ v1 x1 v2 x2 ∈ Ico a1 b1)
    (hψ : ∀ v1 ∈ s1, ∀ x1 ∈ t1, ∀ v2 ∈ s2, ∀ x2 ∈ t2, ψ v1 x1 v2 x2 ∈ Ico a2 b2)
    (F : ℕ → ℕ → ℕ → ℕ → ℚ) (G : ℕ → ℕ → ℚ) :
    ∑ v1 ∈ s1, ∑ x1 ∈ t1, ∑ v2 ∈ s2, ∑ x2 ∈ t2, G (φ v1 x1 v2 x2) (ψ v1 x1 v2 x2) * F v1 x1 v2 x2 =
      ∑ p ∈ Ico a1 b1, ∑ r ∈ Ico a2 b2, G p r *
        ∑ v1 ∈ s1, ∑ x1 ∈ t1, ∑ v2 ∈ s2, ∑ x2 ∈ t2,
          if φ v1 x1 v2 x2 = p ∧ ψ v1 x1 v2 x2 = r then F v1 x1 v2 x2 else 0 := by
  have hpt : ∀ v1 ∈ s1, ∀ x1 ∈ t1, ∀ v2 ∈ s2, ∀ x2 ∈ t2,
      G (φ v1 x1 v2 x2) (ψ v1 x1 v2 x2) * F v1 x1 v2 x2 =
        ∑ p ∈ Ico a1 b1, ∑ r ∈ Ico a2 b2,
          if φ v1 x1 v2 x2 = p ∧ ψ v1 x1 v2 x2 = r then G p r * F v1 x1 v2 x2 else 0 := by
    intro v1 hv1 x1 hx1 v2 hv2 x2 hx2
    have e1 : ∀ p, (∑ r ∈ Ico a2 b2, if φ v1 x1 v2 x2 = p ∧ ψ v1 x1 v2 x2 = r then
          G p r * F v1 x1 v2 x2 else 0) =
        if φ v1 x1 v2 x2 = p then G p (ψ v1 x1 v2 x2) * F v1 x1 v2 x2 else 0 := by
      intro p
      by_cases hp : φ v1 x1 v2 x2 = p
      · rw [if_pos hp, Finset.sum_eq_single (ψ v1 x1 v2 x2)]
        · rw [if_pos ⟨hp, rfl⟩]
        · intro r _ hr; rw [if_neg]; rintro ⟨_, h2⟩; exact hr h2.symm
        · intro hr; exact absurd (hψ v1 hv1 x1 hx1 v2 hv2 x2 hx2) hr
      · rw [if_neg hp]
        exact Finset.sum_eq_zero fun r _ => if_neg fun ⟨h1, _⟩ => hp h1
    simp_rw [e1]
    rw [Finset.sum_ite_eq, if_pos (hφ v1 hv1 x1 hx1 v2 hv2 x2 hx2)]
  have h1 :
      (∑ v1 ∈ s1, ∑ x1 ∈ t1, ∑ v2 ∈ s2, ∑ x2 ∈ t2, G (φ v1 x1 v2 x2) (ψ v1 x1 v2 x2) * F v1 x1 v2 x2) =
      ∑ v1 ∈ s1, ∑ x1 ∈ t1, ∑ v2 ∈ s2, ∑ x2 ∈ t2, ∑ p ∈ Ico a1 b1, ∑ r ∈ Ico a2 b2,
        if φ v1 x1 v2 x2 = p ∧ ψ v1 x1 v2 x2 = r then G p r * F v1 x1 v2 x2 else 0 := by
    apply Finset.sum_congr rfl; intro v1 hv1
    apply Finset.sum_congr rfl; intro x1 hx1
    apply Finset.sum_congr rfl; intro v2 hv2
    apply Finset.sum_congr rfl; intro x2 hx2
    exact hpt v1 hv1 x1 hx1 v2 hv2 x2 hx2
  rw [h1]
  have step1 :
      (∑ v1 ∈ s1, ∑ x1 ∈ t1, ∑ v2 ∈ s2, ∑ x2 ∈ t2, ∑ p ∈ Ico a1 b1, ∑ r ∈ Ico a2 b2,
        if φ v1 x1 v2 x2 = p ∧ ψ v1 x1 v2 x2 = r then G p r * F v1 x1 v2 x2 else 0) =
      ∑ v1 ∈ s1, ∑ x1 ∈ t1, ∑ v2 ∈ s2, ∑ p ∈ Ico a1 b1, ∑ r ∈ Ico a2 b2, ∑ x2 ∈ t2,
        if φ v1 x1 v2 x2 = p ∧ ψ v1 x1 v2 x2 = r then G p r * F v1 x1 v2 x2 else 0 := by
    apply Finset.sum_congr rfl; intro v1 _
    apply Finset.sum_congr rfl; intro x1 _
    apply Finset.sum_congr rfl; intro v2 _
    exact sum_pull2 t2 (Ico a1 b1) (Ico a2 b2) _
  have step2 :
      (∑ v1 ∈ s1, ∑ x1 ∈ t1, ∑ v2 ∈ s2, ∑ p ∈ Ico a1 b1, ∑ r ∈ Ico a2 b2, ∑ x2 ∈ t2,
        if φ v1 x1 v2 x2 = p ∧ ψ v1 x1 v2 x2 = r then G p r * F v1 x1 v2 x2 else 0) =
      ∑ v1 ∈ s1, ∑ x1 ∈ t1, ∑ p ∈ Ico a1 b1, ∑ r ∈ Ico a2 b2, ∑ v2 ∈ s2, ∑ x2 ∈ t2,
        if φ v1 x1 v2 x2 = p ∧ ψ v1 x1 v2 x2 = r then G p r * F v1 x1 v2 x2 else 0 := by
    apply Finset.sum_congr rfl; intro v1 _
    apply Finset.sum_congr rfl; intro x1 _
    exact sum_pull2 s2 (Ico a1 b1) (Ico a2 b2) _
  have step3 :
      (∑ v1 ∈ s1, ∑ x1 ∈ t1, ∑ p ∈ Ico a1 b1, ∑ r ∈ Ico a2 b2, ∑ v2 ∈ s2, ∑ x2 ∈ t2,
        if φ v1 x1 v2 x2 = p ∧ ψ v1 x1 v2 x2 = r then G p r * F v1 x1 v2 x2 else 0) =
      ∑ v1 ∈ s1, ∑ p ∈ Ico a1 b1, ∑ r ∈ Ico a2 b2, ∑ x1 ∈ t1, ∑ v2 ∈ s2, ∑ x2 ∈ t2,
        if φ v1 x1 v2 x2 = p ∧ ψ v1 x1 v2 x2 = r then G p r * F v1 x1 v2 x2 else 0 := by
    apply Finset.sum_congr rfl; intro v1 _
    exact sum_pull2 t1 (Ico a1 b1) (Ico a2 b2) _
  have step4 :
      (∑ v1 ∈ s1, ∑ p ∈ Ico a1 b1, ∑ r ∈ Ico a2 b2, ∑ x1 ∈ t1, ∑ v2 ∈ s2, ∑ x2 ∈ t2,
        if φ v1 x1 v2 x2 = p ∧ ψ v1 x1 v2 x2 = r then G p r * F v1 x1 v2 x2 else 0) =
      ∑ p ∈ Ico a1 b1, ∑ r ∈ Ico a2 b2, ∑ v1 ∈ s1, ∑ x1 ∈ t1, ∑ v2 ∈ s2, ∑ x2 ∈ t2,
        if φ v1 x1 v2 x2 = p ∧ ψ v1 x1 v2 x2 = r then G p r * F v1 x1 v2 x2 else 0 :=
    sum_pull2 s1 (Ico a1 b1) (Ico a2 b2) _
  rw [step1, step2, step3, step4]
  apply Finset.sum_congr rfl; intro p _
  apply Finset.sum_congr rfl; intro r _
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro v1 _
  apply Finset.sum_congr rfl; intro x1 _
  apply Finset.sum_congr rfl; intro v2 _
  apply Finset.sum_congr rfl; intro x2 _
  split_ifs <;> simp

theorem split_32_two (F : Fin 32 → Fin 32 → ℚ) :
    ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, F ℓ1 ℓ2 =
      ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, (if grp ℓ1.val = grp ℓ2.val then F ℓ1 ℓ2 else 0) +
      ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, (if grp ℓ1.val ≠ grp ℓ2.val then F ℓ1 ℓ2 else 0) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro ℓ1 _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro ℓ2 _
  by_cases h : grp ℓ1.val = grp ℓ2.val <;> simp [h]

theorem split_range_Ico (n : ℕ) (f : ℕ → ℚ) (hf0 : f 0 = 0) :
    ∑ v ∈ range (n + 1), f v = ∑ v ∈ Ico 1 (n + 1), f v := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), hf0, zero_add]

theorem split_range_Ico_sum (n1 n2 : ℕ) (f : ℕ → ℕ → ℚ)
    (hf1 : ∀ x, f 0 x = 0) (hf2 : ∀ v, f v 0 = 0) :
    ∑ v ∈ range (n1 + 1), ∑ x ∈ range (n2 + 1), f v x =
      ∑ v ∈ Ico 1 (n1 + 1), ∑ x ∈ Ico 1 (n2 + 1), f v x := by
  rw [split_range_Ico n1 _ (by simp [hf1])]
  apply Finset.sum_congr rfl; intro v _
  exact split_range_Ico n2 _ (hf2 v)

theorem split_locf_pair_sum {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    (n1 n2 : ℕ) (G : ℕ → ℕ → ℚ) :
    ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
      (∑ y1 : C × (Fin n1 → LR C), if covAll dig (ℓ1, y1.1) y1.2 then
        ∑ y2 : C × (Fin n2 → LR C), if covAll dig (ℓ2, y2.1) y2.2 then
          G (hitL y1.2 ℓ1) (hitL y2.2 ℓ2) else 0 else 0) =
    ∑ v1 ∈ Ico 1 (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1),
      (∑ ℓ1 : Fin 32, (locf dig n1 ℓ1 v1 : ℚ)) *
        (∑ ℓ2 : Fin 32, (locf dig n2 ℓ2 v2 : ℚ)) * G v1 v2 := by
  have h1 : ∀ (ℓ1 ℓ2 : Fin 32),
      (∑ y1 : C × (Fin n1 → LR C), if covAll dig (ℓ1, y1.1) y1.2 then
        ∑ y2 : C × (Fin n2 → LR C), if covAll dig (ℓ2, y2.1) y2.2 then
          G (hitL y1.2 ℓ1) (hitL y2.2 ℓ2) else 0 else 0) =
      ∑ v1 ∈ range (n1 + 1), (locf dig n1 ℓ1 v1 : ℚ) *
        ∑ v2 ∈ range (n2 + 1), (locf dig n2 ℓ2 v2 : ℚ) * G v1 v2 := by
    intro ℓ1 ℓ2
    have hinner : ∀ y1 : C × (Fin n1 → LR C),
        (∑ y2 : C × (Fin n2 → LR C), if covAll dig (ℓ2, y2.1) y2.2 then
          G (hitL y1.2 ℓ1) (hitL y2.2 ℓ2) else 0) =
        ∑ v2 ∈ range (n2 + 1), G (hitL y1.2 ℓ1) v2 * (locf dig n2 ℓ2 v2 : ℚ) := by
      intro y1
      exact locf_sum dig n2 (Fintype.card_fin n2) ℓ2 (fun v2 => G (hitL y1.2 ℓ1) v2)
    have houter :
        (∑ y1 : C × (Fin n1 → LR C), if covAll dig (ℓ1, y1.1) y1.2 then
          ∑ y2 : C × (Fin n2 → LR C), if covAll dig (ℓ2, y2.1) y2.2 then
            G (hitL y1.2 ℓ1) (hitL y2.2 ℓ2) else 0 else 0) =
        ∑ y1 : C × (Fin n1 → LR C), if covAll dig (ℓ1, y1.1) y1.2 then
          ∑ v2 ∈ range (n2 + 1), G (hitL y1.2 ℓ1) v2 * (locf dig n2 ℓ2 v2 : ℚ) else 0 := by
      apply Finset.sum_congr rfl; intro y1 _
      split_ifs <;> simp [hinner]
    rw [houter]
    rw [locf_sum dig n1 (Fintype.card_fin n1) ℓ1
      (fun v1 => ∑ v2 ∈ range (n2 + 1), G v1 v2 * (locf dig n2 ℓ2 v2 : ℚ))]
    apply Finset.sum_congr rfl; intro v1 _
    rw [mul_comm]
    congr 1
    apply Finset.sum_congr rfl; intro v2 _; ring
  simp_rw [h1]
  have hIco : ∀ (ℓ1 ℓ2 : Fin 32),
      (∑ v1 ∈ range (n1 + 1), (locf dig n1 ℓ1 v1 : ℚ) *
        ∑ v2 ∈ range (n2 + 1), (locf dig n2 ℓ2 v2 : ℚ) * G v1 v2) =
      ∑ v1 ∈ Ico 1 (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1),
        (locf dig n1 ℓ1 v1 : ℚ) * (locf dig n2 ℓ2 v2 : ℚ) * G v1 v2 := by
    intro ℓ1 ℓ2
    have hprod :
        (∑ v1 ∈ range (n1 + 1), (locf dig n1 ℓ1 v1 : ℚ) *
          ∑ v2 ∈ range (n2 + 1), (locf dig n2 ℓ2 v2 : ℚ) * G v1 v2) =
        ∑ v1 ∈ range (n1 + 1), ∑ v2 ∈ range (n2 + 1),
          (locf dig n1 ℓ1 v1 : ℚ) * (locf dig n2 ℓ2 v2 : ℚ) * G v1 v2 := by
      apply Finset.sum_congr rfl; intro v1 _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v2 _; ring
    rw [hprod]
    exact split_range_Ico_sum n1 n2 (fun v1 v2 => (locf dig n1 ℓ1 v1 : ℚ) * (locf dig n2 ℓ2 v2 : ℚ) * G v1 v2)
      (fun v2 => by rw [locf_zero]; simp) (fun v1 => by rw [locf_zero]; simp)
  simp_rw [hIco]
  have hswap1 : ∀ ℓ1 : Fin 32,
      (∑ ℓ2 : Fin 32, ∑ v1 ∈ Ico 1 (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1),
        (locf dig n1 ℓ1 v1 : ℚ) * (locf dig n2 ℓ2 v2 : ℚ) * G v1 v2) =
      ∑ v1 ∈ Ico 1 (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1), ∑ ℓ2 : Fin 32,
        (locf dig n1 ℓ1 v1 : ℚ) * (locf dig n2 ℓ2 v2 : ℚ) * G v1 v2 := fun ℓ1 =>
    sum_pull2 Finset.univ (Ico 1 (n1 + 1)) (Ico 1 (n2 + 1)) _
  simp_rw [hswap1]
  rw [sum_pull2 (Finset.univ : Finset (Fin 32)) (Ico 1 (n1 + 1)) (Ico 1 (n2 + 1)) _]
  apply Finset.sum_congr rfl; intro v1 _
  apply Finset.sum_congr rfl; intro v2 _
  have hfac : ∀ ℓ1 : Fin 32,
      (∑ ℓ2 : Fin 32, (locf dig n1 ℓ1 v1 : ℚ) * (locf dig n2 ℓ2 v2 : ℚ) * G v1 v2) =
        (locf dig n1 ℓ1 v1 : ℚ) * ((∑ ℓ2 : Fin 32, (locf dig n2 ℓ2 v2 : ℚ)) * G v1 v2) := by
    intro ℓ1
    have h2 : ∀ ℓ2 : Fin 32,
        (locf dig n1 ℓ1 v1 : ℚ) * (locf dig n2 ℓ2 v2 : ℚ) * G v1 v2 =
          ((locf dig n1 ℓ1 v1 : ℚ) * G v1 v2) * (locf dig n2 ℓ2 v2 : ℚ) := fun _ => by ring
    simp_rw [h2, ← Finset.mul_sum]
    ring
  simp_rw [hfac, ← Finset.sum_mul]
  ring

end Grouping

/-! ### 5. State validity invariants and `EPV` peeling helpers -/

section LayerTargets

def ValidS (q : ℕ) (A : Finset (Fin q)) (g : Fin 4) (dist : Fin q → Fin 4 → ℚ) : Prop :=
  DistValid dist ∧ (∀ a ∈ A, dist a = detDist g) ∧ (∀ a ∉ A, dist a g ≤ 1 / 4)

def ValidTs (q : ℕ) (A1 A2 : Finset (Fin q)) (g : Fin 4) (dist : Fin q → Fin 4 → ℚ) : Prop :=
  Disjoint A1 A2 ∧ DistValid dist ∧ (∀ a ∈ A1, dist a = detDist g) ∧
    (∀ a ∈ A2, dist a = detDist g) ∧ (∀ a ∉ A1 ∪ A2, dist a g ≤ 1 / 4)

def ValidTd (q : ℕ) (A1 A2 : Finset (Fin q)) (g1 g2 : Fin 4) (dist : Fin q → Fin 4 → ℚ) : Prop :=
  g1 ≠ g2 ∧ Disjoint A1 A2 ∧ DistValid dist ∧ (∀ a ∈ A1, dist a = detDist g1) ∧
    (∀ a ∈ A2, dist a = detDist g2) ∧
    ∃ D : Finset (Fin q), Disjoint D (A1 ∪ A2) ∧ D.card ≤ 12 ∧
      ∀ a ∉ A1 ∪ A2 ∪ D, dist a g1 ≤ 8 / 31 ∧ dist a g2 ≤ 8 / 31

def ValidTdSat (q : ℕ) (A1 A2 : Finset (Fin q)) (g1 g2 : Fin 4) (dist : Fin q → Fin 4 → ℚ) : Prop :=
  g1 ≠ g2 ∧ Disjoint A1 A2 ∧ DistValid dist ∧ (∀ a ∈ A1, dist a = detDist g1) ∧
    (∀ a ∈ A2, dist a = detDist g2)

theorem ValidTs.symm {q : ℕ} {A1 A2 : Finset (Fin q)} {g : Fin 4} {dist : Fin q → Fin 4 → ℚ}
    (h : ValidTs q A1 A2 g dist) : ValidTs q A2 A1 g dist :=
  ⟨h.1.symm, h.2.1, h.2.2.2.1, h.2.2.1, fun a ha =>
    h.2.2.2.2 a (by simpa [Finset.union_comm] using ha)⟩

theorem ValidTd.symm {q : ℕ} {A1 A2 : Finset (Fin q)} {g1 g2 : Fin 4} {dist : Fin q → Fin 4 → ℚ}
    (h : ValidTd q A1 A2 g1 g2 dist) : ValidTd q A2 A1 g2 g1 dist := by
  rcases h with ⟨hne, hd, hdv, ha1, ha2, D, hDA, hDK, hc⟩
  refine ⟨hne.symm, hd.symm, hdv, ha2, ha1, D, ?_, hDK, ?_⟩
  · simpa [Finset.union_comm] using hDA
  · intro a ha
    have ha' : a ∉ A1 ∪ A2 ∪ D := by
      intro hmem
      apply ha
      rcases mem_union.1 hmem with h12 | hD
      · exact mem_union_left D (by simpa [Finset.union_comm] using h12)
      · exact mem_union_right _ hD
    exact ⟨(hc a ha').2, (hc a ha').1⟩

theorem ValidTdSat.symm {q : ℕ} {A1 A2 : Finset (Fin q)} {g1 g2 : Fin 4} {dist : Fin q → Fin 4 → ℚ}
    (h : ValidTdSat q A1 A2 g1 g2 dist) : ValidTdSat q A2 A1 g2 g1 dist :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1, h.2.2.2.2, h.2.2.2.1⟩

def NextLayerVs {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ) (q r : ℕ) (K : ℚ)
    (gs : ℕ → ℚ) : Prop :=
  ∀ (g : Fin 4) (A : Finset (Fin q)) (dist : Fin q → Fin 4 → ℚ),
    ValidS q A g dist → EPV dig q r g g A A dist ≤ K * gs (min A.card 11)

def NextLayerVts {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ) (q r : ℕ) (K : ℚ)
    (gts : ℕ → ℕ → ℚ) : Prop :=
  ∀ (g : Fin 4) (A1 A2 : Finset (Fin q)) (dist : Fin q → Fin 4 → ℚ),
    ValidTs q A1 A2 g dist → EPV dig q r g g A1 A2 dist ≤ K * gts (min A1.card 8) (min A2.card 8)

def NextLayerVtd {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ) (q r : ℕ) (K : ℚ)
    (gtd : ℕ → ℕ → ℚ) : Prop :=
  ∀ (g1 g2 : Fin 4) (A1 A2 : Finset (Fin q)) (dist : Fin q → Fin 4 → ℚ),
    ValidTd q A1 A2 g1 g2 dist →
      EPV dig q r g1 g2 A1 A2 dist ≤ K * gtd (min A1.card 8) (min A2.card 8)

def NextLayerVtdSat {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ) (q r : ℕ) (K : ℚ)
    (gtdSat : ℕ → ℕ → ℚ) : Prop :=
  ∀ (g1 g2 : Fin 4) (A1 A2 : Finset (Fin q)) (dist : Fin q → Fin 4 → ℚ),
    ValidTdSat q A1 A2 g1 g2 dist →
      EPV dig q r g1 g2 A1 A2 dist ≤ K * gtdSat (min A1.card 8) (min A2.card 8)

def hitU {C : Type} {q : ℕ} (U : Finset (Fin q)) (y_U : ↥U → LR C) (ga_U : ↥U → Fin 4)
    (ℓ : Fin 32) (g : Fin 4) : Finset (Fin q) :=
  U.filter fun a => ∃ h : a ∈ U, (y_U ⟨a, h⟩).1 = ℓ ∧ ga_U ⟨a, h⟩ = g

theorem hitU_subset {C : Type} {q : ℕ} (U : Finset (Fin q)) (y_U : ↥U → LR C) (ga_U : ↥U → Fin 4)
    (ℓ : Fin 32) (g : Fin 4) : hitU U y_U ga_U ℓ g ⊆ U := Finset.filter_subset _ _

theorem disjoint_hitU_compl {C : Type} {q : ℕ} (U : Finset (Fin q)) (y_U : ↥U → LR C)
    (ga_U : ↥U → Fin 4) (ℓ : Fin 32) (g : Fin 4) :
    Disjoint (hitU U y_U ga_U ℓ g) Uᶜ :=
  Finset.disjoint_of_subset_left (hitU_subset U y_U ga_U ℓ g) disjoint_compl_right

private theorem mem_not_compl {q : ℕ} {U : Finset (Fin q)} {a : Fin q} (h : a ∈ U) : a ∉ Uᶜ :=
  fun hc => Finset.mem_compl.mp hc h

private theorem not_mem_compl_not {q : ℕ} {U : Finset (Fin q)} {a : Fin q} (h : a ∉ Uᶜ) : a ∈ U :=
  by_contra fun hn => h (Finset.mem_compl.mpr hn)

theorem filter_splitPi_eq {C : Type} {q : ℕ} (U : Finset (Fin q))
    (y_U : ↥U → LR C) (y_s : ↥Uᶜ → LR C) (ga_U : ↥U → Fin 4) (ga_s : ↥Uᶜ → Fin 4)
    (ℓ : Fin 32) (g : Fin 4) :
    (Finset.univ.filter fun a : Fin q =>
        ((splitPi U (LR C)).symm (y_U, y_s) a).1 = ℓ ∧
          (splitPi U (Fin 4)).symm (ga_U, ga_s) a = g) =
      hitU U y_U ga_U ℓ g ∪
        Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ ∧ ga_s ⟨a, h⟩ = g := by
  ext a
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hitU, splitPi,
    Equiv.coe_fn_symm_mk]
  by_cases hU : a ∈ U
  · have hn := mem_not_compl hU
    simp [hU, hn]
  · have hc : a ∈ Uᶜ := Finset.mem_compl.mpr hU
    simp [hU, hc]

theorem epv_unfold_splitU_both {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ) {q r : ℕ}
    (g1 g2 : Fin 4) (A1 A2 U : Finset (Fin q))
    (hA1 : A1 ⊆ U) (hA2 : A2 ⊆ U)
    {dist : Fin q → Fin 4 → ℚ} (ga_U : ↥U → Fin 4)
    (hdet : ∀ a : ↥U, dist a.1 = detDist (ga_U a)) :
    EPV dig q (r + 1) g1 g2 A1 A2 dist =
      ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C,
        if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, hA1 a.2⟩) ∧
           covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, hA2 a.2⟩) then
          ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
            ∑ y_s : ↥Uᶜ → LR C,
              let V1 := hitU U y_U ga_U ℓ1 g1
              let V2 := hitU U y_U ga_U ℓ2 g2
              let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
              let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
              let d' : Fin q → Fin 4 → ℚ := fun a =>
                if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
                else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
              EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d'
        else 0 := by
  unfold EPV
  rw [← Equiv.sum_comp (splitPi U (Fin 4)).symm]
  simp_rw [Fintype.sum_prod_type]
  have hcol : ∀ ga_s : ↥Uᶜ → Fin 4,
      (∑ ga_U' : ↥U → Fin 4,
        (∏ a : Fin q, dist a ((splitPi U (Fin 4)).symm (ga_U', ga_s) a)) *
          (PV dig q (r + 1) g1 g2 A1 A2 ((splitPi U (Fin 4)).symm (ga_U', ga_s)) : ℚ)) =
      (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
        (PV dig q (r + 1) g1 g2 A1 A2 ((splitPi U (Fin 4)).symm (ga_U, ga_s)) : ℚ) := by
    intro ga_s
    have hr : ∀ ga_U' : ↥U → Fin 4,
        (∏ a : Fin q, dist a ((splitPi U (Fin 4)).symm (ga_U', ga_s) a)) *
          (PV dig q (r + 1) g1 g2 A1 A2 ((splitPi U (Fin 4)).symm (ga_U', ga_s)) : ℚ) =
        (∏ a : ↥U, detDist (ga_U a) (ga_U' a)) *
          ((∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
            (PV dig q (r + 1) g1 g2 A1 A2 ((splitPi U (Fin 4)).symm (ga_U', ga_s)) : ℚ)) := by
      intro ga_U'
      rw [prod_split U]
      have hU : (∏ a : ↥U, dist a.1 ((splitPi U (Fin 4)).symm (ga_U', ga_s) a.1)) =
          ∏ a : ↥U, detDist (ga_U a) (ga_U' a) := by
        apply Finset.prod_congr rfl; intro a _
        simp [hdet a, splitPi, a.2]
      have hC : (∏ a : ↥Uᶜ, dist a.1 ((splitPi U (Fin 4)).symm (ga_U', ga_s) a.1)) =
          ∏ a : ↥Uᶜ, dist a.1 (ga_s a) := by
        apply Finset.prod_congr rfl; intro a _
        have hn : a.1 ∉ U := Finset.mem_compl.mp a.2
        simp [splitPi, hn]
      rw [hU, hC]; ring
    simp_rw [hr]
    exact prod_detDist_collapse ga_U
  have hswap0 :
      (∑ x : ↥U → Fin 4, ∑ y : ↥Uᶜ → Fin 4,
        (∏ a : Fin q, dist a ((splitPi U (Fin 4)).symm (x, y) a)) *
          (PV dig q (r + 1) g1 g2 A1 A2 ((splitPi U (Fin 4)).symm (x, y)) : ℚ)) =
      ∑ ga_s : ↥Uᶜ → Fin 4,
        (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
          (PV dig q (r + 1) g1 g2 A1 A2 ((splitPi U (Fin 4)).symm (ga_U, ga_s)) : ℚ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ga_s _ => hcol ga_s
  rw [hswap0]
  have hpv : ∀ ga_s : ↥Uᶜ → Fin 4,
      (PV dig q (r + 1) g1 g2 A1 A2 ((splitPi U (Fin 4)).symm (ga_U, ga_s)) : ℚ) =
      ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C,
        if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, hA1 a.2⟩) ∧
           covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, hA2 a.2⟩) then
          ∑ y_s : ↥Uᶜ → LR C,
            let V1 := hitU U y_U ga_U ℓ1 g1
            let V2 := hitU U y_U ga_U ℓ2 g2
            let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
            let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
            let d' : Fin q → Fin 4 → ℚ := fun a =>
              if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
              else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
            EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d'
        else 0 := by
    intro ga_s
    simp only [PV]
    push_cast
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro ℓ1 _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ℓ2 _
    apply Finset.sum_congr rfl; intro e1 _
    apply Finset.sum_congr rfl; intro e2 _
    rw [← Equiv.sum_comp (splitPi U (LR C)).symm]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro y_U _
    have hys : ∀ y_s : ↥Uᶜ → LR C,
        (if covAll dig (ℓ1, e1) (fun a : A1 => ((splitPi U (LR C)).symm (y_U, y_s) a.1)) ∧
            covAll dig (ℓ2, e2) (fun a : A2 => ((splitPi U (LR C)).symm (y_U, y_s) a.1)) then
          (PV dig q r (grp ℓ1.val) (grp ℓ2.val)
            (Finset.univ.filter fun a => ((splitPi U (LR C)).symm (y_U, y_s) a).1 = ℓ1 ∧
              (splitPi U (Fin 4)).symm (ga_U, ga_s) a = g1)
            (Finset.univ.filter fun a => ((splitPi U (LR C)).symm (y_U, y_s) a).1 = ℓ2 ∧
              (splitPi U (Fin 4)).symm (ga_U, ga_s) a = g2)
            (fun a => grp ((splitPi U (LR C)).symm (y_U, y_s) a).1.val) : ℚ)
        else 0) =
        if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, hA1 a.2⟩) ∧
           covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, hA2 a.2⟩) then
          EPV dig q r (grp ℓ1.val) (grp ℓ2.val)
            (hitU U y_U ga_U ℓ1 g1 ∪ Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1)
            (hitU U y_U ga_U ℓ2 g2 ∪ Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2)
            (fun a => if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
              else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val))
        else 0 := by
      intro y_s
      have hcov1 : (fun a : A1 => (splitPi U (LR C)).symm (y_U, y_s) a.1) =
          (fun a : A1 => y_U ⟨a.1, hA1 a.2⟩) := funext fun a => by
        simp [splitPi, hA1 a.2]
      have hcov2 : (fun a : A2 => (splitPi U (LR C)).symm (y_U, y_s) a.1) =
          (fun a : A2 => y_U ⟨a.1, hA2 a.2⟩) := funext fun a => by
        simp [splitPi, hA2 a.2]
      rw [hcov1, hcov2]
      split_ifs with hcov
      · rw [filter_splitPi_eq, filter_splitPi_eq]
        have hd' : (fun a : Fin q => if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
              else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)) =
            (fun a : Fin q => detDist (grp ((splitPi U (LR C)).symm (y_U, y_s) a).1.val)) := by
          funext a
          by_cases hU : a ∈ U
          · have hn := mem_not_compl hU
            simp [splitPi, hU, hn]
          · have hc : a ∈ Uᶜ := Finset.mem_compl.mpr hU
            simp [splitPi, hU, hc]
        rw [hd', EPV_eq_PV_det]
      · rfl
    simp_rw [hys]
    by_cases hcov : covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, hA1 a.2⟩) ∧
        covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, hA2 a.2⟩)
    · simp only [if_pos hcov]
    · simp only [if_neg hcov, Finset.sum_const_zero]
  have h1 :
      (∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
        (PV dig q (r + 1) g1 g2 A1 A2 ((splitPi U (Fin 4)).symm (ga_U, ga_s)) : ℚ)) =
      ∑ ga_s : ↥Uᶜ → Fin 4,
        ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C,
          (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
            (if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, hA1 a.2⟩) ∧
                covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, hA2 a.2⟩) then
              ∑ y_s : ↥Uᶜ → LR C,
                let V1 := hitU U y_U ga_U ℓ1 g1
                let V2 := hitU U y_U ga_U ℓ2 g2
                let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
                let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
                let d' : Fin q → Fin 4 → ℚ := fun a =>
                  if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
                  else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
                EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d'
            else 0) := by
    apply Finset.sum_congr rfl; intro ga_s _
    rw [hpv ga_s, Finset.mul_sum]; apply Finset.sum_congr rfl; intro ℓ1 _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ℓ2 _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e1 _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e2 _
    rw [Finset.mul_sum]
  rw [h1]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro ℓ1 _
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro ℓ2 _
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e1 _
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e2 _
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro y_U _
  by_cases hcov : covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, hA1 a.2⟩) ∧
      covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, hA2 a.2⟩)
  · simp only [if_pos hcov, ← Finset.mul_sum, EPV]
  · simp only [if_neg hcov, mul_zero, Finset.sum_const_zero]

theorem epv_unfold_splitU_le {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ) {q r : ℕ}
    (g1 g2 : Fin 4) (A1 A2 U : Finset (Fin q))
    (P : Fin 32 → Fin 32 → C → C → (↥U → LR C) → Prop)
    [∀ ℓ1 ℓ2 e1 e2 y_U, Decidable (P ℓ1 ℓ2 e1 e2 y_U)]
    (hP : ∀ ℓc1 ℓc2 (y : Fin q → LR C),
      covAll dig ℓc1 (fun a : A1 => y a.1) ∧ covAll dig ℓc2 (fun a : A2 => y a.1) →
        P ℓc1.1 ℓc2.1 ℓc1.2 ℓc2.2 (fun u => y u.1))
    {dist : Fin q → Fin 4 → ℚ} (hd : DistValid dist) (ga_U : ↥U → Fin 4)
    (hdet : ∀ a : ↥U, dist a.1 = detDist (ga_U a)) :
    EPV dig q (r + 1) g1 g2 A1 A2 dist ≤
      ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C,
        if P ℓ1 ℓ2 e1 e2 y_U then
          ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
            ∑ y_s : ↥Uᶜ → LR C,
              let V1 := hitU U y_U ga_U ℓ1 g1
              let V2 := hitU U y_U ga_U ℓ2 g2
              let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
              let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
              let d' : Fin q → Fin 4 → ℚ := fun a =>
                if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
                else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
              EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d'
        else 0 := by
  unfold EPV
  rw [← Equiv.sum_comp (splitPi U (Fin 4)).symm]
  simp_rw [Fintype.sum_prod_type]
  have hswap0 :
      (∑ x : ↥U → Fin 4, ∑ y : ↥Uᶜ → Fin 4,
        (∏ a : Fin q, dist a ((splitPi U (Fin 4)).symm (x, y) a)) *
          (PV dig q (r + 1) g1 g2 A1 A2 ((splitPi U (Fin 4)).symm (x, y)) : ℚ)) =
      ∑ ga_s : ↥Uᶜ → Fin 4,
        (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
          (PV dig q (r + 1) g1 g2 A1 A2 ((splitPi U (Fin 4)).symm (ga_U, ga_s)) : ℚ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ga_s _
    have hr : ∀ ga_U' : ↥U → Fin 4,
        (∏ a : Fin q, dist a ((splitPi U (Fin 4)).symm (ga_U', ga_s) a)) *
          (PV dig q (r + 1) g1 g2 A1 A2 ((splitPi U (Fin 4)).symm (ga_U', ga_s)) : ℚ) =
        (∏ a : ↥U, detDist (ga_U a) (ga_U' a)) *
          ((∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
            (PV dig q (r + 1) g1 g2 A1 A2 ((splitPi U (Fin 4)).symm (ga_U', ga_s)) : ℚ)) := by
      intro ga_U'
      rw [prod_split U]
      have hU : (∏ a : ↥U, dist a.1 ((splitPi U (Fin 4)).symm (ga_U', ga_s) a.1)) =
          ∏ a : ↥U, detDist (ga_U a) (ga_U' a) := by
        apply Finset.prod_congr rfl; intro a _; simp [hdet a, splitPi, a.2]
      have hC : (∏ a : ↥Uᶜ, dist a.1 ((splitPi U (Fin 4)).symm (ga_U', ga_s) a.1)) =
          ∏ a : ↥Uᶜ, dist a.1 (ga_s a) := by
        apply Finset.prod_congr rfl; intro a _
        have hn : a.1 ∉ U := Finset.mem_compl.mp a.2
        simp [splitPi, hn]
      rw [hU, hC]; ring
    simp_rw [hr]
    exact prod_detDist_collapse ga_U
  rw [hswap0]
  have hpv : ∀ ga_s : ↥Uᶜ → Fin 4,
      (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
        (PV dig q (r + 1) g1 g2 A1 A2 ((splitPi U (Fin 4)).symm (ga_U, ga_s)) : ℚ) ≤
      ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C,
        (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
          if P ℓ1 ℓ2 e1 e2 y_U then
            ∑ y_s : ↥Uᶜ → LR C,
              let V1 := hitU U y_U ga_U ℓ1 g1
              let V2 := hitU U y_U ga_U ℓ2 g2
              let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
              let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
              let d' : Fin q → Fin 4 → ℚ := fun a =>
                if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
                else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
              EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d'
          else 0 := by
    intro ga_s
    have hprod_nn : 0 ≤ ∏ a : ↥Uᶜ, dist a.1 (ga_s a) := Finset.prod_nonneg fun a _ => hd.1 a.1 _
    have hle : (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
          (PV dig q (r + 1) g1 g2 A1 A2 ((splitPi U (Fin 4)).symm (ga_U, ga_s)) : ℚ) ≤
        (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
          ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C,
            if P ℓ1 ℓ2 e1 e2 y_U then
              ∑ y_s : ↥Uᶜ → LR C,
                let V1 := hitU U y_U ga_U ℓ1 g1
                let V2 := hitU U y_U ga_U ℓ2 g2
                let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
                let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
                let d' : Fin q → Fin 4 → ℚ := fun a =>
                  if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
                  else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
                EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d'
            else 0 := by
      refine mul_le_mul_of_nonneg_left ?_ hprod_nn
      simp only [PV]
      push_cast
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      apply Finset.sum_le_sum; intro ℓ1 _
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum; intro ℓ2 _
      apply Finset.sum_le_sum; intro e1 _
      apply Finset.sum_le_sum; intro e2 _
      rw [← Equiv.sum_comp (splitPi U (LR C)).symm]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_le_sum; intro y_U _
      by_cases hp : P ℓ1 ℓ2 e1 e2 y_U
      · rw [if_pos hp]
        apply Finset.sum_le_sum; intro y_s _
        have hd' : (fun a : Fin q => if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
              else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)) =
            (fun a : Fin q => detDist (grp ((splitPi U (LR C)).symm (y_U, y_s) a).1.val)) := by
          funext a
          by_cases hU : a ∈ U
          · have hn := mem_not_compl hU
            simp [splitPi, hU, hn]
          · have hc : a ∈ Uᶜ := Finset.mem_compl.mpr hU
            simp [splitPi, hU, hc]
        split_ifs with hc
        · rw [filter_splitPi_eq, filter_splitPi_eq, hd', EPV_eq_PV_det]
        · exact EPV_nonneg dig q r _ _ _ _ fun a g => by
            split_ifs <;> exact (prob4_detDist _).1 g
      · rw [if_neg hp]
        refine (Finset.sum_eq_zero fun y_s _ => ?_).le
        rw [if_neg]
        intro hcov
        exact hp (by simpa [splitPi] using hP (ℓ1, e1) (ℓ2, e2) ((splitPi U (LR C)).symm (y_U, y_s)) hcov)
    refine hle.trans (le_of_eq ?_)
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ℓ1 _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ℓ2 _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e1 _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e2 _
    rw [Finset.mul_sum]
  calc
    (∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
        (PV dig q (r + 1) g1 g2 A1 A2 ((splitPi U (Fin 4)).symm (ga_U, ga_s)) : ℚ))
        ≤ ∑ ga_s : ↥Uᶜ → Fin 4,
            ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C,
              (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
                if P ℓ1 ℓ2 e1 e2 y_U then _ else 0 := Finset.sum_le_sum fun ga_s _ => hpv ga_s
    _ = _ := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro ℓ1 _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro ℓ2 _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e1 _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e2 _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro y_U _
        by_cases hcov : P ℓ1 ℓ2 e1 e2 y_U
        · simp only [if_pos hcov]
          apply Finset.sum_congr rfl; intro ga_s _
          rfl
        · simp only [if_neg hcov, mul_zero, Finset.sum_const_zero]

end LayerTargets

/-! ### 6. Per-case transition bounds matching `PairDP` (`fSame` .. `fTop`) -/

section LayerBounds

/-- Paired group-rotation bijection on `↥(A1 ∪ A2) → LR C` for `g1 ≠ g2`:
rotates `A1` leaves around `ℓ1` and `A2` leaves around `ℓ2`. -/
def rotLREquivTwo {C : Type} {q : ℕ} {A1 A2 : Finset (Fin q)} (_hd : Disjoint A1 A2)
    (ℓ1 ℓ2 : Fin 32) (k : ↥(A1 ∪ A2) → Fin 4) :
    (↥(A1 ∪ A2) → LR C) ≃ (↥(A1 ∪ A2) → LR C) where
  toFun p u := if u.1 ∈ A1 then rotLR ℓ1 ℓ1 (k u) (p u) else rotLR ℓ2 ℓ2 (k u) (p u)
  invFun p u := if u.1 ∈ A1 then rotLR ℓ1 ℓ1 (k u) (p u) else rotLR ℓ2 ℓ2 (k u) (p u)
  left_inv p := funext fun u => by
    by_cases hu : u.1 ∈ A1 <;> simp [hu, rotLR_invol]
  right_inv p := funext fun u => by
    by_cases hu : u.1 ∈ A1 <;> simp [hu, rotLR_invol]

private theorem rotLREquivTwo_cov1 {C : Type} (dig : C → Fin 6 → ℕ)
    {q : ℕ} {A1 A2 : Finset (Fin q)} (hd : Disjoint A1 A2)
    (ℓ1 ℓ2 : Fin 32) (e1 : C) (k : ↥(A1 ∪ A2) → Fin 4) (y_U : ↥(A1 ∪ A2) → LR C) :
    covAll dig (ℓ1, e1) (fun a : A1 => rotLREquivTwo hd ℓ1 ℓ2 k y_U ⟨a.1, subset_union_left a.2⟩) ↔
      covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) := by
  have heq : (fun a : A1 => rotLREquivTwo hd ℓ1 ℓ2 k y_U ⟨a.1, subset_union_left a.2⟩) =
      fun a : A1 => rotLR ℓ1 ℓ1 (k ⟨a.1, subset_union_left a.2⟩) (y_U ⟨a.1, subset_union_left a.2⟩) := by
    funext a; simp [rotLREquivTwo, a.2]
  rw [heq]
  exact rotLR_cov1 dig ℓ1 ℓ1 e1 (fun a : A1 => k ⟨a.1, subset_union_left a.2⟩)
    (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩)

private theorem rotLREquivTwo_cov2 {C : Type} (dig : C → Fin 6 → ℕ)
    {q : ℕ} {A1 A2 : Finset (Fin q)} (hd : Disjoint A1 A2)
    (ℓ1 ℓ2 : Fin 32) (e2 : C) (k : ↥(A1 ∪ A2) → Fin 4) (y_U : ↥(A1 ∪ A2) → LR C) :
    covAll dig (ℓ2, e2) (fun a : A2 => rotLREquivTwo hd ℓ1 ℓ2 k y_U ⟨a.1, subset_union_right a.2⟩) ↔
      covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) := by
  have heq : (fun a : A2 => rotLREquivTwo hd ℓ1 ℓ2 k y_U ⟨a.1, subset_union_right a.2⟩) =
      fun a : A2 => rotLR ℓ2 ℓ2 (k ⟨a.1, subset_union_right a.2⟩) (y_U ⟨a.1, subset_union_right a.2⟩) := by
    funext a
    have hna1 : a.1 ∉ A1 := fun ha1 => Finset.disjoint_left.1 hd ha1 a.2
    simp [rotLREquivTwo, hna1]
  rw [heq]
  exact rotLR_cov1 dig ℓ2 ℓ2 e2 (fun a : A2 => k ⟨a.1, subset_union_right a.2⟩)
    (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩)

private theorem hitU_card_const {C : Type} {q : ℕ} (A : Finset (Fin q))
    (y_A : ↥A → LR C) (g : Fin 4) (ℓ : Fin 32) :
    (hitU A y_A (fun _ => g) ℓ g).card = hitL y_A ℓ := by
  unfold hitU hitL
  have heq : (A.filter fun a => ∃ h : a ∈ A, (y_A ⟨a, h⟩).1 = ℓ ∧ g = g) =
      A.filter fun a => ∃ h : a ∈ A, (y_A ⟨a, h⟩).1 = ℓ := by
    ext a; simp
  rw [heq, Finset.card_filter, ← Finset.sum_attach A (fun a => if ∃ h : a ∈ A, (y_A ⟨a, h⟩).1 = ℓ then 1 else 0)]
  change (∑ x : ↥A, if ∃ h : x.1 ∈ A, (y_A ⟨x.1, h⟩).1 = ℓ then 1 else 0) =
    ∑ i : ↥A, if (y_A i).1 = ℓ then 1 else 0
  apply Finset.sum_congr rfl; intro x _
  simp [x.2]

private theorem hitU_empty_of_ne {C : Type} {q : ℕ} (A : Finset (Fin q))
    (y_A : ↥A → LR C) {g1 g2 : Fin 4} (hne : g1 ≠ g2) (ℓ : Fin 32) :
    hitU A y_A (fun _ => g1) ℓ g2 = ∅ := by
  ext a; simp [hitU, hne]

private theorem hitU_union_left_diff {C : Type} {q : ℕ} {A1 A2 : Finset (Fin q)}
    (hd : Disjoint A1 A2) {g1 g2 : Fin 4} (hne : g1 ≠ g2)
    (y_U : ↥(A1 ∪ A2) → LR C) (ℓ : Fin 32) :
    hitU (A1 ∪ A2) y_U (fun u => if u.1 ∈ A1 then g1 else g2) ℓ g1 =
      A1.filter fun a => ∃ h : a ∈ A1 ∪ A2, (y_U ⟨a, h⟩).1 = ℓ := by
  ext a
  simp only [hitU, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨haU, h, hℓ, hg⟩
    by_cases ha1 : a ∈ A1
    · exact ⟨ha1, h, hℓ⟩
    · simp [ha1] at hg
      exact absurd hg.symm hne
  · rintro ⟨ha1, h, hℓ⟩
    exact ⟨Or.inl ha1, h, hℓ, by simp [ha1]⟩

private theorem hitU_union_right_diff {C : Type} {q : ℕ} {A1 A2 : Finset (Fin q)}
    (hd : Disjoint A1 A2) {g1 g2 : Fin 4} (hne : g1 ≠ g2)
    (y_U : ↥(A1 ∪ A2) → LR C) (ℓ : Fin 32) :
    hitU (A1 ∪ A2) y_U (fun u => if u.1 ∈ A1 then g1 else g2) ℓ g2 =
      A2.filter fun a => ∃ h : a ∈ A1 ∪ A2, (y_U ⟨a, h⟩).1 = ℓ := by
  ext a
  simp only [hitU, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨haU, h, hℓ, hg⟩
    by_cases ha1 : a ∈ A1
    · simp [ha1] at hg
      exact absurd hg hne
    · exact ⟨haU.resolve_left ha1, h, hℓ⟩
  · rintro ⟨ha2, h, hℓ⟩
    have hna1 : a ∉ A1 := fun ha1 => Finset.disjoint_left.1 hd ha1 ha2
    exact ⟨Or.inr ha2, h, hℓ, by simp [hna1]⟩

private theorem card_filter_sub_union {C : Type} {q : ℕ} {A A1 A2 : Finset (Fin q)}
    (hA : A ⊆ A1 ∪ A2) (y_U : ↥(A1 ∪ A2) → LR C) (ℓ : Fin 32) :
    (A.filter fun a => ∃ h : a ∈ A1 ∪ A2, (y_U ⟨a, h⟩).1 = ℓ).card =
      hitL (fun a : A => y_U ⟨a.1, hA a.2⟩) ℓ := by
  unfold hitL
  rw [Finset.card_filter, ← Finset.sum_attach A]
  change (∑ x : ↥A, if ∃ h : x.1 ∈ A1 ∪ A2, (y_U ⟨x.1, h⟩).1 = ℓ then 1 else 0) =
    ∑ i : ↥A, if (y_U ⟨i.1, hA i.2⟩).1 = ℓ then 1 else 0
  apply Finset.sum_congr rfl; intro x _
  have hx := hA x.2
  simp [hx]

private theorem outFold_mul_const {q : ℕ} (g1 g2 : Fin 4) (ℓ1 ℓ2 : Fin 32)
    (dist : Fin q → Fin 4 → ℚ) (s : Finset (Fin q)) (K : ℚ) (M : ℕ → ℕ → ℚ) (c1 c2 : ℕ) :
    outFold g1 g2 ℓ1 ℓ2 dist s (fun a b => K * M a b) c1 c2 =
      K * outFold g1 g2 ℓ1 ℓ2 dist s M c1 c2 := by
  induction s using Finset.induction_on generalizing c1 c2 with
  | empty => simp [outFold_empty]
  | @insert a s ha ih =>
    rw [outFold_insert g1 g2 ℓ1 ℓ2 dist ha, outFold_insert g1 g2 ℓ1 ℓ2 dist ha]
    have hfn : outFold g1 g2 ℓ1 ℓ2 dist s (fun x y => K * M x y) =
        fun x y => K * outFold g1 g2 ℓ1 ℓ2 dist s M x y :=
      funext fun x => funext fun y => ih x y
    rw [hfn]
    unfold stepOut1; ring

private theorem hitU_union_card_const {C : Type} {q : ℕ} {A1 A2 : Finset (Fin q)}
    (h1 : A1 ⊆ A1 ∪ A2) (h2 : A2 ⊆ A1 ∪ A2) (hd : Disjoint A1 A2)
    (y_U : ↥(A1 ∪ A2) → LR C) (g : Fin 4) (ℓ : Fin 32) :
    (hitU (A1 ∪ A2) y_U (fun _ => g) ℓ g).card =
      hitL (fun a : A1 => y_U ⟨a.1, h1 a.2⟩) ℓ + hitL (fun a : A2 => y_U ⟨a.1, h2 a.2⟩) ℓ := by
  have hflt : hitU (A1 ∪ A2) y_U (fun _ => g) ℓ g =
      (A1.filter fun a => ∃ h : a ∈ A1 ∪ A2, (y_U ⟨a, h⟩).1 = ℓ) ∪
      (A2.filter fun a => ∃ h : a ∈ A1 ∪ A2, (y_U ⟨a, h⟩).1 = ℓ) := by
    ext a; simp only [hitU, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨ha1 | ha2, h, hy, _⟩
      · exact Or.inl ⟨ha1, h, hy⟩
      · exact Or.inr ⟨ha2, h, hy⟩
    · rintro (⟨ha1, h, hy⟩ | ⟨ha2, h, hy⟩)
      · exact ⟨Or.inl ha1, h, hy, trivial⟩
      · exact ⟨Or.inr ha2, h, hy, trivial⟩
  have hdj : Disjoint
      (A1.filter fun a => ∃ h : a ∈ A1 ∪ A2, (y_U ⟨a, h⟩).1 = ℓ)
      (A2.filter fun a => ∃ h : a ∈ A1 ∪ A2, (y_U ⟨a, h⟩).1 = ℓ) :=
    Finset.disjoint_filter_filter hd
  rw [hflt, Finset.card_union_of_disjoint hdj, card_filter_sub_union h1, card_filter_sub_union h2]

private theorem hitL_two_le_sub {C : Type} {ι : Type*} [Fintype ι]
    (p : ι → LR C) (ℓ1 ℓ2 : Fin 32) (hne : ℓ1 ≠ ℓ2) :
    hitL p ℓ1 + hitL p ℓ2 ≤ Fintype.card ι := by
  unfold hitL
  rw [← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum (g := fun _ => 1) fun i _ => ?_).trans (by simp)
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) hne
  · norm_num
  · norm_num
  · norm_num

private theorem union_inter_eq_of_disjoint {q : ℕ} {U W H : Finset (Fin q)}
    (hW : Disjoint W Uᶜ) (hH : H ⊆ Uᶜ) : (W ∪ H) ∩ U = W := by
  ext a
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨hw | hh, hu⟩
    · exact hw
    · exact absurd hu (Finset.mem_compl.mp (hH hh))
  · intro hw
    refine ⟨Or.inl hw, ?_⟩
    by_contra hu
    exact Finset.disjoint_left.1 hW hw (Finset.mem_compl.mpr hu)

private theorem peelOut_EPV_masked {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ)
    {q r : ℕ} (g1 g2 g1' g2' : Fin 4) (ℓ1 ℓ2 : Fin 32)
    (U V1 V2 : Finset (Fin q)) (hV1 : V1 ⊆ U) (hV2 : V2 ⊆ U)
    {dist : Fin q → Fin 4 → ℚ} (hd : DistValid dist)
    (d0 : Fin q → Fin 4 → ℚ) (M : ℕ → ℕ → ℚ) (hM_nn : ∀ a b, 0 ≤ M a b)
    (hBound : ∀ (H1 H2 : Finset (Fin q)) (dB : Fin q → Fin 4 → ℚ),
      H1 ⊆ Uᶜ → H2 ⊆ Uᶜ → (if g1 = g2 ∧ ℓ1 = ℓ2 then H1 = H2 else Disjoint H1 H2) →
      (∀ a ∈ H1, dB a = detDist (grp ℓ1.val)) →
      (∀ a ∈ H2 \ H1, dB a = detDist (grp ℓ2.val)) →
      (∀ a ∈ Uᶜ \ (H1 ∪ H2), dB a = missDist g1 g2 ℓ1 ℓ2 (dist a)) →
      EPV dig q r g1' g2' (V1 ∪ H1) (V2 ∪ H2) (fun a => if a ∈ Uᶜ then dB a else d0 a) ≤
        M (V1.card + H1.card) (V2.card + H2.card)) :
    (∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
      ∑ y_s : ↥Uᶜ → LR C,
        let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
        let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
        let d' : Fin q → Fin 4 → ℚ := fun a =>
          if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val) else d0 a
        EPV dig q r g1' g2' (V1 ∪ H1) (V2 ∪ H2) d') ≤
      (Fintype.card C : ℚ) ^ Uᶜ.card * outFold g1 g2 ℓ1 ℓ2 dist Uᶜ M V1.card V2.card := by
  let Φ : Finset (Fin q) → Finset (Fin q) → (Fin q → Fin 4 → ℚ) → ℚ :=
    fun A1' A2' d =>
      if A1' ∩ U = V1 ∧ A2' ∩ U = V2 then
        EPV dig q r g1' g2' A1' A2' (fun a => if a ∈ Uᶜ then d a else d0 a)
      else 0
  have hLin : ∀ (A1' A2' : Finset (Fin q)) (d : Fin q → Fin 4 → ℚ) (a0 : Fin q) (p : Fin 4 → ℚ),
      Prob4 p →
      (∑ g' : Fin 4, p g' * Φ A1' A2' (fun x => if x = a0 then detDist g' else d x)) =
        Φ A1' A2' (fun x => if x = a0 then p else d x) := by
    intro A1' A2' d a0 p hp
    dsimp only [Φ]
    by_cases hm : A1' ∩ U = V1 ∧ A2' ∩ U = V2
    · simp only [if_pos hm]
      exact EPV_linear_masked dig q r g1' g2' Uᶜ d0 A1' A2' d a0 hp
    · simp only [if_neg hm, mul_zero, Finset.sum_const_zero]
  have hV1_disj : Disjoint V1 Uᶜ := Finset.disjoint_left.2 fun a ha hc =>
    Finset.mem_compl.mp hc (hV1 ha)
  have hV2_disj : Disjoint V2 Uᶜ := Finset.disjoint_left.2 fun a ha hc =>
    Finset.mem_compl.mp hc (hV2 ha)
  have hpeel := @peelOut_le C _ q g1 g2 ℓ1 ℓ2 dist hd M Φ hLin Uᶜ
    (fun H1 H2 W1 W2 dB hH1 hH2 hW1 hW2 hsame hdB1 hdB2 hmiss => by
      dsimp only [Φ]
      by_cases hm : (W1 ∪ H1) ∩ U = V1 ∧ (W2 ∪ H2) ∩ U = V2
      · rw [if_pos hm]
        have hW1_eq : W1 = V1 := (union_inter_eq_of_disjoint hW1 hH1).symm.trans hm.1
        have hW2_eq : W2 = V2 := (union_inter_eq_of_disjoint hW2 hH2).symm.trans hm.2
        subst hW1_eq; subst hW2_eq
        exact hBound H1 H2 dB hH1 hH2 hsame hdB1 hdB2 hmiss
      · rw [if_neg hm]
        exact hM_nn _ _)
    V1 V2 d0 hV1_disj hV2_disj
  refine le_trans (le_of_eq ?_) hpeel
  apply Finset.sum_congr rfl; intro ga_s _
  congr 1
  apply Finset.sum_congr rfl; intro y_s _
  dsimp only [Φ]
  have hH1_sub : (Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1) ⊆ Uᶜ :=
    Finset.filter_subset _ _
  have hH2_sub : (Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2) ⊆ Uᶜ :=
    Finset.filter_subset _ _
  rw [if_pos ⟨union_inter_eq_of_disjoint hV1_disj hH1_sub, union_inter_eq_of_disjoint hV2_disj hH2_sub⟩]
  congr 1
  funext a
  by_cases ha : a ∈ Uᶜ <;> simp [ha]

private theorem peel_rotLR_same_of_out {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ)
    {q r : ℕ} (g : Fin 4) (ℓ : Fin 32) (U : Finset (Fin q))
    {dist : Fin q → Fin 4 → ℚ} (hd : DistValid dist)
    {K : ℚ} (hK : 0 ≤ K) {gs : ℕ → ℚ} (hgs_nn : ∀ x, 0 ≤ gs x) (hgs_cl : Clamped1 11 gs)
    (hNextS : NextLayerVs dig q r K gs)
    (y_U : ↥U → LR C) :
    ((1 / 4 : ℚ) ^ U.card * ∑ k : ↥U → Fin 4,
      ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
        ∑ y_s : ↥Uᶜ → LR C,
          let V1 := hitU U (rotLREquiv ℓ ℓ k y_U) (fun _ => g) ℓ g
          let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g ℓ (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
          let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ ∧ ga_s ⟨a, h⟩ = g
          let d' : Fin q → Fin 4 → ℚ := fun a =>
            if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
            else detDist (grp (rotLREquiv ℓ ℓ k y_U ⟨a, not_mem_compl_not h⟩).1.val)
          EPV dig q r (grp ℓ.val) (grp ℓ.val) (V1 ∪ H1) (V1 ∪ H2) d') ≤
      (Fintype.card C : ℚ) ^ Uᶜ.card *
        outFold g g ℓ ℓ dist Uᶜ (fun a _ => K * gs a) (hitU U y_U (fun _ => g) ℓ g).card
          (hitU U y_U (fun _ => g) ℓ g).card := by
  set V1 := hitU U y_U (fun _ => g) ℓ g
  have hVk : ∀ k : ↥U → Fin 4,
      hitU U (rotLREquiv ℓ ℓ k y_U) (fun _ => g) ℓ g = V1 := by
    intro k; ext a; simp [V1, hitU, rotLREquiv, rotLR_eq_left]
  set d0 : Fin q → Fin 4 → ℚ := fun a =>
    if hU : a ∈ U then fun g' => (1 / 4 : ℚ) * ∑ k0 : Fin 4, detDist (grp (rotLR ℓ ℓ k0 (y_U ⟨a, hU⟩)).1.val) g'
    else detDist 0
  have hswap :
      ((1 / 4 : ℚ) ^ U.card * ∑ k : ↥U → Fin 4,
        ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
          ∑ y_s : ↥Uᶜ → LR C,
            let V1' := hitU U (rotLREquiv ℓ ℓ k y_U) (fun _ => g) ℓ g
            let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g ℓ (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
            let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ ∧ ga_s ⟨a, h⟩ = g
            let d' : Fin q → Fin 4 → ℚ := fun a =>
              if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
              else detDist (grp (rotLREquiv ℓ ℓ k y_U ⟨a, not_mem_compl_not h⟩).1.val)
            EPV dig q r (grp ℓ.val) (grp ℓ.val) (V1' ∪ H1) (V1' ∪ H2) d') =
      ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
        ∑ y_s : ↥Uᶜ → LR C,
          let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g ℓ (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
          let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ ∧ ga_s ⟨a, h⟩ = g
          EPV dig q r (grp ℓ.val) (grp ℓ.val) (V1 ∪ H1) (V1 ∪ H2) (fun a =>
            if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val) else d0 a) := by
    rw [Finset.mul_sum]
    have hmul : ∀ k : ↥U → Fin 4,
        (1 / 4 : ℚ) ^ U.card * ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) * ∑ y_s : ↥Uᶜ → LR C,
            (let V1' := hitU U (rotLREquiv ℓ ℓ k y_U) (fun _ => g) ℓ g
             let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g ℓ (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
             let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ ∧ ga_s ⟨a, h⟩ = g
             let d' : Fin q → Fin 4 → ℚ := fun a =>
               if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
               else detDist (grp (rotLREquiv ℓ ℓ k y_U ⟨a, not_mem_compl_not h⟩).1.val)
             EPV dig q r (grp ℓ.val) (grp ℓ.val) (V1' ∪ H1) (V1' ∪ H2) d') =
          ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) * ((1 / 4 : ℚ) ^ U.card * ∑ y_s : ↥Uᶜ → LR C,
            (let V1' := hitU U (rotLREquiv ℓ ℓ k y_U) (fun _ => g) ℓ g
             let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g ℓ (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
             let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ ∧ ga_s ⟨a, h⟩ = g
             let d' : Fin q → Fin 4 → ℚ := fun a =>
               if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
               else detDist (grp (rotLREquiv ℓ ℓ k y_U ⟨a, not_mem_compl_not h⟩).1.val)
             EPV dig q r (grp ℓ.val) (grp ℓ.val) (V1' ∪ H1) (V1' ∪ H2) d')) := by
      intro k; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ga_s _; ring
    simp_rw [hmul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ga_s _
    rw [← Finset.mul_sum]
    congr 1
    have hpush : ∀ k : ↥U → Fin 4,
        (1 / 4 : ℚ) ^ U.card * ∑ y_s : ↥Uᶜ → LR C,
          (let V1' := hitU U (rotLREquiv ℓ ℓ k y_U) (fun _ => g) ℓ g
           let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g ℓ (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
           let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ ∧ ga_s ⟨a, h⟩ = g
           let d' : Fin q → Fin 4 → ℚ := fun a =>
             if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
             else detDist (grp (rotLREquiv ℓ ℓ k y_U ⟨a, not_mem_compl_not h⟩).1.val)
           EPV dig q r (grp ℓ.val) (grp ℓ.val) (V1' ∪ H1) (V1' ∪ H2) d') =
        ∑ y_s : ↥Uᶜ → LR C, (1 / 4 : ℚ) ^ U.card *
          (let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g ℓ (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
           let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ ∧ ga_s ⟨a, h⟩ = g
           let d' : Fin q → Fin 4 → ℚ := fun a =>
             if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
             else if hU : a ∈ U then detDist (grp (rotLR ℓ ℓ (k ⟨a, hU⟩) (y_U ⟨a, hU⟩)).1.val)
             else detDist 0
           EPV dig q r (grp ℓ.val) (grp ℓ.val) (V1 ∪ H1) (V1 ∪ H2) d') := by
      intro k; simp_rw [hVk]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y_s _
      congr 2; funext a
      by_cases hc : a ∈ Uᶜ
      · simp [hc]
      · simp [hc, not_mem_compl_not hc, rotLREquiv]
    simp_rw [hpush]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y_s _
    have havg := @EPV_avg_sub C _ dig q r (grp ℓ.val) (grp ℓ.val)
      (V1 ∪ Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g ℓ (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1)
      (V1 ∪ Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ ∧ ga_s ⟨a, h⟩ = g)
      U Uᶜ disjoint_compl_right (fun a => detDist (grp (y_s a).1.val)) (fun _ => detDist 0)
      (fun u k0 => grp (rotLR ℓ ℓ k0 (y_U u)).1.val)
    exact havg
  rw [hswap]
  refine peelOut_EPV_masked dig g g (grp ℓ.val) (grp ℓ.val) ℓ ℓ U V1 V1
    (hitU_subset U _ _ _ _) (hitU_subset U _ _ _ _) hd d0 (fun a _ => K * gs a)
    (fun a _ => mul_nonneg hK (hgs_nn a)) ?_
  intro H1 H2 dB hH1 hH2 hsame hdB1 _ hmiss
  rw [if_pos ⟨rfl, rfl⟩] at hsame
  subst hsame
  set d_eff : Fin q → Fin 4 → ℚ := fun a => if a ∈ Uᶜ then dB a else d0 a
  have hV : ValidS q (V1 ∪ H1) (grp ℓ.val) d_eff := by
    refine ⟨⟨fun a g' => ?_, fun a => ?_⟩, fun a ha => ?_, fun a ha => ?_⟩
    · dsimp only [d_eff]
      by_cases hs : a ∈ Uᶜ
      · rw [if_pos hs]
        by_cases h1 : a ∈ H1
        · rw [hdB1 a h1]; exact (prob4_detDist _).1 g'
        · have hm : a ∈ Uᶜ \ (H1 ∪ H1) := by simp [hs, h1]
          rw [hmiss a hm]; exact (prob4_missDist g g ℓ ℓ (hd.prob4 a)).1 g'
      · rw [if_neg hs]; dsimp only [d0]; rw [dif_pos (not_mem_compl_not hs)]
        exact (rotLR_avg_prob4 ℓ ℓ _).1 g'
    · dsimp only [d_eff]
      by_cases hs : a ∈ Uᶜ
      · rw [if_pos hs]
        by_cases h1 : a ∈ H1
        · rw [hdB1 a h1]; exact (prob4_detDist _).2
        · have hm : a ∈ Uᶜ \ (H1 ∪ H1) := by simp [hs, h1]
          rw [hmiss a hm]; exact (prob4_missDist g g ℓ ℓ (hd.prob4 a)).2
      · rw [if_neg hs]; dsimp only [d0]; rw [dif_pos (not_mem_compl_not hs)]
        exact (rotLR_avg_prob4 ℓ ℓ _).2
    · dsimp only [d_eff]
      rcases Finset.mem_union.1 ha with haV | haH
      · have hU : a ∈ U := hitU_subset U _ _ _ _ haV
        rw [if_neg (mem_not_compl hU)]; dsimp only [d0]; rw [dif_pos hU]
        obtain ⟨_, hmem, hy, _⟩ := Finset.mem_filter.1 haV
        rw [rotLR_avg_eq_detDist_of_eq ℓ ℓ (y_U ⟨a, hmem⟩) (Or.inl hy), hy]
      · rw [if_pos (hH1 haH), hdB1 a haH]
    · dsimp only [d_eff]
      by_cases hs : a ∈ Uᶜ
      · rw [if_pos hs]
        have hnh : a ∉ H1 := fun h1 => ha (Finset.mem_union_right V1 h1)
        have hm : a ∈ Uᶜ \ (H1 ∪ H1) := by simp [hs, hnh]
        rw [hmiss a hm]
        exact missDist_le_quarter_of_mod4_eq g g ℓ ℓ (hd.prob4 a) rfl
      · have hU := not_mem_compl_not hs
        rw [if_neg hs]; dsimp only [d0]; rw [dif_pos hU]
        have hnV : a ∉ V1 := fun h1 => ha (Finset.mem_union_left H1 h1)
        have hne : (y_U ⟨a, hU⟩).1 ≠ ℓ := by
          intro heq
          apply hnV
          exact Finset.mem_filter.2 ⟨hU, hU, heq, rfl⟩
        exact rotLR_avg_le_quarter (rfl : grp ℓ.val = grp ℓ.val) (y_U ⟨a, hU⟩) hne hne
  have hdisj : Disjoint V1 H1 := Finset.disjoint_left.2 fun a haV haH =>
    mem_not_compl (hitU_subset U _ _ _ _ haV) (hH1 haH)
  refine (hNextS (grp ℓ.val) (V1 ∪ H1) d_eff hV).trans (le_of_eq ?_)
  rw [hgs_cl _, Finset.card_union_of_disjoint hdisj]

private theorem peel_rotLR_ts_of_out {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ)
    {q r : ℕ} (g : Fin 4) {ℓ1 ℓ2 : Fin 32} (hne : ℓ1 ≠ ℓ2) (hmod : grp ℓ1.val = grp ℓ2.val)
    (U : Finset (Fin q)) {dist : Fin q → Fin 4 → ℚ} (hd : DistValid dist)
    {K : ℚ} (hK : 0 ≤ K) {gts : ℕ → ℕ → ℚ} (hgts_nn : ∀ x y, 0 ≤ gts x y)
    (hgts_cl : Clamped2 8 gts) (hNextTs : NextLayerVts dig q r K gts)
    (y_U : ↥U → LR C) :
    ((1 / 4 : ℚ) ^ U.card * ∑ k : ↥U → Fin 4,
      ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
        ∑ y_s : ↥Uᶜ → LR C,
          let V1 := hitU U (rotLREquiv ℓ1 ℓ2 k y_U) (fun _ => g) ℓ1 g
          let V2 := hitU U (rotLREquiv ℓ1 ℓ2 k y_U) (fun _ => g) ℓ2 g
          let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
          let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g
          let d' : Fin q → Fin 4 → ℚ := fun a =>
            if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
            else detDist (grp (rotLREquiv ℓ1 ℓ2 k y_U ⟨a, not_mem_compl_not h⟩).1.val)
          EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d') ≤
      (Fintype.card C : ℚ) ^ Uᶜ.card *
        outFold g g ℓ1 ℓ2 dist Uᶜ (fun a b => K * gts a b)
          (hitU U y_U (fun _ => g) ℓ1 g).card (hitU U y_U (fun _ => g) ℓ2 g).card := by
  set V1 := hitU U y_U (fun _ => g) ℓ1 g
  set V2 := hitU U y_U (fun _ => g) ℓ2 g
  have hV1k : ∀ k : ↥U → Fin 4, hitU U (rotLREquiv ℓ1 ℓ2 k y_U) (fun _ => g) ℓ1 g = V1 := by
    intro k; ext a; simp [V1, hitU, rotLREquiv, rotLR_eq_left]
  have hV2k : ∀ k : ↥U → Fin 4, hitU U (rotLREquiv ℓ1 ℓ2 k y_U) (fun _ => g) ℓ2 g = V2 := by
    intro k; ext a; simp [V2, hitU, rotLREquiv, rotLR_eq_right]
  set d0 : Fin q → Fin 4 → ℚ := fun a =>
    if hU : a ∈ U then fun g' => (1 / 4 : ℚ) * ∑ k0 : Fin 4, detDist (grp (rotLR ℓ1 ℓ2 k0 (y_U ⟨a, hU⟩)).1.val) g'
    else detDist 0
  have hswap :
      ((1 / 4 : ℚ) ^ U.card * ∑ k : ↥U → Fin 4,
        ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
          ∑ y_s : ↥Uᶜ → LR C,
            let V1' := hitU U (rotLREquiv ℓ1 ℓ2 k y_U) (fun _ => g) ℓ1 g
            let V2' := hitU U (rotLREquiv ℓ1 ℓ2 k y_U) (fun _ => g) ℓ2 g
            let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
            let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g
            let d' : Fin q → Fin 4 → ℚ := fun a =>
              if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
              else detDist (grp (rotLREquiv ℓ1 ℓ2 k y_U ⟨a, not_mem_compl_not h⟩).1.val)
            EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1' ∪ H1) (V2' ∪ H2) d') =
      ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
        ∑ y_s : ↥Uᶜ → LR C,
          let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
          let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g
          EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) (fun a =>
            if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val) else d0 a) := by
    rw [Finset.mul_sum]
    have hmul : ∀ k : ↥U → Fin 4,
        (1 / 4 : ℚ) ^ U.card * ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) * ∑ y_s : ↥Uᶜ → LR C,
            (let V1' := hitU U (rotLREquiv ℓ1 ℓ2 k y_U) (fun _ => g) ℓ1 g
             let V2' := hitU U (rotLREquiv ℓ1 ℓ2 k y_U) (fun _ => g) ℓ2 g
             let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
             let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g
             let d' : Fin q → Fin 4 → ℚ := fun a =>
               if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
               else detDist (grp (rotLREquiv ℓ1 ℓ2 k y_U ⟨a, not_mem_compl_not h⟩).1.val)
             EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1' ∪ H1) (V2' ∪ H2) d') =
          ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) * ((1 / 4 : ℚ) ^ U.card * ∑ y_s : ↥Uᶜ → LR C,
            (let V1' := hitU U (rotLREquiv ℓ1 ℓ2 k y_U) (fun _ => g) ℓ1 g
             let V2' := hitU U (rotLREquiv ℓ1 ℓ2 k y_U) (fun _ => g) ℓ2 g
             let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
             let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g
             let d' : Fin q → Fin 4 → ℚ := fun a =>
               if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
               else detDist (grp (rotLREquiv ℓ1 ℓ2 k y_U ⟨a, not_mem_compl_not h⟩).1.val)
             EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1' ∪ H1) (V2' ∪ H2) d')) := by
      intro k; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ga_s _; ring
    simp_rw [hmul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ga_s _
    rw [← Finset.mul_sum]
    congr 1
    have hpush : ∀ k : ↥U → Fin 4,
        (1 / 4 : ℚ) ^ U.card * ∑ y_s : ↥Uᶜ → LR C,
          (let V1' := hitU U (rotLREquiv ℓ1 ℓ2 k y_U) (fun _ => g) ℓ1 g
           let V2' := hitU U (rotLREquiv ℓ1 ℓ2 k y_U) (fun _ => g) ℓ2 g
           let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
           let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g
           let d' : Fin q → Fin 4 → ℚ := fun a =>
             if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
             else detDist (grp (rotLREquiv ℓ1 ℓ2 k y_U ⟨a, not_mem_compl_not h⟩).1.val)
           EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1' ∪ H1) (V2' ∪ H2) d') =
        ∑ y_s : ↥Uᶜ → LR C, (1 / 4 : ℚ) ^ U.card *
          (let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
           let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g
           let d' : Fin q → Fin 4 → ℚ := fun a =>
             if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
             else if hU : a ∈ U then detDist (grp (rotLR ℓ1 ℓ2 (k ⟨a, hU⟩) (y_U ⟨a, hU⟩)).1.val)
             else detDist 0
           EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d') := by
      intro k; simp_rw [hV1k, hV2k]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y_s _
      congr 2; funext a
      by_cases hc : a ∈ Uᶜ
      · simp [hc]
      · simp [hc, not_mem_compl_not hc, rotLREquiv]
    simp_rw [hpush]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y_s _
    have havg := @EPV_avg_sub C _ dig q r (grp ℓ1.val) (grp ℓ2.val)
      (V1 ∪ Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1)
      (V2 ∪ Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g)
      U Uᶜ disjoint_compl_right (fun a => detDist (grp (y_s a).1.val)) (fun _ => detDist 0)
      (fun u k0 => grp (rotLR ℓ1 ℓ2 k0 (y_U u)).1.val)
    exact havg
  rw [hswap]
  refine peelOut_EPV_masked dig g g (grp ℓ1.val) (grp ℓ2.val) ℓ1 ℓ2 U V1 V2
    (hitU_subset U _ _ _ _) (hitU_subset U _ _ _ _) hd d0 (fun a b => K * gts a b)
    (fun a b => mul_nonneg hK (hgts_nn a b)) ?_
  intro H1 H2 dB hH1 hH2 hsame hdB1 hdB2 hmiss
  rw [if_neg (fun h => hne h.2)] at hsame
  set d_eff : Fin q → Fin 4 → ℚ := fun a => if a ∈ Uᶜ then dB a else d0 a
  have hdisjV : Disjoint V1 V2 := Finset.disjoint_left.2 fun a ha1 ha2 => by
    obtain ⟨_, h1, hy1, _⟩ := Finset.mem_filter.1 ha1
    obtain ⟨_, h2, hy2, _⟩ := Finset.mem_filter.1 ha2
    exact hne (hy1.symm.trans hy2)
  have hdisj_all : Disjoint (V1 ∪ H1) (V2 ∪ H2) := by
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2 ⟨hdisjV, ?_⟩,
      Finset.disjoint_union_right.2 ⟨?_, hsame⟩⟩
    · exact Finset.disjoint_left.2 fun a ha1 ha2 => mem_not_compl (hitU_subset U _ _ _ _ ha1) (hH2 ha2)
    · exact Finset.disjoint_left.2 fun a ha1 ha2 => mem_not_compl (hitU_subset U _ _ _ _ ha2) (hH1 ha1)
  have hV : ValidTs q (V1 ∪ H1) (V2 ∪ H2) (grp ℓ1.val) d_eff := by
    refine ⟨hdisj_all, ⟨fun a g' => ?_, fun a => ?_⟩, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
    · dsimp only [d_eff]
      by_cases hs : a ∈ Uᶜ
      · rw [if_pos hs]
        by_cases h1 : a ∈ H1
        · rw [hdB1 a h1]; exact (prob4_detDist _).1 g'
        · by_cases h2 : a ∈ H2
          · rw [hdB2 a (Finset.mem_sdiff.2 ⟨h2, h1⟩)]; exact (prob4_detDist _).1 g'
          · have hm : a ∈ Uᶜ \ (H1 ∪ H2) := by simp [hs, h1, h2]
            rw [hmiss a hm]; exact (prob4_missDist g g ℓ1 ℓ2 (hd.prob4 a)).1 g'
      · rw [if_neg hs]; dsimp only [d0]; rw [dif_pos (not_mem_compl_not hs)]
        exact (rotLR_avg_prob4 ℓ1 ℓ2 _).1 g'
    · dsimp only [d_eff]
      by_cases hs : a ∈ Uᶜ
      · rw [if_pos hs]
        by_cases h1 : a ∈ H1
        · rw [hdB1 a h1]; exact (prob4_detDist _).2
        · by_cases h2 : a ∈ H2
          · rw [hdB2 a (Finset.mem_sdiff.2 ⟨h2, h1⟩)]; exact (prob4_detDist _).2
          · have hm : a ∈ Uᶜ \ (H1 ∪ H2) := by simp [hs, h1, h2]
            rw [hmiss a hm]; exact (prob4_missDist g g ℓ1 ℓ2 (hd.prob4 a)).2
      · rw [if_neg hs]; dsimp only [d0]; rw [dif_pos (not_mem_compl_not hs)]
        exact (rotLR_avg_prob4 ℓ1 ℓ2 _).2
    · dsimp only [d_eff]
      rcases Finset.mem_union.1 ha with haV | haH
      · have hU : a ∈ U := hitU_subset U _ _ _ _ haV
        rw [if_neg (mem_not_compl hU)]; dsimp only [d0]; rw [dif_pos hU]
        obtain ⟨_, hmem, hy, _⟩ := Finset.mem_filter.1 haV
        rw [rotLR_avg_eq_detDist_of_eq ℓ1 ℓ2 _ (Or.inl hy), hy]
      · rw [if_pos (hH1 haH), hdB1 a haH]
    · dsimp only [d_eff]
      rcases Finset.mem_union.1 ha with haV | haH
      · have hU : a ∈ U := hitU_subset U _ _ _ _ haV
        rw [if_neg (mem_not_compl hU)]; dsimp only [d0]; rw [dif_pos hU]
        obtain ⟨_, hmem, hy, _⟩ := Finset.mem_filter.1 haV
        rw [rotLR_avg_eq_detDist_of_eq ℓ1 ℓ2 _ (Or.inr hy), hy, hmod]
      · have hnh1 : a ∉ H1 := fun h1 => Finset.disjoint_left.1 hsame h1 haH
        rw [if_pos (hH2 haH), hdB2 a (Finset.mem_sdiff.2 ⟨haH, hnh1⟩), hmod]
    · dsimp only [d_eff]
      by_cases hs : a ∈ Uᶜ
      · rw [if_pos hs]
        have hn1 : a ∉ H1 := fun h1 => ha (Finset.mem_union_left _ (Finset.mem_union_right _ h1))
        have hn2 : a ∉ H2 := fun h2 => ha (Finset.mem_union_right _ (Finset.mem_union_right _ h2))
        have hm : a ∈ Uᶜ \ (H1 ∪ H2) := by simp [hs, hn1, hn2]
        rw [hmiss a hm]
        exact missDist_le_quarter_of_mod4_eq g g ℓ1 ℓ2 (hd.prob4 a) hmod
      · have hU := not_mem_compl_not hs
        rw [if_neg hs]; dsimp only [d0]; rw [dif_pos hU]
        have hn1 : a ∉ V1 := fun h1 => ha (Finset.mem_union_left _ (Finset.mem_union_left _ h1))
        have hn2 : a ∉ V2 := fun h2 => ha (Finset.mem_union_right _ (Finset.mem_union_left _ h2))
        have hne1 : (y_U ⟨a, hU⟩).1 ≠ ℓ1 := fun heq => hn1 (Finset.mem_filter.2 ⟨hU, hU, heq, rfl⟩)
        have hne2 : (y_U ⟨a, hU⟩).1 ≠ ℓ2 := fun heq => hn2 (Finset.mem_filter.2 ⟨hU, hU, heq, rfl⟩)
        exact rotLR_avg_le_quarter hmod (y_U ⟨a, hU⟩) hne1 hne2
  have hd1 : Disjoint V1 H1 := Finset.disjoint_left.2 fun a ha1 ha2 =>
    mem_not_compl (hitU_subset U _ _ _ _ ha1) (hH1 ha2)
  have hd2 : Disjoint V2 H2 := Finset.disjoint_left.2 fun a ha1 ha2 =>
    mem_not_compl (hitU_subset U _ _ _ _ ha1) (hH2 ha2)
  have heqv := (hNextTs (grp ℓ1.val) (V1 ∪ H1) (V2 ∪ H2) d_eff hV)
  rw [← hmod]
  refine heqv.trans (le_of_eq ?_)
  rw [hgts_cl _ _, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]

private theorem peel_ts_to_td_of_out {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ)
    {q r : ℕ} (g : Fin 4) {ℓ1 ℓ2 : Fin 32} (hmod : grp ℓ1.val ≠ grp ℓ2.val)
    (U : Finset (Fin q)) {dist : Fin q → Fin 4 → ℚ} (hd : DistValid dist)
    {K : ℚ} (hK : 0 ≤ K) {gtd : ℕ → ℕ → ℚ} (hgtd_nn : ∀ x y, 0 ≤ gtd x y)
    (hgtd_cl : Clamped2 8 gtd) (hNextTd : NextLayerVtd dig q r K gtd)
    (y_U : ↥U → LR C)
    (hDK : U.card - ((hitU U y_U (fun _ => g) ℓ1 g).card + (hitU U y_U (fun _ => g) ℓ2 g).card) ≤ 12) :
    (∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
      ∑ y_s : ↥Uᶜ → LR C,
        let V1 := hitU U y_U (fun _ => g) ℓ1 g
        let V2 := hitU U y_U (fun _ => g) ℓ2 g
        let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
        let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g
        let d' : Fin q → Fin 4 → ℚ := fun a =>
          if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
          else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
        EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d') ≤
      (Fintype.card C : ℚ) ^ Uᶜ.card *
        outFold g g ℓ1 ℓ2 dist Uᶜ (fun a b => K * gtd a b)
          (hitU U y_U (fun _ => g) ℓ1 g).card (hitU U y_U (fun _ => g) ℓ2 g).card := by
  have hne : ℓ1 ≠ ℓ2 := fun h => hmod (congrArg (fun x : Fin 32 => grp x.val) h)
  set V1 := hitU U y_U (fun _ => g) ℓ1 g
  set V2 := hitU U y_U (fun _ => g) ℓ2 g
  set d0 : Fin q → Fin 4 → ℚ := fun a =>
    if hU : a ∈ U then detDist (grp (y_U ⟨a, hU⟩).1.val) else detDist 0
  have hd0_eq :
      (∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
        ∑ y_s : ↥Uᶜ → LR C,
          let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
          let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g
          let d' : Fin q → Fin 4 → ℚ := fun a =>
            if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
            else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
          EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d') =
      ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
        ∑ y_s : ↥Uᶜ → LR C,
          let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
          let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g
          EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) (fun a =>
            if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val) else d0 a) := by
    apply Finset.sum_congr rfl; intro ga_s _; congr 1
    apply Finset.sum_congr rfl; intro y_s _; dsimp only; congr 1; funext a
    by_cases ha : a ∈ Uᶜ <;> simp [ha, d0, not_mem_compl_not]
  dsimp only; rw [hd0_eq]
  refine peelOut_EPV_masked dig g g (grp ℓ1.val) (grp ℓ2.val) ℓ1 ℓ2 U V1 V2
    (hitU_subset U _ _ _ _) (hitU_subset U _ _ _ _) hd d0 (fun a b => K * gtd a b)
    (fun a b => mul_nonneg hK (hgtd_nn a b)) ?_
  intro H1 H2 dB hH1 hH2 hsame hdB1 hdB2 hmiss
  rw [if_neg (fun h => hne h.2)] at hsame
  set d_eff : Fin q → Fin 4 → ℚ := fun a => if a ∈ Uᶜ then dB a else d0 a
  have hdisjV : Disjoint V1 V2 := Finset.disjoint_left.2 fun a ha1 ha2 => by
    obtain ⟨_, _, hy1, _⟩ := Finset.mem_filter.1 ha1
    obtain ⟨_, _, hy2, _⟩ := Finset.mem_filter.1 ha2
    exact hne (hy1.symm.trans hy2)
  have hdisj_all : Disjoint (V1 ∪ H1) (V2 ∪ H2) := by
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2 ⟨hdisjV, ?_⟩,
      Finset.disjoint_union_right.2 ⟨?_, hsame⟩⟩
    · exact Finset.disjoint_left.2 fun a ha1 ha2 => mem_not_compl (hitU_subset U _ _ _ _ ha1) (hH2 ha2)
    · exact Finset.disjoint_left.2 fun a ha1 ha2 => mem_not_compl (hitU_subset U _ _ _ _ ha2) (hH1 ha1)
  have hV : ValidTd q (V1 ∪ H1) (V2 ∪ H2) (grp ℓ1.val) (grp ℓ2.val) d_eff := by
    refine ⟨hmod, hdisj_all, ⟨fun a g' => ?_, fun a => ?_⟩, fun a ha => ?_, fun a ha => ?_,
        U \ (V1 ∪ V2), ?_, ?_, ?_⟩
    · dsimp only [d_eff]
      by_cases hs : a ∈ Uᶜ
      · rw [if_pos hs]
        by_cases h1 : a ∈ H1
        · rw [hdB1 a h1]; exact (prob4_detDist _).1 g'
        · by_cases h2 : a ∈ H2
          · rw [hdB2 a (Finset.mem_sdiff.2 ⟨h2, h1⟩)]; exact (prob4_detDist _).1 g'
          · have hm : a ∈ Uᶜ \ (H1 ∪ H2) := by simp [hs, h1, h2]
            rw [hmiss a hm]; exact (prob4_missDist g g ℓ1 ℓ2 (hd.prob4 a)).1 g'
      · rw [if_neg hs]; dsimp only [d0]; rw [dif_pos (not_mem_compl_not hs)]
        exact (prob4_detDist _).1 g'
    · dsimp only [d_eff]
      by_cases hs : a ∈ Uᶜ
      · rw [if_pos hs]
        by_cases h1 : a ∈ H1
        · rw [hdB1 a h1]; exact (prob4_detDist _).2
        · by_cases h2 : a ∈ H2
          · rw [hdB2 a (Finset.mem_sdiff.2 ⟨h2, h1⟩)]; exact (prob4_detDist _).2
          · have hm : a ∈ Uᶜ \ (H1 ∪ H2) := by simp [hs, h1, h2]
            rw [hmiss a hm]; exact (prob4_missDist g g ℓ1 ℓ2 (hd.prob4 a)).2
      · rw [if_neg hs]; dsimp only [d0]; rw [dif_pos (not_mem_compl_not hs)]
        exact (prob4_detDist _).2
    · dsimp only [d_eff]
      rcases Finset.mem_union.1 ha with haV | haH
      · have hU := hitU_subset U _ _ _ _ haV
        rw [if_neg (mem_not_compl hU)]; dsimp only [d0]; rw [dif_pos hU]
        obtain ⟨_, _, hy, _⟩ := Finset.mem_filter.1 haV
        rw [hy]
      · rw [if_pos (hH1 haH), hdB1 a haH]
    · dsimp only [d_eff]
      rcases Finset.mem_union.1 ha with haV | haH
      · have hU := hitU_subset U _ _ _ _ haV
        rw [if_neg (mem_not_compl hU)]; dsimp only [d0]; rw [dif_pos hU]
        obtain ⟨_, _, hy, _⟩ := Finset.mem_filter.1 haV
        rw [hy]
      · have hnh1 : a ∉ H1 := fun h1 => Finset.disjoint_left.1 hsame h1 haH
        rw [if_pos (hH2 haH), hdB2 a (Finset.mem_sdiff.2 ⟨haH, hnh1⟩)]
    · refine Finset.disjoint_left.2 fun a haD haU => ?_
      rw [Finset.mem_sdiff] at haD
      rcases Finset.mem_union.1 haU with ha1 | ha2
      · rcases Finset.mem_union.1 ha1 with h1 | h1
        · exact haD.2 (Finset.mem_union_left _ h1)
        · exact mem_not_compl haD.1 (hH1 h1)
      · rcases Finset.mem_union.1 ha2 with h2 | h2
        · exact haD.2 (Finset.mem_union_right _ h2)
        · exact mem_not_compl haD.1 (hH2 h2)
    · have hsub : V1 ∪ V2 ⊆ U := Finset.union_subset (hitU_subset U _ _ _ _) (hitU_subset U _ _ _ _)
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_union_of_disjoint hdisjV]
      exact hDK
    · intro a ha
      have hs : a ∈ Uᶜ := by
        rw [Finset.mem_compl]
        intro hU
        apply ha
        by_cases hv : a ∈ V1 ∪ V2
        · rcases Finset.mem_union.1 hv with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h1))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ h2))
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hU, hv⟩)
      have hn1 : a ∉ H1 := fun h1 => ha (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h1)))
      have hn2 : a ∉ H2 := fun h2 => ha (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ h2)))
      have hm : a ∈ Uᶜ \ (H1 ∪ H2) := by simp [hs, hn1, hn2]
      dsimp only [d_eff]
      rw [if_pos hs, hmiss a hm]
      exact missDist_le_8_31_of_mod4_ne g g ℓ1 ℓ2 (hd.prob4 a) hmod
  have hd1 : Disjoint V1 H1 := Finset.disjoint_left.2 fun a ha1 ha2 =>
    mem_not_compl (hitU_subset U _ _ _ _ ha1) (hH1 ha2)
  have hd2 : Disjoint V2 H2 := Finset.disjoint_left.2 fun a ha1 ha2 =>
    mem_not_compl (hitU_subset U _ _ _ _ ha1) (hH2 ha2)
  refine (hNextTd (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d_eff hV).trans (le_of_eq ?_)
  rw [hgtd_cl _ _, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]

private theorem peel_ts_to_tdSat_of_out {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ)
    {q r : ℕ} (g : Fin 4) {ℓ1 ℓ2 : Fin 32} (hmod : grp ℓ1.val ≠ grp ℓ2.val)
    (U : Finset (Fin q)) {dist : Fin q → Fin 4 → ℚ} (hd : DistValid dist)
    {K : ℚ} (hK : 0 ≤ K) {gtdSat : ℕ → ℕ → ℚ} (hgtdSat_nn : ∀ x y, 0 ≤ gtdSat x y)
    (hgtdSat_cl : Clamped2 8 gtdSat) (hNextTdSat : NextLayerVtdSat dig q r K gtdSat)
    (y_U : ↥U → LR C) :
    (∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
      ∑ y_s : ↥Uᶜ → LR C,
        let V1 := hitU U y_U (fun _ => g) ℓ1 g
        let V2 := hitU U y_U (fun _ => g) ℓ2 g
        let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
        let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g
        let d' : Fin q → Fin 4 → ℚ := fun a =>
          if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
          else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
        EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d') ≤
      (Fintype.card C : ℚ) ^ Uᶜ.card *
        outFold g g ℓ1 ℓ2 dist Uᶜ (fun a b => K * gtdSat a b)
          (hitU U y_U (fun _ => g) ℓ1 g).card (hitU U y_U (fun _ => g) ℓ2 g).card := by
  have hne : ℓ1 ≠ ℓ2 := fun h => hmod (congrArg (fun x : Fin 32 => grp x.val) h)
  set V1 := hitU U y_U (fun _ => g) ℓ1 g
  set V2 := hitU U y_U (fun _ => g) ℓ2 g
  set d0 : Fin q → Fin 4 → ℚ := fun a =>
    if hU : a ∈ U then detDist (grp (y_U ⟨a, hU⟩).1.val) else detDist 0
  have hd0_eq :
      (∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
        ∑ y_s : ↥Uᶜ → LR C,
          let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
          let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g
          let d' : Fin q → Fin 4 → ℚ := fun a =>
            if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
            else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
          EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d') =
      ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
        ∑ y_s : ↥Uᶜ → LR C,
          let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
          let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g
          EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) (fun a =>
            if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val) else d0 a) := by
    apply Finset.sum_congr rfl; intro ga_s _; congr 1
    apply Finset.sum_congr rfl; intro y_s _; dsimp only; congr 1; funext a
    by_cases ha : a ∈ Uᶜ <;> simp [ha, d0, not_mem_compl_not]
  dsimp only; rw [hd0_eq]
  refine peelOut_EPV_masked dig g g (grp ℓ1.val) (grp ℓ2.val) ℓ1 ℓ2 U V1 V2
    (hitU_subset U _ _ _ _) (hitU_subset U _ _ _ _) hd d0 (fun a b => K * gtdSat a b)
    (fun a b => mul_nonneg hK (hgtdSat_nn a b)) ?_
  intro H1 H2 dB hH1 hH2 hsame hdB1 hdB2 hmiss
  rw [if_neg (fun h => hne h.2)] at hsame
  set d_eff : Fin q → Fin 4 → ℚ := fun a => if a ∈ Uᶜ then dB a else d0 a
  have hdisjV : Disjoint V1 V2 := Finset.disjoint_left.2 fun a ha1 ha2 => by
    obtain ⟨_, _, hy1, _⟩ := Finset.mem_filter.1 ha1
    obtain ⟨_, _, hy2, _⟩ := Finset.mem_filter.1 ha2
    exact hne (hy1.symm.trans hy2)
  have hdisj_all : Disjoint (V1 ∪ H1) (V2 ∪ H2) := by
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2 ⟨hdisjV, ?_⟩,
      Finset.disjoint_union_right.2 ⟨?_, hsame⟩⟩
    · exact Finset.disjoint_left.2 fun a ha1 ha2 => mem_not_compl (hitU_subset U _ _ _ _ ha1) (hH2 ha2)
    · exact Finset.disjoint_left.2 fun a ha1 ha2 => mem_not_compl (hitU_subset U _ _ _ _ ha2) (hH1 ha1)
  have hV : ValidTdSat q (V1 ∪ H1) (V2 ∪ H2) (grp ℓ1.val) (grp ℓ2.val) d_eff := by
    refine ⟨hmod, hdisj_all, ⟨fun a g' => ?_, fun a => ?_⟩, fun a ha => ?_, fun a ha => ?_⟩
    · dsimp only [d_eff]
      by_cases hs : a ∈ Uᶜ
      · rw [if_pos hs]
        by_cases h1 : a ∈ H1
        · rw [hdB1 a h1]; exact (prob4_detDist _).1 g'
        · by_cases h2 : a ∈ H2
          · rw [hdB2 a (Finset.mem_sdiff.2 ⟨h2, h1⟩)]; exact (prob4_detDist _).1 g'
          · have hm : a ∈ Uᶜ \ (H1 ∪ H2) := by simp [hs, h1, h2]
            rw [hmiss a hm]; exact (prob4_missDist g g ℓ1 ℓ2 (hd.prob4 a)).1 g'
      · rw [if_neg hs]; dsimp only [d0]; rw [dif_pos (not_mem_compl_not hs)]
        exact (prob4_detDist _).1 g'
    · dsimp only [d_eff]
      by_cases hs : a ∈ Uᶜ
      · rw [if_pos hs]
        by_cases h1 : a ∈ H1
        · rw [hdB1 a h1]; exact (prob4_detDist _).2
        · by_cases h2 : a ∈ H2
          · rw [hdB2 a (Finset.mem_sdiff.2 ⟨h2, h1⟩)]; exact (prob4_detDist _).2
          · have hm : a ∈ Uᶜ \ (H1 ∪ H2) := by simp [hs, h1, h2]
            rw [hmiss a hm]; exact (prob4_missDist g g ℓ1 ℓ2 (hd.prob4 a)).2
      · rw [if_neg hs]; dsimp only [d0]; rw [dif_pos (not_mem_compl_not hs)]
        exact (prob4_detDist _).2
    · dsimp only [d_eff]
      rcases Finset.mem_union.1 ha with haV | haH
      · have hU := hitU_subset U _ _ _ _ haV
        rw [if_neg (mem_not_compl hU)]; dsimp only [d0]; rw [dif_pos hU]
        obtain ⟨_, _, hy, _⟩ := Finset.mem_filter.1 haV
        rw [hy]
      · rw [if_pos (hH1 haH), hdB1 a haH]
    · dsimp only [d_eff]
      rcases Finset.mem_union.1 ha with haV | haH
      · have hU := hitU_subset U _ _ _ _ haV
        rw [if_neg (mem_not_compl hU)]; dsimp only [d0]; rw [dif_pos hU]
        obtain ⟨_, _, hy, _⟩ := Finset.mem_filter.1 haV
        rw [hy]
      · have hnh1 : a ∉ H1 := fun h1 => Finset.disjoint_left.1 hsame h1 haH
        rw [if_pos (hH2 haH), hdB2 a (Finset.mem_sdiff.2 ⟨haH, hnh1⟩)]
  have hd1 : Disjoint V1 H1 := Finset.disjoint_left.2 fun a ha1 ha2 =>
    mem_not_compl (hitU_subset U _ _ _ _ ha1) (hH1 ha2)
  have hd2 : Disjoint V2 H2 := Finset.disjoint_left.2 fun a ha1 ha2 =>
    mem_not_compl (hitU_subset U _ _ _ _ ha1) (hH2 ha2)
  refine (hNextTdSat (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d_eff hV).trans (le_of_eq ?_)
  rw [hgtdSat_cl _ _, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]

private theorem peel_td_to_ts_two_of_out {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ)
    {q r : ℕ} {g1 g2 : Fin 4} (hg : g1 ≠ g2)
    {ℓ1 ℓ2 : Fin 32} (hmod : grp ℓ1.val = grp ℓ2.val)
    {A1 A2 : Finset (Fin q)} (hd12 : Disjoint A1 A2)
    {dist : Fin q → Fin 4 → ℚ} (hd : DistValid dist)
    {K : ℚ} (hK : 0 ≤ K) {gts : ℕ → ℕ → ℚ} (hgts_nn : ∀ x y, 0 ≤ gts x y)
    (hgts_cl : Clamped2 8 gts) (hNextTs : NextLayerVts dig q r K gts)
    (y_U : ↥(A1 ∪ A2) → LR C) :
    ((1 / 4 : ℚ) ^ (A1 ∪ A2).card * ∑ k : ↥(A1 ∪ A2) → Fin 4,
      ∑ ga_s : ↥(A1 ∪ A2)ᶜ → Fin 4, (∏ a : ↥(A1 ∪ A2)ᶜ, dist a.1 (ga_s a)) *
        ∑ y_s : ↥(A1 ∪ A2)ᶜ → LR C,
          let V1 := hitU (A1 ∪ A2) (rotLREquivTwo hd12 ℓ1 ℓ2 k y_U) (fun u => if u.1 ∈ A1 then g1 else g2) ℓ1 g1
          let V2 := hitU (A1 ∪ A2) (rotLREquivTwo hd12 ℓ1 ℓ2 k y_U) (fun u => if u.1 ∈ A1 then g1 else g2) ℓ2 g2
          let H1 := (A1 ∪ A2)ᶜ.filter fun a => ∃ h : a ∈ (A1 ∪ A2)ᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
          let H2 := (A1 ∪ A2)ᶜ.filter fun a => ∃ h : a ∈ (A1 ∪ A2)ᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
          let d' : Fin q → Fin 4 → ℚ := fun a =>
            if h : a ∈ (A1 ∪ A2)ᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
            else detDist (grp (rotLREquivTwo hd12 ℓ1 ℓ2 k y_U ⟨a, not_mem_compl_not h⟩).1.val)
          EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d') ≤
      (Fintype.card C : ℚ) ^ (A1 ∪ A2)ᶜ.card *
        outFold g1 g2 ℓ1 ℓ2 dist (A1 ∪ A2)ᶜ (fun a b => K * gts a b)
          (hitU (A1 ∪ A2) y_U (fun u => if u.1 ∈ A1 then g1 else g2) ℓ1 g1).card
          (hitU (A1 ∪ A2) y_U (fun u => if u.1 ∈ A1 then g1 else g2) ℓ2 g2).card := by
  revert y_U
  set U := A1 ∪ A2
  intro y_U
  set ga_U : ↥U → Fin 4 := fun u => if u.1 ∈ A1 then g1 else g2
  set V1 := hitU U y_U ga_U ℓ1 g1
  set V2 := hitU U y_U ga_U ℓ2 g2
  have hV1k : ∀ k : ↥U → Fin 4, hitU U (rotLREquivTwo hd12 ℓ1 ℓ2 k y_U) ga_U ℓ1 g1 = V1 := by
    intro k
    dsimp only [V1]
    rw [hitU_union_left_diff hd12 hg, hitU_union_left_diff hd12 hg]
    ext a
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ha1, h, hy⟩
      refine ⟨ha1, h, ?_⟩
      simpa [rotLREquivTwo, ha1, rotLR_eq_left] using hy
    · rintro ⟨ha1, h, hy⟩
      refine ⟨ha1, h, ?_⟩
      simp [rotLREquivTwo, ha1, rotLR_eq_left, hy]
  have hV2k : ∀ k : ↥U → Fin 4, hitU U (rotLREquivTwo hd12 ℓ1 ℓ2 k y_U) ga_U ℓ2 g2 = V2 := by
    intro k
    dsimp only [V2]
    rw [hitU_union_right_diff hd12 hg, hitU_union_right_diff hd12 hg]
    ext a
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ha2, h, hy⟩
      have hna1 : a ∉ A1 := fun ha1 => Finset.disjoint_left.1 hd12 ha1 ha2
      refine ⟨ha2, h, ?_⟩
      simpa [rotLREquivTwo, hna1, rotLR_eq_left] using hy
    · rintro ⟨ha2, h, hy⟩
      have hna1 : a ∉ A1 := fun ha1 => Finset.disjoint_left.1 hd12 ha1 ha2
      refine ⟨ha2, h, ?_⟩
      simp [rotLREquivTwo, hna1, rotLR_eq_left, hy]
  set d0 : Fin q → Fin 4 → ℚ := fun a =>
    if hU : a ∈ U then
      fun g' => (1 / 4 : ℚ) * ∑ k0 : Fin 4,
        detDist (if a ∈ A1 then grp (rotLR ℓ1 ℓ1 k0 (y_U ⟨a, hU⟩)).1.val
          else grp (rotLR ℓ2 ℓ2 k0 (y_U ⟨a, hU⟩)).1.val) g'
    else detDist 0
  have hswap :
      ((1 / 4 : ℚ) ^ U.card * ∑ k : ↥U → Fin 4,
        ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
          ∑ y_s : ↥Uᶜ → LR C,
            let V1' := hitU U (rotLREquivTwo hd12 ℓ1 ℓ2 k y_U) ga_U ℓ1 g1
            let V2' := hitU U (rotLREquivTwo hd12 ℓ1 ℓ2 k y_U) ga_U ℓ2 g2
            let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
            let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
            let d' : Fin q → Fin 4 → ℚ := fun a =>
              if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
              else detDist (grp (rotLREquivTwo hd12 ℓ1 ℓ2 k y_U ⟨a, not_mem_compl_not h⟩).1.val)
            EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1' ∪ H1) (V2' ∪ H2) d') =
      ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
        ∑ y_s : ↥Uᶜ → LR C,
          let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
          let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
          EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) (fun a =>
            if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val) else d0 a) := by
    rw [Finset.mul_sum]
    have hmul : ∀ k : ↥U → Fin 4,
        (1 / 4 : ℚ) ^ U.card * ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) * ∑ y_s : ↥Uᶜ → LR C,
            (let V1' := hitU U (rotLREquivTwo hd12 ℓ1 ℓ2 k y_U) ga_U ℓ1 g1
             let V2' := hitU U (rotLREquivTwo hd12 ℓ1 ℓ2 k y_U) ga_U ℓ2 g2
             let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
             let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
             let d' : Fin q → Fin 4 → ℚ := fun a =>
               if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
               else detDist (grp (rotLREquivTwo hd12 ℓ1 ℓ2 k y_U ⟨a, not_mem_compl_not h⟩).1.val)
             EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1' ∪ H1) (V2' ∪ H2) d') =
          ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) * ((1 / 4 : ℚ) ^ U.card * ∑ y_s : ↥Uᶜ → LR C,
            (let V1' := hitU U (rotLREquivTwo hd12 ℓ1 ℓ2 k y_U) ga_U ℓ1 g1
             let V2' := hitU U (rotLREquivTwo hd12 ℓ1 ℓ2 k y_U) ga_U ℓ2 g2
             let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
             let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
             let d' : Fin q → Fin 4 → ℚ := fun a =>
               if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
               else detDist (grp (rotLREquivTwo hd12 ℓ1 ℓ2 k y_U ⟨a, not_mem_compl_not h⟩).1.val)
             EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1' ∪ H1) (V2' ∪ H2) d')) := by
      intro k; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ga_s _; ring
    simp_rw [hmul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ga_s _
    rw [← Finset.mul_sum]
    congr 1
    have hpush : ∀ k : ↥U → Fin 4,
        (1 / 4 : ℚ) ^ U.card * ∑ y_s : ↥Uᶜ → LR C,
          (let V1' := hitU U (rotLREquivTwo hd12 ℓ1 ℓ2 k y_U) ga_U ℓ1 g1
           let V2' := hitU U (rotLREquivTwo hd12 ℓ1 ℓ2 k y_U) ga_U ℓ2 g2
           let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
           let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
           let d' : Fin q → Fin 4 → ℚ := fun a =>
             if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
             else detDist (grp (rotLREquivTwo hd12 ℓ1 ℓ2 k y_U ⟨a, not_mem_compl_not h⟩).1.val)
           EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1' ∪ H1) (V2' ∪ H2) d') =
        ∑ y_s : ↥Uᶜ → LR C, (1 / 4 : ℚ) ^ U.card *
          (let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
           let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
           let d' : Fin q → Fin 4 → ℚ := fun a =>
             if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
             else if hU : a ∈ U then detDist (if a ∈ A1 then grp (rotLR ℓ1 ℓ1 (k ⟨a, hU⟩) (y_U ⟨a, hU⟩)).1.val
               else grp (rotLR ℓ2 ℓ2 (k ⟨a, hU⟩) (y_U ⟨a, hU⟩)).1.val)
             else detDist 0
           EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d') := by
      intro k; simp_rw [hV1k, hV2k]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y_s _
      congr 2; funext a
      by_cases hc : a ∈ Uᶜ
      · simp [hc]
      · simp only [hc, ↓reduceDIte, not_mem_compl_not hc, rotLREquivTwo]
        by_cases ha1 : a ∈ A1 <;> simp [ha1]
    simp_rw [hpush]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y_s _
    have havg := @EPV_avg_sub C _ dig q r (grp ℓ1.val) (grp ℓ2.val)
      (V1 ∪ Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1)
      (V2 ∪ Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2)
      U Uᶜ disjoint_compl_right (fun a => detDist (grp (y_s a).1.val)) (fun _ => detDist 0)
      (fun u k0 => if u.1 ∈ A1 then grp (rotLR ℓ1 ℓ1 k0 (y_U u)).1.val
        else grp (rotLR ℓ2 ℓ2 k0 (y_U u)).1.val)
    exact havg
  rw [hswap]
  refine peelOut_EPV_masked dig g1 g2 (grp ℓ1.val) (grp ℓ2.val) ℓ1 ℓ2 U V1 V2
    (hitU_subset U _ _ _ _) (hitU_subset U _ _ _ _) hd d0 (fun a b => K * gts a b)
    (fun a b => mul_nonneg hK (hgts_nn a b)) ?_
  intro H1 H2 dB hH1 hH2 hsame hdB1 hdB2 hmiss
  rw [if_neg (fun h => hg h.1)] at hsame
  set d_eff : Fin q → Fin 4 → ℚ := fun a => if a ∈ Uᶜ then dB a else d0 a
  have hdisjV : Disjoint V1 V2 := Finset.disjoint_left.2 fun a ha1 ha2 => by
    obtain ⟨_, _, _, hg1⟩ := Finset.mem_filter.1 ha1
    obtain ⟨_, _, _, hg2⟩ := Finset.mem_filter.1 ha2
    exact hg (hg1.symm.trans hg2)
  have hdisj_all : Disjoint (V1 ∪ H1) (V2 ∪ H2) := by
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2 ⟨hdisjV, ?_⟩,
      Finset.disjoint_union_right.2 ⟨?_, hsame⟩⟩
    · exact Finset.disjoint_left.2 fun a ha1 ha2 => mem_not_compl (hitU_subset U _ _ _ _ ha1) (hH2 ha2)
    · exact Finset.disjoint_left.2 fun a ha1 ha2 => mem_not_compl (hitU_subset U _ _ _ _ ha2) (hH1 ha1)
  have hV : ValidTs q (V1 ∪ H1) (V2 ∪ H2) (grp ℓ1.val) d_eff := by
    refine ⟨hdisj_all, ⟨fun a g' => ?_, fun a => ?_⟩, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
    · dsimp only [d_eff]
      by_cases hs : a ∈ Uᶜ
      · rw [if_pos hs]
        by_cases h1 : a ∈ H1
        · rw [hdB1 a h1]; exact (prob4_detDist _).1 g'
        · by_cases h2 : a ∈ H2
          · rw [hdB2 a (Finset.mem_sdiff.2 ⟨h2, h1⟩)]; exact (prob4_detDist _).1 g'
          · have hm : a ∈ Uᶜ \ (H1 ∪ H2) := by simp [hs, h1, h2]
            rw [hmiss a hm]; exact (prob4_missDist g1 g2 ℓ1 ℓ2 (hd.prob4 a)).1 g'
      · rw [if_neg hs]; dsimp only [d0]; rw [dif_pos (not_mem_compl_not hs)]
        by_cases ha1 : a ∈ A1
        · simp_rw [if_pos ha1]; exact (rotLR_avg_prob4 ℓ1 ℓ1 _).1 g'
        · simp_rw [if_neg ha1]; exact (rotLR_avg_prob4 ℓ2 ℓ2 _).1 g'
    · dsimp only [d_eff]
      by_cases hs : a ∈ Uᶜ
      · rw [if_pos hs]
        by_cases h1 : a ∈ H1
        · rw [hdB1 a h1]; exact (prob4_detDist _).2
        · by_cases h2 : a ∈ H2
          · rw [hdB2 a (Finset.mem_sdiff.2 ⟨h2, h1⟩)]; exact (prob4_detDist _).2
          · have hm : a ∈ Uᶜ \ (H1 ∪ H2) := by simp [hs, h1, h2]
            rw [hmiss a hm]; exact (prob4_missDist g1 g2 ℓ1 ℓ2 (hd.prob4 a)).2
      · rw [if_neg hs]; dsimp only [d0]; rw [dif_pos (not_mem_compl_not hs)]
        by_cases ha1 : a ∈ A1
        · simp_rw [if_pos ha1]; exact (rotLR_avg_prob4 ℓ1 ℓ1 _).2
        · simp_rw [if_neg ha1]; exact (rotLR_avg_prob4 ℓ2 ℓ2 _).2
    · dsimp only [d_eff]
      rcases Finset.mem_union.1 ha with haV | haH
      · have hU := hitU_subset U _ _ _ _ haV
        rw [if_neg (mem_not_compl hU)]; dsimp only [d0]; rw [dif_pos hU]
        obtain ⟨_, hmem, hy, hga⟩ := Finset.mem_filter.1 haV
        have ha1 : a ∈ A1 := by
          by_contra hna1
          have : ga_U ⟨a, hmem⟩ = g2 := by simp [ga_U, hna1]
          exact hg (hga.symm.trans this)
        simp_rw [if_pos ha1]
        rw [rotLR_avg_eq_detDist_of_eq ℓ1 ℓ1 _ (Or.inl hy), hy]
      · rw [if_pos (hH1 haH), hdB1 a haH]
    · dsimp only [d_eff]
      rcases Finset.mem_union.1 ha with haV | haH
      · have hU := hitU_subset U _ _ _ _ haV
        rw [if_neg (mem_not_compl hU)]; dsimp only [d0]; rw [dif_pos hU]
        obtain ⟨_, hmem, hy, hga⟩ := Finset.mem_filter.1 haV
        have hna1 : a ∉ A1 := by
          intro ha1
          have : ga_U ⟨a, hmem⟩ = g1 := by simp [ga_U, ha1]
          exact hg (this.symm.trans hga)
        simp_rw [if_neg hna1]
        rw [rotLR_avg_eq_detDist_of_eq ℓ2 ℓ2 _ (Or.inl hy), hy, hmod]
      · have hnh1 : a ∉ H1 := fun h1 => Finset.disjoint_left.1 hsame h1 haH
        rw [if_pos (hH2 haH), hdB2 a (Finset.mem_sdiff.2 ⟨haH, hnh1⟩), hmod]
    · dsimp only [d_eff]
      by_cases hs : a ∈ Uᶜ
      · rw [if_pos hs]
        have hn1 : a ∉ H1 := fun h1 => ha (Finset.mem_union_left _ (Finset.mem_union_right _ h1))
        have hn2 : a ∉ H2 := fun h2 => ha (Finset.mem_union_right _ (Finset.mem_union_right _ h2))
        have hm : a ∈ Uᶜ \ (H1 ∪ H2) := by simp [hs, hn1, hn2]
        rw [hmiss a hm]
        exact missDist_le_quarter_of_mod4_eq g1 g2 ℓ1 ℓ2 (hd.prob4 a) hmod
      · have hU := not_mem_compl_not hs
        rw [if_neg hs]; dsimp only [d0]; rw [dif_pos hU]
        have hn1 : a ∉ V1 := fun h1 => ha (Finset.mem_union_left _ (Finset.mem_union_left _ h1))
        have hn2 : a ∉ V2 := fun h2 => ha (Finset.mem_union_right _ (Finset.mem_union_left _ h2))
        by_cases ha1 : a ∈ A1
        · simp_rw [if_pos ha1]
          have hne1 : (y_U ⟨a, hU⟩).1 ≠ ℓ1 := fun heq => hn1 (Finset.mem_filter.2 ⟨hU, hU, heq, by simp [ga_U, ha1]⟩)
          exact rotLR_avg_le_quarter rfl (y_U ⟨a, hU⟩) hne1 hne1
        · simp_rw [if_neg ha1]
          have hne2 : (y_U ⟨a, hU⟩).1 ≠ ℓ2 := fun heq => hn2 (Finset.mem_filter.2 ⟨hU, hU, heq, by simp [ga_U, ha1]⟩)
          rw [hmod]
          exact rotLR_avg_le_quarter rfl (y_U ⟨a, hU⟩) hne2 hne2
  have hd1 : Disjoint V1 H1 := Finset.disjoint_left.2 fun a ha1 ha2 =>
    mem_not_compl (hitU_subset U _ _ _ _ ha1) (hH1 ha2)
  have hd2 : Disjoint V2 H2 := Finset.disjoint_left.2 fun a ha1 ha2 =>
    mem_not_compl (hitU_subset U _ _ _ _ ha1) (hH2 ha2)
  rw [show grp ℓ2.val = grp ℓ1.val from hmod.symm]
  refine (hNextTs (grp ℓ1.val) (V1 ∪ H1) (V2 ∪ H2) d_eff hV).trans (le_of_eq ?_)
  rw [hgts_cl _ _, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]

private theorem peel_td_to_ts_one_of_out {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ)
    {q r : ℕ} {g1 g2 : Fin 4} (hg : g1 ≠ g2)
    {ℓ1 ℓ2 : Fin 32} (hmod : grp ℓ1.val = grp ℓ2.val)
    (U : Finset (Fin q)) {dist : Fin q → Fin 4 → ℚ} (hd : DistValid dist)
    {K : ℚ} (hK : 0 ≤ K) {gts : ℕ → ℕ → ℚ} (hgts_nn : ∀ x y, 0 ≤ gts x y)
    (hgts_cl : Clamped2 8 gts) (hNextTs : NextLayerVts dig q r K gts)
    (y_U : ↥U → LR C) :
    ((1 / 4 : ℚ) ^ U.card * ∑ k : ↥U → Fin 4,
      ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
        ∑ y_s : ↥Uᶜ → LR C,
          let V1 := hitU U (rotLREquiv ℓ1 ℓ1 k y_U) (fun _ => g1) ℓ1 g1
          let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
          let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
          let d' : Fin q → Fin 4 → ℚ := fun a =>
            if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
            else detDist (grp (rotLREquiv ℓ1 ℓ1 k y_U ⟨a, not_mem_compl_not h⟩).1.val)
          EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (∅ ∪ H2) d') ≤
      (Fintype.card C : ℚ) ^ Uᶜ.card *
        outFold g1 g2 ℓ1 ℓ2 dist Uᶜ (fun a b => K * gts a b)
          (hitU U y_U (fun _ => g1) ℓ1 g1).card 0 := by
  set V1 := hitU U y_U (fun _ => g1) ℓ1 g1
  have hV1k : ∀ k : ↥U → Fin 4, hitU U (rotLREquiv ℓ1 ℓ1 k y_U) (fun _ => g1) ℓ1 g1 = V1 := by
    intro k; ext a; simp [V1, hitU, rotLREquiv, rotLR_eq_left]
  set d0 : Fin q → Fin 4 → ℚ := fun a =>
    if hU : a ∈ U then fun g' => (1 / 4 : ℚ) * ∑ k0 : Fin 4, detDist (grp (rotLR ℓ1 ℓ1 k0 (y_U ⟨a, hU⟩)).1.val) g'
    else detDist 0
  have hswap :
      ((1 / 4 : ℚ) ^ U.card * ∑ k : ↥U → Fin 4,
        ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
          ∑ y_s : ↥Uᶜ → LR C,
            let V1' := hitU U (rotLREquiv ℓ1 ℓ1 k y_U) (fun _ => g1) ℓ1 g1
            let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
            let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
            let d' : Fin q → Fin 4 → ℚ := fun a =>
              if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
              else detDist (grp (rotLREquiv ℓ1 ℓ1 k y_U ⟨a, not_mem_compl_not h⟩).1.val)
            EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1' ∪ H1) (∅ ∪ H2) d') =
      ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
        ∑ y_s : ↥Uᶜ → LR C,
          let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
          let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
          EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (∅ ∪ H2) (fun a =>
            if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val) else d0 a) := by
    rw [Finset.mul_sum]
    have hmul : ∀ k : ↥U → Fin 4,
        (1 / 4 : ℚ) ^ U.card * ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) * ∑ y_s : ↥Uᶜ → LR C,
            (let V1' := hitU U (rotLREquiv ℓ1 ℓ1 k y_U) (fun _ => g1) ℓ1 g1
             let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
             let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
             let d' : Fin q → Fin 4 → ℚ := fun a =>
               if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
               else detDist (grp (rotLREquiv ℓ1 ℓ1 k y_U ⟨a, not_mem_compl_not h⟩).1.val)
             EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1' ∪ H1) (∅ ∪ H2) d') =
          ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) * ((1 / 4 : ℚ) ^ U.card * ∑ y_s : ↥Uᶜ → LR C,
            (let V1' := hitU U (rotLREquiv ℓ1 ℓ1 k y_U) (fun _ => g1) ℓ1 g1
             let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
             let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
             let d' : Fin q → Fin 4 → ℚ := fun a =>
               if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
               else detDist (grp (rotLREquiv ℓ1 ℓ1 k y_U ⟨a, not_mem_compl_not h⟩).1.val)
             EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1' ∪ H1) (∅ ∪ H2) d')) := by
      intro k; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ga_s _; ring
    simp_rw [hmul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ga_s _
    rw [← Finset.mul_sum]
    congr 1
    have hpush : ∀ k : ↥U → Fin 4,
        (1 / 4 : ℚ) ^ U.card * ∑ y_s : ↥Uᶜ → LR C,
          (let V1' := hitU U (rotLREquiv ℓ1 ℓ1 k y_U) (fun _ => g1) ℓ1 g1
           let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
           let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
           let d' : Fin q → Fin 4 → ℚ := fun a =>
             if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
             else detDist (grp (rotLREquiv ℓ1 ℓ1 k y_U ⟨a, not_mem_compl_not h⟩).1.val)
           EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1' ∪ H1) (∅ ∪ H2) d') =
        ∑ y_s : ↥Uᶜ → LR C, (1 / 4 : ℚ) ^ U.card *
          (let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
           let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
           let d' : Fin q → Fin 4 → ℚ := fun a =>
             if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
             else if hU : a ∈ U then detDist (grp (rotLR ℓ1 ℓ1 (k ⟨a, hU⟩) (y_U ⟨a, hU⟩)).1.val)
             else detDist 0
           EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (∅ ∪ H2) d') := by
      intro k; simp_rw [hV1k]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y_s _
      congr 2; funext a
      by_cases hc : a ∈ Uᶜ
      · simp [hc]
      · simp [hc, not_mem_compl_not hc, rotLREquiv]
    simp_rw [hpush]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y_s _
    have havg := @EPV_avg_sub C _ dig q r (grp ℓ1.val) (grp ℓ2.val)
      (V1 ∪ Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1)
      (∅ ∪ Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2)
      U Uᶜ disjoint_compl_right (fun a => detDist (grp (y_s a).1.val)) (fun _ => detDist 0)
      (fun u k0 => grp (rotLR ℓ1 ℓ1 k0 (y_U u)).1.val)
    exact havg
  rw [hswap]
  simpa only [Finset.card_empty] using peelOut_EPV_masked dig g1 g2 (grp ℓ1.val) (grp ℓ2.val)
    ℓ1 ℓ2 U V1 ∅ (hitU_subset U _ _ _ _) (Finset.empty_subset _) hd d0 (fun a b => K * gts a b)
    (fun a b => mul_nonneg hK (hgts_nn a b)) (by
    intro H1 H2 dB hH1 hH2 hsame hdB1 hdB2 hmiss
    rw [if_neg (fun h => hg h.1)] at hsame
    set d_eff : Fin q → Fin 4 → ℚ := fun a => if a ∈ Uᶜ then dB a else d0 a
    have hdisj_all : Disjoint (V1 ∪ H1) (∅ ∪ H2) := by
      refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2 ⟨disjoint_empty_right _, ?_⟩,
        Finset.disjoint_union_right.2 ⟨disjoint_empty_right _, hsame⟩⟩
      exact Finset.disjoint_left.2 fun a ha1 ha2 => mem_not_compl (hitU_subset U _ _ _ _ ha1) (hH2 ha2)
    have hV : ValidTs q (V1 ∪ H1) (∅ ∪ H2) (grp ℓ1.val) d_eff := by
      refine ⟨hdisj_all, ⟨fun a g' => ?_, fun a => ?_⟩, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
      · dsimp only [d_eff]
        by_cases hs : a ∈ Uᶜ
        · rw [if_pos hs]
          by_cases h1 : a ∈ H1
          · rw [hdB1 a h1]; exact (prob4_detDist _).1 g'
          · by_cases h2 : a ∈ H2
            · rw [hdB2 a (Finset.mem_sdiff.2 ⟨h2, h1⟩)]; exact (prob4_detDist _).1 g'
            · have hm : a ∈ Uᶜ \ (H1 ∪ H2) := by simp [hs, h1, h2]
              rw [hmiss a hm]; exact (prob4_missDist g1 g2 ℓ1 ℓ2 (hd.prob4 a)).1 g'
        · rw [if_neg hs]; dsimp only [d0]; rw [dif_pos (not_mem_compl_not hs)]
          exact (rotLR_avg_prob4 ℓ1 ℓ1 _).1 g'
      · dsimp only [d_eff]
        by_cases hs : a ∈ Uᶜ
        · rw [if_pos hs]
          by_cases h1 : a ∈ H1
          · rw [hdB1 a h1]; exact (prob4_detDist _).2
          · by_cases h2 : a ∈ H2
            · rw [hdB2 a (Finset.mem_sdiff.2 ⟨h2, h1⟩)]; exact (prob4_detDist _).2
            · have hm : a ∈ Uᶜ \ (H1 ∪ H2) := by simp [hs, h1, h2]
              rw [hmiss a hm]; exact (prob4_missDist g1 g2 ℓ1 ℓ2 (hd.prob4 a)).2
        · rw [if_neg hs]; dsimp only [d0]; rw [dif_pos (not_mem_compl_not hs)]
          exact (rotLR_avg_prob4 ℓ1 ℓ1 _).2
      · dsimp only [d_eff]
        rcases Finset.mem_union.1 ha with haV | haH
        · have hU := hitU_subset U _ _ _ _ haV
          rw [if_neg (mem_not_compl hU)]; dsimp only [d0]; rw [dif_pos hU]
          obtain ⟨_, _, hy, _⟩ := Finset.mem_filter.1 haV
          rw [rotLR_avg_eq_detDist_of_eq ℓ1 ℓ1 _ (Or.inl hy), hy]
        · rw [if_pos (hH1 haH), hdB1 a haH]
      · simp only [Finset.empty_union] at ha
        have hnh1 : a ∉ H1 := fun h1 => Finset.disjoint_left.1 hsame h1 ha
        dsimp only [d_eff]
        rw [if_pos (hH2 ha), hdB2 a (Finset.mem_sdiff.2 ⟨ha, hnh1⟩), hmod]
      · dsimp only [d_eff]
        by_cases hs : a ∈ Uᶜ
        · rw [if_pos hs]
          have hn1 : a ∉ H1 := fun h1 => ha (Finset.mem_union_left _ (Finset.mem_union_right _ h1))
          have hn2 : a ∉ H2 := fun h2 => ha (Finset.mem_union_right _ (Finset.mem_union_right _ h2))
          have hm : a ∈ Uᶜ \ (H1 ∪ H2) := by simp [hs, hn1, hn2]
          rw [hmiss a hm]
          exact missDist_le_quarter_of_mod4_eq g1 g2 ℓ1 ℓ2 (hd.prob4 a) hmod
        · have hU := not_mem_compl_not hs
          rw [if_neg hs]; dsimp only [d0]; rw [dif_pos hU]
          have hn1 : a ∉ V1 := fun h1 => ha (Finset.mem_union_left _ (Finset.mem_union_left _ h1))
          have hne1 : (y_U ⟨a, hU⟩).1 ≠ ℓ1 := fun heq => hn1 (Finset.mem_filter.2 ⟨hU, hU, heq, rfl⟩)
          exact rotLR_avg_le_quarter rfl (y_U ⟨a, hU⟩) hne1 hne1
    have hd1 : Disjoint V1 H1 := Finset.disjoint_left.2 fun a ha1 ha2 =>
      mem_not_compl (hitU_subset U _ _ _ _ ha1) (hH1 ha2)
    rw [show grp ℓ2.val = grp ℓ1.val from hmod.symm]
    refine (hNextTs (grp ℓ1.val) (V1 ∪ H1) (∅ ∪ H2) d_eff hV).trans (le_of_eq ?_)
    rw [hgts_cl _ _, Finset.card_union_of_disjoint hd1, Finset.empty_union, Finset.card_empty,
      Nat.zero_add])

private theorem peel_td_direct_of_out {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ)
    {q r : ℕ} {g1 g2 : Fin 4} (hg : g1 ≠ g2)
    {ℓ1 ℓ2 : Fin 32} (hmod : grp ℓ1.val ≠ grp ℓ2.val)
    (U : Finset (Fin q)) {dist : Fin q → Fin 4 → ℚ} (hd : DistValid dist)
    {K : ℚ} (hK : 0 ≤ K) {gtd : ℕ → ℕ → ℚ} (hgtd_nn : ∀ x y, 0 ≤ gtd x y)
    (hgtd_cl : Clamped2 8 gtd) (hNextTd : NextLayerVtd dig q r K gtd)
    (ga_U : ↥U → Fin 4) (y_U : ↥U → LR C)
    (hDK : U.card - ((hitU U y_U ga_U ℓ1 g1).card + (hitU U y_U ga_U ℓ2 g2).card) ≤ 12) :
    (∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
      ∑ y_s : ↥Uᶜ → LR C,
        let V1 := hitU U y_U ga_U ℓ1 g1
        let V2 := hitU U y_U ga_U ℓ2 g2
        let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
        let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
        let d' : Fin q → Fin 4 → ℚ := fun a =>
          if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
          else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
        EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d') ≤
      (Fintype.card C : ℚ) ^ Uᶜ.card *
        outFold g1 g2 ℓ1 ℓ2 dist Uᶜ (fun a b => K * gtd a b)
          (hitU U y_U ga_U ℓ1 g1).card (hitU U y_U ga_U ℓ2 g2).card := by
  set V1 := hitU U y_U ga_U ℓ1 g1
  set V2 := hitU U y_U ga_U ℓ2 g2
  set d0 : Fin q → Fin 4 → ℚ := fun a =>
    if hU : a ∈ U then detDist (grp (y_U ⟨a, hU⟩).1.val) else detDist 0
  have hd0_eq :
      (∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
        ∑ y_s : ↥Uᶜ → LR C,
          let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
          let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
          let d' : Fin q → Fin 4 → ℚ := fun a =>
            if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
            else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
          EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d') =
      ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
        ∑ y_s : ↥Uᶜ → LR C,
          let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
          let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
          EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) (fun a =>
            if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val) else d0 a) := by
    apply Finset.sum_congr rfl; intro ga_s _; congr 1
    apply Finset.sum_congr rfl; intro y_s _; dsimp only; congr 1; funext a
    by_cases ha : a ∈ Uᶜ <;> simp [ha, d0, not_mem_compl_not]
  dsimp only; rw [hd0_eq]
  refine peelOut_EPV_masked dig g1 g2 (grp ℓ1.val) (grp ℓ2.val) ℓ1 ℓ2 U V1 V2
    (hitU_subset U _ _ _ _) (hitU_subset U _ _ _ _) hd d0 (fun a b => K * gtd a b)
    (fun a b => mul_nonneg hK (hgtd_nn a b)) ?_
  intro H1 H2 dB hH1 hH2 hsame hdB1 hdB2 hmiss
  rw [if_neg (fun h => hg h.1)] at hsame
  set d_eff : Fin q → Fin 4 → ℚ := fun a => if a ∈ Uᶜ then dB a else d0 a
  have hdisjV : Disjoint V1 V2 := Finset.disjoint_left.2 fun a ha1 ha2 => by
    obtain ⟨_, h1, _, hg1⟩ := Finset.mem_filter.1 ha1
    obtain ⟨_, h2, _, hg2⟩ := Finset.mem_filter.1 ha2
    exact hg (hg1.symm.trans hg2)
  have hdisj_all : Disjoint (V1 ∪ H1) (V2 ∪ H2) := by
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2 ⟨hdisjV, ?_⟩,
      Finset.disjoint_union_right.2 ⟨?_, hsame⟩⟩
    · exact Finset.disjoint_left.2 fun a ha1 ha2 => mem_not_compl (hitU_subset U _ _ _ _ ha1) (hH2 ha2)
    · exact Finset.disjoint_left.2 fun a ha1 ha2 => mem_not_compl (hitU_subset U _ _ _ _ ha2) (hH1 ha1)
  have hV : ValidTd q (V1 ∪ H1) (V2 ∪ H2) (grp ℓ1.val) (grp ℓ2.val) d_eff := by
    refine ⟨hmod, hdisj_all, ⟨fun a g' => ?_, fun a => ?_⟩, fun a ha => ?_, fun a ha => ?_,
        U \ (V1 ∪ V2), ?_, ?_, ?_⟩
    · dsimp only [d_eff]
      by_cases hs : a ∈ Uᶜ
      · rw [if_pos hs]
        by_cases h1 : a ∈ H1
        · rw [hdB1 a h1]; exact (prob4_detDist _).1 g'
        · by_cases h2 : a ∈ H2
          · rw [hdB2 a (Finset.mem_sdiff.2 ⟨h2, h1⟩)]; exact (prob4_detDist _).1 g'
          · have hm : a ∈ Uᶜ \ (H1 ∪ H2) := by simp [hs, h1, h2]
            rw [hmiss a hm]; exact (prob4_missDist g1 g2 ℓ1 ℓ2 (hd.prob4 a)).1 g'
      · rw [if_neg hs]; dsimp only [d0]; rw [dif_pos (not_mem_compl_not hs)]
        exact (prob4_detDist _).1 g'
    · dsimp only [d_eff]
      by_cases hs : a ∈ Uᶜ
      · rw [if_pos hs]
        by_cases h1 : a ∈ H1
        · rw [hdB1 a h1]; exact (prob4_detDist _).2
        · by_cases h2 : a ∈ H2
          · rw [hdB2 a (Finset.mem_sdiff.2 ⟨h2, h1⟩)]; exact (prob4_detDist _).2
          · have hm : a ∈ Uᶜ \ (H1 ∪ H2) := by simp [hs, h1, h2]
            rw [hmiss a hm]; exact (prob4_missDist g1 g2 ℓ1 ℓ2 (hd.prob4 a)).2
      · rw [if_neg hs]; dsimp only [d0]; rw [dif_pos (not_mem_compl_not hs)]
        exact (prob4_detDist _).2
    · dsimp only [d_eff]
      rcases Finset.mem_union.1 ha with haV | haH
      · have hU := hitU_subset U _ _ _ _ haV
        rw [if_neg (mem_not_compl hU)]; dsimp only [d0]; rw [dif_pos hU]
        obtain ⟨_, _, hy, _⟩ := Finset.mem_filter.1 haV
        rw [hy]
      · rw [if_pos (hH1 haH), hdB1 a haH]
    · dsimp only [d_eff]
      rcases Finset.mem_union.1 ha with haV | haH
      · have hU := hitU_subset U _ _ _ _ haV
        rw [if_neg (mem_not_compl hU)]; dsimp only [d0]; rw [dif_pos hU]
        obtain ⟨_, _, hy, _⟩ := Finset.mem_filter.1 haV
        rw [hy]
      · have hnh1 : a ∉ H1 := fun h1 => Finset.disjoint_left.1 hsame h1 haH
        rw [if_pos (hH2 haH), hdB2 a (Finset.mem_sdiff.2 ⟨haH, hnh1⟩)]
    · refine Finset.disjoint_left.2 fun a haD haU => ?_
      rw [Finset.mem_sdiff] at haD
      rcases Finset.mem_union.1 haU with ha1 | ha2
      · rcases Finset.mem_union.1 ha1 with h1 | h1
        · exact haD.2 (Finset.mem_union_left _ h1)
        · exact mem_not_compl haD.1 (hH1 h1)
      · rcases Finset.mem_union.1 ha2 with h2 | h2
        · exact haD.2 (Finset.mem_union_right _ h2)
        · exact mem_not_compl haD.1 (hH2 h2)
    · have hsub : V1 ∪ V2 ⊆ U := Finset.union_subset (hitU_subset U _ _ _ _) (hitU_subset U _ _ _ _)
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_union_of_disjoint hdisjV]
      exact hDK
    · intro a ha
      have hs : a ∈ Uᶜ := by
        rw [Finset.mem_compl]
        intro hU
        apply ha
        by_cases hv : a ∈ V1 ∪ V2
        · rcases Finset.mem_union.1 hv with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h1))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ h2))
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hU, hv⟩)
      have hn1 : a ∉ H1 := fun h1 => ha (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h1)))
      have hn2 : a ∉ H2 := fun h2 => ha (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ h2)))
      have hm : a ∈ Uᶜ \ (H1 ∪ H2) := by simp [hs, hn1, hn2]
      dsimp only [d_eff]
      rw [if_pos hs, hmiss a hm]
      exact missDist_le_8_31_of_mod4_ne g1 g2 ℓ1 ℓ2 (hd.prob4 a) hmod
  have hd1 : Disjoint V1 H1 := Finset.disjoint_left.2 fun a ha1 ha2 =>
    mem_not_compl (hitU_subset U _ _ _ _ ha1) (hH1 ha2)
  have hd2 : Disjoint V2 H2 := Finset.disjoint_left.2 fun a ha1 ha2 =>
    mem_not_compl (hitU_subset U _ _ _ _ ha1) (hH2 ha2)
  refine (hNextTd (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d_eff hV).trans (le_of_eq ?_)
  rw [hgtd_cl _ _, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]

private theorem peel_tdSat_direct_of_out {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ)
    {q r : ℕ} {g1 g2 : Fin 4} (hg : g1 ≠ g2)
    {ℓ1 ℓ2 : Fin 32} (hmod : grp ℓ1.val ≠ grp ℓ2.val)
    (U : Finset (Fin q)) {dist : Fin q → Fin 4 → ℚ} (hd : DistValid dist)
    {K : ℚ} (hK : 0 ≤ K) {gtdSat : ℕ → ℕ → ℚ} (hgtdSat_nn : ∀ x y, 0 ≤ gtdSat x y)
    (hgtdSat_cl : Clamped2 8 gtdSat) (hNextTdSat : NextLayerVtdSat dig q r K gtdSat)
    (ga_U : ↥U → Fin 4) (y_U : ↥U → LR C) :
    (∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
      ∑ y_s : ↥Uᶜ → LR C,
        let V1 := hitU U y_U ga_U ℓ1 g1
        let V2 := hitU U y_U ga_U ℓ2 g2
        let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
        let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
        let d' : Fin q → Fin 4 → ℚ := fun a =>
          if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
          else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
        EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d') ≤
      (Fintype.card C : ℚ) ^ Uᶜ.card *
        outFold g1 g2 ℓ1 ℓ2 dist Uᶜ (fun a b => K * gtdSat a b)
          (hitU U y_U ga_U ℓ1 g1).card (hitU U y_U ga_U ℓ2 g2).card := by
  set V1 := hitU U y_U ga_U ℓ1 g1
  set V2 := hitU U y_U ga_U ℓ2 g2
  set d0 : Fin q → Fin 4 → ℚ := fun a =>
    if hU : a ∈ U then detDist (grp (y_U ⟨a, hU⟩).1.val) else detDist 0
  have hd0_eq :
      (∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
        ∑ y_s : ↥Uᶜ → LR C,
          let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
          let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
          let d' : Fin q → Fin 4 → ℚ := fun a =>
            if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
            else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
          EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d') =
      ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
        ∑ y_s : ↥Uᶜ → LR C,
          let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
          let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
          EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) (fun a =>
            if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val) else d0 a) := by
    apply Finset.sum_congr rfl; intro ga_s _; congr 1
    apply Finset.sum_congr rfl; intro y_s _; dsimp only; congr 1; funext a
    by_cases ha : a ∈ Uᶜ <;> simp [ha, d0, not_mem_compl_not]
  dsimp only; rw [hd0_eq]
  refine peelOut_EPV_masked dig g1 g2 (grp ℓ1.val) (grp ℓ2.val) ℓ1 ℓ2 U V1 V2
    (hitU_subset U _ _ _ _) (hitU_subset U _ _ _ _) hd d0 (fun a b => K * gtdSat a b)
    (fun a b => mul_nonneg hK (hgtdSat_nn a b)) ?_
  intro H1 H2 dB hH1 hH2 hsame hdB1 hdB2 hmiss
  rw [if_neg (fun h => hg h.1)] at hsame
  set d_eff : Fin q → Fin 4 → ℚ := fun a => if a ∈ Uᶜ then dB a else d0 a
  have hdisjV : Disjoint V1 V2 := Finset.disjoint_left.2 fun a ha1 ha2 => by
    obtain ⟨_, _, _, hg1⟩ := Finset.mem_filter.1 ha1
    obtain ⟨_, _, _, hg2⟩ := Finset.mem_filter.1 ha2
    exact hg (hg1.symm.trans hg2)
  have hdisj_all : Disjoint (V1 ∪ H1) (V2 ∪ H2) := by
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2 ⟨hdisjV, ?_⟩,
      Finset.disjoint_union_right.2 ⟨?_, hsame⟩⟩
    · exact Finset.disjoint_left.2 fun a ha1 ha2 => mem_not_compl (hitU_subset U _ _ _ _ ha1) (hH2 ha2)
    · exact Finset.disjoint_left.2 fun a ha1 ha2 => mem_not_compl (hitU_subset U _ _ _ _ ha2) (hH1 ha1)
  have hV : ValidTdSat q (V1 ∪ H1) (V2 ∪ H2) (grp ℓ1.val) (grp ℓ2.val) d_eff := by
    refine ⟨hmod, hdisj_all, ⟨fun a g' => ?_, fun a => ?_⟩, fun a ha => ?_, fun a ha => ?_⟩
    · dsimp only [d_eff]
      by_cases hs : a ∈ Uᶜ
      · rw [if_pos hs]
        by_cases h1 : a ∈ H1
        · rw [hdB1 a h1]; exact (prob4_detDist _).1 g'
        · by_cases h2 : a ∈ H2
          · rw [hdB2 a (Finset.mem_sdiff.2 ⟨h2, h1⟩)]; exact (prob4_detDist _).1 g'
          · have hm : a ∈ Uᶜ \ (H1 ∪ H2) := by simp [hs, h1, h2]
            rw [hmiss a hm]; exact (prob4_missDist g1 g2 ℓ1 ℓ2 (hd.prob4 a)).1 g'
      · rw [if_neg hs]; dsimp only [d0]; rw [dif_pos (not_mem_compl_not hs)]
        exact (prob4_detDist _).1 g'
    · dsimp only [d_eff]
      by_cases hs : a ∈ Uᶜ
      · rw [if_pos hs]
        by_cases h1 : a ∈ H1
        · rw [hdB1 a h1]; exact (prob4_detDist _).2
        · by_cases h2 : a ∈ H2
          · rw [hdB2 a (Finset.mem_sdiff.2 ⟨h2, h1⟩)]; exact (prob4_detDist _).2
          · have hm : a ∈ Uᶜ \ (H1 ∪ H2) := by simp [hs, h1, h2]
            rw [hmiss a hm]; exact (prob4_missDist g1 g2 ℓ1 ℓ2 (hd.prob4 a)).2
      · rw [if_neg hs]; dsimp only [d0]; rw [dif_pos (not_mem_compl_not hs)]
        exact (prob4_detDist _).2
    · dsimp only [d_eff]
      rcases Finset.mem_union.1 ha with haV | haH
      · have hU := hitU_subset U _ _ _ _ haV
        rw [if_neg (mem_not_compl hU)]; dsimp only [d0]; rw [dif_pos hU]
        obtain ⟨_, _, hy, _⟩ := Finset.mem_filter.1 haV
        rw [hy]
      · rw [if_pos (hH1 haH), hdB1 a haH]
    · dsimp only [d_eff]
      rcases Finset.mem_union.1 ha with haV | haH
      · have hU := hitU_subset U _ _ _ _ haV
        rw [if_neg (mem_not_compl hU)]; dsimp only [d0]; rw [dif_pos hU]
        obtain ⟨_, _, hy, _⟩ := Finset.mem_filter.1 haV
        rw [hy]
      · have hnh1 : a ∉ H1 := fun h1 => Finset.disjoint_left.1 hsame h1 haH
        rw [if_pos (hH2 haH), hdB2 a (Finset.mem_sdiff.2 ⟨haH, hnh1⟩)]
  have hd1 : Disjoint V1 H1 := Finset.disjoint_left.2 fun a ha1 ha2 =>
    mem_not_compl (hitU_subset U _ _ _ _ ha1) (hH1 ha2)
  have hd2 : Disjoint V2 H2 := Finset.disjoint_left.2 fun a ha1 ha2 =>
    mem_not_compl (hitU_subset U _ _ _ _ ha1) (hH2 ha2)
  refine (hNextTdSat (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d_eff hV).trans (le_of_eq ?_)
  rw [hgtdSat_cl _ _, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]

private theorem hitL_pos_of_covAll_sub {C : Type} (dig : C → Fin 6 → ℕ)
    {ι : Type*} [Fintype ι] (ℓ : Fin 32) (c : C) (p : ι → LR C)
    (hcov : covAll dig (ℓ, c) p) : 1 ≤ hitL p ℓ := by
  obtain ⟨a, ha⟩ := hcov ⟨5, by omega⟩
  have h5 : (p a).1 = ℓ := by
    unfold req reqV at ha
    simp only [Nat.lt_irrefl, ↓reduceDIte] at ha
    exact ha.1
  have hpos : (if (p a).1 = ℓ then 1 else 0) ≤ hitL p ℓ := by
    unfold hitL
    exact Finset.single_le_sum (f := fun x : ι => if (p x).1 = ℓ then 1 else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  rw [if_pos h5] at hpos
  exact hpos

private theorem card_compl_fin {q : ℕ} (U : Finset (Fin q)) : Uᶜ.card = q - U.card := by
  rw [Finset.card_compl, Fintype.card_fin]

private theorem epv_eq_zero_of_isEmpty_C {C : Type} [Fintype C] [IsEmpty C]
    (dig : C → Fin 6 → ℕ) (q r : ℕ) (g1 g2 : Fin 4) (A1 A2 : Finset (Fin q))
    (dist : Fin q → Fin 4 → ℚ) :
    EPV dig q (r + 1) g1 g2 A1 A2 dist = 0 := by
  unfold EPV
  apply Finset.sum_eq_zero; intro ga _
  have h0 : ∀ ga', PV dig q (r + 1) g1 g2 A1 A2 ga' = 0 := fun ga' => by
    simp only [PV]
    apply Finset.sum_eq_zero; intro ℓc1 _
    exact IsEmpty.elim inferInstance ℓc1.2
  rw [h0 ga]; simp

private theorem op1_iter_nonneg (w : ℚ) (hw : 0 ≤ w) {g : ℕ → ℚ} (hg : ∀ c, 0 ≤ g c) (m c : ℕ) :
    0 ≤ (op1 w)^[m] g c := opA_iter_nonneg hw (by norm_num) hg m c

private theorem op2_iter_nonneg (w : ℚ) (hw : 0 ≤ w) {M : ℕ → ℕ → ℚ} (hM : ∀ x y, 0 ≤ M x y)
    (m x y : ℕ) : 0 ≤ (op2 w)^[m] M x y := opB_iter_nonneg hw (by norm_num) (by norm_num) hM m x y

theorem fSame_nonneg (m n : ℕ) {gs : ℕ → ℚ} {gts gtd : ℕ → ℕ → ℚ}
    (hgs : ∀ x, 0 ≤ gs x) (hgts : ∀ x y, 0 ≤ gts x y) (hgtd : ∀ x y, 0 ≤ gtd x y) :
    0 ≤ fSame m n gs gts gtd := by
  unfold fSame
  refine add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (kS2_4_nonneg _ _) (op1_iter_nonneg _ (by norm_num) hgs _ _))
    (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun r _ => add_nonneg
      (mul_nonneg (kSJts_nonneg _ _ _) (op2_iter_nonneg _ (by norm_num) hgts _ _ _))
      (mul_nonneg (kSJtd_nonneg _ _ _) (op2_iter_nonneg _ (by norm_num) hgtd _ _ _)))

theorem fTwoTs_nonneg (m n1 n2 : ℕ) {gs : ℕ → ℚ} {gts gtd : ℕ → ℕ → ℚ}
    (hgs : ∀ x, 0 ≤ gs x) (hgts : ∀ x y, 0 ≤ gts x y) (hgtd : ∀ x y, 0 ≤ gtd x y) :
    0 ≤ fTwoTs m n1 n2 gs gts gtd := by
  unfold fTwoTs
  refine add_nonneg (Finset.sum_nonneg fun t _ => mul_nonneg (kM_nonneg _ _ _) (op1_iter_nonneg _ (by norm_num) hgs _ _))
    (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun r _ => add_nonneg
      (mul_nonneg (kXts_nonneg _ _ _ _) (op2_iter_nonneg _ (by norm_num) hgts _ _ _))
      (mul_nonneg (kXtd_nonneg _ _ _ _) (op2_iter_nonneg _ (by norm_num) hgtd _ _ _)))

theorem fTwoTd_nonneg (m n1 n2 : ℕ) {gts gtd : ℕ → ℕ → ℚ}
    (hgts : ∀ x y, 0 ≤ gts x y) (hgtd : ∀ x y, 0 ≤ gtd x y) :
    0 ≤ fTwoTd m n1 n2 gts gtd := by
  unfold fTwoTd
  refine Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun r _ =>
    mul_nonneg (kP11_nonneg _ _ _ _) (op2_iter_nonneg 30 (by norm_num)
      (op2_iter_nonneg 122 (by norm_num) (fun x y => by have := hgts x y; have := hgtd x y; positivity)
        (m - min m 12)) _ _ _)

theorem fTwoTdSat_nonneg (m n1 n2 : ℕ) {gts gtd : ℕ → ℕ → ℚ}
    (hgts : ∀ x y, 0 ≤ gts x y) (hgtd : ∀ x y, 0 ≤ gtd x y) :
    0 ≤ fTwoTdSat m n1 n2 gts gtd := by
  unfold fTwoTdSat
  refine Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun r _ =>
    mul_nonneg (kP11_nonneg _ _ _ _) (op2_iter_nonneg 30 (by norm_num)
      (fun x y => by have := hgts x y; have := hgtd x y; positivity) _ _ _)

theorem fOneATs_nonneg (m n : ℕ) {gs : ℕ → ℚ} {gts gtdSat : ℕ → ℕ → ℚ}
    (hgs : ∀ x, 0 ≤ gs x) (hgts : ∀ x y, 0 ≤ gts x y) (hgtd : ∀ x y, 0 ≤ gtdSat x y) :
    0 ≤ fOneATs m n gs gts gtdSat := by
  unfold fOneATs
  refine add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (kS1a_1_nonneg _ _) (op1_iter_nonneg _ (by norm_num) hgs _ _))
    (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun r _ => add_nonneg
      (mul_nonneg (kXAs_nonneg _ _ _) (op2_iter_nonneg _ (by norm_num) hgts _ _ _))
      (mul_nonneg (kXAd_nonneg _ _ _) (op2_iter_nonneg _ (by norm_num) hgtd _ _ _)))

theorem fOneATd_nonneg (m n : ℕ) {gts gtdSat : ℕ → ℕ → ℚ}
    (hgts : ∀ x y, 0 ≤ gts x y) (hgtd : ∀ x y, 0 ≤ gtdSat x y) :
    0 ≤ fOneATd m n gts gtdSat := by
  unfold fOneATd
  refine Finset.sum_nonneg fun p _ => mul_nonneg (kS1_1_nonneg _ _) (by
    have h1 := op2_iter_nonneg 30 (by norm_num) hgts m p 0
    have h2 := op2_iter_nonneg 30 (by norm_num) hgtd m p 0
    positivity)

theorem fSatSame_nonneg (m : ℕ) {gs : ℕ → ℚ} {gts gtdSat : ℕ → ℕ → ℚ}
    (hgs : ∀ x, 0 ≤ gs x) (hgts : ∀ x y, 0 ≤ gts x y) (hgtd : ∀ x y, 0 ≤ gtdSat x y) :
    0 ≤ fSatSame m gs gts gtdSat := by
  unfold fSatSame
  have h1 := op1_iter_nonneg 31 (by norm_num) hgs m 0
  have h2 := op2_iter_nonneg 30 (by norm_num) hgts m 0 0
  have h3 := op2_iter_nonneg 30 (by norm_num) hgtd m 0 0
  positivity

theorem fSatDiff_nonneg (m : ℕ) {gts gtdSat : ℕ → ℕ → ℚ}
    (hgts : ∀ x y, 0 ≤ gts x y) (hgtd : ∀ x y, 0 ≤ gtdSat x y) :
    0 ≤ fSatDiff m gts gtdSat := by
  unfold fSatDiff
  have h1 := op2_iter_nonneg 30 (by norm_num) hgts m 0 0
  have h2 := op2_iter_nonneg 30 (by norm_num) hgtd m 0 0
  positivity

theorem fTop_nonneg (q : ℕ) {gs : ℕ → ℚ} {gts gtd : ℕ → ℕ → ℚ}
    (hgs : ∀ x, 0 ≤ gs x) (hgts : ∀ x y, 0 ≤ gts x y) (hgtd : ∀ x y, 0 ≤ gtd x y) :
    0 ≤ fTop q gs gts gtd := by
  unfold fTop
  have h1 := op1_iter_nonneg 15 (by norm_num) hgs q 0
  have h2 := op2_iter_nonneg 14 (by norm_num) hgts q 0 0
  have h3 := op2_iter_nonneg 14 (by norm_num) hgtd q 0 0
  positivity

theorem fTwoTs_symm_of_lt {m n1 n2 : ℕ} (hlt : n2 < n1) {gs : ℕ → ℚ} {gts gtd : ℕ → ℕ → ℚ}
    (hgts_s : Symm2 gts) (hgtd_s : Symm2 gtd) :
    fTwoTs m n2 n1 gs gts gtd = fTwoTs m n1 n2 gs gts gtd := by
  unfold fTwoTs
  have h12 : ¬(n1 ≤ n2) := Nat.not_le.mpr hlt
  have h21 : n2 ≤ n1 := hlt.le
  congr 1
  · apply Finset.sum_congr rfl; intro t _
    simp [kM, h12, h21]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro r _
    have hts : kXts n2 n1 r p = kXts n1 n2 p r := by simp [kXts, h12, h21]
    have htd : kXtd n2 n1 r p = kXtd n1 n2 p r := by simp [kXtd, h12, h21]
    have ho1 : (op2 126)^[m] gts r p = (op2 126)^[m] gts p r :=
      opB_iter_symm2 (a := 126) (b := 1) hgts_s m r p
    have ho2 : (op2 126)^[m] gtd r p = (op2 126)^[m] gtd p r :=
      opB_iter_symm2 (a := 126) (b := 1) hgtd_s m r p
    rw [hts, htd, ho1, ho2]

theorem fTwoTd_symm_of_lt {m n1 n2 : ℕ} (hlt : n2 < n1) {gts gtd : ℕ → ℕ → ℚ}
    (hgts_s : Symm2 gts) (hgtd_s : Symm2 gtd) :
    fTwoTd m n2 n1 gts gtd = fTwoTd m n1 n2 gts gtd := by
  unfold fTwoTd
  have h12 : ¬(n1 ≤ n2) := Nat.not_le.mpr hlt
  have h21 : n2 ≤ n1 := hlt.le
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p _
  apply Finset.sum_congr rfl; intro r _
  have hp : kP11 n2 n1 r p = kP11 n1 n2 p r := by simp [kP11, h12, h21]
  have hsum : Symm2 (fun x y => gts x y + 3 * gtd x y) := fun x y => by
    dsimp only; rw [hgts_s x y, hgtd_s x y]
  have ho : (op2 30)^[min m 12] ((op2 122)^[m - min m 12] (fun x y => gts x y + 3 * gtd x y)) r p =
      (op2 30)^[min m 12] ((op2 122)^[m - min m 12] (fun x y => gts x y + 3 * gtd x y)) p r :=
    opB_iter_symm2 (a := 30) (b := 1)
      (opB_iter_symm2 (a := 122) (b := 1) hsum (m - min m 12)) (min m 12) r p
  rw [hp, ho]

theorem fTwoTdSat_symm_of_lt {m n1 n2 : ℕ} (hlt : n2 < n1) {gts gtd : ℕ → ℕ → ℚ}
    (hgts_s : Symm2 gts) (hgtd_s : Symm2 gtd) :
    fTwoTdSat m n2 n1 gts gtd = fTwoTdSat m n1 n2 gts gtd := by
  unfold fTwoTdSat
  have h12 : ¬(n1 ≤ n2) := Nat.not_le.mpr hlt
  have h21 : n2 ≤ n1 := hlt.le
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p _
  apply Finset.sum_congr rfl; intro r _
  have hp : kP11 n2 n1 r p = kP11 n1 n2 p r := by simp [kP11, h12, h21]
  have hsum : Symm2 (fun x y => gts x y + 3 * gtd x y) := fun x y => by
    dsimp only; rw [hgts_s x y, hgtd_s x y]
  have ho : (op2 30)^[m] (fun x y => gts x y + 3 * gtd x y) r p =
      (op2 30)^[m] (fun x y => gts x y + 3 * gtd x y) p r :=
    opB_iter_symm2 (a := 30) (b := 1) hsum m r p
  rw [hp, ho]

private theorem split_locf_td_sum {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    {q : ℕ} {A1 A2 : Finset (Fin q)} (hd : Disjoint A1 A2)
    (Φ : Fin 32 → Fin 32 → ℕ → ℕ → ℚ) :
    (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥(A1 ∪ A2) → LR C,
      if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ∧
         covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩)
      then Φ ℓ1 ℓ2 (hitL (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ℓ1)
         (hitL (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) ℓ2) else 0) =
    ∑ p ∈ Ico 1 (A1.card + 1), ∑ r ∈ Ico 1 (A2.card + 1),
      ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
        (locf dig A1.card ℓ1 p : ℚ) * (locf dig A2.card ℓ2 r : ℚ) * Φ ℓ1 ℓ2 p r := by
  have heach : ∀ ℓ1 ℓ2 : Fin 32,
      (∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥(A1 ∪ A2) → LR C,
        if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ∧
           covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩)
        then Φ ℓ1 ℓ2 (hitL (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ℓ1)
           (hitL (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) ℓ2) else 0) =
      ∑ p ∈ Ico 1 (A1.card + 1), ∑ r ∈ Ico 1 (A2.card + 1),
        (locf dig A1.card ℓ1 p : ℚ) * (locf dig A2.card ℓ2 r : ℚ) * Φ ℓ1 ℓ2 p r := by
    intro ℓ1 ℓ2
    have hsplit_y : ∀ e1 e2 : C,
        (∑ y_U : ↥(A1 ∪ A2) → LR C,
          if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ∧
             covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩)
          then Φ ℓ1 ℓ2 (hitL (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ℓ1)
             (hitL (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) ℓ2) else 0) =
        ∑ y1 : ↥A1 → LR C, ∑ y2 : ↥A2 → LR C,
          if covAll dig (ℓ1, e1) y1 ∧ covAll dig (ℓ2, e2) y2
          then Φ ℓ1 ℓ2 (hitL y1 ℓ1) (hitL y2 ℓ2) else 0 := by
      intro e1 e2
      rw [← Equiv.sum_comp (splitSub hd (LR C)).symm, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro y1 _
      apply Finset.sum_congr rfl; intro y2 _
      have hL1 : (fun a : A1 => (splitSub hd (LR C)).symm (y1, y2) ⟨a.1, subset_union_left a.2⟩) = y1 :=
        funext fun a => by simp [splitSub, a.2]
      have hL2 : (fun a : A2 => (splitSub hd (LR C)).symm (y1, y2) ⟨a.1, subset_union_right a.2⟩) = y2 :=
        funext fun a => by
          have hna1 : a.1 ∉ A1 := fun ha1 => Finset.disjoint_left.1 hd ha1 a.2
          simp [splitSub, hna1]
      rw [hL1, hL2]
    simp_rw [hsplit_y]
    have hcomm :
        (∑ e1 : C, ∑ e2 : C, ∑ y1 : ↥A1 → LR C, ∑ y2 : ↥A2 → LR C,
          if covAll dig (ℓ1, e1) y1 ∧ covAll dig (ℓ2, e2) y2
          then Φ ℓ1 ℓ2 (hitL y1 ℓ1) (hitL y2 ℓ2) else 0) =
        ∑ y1 : C × (↥A1 → LR C),
          if covAll dig (ℓ1, y1.1) y1.2 then
            ∑ y2 : C × (↥A2 → LR C),
              if covAll dig (ℓ2, y2.1) y2.2 then Φ ℓ1 ℓ2 (hitL y1.2 ℓ1) (hitL y2.2 ℓ2) else 0
          else 0 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro e1 _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y1 _
      rw [Fintype.sum_prod_type]
      by_cases hc1 : covAll dig (ℓ1, e1) y1
      · simp only [hc1, true_and, ↓reduceIte]
      · simp only [hc1, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [hcomm]
    have h2 : ∀ y1 : C × (↥A1 → LR C),
        (∑ y2 : C × (↥A2 → LR C),
          if covAll dig (ℓ2, y2.1) y2.2 then Φ ℓ1 ℓ2 (hitL y1.2 ℓ1) (hitL y2.2 ℓ2) else 0) =
        ∑ r ∈ range (A2.card + 1), Φ ℓ1 ℓ2 (hitL y1.2 ℓ1) r * (locf dig A2.card ℓ2 r : ℚ) :=
      fun y1 => locf_sum dig A2.card (Fintype.card_coe A2) ℓ2 (fun r => Φ ℓ1 ℓ2 (hitL y1.2 ℓ1) r)
    have h1 :
        (∑ y1 : C × (↥A1 → LR C), if covAll dig (ℓ1, y1.1) y1.2 then
          ∑ y2 : C × (↥A2 → LR C), if covAll dig (ℓ2, y2.1) y2.2 then Φ ℓ1 ℓ2 (hitL y1.2 ℓ1) (hitL y2.2 ℓ2) else 0
        else 0) =
        ∑ y1 : C × (↥A1 → LR C), if covAll dig (ℓ1, y1.1) y1.2 then
          ∑ r ∈ range (A2.card + 1), Φ ℓ1 ℓ2 (hitL y1.2 ℓ1) r * (locf dig A2.card ℓ2 r : ℚ) else 0 := by
      apply Finset.sum_congr rfl; intro y1 _; split_ifs <;> simp [h2]
    rw [h1, locf_sum dig A1.card (Fintype.card_coe A1) ℓ1
      (fun p => ∑ r ∈ range (A2.card + 1), Φ ℓ1 ℓ2 p r * (locf dig A2.card ℓ2 r : ℚ))]
    have hprod :
        (∑ p ∈ range (A1.card + 1),
          (∑ r ∈ range (A2.card + 1), Φ ℓ1 ℓ2 p r * (locf dig A2.card ℓ2 r : ℚ)) *
            (locf dig A1.card ℓ1 p : ℚ)) =
        ∑ p ∈ range (A1.card + 1), ∑ r ∈ range (A2.card + 1),
          (locf dig A1.card ℓ1 p : ℚ) * (locf dig A2.card ℓ2 r : ℚ) * Φ ℓ1 ℓ2 p r := by
      apply Finset.sum_congr rfl; intro p _
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro r _; ring
    rw [hprod]
    exact split_range_Ico_sum A1.card A2.card
      (fun p r => (locf dig A1.card ℓ1 p : ℚ) * (locf dig A2.card ℓ2 r : ℚ) * Φ ℓ1 ℓ2 p r)
      (fun r => by rw [locf_zero]; simp) (fun p => by rw [locf_zero]; simp)
  simp_rw [heach]
  have hpull1 : ∀ ℓ1 : Fin 32,
      (∑ ℓ2 : Fin 32, ∑ p ∈ Ico 1 (A1.card + 1), ∑ r ∈ Ico 1 (A2.card + 1),
        (locf dig A1.card ℓ1 p : ℚ) * (locf dig A2.card ℓ2 r : ℚ) * Φ ℓ1 ℓ2 p r) =
      ∑ p ∈ Ico 1 (A1.card + 1), ∑ r ∈ Ico 1 (A2.card + 1), ∑ ℓ2 : Fin 32,
        (locf dig A1.card ℓ1 p : ℚ) * (locf dig A2.card ℓ2 r : ℚ) * Φ ℓ1 ℓ2 p r :=
    fun ℓ1 => sum_pull2 Finset.univ (Ico 1 (A1.card + 1)) (Ico 1 (A2.card + 1)) _
  simp_rw [hpull1]
  exact sum_pull2 (Finset.univ : Finset (Fin 32)) (Ico 1 (A1.card + 1)) (Ico 1 (A2.card + 1)) _

private theorem split_locf_oneA_sum {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    {q : ℕ} (A1 : Finset (Fin q)) (ℓ1 ℓ2 : Fin 32) (Φ : ℕ → ℕ → ℚ) :
    (∑ e1 : C, ∑ _e2 : C, ∑ y_A : ↥A1 → LR C,
      if covAll dig (ℓ1, e1) y_A then Φ (hitL y_A ℓ1) (hitL y_A ℓ2) else 0) =
    (Fintype.card C : ℚ) *
      ∑ p ∈ Ico 1 (A1.card + 1), ∑ r ∈ range (A1.card + 1),
        (locF dig A1.card ℓ1 ℓ2 p r : ℚ) * Φ p r := by
  have he2 :
      (∑ e1 : C, ∑ _e2 : C, ∑ y_A : ↥A1 → LR C,
        if covAll dig (ℓ1, e1) y_A then Φ (hitL y_A ℓ1) (hitL y_A ℓ2) else 0) =
      (Fintype.card C : ℚ) * ∑ y : C × (↥A1 → LR C),
        if covAll dig (ℓ1, y.1) y.2 then Φ (hitL y.2 ℓ1) (hitL y.2 ℓ2) else 0 := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro e1 _
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [he2, locF_sum dig A1.card (Fintype.card_coe A1) ℓ1 ℓ2 Φ]
  congr 1
  rw [split_range_Ico A1.card _ (by
    simp only [locF_zero_left, Nat.cast_zero, mul_zero, Finset.sum_const_zero])]
  apply Finset.sum_congr rfl; intro p _
  apply Finset.sum_congr rfl; intro r _
  ring

private theorem split_locf_oneA_single {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    {q : ℕ} (A1 : Finset (Fin q)) (ℓ1 : Fin 32) (Φ : ℕ → ℚ) :
    (∑ e1 : C, ∑ _e2 : C, ∑ y_A : ↥A1 → LR C,
      if covAll dig (ℓ1, e1) y_A then Φ (hitL y_A ℓ1) else 0) =
    (Fintype.card C : ℚ) *
      ∑ p ∈ Ico 1 (A1.card + 1), (locf dig A1.card ℓ1 p : ℚ) * Φ p := by
  have he2 :
      (∑ e1 : C, ∑ _e2 : C, ∑ y_A : ↥A1 → LR C,
        if covAll dig (ℓ1, e1) y_A then Φ (hitL y_A ℓ1) else 0) =
      (Fintype.card C : ℚ) * ∑ y : C × (↥A1 → LR C),
        if covAll dig (ℓ1, y.1) y.2 then Φ (hitL y.2 ℓ1) else 0 := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro e1 _
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [he2, locf_sum dig A1.card (Fintype.card_coe A1) ℓ1 Φ]
  congr 1
  rw [split_range_Ico A1.card _ (by simp [locf_zero])]
  apply Finset.sum_congr rfl; intro p _
  ring

private theorem alg_128_single {q n : ℕ} (hnq : n ≤ q) {c sB : ℚ} (hc : 0 < c) (hsB : 0 < sB) :
    c ^ (q - n) * (1 / 4 : ℚ) ^ (q - n) * (8 * c ^ (n + 2) / sB) =
      (32 * c) ^ (q + 2) / (128 * 32 ^ n * sB * 128 ^ (q - n)) := by
  have h128 : (128 : ℚ) ^ (q - n) = (4 : ℚ) ^ (q - n) * (32 : ℚ) ^ (q - n) := by
    rw [← mul_pow]; norm_num
  have hq : 32 ^ (q + 2) = (32 : ℚ) ^ 2 * 32 ^ n * 32 ^ (q - n) := by
    rw [← pow_add, ← pow_add, show 2 + n + (q - n) = q + 2 by omega]
  have hc_pow : c ^ (q + 2) = c ^ (n + 2) * c ^ (q - n) := by
    rw [← pow_add, show n + 2 + (q - n) = q + 2 by omega]
  rw [mul_pow, hc_pow, hq, h128, one_div, inv_pow]
  field_simp
  ring

private theorem alg_128_pair {q n1 n2 : ℕ} (hnq : n1 + n2 ≤ q) {c sB : ℚ} (hc : 0 < c) (hsB : 0 < sB) :
    c ^ (q - (n1 + n2)) * (1 / 4 : ℚ) ^ (q - (n1 + n2)) * (8 * c ^ (n1 + n2 + 2) / sB ^ 2) =
      (32 * c) ^ (q + 2) / (128 * 32 ^ (n1 + n2) * sB ^ 2 * 128 ^ (q - (n1 + n2))) := by
  have h128 : (128 : ℚ) ^ (q - (n1 + n2)) = (4 : ℚ) ^ (q - (n1 + n2)) * (32 : ℚ) ^ (q - (n1 + n2)) := by
    rw [← mul_pow]; norm_num
  have hq : 32 ^ (q + 2) = (32 : ℚ) ^ 2 * 32 ^ (n1 + n2) * 32 ^ (q - (n1 + n2)) := by
    rw [← pow_add, ← pow_add, show 2 + (n1 + n2) + (q - (n1 + n2)) = q + 2 by omega]
  have hc_pow : c ^ (q + 2) = c ^ (n1 + n2 + 2) * c ^ (q - (n1 + n2)) := by
    rw [← pow_add, show n1 + n2 + 2 + (q - (n1 + n2)) = q + 2 by omega]
  rw [mul_pow, hc_pow, hq, h128, one_div, inv_pow]
  field_simp
  ring

private theorem alg_twoTd {q n1 n2 m : ℕ} (hrem : n1 + n2 + m = q) {c sB ratio : ℚ}
    (hc : 0 < c) (hsB : 0 < sB) :
    (1 / 4 : ℚ) * (32 * c ^ (n1 + 1) / sB) * (32 * c ^ (n2 + 1) / sB) * c ^ m * ratio =
      (32 * c) ^ (q + 2) / (4 * 32 ^ (n1 + n2) * sB ^ 2 * 32 ^ m) * ratio := by
  have hq : 32 ^ (q + 2) = (32 : ℚ) ^ 2 * 32 ^ (n1 + n2) * 32 ^ m := by
    rw [← pow_add, ← pow_add, show 2 + (n1 + n2) + m = q + 2 by omega]
  have hc_pow : c ^ (q + 2) = c ^ (n1 + 1) * c ^ (n2 + 1) * c ^ m := by
    rw [← pow_add, ← pow_add, show n1 + 1 + (n2 + 1) + m = q + 2 by omega]
  rw [mul_pow, hc_pow, hq]
  field_simp

private theorem alg_oneATs {q n : ℕ} (hnq : n ≤ q) {c sB : ℚ} (hc : 0 < c) (hsB : 0 < sB) :
    c ^ (q - n) * c * (8 * c ^ (n + 1) / sB) =
      (32 * c) ^ (q + 2) / (128 * 32 ^ n * sB * 32 ^ (q - n)) := by
  have hq : 32 ^ (q + 2) = (32 : ℚ) ^ 2 * 32 ^ n * 32 ^ (q - n) := by
    rw [← pow_add, ← pow_add, show 2 + n + (q - n) = q + 2 by omega]
  have hc_pow : c ^ (q + 2) = c ^ (n + 1) * c * c ^ (q - n) := by
    rw [show c ^ (n + 1) * c = c ^ (n + 2) by rw [← pow_succ], ← pow_add,
      show n + 2 + (q - n) = q + 2 by omega]
  rw [mul_pow, hc_pow, hq]
  field_simp
  ring

private theorem alg_oneATd {q n : ℕ} (hnq : n ≤ q) {c sB : ℚ} (hc : 0 < c) (hsB : 0 < sB) :
    c ^ (q - n) * c * (32 * c ^ (n + 1) / sB) * 8 =
      (32 * c) ^ (q + 2) / (4 * 32 ^ n * sB * 32 ^ (q - n)) := by
  have hq : 32 ^ (q + 2) = (32 : ℚ) ^ 2 * 32 ^ n * 32 ^ (q - n) := by
    rw [← pow_add, ← pow_add, show 2 + n + (q - n) = q + 2 by omega]
  have hc_pow : c ^ (q + 2) = c ^ (n + 1) * c * c ^ (q - n) := by
    rw [show c ^ (n + 1) * c = c ^ (n + 2) by rw [← pow_succ], ← pow_add,
      show n + 2 + (q - n) = q + 2 by omega]
  rw [mul_pow, hc_pow, hq]
  field_simp
  ring

private theorem alg_satSame (q : ℕ) {c : ℚ} (hc : 0 < c) :
    (32 : ℚ) * c * c * c ^ q = (32 * c) ^ (q + 2) / (32 * 32 ^ q) := by
  rw [mul_pow, show (32 : ℚ) ^ (q + 2) = 32 * 32 * 32 ^ q by rw [pow_add]; ring,
    show c ^ (q + 2) = c * c * c ^ q by rw [pow_add]; ring]
  field_simp

private theorem alg_satDiff (q : ℕ) {c : ℚ} (hc : 0 < c) :
    (256 : ℚ) * c * c * c ^ q = (32 * c) ^ (q + 2) / (4 * 32 ^ q) := by
  rw [mul_pow, show (32 : ℚ) ^ (q + 2) = 32 ^ 2 * 32 ^ q by rw [pow_add]; ring,
    show c ^ (q + 2) = c * c * c ^ q by rw [pow_add]; ring]
  field_simp
  ring

/-- **Case `Vs`**: `1 ≤ |A| ≤ 10`, `A1 = A2 = A`. -/
theorem epv_same_le {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    {q r : ℕ} (hTK : TKSound dig) {K : ℚ} (hK : 0 ≤ K)
    {gs : ℕ → ℚ} (hgs_nn : ∀ x, 0 ≤ gs x) (hgs_cl : Clamped1 11 gs) (hgs_m : Mono1Upto q gs)
    {gts gtd : ℕ → ℕ → ℚ}
    (hgts_nn : ∀ x y, 0 ≤ gts x y) (hgts_cl : Clamped2 8 gts) (hgts_sk : Skew2Upto q gts)
    (hgtd_nn : ∀ x y, 0 ≤ gtd x y) (hgtd_cl : Clamped2 8 gtd) (hgtd_sk : Skew2Upto q gtd)
    (hNextS : NextLayerVs dig q r K gs) (hNextTs : NextLayerVts dig q r K gts)
    (hNextTd : NextLayerVtd dig q r K gtd)
    {A : Finset (Fin q)} (hn1 : 1 ≤ A.card) (hn10 : A.card ≤ 10)
    (g : Fin 4) {dist : Fin q → Fin 4 → ℚ} (hV : ValidS q A g dist) :
    EPV dig q (r + 1) g g A A dist ≤
      (32 * (Fintype.card C : ℚ)) ^ (q + 2) * K /
        (128 * 32 ^ A.card * scB96 * 128 ^ (q - A.card)) *
        fSame (q - A.card) A.card gs gts gtd := by
  by_cases hC0 : IsEmpty C
  · rw [epv_eq_zero_of_isEmpty_C]
    have hf := fSame_nonneg (q - A.card) A.card hgs_nn hgts_nn hgtd_nn
    have hs := scB96_pos
    positivity
  rw [not_isEmpty_iff] at hC0
  have hC : (0 : ℚ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hsB := scB96_pos
  set n := A.card
  have hnq : n ≤ q := (Finset.card_le_univ A).trans_eq (Fintype.card_fin q)
  have hcA : Aᶜ.card = q - n := card_compl_fin A
  have hclean : ∀ a ∈ Aᶜ, dist a g ≤ 1 / 4 := fun a ha => hV.2.2 a (Finset.mem_compl.mp ha)
  let P : Fin 32 → Fin 32 → C → C → (↥A → LR C) → Prop :=
    fun ℓ1 ℓ2 e1 e2 y_A => covAll dig (ℓ1, e1) y_A ∧ covAll dig (ℓ2, e2) y_A
  have hunf := epv_unfold_splitU_le dig (r := r) g g A A A P (fun ℓc1 ℓc2 y hc => hc)
    hV.1 (fun _ => g) (fun a => hV.2.1 a.1 a.2)
  let bodyA : Fin 32 → Fin 32 → (↥A → LR C) → ℚ := fun ℓ1 ℓ2 y_U =>
    ∑ ga_s : ↥Aᶜ → Fin 4, (∏ a : ↥Aᶜ, dist a.1 (ga_s a)) *
      ∑ y_s : ↥Aᶜ → LR C,
        let V1 := hitU A y_U (fun _ => g) ℓ1 g
        let V2 := hitU A y_U (fun _ => g) ℓ2 g
        let H1 := Aᶜ.filter fun a => ∃ h : a ∈ Aᶜ, isHit1 g ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
        let H2 := Aᶜ.filter fun a => ∃ h : a ∈ Aᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g
        let d' : Fin q → Fin 4 → ℚ := fun a =>
          if h : a ∈ Aᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
          else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
        EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d'
  have hPeq : ∀ (ℓ1 ℓ2 : Fin 32) (e1 e2 : C) (k : ↥A → Fin 4) (y_U : ↥A → LR C),
      P ℓ1 ℓ2 e1 e2 (rotLREquiv ℓ1 ℓ2 k y_U) ↔ P ℓ1 ℓ2 e1 e2 y_U := fun ℓ1 ℓ2 e1 e2 k y_U => by
    simp only [P, rotLREquiv, Equiv.coe_fn_mk]
    rw [rotLR_cov1 dig ℓ1 ℓ2 e1 k y_U, rotLR_cov2 dig ℓ1 ℓ2 e2 k y_U]
  have hV_rot : ∀ (ℓ1 ℓ2 : Fin 32) (e1 e2 : C) (F : (↥A → LR C) → ℚ),
      (∑ y_U : ↥A → LR C, if P ℓ1 ℓ2 e1 e2 y_U then F y_U else 0) =
      ∑ y_U : ↥A → LR C, if P ℓ1 ℓ2 e1 e2 y_U then
        (1 / 4 : ℚ) ^ A.card * ∑ k : ↥A → Fin 4, F (rotLREquiv ℓ1 ℓ2 k y_U) else 0 := by
    intro ℓ1 ℓ2 e1 e2 F
    have hk : ∀ k : ↥A → Fin 4,
        (∑ y_U : ↥A → LR C, if P ℓ1 ℓ2 e1 e2 (rotLREquiv ℓ1 ℓ2 k y_U) then F (rotLREquiv ℓ1 ℓ2 k y_U) else 0) =
        ∑ y_U : ↥A → LR C, if P ℓ1 ℓ2 e1 e2 y_U then F y_U else 0 :=
      fun k => Fintype.sum_equiv (rotLREquiv ℓ1 ℓ2 k) _ _ (fun _ => rfl)
    calc (∑ y_U : ↥A → LR C, if P ℓ1 ℓ2 e1 e2 y_U then F y_U else 0)
        = (1 / 4 : ℚ) ^ A.card * ∑ k : ↥A → Fin 4,
            ∑ y_U : ↥A → LR C, if P ℓ1 ℓ2 e1 e2 y_U then F y_U else 0 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
              Fintype.card_fin, nsmul_eq_mul, one_div, inv_pow, ← mul_assoc]
            have h4 : (4 : ℚ) ^ A.card ≠ 0 := by positivity
            push_cast
            rw [inv_mul_cancel₀ h4, one_mul]
      _ = (1 / 4 : ℚ) ^ A.card * ∑ k : ↥A → Fin 4,
            ∑ y_U : ↥A → LR C, if P ℓ1 ℓ2 e1 e2 (rotLREquiv ℓ1 ℓ2 k y_U) then F (rotLREquiv ℓ1 ℓ2 k y_U) else 0 := by
            congr 1; apply Finset.sum_congr rfl; intro k _; exact (hk k).symm
      _ = _ := by
            conv_lhs =>
              rw [Finset.mul_sum]
              arg 2; ext k; rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro y_U _
            rw [← Finset.mul_sum]
            by_cases hp : P ℓ1 ℓ2 e1 e2 y_U
            · rw [if_pos hp]; apply congrArg ((1 / 4 : ℚ) ^ A.card * ·)
              apply Finset.sum_congr rfl; intro k _; rw [if_pos ((hPeq ℓ1 ℓ2 e1 e2 k y_U).2 hp)]
            · rw [if_neg hp]; apply mul_eq_zero_of_right
              exact Finset.sum_eq_zero fun k _ => if_neg (mt (hPeq ℓ1 ℓ2 e1 e2 k y_U).1 hp)
  have hpeel :
      (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥A → LR C,
        if P ℓ1 ℓ2 e1 e2 y_U then
          ∑ ga_s : ↥Aᶜ → Fin 4, (∏ a : ↥Aᶜ, dist a.1 (ga_s a)) *
            ∑ y_s : ↥Aᶜ → LR C,
              let V1 := hitU A y_U (fun _ => g) ℓ1 g
              let V2 := hitU A y_U (fun _ => g) ℓ2 g
              let H1 := Aᶜ.filter fun a => ∃ h : a ∈ Aᶜ, isHit1 g ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
              let H2 := Aᶜ.filter fun a => ∃ h : a ∈ Aᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g
              let d' : Fin q → Fin 4 → ℚ := fun a =>
                if h : a ∈ Aᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
                else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
              EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d'
        else 0) ≤
      ((Fintype.card C : ℚ) ^ (q - n) * (1 / 4 : ℚ) ^ (q - n) * K) *
        ((∑ ℓ : Fin 32, ∑ v ∈ Ico 1 (n + 1), (locf2 dig n ℓ v : ℚ) * (op1 127)^[q - n] gs v) +
         (∑ p ∈ Ico 1 9, ∑ r' ∈ Ico 1 9,
           (∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1),
             if min v 8 = p ∧ min x 8 = r' then offJ_ts dig n v x else 0) * (op2 126)^[q - n] gts p r') +
         (∑ p ∈ Ico 1 9, ∑ r' ∈ Ico 1 9,
           (∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1),
             if min v 8 = p ∧ min x 8 = r' then offJ_td dig n v x else 0) * (op2 126)^[q - n] gtd p r')) := by
    rw [split_32_pairs]
    have hdiag :
        (∑ ℓ : Fin 32, ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥A → LR C,
          if P ℓ ℓ e1 e2 y_U then
            ∑ ga_s : ↥Aᶜ → Fin 4, (∏ a : ↥Aᶜ, dist a.1 (ga_s a)) *
              ∑ y_s : ↥Aᶜ → LR C,
                let V1 := hitU A y_U (fun _ => g) ℓ g
                let H1 := Aᶜ.filter fun a => ∃ h : a ∈ Aᶜ, isHit1 g ℓ (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
                let H2 := Aᶜ.filter fun a => ∃ h : a ∈ Aᶜ, (y_s ⟨a, h⟩).1 = ℓ ∧ ga_s ⟨a, h⟩ = g
                let d' : Fin q → Fin 4 → ℚ := fun a =>
                  if h : a ∈ Aᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
                  else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
                EPV dig q r (grp ℓ.val) (grp ℓ.val) (V1 ∪ H1) (V1 ∪ H2) d'
          else 0) ≤
        ((Fintype.card C : ℚ) ^ (q - n) * (1 / 4 : ℚ) ^ (q - n) * K) *
          ∑ ℓ : Fin 32, ∑ v ∈ Ico 1 (n + 1), (locf2 dig n ℓ v : ℚ) * (op1 127)^[q - n] gs v := by
      have hℓ : ∀ ℓ : Fin 32,
          (∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥A → LR C,
            if P ℓ ℓ e1 e2 y_U then
              ∑ ga_s : ↥Aᶜ → Fin 4, (∏ a : ↥Aᶜ, dist a.1 (ga_s a)) *
                ∑ y_s : ↥Aᶜ → LR C,
                  let V1 := hitU A y_U (fun _ => g) ℓ g
                  let H1 := Aᶜ.filter fun a => ∃ h : a ∈ Aᶜ, isHit1 g ℓ (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
                  let H2 := Aᶜ.filter fun a => ∃ h : a ∈ Aᶜ, (y_s ⟨a, h⟩).1 = ℓ ∧ ga_s ⟨a, h⟩ = g
                  let d' : Fin q → Fin 4 → ℚ := fun a =>
                    if h : a ∈ Aᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
                    else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
                  EPV dig q r (grp ℓ.val) (grp ℓ.val) (V1 ∪ H1) (V1 ∪ H2) d'
            else 0) ≤
          ((Fintype.card C : ℚ) ^ (q - n) * (1 / 4 : ℚ) ^ (q - n) * K) *
            ∑ v ∈ Ico 1 (n + 1), (locf2 dig n ℓ v : ℚ) * (op1 127)^[q - n] gs v := by
        intro ℓ
        have hrot :
            (∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥A → LR C,
              if P ℓ ℓ e1 e2 y_U then bodyA ℓ ℓ y_U else 0) =
            ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥A → LR C,
              if P ℓ ℓ e1 e2 y_U then
                ((1 / 4 : ℚ) ^ A.card * ∑ k : ↥A → Fin 4, bodyA ℓ ℓ (rotLREquiv ℓ ℓ k y_U))
              else 0 := by
          apply Finset.sum_congr rfl; intro e1 _
          apply Finset.sum_congr rfl; intro e2 _
          exact hV_rot ℓ ℓ e1 e2 (bodyA ℓ ℓ)
        rw [hrot]
        have hb :
            (∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥A → LR C,
              if P ℓ ℓ e1 e2 y_U then
                ((1 / 4 : ℚ) ^ A.card * ∑ k : ↥A → Fin 4, bodyA ℓ ℓ (rotLREquiv ℓ ℓ k y_U))
              else 0) ≤
            ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥A → LR C,
              if P ℓ ℓ e1 e2 y_U then
                ((Fintype.card C : ℚ) ^ (q - n) * (1 / 4 : ℚ) ^ (q - n) * K) *
                  (op1 127)^[q - n] gs (hitL y_U ℓ)
              else 0 := by
          apply Finset.sum_le_sum; intro e1 _
          apply Finset.sum_le_sum; intro e2 _
          apply Finset.sum_le_sum; intro y_U _
          split_ifs with hp
          · refine (peel_rotLR_same_of_out dig g ℓ A hV.1 hK hgs_nn hgs_cl hNextS y_U).trans ?_
            have hle_q : (hitU A y_U (fun _ => g) ℓ g).card + Aᶜ.card ≤ q := by
              rw [hitU_card_const, hcA]
              have := hitL_le y_U ℓ
              simp only [Fintype.card_coe] at this; omega
            have hout := outFold_same_le_upto g ℓ hV.1 Aᶜ hclean hgs_m _ hle_q
            rw [hcA] at hout ⊢
            have hmul_out :
                (Fintype.card C : ℚ) ^ (q - n) *
                  outFold g g ℓ ℓ dist Aᶜ (fun a _ => K * gs a) (hitU A y_U (fun _ => g) ℓ g).card
                    (hitU A y_U (fun _ => g) ℓ g).card ≤
                (Fintype.card C : ℚ) ^ (q - n) *
                  (K * ((1 / 4 : ℚ) ^ (q - n) * (op1 127)^[q - n] gs (hitU A y_U (fun _ => g) ℓ g).card)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [show outFold g g ℓ ℓ dist Aᶜ (fun a _ => K * gs a) (hitU A y_U (fun _ => g) ℓ g).card
                    (hitU A y_U (fun _ => g) ℓ g).card =
                  K * outFold g g ℓ ℓ dist Aᶜ (fun a _ => gs a) (hitU A y_U (fun _ => g) ℓ g).card
                    (hitU A y_U (fun _ => g) ℓ g).card from
                outFold_mul_const g g ℓ ℓ dist Aᶜ K (fun a _ => gs a) _ _]
              exact mul_le_mul_of_nonneg_left hout hK
            refine hmul_out.trans (le_of_eq ?_)
            rw [hitU_card_const]; ring
          · exact le_rfl
        refine hb.trans (le_of_eq ?_)
        have hjoin :
            (∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥A → LR C,
              if P ℓ ℓ e1 e2 y_U then
                ((Fintype.card C : ℚ) ^ (q - n) * (1 / 4 : ℚ) ^ (q - n) * K) *
                  (op1 127)^[q - n] gs (hitL y_U ℓ)
              else 0) =
            ∑ y : C × C × (↥A → LR C),
              if covAll dig (ℓ, y.1) y.2.2 ∧ covAll dig (ℓ, y.2.1) y.2.2 then
                ((Fintype.card C : ℚ) ^ (q - n) * (1 / 4 : ℚ) ^ (q - n) * K) *
                  (op1 127)^[q - n] gs (hitL y.2.2 ℓ)
              else 0 := by
          rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro e1 _
          rw [Fintype.sum_prod_type]
        rw [hjoin, locJ_sum dig n (Fintype.card_coe A) ℓ ℓ
          (fun v _ => ((Fintype.card C : ℚ) ^ (q - n) * (1 / 4 : ℚ) ^ (q - n) * K) *
            (op1 127)^[q - n] gs v)]
        simp_rw [locJ_diag]
        have hcollapse :
            (∑ v ∈ range (n + 1), ∑ x ∈ range (n + 1),
              ((Fintype.card C : ℚ) ^ (q - n) * (1 / 4 : ℚ) ^ (q - n) * K) * (op1 127)^[q - n] gs v *
                ((if v = x then locf2 dig n ℓ v else 0 : ℕ) : ℚ)) =
            ((Fintype.card C : ℚ) ^ (q - n) * (1 / 4 : ℚ) ^ (q - n) * K) *
              ∑ v ∈ Ico 1 (n + 1), (locf2 dig n ℓ v : ℚ) * (op1 127)^[q - n] gs v := by
          rw [Finset.mul_sum]
          rw [split_range_Ico n _ (by simp [locf2_zero])]
          apply Finset.sum_congr rfl; intro v hv
          have hv' : v ∈ range (n + 1) := by
            rw [Finset.mem_Ico] at hv; exact Finset.mem_range.2 hv.2
          have hfx : (∑ x ∈ range (n + 1),
              ((Fintype.card C : ℚ) ^ (q - n) * (1 / 4 : ℚ) ^ (q - n) * K) * (op1 127)^[q - n] gs v *
                ((if v = x then locf2 dig n ℓ v else 0 : ℕ) : ℚ)) =
              ((Fintype.card C : ℚ) ^ (q - n) * (1 / 4 : ℚ) ^ (q - n) * K) *
                ((locf2 dig n ℓ v : ℚ) * (op1 127)^[q - n] gs v) := by
            rw [Finset.sum_eq_single v]
            · simp only [↓reduceIte]; ring
            · intro x _ hx; rw [if_neg hx.symm]; simp
            · intro hv_abs; exact absurd hv' hv_abs
          exact hfx
        exact hcollapse
      refine (Finset.sum_le_sum fun ℓ _ => hℓ ℓ).trans (le_of_eq ?_)
      rw [Finset.mul_sum]
    have hts :
        (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
          if ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val then
            ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥A → LR C,
              if P ℓ1 ℓ2 e1 e2 y_U then bodyA ℓ1 ℓ2 y_U else 0
          else 0) ≤
        ((Fintype.card C : ℚ) ^ (q - n) * (1 / 4 : ℚ) ^ (q - n) * K) *
          ∑ p ∈ Ico 1 9, ∑ r' ∈ Ico 1 9,
            (∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1),
              if min v 8 = p ∧ min x 8 = r' then offJ_ts dig n v x else 0) *
              (op2 126)^[q - n] gts p r' := by
      have hpair : ∀ ℓ1 ℓ2 : Fin 32,
          (if ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val then
            ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥A → LR C,
              if P ℓ1 ℓ2 e1 e2 y_U then bodyA ℓ1 ℓ2 y_U else 0
          else 0) ≤
          ((Fintype.card C : ℚ) ^ (q - n) * (1 / 4 : ℚ) ^ (q - n) * K) *
            if ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val then
              ∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1),
                (locJ dig n ℓ1 ℓ2 v x : ℚ) * (op2 126)^[q - n] gts (min v 8) (min x 8)
            else 0 := by
        intro ℓ1 ℓ2
        by_cases hc : ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val
        · rw [if_pos hc, if_pos hc]
          have hrot :
              (∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥A → LR C,
                if P ℓ1 ℓ2 e1 e2 y_U then bodyA ℓ1 ℓ2 y_U else 0) =
              ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥A → LR C,
                if P ℓ1 ℓ2 e1 e2 y_U then
                  ((1 / 4 : ℚ) ^ A.card * ∑ k : ↥A → Fin 4, bodyA ℓ1 ℓ2 (rotLREquiv ℓ1 ℓ2 k y_U))
                else 0 := by
            apply Finset.sum_congr rfl; intro e1 _
            apply Finset.sum_congr rfl; intro e2 _
            exact hV_rot ℓ1 ℓ2 e1 e2 (bodyA ℓ1 ℓ2)
          rw [hrot]
          have hb :
              (∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥A → LR C,
                if P ℓ1 ℓ2 e1 e2 y_U then
                  ((1 / 4 : ℚ) ^ A.card * ∑ k : ↥A → Fin 4, bodyA ℓ1 ℓ2 (rotLREquiv ℓ1 ℓ2 k y_U))
                else 0) ≤
              ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥A → LR C,
                if P ℓ1 ℓ2 e1 e2 y_U then
                  ((Fintype.card C : ℚ) ^ (q - n) * (1 / 4 : ℚ) ^ (q - n) * K) *
                    (op2 126)^[q - n] gts (hitL y_U ℓ1) (hitL y_U ℓ2)
                else 0 := by
            apply Finset.sum_le_sum; intro e1 _
            apply Finset.sum_le_sum; intro e2 _
            apply Finset.sum_le_sum; intro y_U _
            split_ifs with hp
            · refine (peel_rotLR_ts_of_out dig g hc.1 hc.2 A hV.1 hK hgts_nn hgts_cl hNextTs y_U).trans ?_
              have hle_q : (hitU A y_U (fun _ => g) ℓ1 g).card + (hitU A y_U (fun _ => g) ℓ2 g).card + Aᶜ.card ≤ q := by
                rw [hitU_card_const, hitU_card_const, hcA]
                have := hitL_two_le_sub y_U ℓ1 ℓ2 hc.1
                simp only [Fintype.card_coe] at this; omega
              have hout := outFold_ts_le_upto g hc.1 hV.1 Aᶜ hclean hgts_sk _ _ hle_q
              rw [hcA] at hout ⊢
              rw [outFold_mul_const g g ℓ1 ℓ2 dist Aᶜ K gts _ _]
              refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hout hK) (by positivity)).trans (le_of_eq ?_)
              rw [hitU_card_const, hitU_card_const]; ring
            · exact le_rfl
          refine hb.trans (le_of_eq ?_)
          have hjoin :
              (∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥A → LR C,
                if P ℓ1 ℓ2 e1 e2 y_U then
                  ((Fintype.card C : ℚ) ^ (q - n) * (1 / 4 : ℚ) ^ (q - n) * K) *
                    (op2 126)^[q - n] gts (hitL y_U ℓ1) (hitL y_U ℓ2)
                else 0) =
              ∑ y : C × C × (↥A → LR C),
                if covAll dig (ℓ1, y.1) y.2.2 ∧ covAll dig (ℓ2, y.2.1) y.2.2 then
                  ((Fintype.card C : ℚ) ^ (q - n) * (1 / 4 : ℚ) ^ (q - n) * K) *
                    (op2 126)^[q - n] gts (hitL y.2.2 ℓ1) (hitL y.2.2 ℓ2)
                else 0 := by
            rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro e1 _
            rw [Fintype.sum_prod_type]
          rw [hjoin, locJ_sum dig n (Fintype.card_coe A) ℓ1 ℓ2
            (fun v x => ((Fintype.card C : ℚ) ^ (q - n) * (1 / 4 : ℚ) ^ (q - n) * K) *
              (op2 126)^[q - n] gts v x)]
          rw [Finset.mul_sum]
          rw [split_range_Ico_sum n n _
            (fun x => by rw [locJ_zero_left]; simp) (fun v => by rw [locJ_zero_right]; simp)]
          apply Finset.sum_congr rfl; intro v _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro x _
          rw [← opB_iter_clamped (a := 126) (b1 := 1) (b2 := 1) hgts_cl (q - n) v x]
          ring
        · rw [if_neg hc, if_neg hc, mul_zero]
      refine (Finset.sum_le_sum fun ℓ1 _ => Finset.sum_le_sum fun ℓ2 _ => hpair ℓ1 ℓ2).trans ?_
      simp_rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity)
      have hcomm :
          (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
            if ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val then
              ∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1),
                (locJ dig n ℓ1 ℓ2 v x : ℚ) * (op2 126)^[q - n] gts (min v 8) (min x 8)
            else 0) =
          ∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1),
            (op2 126)^[q - n] gts (min v 8) (min x 8) * offJ_ts dig n v x := by
        have hp : ∀ ℓ1 ℓ2 : Fin 32,
            (if ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val then
              ∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1),
                (locJ dig n ℓ1 ℓ2 v x : ℚ) * (op2 126)^[q - n] gts (min v 8) (min x 8)
            else 0) =
            ∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1),
              if ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val then
                (locJ dig n ℓ1 ℓ2 v x : ℚ) * (op2 126)^[q - n] gts (min v 8) (min x 8)
              else 0 := fun ℓ1 ℓ2 => by split_ifs <;> simp
        simp_rw [hp]
        have hpull : ∀ ℓ1 : Fin 32,
            (∑ ℓ2 : Fin 32, ∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1),
              if ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val then
                (locJ dig n ℓ1 ℓ2 v x : ℚ) * (op2 126)^[q - n] gts (min v 8) (min x 8)
              else 0) =
            ∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1), ∑ ℓ2 : Fin 32,
              if ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val then
                (locJ dig n ℓ1 ℓ2 v x : ℚ) * (op2 126)^[q - n] gts (min v 8) (min x 8)
              else 0 := fun ℓ1 => sum_pull2 Finset.univ (Ico 1 (n + 1)) (Ico 1 (n + 1)) _
        simp_rw [hpull]
        rw [sum_pull2 (Finset.univ : Finset (Fin 32)) (Ico 1 (n + 1)) (Ico 1 (n + 1)) _]
        apply Finset.sum_congr rfl; intro v _
        apply Finset.sum_congr rfl; intro x _
        unfold offJ_ts
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ℓ1 _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ℓ2 _
        split_ifs <;> simp [mul_comm]
      rw [hcomm]
      refine (sum_clamp2_Ico (Ico 1 (n + 1)) (Ico 1 (n + 1)) 1 9 1 9
        (fun v _ => min v 8) (fun _ x => min x 8)
        (fun v hv _ _ => by simp only [Finset.mem_Ico] at hv ⊢; omega)
        (fun _ _ x hx => by simp only [Finset.mem_Ico] at hx ⊢; omega)
        (offJ_ts dig n) (fun p r' => (op2 126)^[q - n] gts p r')).trans ?_
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro r' _
      ring
    have htd :
        (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
          if grp ℓ1.val ≠ grp ℓ2.val then
            ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥A → LR C,
              if P ℓ1 ℓ2 e1 e2 y_U then bodyA ℓ1 ℓ2 y_U else 0
          else 0) ≤
        ((Fintype.card C : ℚ) ^ (q - n) * (1 / 4 : ℚ) ^ (q - n) * K) *
          ∑ p ∈ Ico 1 9, ∑ r' ∈ Ico 1 9,
            (∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1),
              if min v 8 = p ∧ min x 8 = r' then offJ_td dig n v x else 0) *
              (op2 126)^[q - n] gtd p r' := by
      have hpair : ∀ ℓ1 ℓ2 : Fin 32,
          (if grp ℓ1.val ≠ grp ℓ2.val then
            ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥A → LR C,
              if P ℓ1 ℓ2 e1 e2 y_U then bodyA ℓ1 ℓ2 y_U else 0
          else 0) ≤
          ((Fintype.card C : ℚ) ^ (q - n) * (1 / 4 : ℚ) ^ (q - n) * K) *
            if grp ℓ1.val ≠ grp ℓ2.val then
              ∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1),
                (locJ dig n ℓ1 ℓ2 v x : ℚ) * (op2 126)^[q - n] gtd (min v 8) (min x 8)
            else 0 := by
        intro ℓ1 ℓ2
        by_cases hc : grp ℓ1.val ≠ grp ℓ2.val
        · rw [if_pos hc, if_pos hc]
          have hne : ℓ1 ≠ ℓ2 := fun h => hc (congrArg (fun x : Fin 32 => grp x.val) h)
          have hb :
              (∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥A → LR C,
                if P ℓ1 ℓ2 e1 e2 y_U then bodyA ℓ1 ℓ2 y_U else 0) ≤
              ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥A → LR C,
                if P ℓ1 ℓ2 e1 e2 y_U then
                  ((Fintype.card C : ℚ) ^ (q - n) * (1 / 4 : ℚ) ^ (q - n) * K) *
                    (op2 126)^[q - n] gtd (hitL y_U ℓ1) (hitL y_U ℓ2)
                else 0 := by
            apply Finset.sum_le_sum; intro e1 _
            apply Finset.sum_le_sum; intro e2 _
            apply Finset.sum_le_sum; intro y_U _
            split_ifs with hp
            · have hpos1 : 1 ≤ (hitU A y_U (fun _ => g) ℓ1 g).card := by
                rw [hitU_card_const]; exact hitL_pos_of_covAll_sub dig ℓ1 e1 y_U hp.1
              have hpos2 : 1 ≤ (hitU A y_U (fun _ => g) ℓ2 g).card := by
                rw [hitU_card_const]; exact hitL_pos_of_covAll_sub dig ℓ2 e2 y_U hp.2
              have hDK : A.card - ((hitU A y_U (fun _ => g) ℓ1 g).card +
                  (hitU A y_U (fun _ => g) ℓ2 g).card) ≤ 12 := by omega
              refine (peel_ts_to_td_of_out dig g hc A hV.1 hK hgtd_nn hgtd_cl hNextTd y_U hDK).trans ?_
              have hle_q : (hitU A y_U (fun _ => g) ℓ1 g).card + (hitU A y_U (fun _ => g) ℓ2 g).card + Aᶜ.card ≤ q := by
                rw [hitU_card_const, hitU_card_const, hcA]
                have := hitL_two_le_sub y_U ℓ1 ℓ2 hne
                simp only [Fintype.card_coe] at this; omega
              have hout := outFold_ts_le_upto g hne hV.1 Aᶜ hclean hgtd_sk _ _ hle_q
              rw [hcA] at hout ⊢
              rw [outFold_mul_const g g ℓ1 ℓ2 dist Aᶜ K gtd _ _]
              refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hout hK) (by positivity)).trans (le_of_eq ?_)
              rw [hitU_card_const, hitU_card_const]; ring
            · exact le_rfl
          refine hb.trans (le_of_eq ?_)
          have hjoin :
              (∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥A → LR C,
                if P ℓ1 ℓ2 e1 e2 y_U then
                  ((Fintype.card C : ℚ) ^ (q - n) * (1 / 4 : ℚ) ^ (q - n) * K) *
                    (op2 126)^[q - n] gtd (hitL y_U ℓ1) (hitL y_U ℓ2)
                else 0) =
              ∑ y : C × C × (↥A → LR C),
                if covAll dig (ℓ1, y.1) y.2.2 ∧ covAll dig (ℓ2, y.2.1) y.2.2 then
                  ((Fintype.card C : ℚ) ^ (q - n) * (1 / 4 : ℚ) ^ (q - n) * K) *
                    (op2 126)^[q - n] gtd (hitL y.2.2 ℓ1) (hitL y.2.2 ℓ2)
                else 0 := by
            rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro e1 _
            rw [Fintype.sum_prod_type]
          rw [hjoin, locJ_sum dig n (Fintype.card_coe A) ℓ1 ℓ2
            (fun v x => ((Fintype.card C : ℚ) ^ (q - n) * (1 / 4 : ℚ) ^ (q - n) * K) *
              (op2 126)^[q - n] gtd v x)]
          rw [Finset.mul_sum]
          rw [split_range_Ico_sum n n _
            (fun x => by rw [locJ_zero_left]; simp) (fun v => by rw [locJ_zero_right]; simp)]
          apply Finset.sum_congr rfl; intro v _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro x _
          rw [← opB_iter_clamped (a := 126) (b1 := 1) (b2 := 1) hgtd_cl (q - n) v x]
          ring
        · rw [if_neg hc, if_neg hc, mul_zero]
      refine (Finset.sum_le_sum fun ℓ1 _ => Finset.sum_le_sum fun ℓ2 _ => hpair ℓ1 ℓ2).trans ?_
      simp_rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity)
      have hcomm :
          (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
            if grp ℓ1.val ≠ grp ℓ2.val then
              ∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1),
                (locJ dig n ℓ1 ℓ2 v x : ℚ) * (op2 126)^[q - n] gtd (min v 8) (min x 8)
            else 0) =
          ∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1),
            (op2 126)^[q - n] gtd (min v 8) (min x 8) * offJ_td dig n v x := by
        have hp : ∀ ℓ1 ℓ2 : Fin 32,
            (if grp ℓ1.val ≠ grp ℓ2.val then
              ∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1),
                (locJ dig n ℓ1 ℓ2 v x : ℚ) * (op2 126)^[q - n] gtd (min v 8) (min x 8)
            else 0) =
            ∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1),
              if grp ℓ1.val ≠ grp ℓ2.val then
                (locJ dig n ℓ1 ℓ2 v x : ℚ) * (op2 126)^[q - n] gtd (min v 8) (min x 8)
              else 0 := fun ℓ1 ℓ2 => by split_ifs <;> simp
        simp_rw [hp]
        have hpull : ∀ ℓ1 : Fin 32,
            (∑ ℓ2 : Fin 32, ∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1),
              if grp ℓ1.val ≠ grp ℓ2.val then
                (locJ dig n ℓ1 ℓ2 v x : ℚ) * (op2 126)^[q - n] gtd (min v 8) (min x 8)
              else 0) =
            ∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1), ∑ ℓ2 : Fin 32,
              if grp ℓ1.val ≠ grp ℓ2.val then
                (locJ dig n ℓ1 ℓ2 v x : ℚ) * (op2 126)^[q - n] gtd (min v 8) (min x 8)
              else 0 := fun ℓ1 => sum_pull2 Finset.univ (Ico 1 (n + 1)) (Ico 1 (n + 1)) _
        simp_rw [hpull]
        rw [sum_pull2 (Finset.univ : Finset (Fin 32)) (Ico 1 (n + 1)) (Ico 1 (n + 1)) _]
        apply Finset.sum_congr rfl; intro v _
        apply Finset.sum_congr rfl; intro x _
        unfold offJ_td
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ℓ1 _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ℓ2 _
        split_ifs <;> simp [mul_comm]
      rw [hcomm]
      refine (sum_clamp2_Ico (Ico 1 (n + 1)) (Ico 1 (n + 1)) 1 9 1 9
        (fun v _ => min v 8) (fun _ x => min x 8)
        (fun v hv _ _ => by simp only [Finset.mem_Ico] at hv ⊢; omega)
        (fun _ _ x hx => by simp only [Finset.mem_Ico] at hx ⊢; omega)
        (offJ_td dig n) (fun p r' => (op2 126)^[q - n] gtd p r')).trans ?_
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro r' _
      ring
    refine (add_le_add (add_le_add hdiag hts) htd).trans (le_of_eq ?_)
    ring
  have htk :
      ((∑ ℓ : Fin 32, ∑ v ∈ Ico 1 (n + 1), (locf2 dig n ℓ v : ℚ) * (op1 127)^[q - n] gs v) +
       (∑ p ∈ Ico 1 9, ∑ r' ∈ Ico 1 9,
         (∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1),
           if min v 8 = p ∧ min x 8 = r' then offJ_ts dig n v x else 0) * (op2 126)^[q - n] gts p r') +
       (∑ p ∈ Ico 1 9, ∑ r' ∈ Ico 1 9,
         (∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1),
           if min v 8 = p ∧ min x 8 = r' then offJ_td dig n v x else 0) * (op2 126)^[q - n] gtd p r')) ≤
      (8 * (Fintype.card C : ℚ) ^ (n + 2) / scB96) * fSame (q - n) n gs gts gtd := by
    have hs2 :
        (∑ ℓ : Fin 32, ∑ v ∈ Ico 1 (n + 1), (locf2 dig n ℓ v : ℚ) * (op1 127)^[q - n] gs v) ≤
        (8 * (Fintype.card C : ℚ) ^ (n + 2) / scB96) * ∑ v ∈ Ico 1 12, kS2_4 n v * (op1 127)^[q - n] gs v := by
      rw [Finset.sum_comm]
      have hsub :
          (∑ v ∈ Ico 1 (n + 1), ∑ ℓ : Fin 32, (locf2 dig n ℓ v : ℚ) * (op1 127)^[q - n] gs v) ≤
          ∑ v ∈ Ico 1 (n + 1), (8 * (Fintype.card C : ℚ) ^ (n + 2) / scB96) *
            (kS2_4 n v * (op1 127)^[q - n] gs v) := by
        apply Finset.sum_le_sum; intro v hv
        rw [Finset.mem_Ico] at hv
        rw [← Finset.sum_mul]
        have h1 := hTK.hS2 n hn1 hn10 v hv.1 (by omega)
        have h2 : (∑ ℓ : Fin 32, (locf2 dig n ℓ v : ℚ)) ≤
            8 * (Fintype.card C : ℚ) ^ (n + 2) / scB96 * kS2_4 n v := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hsB]
          linarith
        have hop : 0 ≤ (op1 127)^[q - n] gs v := op1_iter_nonneg 127 (by norm_num) hgs_nn _ _
        calc (∑ ℓ : Fin 32, (locf2 dig n ℓ v : ℚ)) * (op1 127)^[q - n] gs v
            ≤ (8 * (Fintype.card C : ℚ) ^ (n + 2) / scB96 * kS2_4 n v) * (op1 127)^[q - n] gs v :=
              mul_le_mul_of_nonneg_right h2 hop
          _ = _ := by ring
      refine hsub.trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
        fun v _ _ => mul_nonneg (kS2_4_nonneg _ _) (op1_iter_nonneg 127 (by norm_num) hgs_nn _ _)
    have hts' :
        (∑ p ∈ Ico 1 9, ∑ r' ∈ Ico 1 9,
          (∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1),
            if min v 8 = p ∧ min x 8 = r' then offJ_ts dig n v x else 0) * (op2 126)^[q - n] gts p r') ≤
        (8 * (Fintype.card C : ℚ) ^ (n + 2) / scB96) *
          ∑ p ∈ Ico 1 9, ∑ r' ∈ Ico 1 9, kSJts n p r' * (op2 126)^[q - n] gts p r' := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro p hp
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro r' hr'
      rw [Finset.mem_Ico] at hp hr'
      have h1 := hTK.hSJts n hn1 hn10 p hp.1 (by omega) r' hr'.1 (by omega)
      have h2 : (∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1),
            if min v 8 = p ∧ min x 8 = r' then offJ_ts dig n v x else 0) ≤
          8 * (Fintype.card C : ℚ) ^ (n + 2) / scB96 * kSJts n p r' := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hsB]; linarith
      have hop : 0 ≤ (op2 126)^[q - n] gts p r' := op2_iter_nonneg 126 (by norm_num) hgts_nn _ _ _
      calc (∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1),
              if min v 8 = p ∧ min x 8 = r' then offJ_ts dig n v x else 0) * (op2 126)^[q - n] gts p r'
          ≤ (8 * (Fintype.card C : ℚ) ^ (n + 2) / scB96 * kSJts n p r') * (op2 126)^[q - n] gts p r' :=
            mul_le_mul_of_nonneg_right h2 hop
        _ = _ := by ring
    have htd' :
        (∑ p ∈ Ico 1 9, ∑ r' ∈ Ico 1 9,
          (∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1),
            if min v 8 = p ∧ min x 8 = r' then offJ_td dig n v x else 0) * (op2 126)^[q - n] gtd p r') ≤
        (8 * (Fintype.card C : ℚ) ^ (n + 2) / scB96) *
          ∑ p ∈ Ico 1 9, ∑ r' ∈ Ico 1 9, kSJtd n p r' * (op2 126)^[q - n] gtd p r' := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro p hp
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro r' hr'
      rw [Finset.mem_Ico] at hp hr'
      have h1 := hTK.hSJtd n hn1 hn10 p hp.1 (by omega) r' hr'.1 (by omega)
      have h2 : (∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1),
            if min v 8 = p ∧ min x 8 = r' then offJ_td dig n v x else 0) ≤
          8 * (Fintype.card C : ℚ) ^ (n + 2) / scB96 * kSJtd n p r' := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hsB]; linarith
      have hop : 0 ≤ (op2 126)^[q - n] gtd p r' := op2_iter_nonneg 126 (by norm_num) hgtd_nn _ _ _
      calc (∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1),
              if min v 8 = p ∧ min x 8 = r' then offJ_td dig n v x else 0) * (op2 126)^[q - n] gtd p r'
          ≤ (8 * (Fintype.card C : ℚ) ^ (n + 2) / scB96 * kSJtd n p r') * (op2 126)^[q - n] gtd p r' :=
            mul_le_mul_of_nonneg_right h2 hop
        _ = _ := by ring
    refine (add_le_add (add_le_add hs2 hts') htd').trans (le_of_eq ?_)
    rw [fSame, ← mul_add, ← mul_add]
    congr 1
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro p _
    rw [← Finset.sum_add_distrib]
  refine (hunf.trans hpeel).trans ?_
  refine (mul_le_mul_of_nonneg_left htk (by positivity)).trans (le_of_eq ?_)
  rw [← mul_assoc, show (Fintype.card C : ℚ) ^ (q - n) * (1 / 4 : ℚ) ^ (q - n) * K *
      (8 * (Fintype.card C : ℚ) ^ (n + 2) / scB96) =
    ((Fintype.card C : ℚ) ^ (q - n) * (1 / 4 : ℚ) ^ (q - n) *
      (8 * (Fintype.card C : ℚ) ^ (n + 2) / scB96)) * K by ring,
    alg_128_single hnq hC hsB]
  ring

private theorem twoTs_diag_collapse {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    {q : ℕ} {A1 A2 : Finset (Fin q)} (hd12 : Disjoint A1 A2) (C0 : ℚ) (g : ℕ → ℚ) :
    (∑ ℓ : Fin 32, ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥(A1 ∪ A2) → LR C,
      if covAll dig (ℓ, e1) (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ∧
         covAll dig (ℓ, e2) (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) then
        C0 * g (min (hitL (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ℓ +
          hitL (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) ℓ) 11)
      else 0) =
    C0 * ∑ t ∈ Ico 1 12,
      (∑ v1 ∈ Ico 1 (A1.card + 1), ∑ v2 ∈ Ico 1 (A2.card + 1),
        if min (v1 + v2) 11 = t then diagF2 dig A1.card A2.card v1 v2 else 0) * g t := by
  set n1 := A1.card
  set n2 := A2.card
  have hℓ : ∀ ℓ : Fin 32,
      (∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥(A1 ∪ A2) → LR C,
        if covAll dig (ℓ, e1) (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ∧
           covAll dig (ℓ, e2) (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) then
          C0 * g (min (hitL (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ℓ +
            hitL (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) ℓ) 11)
        else 0) =
      C0 * ∑ v1 ∈ Ico 1 (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1),
        (locf dig n1 ℓ v1 : ℚ) * (locf dig n2 ℓ v2 : ℚ) * g (min (v1 + v2) 11) := by
    intro ℓ
    have hsub : ∀ e1 e2 : C,
        (∑ y_U : ↥(A1 ∪ A2) → LR C,
          if covAll dig (ℓ, e1) (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ∧
             covAll dig (ℓ, e2) (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) then
            C0 * g (min (hitL (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ℓ +
              hitL (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) ℓ) 11)
          else 0) =
        ∑ y1 : ↥A1 → LR C, ∑ y2 : ↥A2 → LR C,
          if covAll dig (ℓ, e1) y1 ∧ covAll dig (ℓ, e2) y2 then
            C0 * g (min (hitL y1 ℓ + hitL y2 ℓ) 11)
          else 0 := by
      intro e1 e2
      rw [← Equiv.sum_comp (splitSub hd12 (LR C)).symm, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro y1 _
      apply Finset.sum_congr rfl; intro y2 _
      have hL1 : (fun a : A1 => (splitSub hd12 (LR C)).symm (y1, y2) ⟨a.1, subset_union_left a.2⟩) = y1 :=
        funext fun a => by simp [splitSub, a.2]
      have hL2 : (fun a : A2 => (splitSub hd12 (LR C)).symm (y1, y2) ⟨a.1, subset_union_right a.2⟩) = y2 :=
        funext fun a => by
          have hna1 : a.1 ∉ A1 := fun ha1 => Finset.disjoint_left.1 hd12 ha1 a.2
          simp [splitSub, hna1]
      rw [hL1, hL2]
    have hcomm :
        (∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥(A1 ∪ A2) → LR C,
          if covAll dig (ℓ, e1) (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ∧
             covAll dig (ℓ, e2) (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) then
            C0 * g (min (hitL (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ℓ +
              hitL (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) ℓ) 11)
          else 0) =
        ∑ y1 : C × (↥A1 → LR C),
          if covAll dig (ℓ, y1.1) y1.2 then
            ∑ y2 : C × (↥A2 → LR C),
              if covAll dig (ℓ, y2.1) y2.2 then
                C0 * g (min (hitL y1.2 ℓ + hitL y2.2 ℓ) 11)
              else 0
          else 0 := by
      simp_rw [hsub]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro e1 _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y1 _
      rw [Fintype.sum_prod_type]
      by_cases hc1 : covAll dig (ℓ, e1) y1
      · simp only [hc1, true_and, ↓reduceIte]
      · simp only [hc1, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [hcomm]
    have h2 : ∀ y1 : C × (↥A1 → LR C),
        (∑ y2 : C × (↥A2 → LR C), if covAll dig (ℓ, y2.1) y2.2 then
          C0 * g (min (hitL y1.2 ℓ + hitL y2.2 ℓ) 11) else 0) =
        ∑ v2 ∈ range (n2 + 1), (C0 * g (min (hitL y1.2 ℓ + v2) 11)) * (locf dig n2 ℓ v2 : ℚ) :=
      fun y1 => locf_sum dig n2 (Fintype.card_coe A2) ℓ (fun v2 => C0 * g (min (hitL y1.2 ℓ + v2) 11))
    have h1 :
        (∑ y1 : C × (↥A1 → LR C), if covAll dig (ℓ, y1.1) y1.2 then
          ∑ y2 : C × (↥A2 → LR C), if covAll dig (ℓ, y2.1) y2.2 then
            C0 * g (min (hitL y1.2 ℓ + hitL y2.2 ℓ) 11) else 0 else 0) =
        ∑ y1 : C × (↥A1 → LR C), if covAll dig (ℓ, y1.1) y1.2 then
          ∑ v2 ∈ range (n2 + 1), (C0 * g (min (hitL y1.2 ℓ + v2) 11)) * (locf dig n2 ℓ v2 : ℚ) else 0 := by
      apply Finset.sum_congr rfl; intro y1 _; split_ifs <;> simp [h2]
    rw [h1, locf_sum dig n1 (Fintype.card_coe A1) ℓ
      (fun v1 => ∑ v2 ∈ range (n2 + 1), (C0 * g (min (v1 + v2) 11)) * (locf dig n2 ℓ v2 : ℚ))]
    have hprod :
        (∑ v1 ∈ range (n1 + 1),
          (∑ v2 ∈ range (n2 + 1), (C0 * g (min (v1 + v2) 11)) * (locf dig n2 ℓ v2 : ℚ)) *
            (locf dig n1 ℓ v1 : ℚ)) =
        ∑ v1 ∈ range (n1 + 1), ∑ v2 ∈ range (n2 + 1),
          C0 * ((locf dig n1 ℓ v1 : ℚ) * (locf dig n2 ℓ v2 : ℚ) * g (min (v1 + v2) 11)) := by
      apply Finset.sum_congr rfl; intro v1 _
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro v2 _; ring
    rw [hprod, split_range_Ico_sum n1 n2 _
      (fun v2 => by rw [locf_zero]; simp) (fun v1 => by rw [locf_zero]; simp)]
    simp_rw [← Finset.mul_sum]
  simp_rw [hℓ]
  rw [← Finset.mul_sum]
  congr 1
  rw [sum_pull2 (Finset.univ : Finset (Fin 32)) (Ico 1 (n1 + 1)) (Ico 1 (n2 + 1)) _]
  have hf2 :
      (∑ v1 ∈ Ico 1 (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1), ∑ ℓ : Fin 32,
        (locf dig n1 ℓ v1 : ℚ) * (locf dig n2 ℓ v2 : ℚ) * g (min (v1 + v2) 11)) =
      ∑ v1 ∈ Ico 1 (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1), g (min (v1 + v2) 11) * diagF2 dig n1 n2 v1 v2 := by
    apply Finset.sum_congr rfl; intro v1 _
    apply Finset.sum_congr rfl; intro v2 _
    rw [← Finset.sum_mul, diagF2]
    ring
  rw [hf2]
  refine (sum_clamp2_Ico (Ico 1 (n1 + 1)) (Ico 1 (n2 + 1)) 1 12 1 2
    (fun v1 v2 => min (v1 + v2) 11) (fun _ _ => 1)
    (fun v1 hv1 v2 hv2 => by rw [Finset.mem_Ico] at hv1 hv2 ⊢; omega)
    (fun _ _ _ _ => by simp)
    (diagF2 dig n1 n2) (fun t _ => g t)).trans ?_
  apply Finset.sum_congr rfl; intro t _
  rw [show Ico 1 2 = {1} from rfl, Finset.sum_singleton]
  simp [mul_comm]

private theorem twoTs_off_collapse {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    {q : ℕ} {A1 A2 : Finset (Fin q)} (hd12 : Disjoint A1 A2)
    (cond : Fin 32 → Fin 32 → Prop) [DecidableRel cond] (C0 : ℚ) (M : ℕ → ℕ → ℚ) :
    (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
      if cond ℓ1 ℓ2 then
        ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥(A1 ∪ A2) → LR C,
          if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ∧
             covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) then
            C0 * M (min (hitL (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ℓ1 +
                hitL (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) ℓ1) 8)
              (min (hitL (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ℓ2 +
                hitL (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) ℓ2) 8)
          else 0
      else 0) =
    C0 * ∑ p ∈ Ico 1 9, ∑ r' ∈ Ico 1 9,
      (∑ v1 ∈ Ico 1 (A1.card + 1), ∑ x1 ∈ range (A1.card + 1),
        ∑ v2 ∈ Ico 1 (A2.card + 1), ∑ x2 ∈ range (A2.card + 1),
          if min (v1 + x2) 8 = p ∧ min (x1 + v2) 8 = r' then
            ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
              if cond ℓ1 ℓ2 then (locF dig A1.card ℓ1 ℓ2 v1 x1 : ℚ) * (locF dig A2.card ℓ2 ℓ1 v2 x2 : ℚ) else 0
          else 0) * M p r' := by
  set n1 := A1.card
  set n2 := A2.card
  have hpair : ∀ ℓ1 ℓ2 : Fin 32,
      (if cond ℓ1 ℓ2 then
        ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥(A1 ∪ A2) → LR C,
          if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ∧
             covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) then
            C0 * M (min (hitL (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ℓ1 +
                hitL (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) ℓ1) 8)
              (min (hitL (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ℓ2 +
                hitL (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) ℓ2) 8)
          else 0
      else 0) =
      C0 * ∑ v1 ∈ Ico 1 (n1 + 1), ∑ x1 ∈ range (n1 + 1),
        ∑ v2 ∈ Ico 1 (n2 + 1), ∑ x2 ∈ range (n2 + 1),
          if cond ℓ1 ℓ2 then
            (locF dig n1 ℓ1 ℓ2 v1 x1 : ℚ) * (locF dig n2 ℓ2 ℓ1 v2 x2 : ℚ) *
              M (min (v1 + x2) 8) (min (x1 + v2) 8)
          else 0 := by
    intro ℓ1 ℓ2
    by_cases hc : cond ℓ1 ℓ2
    · rw [if_pos hc]
      simp_rw [if_pos hc]
      have hsub : ∀ e1 e2 : C,
          (∑ y_U : ↥(A1 ∪ A2) → LR C,
            if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ∧
               covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) then
              C0 * M (min (hitL (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ℓ1 +
                  hitL (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) ℓ1) 8)
                (min (hitL (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ℓ2 +
                  hitL (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) ℓ2) 8)
            else 0) =
          ∑ y1 : ↥A1 → LR C, ∑ y2 : ↥A2 → LR C,
            if covAll dig (ℓ1, e1) y1 ∧ covAll dig (ℓ2, e2) y2 then
              C0 * M (min (hitL y1 ℓ1 + hitL y2 ℓ1) 8) (min (hitL y1 ℓ2 + hitL y2 ℓ2) 8)
            else 0 := by
        intro e1 e2
        rw [← Equiv.sum_comp (splitSub hd12 (LR C)).symm, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro y1 _
        apply Finset.sum_congr rfl; intro y2 _
        have hL1 : (fun a : A1 => (splitSub hd12 (LR C)).symm (y1, y2) ⟨a.1, subset_union_left a.2⟩) = y1 :=
          funext fun a => by simp [splitSub, a.2]
        have hL2 : (fun a : A2 => (splitSub hd12 (LR C)).symm (y1, y2) ⟨a.1, subset_union_right a.2⟩) = y2 :=
          funext fun a => by
            have hna1 : a.1 ∉ A1 := fun ha1 => Finset.disjoint_left.1 hd12 ha1 a.2
            simp [splitSub, hna1]
        rw [hL1, hL2]
      have hcomm :
          (∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥(A1 ∪ A2) → LR C,
            if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ∧
               covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) then
              C0 * M (min (hitL (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ℓ1 +
                  hitL (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) ℓ1) 8)
                (min (hitL (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ℓ2 +
                  hitL (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) ℓ2) 8)
            else 0) =
          ∑ y1 : C × (↥A1 → LR C),
            if covAll dig (ℓ1, y1.1) y1.2 then
              ∑ y2 : C × (↥A2 → LR C),
                if covAll dig (ℓ2, y2.1) y2.2 then
                  C0 * M (min (hitL y1.2 ℓ1 + hitL y2.2 ℓ1) 8) (min (hitL y1.2 ℓ2 + hitL y2.2 ℓ2) 8)
                else 0
            else 0 := by
        simp_rw [hsub]
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro e1 _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro y1 _
        rw [Fintype.sum_prod_type]
        by_cases hc1 : covAll dig (ℓ1, e1) y1
        · simp only [hc1, true_and, ↓reduceIte]
        · simp only [hc1, false_and, ↓reduceIte, Finset.sum_const_zero]
      rw [hcomm]
      have h2 : ∀ y1 : C × (↥A1 → LR C),
          (∑ y2 : C × (↥A2 → LR C), if covAll dig (ℓ2, y2.1) y2.2 then
            C0 * M (min (hitL y1.2 ℓ1 + hitL y2.2 ℓ1) 8) (min (hitL y1.2 ℓ2 + hitL y2.2 ℓ2) 8) else 0) =
          ∑ v2 ∈ range (n2 + 1), ∑ x2 ∈ range (n2 + 1),
            (C0 * M (min (hitL y1.2 ℓ1 + x2) 8) (min (hitL y1.2 ℓ2 + v2) 8)) *
              (locF dig n2 ℓ2 ℓ1 v2 x2 : ℚ) :=
        fun y1 => locF_sum dig n2 (Fintype.card_coe A2) ℓ2 ℓ1
          (fun v2 x2 => C0 * M (min (hitL y1.2 ℓ1 + x2) 8) (min (hitL y1.2 ℓ2 + v2) 8))
      have h1 :
          (∑ y1 : C × (↥A1 → LR C), if covAll dig (ℓ1, y1.1) y1.2 then
            ∑ y2 : C × (↥A2 → LR C), if covAll dig (ℓ2, y2.1) y2.2 then
              C0 * M (min (hitL y1.2 ℓ1 + hitL y2.2 ℓ1) 8) (min (hitL y1.2 ℓ2 + hitL y2.2 ℓ2) 8) else 0 else 0) =
          ∑ y1 : C × (↥A1 → LR C), if covAll dig (ℓ1, y1.1) y1.2 then
            ∑ v2 ∈ range (n2 + 1), ∑ x2 ∈ range (n2 + 1),
              (C0 * M (min (hitL y1.2 ℓ1 + x2) 8) (min (hitL y1.2 ℓ2 + v2) 8)) *
                (locF dig n2 ℓ2 ℓ1 v2 x2 : ℚ) else 0 := by
        apply Finset.sum_congr rfl; intro y1 _; split_ifs <;> simp [h2]
      rw [h1, locF_sum dig n1 (Fintype.card_coe A1) ℓ1 ℓ2
        (fun v1 x1 => ∑ v2 ∈ range (n2 + 1), ∑ x2 ∈ range (n2 + 1),
          (C0 * M (min (v1 + x2) 8) (min (x1 + v2) 8)) * (locF dig n2 ℓ2 ℓ1 v2 x2 : ℚ))]
      rw [Finset.mul_sum, split_range_Ico n1 _ (by
        simp only [locF_zero_left, Nat.cast_zero, mul_zero, Finset.sum_const_zero])]
      apply Finset.sum_congr rfl; intro v1 _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x1 _
      rw [Finset.sum_mul, split_range_Ico n2 _ (by
        simp only [locF_zero_left, Nat.cast_zero, mul_zero, Finset.sum_const_zero, zero_mul])]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro v2 _
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x2 _
      ring
    · rw [if_neg hc]; simp [if_neg hc]
  simp_rw [hpair, ← Finset.mul_sum]
  congr 1
  have hswap_all : ∀ f : Fin 32 → Fin 32 → ℕ → ℕ → ℕ → ℕ → ℚ,
      (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ v1 ∈ Ico 1 (n1 + 1), ∑ x1 ∈ range (n1 + 1),
        ∑ v2 ∈ Ico 1 (n2 + 1), ∑ x2 ∈ range (n2 + 1), f ℓ1 ℓ2 v1 x1 v2 x2) =
      ∑ v1 ∈ Ico 1 (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1), ∑ x2 ∈ range (n2 + 1),
        ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, f ℓ1 ℓ2 v1 x1 v2 x2 := by
    intro f
    have s1 : ∀ ℓ1 : Fin 32,
        (∑ ℓ2 : Fin 32, ∑ v1 ∈ Ico 1 (n1 + 1), ∑ x1 ∈ range (n1 + 1),
          ∑ v2 ∈ Ico 1 (n2 + 1), ∑ x2 ∈ range (n2 + 1), f ℓ1 ℓ2 v1 x1 v2 x2) =
        ∑ v1 ∈ Ico 1 (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1), ∑ x2 ∈ range (n2 + 1),
          ∑ ℓ2 : Fin 32, f ℓ1 ℓ2 v1 x1 v2 x2 := by
      intro ℓ1
      rw [sum_pull2 Finset.univ (Ico 1 (n1 + 1)) (range (n1 + 1)) _]
      apply Finset.sum_congr rfl; intro v1 _
      apply Finset.sum_congr rfl; intro x1 _
      exact sum_pull2 Finset.univ (Ico 1 (n2 + 1)) (range (n2 + 1)) _
    simp_rw [s1]
    rw [sum_pull2 (Finset.univ : Finset (Fin 32)) (Ico 1 (n1 + 1)) (range (n1 + 1)) _]
    apply Finset.sum_congr rfl; intro v1 _
    apply Finset.sum_congr rfl; intro x1 _
    exact sum_pull2 (Finset.univ : Finset (Fin 32)) (Ico 1 (n2 + 1)) (range (n2 + 1)) _
  rw [hswap_all]
  let W : ℕ → ℕ → ℕ → ℕ → ℚ := fun v1 x1 v2 x2 =>
    ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
      if cond ℓ1 ℓ2 then (locF dig n1 ℓ1 ℓ2 v1 x1 : ℚ) * (locF dig n2 ℓ2 ℓ1 v2 x2 : ℚ) else 0
  have hpull :
      (∑ v1 ∈ Ico 1 (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1), ∑ x2 ∈ range (n2 + 1),
        ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
          if cond ℓ1 ℓ2 then (locF dig n1 ℓ1 ℓ2 v1 x1 : ℚ) * (locF dig n2 ℓ2 ℓ1 v2 x2 : ℚ) *
            M (min (v1 + x2) 8) (min (x1 + v2) 8) else 0) =
      ∑ v1 ∈ Ico 1 (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1), ∑ x2 ∈ range (n2 + 1),
        M (min (v1 + x2) 8) (min (x1 + v2) 8) * W v1 x1 v2 x2 := by
    apply Finset.sum_congr rfl; intro v1 _
    apply Finset.sum_congr rfl; intro x1 _
    apply Finset.sum_congr rfl; intro v2 _
    apply Finset.sum_congr rfl; intro x2 _
    dsimp only [W]
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ℓ1 _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ℓ2 _
    split_ifs <;> simp [mul_comm]
  rw [hpull]
  refine (sum_clamp4_Ico (Ico 1 (n1 + 1)) (range (n1 + 1)) (Ico 1 (n2 + 1)) (range (n2 + 1))
    1 9 1 9 (fun v1 _ _ x2 => min (v1 + x2) 8) (fun _ x1 v2 _ => min (x1 + v2) 8)
    (fun v1 hv1 _ _ _ _ _ _ => by rw [Finset.mem_Ico] at hv1 ⊢; omega)
    (fun _ _ _ _ v2 hv2 _ _ => by rw [Finset.mem_Ico] at hv2 ⊢; omega)
    W (fun p r' => M p r')).trans ?_
  apply Finset.sum_congr rfl; intro p _
  apply Finset.sum_congr rfl; intro r' _
  ring

private theorem epv_twoTs_core_ordered {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    {q r : ℕ} (hTK : TKSound dig) {K : ℚ} (hK : 0 ≤ K)
    {gs : ℕ → ℚ} (hgs_nn : ∀ x, 0 ≤ gs x) (hgs_cl : Clamped1 11 gs) (hgs_m : Mono1Upto q gs)
    {gts gtd : ℕ → ℕ → ℚ}
    (hgts_nn : ∀ x y, 0 ≤ gts x y) (hgts_cl : Clamped2 8 gts) (hgts_sk : Skew2Upto q gts)
    (hgtd_nn : ∀ x y, 0 ≤ gtd x y) (hgtd_cl : Clamped2 8 gtd) (hgtd_sk : Skew2Upto q gtd)
    (hNextS : NextLayerVs dig q r K gs) (hNextTs : NextLayerVts dig q r K gts)
    (hNextTd : NextLayerVtd dig q r K gtd)
    {A1 A2 : Finset (Fin q)} (hn1 : 1 ≤ A1.card) (h12 : A1.card ≤ A2.card) (h72 : A2.card ≤ 7)
    (g : Fin 4) {dist : Fin q → Fin 4 → ℚ} (hV : ValidTs q A1 A2 g dist) :
    EPV dig q (r + 1) g g A1 A2 dist ≤
      (32 * (Fintype.card C : ℚ)) ^ (q + 2) * K /
        (128 * 32 ^ (A1.card + A2.card) * scB96 ^ 2 * 128 ^ (q - (A1.card + A2.card))) *
        fTwoTs (q - (A1.card + A2.card)) A1.card A2.card gs gts gtd := by
  by_cases hC0 : IsEmpty C
  · rw [epv_eq_zero_of_isEmpty_C]
    have hf := fTwoTs_nonneg (q - (A1.card + A2.card)) A1.card A2.card hgs_nn hgts_nn hgtd_nn
    have hs := scB96_pos
    positivity
  rw [not_isEmpty_iff] at hC0
  have hC : (0 : ℚ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hsB := scB96_pos
  have hd12 : Disjoint A1 A2 := hV.1
  set U := A1 ∪ A2
  set n1 := A1.card
  set n2 := A2.card
  have hU_card : U.card = n1 + n2 := Finset.card_union_of_disjoint hd12
  have hnq : n1 + n2 ≤ q := by rw [← hU_card]; exact (Finset.card_le_univ U).trans_eq (Fintype.card_fin q)
  have hcU : Uᶜ.card = q - (n1 + n2) := by rw [card_compl_fin U, hU_card]
  have hclean : ∀ a ∈ Uᶜ, dist a g ≤ 1 / 4 := fun a ha => hV.2.2.2.2 a (Finset.mem_compl.mp ha)
  have hdet : ∀ a : ↥U, dist a.1 = detDist g := fun a => by
    rcases Finset.mem_union.1 a.2 with h1 | h2
    · exact hV.2.2.1 a.1 h1
    · exact hV.2.2.2.1 a.1 h2
  let P : Fin 32 → Fin 32 → C → C → (↥U → LR C) → Prop :=
    fun ℓ1 ℓ2 e1 e2 y_U =>
      covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ∧
      covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩)
  have hunf := epv_unfold_splitU_le dig (r := r) g g A1 A2 U P (fun ℓc1 ℓc2 y hc => hc) hV.2.1 (fun _ => g) hdet
  have hsplit_P : ∀ (ℓ1 ℓ2 : Fin 32) (e1 e2 : C) (k : ↥U → Fin 4) (y_U : ↥U → LR C),
      P ℓ1 ℓ2 e1 e2 (rotLREquiv ℓ1 ℓ2 k y_U) ↔ P ℓ1 ℓ2 e1 e2 y_U := by
    intro ℓ1 ℓ2 e1 e2 k y_U
    simp only [P, rotLREquiv, Equiv.coe_fn_mk]
    rw [rotLR_cov1 dig ℓ1 ℓ2 e1 (fun a : A1 => k ⟨a.1, subset_union_left a.2⟩)
          (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩),
      rotLR_cov2 dig ℓ1 ℓ2 e2 (fun a : A2 => k ⟨a.1, subset_union_right a.2⟩)
        (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩)]
  have hV_rot : ∀ (ℓ1 ℓ2 : Fin 32) (e1 e2 : C)
      (F : (↥U → LR C) → ℚ),
      (∑ y_U : ↥U → LR C, if P ℓ1 ℓ2 e1 e2 y_U then F y_U else 0) =
      ∑ y_U : ↥U → LR C, if P ℓ1 ℓ2 e1 e2 y_U then
        (1 / 4 : ℚ) ^ U.card * ∑ k : ↥U → Fin 4, F (rotLREquiv ℓ1 ℓ2 k y_U) else 0 := by
    intro ℓ1 ℓ2 e1 e2 F
    have hk : ∀ k : ↥U → Fin 4,
        (∑ y_U : ↥U → LR C, if P ℓ1 ℓ2 e1 e2 (rotLREquiv ℓ1 ℓ2 k y_U) then F (rotLREquiv ℓ1 ℓ2 k y_U) else 0) =
        ∑ y_U : ↥U → LR C, if P ℓ1 ℓ2 e1 e2 y_U then F y_U else 0 :=
      fun k => Fintype.sum_equiv (rotLREquiv ℓ1 ℓ2 k) _ _ (fun _ => rfl)
    calc (∑ y_U : ↥U → LR C, if P ℓ1 ℓ2 e1 e2 y_U then F y_U else 0)
        = (1 / 4 : ℚ) ^ U.card * ∑ k : ↥U → Fin 4,
            ∑ y_U : ↥U → LR C, if P ℓ1 ℓ2 e1 e2 y_U then F y_U else 0 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
              Fintype.card_fin, nsmul_eq_mul, one_div, inv_pow, ← mul_assoc]
            have h4 : (4 : ℚ) ^ U.card ≠ 0 := by positivity
            push_cast
            rw [inv_mul_cancel₀ h4, one_mul]
      _ = (1 / 4 : ℚ) ^ U.card * ∑ k : ↥U → Fin 4,
            ∑ y_U : ↥U → LR C, if P ℓ1 ℓ2 e1 e2 (rotLREquiv ℓ1 ℓ2 k y_U) then F (rotLREquiv ℓ1 ℓ2 k y_U) else 0 := by
            congr 1; apply Finset.sum_congr rfl; intro k _; exact (hk k).symm
      _ = _ := by
            conv_lhs =>
              rw [Finset.mul_sum]
              arg 2; ext k; rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro y_U _
            rw [← Finset.mul_sum]
            by_cases hp : P ℓ1 ℓ2 e1 e2 y_U
            · rw [if_pos hp]; apply congrArg ((1 / 4 : ℚ) ^ U.card * ·)
              apply Finset.sum_congr rfl; intro k _; rw [if_pos ((hsplit_P ℓ1 ℓ2 e1 e2 k y_U).2 hp)]
            · rw [if_neg hp]; apply mul_eq_zero_of_right
              exact Finset.sum_eq_zero fun k _ => if_neg (mt (hsplit_P ℓ1 ℓ2 e1 e2 k y_U).1 hp)
  let bodyU : Fin 32 → Fin 32 → (↥U → LR C) → ℚ := fun ℓ1 ℓ2 y_U =>
    ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
      ∑ y_s : ↥Uᶜ → LR C,
        let V1 := hitU U y_U (fun _ => g) ℓ1 g
        let V2 := hitU U y_U (fun _ => g) ℓ2 g
        let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
        let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g
        let d' : Fin q → Fin 4 → ℚ := fun a =>
          if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
          else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
        EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d'
  have hpeel :
      (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C,
        if P ℓ1 ℓ2 e1 e2 y_U then
          ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
            ∑ y_s : ↥Uᶜ → LR C,
              let V1 := hitU U y_U (fun _ => g) ℓ1 g
              let V2 := hitU U y_U (fun _ => g) ℓ2 g
              let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
              let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g
              let d' : Fin q → Fin 4 → ℚ := fun a =>
                if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
                else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
              EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d'
        else 0) ≤
      ((Fintype.card C : ℚ) ^ (q - (n1 + n2)) * (1 / 4 : ℚ) ^ (q - (n1 + n2)) * K) *
        ((∑ t ∈ Ico 1 12,
           (∑ v1 ∈ Ico 1 (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1),
             if min (v1 + v2) 11 = t then diagF2 dig n1 n2 v1 v2 else 0) * (op1 127)^[q - (n1 + n2)] gs t) +
         (∑ p ∈ Ico 1 9, ∑ r' ∈ Ico 1 9,
           (∑ v1 ∈ Ico 1 (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1), ∑ x2 ∈ range (n2 + 1),
             if min (v1 + x2) 8 = p ∧ min (x1 + v2) 8 = r' then offF2_ts dig n1 n2 v1 x1 v2 x2 else 0) *
             (op2 126)^[q - (n1 + n2)] gts p r') +
         (∑ p ∈ Ico 1 9, ∑ r' ∈ Ico 1 9,
           (∑ v1 ∈ Ico 1 (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1), ∑ x2 ∈ range (n2 + 1),
             if min (v1 + x2) 8 = p ∧ min (x1 + v2) 8 = r' then offF2_td dig n1 n2 v1 x1 v2 x2 else 0) *
             (op2 126)^[q - (n1 + n2)] gtd p r')) := by
    rw [split_32_pairs]
    set C0 : ℚ := (Fintype.card C : ℚ) ^ (q - (n1 + n2)) * (1 / 4 : ℚ) ^ (q - (n1 + n2)) * K
    have hdiag :
        (∑ ℓ : Fin 32, ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C,
          if P ℓ ℓ e1 e2 y_U then bodyU ℓ ℓ y_U else 0) ≤
        C0 * ∑ t ∈ Ico 1 12,
          (∑ v1 ∈ Ico 1 (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1),
            if min (v1 + v2) 11 = t then diagF2 dig n1 n2 v1 v2 else 0) * (op1 127)^[q - (n1 + n2)] gs t := by
      have hb :
          (∑ ℓ : Fin 32, ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C,
            if P ℓ ℓ e1 e2 y_U then bodyU ℓ ℓ y_U else 0) ≤
          ∑ ℓ : Fin 32, ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C,
            if P ℓ ℓ e1 e2 y_U then
              C0 * (op1 127)^[q - (n1 + n2)] gs (min (hitL (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ℓ +
                hitL (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) ℓ) 11)
            else 0 := by
        apply Finset.sum_le_sum; intro ℓ _
        apply Finset.sum_le_sum; intro e1 _
        apply Finset.sum_le_sum; intro e2 _
        rw [hV_rot ℓ ℓ e1 e2 (bodyU ℓ ℓ)]
        apply Finset.sum_le_sum; intro y_U _
        split_ifs with hp
        · refine (peel_rotLR_same_of_out dig g ℓ U hV.2.1 hK hgs_nn hgs_cl hNextS y_U).trans ?_
          have hcard_eq : (hitU U y_U (fun _ => g) ℓ g).card =
              hitL (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ℓ +
              hitL (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) ℓ :=
            hitU_union_card_const subset_union_left subset_union_right hd12 y_U g ℓ
          have hle_q : (hitU U y_U (fun _ => g) ℓ g).card + Uᶜ.card ≤ q := by
            rw [hcard_eq, hcU]
            have h1 := hitL_le (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ℓ
            have h2 := hitL_le (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) ℓ
            simp only [Fintype.card_coe] at h1 h2; omega
          have hout := outFold_same_le_upto g ℓ hV.2.1 Uᶜ hclean hgs_m _ hle_q
          rw [hcU, hcard_eq] at hout ⊢
          rw [outFold_mul_const g g ℓ ℓ dist Uᶜ K (fun a _ => gs a) _ _,
            opA_iter_clamped (a := 127) (b := 1) hgs_cl (q - (n1 + n2))]
          refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hout hK) (by positivity)).trans (le_of_eq ?_)
          dsimp only [C0]; ring
        · exact le_rfl
      exact hb.trans (le_of_eq (twoTs_diag_collapse dig hd12 C0 ((op1 127)^[q - (n1 + n2)] gs)))
    have hts :
        (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
          if ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val then
            ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C, if P ℓ1 ℓ2 e1 e2 y_U then bodyU ℓ1 ℓ2 y_U else 0
          else 0) ≤
        C0 * ∑ p ∈ Ico 1 9, ∑ r' ∈ Ico 1 9,
          (∑ v1 ∈ Ico 1 (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1), ∑ x2 ∈ range (n2 + 1),
            if min (v1 + x2) 8 = p ∧ min (x1 + v2) 8 = r' then offF2_ts dig n1 n2 v1 x1 v2 x2 else 0) *
            (op2 126)^[q - (n1 + n2)] gts p r' := by
      have hb :
          (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
            if ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val then
              ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C, if P ℓ1 ℓ2 e1 e2 y_U then bodyU ℓ1 ℓ2 y_U else 0
            else 0) ≤
          ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
            if ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val then
              ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C,
                if P ℓ1 ℓ2 e1 e2 y_U then
                  C0 * (op2 126)^[q - (n1 + n2)] gts
                    (min (hitL (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ℓ1 +
                      hitL (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) ℓ1) 8)
                    (min (hitL (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ℓ2 +
                      hitL (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) ℓ2) 8)
                else 0
            else 0 := by
        apply Finset.sum_le_sum; intro ℓ1 _; apply Finset.sum_le_sum; intro ℓ2 _
        split_ifs with hc
        · apply Finset.sum_le_sum; intro e1 _; apply Finset.sum_le_sum; intro e2 _
          rw [hV_rot ℓ1 ℓ2 e1 e2 (bodyU ℓ1 ℓ2)]
          apply Finset.sum_le_sum; intro y_U _
          split_ifs with hp
          · refine (peel_rotLR_ts_of_out dig g hc.1 hc.2 U hV.2.1 hK hgts_nn hgts_cl hNextTs y_U).trans ?_
            have hc1 : (hitU U y_U (fun _ => g) ℓ1 g).card =
                hitL (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ℓ1 +
                hitL (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) ℓ1 :=
              hitU_union_card_const subset_union_left subset_union_right hd12 y_U g ℓ1
            have hc2 : (hitU U y_U (fun _ => g) ℓ2 g).card =
                hitL (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ℓ2 +
                hitL (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) ℓ2 :=
              hitU_union_card_const subset_union_left subset_union_right hd12 y_U g ℓ2
            have hle_q : (hitU U y_U (fun _ => g) ℓ1 g).card +
                (hitU U y_U (fun _ => g) ℓ2 g).card + Uᶜ.card ≤ q := by
              rw [hc1, hc2, hcU]
              have h1 := hitL_two_le_sub (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ℓ1 ℓ2 hc.1
              have h2 := hitL_two_le_sub (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) ℓ1 ℓ2 hc.1
              simp only [Fintype.card_coe] at h1 h2; omega
            have hout := outFold_ts_le_upto g hc.1 hV.2.1 Uᶜ hclean hgts_sk _ _ hle_q
            rw [hcU, hc1, hc2] at hout ⊢
            rw [outFold_mul_const g g ℓ1 ℓ2 dist Uᶜ K gts _ _,
              opB_iter_clamped (a := 126) (b1 := 1) (b2 := 1) hgts_cl (q - (n1 + n2))]
            refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hout hK) (by positivity)).trans (le_of_eq ?_)
            dsimp only [C0]; ring
          · exact le_rfl
        · exact le_rfl
      refine hb.trans (le_of_eq ?_)
      rw [twoTs_off_collapse dig hd12 (fun ℓ1 ℓ2 => ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val) C0
        ((op2 126)^[q - (n1 + n2)] gts)]
      rfl
    have htd :
        (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
          if grp ℓ1.val ≠ grp ℓ2.val then
            ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C, if P ℓ1 ℓ2 e1 e2 y_U then bodyU ℓ1 ℓ2 y_U else 0
          else 0) ≤
        C0 * ∑ p ∈ Ico 1 9, ∑ r' ∈ Ico 1 9,
          (∑ v1 ∈ Ico 1 (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1), ∑ x2 ∈ range (n2 + 1),
            if min (v1 + x2) 8 = p ∧ min (x1 + v2) 8 = r' then offF2_td dig n1 n2 v1 x1 v2 x2 else 0) *
            (op2 126)^[q - (n1 + n2)] gtd p r' := by
      have hb :
          (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
            if grp ℓ1.val ≠ grp ℓ2.val then
              ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C, if P ℓ1 ℓ2 e1 e2 y_U then bodyU ℓ1 ℓ2 y_U else 0
            else 0) ≤
          ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
            if grp ℓ1.val ≠ grp ℓ2.val then
              ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C,
                if P ℓ1 ℓ2 e1 e2 y_U then
                  C0 * (op2 126)^[q - (n1 + n2)] gtd
                    (min (hitL (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ℓ1 +
                      hitL (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) ℓ1) 8)
                    (min (hitL (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ℓ2 +
                      hitL (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) ℓ2) 8)
                else 0
            else 0 := by
        apply Finset.sum_le_sum; intro ℓ1 _; apply Finset.sum_le_sum; intro ℓ2 _
        split_ifs with hc
        · have hne : ℓ1 ≠ ℓ2 := fun h => hc (congrArg (fun x : Fin 32 => grp x.val) h)
          apply Finset.sum_le_sum; intro e1 _; apply Finset.sum_le_sum; intro e2 _
          apply Finset.sum_le_sum; intro y_U _
          split_ifs with hp
          · have hc1 : (hitU U y_U (fun _ => g) ℓ1 g).card =
                hitL (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ℓ1 +
                hitL (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) ℓ1 :=
              hitU_union_card_const subset_union_left subset_union_right hd12 y_U g ℓ1
            have hc2 : (hitU U y_U (fun _ => g) ℓ2 g).card =
                hitL (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ℓ2 +
                hitL (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) ℓ2 :=
              hitU_union_card_const subset_union_left subset_union_right hd12 y_U g ℓ2
            have hpos1 : 1 ≤ hitL (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ℓ1 :=
              hitL_pos_of_covAll_sub dig ℓ1 e1 _ hp.1
            have hpos2 : 1 ≤ hitL (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) ℓ2 :=
              hitL_pos_of_covAll_sub dig ℓ2 e2 _ hp.2
            have hDK : U.card - ((hitU U y_U (fun _ => g) ℓ1 g).card +
                (hitU U y_U (fun _ => g) ℓ2 g).card) ≤ 12 := by
              rw [hU_card, hc1, hc2]; omega
            refine (peel_ts_to_td_of_out dig g hc U hV.2.1 hK hgtd_nn hgtd_cl hNextTd y_U hDK).trans ?_
            have hle_q : (hitU U y_U (fun _ => g) ℓ1 g).card +
                (hitU U y_U (fun _ => g) ℓ2 g).card + Uᶜ.card ≤ q := by
              rw [hc1, hc2, hcU]
              have h1 := hitL_two_le_sub (fun a : A1 => y_U ⟨a.1, subset_union_left a.2⟩) ℓ1 ℓ2 hne
              have h2 := hitL_two_le_sub (fun a : A2 => y_U ⟨a.1, subset_union_right a.2⟩) ℓ1 ℓ2 hne
              simp only [Fintype.card_coe] at h1 h2; omega
            have hout := outFold_ts_le_upto g hne hV.2.1 Uᶜ hclean hgtd_sk _ _ hle_q
            rw [hcU, hc1, hc2] at hout ⊢
            rw [outFold_mul_const g g ℓ1 ℓ2 dist Uᶜ K gtd _ _,
              opB_iter_clamped (a := 126) (b1 := 1) (b2 := 1) hgtd_cl (q - (n1 + n2))]
            refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hout hK) (by positivity)).trans (le_of_eq ?_)
            dsimp only [C0]; ring
          · exact le_rfl
        · exact le_rfl
      refine hb.trans (le_of_eq ?_)
      rw [twoTs_off_collapse dig hd12 (fun ℓ1 ℓ2 => grp ℓ1.val ≠ grp ℓ2.val) C0
        ((op2 126)^[q - (n1 + n2)] gtd)]
      rfl
    refine (add_le_add (add_le_add hdiag hts) htd).trans (le_of_eq ?_)
    dsimp only [C0]; ring
  have htk :
      ((∑ t ∈ Ico 1 12,
         (∑ v1 ∈ Ico 1 (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1),
           if min (v1 + v2) 11 = t then diagF2 dig n1 n2 v1 v2 else 0) * (op1 127)^[q - (n1 + n2)] gs t) +
       (∑ p ∈ Ico 1 9, ∑ r' ∈ Ico 1 9,
         (∑ v1 ∈ Ico 1 (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1), ∑ x2 ∈ range (n2 + 1),
           if min (v1 + x2) 8 = p ∧ min (x1 + v2) 8 = r' then offF2_ts dig n1 n2 v1 x1 v2 x2 else 0) *
           (op2 126)^[q - (n1 + n2)] gts p r') +
       (∑ p ∈ Ico 1 9, ∑ r' ∈ Ico 1 9,
         (∑ v1 ∈ Ico 1 (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1), ∑ x2 ∈ range (n2 + 1),
           if min (v1 + x2) 8 = p ∧ min (x1 + v2) 8 = r' then offF2_td dig n1 n2 v1 x1 v2 x2 else 0) *
           (op2 126)^[q - (n1 + n2)] gtd p r')) ≤
      (8 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) / scB96 ^ 2) *
        fTwoTs (q - (n1 + n2)) n1 n2 gs gts gtd := by
    have hm' :
        (∑ t ∈ Ico 1 12,
          (∑ v1 ∈ Ico 1 (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1),
            if min (v1 + v2) 11 = t then diagF2 dig n1 n2 v1 v2 else 0) * (op1 127)^[q - (n1 + n2)] gs t) ≤
        (8 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) / scB96 ^ 2) *
          ∑ t ∈ Ico 1 12, kM n1 n2 t * (op1 127)^[q - (n1 + n2)] gs t := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro t ht
      rw [Finset.mem_Ico] at ht
      have h1 := hTK.hM n1 hn1 (by omega) n2 h12 h72 t ht.1 (by omega)
      have hkm : kM n1 n2 t = kM_tri n1 n2 t := if_pos h12
      have h2 : (∑ v1 ∈ Ico 1 (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1),
            if min (v1 + v2) 11 = t then diagF2 dig n1 n2 v1 v2 else 0) ≤
          8 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) / scB96 ^ 2 * kM n1 n2 t := by
        rw [hkm, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hsB 2)]; linarith
      have hop : 0 ≤ (op1 127)^[q - (n1 + n2)] gs t := op1_iter_nonneg 127 (by norm_num) hgs_nn _ _
      calc _ ≤ (8 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) / scB96 ^ 2 * kM n1 n2 t) *
              (op1 127)^[q - (n1 + n2)] gs t := mul_le_mul_of_nonneg_right h2 hop
        _ = _ := by ring
    have hts' :
        (∑ p ∈ Ico 1 9, ∑ r' ∈ Ico 1 9,
          (∑ v1 ∈ Ico 1 (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1), ∑ x2 ∈ range (n2 + 1),
            if min (v1 + x2) 8 = p ∧ min (x1 + v2) 8 = r' then offF2_ts dig n1 n2 v1 x1 v2 x2 else 0) *
            (op2 126)^[q - (n1 + n2)] gts p r') ≤
        (8 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) / scB96 ^ 2) *
          ∑ p ∈ Ico 1 9, ∑ r' ∈ Ico 1 9, kXts n1 n2 p r' * (op2 126)^[q - (n1 + n2)] gts p r' := by
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro p hp
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro r' hr'
      rw [Finset.mem_Ico] at hp hr'
      have h1 := hTK.hXts n1 hn1 (by omega) n2 h12 h72 p hp.1 (by omega) r' hr'.1 (by omega)
      have hkx : kXts n1 n2 p r' = kXts_tri n1 n2 p r' := if_pos h12
      have h2 : (∑ v1 ∈ Ico 1 (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1), ∑ x2 ∈ range (n2 + 1),
            if min (v1 + x2) 8 = p ∧ min (x1 + v2) 8 = r' then offF2_ts dig n1 n2 v1 x1 v2 x2 else 0) ≤
          8 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) / scB96 ^ 2 * kXts n1 n2 p r' := by
        rw [hkx, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hsB 2)]; linarith
      have hop : 0 ≤ (op2 126)^[q - (n1 + n2)] gts p r' := op2_iter_nonneg 126 (by norm_num) hgts_nn _ _ _
      calc _ ≤ (8 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) / scB96 ^ 2 * kXts n1 n2 p r') *
              (op2 126)^[q - (n1 + n2)] gts p r' := mul_le_mul_of_nonneg_right h2 hop
        _ = _ := by ring
    have htd' :
        (∑ p ∈ Ico 1 9, ∑ r' ∈ Ico 1 9,
          (∑ v1 ∈ Ico 1 (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1), ∑ x2 ∈ range (n2 + 1),
            if min (v1 + x2) 8 = p ∧ min (x1 + v2) 8 = r' then offF2_td dig n1 n2 v1 x1 v2 x2 else 0) *
            (op2 126)^[q - (n1 + n2)] gtd p r') ≤
        (8 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) / scB96 ^ 2) *
          ∑ p ∈ Ico 1 9, ∑ r' ∈ Ico 1 9, kXtd n1 n2 p r' * (op2 126)^[q - (n1 + n2)] gtd p r' := by
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro p hp
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro r' hr'
      rw [Finset.mem_Ico] at hp hr'
      have h1 := hTK.hXtd n1 hn1 (by omega) n2 h12 h72 p hp.1 (by omega) r' hr'.1 (by omega)
      have hkx : kXtd n1 n2 p r' = kXtd_tri n1 n2 p r' := if_pos h12
      have h2 : (∑ v1 ∈ Ico 1 (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1), ∑ x2 ∈ range (n2 + 1),
            if min (v1 + x2) 8 = p ∧ min (x1 + v2) 8 = r' then offF2_td dig n1 n2 v1 x1 v2 x2 else 0) ≤
          8 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) / scB96 ^ 2 * kXtd n1 n2 p r' := by
        rw [hkx, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hsB 2)]; linarith
      have hop : 0 ≤ (op2 126)^[q - (n1 + n2)] gtd p r' := op2_iter_nonneg 126 (by norm_num) hgtd_nn _ _ _
      calc _ ≤ (8 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) / scB96 ^ 2 * kXtd n1 n2 p r') *
              (op2 126)^[q - (n1 + n2)] gtd p r' := mul_le_mul_of_nonneg_right h2 hop
        _ = _ := by ring
    refine (add_le_add (add_le_add hm' hts') htd').trans (le_of_eq ?_)
    rw [fTwoTs, ← mul_add, ← mul_add]
    congr 1
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro p _
    rw [← Finset.sum_add_distrib]
  refine (hunf.trans hpeel).trans ?_
  refine (mul_le_mul_of_nonneg_left htk (by positivity)).trans (le_of_eq ?_)
  rw [← mul_assoc, show (Fintype.card C : ℚ) ^ (q - (n1 + n2)) * (1 / 4 : ℚ) ^ (q - (n1 + n2)) * K *
      (8 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) / scB96 ^ 2) =
    ((Fintype.card C : ℚ) ^ (q - (n1 + n2)) * (1 / 4 : ℚ) ^ (q - (n1 + n2)) *
      (8 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) / scB96 ^ 2)) * K by ring,
    alg_128_pair hnq hC hsB]
  ring

/-- **Case `Vts`**: `1 ≤ |A1|, |A2| ≤ 7`, `g1 = g2 = g`. -/
theorem epv_twoTs_le {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    {q r : ℕ} (hTK : TKSound dig) {K : ℚ} (hK : 0 ≤ K)
    {gs : ℕ → ℚ} (hgs_nn : ∀ x, 0 ≤ gs x) (hgs_cl : Clamped1 11 gs) (hgs_m : Mono1Upto q gs)
    {gts gtd : ℕ → ℕ → ℚ}
    (hgts_nn : ∀ x y, 0 ≤ gts x y) (hgts_cl : Clamped2 8 gts) (hgts_sk : Skew2Upto q gts) (hgts_sym : Symm2 gts)
    (hgtd_nn : ∀ x y, 0 ≤ gtd x y) (hgtd_cl : Clamped2 8 gtd) (hgtd_sk : Skew2Upto q gtd) (hgtd_sym : Symm2 gtd)
    (hNextS : NextLayerVs dig q r K gs) (hNextTs : NextLayerVts dig q r K gts)
    (hNextTd : NextLayerVtd dig q r K gtd)
    {A1 A2 : Finset (Fin q)} (hn1 : 1 ≤ A1.card) (h71 : A1.card ≤ 7)
    (hn2 : 1 ≤ A2.card) (h72 : A2.card ≤ 7)
    (g : Fin 4) {dist : Fin q → Fin 4 → ℚ} (hV : ValidTs q A1 A2 g dist) :
    EPV dig q (r + 1) g g A1 A2 dist ≤
      (32 * (Fintype.card C : ℚ)) ^ (q + 2) * K /
        (128 * 32 ^ (A1.card + A2.card) * scB96 ^ 2 * 128 ^ (q - (A1.card + A2.card))) *
        fTwoTs (q - (A1.card + A2.card)) A1.card A2.card gs gts gtd := by
  by_cases h12 : A1.card ≤ A2.card
  · exact epv_twoTs_core_ordered dig hTK hK hgs_nn hgs_cl hgs_m hgts_nn hgts_cl hgts_sk
      hgtd_nn hgtd_cl hgtd_sk hNextS hNextTs hNextTd hn1 h12 h72 g hV
  · have hlt : A2.card < A1.card := Nat.lt_of_not_le h12
    rw [EPV_symm, add_comm A1.card A2.card, ← fTwoTs_symm_of_lt hlt hgts_sym hgtd_sym]
    exact epv_twoTs_core_ordered dig hTK hK hgs_nn hgs_cl hgs_m hgts_nn hgts_cl hgts_sk
      hgtd_nn hgtd_cl hgtd_sk hNextS hNextTs hNextTd hn2 hlt.le h71 g hV.symm

/-! ### 6b. Kernel product helpers and remaining 6 transitions (`Vtd` .. `Fin 16` top) -/

private theorem op2_iter_mul_const (K a : ℚ) (M : ℕ → ℕ → ℚ) :
    ∀ n c1 c2, (op2 a)^[n] (fun u v => K * M u v) c1 c2 = K * (op2 a)^[n] M c1 c2 :=
  fun n c1 c2 => opB_iter_mul_const' K a 1 1 M n c1 c2

private theorem worst30Op_nonneg {M : ℕ → ℕ → ℚ} (hM : ∀ x y, 0 ≤ M x y) (c1 c2 : ℕ) :
    0 ≤ worst30Op M c1 c2 := by
  unfold worst30Op
  have h1 := hM c1 c2
  exact le_trans (by positivity : (0 : ℚ) ≤ 32 * M c1 c2) (le_max_right _ _)

private theorem worst30Op_iter_nonneg {M : ℕ → ℕ → ℚ} (hM : ∀ x y, 0 ≤ M x y) :
    ∀ n c1 c2, 0 ≤ (worst30Op^[n] M) c1 c2
  | 0, c1, c2 => hM c1 c2
  | n + 1, c1, c2 => by
      rw [Function.iterate_succ_apply']
      exact worst30Op_nonneg (fun x y => worst30Op_iter_nonneg hM n x y) c1 c2

private theorem kP11_eq_kS1_mul {n1 n2 p r : ℕ} (h1 : 1 ≤ n1) (h12 : n1 ≤ n2) (h2 : n2 ≤ 7)
    (hp1 : 1 ≤ p) (hpn1 : p ≤ n1) (hr1 : 1 ≤ r) (hrn2 : r ≤ n2) :
    kP11 n1 n2 p r = kS1_1 n1 p * kS1_1 n2 r := by
  unfold kP11 kP11_tri kS1_1
  rw [if_pos h12]
  have hnat : ∀ a b c d : Fin 8,
      1 ≤ a.val → a.val ≤ b.val → 1 ≤ c.val → c.val ≤ a.val → 1 ≤ d.val → d.val ≤ b.val →
      (((Fable.T1.RhoKernelsD180.tkD180_P11_tri.getD (a.val - 1) []).getD (b.val - a.val) []).getD (c.val - 1) []).getD (d.val - 1) 0 =
        (Fable.T1.RhoKernelsD180.tkD180_S1_1.getD a.val []).getD (c.val - 1) 0 *
          (Fable.T1.RhoKernelsD180.tkD180_S1_1.getD b.val []).getD (d.val - 1) 0 := by
    decide
  exact_mod_cast hnat ⟨n1, by omega⟩ ⟨n2, by omega⟩ ⟨p, by omega⟩ ⟨r, by omega⟩
    h1 h12 hp1 hpn1 hr1 hrn2

private theorem kP11_gt_zero {n1 n2 p r : ℕ} (h1 : 1 ≤ n1) (h12 : n1 ≤ n2) (h2 : n2 ≤ 7)
    (hp1 : 1 ≤ p) (hp8 : p < 9) (hr1 : 1 ≤ r) (hr8 : r < 9) (hgt : n1 < p ∨ n2 < r) :
    kP11 n1 n2 p r = 0 := by
  unfold kP11 kP11_tri
  rw [if_pos h12]
  have hnat : ∀ (a b : Fin 8) (c d : Fin 9),
      1 ≤ a.val → a.val ≤ b.val → 1 ≤ c.val → 1 ≤ d.val → (a.val < c.val ∨ b.val < d.val) →
      (((Fable.T1.RhoKernelsD180.tkD180_P11_tri.getD (a.val - 1) []).getD (b.val - a.val) []).getD (c.val - 1) []).getD (d.val - 1) 0 = 0 := by
    decide
  exact_mod_cast hnat ⟨n1, by omega⟩ ⟨n2, by omega⟩ ⟨p, hp8⟩ ⟨r, hr8⟩ h1 h12 hp1 hr1 hgt

private theorem kS1a_1_eq_4_mul {n v : ℕ} (hn : n ≤ 7) (hv : v ≤ 7) :
    kS1a_1 n v = 4 * kS1_1 n v := by
  unfold kS1a_1 kS1_1
  have hnat : ∀ a b : Fin 8,
      (Fable.T1.RhoKernelsD180.tkD180_S1a_1.getD a.val []).getD (b.val - 1) 0 =
        4 * (Fable.T1.RhoKernelsD180.tkD180_S1_1.getD a.val []).getD (b.val - 1) 0 := by
    decide
  exact_mod_cast hnat ⟨n, by omega⟩ ⟨v, by omega⟩

private noncomputable def splitUnionPi {C : Type} {q : ℕ} {A1 A2 : Finset (Fin q)}
    (hd : Disjoint A1 A2) {n1 n2 : ℕ} (hc1 : A1.card = n1) (hc2 : A2.card = n2) :
    (↥(A1 ∪ A2) → LR C) ≃ (Fin n1 → LR C) × (Fin n2 → LR C) :=
  let e1 : ↥A1 ≃ Fin n1 := Fintype.equivFinOfCardEq ((Fintype.card_coe A1).trans hc1)
  let e2 : ↥A2 ≃ Fin n2 := Fintype.equivFinOfCardEq ((Fintype.card_coe A2).trans hc2)
  { toFun := fun f =>
      (fun i => f ⟨(e1.symm i).1, Finset.mem_union_left A2 (e1.symm i).2⟩,
       fun j => f ⟨(e2.symm j).1, Finset.mem_union_right A1 (e2.symm j).2⟩)
    invFun := fun p u =>
      if h : u.1 ∈ A1 then p.1 (e1 ⟨u.1, h⟩)
      else p.2 (e2 ⟨u.1, (Finset.mem_union.1 u.2).resolve_left h⟩)
    left_inv := fun f => by
      funext u
      by_cases hu : u.1 ∈ A1
      · simp [hu]
      · simp [hu]
    right_inv := fun ⟨p1, p2⟩ =>
      Prod.ext
        (funext fun i => by simp [(e1.symm i).2])
        (funext fun j => by
          have hna : (e2.symm j).1 ∉ A1 := Finset.disjoint_right.1 hd (e2.symm j).2
          simp [hna]) }

private theorem splitUnionPi_symm_left {C : Type} {q : ℕ} {A1 A2 : Finset (Fin q)}
    (hd : Disjoint A1 A2) {n1 n2 : ℕ} (hc1 : A1.card = n1) (hc2 : A2.card = n2)
    (p1 : Fin n1 → LR C) (p2 : Fin n2 → LR C) (a : ↥A1) :
    (splitUnionPi hd hc1 hc2).symm (p1, p2) ⟨a.1, Finset.mem_union_left A2 a.2⟩ =
      p1 ((Fintype.equivFinOfCardEq ((Fintype.card_coe A1).trans hc1)) a) := by
  change (if h : a.1 ∈ A1 then _ else _) = _
  simp [a.2]

private theorem splitUnionPi_symm_right {C : Type} {q : ℕ} {A1 A2 : Finset (Fin q)}
    (hd : Disjoint A1 A2) {n1 n2 : ℕ} (hc1 : A1.card = n1) (hc2 : A2.card = n2)
    (p1 : Fin n1 → LR C) (p2 : Fin n2 → LR C) (a : ↥A2) :
    (splitUnionPi hd hc1 hc2).symm (p1, p2) ⟨a.1, Finset.mem_union_right A1 a.2⟩ =
      p2 ((Fintype.equivFinOfCardEq ((Fintype.card_coe A2).trans hc2)) a) := by
  have hna : a.1 ∉ A1 := Finset.disjoint_right.1 hd a.2
  change (if h : a.1 ∈ A1 then _ else _) = _
  simp [hna]

private theorem hitU_union_left_eq {C : Type} {q : ℕ} {A1 A2 : Finset (Fin q)}
    (hd : Disjoint A1 A2) (y_U : ↥(A1 ∪ A2) → LR C) {g1 g2 : Fin 4} (hg : g1 ≠ g2) (ℓ1 : Fin 32) :
    hitU (A1 ∪ A2) y_U (fun a => if a.1 ∈ A1 then g1 else g2) ℓ1 g1 =
      A1.filter (fun a => ∃ h : a ∈ A1, (y_U ⟨a, Finset.mem_union_left A2 h⟩).1 = ℓ1) := by
  ext a
  simp only [hitU, Finset.mem_filter]
  constructor
  · rintro ⟨haU, _, hy, hga⟩
    rcases Finset.mem_union.1 haU with h1 | h2
    · exact ⟨h1, h1, hy⟩
    · have hna : a ∉ A1 := Finset.disjoint_right.1 hd h2
      have hga' : g2 = g1 := by simpa [hna] using hga
      exact absurd hga'.symm hg
  · rintro ⟨h1, _, hy⟩
    refine ⟨Finset.mem_union.2 (Or.inl h1), Finset.mem_union_left A2 h1, hy, ?_⟩
    simp [h1]

private theorem hitU_union_right_eq {C : Type} {q : ℕ} {A1 A2 : Finset (Fin q)}
    (hd : Disjoint A1 A2) (y_U : ↥(A1 ∪ A2) → LR C) {g1 g2 : Fin 4} (hg : g1 ≠ g2) (ℓ2 : Fin 32) :
    hitU (A1 ∪ A2) y_U (fun a => if a.1 ∈ A1 then g1 else g2) ℓ2 g2 =
      A2.filter (fun a => ∃ h : a ∈ A2, (y_U ⟨a, Finset.mem_union_right A1 h⟩).1 = ℓ2) := by
  ext a
  simp only [hitU, Finset.mem_filter]
  constructor
  · rintro ⟨haU, _, hy, hga⟩
    rcases Finset.mem_union.1 haU with h1 | h2
    · have hga' : g1 = g2 := by simpa [h1] using hga
      exact absurd hga' hg
    · exact ⟨h2, h2, hy⟩
  · rintro ⟨h2, _, hy⟩
    refine ⟨Finset.mem_union.2 (Or.inr h2), Finset.mem_union_right A1 h2, hy, ?_⟩
    simp [Finset.disjoint_right.1 hd h2]

private theorem hitU_splitUnionPi_left {C : Type} {q : ℕ} {A1 A2 : Finset (Fin q)}
    (hd : Disjoint A1 A2) {n1 n2 : ℕ} (hc1 : A1.card = n1) (hc2 : A2.card = n2)
    (g1 g2 : Fin 4) (hg : g1 ≠ g2) (ℓ1 : Fin 32)
    (p1 : Fin n1 → LR C) (p2 : Fin n2 → LR C) :
    (hitU (A1 ∪ A2) ((splitUnionPi hd hc1 hc2).symm (p1, p2))
      (fun a => if a.1 ∈ A1 then g1 else g2) ℓ1 g1).card = hitL p1 ℓ1 := by
  let y_U := (splitUnionPi hd hc1 hc2).symm (p1, p2)
  rw [hitU_union_left_eq hd y_U hg ℓ1]
  let e : ↥A1 ≃ Fin n1 := Fintype.equivFinOfCardEq ((Fintype.card_coe A1).trans hc1)
  rw [Finset.card_filter, ← Finset.sum_coe_sort A1]
  unfold hitL
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun a _ => ?_
  have ha := splitUnionPi_symm_left hd hc1 hc2 p1 p2 a
  change (if ∃ h : a.1 ∈ A1, (y_U ⟨a.1, Finset.mem_union_left A2 h⟩).1 = ℓ1 then 1 else 0) =
    if (p1 (e a)).1 = ℓ1 then 1 else 0
  simp only [a.2, exists_true_left]
  dsimp only [y_U, e]; simp only [ha]

private theorem hitU_splitUnionPi_right {C : Type} {q : ℕ} {A1 A2 : Finset (Fin q)}
    (hd : Disjoint A1 A2) {n1 n2 : ℕ} (hc1 : A1.card = n1) (hc2 : A2.card = n2)
    (g1 g2 : Fin 4) (hg : g1 ≠ g2) (ℓ2 : Fin 32)
    (p1 : Fin n1 → LR C) (p2 : Fin n2 → LR C) :
    (hitU (A1 ∪ A2) ((splitUnionPi hd hc1 hc2).symm (p1, p2))
      (fun a => if a.1 ∈ A1 then g1 else g2) ℓ2 g2).card = hitL p2 ℓ2 := by
  let y_U := (splitUnionPi hd hc1 hc2).symm (p1, p2)
  rw [hitU_union_right_eq hd y_U hg ℓ2]
  let e : ↥A2 ≃ Fin n2 := Fintype.equivFinOfCardEq ((Fintype.card_coe A2).trans hc2)
  rw [Finset.card_filter, ← Finset.sum_coe_sort A2]
  unfold hitL
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun a _ => ?_
  have ha := splitUnionPi_symm_right hd hc1 hc2 p1 p2 a
  change (if ∃ h : a.1 ∈ A2, (y_U ⟨a.1, Finset.mem_union_right A1 h⟩).1 = ℓ2 then 1 else 0) =
    if (p2 (e a)).1 = ℓ2 then 1 else 0
  simp only [a.2, exists_true_left]
  dsimp only [y_U, e]; simp only [ha]

private theorem covAll_equiv_iff {C : Type} {ι1 ι2 : Type*} (dig : C → Fin 6 → ℕ)
    (e : ι1 ≃ ι2) (t : LR C) (p : ι1 → LR C) :
    covAll dig t p ↔ covAll dig t (fun x => p (e.symm x)) := by
  constructor
  · intro h i; obtain ⟨a, ha⟩ := h i; exact ⟨e a, by simpa using ha⟩
  · intro h i; obtain ⟨b, hb⟩ := h i; exact ⟨e.symm b, hb⟩

private theorem card_grp_eq (ℓ1 : Fin 32) :
    (∑ ℓ2 : Fin 32, if grp ℓ1.val = grp ℓ2.val then (1 : ℚ) else 0) = 8 := by
  have hnat : (∑ ℓ2 : Fin 32, if grp ℓ1.val = grp ℓ2.val then (1 : ℕ) else 0) = 8 := by
    revert ℓ1; decide
  exact_mod_cast hnat

private theorem card_grp_ne (ℓ1 : Fin 32) :
    (∑ ℓ2 : Fin 32, if grp ℓ1.val ≠ grp ℓ2.val then (1 : ℚ) else 0) = 24 := by
  have hnat : (∑ ℓ2 : Fin 32, if grp ℓ1.val ≠ grp ℓ2.val then (1 : ℕ) else 0) = 24 := by
    revert ℓ1; decide
  exact_mod_cast hnat

private theorem twoTd_collapse_ordered {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    {q n1 n2 : ℕ} (hTK : TKSound dig) {K : ℚ} (hK : 0 ≤ K)
    (hn1 : 1 ≤ n1) (h12 : n1 ≤ n2) (h2 : n2 ≤ 7) (hnq : n1 + n2 ≤ q)
    (B_ts B_td : ℕ → ℕ → ℚ)
    (hBts_nn : ∀ p r, 0 ≤ B_ts p r) (hBtd_nn : ∀ p r, 0 ≤ B_td p r)
    (ratio : ℚ) (hratio : 0 ≤ ratio)
    {A1 A2 : Finset (Fin q)} (hc1 : A1.card = n1) (hc2 : A2.card = n2) (hdisj : Disjoint A1 A2)
    (g1 g2 : Fin 4) (hg : g1 ≠ g2)
    (lhs_ts lhs_td : Fin 32 → Fin 32 → C → C → (↥(A1 ∪ A2) → LR C) → ℚ)
    (hL_ts : ∀ ℓ1 ℓ2 e1 e2 y_U,
      grp ℓ1.val = grp ℓ2.val →
      covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) →
      covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) →
      lhs_ts ℓ1 ℓ2 e1 e2 y_U ≤
        (Fintype.card C : ℚ) ^ (q - (n1 + n2)) * (K * ratio) *
          B_ts (hitU (A1 ∪ A2) y_U (fun a => if a.1 ∈ A1 then g1 else g2) ℓ1 g1).card
               (hitU (A1 ∪ A2) y_U (fun a => if a.1 ∈ A1 then g1 else g2) ℓ2 g2).card)
    (hL_td : ∀ ℓ1 ℓ2 e1 e2 y_U,
      grp ℓ1.val ≠ grp ℓ2.val →
      covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) →
      covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) →
      lhs_td ℓ1 ℓ2 e1 e2 y_U ≤
        (Fintype.card C : ℚ) ^ (q - (n1 + n2)) * (K * ratio) *
          B_td (hitU (A1 ∪ A2) y_U (fun a => if a.1 ∈ A1 then g1 else g2) ℓ1 g1).card
               (hitU (A1 ∪ A2) y_U (fun a => if a.1 ∈ A1 then g1 else g2) ℓ2 g2).card) :
    (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥(A1 ∪ A2) → LR C,
      if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) ∧
         covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) then
        if grp ℓ1.val = grp ℓ2.val then lhs_ts ℓ1 ℓ2 e1 e2 y_U
        else lhs_td ℓ1 ℓ2 e1 e2 y_U
      else 0) ≤
      (32 * (Fintype.card C : ℚ)) ^ (q + 2) * K /
        (4 * 32 ^ (n1 + n2) * scB96 ^ 2 * 32 ^ (q - (n1 + n2))) * ratio *
        ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kP11 n1 n2 p r * (B_ts p r + 3 * B_td p r) := by
  by_cases hC0 : Fintype.card C = 0
  · have : IsEmpty C := Fintype.card_eq_zero_iff.mp hC0
    have hz : (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥(A1 ∪ A2) → LR C,
        if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) ∧
           covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) then
          if grp ℓ1.val = grp ℓ2.val then lhs_ts ℓ1 ℓ2 e1 e2 y_U
          else lhs_td ℓ1 ℓ2 e1 e2 y_U
        else 0) = 0 := by simp
    rw [hz, hC0]; simp [zero_pow (by omega : q + 2 ≠ 0)]
  have hc_pos : (0 : ℚ) < Fintype.card C := by exact_mod_cast Nat.pos_of_ne_zero hC0
  have hsB_pos : (0 : ℚ) < scB96 := scB96_pos
  let U := A1 ∪ A2
  let ga_U : ↥U → Fin 4 := fun a => if a.1 ∈ A1 then g1 else g2
  let eSpl : (↥U → LR C) ≃ (Fin n1 → LR C) × (Fin n2 → LR C) :=
    splitUnionPi (C := C) hdisj hc1 hc2
  let eA1 := Fintype.equivFinOfCardEq ((Fintype.card_coe A1).trans hc1)
  let eA2 := Fintype.equivFinOfCardEq ((Fintype.card_coe A2).trans hc2)
  let bodySum : Fin 32 → Fin 32 → (ℕ → ℕ → ℚ) → ℚ := fun ℓ1 ℓ2 B =>
    ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C,
      if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) ∧
         covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) then
        B (hitU U y_U ga_U ℓ1 g1).card (hitU U y_U ga_U ℓ2 g2).card
      else 0
  have hbody_eq : ∀ ℓ1 ℓ2 (B : ℕ → ℕ → ℚ),
      bodySum ℓ1 ℓ2 B =
        ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9,
          (locf dig n1 ℓ1 p : ℚ) * (locf dig n2 ℓ2 r : ℚ) * B p r := by
    intro ℓ1 ℓ2 B
    dsimp only [bodySum]
    have hswap1 :
        (∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C,
          if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) ∧
             covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) then
            B (hitU U y_U ga_U ℓ1 g1).card (hitU U y_U ga_U ℓ2 g2).card
          else 0) =
        ∑ e1 : C, ∑ e2 : C, ∑ p1 : Fin n1 → LR C, ∑ p2 : Fin n2 → LR C,
          if covAll dig (ℓ1, e1) p1 ∧ covAll dig (ℓ2, e2) p2 then
            B (hitL p1 ℓ1) (hitL p2 ℓ2)
          else 0 := by
      refine Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun e2 _ => ?_
      rw [← Equiv.sum_comp eSpl.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
      have hc1' : covAll dig (ℓ1, e1) (fun a : A1 =>
          eSpl.symm (p1, p2) ⟨a.1, Finset.mem_union_left A2 a.2⟩) ↔ covAll dig (ℓ1, e1) p1 := by
        have hfn : (fun a : A1 => eSpl.symm (p1, p2) ⟨a.1, Finset.mem_union_left A2 a.2⟩) =
            (fun a => p1 (eA1 a)) := funext fun a => splitUnionPi_symm_left hdisj hc1 hc2 p1 p2 a
        rw [hfn, covAll_equiv_iff dig eA1.symm]
        simp [Equiv.symm_symm]
      have hc2' : covAll dig (ℓ2, e2) (fun a : A2 =>
          eSpl.symm (p1, p2) ⟨a.1, Finset.mem_union_right A1 a.2⟩) ↔ covAll dig (ℓ2, e2) p2 := by
        have hfn : (fun a : A2 => eSpl.symm (p1, p2) ⟨a.1, Finset.mem_union_right A1 a.2⟩) =
            (fun a => p2 (eA2 a)) := funext fun a => splitUnionPi_symm_right hdisj hc1 hc2 p1 p2 a
        rw [hfn, covAll_equiv_iff dig eA2.symm]
        simp [Equiv.symm_symm]
      have hl1 : (hitU U (eSpl.symm (p1, p2)) ga_U ℓ1 g1).card = hitL p1 ℓ1 :=
        hitU_splitUnionPi_left hdisj hc1 hc2 g1 g2 hg ℓ1 p1 p2
      have hl2 : (hitU U (eSpl.symm (p1, p2)) ga_U ℓ2 g2).card = hitL p2 ℓ2 :=
        hitU_splitUnionPi_right hdisj hc1 hc2 g1 g2 hg ℓ2 p1 p2
      simp only [hl1, hl2, hc1', hc2']
    rw [hswap1]
    have hpt : ∀ e1 e2 (p1 : Fin n1 → LR C) (p2 : Fin n2 → LR C),
        (if covAll dig (ℓ1, e1) p1 ∧ covAll dig (ℓ2, e2) p2 then B (hitL p1 ℓ1) (hitL p2 ℓ2) else 0) =
        ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9,
          (if hitL p1 ℓ1 = p ∧ covAll dig (ℓ1, e1) p1 then (1 : ℚ) else 0) *
          (if hitL p2 ℓ2 = r ∧ covAll dig (ℓ2, e2) p2 then (1 : ℚ) else 0) * B p r := by
      intro e1 e2 p1 p2
      by_cases hc : covAll dig (ℓ1, e1) p1 ∧ covAll dig (ℓ2, e2) p2
      · rw [if_pos hc]
        have hpos1 : 1 ≤ hitL p1 ℓ1 := hitL_pos_of_covAll_sub dig ℓ1 e1 p1 hc.1
        have hle1 : hitL p1 ℓ1 ≤ n1 := by simpa using hitL_le p1 ℓ1
        have hmem1 : hitL p1 ℓ1 ∈ Ico 1 9 := Finset.mem_Ico.2 ⟨hpos1, by omega⟩
        have hpos2 : 1 ≤ hitL p2 ℓ2 := hitL_pos_of_covAll_sub dig ℓ2 e2 p2 hc.2
        have hle2 : hitL p2 ℓ2 ≤ n2 := by simpa using hitL_le p2 ℓ2
        have hmem2 : hitL p2 ℓ2 ∈ Ico 1 9 := Finset.mem_Ico.2 ⟨hpos2, by omega⟩
        rw [Finset.sum_eq_single (hitL p1 ℓ1) _ (fun h => absurd hmem1 h),
            Finset.sum_eq_single (hitL p2 ℓ2) _ (fun h => absurd hmem2 h)]
        · simp [hc.1, hc.2]
        · intro r _ hr; simp [hr.symm]
        · intro p _ hp
          refine Finset.sum_eq_zero fun r _ => ?_
          simp [hp.symm]
      · rw [if_neg hc]
        symm
        refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun r _ => ?_
        rw [not_and_or] at hc
        rcases hc with h1 | h2 <;> simp [*]
    have hswap2 :
        (∑ e1 : C, ∑ e2 : C, ∑ p1 : Fin n1 → LR C, ∑ p2 : Fin n2 → LR C,
          if covAll dig (ℓ1, e1) p1 ∧ covAll dig (ℓ2, e2) p2 then
            B (hitL p1 ℓ1) (hitL p2 ℓ2)
          else 0) =
        ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9,
          (∑ e1 : C, ∑ p1 : Fin n1 → LR C,
            if hitL p1 ℓ1 = p ∧ covAll dig (ℓ1, e1) p1 then (1 : ℚ) else 0) *
          (∑ e2 : C, ∑ p2 : Fin n2 → LR C,
            if hitL p2 ℓ2 = r ∧ covAll dig (ℓ2, e2) p2 then (1 : ℚ) else 0) * B p r := by
      calc (∑ e1 : C, ∑ e2 : C, ∑ p1 : Fin n1 → LR C, ∑ p2 : Fin n2 → LR C,
              if covAll dig (ℓ1, e1) p1 ∧ covAll dig (ℓ2, e2) p2 then
                B (hitL p1 ℓ1) (hitL p2 ℓ2) else 0)
          = ∑ e1 : C, ∑ e2 : C, ∑ p1 : Fin n1 → LR C, ∑ p2 : Fin n2 → LR C,
              ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9,
                (if hitL p1 ℓ1 = p ∧ covAll dig (ℓ1, e1) p1 then (1 : ℚ) else 0) *
                (if hitL p2 ℓ2 = r ∧ covAll dig (ℓ2, e2) p2 then (1 : ℚ) else 0) * B p r := by
            refine Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun e2 _ =>
              Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => hpt e1 e2 p1 p2
        _ = ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9,
              ∑ e1 : C, ∑ e2 : C, ∑ p1 : Fin n1 → LR C, ∑ p2 : Fin n2 → LR C,
                (if hitL p1 ℓ1 = p ∧ covAll dig (ℓ1, e1) p1 then (1 : ℚ) else 0) *
                (if hitL p2 ℓ2 = r ∧ covAll dig (ℓ2, e2) p2 then (1 : ℚ) else 0) * B p r := by
            have hs3 : ∀ e1 : C, ∀ e2 : C, ∀ p1 : Fin n1 → LR C,
                (∑ p2 : Fin n2 → LR C, ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9,
                  (if hitL p1 ℓ1 = p ∧ covAll dig (ℓ1, e1) p1 then (1 : ℚ) else 0) *
                  (if hitL p2 ℓ2 = r ∧ covAll dig (ℓ2, e2) p2 then (1 : ℚ) else 0) * B p r) =
                ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, ∑ p2 : Fin n2 → LR C,
                  (if hitL p1 ℓ1 = p ∧ covAll dig (ℓ1, e1) p1 then (1 : ℚ) else 0) *
                  (if hitL p2 ℓ2 = r ∧ covAll dig (ℓ2, e2) p2 then (1 : ℚ) else 0) * B p r :=
              fun _ _ _ => sum_pull2 Finset.univ (Ico 1 9) (Ico 1 9) _
            simp_rw [hs3]
            have hs2 : ∀ e1 : C, ∀ e2 : C,
                (∑ p1 : Fin n1 → LR C, ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, ∑ p2 : Fin n2 → LR C,
                  (if hitL p1 ℓ1 = p ∧ covAll dig (ℓ1, e1) p1 then (1 : ℚ) else 0) *
                  (if hitL p2 ℓ2 = r ∧ covAll dig (ℓ2, e2) p2 then (1 : ℚ) else 0) * B p r) =
                ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, ∑ p1 : Fin n1 → LR C, ∑ p2 : Fin n2 → LR C,
                  (if hitL p1 ℓ1 = p ∧ covAll dig (ℓ1, e1) p1 then (1 : ℚ) else 0) *
                  (if hitL p2 ℓ2 = r ∧ covAll dig (ℓ2, e2) p2 then (1 : ℚ) else 0) * B p r :=
              fun _ _ => sum_pull2 Finset.univ (Ico 1 9) (Ico 1 9) _
            simp_rw [hs2]
            have hs1 : ∀ e1 : C,
                (∑ e2 : C, ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, ∑ p1 : Fin n1 → LR C, ∑ p2 : Fin n2 → LR C,
                  (if hitL p1 ℓ1 = p ∧ covAll dig (ℓ1, e1) p1 then (1 : ℚ) else 0) *
                  (if hitL p2 ℓ2 = r ∧ covAll dig (ℓ2, e2) p2 then (1 : ℚ) else 0) * B p r) =
                ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, ∑ e2 : C, ∑ p1 : Fin n1 → LR C, ∑ p2 : Fin n2 → LR C,
                  (if hitL p1 ℓ1 = p ∧ covAll dig (ℓ1, e1) p1 then (1 : ℚ) else 0) *
                  (if hitL p2 ℓ2 = r ∧ covAll dig (ℓ2, e2) p2 then (1 : ℚ) else 0) * B p r :=
              fun _ => sum_pull2 Finset.univ (Ico 1 9) (Ico 1 9) _
            simp_rw [hs1]
            exact sum_pull2 Finset.univ (Ico 1 9) (Ico 1 9) _
        _ = _ := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
            have hfac : ∀ (f1 : C → (Fin n1 → LR C) → ℚ) (f2 : C → (Fin n2 → LR C) → ℚ) (b : ℚ),
                (∑ e1 : C, ∑ e2 : C, ∑ p1 : Fin n1 → LR C, ∑ p2 : Fin n2 → LR C,
                  f1 e1 p1 * f2 e2 p2 * b) =
                (∑ e1 : C, ∑ p1 : Fin n1 → LR C, f1 e1 p1) *
                  (∑ e2 : C, ∑ p2 : Fin n2 → LR C, f2 e2 p2) * b := by
              intro f1 f2 b
              calc (∑ e1 : C, ∑ e2 : C, ∑ p1 : Fin n1 → LR C, ∑ p2 : Fin n2 → LR C,
                      f1 e1 p1 * f2 e2 p2 * b)
                  = ∑ e1 : C, ∑ p1 : Fin n1 → LR C, ∑ e2 : C, ∑ p2 : Fin n2 → LR C,
                      f1 e1 p1 * f2 e2 p2 * b :=
                    Finset.sum_congr rfl fun e1 _ => Finset.sum_comm
                _ = ∑ e1 : C, ∑ p1 : Fin n1 → LR C,
                      (f1 e1 p1 * (∑ e2 : C, ∑ p2 : Fin n2 → LR C, f2 e2 p2)) * b := by
                    refine Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun p1 _ => ?_
                    simp only [← Finset.sum_mul, mul_assoc, ← Finset.mul_sum]
                _ = _ := by simp only [← Finset.sum_mul]
            exact hfac (fun e1 p1 => if hitL p1 ℓ1 = p ∧ covAll dig (ℓ1, e1) p1 then 1 else 0)
              (fun e2 p2 => if hitL p2 ℓ2 = r ∧ covAll dig (ℓ2, e2) p2 then 1 else 0) (B p r)
    rw [hswap2]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
    have hloc : ∀ (n : ℕ) (ℓ : Fin 32) (v : ℕ),
        (∑ e : C, ∑ f : Fin n → LR C,
          if hitL f ℓ = v ∧ covAll dig (ℓ, e) f then (1 : ℚ) else 0) = (locf dig n ℓ v : ℚ) := by
      intro n ℓ v; unfold locf; push_cast; rw [Fintype.sum_prod_type]
    rw [hloc n1 ℓ1 p, hloc n2 ℓ2 r]
  let W := (Fintype.card C : ℚ) ^ (q - (n1 + n2)) * (K * ratio)
  have hW_nn : 0 ≤ W := by positivity
  have hpeel :
      (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C,
        if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) ∧
           covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) then
          if grp ℓ1.val = grp ℓ2.val then lhs_ts ℓ1 ℓ2 e1 e2 y_U
          else lhs_td ℓ1 ℓ2 e1 e2 y_U
        else 0) ≤
      W * ((∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
          if grp ℓ1.val = grp ℓ2.val then bodySum ℓ1 ℓ2 B_ts else 0) +
        (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
          if grp ℓ1.val ≠ grp ℓ2.val then bodySum ℓ1 ℓ2 B_td else 0)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ1 _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ2 _ => ?_
    by_cases hmod : grp ℓ1.val = grp ℓ2.val
    · simp only [hmod, ↓reduceIte, ne_eq, not_true_eq_false, add_zero, bodySum, Finset.mul_sum]
      refine Finset.sum_le_sum fun e1 _ => Finset.sum_le_sum fun e2 _ => Finset.sum_le_sum fun y_U _ => ?_
      split_ifs with hc
      · exact hL_ts ℓ1 ℓ2 e1 e2 y_U hmod hc.1 hc.2
      · rw [mul_zero]
    · simp only [hmod, ↓reduceIte, ne_eq, not_false_eq_true, zero_add, bodySum, Finset.mul_sum]
      refine Finset.sum_le_sum fun e1 _ => Finset.sum_le_sum fun e2 _ => Finset.sum_le_sum fun y_U _ => ?_
      split_ifs with hc
      · exact hL_td ℓ1 ℓ2 e1 e2 y_U hmod hc.1 hc.2
      · rw [mul_zero]
  have hts_sum :
      (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
        if grp ℓ1.val = grp ℓ2.val then bodySum ℓ1 ℓ2 B_ts else 0) =
      (1 / 4 : ℚ) * ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9,
        (∑ ℓ1 : Fin 32, (locf dig n1 ℓ1 p : ℚ)) * (∑ ℓ2 : Fin 32, (locf dig n2 ℓ2 r : ℚ)) * B_ts p r := by
    have hp1 : ∀ ℓ1 ℓ2 : Fin 32,
        (if grp ℓ1.val = grp ℓ2.val then bodySum ℓ1 ℓ2 B_ts else 0) =
          ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9,
            (if grp ℓ1.val = grp ℓ2.val then
              (locf dig n1 ℓ1 p : ℚ) * (locf dig n2 ℓ2 r : ℚ) * B_ts p r else 0) := by
      intro ℓ1 ℓ2; by_cases h : grp ℓ1.val = grp ℓ2.val
      · simp [h, hbody_eq]
      · simp [h]
    simp_rw [hp1]
    have hs1 : ∀ ℓ1 : Fin 32,
        (∑ ℓ2 : Fin 32, ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9,
          if grp ℓ1.val = grp ℓ2.val then (locf dig n1 ℓ1 p : ℚ) * (locf dig n2 ℓ2 r : ℚ) * B_ts p r else 0) =
        ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, ∑ ℓ2 : Fin 32,
          if grp ℓ1.val = grp ℓ2.val then (locf dig n1 ℓ1 p : ℚ) * (locf dig n2 ℓ2 r : ℚ) * B_ts p r else 0 :=
      fun _ => sum_pull2 Finset.univ (Ico 1 9) (Ico 1 9) _
    simp_rw [hs1]
    rw [sum_pull2 Finset.univ (Ico 1 9) (Ico 1 9) _]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hfact :
        (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
          if grp ℓ1.val = grp ℓ2.val then (locf dig n1 ℓ1 p : ℚ) * (locf dig n2 ℓ2 r : ℚ) * B_ts p r else 0) =
        (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
          if grp ℓ1.val = grp ℓ2.val then (locf dig n1 ℓ1 p : ℚ) * (locf dig n2 ℓ2 r : ℚ) else 0) * B_ts p r := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ℓ1 _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ℓ2 _ => ?_
      split_ifs <;> simp
    rw [hfact, sum_locf_pair_same_grp dig n1 n2 p r]
    ring
  have htd_sum :
      (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
        if grp ℓ1.val ≠ grp ℓ2.val then bodySum ℓ1 ℓ2 B_td else 0) =
      (3 / 4 : ℚ) * ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9,
        (∑ ℓ1 : Fin 32, (locf dig n1 ℓ1 p : ℚ)) * (∑ ℓ2 : Fin 32, (locf dig n2 ℓ2 r : ℚ)) * B_td p r := by
    have hp1 : ∀ ℓ1 ℓ2 : Fin 32,
        (if grp ℓ1.val ≠ grp ℓ2.val then bodySum ℓ1 ℓ2 B_td else 0) =
          ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9,
            (if grp ℓ1.val ≠ grp ℓ2.val then
              (locf dig n1 ℓ1 p : ℚ) * (locf dig n2 ℓ2 r : ℚ) * B_td p r else 0) := by
      intro ℓ1 ℓ2; by_cases h : grp ℓ1.val ≠ grp ℓ2.val
      · simp [h, hbody_eq]
      · simp [h]
    simp_rw [hp1]
    have hs1 : ∀ ℓ1 : Fin 32,
        (∑ ℓ2 : Fin 32, ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9,
          if grp ℓ1.val ≠ grp ℓ2.val then (locf dig n1 ℓ1 p : ℚ) * (locf dig n2 ℓ2 r : ℚ) * B_td p r else 0) =
        ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, ∑ ℓ2 : Fin 32,
          if grp ℓ1.val ≠ grp ℓ2.val then (locf dig n1 ℓ1 p : ℚ) * (locf dig n2 ℓ2 r : ℚ) * B_td p r else 0 :=
      fun _ => sum_pull2 Finset.univ (Ico 1 9) (Ico 1 9) _
    simp_rw [hs1]
    rw [sum_pull2 Finset.univ (Ico 1 9) (Ico 1 9) _]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hfact :
        (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
          if grp ℓ1.val ≠ grp ℓ2.val then (locf dig n1 ℓ1 p : ℚ) * (locf dig n2 ℓ2 r : ℚ) * B_td p r else 0) =
        (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
          if grp ℓ1.val ≠ grp ℓ2.val then (locf dig n1 ℓ1 p : ℚ) * (locf dig n2 ℓ2 r : ℚ) else 0) * B_td p r := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ℓ1 _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ℓ2 _ => ?_
      split_ifs <;> simp
    rw [hfact, sum_locf_pair_diff_grp dig n1 n2 p r]
    ring
  have hpr : ∀ p ∈ Ico 1 9, ∀ r ∈ Ico 1 9,
      (∑ ℓ1 : Fin 32, (locf dig n1 ℓ1 p : ℚ)) * (∑ ℓ2 : Fin 32, (locf dig n2 ℓ2 r : ℚ)) *
        (B_ts p r + 3 * B_td p r) ≤
      (32 * (Fintype.card C : ℚ) ^ (n1 + 1) / scB96) *
        (32 * (Fintype.card C : ℚ) ^ (n2 + 1) / scB96) *
        (kP11 n1 n2 p r * (B_ts p r + 3 * B_td p r)) := by
    intro p hp r hr
    rw [Finset.mem_Ico] at hp hr
    have hb_nn : 0 ≤ B_ts p r + 3 * B_td p r := by linarith [hBts_nn p r, hBtd_nn p r]
    by_cases hp1 : p ≤ n1
    · by_cases hr2 : r ≤ n2
      · have hs1 : (∑ ℓ1 : Fin 32, (locf dig n1 ℓ1 p : ℚ)) ≤
            32 * (Fintype.card C : ℚ) ^ (n1 + 1) / scB96 * kS1_1 n1 p := by
          rw [div_mul_eq_mul_div]
          exact (le_div_iff₀ hsB_pos).2 (hTK.hS1 n1 hn1 (h12.trans h2) p hp.1 hp1)
        have hs2 : (∑ ℓ2 : Fin 32, (locf dig n2 ℓ2 r : ℚ)) ≤
            32 * (Fintype.card C : ℚ) ^ (n2 + 1) / scB96 * kS1_1 n2 r := by
          rw [div_mul_eq_mul_div]
          exact (le_div_iff₀ hsB_pos).2 (hTK.hS1 n2 (hn1.trans h12) h2 r hr.1 hr2)
        have hn1' : 0 ≤ ∑ ℓ1 : Fin 32, (locf dig n1 ℓ1 p : ℚ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        have hn2' : 0 ≤ ∑ ℓ2 : Fin 32, (locf dig n2 ℓ2 r : ℚ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        have hmul := mul_le_mul hs1 hs2 hn2'
          (mul_nonneg (div_nonneg (mul_nonneg (by positivity) (by positivity)) hsB_pos.le) (kS1_1_nonneg n1 p))
        have hmul' := mul_le_mul_of_nonneg_right hmul hb_nn
        refine hmul'.trans (le_of_eq ?_)
        rw [kP11_eq_kS1_mul hn1 h12 h2 hp.1 hp1 hr.1 hr2]
        ring
      · have hz : (∑ ℓ2 : Fin 32, (locf dig n2 ℓ2 r : ℚ)) = 0 :=
          Finset.sum_eq_zero fun ℓ2 _ => by simp [locf_gt_zero dig (by omega : n2 < r) ℓ2]
        rw [hz, mul_zero, zero_mul]
        exact mul_nonneg (by positivity) (mul_nonneg (kP11_nonneg n1 n2 p r) hb_nn)
    · have hz : (∑ ℓ1 : Fin 32, (locf dig n1 ℓ1 p : ℚ)) = 0 :=
        Finset.sum_eq_zero fun ℓ1 _ => by simp [locf_gt_zero dig (by omega : n1 < p) ℓ1]
      rw [hz, zero_mul, zero_mul]
      exact mul_nonneg (by positivity) (mul_nonneg (kP11_nonneg n1 n2 p r) hb_nn)
  have hcomb :
      (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
        if grp ℓ1.val = grp ℓ2.val then bodySum ℓ1 ℓ2 B_ts else 0) +
      (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
        if grp ℓ1.val ≠ grp ℓ2.val then bodySum ℓ1 ℓ2 B_td else 0) ≤
      (1 / 4 : ℚ) * (32 * (Fintype.card C : ℚ) ^ (n1 + 1) / scB96) *
        (32 * (Fintype.card C : ℚ) ^ (n2 + 1) / scB96) *
        ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kP11 n1 n2 p r * (B_ts p r + 3 * B_td p r) := by
    rw [hts_sum, htd_sum]
    have hadd :
        (1 / 4 : ℚ) * (∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9,
          (∑ ℓ1 : Fin 32, (locf dig n1 ℓ1 p : ℚ)) * (∑ ℓ2 : Fin 32, (locf dig n2 ℓ2 r : ℚ)) * B_ts p r) +
        (3 / 4 : ℚ) * (∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9,
          (∑ ℓ1 : Fin 32, (locf dig n1 ℓ1 p : ℚ)) * (∑ ℓ2 : Fin 32, (locf dig n2 ℓ2 r : ℚ)) * B_td p r) =
        (1 / 4 : ℚ) * ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9,
          (∑ ℓ1 : Fin 32, (locf dig n1 ℓ1 p : ℚ)) * (∑ ℓ2 : Fin 32, (locf dig n2 ℓ2 r : ℚ)) *
            (B_ts p r + 3 * B_td p r) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [hadd, mul_assoc (1 / 4 : ℚ), mul_assoc (1 / 4 : ℚ)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r hr => hpr p hp r hr
  refine hpeel.trans ((mul_le_mul_of_nonneg_left hcomb hW_nn).trans (le_of_eq ?_))
  have halg := alg_twoTd (q := q) (n1 := n1) (n2 := n2) (m := q - (n1 + n2))
    (by omega) (c := (Fintype.card C : ℚ)) (sB := scB96) (ratio := ratio) hc_pos hsB_pos
  dsimp only [W]
  calc ((Fintype.card C : ℚ) ^ (q - (n1 + n2)) * (K * ratio)) *
        ((1 / 4 : ℚ) * (32 * (Fintype.card C : ℚ) ^ (n1 + 1) / scB96) *
          (32 * (Fintype.card C : ℚ) ^ (n2 + 1) / scB96) *
          ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kP11 n1 n2 p r * (B_ts p r + 3 * B_td p r))
      = ((1 / 4 : ℚ) * (32 * (Fintype.card C : ℚ) ^ (n1 + 1) / scB96) *
          (32 * (Fintype.card C : ℚ) ^ (n2 + 1) / scB96) *
          (Fintype.card C : ℚ) ^ (q - (n1 + n2)) * ratio) * K *
          ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kP11 n1 n2 p r * (B_ts p r + 3 * B_td p r) := by ring
    _ = _ := by rw [halg]; ring

private theorem epv_twoTd_core_ordered {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    {q r : ℕ} (hTK : TKSound dig) {K : ℚ} (hK : 0 ≤ K)
    {gts gtd : ℕ → ℕ → ℚ}
    (hgts_nn : ∀ x y, 0 ≤ gts x y) (hgts_cl : Clamped2 8 gts)
    (hgtd_nn : ∀ x y, 0 ≤ gtd x y) (hgtd_cl : Clamped2 8 gtd)
    (hNextTs : NextLayerVts dig q r K gts) (hNextTd : NextLayerVtd dig q r K gtd)
    {A1 A2 : Finset (Fin q)} (hn1 : 1 ≤ A1.card) (h12 : A1.card ≤ A2.card) (h72 : A2.card ≤ 7)
    (g1 g2 : Fin 4) {dist : Fin q → Fin 4 → ℚ} (hV : ValidTd q A1 A2 g1 g2 dist)
    (B_ts B_td : ℕ → ℕ → ℚ) (hBts_nn : ∀ p r, 0 ≤ B_ts p r) (hBtd_nn : ∀ p r, 0 ≤ B_td p r)
    (ratio : ℚ) (hratio : 0 ≤ ratio)
    (hOutTs : ∀ ℓ1 ℓ2 : Fin 32, grp ℓ1.val = grp ℓ2.val →
      ∀ v1 v2 : ℕ, 1 ≤ v1 → v1 ≤ A1.card → 1 ≤ v2 → v2 ≤ A2.card →
      outFold g1 g2 ℓ1 ℓ2 dist (A1 ∪ A2)ᶜ (fun a b => K * gts a b) v1 v2 ≤
        (K * ratio) * B_ts v1 v2)
    (hOutTd : ∀ ℓ1 ℓ2 : Fin 32, grp ℓ1.val ≠ grp ℓ2.val →
      ∀ v1 v2 : ℕ, 1 ≤ v1 → v1 ≤ A1.card → 1 ≤ v2 → v2 ≤ A2.card →
      outFold g1 g2 ℓ1 ℓ2 dist (A1 ∪ A2)ᶜ (fun a b => K * gtd a b) v1 v2 ≤
        (K * ratio) * B_td v1 v2)
    (hComb : ∀ p r : ℕ, 1 ≤ p → p ≤ A1.card → 1 ≤ r → r ≤ A2.card →
      B_ts p r + 3 * B_td p r ≤
        ((op2 30)^[min (q - (A1.card + A2.card)) 12]
          ((op2 122)^[(q - (A1.card + A2.card)) - min (q - (A1.card + A2.card)) 12]
            (fun x y => gts x y + 3 * gtd x y))) p r) :
    EPV dig q (r + 1) g1 g2 A1 A2 dist ≤
      (32 * (Fintype.card C : ℚ)) ^ (q + 2) * K /
        (4 * 32 ^ (A1.card + A2.card) * scB96 ^ 2 * 32 ^ (q - (A1.card + A2.card))) * ratio *
        fTwoTd (q - (A1.card + A2.card)) A1.card A2.card gts gtd := by
  let n1 := A1.card; let n2 := A2.card
  let U := A1 ∪ A2
  have hg : g1 ≠ g2 := hV.1
  have hd12 : Disjoint A1 A2 := hV.2.1
  have hd : DistValid dist := hV.2.2.1
  have hU_card : U.card = n1 + n2 := Finset.card_union_of_disjoint hd12
  have hUq : n1 + n2 ≤ q := by rw [← hU_card]; exact Finset.card_le_univ U |>.trans_eq (Fintype.card_fin q)
  have hc_card : Uᶜ.card = q - (n1 + n2) := by
    rw [Finset.card_compl, Fintype.card_fin q, hU_card]
  let ga_U : ↥U → Fin 4 := fun a => if a.1 ∈ A1 then g1 else g2
  have hdet : ∀ a : ↥U, dist a.1 = detDist (ga_U a) := fun a => by
    dsimp only [ga_U]
    by_cases ha : a.1 ∈ A1
    · rw [if_pos ha]; exact hV.2.2.2.1 a.1 ha
    · rw [if_neg ha]; exact hV.2.2.2.2.1 a.1 ((Finset.mem_union.1 a.2).resolve_left ha)
  rw [epv_unfold_splitU_both dig g1 g2 A1 A2 U Finset.subset_union_left Finset.subset_union_right ga_U hdet]
  let inner : Fin 32 → Fin 32 → C → C → (↥U → LR C) → ℚ := fun ℓ1 ℓ2 e1 e2 y_U =>
    ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
      ∑ y_s : ↥Uᶜ → LR C,
        let V1 := hitU U y_U ga_U ℓ1 g1
        let V2 := hitU U y_U ga_U ℓ2 g2
        let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
        let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
        let d' : Fin q → Fin 4 → ℚ := fun a =>
          if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
          else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
        EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d'
  let rotInner : Fin 32 → Fin 32 → C → C → (↥U → LR C) → ℚ := fun ℓ1 ℓ2 e1 e2 y_U =>
    (1 / 4 : ℚ) ^ U.card * ∑ k : ↥U → Fin 4, inner ℓ1 ℓ2 e1 e2 (rotLREquivTwo hd12 ℓ1 ℓ2 k y_U)
  have hrot_eq : ∀ ℓ1 ℓ2 : Fin 32,
      (∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C,
        if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) ∧
           covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) then
          inner ℓ1 ℓ2 e1 e2 y_U
        else 0) =
      (∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C,
        if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) ∧
           covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) then
          rotInner ℓ1 ℓ2 e1 e2 y_U
        else 0) := by
    intro ℓ1 ℓ2
    refine Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun e2 _ => ?_
    have havg : ∀ k : ↥U → Fin 4,
        (∑ y_U : ↥U → LR C,
          if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) ∧
             covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) then
            inner ℓ1 ℓ2 e1 e2 y_U
          else 0) =
        ∑ y_U : ↥U → LR C,
          if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) ∧
             covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) then
            inner ℓ1 ℓ2 e1 e2 (rotLREquivTwo hd12 ℓ1 ℓ2 k y_U)
          else 0 := by
      intro k
      rw [← Equiv.sum_comp (rotLREquivTwo hd12 ℓ1 ℓ2 k)]
      refine Finset.sum_congr rfl fun y_U _ => ?_
      have hc1' : covAll dig (ℓ1, e1) (fun a : A1 =>
          rotLREquivTwo hd12 ℓ1 ℓ2 k y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) ↔
          covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) := by
        have hfn : (fun a : A1 => rotLREquivTwo hd12 ℓ1 ℓ2 k y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) =
            (fun a : A1 => rotLR ℓ1 ℓ1 (k ⟨a.1, Finset.mem_union_left A2 a.2⟩)
              (y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩)) := by
          funext a; simp [rotLREquivTwo, a.2]
        rw [hfn]
        exact rotLR_cov1 dig ℓ1 ℓ1 e1 _ _
      have hc2' : covAll dig (ℓ2, e2) (fun a : A2 =>
          rotLREquivTwo hd12 ℓ1 ℓ2 k y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) ↔
          covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) := by
        have hfn : (fun a : A2 => rotLREquivTwo hd12 ℓ1 ℓ2 k y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) =
            (fun a : A2 => rotLR ℓ2 ℓ2 (k ⟨a.1, Finset.mem_union_right A1 a.2⟩)
              (y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩)) := by
          funext a; simp [rotLREquivTwo, Finset.disjoint_right.1 hd12 a.2]
        rw [hfn]
        exact rotLR_cov2 dig ℓ2 ℓ2 e2 _ _
      simp only [hc1', hc2']
    have hsumk :
        (∑ y_U : ↥U → LR C,
          if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) ∧
             covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) then
            inner ℓ1 ℓ2 e1 e2 y_U
          else 0) =
        (1 / 4 : ℚ) ^ U.card * ∑ k : ↥U → Fin 4, ∑ y_U : ↥U → LR C,
          if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) ∧
             covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) then
            inner ℓ1 ℓ2 e1 e2 (rotLREquivTwo hd12 ℓ1 ℓ2 k y_U)
          else 0 := by
      have hconst :
          ∑ k : ↥U → Fin 4, ∑ y_U : ↥U → LR C,
            (if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) ∧
                covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) then
              inner ℓ1 ℓ2 e1 e2 (rotLREquivTwo hd12 ℓ1 ℓ2 k y_U)
            else 0) =
          (4 ^ U.card : ℚ) * ∑ y_U : ↥U → LR C,
            if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) ∧
               covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) then
              inner ℓ1 ℓ2 e1 e2 y_U
            else 0 := by
        simp_rw [← havg]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul]
        push_cast; rfl
      rw [hconst, one_div_pow, ← mul_assoc, one_div_mul_cancel (by positivity), one_mul]
    rw [hsumk, Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y_U _ => ?_
    dsimp only [rotInner]
    split_ifs <;> simp
  have hrewrite :
      (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C,
        if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) ∧
           covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) then
          inner ℓ1 ℓ2 e1 e2 y_U
        else 0) =
      ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C,
        if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) ∧
           covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) then
          if grp ℓ1.val = grp ℓ2.val then rotInner ℓ1 ℓ2 e1 e2 y_U
          else inner ℓ1 ℓ2 e1 e2 y_U
        else 0 := by
    refine Finset.sum_congr rfl fun ℓ1 _ => Finset.sum_congr rfl fun ℓ2 _ => ?_
    by_cases hmod : grp ℓ1.val = grp ℓ2.val
    · simp_rw [if_pos hmod]; exact hrot_eq ℓ1 ℓ2
    · simp_rw [if_neg hmod]
  rw [hrewrite]
  have hbounds :
      ∀ (ℓ1 ℓ2 : Fin 32) (e1 e2 : C) (y_U : ↥U → LR C),
        covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) →
        covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) →
        1 ≤ (hitU U y_U ga_U ℓ1 g1).card ∧ (hitU U y_U ga_U ℓ1 g1).card ≤ n1 ∧
        1 ≤ (hitU U y_U ga_U ℓ2 g2).card ∧ (hitU U y_U ga_U ℓ2 g2).card ≤ n2 := by
    intro ℓ1 ℓ2 e1 e2 y_U hc1 hc2
    have hV1 : hitU U y_U ga_U ℓ1 g1 =
        A1.filter (fun a => ∃ h : a ∈ A1, (y_U ⟨a, Finset.mem_union_left A2 h⟩).1 = ℓ1) :=
      hitU_union_left_eq hd12 y_U hg ℓ1
    have hV2 : hitU U y_U ga_U ℓ2 g2 =
        A2.filter (fun a => ∃ h : a ∈ A2, (y_U ⟨a, Finset.mem_union_right A1 h⟩).1 = ℓ2) :=
      hitU_union_right_eq hd12 y_U hg ℓ2
    have h1_pos : 1 ≤ (hitU U y_U ga_U ℓ1 g1).card := by
      rw [hV1]
      have hhl : (A1.filter (fun a => ∃ h : a ∈ A1, (y_U ⟨a, Finset.mem_union_left A2 h⟩).1 = ℓ1)).card =
          hitL (fun a : A1 => y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) ℓ1 := by
        unfold hitL; rw [Finset.card_filter, ← Finset.sum_coe_sort A1]
        refine Finset.sum_congr rfl fun a _ => ?_; simp [a.2]
      rw [hhl]
      exact hitL_pos_of_covAll_sub dig ℓ1 e1 _ hc1
    have h1_le : (hitU U y_U ga_U ℓ1 g1).card ≤ n1 := by
      rw [hV1]; exact Finset.card_filter_le _ _
    have h2_pos : 1 ≤ (hitU U y_U ga_U ℓ2 g2).card := by
      rw [hV2]
      have hhl : (A2.filter (fun a => ∃ h : a ∈ A2, (y_U ⟨a, Finset.mem_union_right A1 h⟩).1 = ℓ2)).card =
          hitL (fun a : A2 => y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) ℓ2 := by
        unfold hitL; rw [Finset.card_filter, ← Finset.sum_coe_sort A2]
        refine Finset.sum_congr rfl fun a _ => ?_; simp [a.2]
      rw [hhl]
      exact hitL_pos_of_covAll_sub dig ℓ2 e2 _ hc2
    have h2_le : (hitU U y_U ga_U ℓ2 g2).card ≤ n2 := by
      rw [hV2]; exact Finset.card_filter_le _ _
    exact ⟨h1_pos, h1_le, h2_pos, h2_le⟩
  have hcol := twoTd_collapse_ordered dig hTK hK hn1 h12 h72 hUq B_ts B_td hBts_nn hBtd_nn
    ratio hratio rfl rfl hd12 g1 g2 hg rotInner inner
    (fun ℓ1 ℓ2 e1 e2 y_U hmod hc1 hc2 => by
      obtain ⟨h1p, h1l, h2p, h2l⟩ := hbounds ℓ1 ℓ2 e1 e2 y_U hc1 hc2
      have hpeel := peel_td_to_ts_two_of_out dig hg hmod hd12 hd hK hgts_nn hgts_cl hNextTs y_U
      refine hpeel.trans ?_
      rw [hc_card, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hOutTs ℓ1 ℓ2 hmod _ _ h1p h1l h2p h2l) (by positivity))
    (fun ℓ1 ℓ2 e1 e2 y_U hmod hc1 hc2 => by
      obtain ⟨h1p, h1l, h2p, h2l⟩ := hbounds ℓ1 ℓ2 e1 e2 y_U hc1 hc2
      have hDK : U.card - ((hitU U y_U ga_U ℓ1 g1).card + (hitU U y_U ga_U ℓ2 g2).card) ≤ 12 := by
        rw [hU_card]; omega
      have hpeel := peel_td_direct_of_out dig hg hmod U hd hK hgtd_nn hgtd_cl hNextTd ga_U y_U hDK
      refine hpeel.trans ?_
      rw [hc_card, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hOutTd ℓ1 ℓ2 hmod _ _ h1p h1l h2p h2l) (by positivity))
  refine hcol.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold fTwoTd
  refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun r' hr => ?_
  rw [Finset.mem_Ico] at hp hr
  by_cases hp1 : p ≤ n1
  · by_cases hr2 : r' ≤ n2
    · exact mul_le_mul_of_nonneg_left (hComb p r' hp.1 hp1 hr.1 hr2) (kP11_nonneg n1 n2 p r')
    · rw [kP11_gt_zero hn1 h12 h72 hp.1 hp.2 hr.1 hr.2 (Or.inr (by omega)), zero_mul, zero_mul]
  · rw [kP11_gt_zero hn1 h12 h72 hp.1 hp.2 hr.1 hr.2 (Or.inl (by omega)), zero_mul, zero_mul]

private theorem alg_twoTd_ratio (m : ℕ) :
    (32 : ℚ) ^ m / (32 ^ min m 12 * 124 ^ (m - min m 12)) = (8 / 31 : ℚ) ^ (m - min m 12) := by
  have hm : (32 : ℚ) ^ m = 32 ^ min m 12 * 32 ^ (m - min m 12) := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.min_le_left m 12)]
  rw [hm]
  have hd : (32 : ℚ) ^ min m 12 * 124 ^ (m - min m 12) ≠ 0 := by positivity
  rw [div_eq_iff hd]
  calc (32 : ℚ) ^ min m 12 * 32 ^ (m - min m 12)
      = 32 ^ min m 12 * ((8 / 31 : ℚ) * 124) ^ (m - min m 12) := by norm_num
    _ = (8 / 31 : ℚ) ^ (m - min m 12) * (32 ^ min m 12 * 124 ^ (m - min m 12)) := by rw [mul_pow]; ring

private theorem alg_twoTd_den (c K sB : ℚ) (q n1 n2 m : ℕ) :
    (32 * c) ^ (q + 2) * K / (4 * 32 ^ (n1 + n2) * sB ^ 2 * 32 ^ m) *
      (8 / 31 : ℚ) ^ (m - min m 12) =
    (32 * c) ^ (q + 2) * K /
      (4 * 32 ^ (n1 + n2) * sB ^ 2 * (32 ^ min m 12 * 124 ^ (m - min m 12))) := by
  have hm : 32 ^ m = (32 : ℚ) ^ min m 12 * 32 ^ (m - min m 12) := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.min_le_left m 12)]
  have hratio : (124 : ℚ) ^ (m - min m 12) * (8 / 31 : ℚ) ^ (m - min m 12) =
      (32 : ℚ) ^ (m - min m 12) := by
    rw [← mul_pow]; norm_num
  rw [hm]
  by_cases hsB : sB = 0
  · subst hsB; simp
  · have hd1 : (4 * 32 ^ (n1 + n2) * sB ^ 2 * ((32 : ℚ) ^ min m 12 * 32 ^ (m - min m 12))) ≠ 0 :=
      by positivity
    have hd2 : (4 * 32 ^ (n1 + n2) * sB ^ 2 * ((32 : ℚ) ^ min m 12 * 124 ^ (m - min m 12))) ≠ 0 :=
      by positivity
    rw [div_mul_eq_mul_div, div_eq_div_iff hd1 hd2]
    calc (32 * c) ^ (q + 2) * K * (8 / 31 : ℚ) ^ (m - min m 12) *
          (4 * 32 ^ (n1 + n2) * sB ^ 2 * ((32 : ℚ) ^ min m 12 * 124 ^ (m - min m 12)))
        = (32 * c) ^ (q + 2) * K *
            (4 * 32 ^ (n1 + n2) * sB ^ 2 *
              ((32 : ℚ) ^ min m 12 * ((124 : ℚ) ^ (m - min m 12) * (8 / 31 : ℚ) ^ (m - min m 12)))) := by ring
      _ = _ := by rw [hratio]

/-- **Case `Vtd`**: `1 ≤ |A1|, |A2| ≤ 7`, `g1 ≠ g2`, bounded via `Mono2Upto q`. -/
theorem epv_twoTd_le {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    {q r : ℕ} (hTK : TKSound dig) {K : ℚ} (hK : 0 ≤ K)
    {gts gtd : ℕ → ℕ → ℚ}
    (hgts_nn : ∀ x y, 0 ≤ gts x y) (hgts_cl : Clamped2 8 gts) (hgts_m : Mono2Upto q gts)
    (hgts_sym : Symm2 gts)
    (hgtd_nn : ∀ x y, 0 ≤ gtd x y) (hgtd_cl : Clamped2 8 gtd) (hgtd_m : Mono2Upto q gtd)
    (hgtd_sym : Symm2 gtd)
    (hNextTs : NextLayerVts dig q r K gts) (hNextTd : NextLayerVtd dig q r K gtd)
    {A1 A2 : Finset (Fin q)} (hn1 : 1 ≤ A1.card) (h71 : A1.card ≤ 7)
    (hn2 : 1 ≤ A2.card) (h72 : A2.card ≤ 7)
    (g1 g2 : Fin 4) {dist : Fin q → Fin 4 → ℚ} (hV : ValidTd q A1 A2 g1 g2 dist) :
    let m := q - (A1.card + A2.card)
    EPV dig q (r + 1) g1 g2 A1 A2 dist ≤
      (32 * (Fintype.card C : ℚ)) ^ (q + 2) * K /
        (4 * 32 ^ (A1.card + A2.card) * scB96 ^ 2 * (32 ^ min m 12 * 124 ^ (m - min m 12))) *
        fTwoTd m A1.card A2.card gts gtd := by
  have hcore : ∀ {B1 B2 : Finset (Fin q)} (hB1 : 1 ≤ B1.card) (hB12 : B1.card ≤ B2.card)
      (hB2 : B2.card ≤ 7) {ga gb : Fin 4} (hVB : ValidTd q B1 B2 ga gb dist),
      let m := q - (B1.card + B2.card)
      EPV dig q (r + 1) ga gb B1 B2 dist ≤
        (32 * (Fintype.card C : ℚ)) ^ (q + 2) * K /
          (4 * 32 ^ (B1.card + B2.card) * scB96 ^ 2 * (32 ^ min m 12 * 124 ^ (m - min m 12))) *
          fTwoTd m B1.card B2.card gts gtd := by
    intro B1 B2 hB1 hB12 hB2 ga gb hVB m
    let U := B1 ∪ B2
    have hBq : B1.card + B2.card ≤ q := by
      rw [← Finset.card_union_of_disjoint hVB.2.1]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)
    have hUc : Uᶜ.card = m := by
      dsimp only [m, U]
      rw [Finset.card_compl, Fintype.card_fin q, Finset.card_union_of_disjoint hVB.2.1]
    let B_ts := (op2 30)^[min m 12] ((op2 122)^[m - min m 12] gts)
    let B_td := (op2 30)^[min m 12] ((op2 122)^[m - min m 12] gtd)
    have hcore0 := epv_twoTd_core_ordered dig hTK hK hgts_nn hgts_cl hgtd_nn hgtd_cl
      hNextTs hNextTd hB1 hB12 hB2 ga gb hVB B_ts B_td
      (fun p r => op2_iter_nonneg 30 (by norm_num) (op2_iter_nonneg 122 (by norm_num) hgts_nn (m - min m 12)) (min m 12) p r)
      (fun p r => op2_iter_nonneg 30 (by norm_num) (op2_iter_nonneg 122 (by norm_num) hgtd_nn (m - min m 12)) (min m 12) p r)
      ((8 / 31 : ℚ) ^ (m - min m 12)) (by positivity)
      (fun ℓ1 ℓ2 _ v1 v2 _ hv1 _ hv2 => by
        obtain ⟨D, hD_disj, hD_card, hD_clean⟩ := hVB.2.2.2.2.2
        have hDs : D ⊆ Uᶜ := fun a haD => Finset.mem_compl.2 (Finset.disjoint_left.1 hD_disj haD)
        have hclean_s : ∀ a ∈ Uᶜ, a ∉ D → dist a ga ≤ 8 / 31 ∧ dist a gb ≤ 8 / 31 :=
          fun a haU haD => hD_clean a (fun hmem => by
            rcases Finset.mem_union.1 hmem with h12 | hD'
            · exact absurd h12 (Finset.mem_compl.1 haU)
            · exact haD hD')
        have hU_m : Uᶜ.card = m := hUc
        have hmonoK : Mono2Upto q (fun a b => K * gts a b) :=
          ⟨fun x y hxy => mul_le_mul_of_nonneg_left (hgts_m.1 x y hxy) hK,
           fun x y hxy => mul_le_mul_of_nonneg_left (hgts_m.2 x y hxy) hK⟩
        have hB : v1 + v2 + Uᶜ.card ≤ q := by rw [hU_m]; dsimp only [m]; omega
        have hfold := outFold_td_le_upto hVB.1 ℓ1 ℓ2 hVB.2.2.1 Uᶜ D hDs hD_card hclean_s hmonoK v1 v2 hB
        refine hfold.trans (le_of_eq ?_)
        rw [hU_m]; dsimp only [B_ts]
        have hinner : (op2 122)^[m - min m 12] (fun a b => K * gts a b) =
            fun a b => K * (op2 122)^[m - min m 12] gts a b := by
          funext a b; exact op2_iter_mul_const K 122 gts (m - min m 12) a b
        rw [hinner, op2_iter_mul_const K 30 _ (min m 12), alg_twoTd_ratio m]; ring)
      (fun ℓ1 ℓ2 _ v1 v2 _ hv1 _ hv2 => by
        obtain ⟨D, hD_disj, hD_card, hD_clean⟩ := hVB.2.2.2.2.2
        have hDs : D ⊆ Uᶜ := fun a haD => Finset.mem_compl.2 (Finset.disjoint_left.1 hD_disj haD)
        have hclean_s : ∀ a ∈ Uᶜ, a ∉ D → dist a ga ≤ 8 / 31 ∧ dist a gb ≤ 8 / 31 :=
          fun a haU haD => hD_clean a (fun hmem => by
            rcases Finset.mem_union.1 hmem with h12 | hD'
            · exact absurd h12 (Finset.mem_compl.1 haU)
            · exact haD hD')
        have hU_m : Uᶜ.card = m := hUc
        have hmonoK : Mono2Upto q (fun a b => K * gtd a b) :=
          ⟨fun x y hxy => mul_le_mul_of_nonneg_left (hgtd_m.1 x y hxy) hK,
           fun x y hxy => mul_le_mul_of_nonneg_left (hgtd_m.2 x y hxy) hK⟩
        have hB : v1 + v2 + Uᶜ.card ≤ q := by rw [hU_m]; dsimp only [m]; omega
        have hfold := outFold_td_le_upto hVB.1 ℓ1 ℓ2 hVB.2.2.1 Uᶜ D hDs hD_card hclean_s hmonoK v1 v2 hB
        refine hfold.trans (le_of_eq ?_)
        rw [hU_m]; dsimp only [B_td]
        have hinner : (op2 122)^[m - min m 12] (fun a b => K * gtd a b) =
            fun a b => K * (op2 122)^[m - min m 12] gtd a b := by
          funext a b; exact op2_iter_mul_const K 122 gtd (m - min m 12) a b
        rw [hinner, op2_iter_mul_const K 30 _ (min m 12), alg_twoTd_ratio m]; ring)
      (fun p r _ _ _ _ => le_of_eq (by
        dsimp only [B_ts, B_td]
        have h1 : (op2 30)^[min m 12] ((op2 122)^[m - min m 12] gts) p r +
              3 * (op2 30)^[min m 12] ((op2 122)^[m - min m 12] gtd) p r =
            (op2 30)^[min m 12] (fun x y =>
              (op2 122)^[m - min m 12] gts x y + 3 * (op2 122)^[m - min m 12] gtd x y) p r :=
          (opB_iter_linear_add_smul 30 1 1 3
            ((op2 122)^[m - min m 12] gts) ((op2 122)^[m - min m 12] gtd) (min m 12) p r).symm
        have h2 : (fun x y => (op2 122)^[m - min m 12] gts x y + 3 * (op2 122)^[m - min m 12] gtd x y) =
            (op2 122)^[m - min m 12] (fun x y => gts x y + 3 * gtd x y) := by
          funext x y
          exact (opB_iter_linear_add_smul 122 1 1 3 gts gtd (m - min m 12) x y).symm
        rw [h1, h2]))
    refine hcore0.trans (le_of_eq ?_)
    dsimp only [m]
    rw [alg_twoTd_den]
  by_cases h12 : A1.card ≤ A2.card
  · exact hcore hn1 h12 h72 hV
  · have hlt : A2.card < A1.card := Nat.lt_of_not_le h12
    dsimp only
    rw [EPV_symm, add_comm A1.card A2.card, ← fTwoTd_symm_of_lt hlt hgts_sym hgtd_sym]
    exact hcore hn2 hlt.le h71 hV.symm

/-- **Case `Vtd`** for `m ≤ 12` (`q = 5..10`), bounded via `worst30Op`. -/
theorem epv_twoTd_le_of_worst30 {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    {q r : ℕ} (hTK : TKSound dig) {K : ℚ} (hK : 0 ≤ K)
    {gts gtd : ℕ → ℕ → ℚ}
    (hgts_nn : ∀ x y, 0 ≤ gts x y) (hgts_cl : Clamped2 8 gts) (hgts_sym : Symm2 gts)
    (hgtd_nn : ∀ x y, 0 ≤ gtd x y) (hgtd_cl : Clamped2 8 gtd) (hgtd_sym : Symm2 gtd)
    (hNextTs : NextLayerVts dig q r K gts) (hNextTd : NextLayerVtd dig q r K gtd)
    {A1 A2 : Finset (Fin q)} (hn1 : 1 ≤ A1.card) (h71 : A1.card ≤ 7)
    (hn2 : 1 ≤ A2.card) (h72 : A2.card ≤ 7)
    (hm12 : q - (A1.card + A2.card) ≤ 12)
    (hw : ∀ p r, 1 ≤ p → p ≤ min A1.card A2.card → 1 ≤ r → r ≤ max A1.card A2.card →
      (worst30Op^[q - (A1.card + A2.card)] gts) p r +
        3 * (worst30Op^[q - (A1.card + A2.card)] gtd) p r ≤
      ((op2 30)^[q - (A1.card + A2.card)] (fun x y => gts x y + 3 * gtd x y)) p r)
    (g1 g2 : Fin 4) {dist : Fin q → Fin 4 → ℚ} (hV : ValidTd q A1 A2 g1 g2 dist) :
    let m := q - (A1.card + A2.card)
    EPV dig q (r + 1) g1 g2 A1 A2 dist ≤
      (32 * (Fintype.card C : ℚ)) ^ (q + 2) * K /
        (4 * 32 ^ (A1.card + A2.card) * scB96 ^ 2 * (32 ^ min m 12 * 124 ^ (m - min m 12))) *
        fTwoTd m A1.card A2.card gts gtd := by
  have hcore : ∀ {B1 B2 : Finset (Fin q)} (hB1 : 1 ≤ B1.card) (hB12 : B1.card ≤ B2.card)
      (hB2 : B2.card ≤ 7) {ga gb : Fin 4} (hVB : ValidTd q B1 B2 ga gb dist)
      (hmB : q - (B1.card + B2.card) ≤ 12)
      (hwB : ∀ p r, 1 ≤ p → p ≤ B1.card → 1 ≤ r → r ≤ B2.card →
        (worst30Op^[q - (B1.card + B2.card)] gts) p r +
          3 * (worst30Op^[q - (B1.card + B2.card)] gtd) p r ≤
        ((op2 30)^[q - (B1.card + B2.card)] (fun x y => gts x y + 3 * gtd x y)) p r),
      let m := q - (B1.card + B2.card)
      EPV dig q (r + 1) ga gb B1 B2 dist ≤
        (32 * (Fintype.card C : ℚ)) ^ (q + 2) * K /
          (4 * 32 ^ (B1.card + B2.card) * scB96 ^ 2 * (32 ^ min m 12 * 124 ^ (m - min m 12))) *
          fTwoTd m B1.card B2.card gts gtd := by
    intro B1 B2 hB1 hB12 hB2 ga gb hVB hmB hwB m
    let U := B1 ∪ B2
    have hUc : Uᶜ.card = m := by
      dsimp only [m, U]
      rw [Finset.card_compl, Fintype.card_fin q, Finset.card_union_of_disjoint hVB.2.1]
    let B_ts := worst30Op^[m] gts
    let B_td := worst30Op^[m] gtd
    have hmin : min m 12 = m := Nat.min_eq_left hmB
    have hsub : m - min m 12 = 0 := by omega
    have hcore0 := epv_twoTd_core_ordered dig hTK hK hgts_nn hgts_cl hgtd_nn hgtd_cl
      hNextTs hNextTd hB1 hB12 hB2 ga gb hVB B_ts B_td
      (worst30Op_iter_nonneg hgts_nn m)
      (worst30Op_iter_nonneg hgtd_nn m)
      1 (by norm_num)
      (fun ℓ1 ℓ2 _ v1 v2 _ _ _ _ => by
        have hfold := outFold_td_worst30_le hVB.1 ℓ1 ℓ2 hVB.2.2.1 Uᶜ (fun a b => K * gts a b) v1 v2
        refine hfold.trans (le_of_eq ?_)
        rw [hUc]; dsimp only [B_ts]
        rw [worst30Op_iter_mul_const hK gts m v1 v2]; ring)
      (fun ℓ1 ℓ2 _ v1 v2 _ _ _ _ => by
        have hfold := outFold_td_worst30_le hVB.1 ℓ1 ℓ2 hVB.2.2.1 Uᶜ (fun a b => K * gtd a b) v1 v2
        refine hfold.trans (le_of_eq ?_)
        rw [hUc]; dsimp only [B_td]
        rw [worst30Op_iter_mul_const hK gtd m v1 v2]; ring)
      (fun p r hp1 hpB hr1 hrB => by
        change B_ts p r + 3 * B_td p r ≤
          (op2 30)^[min m 12] ((op2 122)^[m - min m 12] fun x y => gts x y + 3 * gtd x y) p r
        have hsub0 : m - m = 0 := Nat.sub_self m
        rw [hmin, hsub0]
        exact hwB p r hp1 hpB hr1 hrB)
    refine hcore0.trans (le_of_eq ?_)
    have hsub0 : m - m = 0 := Nat.sub_self m
    rw [hmin, hsub0, pow_zero, mul_one, mul_one]
  by_cases h12 : A1.card ≤ A2.card
  · exact hcore hn1 h12 h72 hV hm12 (fun p r hp1 hpA hr1 hrA =>
      hw p r hp1 (by rwa [min_eq_left h12]) hr1 (by rwa [max_eq_right h12]))
  · have hlt : A2.card < A1.card := Nat.lt_of_not_le h12
    dsimp only
    rw [EPV_symm, add_comm A1.card A2.card, ← fTwoTd_symm_of_lt hlt hgts_sym hgtd_sym]
    exact hcore hn2 hlt.le h71 hV.symm (by simpa [add_comm] using hm12)
      (fun p r hp1 hpA hr1 hrA => by
        simpa [add_comm A1.card A2.card] using
          hw p r hp1 (by rwa [min_eq_right hlt.le]) hr1 (by rwa [max_eq_left hlt.le]))

private theorem epv_twoTdSat_core_ordered {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    {q r : ℕ} (hTK : TKSound dig) {K : ℚ} (hK : 0 ≤ K)
    {gts gtd : ℕ → ℕ → ℚ}
    (hgts_nn : ∀ x y, 0 ≤ gts x y) (hgts_cl : Clamped2 8 gts)
    (hgtd_nn : ∀ x y, 0 ≤ gtd x y) (hgtd_cl : Clamped2 8 gtd)
    (hNextTs : NextLayerVts dig q r K gts) (hNextTd : NextLayerVtd dig q r K gtd)
    {A1 A2 : Finset (Fin q)} (hn1 : 1 ≤ A1.card) (h12 : A1.card ≤ A2.card) (h72 : A2.card ≤ 7)
    (g1 g2 : Fin 4) {dist : Fin q → Fin 4 → ℚ} (hV : ValidTdSat q A1 A2 g1 g2 dist)
    (B_ts B_td : ℕ → ℕ → ℚ) (hBts_nn : ∀ p r, 0 ≤ B_ts p r) (hBtd_nn : ∀ p r, 0 ≤ B_td p r)
    (hOutTs : ∀ ℓ1 ℓ2 : Fin 32, grp ℓ1.val = grp ℓ2.val →
      ∀ v1 v2 : ℕ, 1 ≤ v1 → v1 ≤ A1.card → 1 ≤ v2 → v2 ≤ A2.card →
      outFold g1 g2 ℓ1 ℓ2 dist (A1 ∪ A2)ᶜ (fun a b => K * gts a b) v1 v2 ≤ K * B_ts v1 v2)
    (hOutTd : ∀ ℓ1 ℓ2 : Fin 32, grp ℓ1.val ≠ grp ℓ2.val →
      ∀ v1 v2 : ℕ, 1 ≤ v1 → v1 ≤ A1.card → 1 ≤ v2 → v2 ≤ A2.card →
      outFold g1 g2 ℓ1 ℓ2 dist (A1 ∪ A2)ᶜ (fun a b => K * gtd a b) v1 v2 ≤ K * B_td v1 v2)
    (hComb : ∀ p r : ℕ, 1 ≤ p → p ≤ A1.card → 1 ≤ r → r ≤ A2.card →
      B_ts p r + 3 * B_td p r ≤ ((op2 30)^[q - (A1.card + A2.card)] (fun x y => gts x y + 3 * gtd x y)) p r) :
    EPV dig q (r + 1) g1 g2 A1 A2 dist ≤
      (32 * (Fintype.card C : ℚ)) ^ (q + 2) * K /
        (4 * 32 ^ (A1.card + A2.card) * scB96 ^ 2 * 32 ^ (q - (A1.card + A2.card))) *
        fTwoTdSat (q - (A1.card + A2.card)) A1.card A2.card gts gtd := by
  let n1 := A1.card; let n2 := A2.card
  let U := A1 ∪ A2
  have hg : g1 ≠ g2 := hV.1
  have hd12 : Disjoint A1 A2 := hV.2.1
  have hd : DistValid dist := hV.2.2.1
  have hU_card : U.card = n1 + n2 := Finset.card_union_of_disjoint hd12
  have hUq : n1 + n2 ≤ q := by rw [← hU_card]; exact (Finset.card_le_univ U).trans_eq (Fintype.card_fin q)
  have hc_card : Uᶜ.card = q - (n1 + n2) := by
    rw [Finset.card_compl, Fintype.card_fin q, hU_card]
  let ga_U : ↥U → Fin 4 := fun a => if a.1 ∈ A1 then g1 else g2
  have hdet : ∀ a : ↥U, dist a.1 = detDist (ga_U a) := fun a => by
    dsimp only [ga_U]
    by_cases ha : a.1 ∈ A1
    · rw [if_pos ha]; exact hV.2.2.2.1 a.1 ha
    · rw [if_neg ha]; exact hV.2.2.2.2 a.1 ((Finset.mem_union.1 a.2).resolve_left ha)
  rw [epv_unfold_splitU_both dig g1 g2 A1 A2 U Finset.subset_union_left Finset.subset_union_right ga_U hdet]
  let inner : Fin 32 → Fin 32 → C → C → (↥U → LR C) → ℚ := fun ℓ1 ℓ2 e1 e2 y_U =>
    ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
      ∑ y_s : ↥Uᶜ → LR C,
        let V1 := hitU U y_U ga_U ℓ1 g1
        let V2 := hitU U y_U ga_U ℓ2 g2
        let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
        let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
        let d' : Fin q → Fin 4 → ℚ := fun a =>
          if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
          else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
        EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d'
  let rotInner : Fin 32 → Fin 32 → C → C → (↥U → LR C) → ℚ := fun ℓ1 ℓ2 e1 e2 y_U =>
    (1 / 4 : ℚ) ^ U.card * ∑ k : ↥U → Fin 4, inner ℓ1 ℓ2 e1 e2 (rotLREquivTwo hd12 ℓ1 ℓ2 k y_U)
  have hrot_eq : ∀ ℓ1 ℓ2 : Fin 32,
      (∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C,
        if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) ∧
           covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) then
          inner ℓ1 ℓ2 e1 e2 y_U
        else 0) =
      (∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C,
        if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) ∧
           covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) then
          rotInner ℓ1 ℓ2 e1 e2 y_U
        else 0) := by
    intro ℓ1 ℓ2
    refine Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun e2 _ => ?_
    have havg : ∀ k : ↥U → Fin 4,
        (∑ y_U : ↥U → LR C,
          if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) ∧
             covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) then
            inner ℓ1 ℓ2 e1 e2 y_U
          else 0) =
        ∑ y_U : ↥U → LR C,
          if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) ∧
             covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) then
            inner ℓ1 ℓ2 e1 e2 (rotLREquivTwo hd12 ℓ1 ℓ2 k y_U)
          else 0 := by
      intro k
      rw [← Equiv.sum_comp (rotLREquivTwo hd12 ℓ1 ℓ2 k)]
      refine Finset.sum_congr rfl fun y_U _ => ?_
      have hc1' : covAll dig (ℓ1, e1) (fun a : A1 =>
          rotLREquivTwo hd12 ℓ1 ℓ2 k y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) ↔
          covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) := by
        have hfn : (fun a : A1 => rotLREquivTwo hd12 ℓ1 ℓ2 k y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) =
            (fun a : A1 => rotLR ℓ1 ℓ1 (k ⟨a.1, Finset.mem_union_left A2 a.2⟩)
              (y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩)) := by
          funext a; simp [rotLREquivTwo, a.2]
        rw [hfn]; exact rotLR_cov1 dig ℓ1 ℓ1 e1 _ _
      have hc2' : covAll dig (ℓ2, e2) (fun a : A2 =>
          rotLREquivTwo hd12 ℓ1 ℓ2 k y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) ↔
          covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) := by
        have hfn : (fun a : A2 => rotLREquivTwo hd12 ℓ1 ℓ2 k y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) =
            (fun a : A2 => rotLR ℓ2 ℓ2 (k ⟨a.1, Finset.mem_union_right A1 a.2⟩)
              (y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩)) := by
          funext a; simp [rotLREquivTwo, Finset.disjoint_right.1 hd12 a.2]
        rw [hfn]; exact rotLR_cov2 dig ℓ2 ℓ2 e2 _ _
      simp only [hc1', hc2']
    have hconst :
        ∑ k : ↥U → Fin 4, ∑ y_U : ↥U → LR C,
          (if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) ∧
              covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) then
            inner ℓ1 ℓ2 e1 e2 (rotLREquivTwo hd12 ℓ1 ℓ2 k y_U)
          else 0) =
        (4 ^ U.card : ℚ) * ∑ y_U : ↥U → LR C,
          if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) ∧
             covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) then
            inner ℓ1 ℓ2 e1 e2 y_U
          else 0 := by
      simp_rw [← havg]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul]
      push_cast; rfl
    have hsumk :
        (∑ y_U : ↥U → LR C,
          if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) ∧
             covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) then
            inner ℓ1 ℓ2 e1 e2 y_U
          else 0) =
        (1 / 4 : ℚ) ^ U.card * ∑ k : ↥U → Fin 4, ∑ y_U : ↥U → LR C,
          if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) ∧
             covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) then
            inner ℓ1 ℓ2 e1 e2 (rotLREquivTwo hd12 ℓ1 ℓ2 k y_U)
          else 0 := by
      rw [hconst, one_div_pow, ← mul_assoc, one_div_mul_cancel (by positivity), one_mul]
    rw [hsumk, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y_U _ => ?_
    dsimp only [rotInner]; split_ifs <;> simp
  have hrewrite :
      (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C,
        if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) ∧
           covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) then
          inner ℓ1 ℓ2 e1 e2 y_U
        else 0) =
      ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C,
        if covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) ∧
           covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) then
          if grp ℓ1.val = grp ℓ2.val then rotInner ℓ1 ℓ2 e1 e2 y_U
          else inner ℓ1 ℓ2 e1 e2 y_U
        else 0 := by
    refine Finset.sum_congr rfl fun ℓ1 _ => Finset.sum_congr rfl fun ℓ2 _ => ?_
    by_cases hmod : grp ℓ1.val = grp ℓ2.val
    · simp_rw [if_pos hmod]; exact hrot_eq ℓ1 ℓ2
    · simp_rw [if_neg hmod]
  rw [hrewrite]
  have hbounds :
      ∀ (ℓ1 ℓ2 : Fin 32) (e1 e2 : C) (y_U : ↥U → LR C),
        covAll dig (ℓ1, e1) (fun a : A1 => y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) →
        covAll dig (ℓ2, e2) (fun a : A2 => y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) →
        1 ≤ (hitU U y_U ga_U ℓ1 g1).card ∧ (hitU U y_U ga_U ℓ1 g1).card ≤ n1 ∧
        1 ≤ (hitU U y_U ga_U ℓ2 g2).card ∧ (hitU U y_U ga_U ℓ2 g2).card ≤ n2 := by
    intro ℓ1 ℓ2 e1 e2 y_U hc1 hc2
    have hV1 := hitU_union_left_eq hd12 y_U hg ℓ1
    have hV2 := hitU_union_right_eq hd12 y_U hg ℓ2
    have h1_pos : 1 ≤ (hitU U y_U ga_U ℓ1 g1).card := by
      rw [hV1]
      have hhl : (A1.filter (fun a => ∃ h : a ∈ A1, (y_U ⟨a, Finset.mem_union_left A2 h⟩).1 = ℓ1)).card =
          hitL (fun a : A1 => y_U ⟨a.1, Finset.mem_union_left A2 a.2⟩) ℓ1 := by
        unfold hitL; rw [Finset.card_filter, ← Finset.sum_coe_sort A1]
        refine Finset.sum_congr rfl fun a _ => ?_; simp [a.2]
      rw [hhl]; exact hitL_pos_of_covAll_sub dig ℓ1 e1 _ hc1
    have h1_le : (hitU U y_U ga_U ℓ1 g1).card ≤ n1 := by rw [hV1]; exact Finset.card_filter_le _ _
    have h2_pos : 1 ≤ (hitU U y_U ga_U ℓ2 g2).card := by
      rw [hV2]
      have hhl : (A2.filter (fun a => ∃ h : a ∈ A2, (y_U ⟨a, Finset.mem_union_right A1 h⟩).1 = ℓ2)).card =
          hitL (fun a : A2 => y_U ⟨a.1, Finset.mem_union_right A1 a.2⟩) ℓ2 := by
        unfold hitL; rw [Finset.card_filter, ← Finset.sum_coe_sort A2]
        refine Finset.sum_congr rfl fun a _ => ?_; simp [a.2]
      rw [hhl]; exact hitL_pos_of_covAll_sub dig ℓ2 e2 _ hc2
    have h2_le : (hitU U y_U ga_U ℓ2 g2).card ≤ n2 := by rw [hV2]; exact Finset.card_filter_le _ _
    exact ⟨h1_pos, h1_le, h2_pos, h2_le⟩
  have hcol := twoTd_collapse_ordered dig hTK hK hn1 h12 h72 hUq B_ts B_td hBts_nn hBtd_nn
    1 (by norm_num) rfl rfl hd12 g1 g2 hg rotInner inner
    (fun ℓ1 ℓ2 e1 e2 y_U hmod hc1 hc2 => by
      obtain ⟨h1p, h1l, h2p, h2l⟩ := hbounds ℓ1 ℓ2 e1 e2 y_U hc1 hc2
      have hpeel := peel_td_to_ts_two_of_out dig hg hmod hd12 hd hK hgts_nn hgts_cl hNextTs y_U
      refine hpeel.trans ?_
      rw [hc_card, mul_assoc, mul_one]
      exact mul_le_mul_of_nonneg_left (hOutTs ℓ1 ℓ2 hmod _ _ h1p h1l h2p h2l) (by positivity))
    (fun ℓ1 ℓ2 e1 e2 y_U hmod hc1 hc2 => by
      obtain ⟨h1p, h1l, h2p, h2l⟩ := hbounds ℓ1 ℓ2 e1 e2 y_U hc1 hc2
      have hpeel := peel_td_direct_of_out dig hg hmod U hd hK hgtd_nn hgtd_cl hNextTd ga_U y_U
        (by
          show U.card - ((hitU U y_U ga_U ℓ1 g1).card + (hitU U y_U ga_U ℓ2 g2).card) ≤ 12
          rw [hU_card]; omega)
      refine hpeel.trans ?_
      rw [hc_card, mul_assoc, mul_one]
      exact mul_le_mul_of_nonneg_left (hOutTd ℓ1 ℓ2 hmod _ _ h1p h1l h2p h2l) (by positivity))
  refine hcol.trans ?_
  rw [mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold fTwoTdSat
  refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun r' hr => ?_
  rw [Finset.mem_Ico] at hp hr
  by_cases hp1 : p ≤ n1
  · by_cases hr2 : r' ≤ n2
    · exact mul_le_mul_of_nonneg_left (hComb p r' hp.1 hp1 hr.1 hr2) (kP11_nonneg n1 n2 p r')
    · rw [kP11_gt_zero hn1 h12 h72 hp.1 hp.2 hr.1 hr.2 (Or.inr (by omega)), zero_mul, zero_mul]
  · rw [kP11_gt_zero hn1 h12 h72 hp.1 hp.2 hr.1 hr.2 (Or.inl (by omega)), zero_mul, zero_mul]

/-- **Case `VtdSat`**: `1 ≤ |A1|, |A2| ≤ 7`, `g1 ≠ g2`, bounded via `Mono2Upto q`. -/
theorem epv_twoTdSat_le {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    {q r : ℕ} (hTK : TKSound dig) {K : ℚ} (hK : 0 ≤ K)
    {gts gtd : ℕ → ℕ → ℚ}
    (hgts_nn : ∀ x y, 0 ≤ gts x y) (hgts_cl : Clamped2 8 gts) (hgts_m : Mono2Upto q gts)
    (hgts_sym : Symm2 gts)
    (hgtd_nn : ∀ x y, 0 ≤ gtd x y) (hgtd_cl : Clamped2 8 gtd) (hgtd_m : Mono2Upto q gtd)
    (hgtd_sym : Symm2 gtd)
    (hNextTs : NextLayerVts dig q r K gts) (hNextTd : NextLayerVtd dig q r K gtd)
    {A1 A2 : Finset (Fin q)} (hn1 : 1 ≤ A1.card) (h71 : A1.card ≤ 7)
    (hn2 : 1 ≤ A2.card) (h72 : A2.card ≤ 7)
    (g1 g2 : Fin 4) {dist : Fin q → Fin 4 → ℚ} (hV : ValidTdSat q A1 A2 g1 g2 dist) :
    EPV dig q (r + 1) g1 g2 A1 A2 dist ≤
      (32 * (Fintype.card C : ℚ)) ^ (q + 2) * K /
        (4 * 32 ^ (A1.card + A2.card) * scB96 ^ 2 * 32 ^ (q - (A1.card + A2.card))) *
        fTwoTdSat (q - (A1.card + A2.card)) A1.card A2.card gts gtd := by
  have hcore : ∀ {B1 B2 : Finset (Fin q)} (hB1 : 1 ≤ B1.card) (hB12 : B1.card ≤ B2.card)
      (hB2 : B2.card ≤ 7) {ga gb : Fin 4} (hVB : ValidTdSat q B1 B2 ga gb dist),
      EPV dig q (r + 1) ga gb B1 B2 dist ≤
        (32 * (Fintype.card C : ℚ)) ^ (q + 2) * K /
          (4 * 32 ^ (B1.card + B2.card) * scB96 ^ 2 * 32 ^ (q - (B1.card + B2.card))) *
          fTwoTdSat (q - (B1.card + B2.card)) B1.card B2.card gts gtd := by
    intro B1 B2 hB1 hB12 hB2 ga gb hVB
    let m := q - (B1.card + B2.card)
    let U := B1 ∪ B2
    have hBq : B1.card + B2.card ≤ q := by
      rw [← Finset.card_union_of_disjoint hVB.2.1]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)
    have hUc : Uᶜ.card = m := by
      dsimp only [m, U]
      rw [Finset.card_compl, Fintype.card_fin q, Finset.card_union_of_disjoint hVB.2.1]
    exact epv_twoTdSat_core_ordered dig hTK hK hgts_nn hgts_cl hgtd_nn hgtd_cl
      hNextTs hNextTd hB1 hB12 hB2 ga gb hVB ((op2 30)^[m] gts) ((op2 30)^[m] gtd)
      (op2_iter_nonneg 30 (by norm_num) hgts_nn m)
      (op2_iter_nonneg 30 (by norm_num) hgtd_nn m)
      (fun ℓ1 ℓ2 _ v1 v2 _ hv1 _ hv2 => by
        have hmonoK : Mono2Upto q (fun a b => K * gts a b) :=
          ⟨fun x y hxy => mul_le_mul_of_nonneg_left (hgts_m.1 x y hxy) hK,
           fun x y hxy => mul_le_mul_of_nonneg_left (hgts_m.2 x y hxy) hK⟩
        have hB : v1 + v2 + Uᶜ.card ≤ q := by rw [hUc]; dsimp only [m]; omega
        have hfold := outFold_td_30_le_upto hVB.1 ℓ1 ℓ2 hVB.2.2.1 Uᶜ hmonoK v1 v2 hB
        refine hfold.trans (le_of_eq ?_)
        rw [hUc, op2_iter_mul_const])
      (fun ℓ1 ℓ2 _ v1 v2 _ hv1 _ hv2 => by
        have hmonoK : Mono2Upto q (fun a b => K * gtd a b) :=
          ⟨fun x y hxy => mul_le_mul_of_nonneg_left (hgtd_m.1 x y hxy) hK,
           fun x y hxy => mul_le_mul_of_nonneg_left (hgtd_m.2 x y hxy) hK⟩
        have hB : v1 + v2 + Uᶜ.card ≤ q := by rw [hUc]; dsimp only [m]; omega
        have hfold := outFold_td_30_le_upto hVB.1 ℓ1 ℓ2 hVB.2.2.1 Uᶜ hmonoK v1 v2 hB
        refine hfold.trans (le_of_eq ?_)
        rw [hUc, op2_iter_mul_const])
      (fun p r _ _ _ _ => le_of_eq
        (opB_iter_linear_add_smul 30 1 1 3 gts gtd m p r).symm)
  by_cases h12 : A1.card ≤ A2.card
  · exact hcore hn1 h12 h72 hV
  · have hlt : A2.card < A1.card := Nat.lt_of_not_le h12
    rw [EPV_symm, add_comm A1.card A2.card, ← fTwoTdSat_symm_of_lt hlt hgts_sym hgtd_sym]
    exact hcore hn2 hlt.le h71 hV.symm

/-- **Case `VtdSat`** via `worst30Op` (for small `q`). -/
theorem epv_twoTdSat_le_of_worst30 {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    {q r : ℕ} (hTK : TKSound dig) {K : ℚ} (hK : 0 ≤ K)
    {gts gtd : ℕ → ℕ → ℚ}
    (hgts_nn : ∀ x y, 0 ≤ gts x y) (hgts_cl : Clamped2 8 gts) (hgts_sym : Symm2 gts)
    (hgtd_nn : ∀ x y, 0 ≤ gtd x y) (hgtd_cl : Clamped2 8 gtd) (hgtd_sym : Symm2 gtd)
    (hNextTs : NextLayerVts dig q r K gts) (hNextTd : NextLayerVtd dig q r K gtd)
    {A1 A2 : Finset (Fin q)} (hn1 : 1 ≤ A1.card) (h71 : A1.card ≤ 7)
    (hn2 : 1 ≤ A2.card) (h72 : A2.card ≤ 7)
    (hw : ∀ p r, 1 ≤ p → p ≤ min A1.card A2.card → 1 ≤ r → r ≤ max A1.card A2.card →
      (worst30Op^[q - (A1.card + A2.card)] gts) p r +
        3 * (worst30Op^[q - (A1.card + A2.card)] gtd) p r ≤
      ((op2 30)^[q - (A1.card + A2.card)] (fun x y => gts x y + 3 * gtd x y)) p r)
    (g1 g2 : Fin 4) {dist : Fin q → Fin 4 → ℚ} (hV : ValidTdSat q A1 A2 g1 g2 dist) :
    EPV dig q (r + 1) g1 g2 A1 A2 dist ≤
      (32 * (Fintype.card C : ℚ)) ^ (q + 2) * K /
        (4 * 32 ^ (A1.card + A2.card) * scB96 ^ 2 * 32 ^ (q - (A1.card + A2.card))) *
        fTwoTdSat (q - (A1.card + A2.card)) A1.card A2.card gts gtd := by
  have hcore : ∀ {B1 B2 : Finset (Fin q)} (hB1 : 1 ≤ B1.card) (hB12 : B1.card ≤ B2.card)
      (hB2 : B2.card ≤ 7) {ga gb : Fin 4} (hVB : ValidTdSat q B1 B2 ga gb dist)
      (hwB : ∀ p r, 1 ≤ p → p ≤ B1.card → 1 ≤ r → r ≤ B2.card →
        (worst30Op^[q - (B1.card + B2.card)] gts) p r +
          3 * (worst30Op^[q - (B1.card + B2.card)] gtd) p r ≤
        ((op2 30)^[q - (B1.card + B2.card)] (fun x y => gts x y + 3 * gtd x y)) p r),
      EPV dig q (r + 1) ga gb B1 B2 dist ≤
        (32 * (Fintype.card C : ℚ)) ^ (q + 2) * K /
          (4 * 32 ^ (B1.card + B2.card) * scB96 ^ 2 * 32 ^ (q - (B1.card + B2.card))) *
          fTwoTdSat (q - (B1.card + B2.card)) B1.card B2.card gts gtd := by
    intro B1 B2 hB1 hB12 hB2 ga gb hVB hwB
    let m := q - (B1.card + B2.card)
    let U := B1 ∪ B2
    have hUc : Uᶜ.card = m := by
      dsimp only [m, U]
      rw [Finset.card_compl, Fintype.card_fin q, Finset.card_union_of_disjoint hVB.2.1]
    exact epv_twoTdSat_core_ordered dig hTK hK hgts_nn hgts_cl hgtd_nn hgtd_cl
      hNextTs hNextTd hB1 hB12 hB2 ga gb hVB (worst30Op^[m] gts) (worst30Op^[m] gtd)
      (worst30Op_iter_nonneg hgts_nn m)
      (worst30Op_iter_nonneg hgtd_nn m)
      (fun ℓ1 ℓ2 _ v1 v2 _ _ _ _ => by
        have hfold := outFold_td_worst30_le hVB.1 ℓ1 ℓ2 hVB.2.2.1 Uᶜ (fun a b => K * gts a b) v1 v2
        refine hfold.trans (le_of_eq ?_)
        rw [hUc, worst30Op_iter_mul_const hK gts m v1 v2])
      (fun ℓ1 ℓ2 _ v1 v2 _ _ _ _ => by
        have hfold := outFold_td_worst30_le hVB.1 ℓ1 ℓ2 hVB.2.2.1 Uᶜ (fun a b => K * gtd a b) v1 v2
        refine hfold.trans (le_of_eq ?_)
        rw [hUc, worst30Op_iter_mul_const hK gtd m v1 v2])
      hwB
  by_cases h12 : A1.card ≤ A2.card
  · exact hcore hn1 h12 h72 hV (fun p r hp1 hpA hr1 hrA =>
      hw p r hp1 (by rwa [min_eq_left h12]) hr1 (by rwa [max_eq_right h12]))
  · have hlt : A2.card < A1.card := Nat.lt_of_not_le h12
    rw [EPV_symm, add_comm A1.card A2.card, ← fTwoTdSat_symm_of_lt hlt hgts_sym hgtd_sym]
    exact hcore hn2 hlt.le h71 hV.symm (fun p r hp1 hpA hr1 hrA => by
      simpa [add_comm A1.card A2.card] using
        hw p r hp1 (by rwa [min_eq_right hlt.le]) hr1 (by rwa [max_eq_left hlt.le]))

/-! ### 6c. One-sided (`oneATs`, `oneATd`), saturated (`satSame`, `satDiff`), and Layer-0 `Fin 16` transitions -/

private noncomputable def subEquivFin {q n : ℕ} (A : Finset (Fin q)) (hc : A.card = n) :
    ↥A ≃ Fin n :=
  Fintype.equivFinOfCardEq ((Fintype.card_coe A).trans hc)

private theorem hitU_single_subEquivFin {C : Type} {q n : ℕ} (A : Finset (Fin q))
    (hc : A.card = n) (g : Fin 4) (ℓ : Fin 32) (f : Fin n → LR C) :
    (hitU A (fun u => f (subEquivFin A hc u)) (fun _ => g) ℓ g).card = hitL f ℓ := by
  let e := subEquivFin A hc
  change (Finset.filter (fun a => ∃ h : a ∈ A, (f (e ⟨a, h⟩)).1 = ℓ ∧ g = g) A).card = hitL f ℓ
  rw [Finset.card_filter, ← Finset.sum_coe_sort A]
  unfold hitL
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hmem : a.1 ∈ A := a.2
  simp [hmem]

private theorem covAll_single_subEquivFin_iff {C : Type} {q n : ℕ} (dig : C → Fin 6 → ℕ)
    (A : Finset (Fin q)) (hc : A.card = n) (t : LR C) (f : Fin n → LR C) :
    covAll dig t (fun u : A => f (subEquivFin A hc u)) ↔ covAll dig t f := by
  let e := subEquivFin A hc
  constructor
  · intro h i; obtain ⟨u, hu⟩ := h i; exact ⟨e u, hu⟩
  · intro h i; obtain ⟨j, hj⟩ := h i; exact ⟨e.symm j, by simpa [e] using hj⟩

private theorem oneATs_collapse {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    (hTK : TKSound dig) {K : ℚ} (hK : 0 ≤ K) {n : ℕ} (hn1 : 1 ≤ n) (hn7 : n ≤ 7)
    (B_s : ℕ → ℚ) (hBs_nn : ∀ v, 0 ≤ B_s v)
    (B_ts B_tdSat : ℕ → ℕ → ℚ) (hBts_nn : ∀ p r, 0 ≤ B_ts p r) (hBtd_nn : ∀ p r, 0 ≤ B_tdSat p r)
    {C0 : ℚ} (hC0 : 0 ≤ C0)
    (lhs_same : Fin 32 → C → (Fin n → LR C) → ℚ)
    (lhs_ts : Fin 32 → Fin 32 → C → (Fin n → LR C) → ℚ)
    (lhs_tdSat : Fin 32 → Fin 32 → C → (Fin n → LR C) → ℚ)
    (hL_same : ∀ (ℓ : Fin 32) (e1 : C) (f : Fin n → LR C),
      covAll dig (ℓ, e1) f → lhs_same ℓ e1 f ≤ C0 * (K * B_s (hitL f ℓ)))
    (hL_ts : ∀ (ℓ1 ℓ2 : Fin 32) (e1 : C) (f : Fin n → LR C),
      ℓ1 ≠ ℓ2 → grp ℓ1.val = grp ℓ2.val → covAll dig (ℓ1, e1) f →
        lhs_ts ℓ1 ℓ2 e1 f ≤ C0 * (K * B_ts (hitL f ℓ1) (hitL f ℓ2)))
    (hL_tdSat : ∀ (ℓ1 ℓ2 : Fin 32) (e1 : C) (f : Fin n → LR C),
      grp ℓ1.val ≠ grp ℓ2.val → covAll dig (ℓ1, e1) f →
        lhs_tdSat ℓ1 ℓ2 e1 f ≤ C0 * (K * B_tdSat (hitL f ℓ1) (hitL f ℓ2))) :
    (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ e1 : C, ∑ _e2 : C, ∑ f : Fin n → LR C,
      if covAll dig (ℓ1, e1) f then
        if ℓ1 = ℓ2 then lhs_same ℓ1 e1 f
        else if grp ℓ1.val = grp ℓ2.val then lhs_ts ℓ1 ℓ2 e1 f
        else lhs_tdSat ℓ1 ℓ2 e1 f
      else 0) ≤
    C0 * (Fintype.card C : ℚ) * K * (8 * (Fintype.card C : ℚ) ^ (n + 1) / scB96) *
      ((∑ v ∈ Ico 1 12, kS1a_1 n v * B_s v) +
        ∑ p ∈ Ico 1 9, ∑ r ∈ range 9, (kXAs n p r * B_ts p r + kXAd n p r * B_tdSat p r)) := by
  have hsB_pos : 0 < scB96 := scB96_pos
  let CK := C0 * K
  have hCK : 0 ≤ CK := mul_nonneg hC0 hK
  have hpeel :
      (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ e1 : C, ∑ _e2 : C, ∑ f : Fin n → LR C,
        if covAll dig (ℓ1, e1) f then
          if ℓ1 = ℓ2 then lhs_same ℓ1 e1 f
          else if grp ℓ1.val = grp ℓ2.val then lhs_ts ℓ1 ℓ2 e1 f
          else lhs_tdSat ℓ1 ℓ2 e1 f
        else 0) ≤
      (Fintype.card C : ℚ) * CK *
        ((∑ ℓ : Fin 32, ∑ e1 : C, ∑ f : Fin n → LR C,
            if covAll dig (ℓ, e1) f then B_s (hitL f ℓ) else 0) +
         (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
            if ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val then
              ∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ1, e1) f then B_ts (hitL f ℓ1) (hitL f ℓ2) else 0
            else 0) +
         (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
            if grp ℓ1.val ≠ grp ℓ2.val then
              ∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ1, e1) f then B_tdSat (hitL f ℓ1) (hitL f ℓ2) else 0
            else 0)) := by
    let term : Fin 32 → Fin 32 → ℚ := fun ℓ1 ℓ2 =>
      (Fintype.card C : ℚ) * CK *
        if ℓ1 = ℓ2 then ∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ1, e1) f then B_s (hitL f ℓ1) else 0
        else if grp ℓ1.val = grp ℓ2.val then
          ∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ1, e1) f then B_ts (hitL f ℓ1) (hitL f ℓ2) else 0
        else
          ∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ1, e1) f then B_tdSat (hitL f ℓ1) (hitL f ℓ2) else 0
    have hpt :
        (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ e1 : C, ∑ _e2 : C, ∑ f : Fin n → LR C,
          if covAll dig (ℓ1, e1) f then
            if ℓ1 = ℓ2 then lhs_same ℓ1 e1 f
            else if grp ℓ1.val = grp ℓ2.val then lhs_ts ℓ1 ℓ2 e1 f
            else lhs_tdSat ℓ1 ℓ2 e1 f
          else 0) ≤ ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, term ℓ1 ℓ2 := by
      refine Finset.sum_le_sum fun ℓ1 _ => Finset.sum_le_sum fun ℓ2 _ => ?_
      have he2 : ∀ F : C → (Fin n → LR C) → ℚ,
          (∑ e1 : C, ∑ _e2 : C, ∑ f : Fin n → LR C, F e1 f) =
            (Fintype.card C : ℚ) * ∑ e1 : C, ∑ f : Fin n → LR C, F e1 f := by
        intro F
        calc (∑ e1 : C, ∑ _e2 : C, ∑ f : Fin n → LR C, F e1 f)
            = ∑ e1 : C, (Fintype.card C : ℚ) * ∑ f : Fin n → LR C, F e1 f :=
              Finset.sum_congr rfl fun e1 _ => by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = _ := (Finset.mul_sum _ _ _).symm
      rw [he2]
      dsimp only [term]
      rw [mul_assoc (Fintype.card C : ℚ) CK]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      by_cases heq : ℓ1 = ℓ2
      · subst heq
        simp only [↓reduceIte]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun e1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun f _ => ?_
        by_cases hcov : covAll dig (ℓ1, e1) f
        · simp only [if_pos hcov]
          exact (hL_same ℓ1 e1 f hcov).trans (le_of_eq (by dsimp only [CK]; ring))
        · simp only [if_neg hcov, mul_zero, le_rfl]
      · by_cases hmod : grp ℓ1.val = grp ℓ2.val
        · simp only [heq, ↓reduceIte, hmod]
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun e1 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun f _ => ?_
          by_cases hcov : covAll dig (ℓ1, e1) f
          · simp only [if_pos hcov]
            exact (hL_ts ℓ1 ℓ2 e1 f heq hmod hcov).trans (le_of_eq (by dsimp only [CK]; ring))
          · simp only [if_neg hcov, mul_zero, le_rfl]
        · simp only [heq, ↓reduceIte, hmod]
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun e1 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun f _ => ?_
          by_cases hcov : covAll dig (ℓ1, e1) f
          · simp only [if_pos hcov]
            exact (hL_tdSat ℓ1 ℓ2 e1 f hmod hcov).trans (le_of_eq (by dsimp only [CK]; ring))
          · simp only [if_neg hcov, mul_zero, le_rfl]
    refine hpt.trans (le_of_eq ?_)
    have hdiag : (∑ ℓ : Fin 32,
        if ℓ = ℓ then ∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ, e1) f then B_s (hitL f ℓ) else 0
        else if grp ℓ.val = grp ℓ.val then
          ∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ, e1) f then B_ts (hitL f ℓ) (hitL f ℓ) else 0
        else
          ∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ, e1) f then B_tdSat (hitL f ℓ) (hitL f ℓ) else 0) =
        ∑ ℓ : Fin 32, ∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ, e1) f then B_s (hitL f ℓ) else 0 :=
      Finset.sum_congr rfl fun ℓ _ => if_pos rfl
    have hts' : (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
        if ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val then
          if ℓ1 = ℓ2 then ∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ1, e1) f then B_s (hitL f ℓ1) else 0
          else if grp ℓ1.val = grp ℓ2.val then
            ∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ1, e1) f then B_ts (hitL f ℓ1) (hitL f ℓ2) else 0
          else
            ∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ1, e1) f then B_tdSat (hitL f ℓ1) (hitL f ℓ2) else 0
        else 0) =
        ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
          if ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val then
            ∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ1, e1) f then B_ts (hitL f ℓ1) (hitL f ℓ2) else 0
          else 0 := by
      refine Finset.sum_congr rfl fun ℓ1 _ => Finset.sum_congr rfl fun ℓ2 _ => ?_
      by_cases h : ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val
      · simp [h]
      · simp [h]
    have htd' : (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
        if grp ℓ1.val ≠ grp ℓ2.val then
          if ℓ1 = ℓ2 then ∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ1, e1) f then B_s (hitL f ℓ1) else 0
          else if grp ℓ1.val = grp ℓ2.val then
            ∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ1, e1) f then B_ts (hitL f ℓ1) (hitL f ℓ2) else 0
          else
            ∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ1, e1) f then B_tdSat (hitL f ℓ1) (hitL f ℓ2) else 0
        else 0) =
        ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
          if grp ℓ1.val ≠ grp ℓ2.val then
            ∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ1, e1) f then B_tdSat (hitL f ℓ1) (hitL f ℓ2) else 0
          else 0 := by
      refine Finset.sum_congr rfl fun ℓ1 _ => Finset.sum_congr rfl fun ℓ2 _ => ?_
      by_cases h : grp ℓ1.val ≠ grp ℓ2.val
      · have hne : ℓ1 ≠ ℓ2 := fun h1 => h (congrArg (fun x : Fin 32 => grp x.val) h1)
        simp [h, hne]
      · simp [h]
    dsimp only [term]
    simp_rw [← Finset.mul_sum]
    congr 1
    rw [split_32_pairs, hdiag, hts', htd']
  have hsame_grp :
      (∑ ℓ : Fin 32, ∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ, e1) f then B_s (hitL f ℓ) else 0) =
      ∑ v ∈ Ico 1 12, (∑ ℓ : Fin 32, (locf dig n ℓ v : ℚ)) * B_s v := by
    have hinner : ∀ ℓ : Fin 32,
        (∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ, e1) f then B_s (hitL f ℓ) else 0) =
        ∑ v ∈ Ico 1 12, (locf dig n ℓ v : ℚ) * B_s v := by
      intro ℓ
      have hpart : ∀ (e1 : C) (f : Fin n → LR C),
          (if covAll dig (ℓ, e1) f then B_s (hitL f ℓ) else 0) =
            ∑ v ∈ Ico 1 12, if hitL f ℓ = v ∧ covAll dig (ℓ, e1) f then B_s v else 0 := by
        intro e1 f
        by_cases hc : covAll dig (ℓ, e1) f
        · have h1 : 1 ≤ hitL f ℓ := hitL_pos_of_covAll_sub dig ℓ e1 f hc
          have h2 : hitL f ℓ < 12 := by
            have := hitL_le f ℓ; simp at this; omega
          rw [if_pos hc, Finset.sum_eq_single (hitL f ℓ)]
          · rw [if_pos ⟨rfl, hc⟩]
          · intro v _ hv; rw [if_neg]; rintro ⟨h1', _⟩; exact hv h1'.symm
          · intro hnm; exact absurd (Finset.mem_Ico.2 ⟨h1, h2⟩) hnm
        · rw [if_neg hc]
          exact (Finset.sum_eq_zero fun v _ => if_neg (by rintro ⟨_, h2⟩; exact hc h2)).symm
      calc (∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ, e1) f then B_s (hitL f ℓ) else 0)
          = ∑ e1 : C, ∑ f : Fin n → LR C, ∑ v ∈ Ico 1 12,
              if hitL f ℓ = v ∧ covAll dig (ℓ, e1) f then B_s v else 0 :=
            Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun f _ => hpart e1 f
        _ = ∑ e1 : C, ∑ v ∈ Ico 1 12, ∑ f : Fin n → LR C,
              if hitL f ℓ = v ∧ covAll dig (ℓ, e1) f then B_s v else 0 :=
            Finset.sum_congr rfl fun e1 _ => Finset.sum_comm
        _ = ∑ v ∈ Ico 1 12, ∑ e1 : C, ∑ f : Fin n → LR C,
              if hitL f ℓ = v ∧ covAll dig (ℓ, e1) f then B_s v else 0 :=
            Finset.sum_comm
        _ = ∑ v ∈ Ico 1 12, (locf dig n ℓ v : ℚ) * B_s v := by
            refine Finset.sum_congr rfl fun v _ => ?_
            unfold locf
            push_cast
            rw [Fintype.sum_prod_type]
            simp only [Finset.sum_boole]
            have hrw : ∀ e1 : C,
                (∑ f : Fin n → LR C, if hitL f ℓ = v ∧ covAll dig (ℓ, e1) f then B_s v else 0) =
                (∑ f : Fin n → LR C, if hitL f ℓ = v ∧ covAll dig (ℓ, e1) f then (1 : ℚ) else 0) * B_s v := by
              intro e1
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun f _ => ?_
              split_ifs <;> ring
            simp_rw [hrw, ← Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun e1 _ => ?_
            simp only [Finset.sum_boole]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_mul]
  have hsame_ub :
      (∑ v ∈ Ico 1 12, (∑ ℓ : Fin 32, (locf dig n ℓ v : ℚ)) * B_s v) ≤
      (8 * (Fintype.card C : ℚ) ^ (n + 1) / scB96) * ∑ v ∈ Ico 1 12, kS1a_1 n v * B_s v := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [Finset.mem_Ico] at hv
    by_cases hvn : v ≤ n
    · have h1 := hTK.hS1 n hn1 hn7 v hv.1 hvn
      have h4 : kS1a_1 n v = 4 * kS1_1 n v := kS1a_1_eq_4_mul hn7 (by omega)
      have hle : (∑ ℓ : Fin 32, (locf dig n ℓ v : ℚ)) ≤
          8 * (Fintype.card C : ℚ) ^ (n + 1) / scB96 * kS1a_1 n v := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hsB_pos, h4]
        linarith
      refine (mul_le_mul_of_nonneg_right hle (hBs_nn v)).trans (le_of_eq (by ring))
    · have hz : (∑ ℓ : Fin 32, (locf dig n ℓ v : ℚ)) = 0 :=
        Finset.sum_eq_zero fun ℓ _ => by rw [locf_gt_zero dig (by omega : n < v) ℓ]; norm_num
      rw [hz, zero_mul]
      exact mul_nonneg (by positivity) (mul_nonneg (kS1a_1_nonneg n v) (hBs_nn v))
  have hpair_grp : ∀ (P : Fin 32 → Fin 32 → Prop) [∀ a b, Decidable (P a b)]
      (hPne : ∀ a b, P a b → a ≠ b) (B : ℕ → ℕ → ℚ),
      (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
        if P ℓ1 ℓ2 then ∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ1, e1) f then B (hitL f ℓ1) (hitL f ℓ2) else 0
        else 0) =
      ∑ p ∈ Ico 1 9, ∑ r ∈ range 9,
        (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, if P ℓ1 ℓ2 then (locF dig n ℓ1 ℓ2 p r : ℚ) else 0) * B p r := by
    intro P _ hPne B
    have hinner : ∀ ℓ1 ℓ2 : Fin 32, P ℓ1 ℓ2 →
        (∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ1, e1) f then B (hitL f ℓ1) (hitL f ℓ2) else 0) =
        ∑ p ∈ Ico 1 9, ∑ r ∈ range 9, (locF dig n ℓ1 ℓ2 p r : ℚ) * B p r := by
      intro ℓ1 ℓ2 hP
      have hne := hPne ℓ1 ℓ2 hP
      have hpart : ∀ (e1 : C) (f : Fin n → LR C),
          (if covAll dig (ℓ1, e1) f then B (hitL f ℓ1) (hitL f ℓ2) else 0) =
            ∑ p ∈ Ico 1 9, ∑ r ∈ range 9,
              if hitL f ℓ1 = p ∧ hitL f ℓ2 = r ∧ covAll dig (ℓ1, e1) f then B p r else 0 := by
        intro e1 f
        by_cases hc : covAll dig (ℓ1, e1) f
        · have hp1 : 1 ≤ hitL f ℓ1 := hitL_pos_of_covAll_sub dig ℓ1 e1 f hc
          have hsum := hitL_two_le f ℓ1 ℓ2 hne
          have hp9 : hitL f ℓ1 < 9 := by omega
          have hr9 : hitL f ℓ2 < 9 := by omega
          rw [if_pos hc, Finset.sum_eq_single (hitL f ℓ1)]
          · rw [Finset.sum_eq_single (hitL f ℓ2)]
            · rw [if_pos ⟨rfl, rfl, hc⟩]
            · intro r _ hr; rw [if_neg]; rintro ⟨_, h2, _⟩; exact hr h2.symm
            · intro hnm; exact absurd (Finset.mem_range.2 hr9) hnm
          · intro p _ hp
            exact Finset.sum_eq_zero fun r _ => if_neg (by rintro ⟨h1, _⟩; exact hp h1.symm)
          · intro hnm; exact absurd (Finset.mem_Ico.2 ⟨hp1, hp9⟩) hnm
        · rw [if_neg hc]
          exact (Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun r _ =>
            if_neg (by rintro ⟨_, _, h3⟩; exact hc h3)).symm
      calc (∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ1, e1) f then B (hitL f ℓ1) (hitL f ℓ2) else 0)
          = ∑ e1 : C, ∑ f : Fin n → LR C, ∑ p ∈ Ico 1 9, ∑ r ∈ range 9,
              if hitL f ℓ1 = p ∧ hitL f ℓ2 = r ∧ covAll dig (ℓ1, e1) f then B p r else 0 :=
            Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun f _ => hpart e1 f
        _ = ∑ e1 : C, ∑ p ∈ Ico 1 9, ∑ r ∈ range 9, ∑ f : Fin n → LR C,
              if hitL f ℓ1 = p ∧ hitL f ℓ2 = r ∧ covAll dig (ℓ1, e1) f then B p r else 0 :=
            Finset.sum_congr rfl fun e1 _ => sum_pull2 Finset.univ (Ico 1 9) (range 9) _
        _ = ∑ p ∈ Ico 1 9, ∑ r ∈ range 9, ∑ e1 : C, ∑ f : Fin n → LR C,
              if hitL f ℓ1 = p ∧ hitL f ℓ2 = r ∧ covAll dig (ℓ1, e1) f then B p r else 0 :=
            sum_pull2 Finset.univ (Ico 1 9) (range 9) _
        _ = ∑ p ∈ Ico 1 9, ∑ r ∈ range 9, (locF dig n ℓ1 ℓ2 p r : ℚ) * B p r := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
            unfold locF
            push_cast
            rw [Fintype.sum_prod_type]
            have hrw : ∀ e1 : C,
                (∑ f : Fin n → LR C, if hitL f ℓ1 = p ∧ hitL f ℓ2 = r ∧ covAll dig (ℓ1, e1) f then B p r else 0) =
                (∑ f : Fin n → LR C, if hitL f ℓ1 = p ∧ hitL f ℓ2 = r ∧ covAll dig (ℓ1, e1) f then (1 : ℚ) else 0) * B p r := by
              intro e1
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun f _ => ?_
              split_ifs <;> ring
            simp_rw [hrw, ← Finset.sum_mul]
    have hsplit : ∀ ℓ1 ℓ2 : Fin 32,
        (if P ℓ1 ℓ2 then ∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ1, e1) f then B (hitL f ℓ1) (hitL f ℓ2) else 0
         else 0) =
        ∑ p ∈ Ico 1 9, ∑ r ∈ range 9,
          (if P ℓ1 ℓ2 then (locF dig n ℓ1 ℓ2 p r : ℚ) else 0) * B p r := by
      intro ℓ1 ℓ2
      by_cases hP : P ℓ1 ℓ2
      · simp only [hP, ↓reduceIte]; exact hinner ℓ1 ℓ2 hP
      · simp [hP]
    simp_rw [hsplit]
    have hs1 : ∀ ℓ1 : Fin 32,
        (∑ ℓ2 : Fin 32, ∑ p ∈ Ico 1 9, ∑ r ∈ range 9,
          (if P ℓ1 ℓ2 then (locF dig n ℓ1 ℓ2 p r : ℚ) else 0) * B p r) =
        ∑ p ∈ Ico 1 9, ∑ r ∈ range 9, ∑ ℓ2 : Fin 32,
          (if P ℓ1 ℓ2 then (locF dig n ℓ1 ℓ2 p r : ℚ) else 0) * B p r :=
      fun _ => sum_pull2 Finset.univ (Ico 1 9) (range 9) _
    simp_rw [hs1]
    rw [sum_pull2 Finset.univ (Ico 1 9) (range 9) _]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
    simp_rw [← Finset.sum_mul]
  have hts_grp := hpair_grp (fun ℓ1 ℓ2 => ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val) (fun _ _ h => h.1) B_ts
  have htd_grp := hpair_grp (fun ℓ1 ℓ2 => grp ℓ1.val ≠ grp ℓ2.val)
    (fun _ _ h heq => h (congrArg (fun x : Fin 32 => grp x.val) heq)) B_tdSat
  have hts_ub :
      (∑ p ∈ Ico 1 9, ∑ r ∈ range 9,
        (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
          if ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val then (locF dig n ℓ1 ℓ2 p r : ℚ) else 0) * B_ts p r) ≤
      (8 * (Fintype.card C : ℚ) ^ (n + 1) / scB96) *
        ∑ p ∈ Ico 1 9, ∑ r ∈ range 9, kXAs n p r * B_ts p r := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    rw [Finset.mem_Ico] at hp
    change offF1_ts dig n p r * B_ts p r ≤ _
    by_cases hpr : p ≤ n ∧ r < n
    · have h1 := hTK.hXAs n hn1 hn7 p hp.1 hpr.1 r hpr.2
      have hle : offF1_ts dig n p r ≤ 8 * (Fintype.card C : ℚ) ^ (n + 1) / scB96 * kXAs n p r := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hsB_pos]; exact h1
      refine (mul_le_mul_of_nonneg_right hle (hBts_nn p r)).trans (le_of_eq (by ring))
    · have hgt : n < p + r := by omega
      have hz : offF1_ts dig n p r = 0 := by
        unfold offF1_ts
        exact Finset.sum_eq_zero fun ℓ1 _ => Finset.sum_eq_zero fun ℓ2 _ => by
          split_ifs with h
          · simp [locF_sum_gt_zero dig hgt h.1]
          · rfl
      rw [hz, zero_mul]
      exact mul_nonneg (by positivity) (mul_nonneg (kXAs_nonneg n p r) (hBts_nn p r))
  have htd_ub :
      (∑ p ∈ Ico 1 9, ∑ r ∈ range 9,
        (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
          if grp ℓ1.val ≠ grp ℓ2.val then (locF dig n ℓ1 ℓ2 p r : ℚ) else 0) * B_tdSat p r) ≤
      (8 * (Fintype.card C : ℚ) ^ (n + 1) / scB96) *
        ∑ p ∈ Ico 1 9, ∑ r ∈ range 9, kXAd n p r * B_tdSat p r := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    rw [Finset.mem_Ico] at hp
    change offF1_td dig n p r * B_tdSat p r ≤ _
    by_cases hpr : p ≤ n ∧ r < n
    · have h1 := hTK.hXAd n hn1 hn7 p hp.1 hpr.1 r hpr.2
      have hle : offF1_td dig n p r ≤ 8 * (Fintype.card C : ℚ) ^ (n + 1) / scB96 * kXAd n p r := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hsB_pos]; exact h1
      refine (mul_le_mul_of_nonneg_right hle (hBtd_nn p r)).trans (le_of_eq (by ring))
    · have hgt : n < p + r := by omega
      have hz : offF1_td dig n p r = 0 := by
        unfold offF1_td
        exact Finset.sum_eq_zero fun ℓ1 _ => Finset.sum_eq_zero fun ℓ2 _ => by
          split_ifs with h
          · have hne : ℓ1 ≠ ℓ2 := fun h1 => h (congrArg (fun x : Fin 32 => grp x.val) h1)
            simp [locF_sum_gt_zero dig hgt hne]
          · rfl
      rw [hz, zero_mul]
      exact mul_nonneg (by positivity) (mul_nonneg (kXAd_nonneg n p r) (hBtd_nn p r))
  refine hpeel.trans ?_
  rw [hsame_grp, hts_grp, htd_grp]
  have hsum_le :
      (∑ v ∈ Ico 1 12, (∑ ℓ : Fin 32, (locf dig n ℓ v : ℚ)) * B_s v) +
        (∑ p ∈ Ico 1 9, ∑ r ∈ range 9,
          (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
            if ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val then (locF dig n ℓ1 ℓ2 p r : ℚ) else 0) * B_ts p r) +
        (∑ p ∈ Ico 1 9, ∑ r ∈ range 9,
          (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
            if grp ℓ1.val ≠ grp ℓ2.val then (locF dig n ℓ1 ℓ2 p r : ℚ) else 0) * B_tdSat p r) ≤
      (8 * (Fintype.card C : ℚ) ^ (n + 1) / scB96) *
        ((∑ v ∈ Ico 1 12, kS1a_1 n v * B_s v) +
          ∑ p ∈ Ico 1 9, ∑ r ∈ range 9, (kXAs n p r * B_ts p r + kXAd n p r * B_tdSat p r)) := by
    refine (add_le_add (add_le_add hsame_ub hts_ub) htd_ub).trans (le_of_eq ?_)
    rw [← mul_add, ← mul_add, add_assoc]
    congr 1
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (Nat.cast_nonneg _) hCK)).trans (le_of_eq ?_)
  dsimp only [CK]
  ring

private theorem epv_oneATs_core {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    {q r : ℕ} (hTK : TKSound dig) {K : ℚ} (hK : 0 ≤ K)
    {gs : ℕ → ℚ} (hgs_nn : ∀ x, 0 ≤ gs x) (hgs_cl : Clamped1 11 gs)
    {gts gtdSat : ℕ → ℕ → ℚ}
    (hgts_nn : ∀ x y, 0 ≤ gts x y) (hgts_cl : Clamped2 8 gts)
    (hgtd_nn : ∀ x y, 0 ≤ gtdSat x y) (hgtd_cl : Clamped2 8 gtdSat)
    (hNextS : NextLayerVs dig q r K gs) (hNextTs : NextLayerVts dig q r K gts)
    (hNextTdSat : NextLayerVtdSat dig q r K gtdSat)
    {A1 A2 : Finset (Fin q)} (hn1 : 1 ≤ A1.card) (h71 : A1.card ≤ 7)
    (g : Fin 4) {dist : Fin q → Fin 4 → ℚ} (hV : ValidTs q A1 A2 g dist)
    (B_s : ℕ → ℚ) (hBs_nn : ∀ v, 0 ≤ B_s v)
    (B_ts B_tdSat : ℕ → ℕ → ℚ) (hBts_nn : ∀ p r, 0 ≤ B_ts p r) (hBtd_nn : ∀ p r, 0 ≤ B_tdSat p r)
    (hOutS : ∀ (ℓ : Fin 32) (v : ℕ), 1 ≤ v → v ≤ A1.card →
      outFold g g ℓ ℓ dist A1ᶜ (fun a _ => K * gs a) v v ≤ K * B_s v)
    (hOutTs : ∀ (ℓ1 ℓ2 : Fin 32), ℓ1 ≠ ℓ2 → grp ℓ1.val = grp ℓ2.val →
      ∀ v x : ℕ, 1 ≤ v → v + x ≤ A1.card →
        outFold g g ℓ1 ℓ2 dist A1ᶜ (fun a b => K * gts a b) v x ≤ K * B_ts v x)
    (hOutTd : ∀ (ℓ1 ℓ2 : Fin 32), grp ℓ1.val ≠ grp ℓ2.val →
      ∀ v x : ℕ, 1 ≤ v → v + x ≤ A1.card →
        outFold g g ℓ1 ℓ2 dist A1ᶜ (fun a b => K * gtdSat a b) v x ≤ K * B_tdSat v x) :
    EPV dig q (r + 1) g g A1 A2 dist ≤
      (32 * (Fintype.card C : ℚ)) ^ (q + 2) * K /
        (128 * 32 ^ A1.card * scB96 * 32 ^ (q - A1.card)) *
        ((∑ v ∈ Ico 1 12, kS1a_1 A1.card v * B_s v) +
          ∑ p ∈ Ico 1 9, ∑ r ∈ range 9, (kXAs A1.card p r * B_ts p r + kXAd A1.card p r * B_tdSat p r)) := by
  by_cases hC0 : IsEmpty C
  · rw [epv_eq_zero_of_isEmpty_C]
    have hf : 0 ≤ (∑ v ∈ Ico 1 12, kS1a_1 A1.card v * B_s v) +
        ∑ p ∈ Ico 1 9, ∑ r ∈ range 9, (kXAs A1.card p r * B_ts p r + kXAd A1.card p r * B_tdSat p r) :=
      add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (kS1a_1_nonneg _ _) (hBs_nn v))
        (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun r' _ => add_nonneg
          (mul_nonneg (kXAs_nonneg _ _ _) (hBts_nn p r')) (mul_nonneg (kXAd_nonneg _ _ _) (hBtd_nn p r')))
    have hs := scB96_pos
    positivity
  rw [not_isEmpty_iff] at hC0
  have hC : (0 : ℚ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hsB := scB96_pos
  set n := A1.card
  have hnq : n ≤ q := (Finset.card_le_univ A1).trans_eq (Fintype.card_fin q)
  have hcA : A1ᶜ.card = q - n := card_compl_fin A1
  let P : Fin 32 → Fin 32 → C → C → (↥A1 → LR C) → Prop :=
    fun ℓ1 _ e1 _ y_A => covAll dig (ℓ1, e1) y_A
  have hunf := epv_unfold_splitU_le dig (r := r) g g A1 A2 A1 P (fun _ _ _ hc => hc.1)
    hV.2.1 (fun _ => g) (fun a => hV.2.2.1 a.1 a.2)
  let inner : Fin 32 → Fin 32 → (↥A1 → LR C) → ℚ := fun ℓ1 ℓ2 y_A =>
    ∑ ga_s : ↥A1ᶜ → Fin 4, (∏ a : ↥A1ᶜ, dist a.1 (ga_s a)) *
      ∑ y_s : ↥A1ᶜ → LR C,
        let V1 := hitU A1 y_A (fun _ => g) ℓ1 g
        let V2 := hitU A1 y_A (fun _ => g) ℓ2 g
        let H1 := A1ᶜ.filter fun a => ∃ h : a ∈ A1ᶜ, isHit1 g ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
        let H2 := A1ᶜ.filter fun a => ∃ h : a ∈ A1ᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g
        let d' : Fin q → Fin 4 → ℚ := fun a =>
          if h : a ∈ A1ᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
          else detDist (grp (y_A ⟨a, not_mem_compl_not h⟩).1.val)
        EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d'
  have hrot : ∀ (ℓ1 ℓ2 : Fin 32) (e1 : C),
      (∑ y_A : ↥A1 → LR C, if covAll dig (ℓ1, e1) y_A then inner ℓ1 ℓ2 y_A else 0) =
      ∑ y_A : ↥A1 → LR C, if covAll dig (ℓ1, e1) y_A then
        (1 / 4 : ℚ) ^ n * ∑ k : ↥A1 → Fin 4, inner ℓ1 ℓ2 (rotLREquiv ℓ1 ℓ2 k y_A) else 0 := by
    intro ℓ1 ℓ2 e1
    have hPeq : ∀ (k : ↥A1 → Fin 4) (y_A : ↥A1 → LR C),
        covAll dig (ℓ1, e1) (rotLREquiv ℓ1 ℓ2 k y_A) ↔ covAll dig (ℓ1, e1) y_A := fun k y_A =>
      rotLR_cov1 dig ℓ1 ℓ2 e1 k y_A
    have hk : ∀ k : ↥A1 → Fin 4,
        (∑ y_A : ↥A1 → LR C, if covAll dig (ℓ1, e1) (rotLREquiv ℓ1 ℓ2 k y_A) then
          inner ℓ1 ℓ2 (rotLREquiv ℓ1 ℓ2 k y_A) else 0) =
        ∑ y_A : ↥A1 → LR C, if covAll dig (ℓ1, e1) y_A then inner ℓ1 ℓ2 y_A else 0 :=
      fun k => Fintype.sum_equiv (rotLREquiv ℓ1 ℓ2 k) _ _ (fun _ => rfl)
    calc (∑ y_A : ↥A1 → LR C, if covAll dig (ℓ1, e1) y_A then inner ℓ1 ℓ2 y_A else 0)
        = (1 / 4 : ℚ) ^ n * ∑ k : ↥A1 → Fin 4,
            ∑ y_A : ↥A1 → LR C, if covAll dig (ℓ1, e1) y_A then inner ℓ1 ℓ2 y_A else 0 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
            Fintype.card_fin, nsmul_eq_mul, one_div, inv_pow, ← mul_assoc]
          have h4 : (4 : ℚ) ^ n ≠ 0 := by positivity
          push_cast; rw [inv_mul_cancel₀ h4, one_mul]
      _ = (1 / 4 : ℚ) ^ n * ∑ k : ↥A1 → Fin 4,
            ∑ y_A : ↥A1 → LR C, if covAll dig (ℓ1, e1) (rotLREquiv ℓ1 ℓ2 k y_A) then
              inner ℓ1 ℓ2 (rotLREquiv ℓ1 ℓ2 k y_A) else 0 := by
          congr 1; exact Finset.sum_congr rfl fun k _ => (hk k).symm
      _ = _ := by
          conv_lhs =>
            rw [Finset.mul_sum]; arg 2; ext k; rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y_A _ => ?_
          rw [← Finset.mul_sum]
          by_cases hc : covAll dig (ℓ1, e1) y_A
          · rw [if_pos hc]; congr 1
            exact Finset.sum_congr rfl fun k _ => if_pos ((hPeq k y_A).2 hc)
          · rw [if_neg hc]; apply mul_eq_zero_of_right
            exact Finset.sum_eq_zero fun k _ => if_neg (mt (hPeq k y_A).1 hc)
  let e := subEquivFin A1 (rfl : n = n)
  let eFun : (↥A1 → LR C) ≃ (Fin n → LR C) :=
    { toFun := fun y i => y (e.symm i)
      invFun := fun f u => f (e u)
      left_inv := fun y => funext fun u => congrArg y (e.symm_apply_apply u)
      right_inv := fun f => funext fun i => congrArg f (e.apply_symm_apply i) }
  have heFun_symm : ∀ (f : Fin n → LR C), eFun.symm f = fun u => f (e u) := fun _ => rfl
  have hrewrite :
      (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ e1 : C, ∑ _e2 : C, ∑ y_A : ↥A1 → LR C,
        if P ℓ1 ℓ2 e1 _e2 y_A then inner ℓ1 ℓ2 y_A else 0) =
      ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ e1 : C, ∑ _e2 : C, ∑ f : Fin n → LR C,
        if covAll dig (ℓ1, e1) f then
          if ℓ1 = ℓ2 then (1 / 4 : ℚ) ^ n * ∑ k : ↥A1 → Fin 4, inner ℓ1 ℓ1 (rotLREquiv ℓ1 ℓ1 k (fun u => f (e u)))
          else if grp ℓ1.val = grp ℓ2.val then
            (1 / 4 : ℚ) ^ n * ∑ k : ↥A1 → Fin 4, inner ℓ1 ℓ2 (rotLREquiv ℓ1 ℓ2 k (fun u => f (e u)))
          else inner ℓ1 ℓ2 (fun u => f (e u))
        else 0 := by
    refine Finset.sum_congr rfl fun ℓ1 _ => Finset.sum_congr rfl fun ℓ2 _ =>
      Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun _e2 _ => ?_
    by_cases heq : ℓ1 = ℓ2
    · subst heq
      rw [hrot ℓ1 ℓ1 e1]
      rw [← Equiv.sum_comp eFun.symm]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hc : covAll dig (ℓ1, e1) f
      · have hc' : covAll dig (ℓ1, e1) (fun u => f (e u)) :=
          (covAll_single_subEquivFin_iff dig A1 rfl (ℓ1, e1) f).2 hc
        simp only [heFun_symm, hc, hc', ↓reduceIte]
      · have hc' : ¬ covAll dig (ℓ1, e1) (fun u => f (e u)) :=
          mt (covAll_single_subEquivFin_iff dig A1 rfl (ℓ1, e1) f).1 hc
        simp only [heFun_symm, hc, hc', ↓reduceIte]
    · by_cases hmod : grp ℓ1.val = grp ℓ2.val
      · rw [hrot ℓ1 ℓ2 e1]
        rw [← Equiv.sum_comp eFun.symm]
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases hc : covAll dig (ℓ1, e1) f
        · have hc' : covAll dig (ℓ1, e1) (fun u => f (e u)) :=
            (covAll_single_subEquivFin_iff dig A1 rfl (ℓ1, e1) f).2 hc
          simp only [heFun_symm, hc, hc', heq, ↓reduceIte, hmod]
        · have hc' : ¬ covAll dig (ℓ1, e1) (fun u => f (e u)) :=
            mt (covAll_single_subEquivFin_iff dig A1 rfl (ℓ1, e1) f).1 hc
          simp only [heFun_symm, hc, hc', ↓reduceIte]
      · rw [← Equiv.sum_comp eFun.symm]
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases hc : covAll dig (ℓ1, e1) f
        · have hc' : covAll dig (ℓ1, e1) (fun u => f (e u)) :=
            (covAll_single_subEquivFin_iff dig A1 rfl (ℓ1, e1) f).2 hc
          simp only [P, heFun_symm, hc, hc', heq, ↓reduceIte, hmod]
        · have hc' : ¬ covAll dig (ℓ1, e1) (fun u => f (e u)) :=
            mt (covAll_single_subEquivFin_iff dig A1 rfl (ℓ1, e1) f).1 hc
          simp only [P, heFun_symm, hc, hc', ↓reduceIte]
  refine hunf.trans ?_
  change (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ e1 : C, ∑ _e2 : C, ∑ y_A : ↥A1 → LR C,
    if P ℓ1 ℓ2 e1 _e2 y_A then inner ℓ1 ℓ2 y_A else 0) ≤ _
  rw [hrewrite]
  have hhit1 : ∀ (ℓ : Fin 32) (f : Fin n → LR C),
      (hitU A1 (fun u => f (e u)) (fun _ => g) ℓ g).card = hitL f ℓ := fun ℓ f =>
    hitU_single_subEquivFin A1 (rfl : n = n) g ℓ f
  have hcol := oneATs_collapse dig hTK hK hn1 h71 B_s hBs_nn B_ts B_tdSat hBts_nn hBtd_nn
    (C0 := (Fintype.card C : ℚ) ^ (q - n)) (by positivity)
    (fun ℓ e1 f => (1 / 4 : ℚ) ^ n * ∑ k : ↥A1 → Fin 4, inner ℓ ℓ (rotLREquiv ℓ ℓ k (fun u => f (e u))))
    (fun ℓ1 ℓ2 _ f => (1 / 4 : ℚ) ^ n * ∑ k : ↥A1 → Fin 4, inner ℓ1 ℓ2 (rotLREquiv ℓ1 ℓ2 k (fun u => f (e u))))
    (fun ℓ1 ℓ2 _ f => inner ℓ1 ℓ2 (fun u => f (e u)))
    (fun ℓ e1 f hc => by
      have hpeel := peel_rotLR_same_of_out dig g ℓ A1 hV.2.1 hK hgs_nn hgs_cl hNextS (fun u => f (e u))
      refine hpeel.trans ?_
      rw [hcA, hhit1 ℓ f]
      have h1 : 1 ≤ hitL f ℓ := hitL_pos_of_covAll_sub dig ℓ e1 f hc
      have h2 : hitL f ℓ ≤ n := by simpa using hitL_le f ℓ
      exact mul_le_mul_of_nonneg_left (hOutS ℓ (hitL f ℓ) h1 h2) (by positivity))
    (fun ℓ1 ℓ2 e1 f hne hmod hc => by
      have hpeel := peel_rotLR_ts_of_out dig g hne hmod A1 hV.2.1 hK hgts_nn hgts_cl hNextTs
        (fun u => f (e u))
      refine hpeel.trans ?_
      rw [hcA, hhit1 ℓ1 f, hhit1 ℓ2 f]
      have h1 : 1 ≤ hitL f ℓ1 := hitL_pos_of_covAll_sub dig ℓ1 e1 f hc
      have h2 : hitL f ℓ1 + hitL f ℓ2 ≤ n := hitL_two_le f ℓ1 ℓ2 hne
      exact mul_le_mul_of_nonneg_left (hOutTs ℓ1 ℓ2 hne hmod _ _ h1 h2) (by positivity))
    (fun ℓ1 ℓ2 e1 f hmod hc => by
      have hne : ℓ1 ≠ ℓ2 := fun h => hmod (congrArg (fun x : Fin 32 => grp x.val) h)
      have hpeel := peel_ts_to_tdSat_of_out dig g hmod A1 hV.2.1 hK hgtd_nn hgtd_cl hNextTdSat
        (fun u => f (e u))
      refine hpeel.trans ?_
      rw [hcA, hhit1 ℓ1 f, hhit1 ℓ2 f]
      have h1 : 1 ≤ hitL f ℓ1 := hitL_pos_of_covAll_sub dig ℓ1 e1 f hc
      have h2 : hitL f ℓ1 + hitL f ℓ2 ≤ n := hitL_two_le f ℓ1 ℓ2 hne
      exact mul_le_mul_of_nonneg_left (hOutTd ℓ1 ℓ2 hmod _ _ h1 h2) (by positivity))
  refine hcol.trans (le_of_eq ?_)
  rw [show (Fintype.card C : ℚ) ^ (q - n) * (Fintype.card C : ℚ) * K *
        (8 * (Fintype.card C : ℚ) ^ (n + 1) / scB96) =
      K * ((Fintype.card C : ℚ) ^ (q - n) * (Fintype.card C : ℚ) *
        (8 * (Fintype.card C : ℚ) ^ (n + 1) / scB96)) by ring,
    alg_oneATs hnq hC hsB]
  ring

/-- **Case `oneATs`**: `1 ≤ |A1| ≤ 7`, `8 ≤ |A2|`, `g1 = g2 = g`, bounded via `Mono1Upto q`, `Mono2Upto q`. -/
theorem epv_oneATs_le {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    {q r : ℕ} (hTK : TKSound dig) {K : ℚ} (hK : 0 ≤ K)
    {gs : ℕ → ℚ} (hgs_nn : ∀ x, 0 ≤ gs x) (hgs_cl : Clamped1 11 gs) (hgs_m : Mono1Upto q gs)
    {gts gtdSat : ℕ → ℕ → ℚ}
    (hgts_nn : ∀ x y, 0 ≤ gts x y) (hgts_cl : Clamped2 8 gts) (hgts_m : Mono2Upto q gts)
    (hgtd_nn : ∀ x y, 0 ≤ gtdSat x y) (hgtd_cl : Clamped2 8 gtdSat) (hgtd_m : Mono2Upto q gtdSat)
    (hNextS : NextLayerVs dig q r K gs) (hNextTs : NextLayerVts dig q r K gts)
    (hNextTdSat : NextLayerVtdSat dig q r K gtdSat)
    {A1 A2 : Finset (Fin q)} (hn1 : 1 ≤ A1.card) (h71 : A1.card ≤ 7)
    (g : Fin 4) {dist : Fin q → Fin 4 → ℚ} (hV : ValidTs q A1 A2 g dist) :
    EPV dig q (r + 1) g g A1 A2 dist ≤
      (32 * (Fintype.card C : ℚ)) ^ (q + 2) * K /
        (128 * 32 ^ A1.card * scB96 * 32 ^ (q - A1.card)) *
        fOneATs (q - A1.card) A1.card gs gts gtdSat := by
  let m := q - A1.card
  have hnq : A1.card ≤ q := (Finset.card_le_univ A1).trans_eq (Fintype.card_fin q)
  have hcA : A1ᶜ.card = m := card_compl_fin A1
  have hmonoS : Mono1Upto q (fun a => K * gs a) :=
    fun x hx => mul_le_mul_of_nonneg_left (hgs_m x hx) hK
  have hmonoTs : Mono2Upto q (fun a b => K * gts a b) :=
    ⟨fun x y hxy => mul_le_mul_of_nonneg_left (hgts_m.1 x y hxy) hK,
     fun x y hxy => mul_le_mul_of_nonneg_left (hgts_m.2 x y hxy) hK⟩
  have hmonoTd : Mono2Upto q (fun a b => K * gtdSat a b) :=
    ⟨fun x y hxy => mul_le_mul_of_nonneg_left (hgtd_m.1 x y hxy) hK,
     fun x y hxy => mul_le_mul_of_nonneg_left (hgtd_m.2 x y hxy) hK⟩
  have hcore := epv_oneATs_core dig hTK hK hgs_nn hgs_cl hgts_nn hgts_cl hgtd_nn hgtd_cl
    hNextS hNextTs hNextTdSat hn1 h71 g hV
    ((op1 31)^[m] gs) (op1_iter_nonneg 31 (by norm_num) hgs_nn m)
    ((op2 30)^[m] gts) ((op2 30)^[m] gtdSat)
    (op2_iter_nonneg 30 (by norm_num) hgts_nn m) (op2_iter_nonneg 30 (by norm_num) hgtd_nn m)
    (fun ℓ v _ hvn => by
      have hB : v + A1ᶜ.card ≤ q := by rw [hcA]; omega
      have hfold := outFold_same_31_le_upto g ℓ hV.2.1 A1ᶜ hmonoS v hB
      refine hfold.trans (le_of_eq ?_)
      rw [hcA]; exact opA_iter_mul_const K 31 1 gs m v)
    (fun ℓ1 ℓ2 hne _ v x _ hvx => by
      have hB : v + x + A1ᶜ.card ≤ q := by rw [hcA]; omega
      have hfold := outFold_ts_30_le_upto g hne hV.2.1 A1ᶜ hmonoTs v x hB
      refine hfold.trans (le_of_eq ?_)
      rw [hcA, op2_iter_mul_const])
    (fun ℓ1 ℓ2 hmod v x _ hvx => by
      have hne : ℓ1 ≠ ℓ2 := fun h => hmod (congrArg (fun z : Fin 32 => grp z.val) h)
      have hB : v + x + A1ᶜ.card ≤ q := by rw [hcA]; omega
      have hfold := outFold_ts_30_le_upto g hne hV.2.1 A1ᶜ hmonoTd v x hB
      refine hfold.trans (le_of_eq ?_)
      rw [hcA, op2_iter_mul_const])
  exact hcore

/-- **Case `oneATs`** for `q = 9, 10`: `gtdSat` uses at most 1 outsider beyond `A2`. -/
theorem epv_oneATs_le_q9_10 {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    {q r : ℕ} (hq : q = 9 ∨ q = 10) (hTK : TKSound dig) {K : ℚ} (hK : 0 ≤ K)
    {gs : ℕ → ℚ} (hgs_nn : ∀ x, 0 ≤ gs x) (hgs_cl : Clamped1 11 gs) (hgs_m : Mono1Upto q gs)
    {gts gtdSat : ℕ → ℕ → ℚ}
    (hgts_nn : ∀ x y, 0 ≤ gts x y) (hgts_cl : Clamped2 8 gts) (hgts_m : Mono2Upto q gts)
    (hgtd_nn : ∀ x y, 0 ≤ gtdSat x y) (hgtd_cl : Clamped2 8 gtdSat)
    (h10 : q = 10 → 32 * (op2 30)^[8] gtdSat 1 0 ≤ (op2 30)^[9] gtdSat 1 0)
    (hNextS : NextLayerVs dig q r K gs) (hNextTs : NextLayerVts dig q r K gts)
    (hNextTdSat : NextLayerVtdSat dig q r K gtdSat)
    {A1 A2 : Finset (Fin q)} (hn1 : 1 ≤ A1.card) (h71 : A1.card ≤ 7) (hn2 : 8 ≤ A2.card)
    (g : Fin 4) {dist : Fin q → Fin 4 → ℚ} (hV : ValidTs q A1 A2 g dist) :
    EPV dig q (r + 1) g g A1 A2 dist ≤
      (32 * (Fintype.card C : ℚ)) ^ (q + 2) * K /
        (128 * 32 ^ A1.card * scB96 * 32 ^ (q - A1.card)) *
        fOneATs (q - A1.card) A1.card gs gts gtdSat := by
  let m := q - A1.card
  have hnq : A1.card ≤ q := (Finset.card_le_univ A1).trans_eq (Fintype.card_fin q)
  have hcA : A1ᶜ.card = m := card_compl_fin A1
  have hmonoS : Mono1Upto q (fun a => K * gs a) :=
    fun x hx => mul_le_mul_of_nonneg_left (hgs_m x hx) hK
  have hmonoTs : Mono2Upto q (fun a b => K * gts a b) :=
    ⟨fun x y hxy => mul_le_mul_of_nonneg_left (hgts_m.1 x y hxy) hK,
     fun x y hxy => mul_le_mul_of_nonneg_left (hgts_m.2 x y hxy) hK⟩
  have hsub2 : A2 ⊆ A1ᶜ := fun a ha => Finset.mem_compl.2 (Finset.disjoint_right.1 hV.1 ha)
  let S := A1ᶜ \ A2
  have hdisj : Disjoint S A2 := disjoint_sdiff_self_left
  have hunion : S ∪ A2 = A1ᶜ := Finset.sdiff_union_of_subset hsub2
  have hScard : S.card + A2.card = m := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hcA]
  exact epv_oneATs_core dig hTK hK hgs_nn hgs_cl hgts_nn hgts_cl hgtd_nn hgtd_cl
    hNextS hNextTs hNextTdSat hn1 h71 g hV
    ((op1 31)^[m] gs) (op1_iter_nonneg 31 (by norm_num) hgs_nn m)
    ((op2 30)^[m] gts) ((op2 30)^[m] gtdSat)
    (op2_iter_nonneg 30 (by norm_num) hgts_nn m) (op2_iter_nonneg 30 (by norm_num) hgtd_nn m)
    (fun ℓ v _ hvn => by
      have hB : v + A1ᶜ.card ≤ q := by rw [hcA]; omega
      have hfold := outFold_same_31_le_upto g ℓ hV.2.1 A1ᶜ hmonoS v hB
      refine hfold.trans (le_of_eq ?_)
      rw [hcA]; exact opA_iter_mul_const K 31 1 gs m v)
    (fun ℓ1 ℓ2 hne _ v x _ hvx => by
      have hB : v + x + A1ᶜ.card ≤ q := by rw [hcA]; omega
      have hfold := outFold_ts_30_le_upto g hne hV.2.1 A1ᶜ hmonoTs v x hB
      refine hfold.trans (le_of_eq ?_)
      rw [hcA, op2_iter_mul_const])
    (fun ℓ1 ℓ2 hmod v x hv1 hvx => by
      have hne : ℓ1 ≠ ℓ2 := fun h => hmod (congrArg (fun z : Fin 32 => grp z.val) h)
      have hm_le : m ≤ 9 := by omega
      have hS_le : S.card ≤ 1 := by omega
      have hdetA2 : outFold g g ℓ1 ℓ2 dist A2 (fun a b => K * gtdSat a b) =
          fun a b => K * (op2 30)^[A2.card] gtdSat a b :=
        funext fun a => funext fun b => by
          rw [outFold_det_ts g hne A2 hV.2.2.2.1 (fun a b => K * gtdSat a b) a b,
            op2_iter_mul_const]
      rw [← hunion, outFold_union g g ℓ1 ℓ2 dist hdisj, hdetA2]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hS_le with hS0 | hS1
      · have hSe : S = ∅ := Finset.card_eq_zero.1 hS0
        have hAm : A2.card = m := by omega
        rw [hSe, outFold_empty, hAm]
      · obtain ⟨a0, hSa0⟩ := Finset.card_eq_one.1 hS1
        have hq10 : q = 10 := by omega
        have hn_eq : A1.card = 1 := by omega
        have hA2_8 : A2.card = 8 := by omega
        have hm_9 : m = 9 := by dsimp only [m]; omega
        have hv_1 : v = 1 := by omega
        have hx_0 : x = 0 := by omega
        subst hv_1; subst hx_0
        rw [hSa0, show ({a0} : Finset (Fin q)) = insert a0 ∅ from rfl,
          outFold_insert g g ℓ1 ℓ2 dist (Finset.notMem_empty a0), outFold_empty, hA2_8, hm_9]
        have hstep := stepOut1_ts_le_max32 g hne (hV.2.1.prob4 a0)
          (fun a b => K * (op2 30)^[8] gtdSat a b) 1 0
        refine hstep.trans ?_
        have h1' : 32 * (K * (op2 30)^[8] gtdSat 1 0) ≤ K * (op2 30)^[9] gtdSat 1 0 := by
          calc 32 * (K * (op2 30)^[8] gtdSat 1 0)
              = K * (32 * (op2 30)^[8] gtdSat 1 0) := by ring
            _ ≤ K * (op2 30)^[9] gtdSat 1 0 := mul_le_mul_of_nonneg_left (h10 hq10) hK
        have h2' : op2 30 (fun a b => K * (op2 30)^[8] gtdSat a b) 1 0 ≤ K * (op2 30)^[9] gtdSat 1 0 :=
          le_of_eq (by rw [op2, opB_mul_const]; rfl)
        exact max_le h1' h2')

private theorem oneATd_collapse {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    (hTK : TKSound dig) {K : ℚ} (hK : 0 ≤ K) {n : ℕ} (hn1 : 1 ≤ n) (hn7 : n ≤ 7)
    (B_ts B_tdSat : ℕ → ℕ → ℚ) (hBts_nn : ∀ p r, 0 ≤ B_ts p r) (hBtd_nn : ∀ p r, 0 ≤ B_tdSat p r)
    {C0 : ℚ} (hC0 : 0 ≤ C0)
    (lhs_ts lhs_tdSat : Fin 32 → Fin 32 → C → (Fin n → LR C) → ℚ)
    (hL_ts : ∀ (ℓ1 ℓ2 : Fin 32) (e1 : C) (f : Fin n → LR C),
      grp ℓ1.val = grp ℓ2.val → covAll dig (ℓ1, e1) f →
        lhs_ts ℓ1 ℓ2 e1 f ≤ C0 * (K * B_ts (hitL f ℓ1) 0))
    (hL_tdSat : ∀ (ℓ1 ℓ2 : Fin 32) (e1 : C) (f : Fin n → LR C),
      grp ℓ1.val ≠ grp ℓ2.val → covAll dig (ℓ1, e1) f →
        lhs_tdSat ℓ1 ℓ2 e1 f ≤ C0 * (K * B_tdSat (hitL f ℓ1) 0)) :
    (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ e1 : C, ∑ _e2 : C, ∑ f : Fin n → LR C,
      if covAll dig (ℓ1, e1) f then
        if grp ℓ1.val = grp ℓ2.val then lhs_ts ℓ1 ℓ2 e1 f else lhs_tdSat ℓ1 ℓ2 e1 f
      else 0) ≤
    C0 * (Fintype.card C : ℚ) * K * (32 * (Fintype.card C : ℚ) ^ (n + 1) / scB96) * 8 *
      ∑ p ∈ Ico 1 8, kS1_1 n p * (B_ts p 0 + 3 * B_tdSat p 0) := by
  have hsB_pos : 0 < scB96 := scB96_pos
  let CK := C0 * K
  have hCK : 0 ≤ CK := mul_nonneg hC0 hK
  have hpeel :
      (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ e1 : C, ∑ _e2 : C, ∑ f : Fin n → LR C,
        if covAll dig (ℓ1, e1) f then
          if grp ℓ1.val = grp ℓ2.val then lhs_ts ℓ1 ℓ2 e1 f else lhs_tdSat ℓ1 ℓ2 e1 f
        else 0) ≤
      (Fintype.card C : ℚ) * CK * 8 *
        ∑ ℓ1 : Fin 32, ∑ e1 : C, ∑ f : Fin n → LR C,
          if covAll dig (ℓ1, e1) f then B_ts (hitL f ℓ1) 0 + 3 * B_tdSat (hitL f ℓ1) 0 else 0 := by
    have he2 : ∀ (ℓ1 ℓ2 : Fin 32),
        (∑ e1 : C, ∑ _e2 : C, ∑ f : Fin n → LR C,
          if covAll dig (ℓ1, e1) f then
            if grp ℓ1.val = grp ℓ2.val then lhs_ts ℓ1 ℓ2 e1 f else lhs_tdSat ℓ1 ℓ2 e1 f
          else 0) ≤
        (Fintype.card C : ℚ) * CK *
          if grp ℓ1.val = grp ℓ2.val then
            ∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ1, e1) f then B_ts (hitL f ℓ1) 0 else 0
          else
            ∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ1, e1) f then B_tdSat (hitL f ℓ1) 0 else 0 := by
      intro ℓ1 ℓ2
      have hc : (∑ e1 : C, ∑ _e2 : C, ∑ f : Fin n → LR C,
            if covAll dig (ℓ1, e1) f then
              if grp ℓ1.val = grp ℓ2.val then lhs_ts ℓ1 ℓ2 e1 f else lhs_tdSat ℓ1 ℓ2 e1 f
            else 0) =
          (Fintype.card C : ℚ) * ∑ e1 : C, ∑ f : Fin n → LR C,
            if covAll dig (ℓ1, e1) f then
              if grp ℓ1.val = grp ℓ2.val then lhs_ts ℓ1 ℓ2 e1 f else lhs_tdSat ℓ1 ℓ2 e1 f
            else 0 := by
        calc _ = ∑ e1 : C, (Fintype.card C : ℚ) * ∑ f : Fin n → LR C,
              if covAll dig (ℓ1, e1) f then
                if grp ℓ1.val = grp ℓ2.val then lhs_ts ℓ1 ℓ2 e1 f else lhs_tdSat ℓ1 ℓ2 e1 f
              else 0 := Finset.sum_congr rfl fun e1 _ => by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = _ := (Finset.mul_sum _ _ _).symm
      rw [hc, mul_assoc (Fintype.card C : ℚ) CK]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      by_cases hmod : grp ℓ1.val = grp ℓ2.val
      · rw [if_pos hmod, Finset.mul_sum]
        refine Finset.sum_le_sum fun e1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun f _ => ?_
        by_cases hcov : covAll dig (ℓ1, e1) f
        · simp only [if_pos hcov, if_pos hmod]
          exact (hL_ts ℓ1 ℓ2 e1 f hmod hcov).trans (le_of_eq (by dsimp only [CK]; ring))
        · simp [if_neg hcov]
      · rw [if_neg hmod, Finset.mul_sum]
        refine Finset.sum_le_sum fun e1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun f _ => ?_
        by_cases hcov : covAll dig (ℓ1, e1) f
        · simp only [if_pos hcov, if_neg hmod]
          exact (hL_tdSat ℓ1 ℓ2 e1 f hmod hcov).trans (le_of_eq (by dsimp only [CK]; ring))
        · simp [if_neg hcov]
    calc (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ e1 : C, ∑ _e2 : C, ∑ f : Fin n → LR C,
            if covAll dig (ℓ1, e1) f then
              if grp ℓ1.val = grp ℓ2.val then lhs_ts ℓ1 ℓ2 e1 f else lhs_tdSat ℓ1 ℓ2 e1 f
            else 0)
        ≤ ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, (Fintype.card C : ℚ) * CK *
            if grp ℓ1.val = grp ℓ2.val then
              ∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ1, e1) f then B_ts (hitL f ℓ1) 0 else 0
            else
              ∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ1, e1) f then B_tdSat (hitL f ℓ1) 0 else 0 :=
          Finset.sum_le_sum fun ℓ1 _ => Finset.sum_le_sum fun ℓ2 _ => he2 ℓ1 ℓ2
      _ = (Fintype.card C : ℚ) * CK * ∑ ℓ1 : Fin 32,
            ((∑ ℓ2 : Fin 32, if grp ℓ1.val = grp ℓ2.val then (1 : ℚ) else 0) *
              (∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ1, e1) f then B_ts (hitL f ℓ1) 0 else 0) +
             (∑ ℓ2 : Fin 32, if grp ℓ1.val ≠ grp ℓ2.val then (1 : ℚ) else 0) *
              (∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ1, e1) f then B_tdSat (hitL f ℓ1) 0 else 0)) := by
          simp_rw [← Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun ℓ1 _ => ?_
          have hp : ∀ ℓ2 : Fin 32,
              (if grp ℓ1.val = grp ℓ2.val then
                ∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ1, e1) f then B_ts (hitL f ℓ1) 0 else 0
               else
                ∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ1, e1) f then B_tdSat (hitL f ℓ1) 0 else 0) =
              (if grp ℓ1.val = grp ℓ2.val then (1 : ℚ) else 0) *
                (∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ1, e1) f then B_ts (hitL f ℓ1) 0 else 0) +
              (if grp ℓ1.val ≠ grp ℓ2.val then (1 : ℚ) else 0) *
                (∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ1, e1) f then B_tdSat (hitL f ℓ1) 0 else 0) := by
            intro ℓ2; by_cases h : grp ℓ1.val = grp ℓ2.val <;> simp [h]
          simp_rw [hp, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = _ := by
          have h1 : ∀ ℓ1 : Fin 32,
              ((∑ ℓ2 : Fin 32, if grp ℓ1.val = grp ℓ2.val then (1 : ℚ) else 0) *
                (∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ1, e1) f then B_ts (hitL f ℓ1) 0 else 0) +
               (∑ ℓ2 : Fin 32, if grp ℓ1.val ≠ grp ℓ2.val then (1 : ℚ) else 0) *
                (∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ1, e1) f then B_tdSat (hitL f ℓ1) 0 else 0)) =
              8 * ∑ e1 : C, ∑ f : Fin n → LR C,
                if covAll dig (ℓ1, e1) f then B_ts (hitL f ℓ1) 0 + 3 * B_tdSat (hitL f ℓ1) 0 else 0 := by
            intro ℓ1
            rw [card_grp_eq ℓ1, card_grp_ne ℓ1]
            have h3 : (24 : ℚ) = 8 * 3 := by norm_num
            rw [h3, mul_assoc 8 3 _, ← mul_add]
            congr 1
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun e1 _ => ?_
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun f _ => ?_
            by_cases hc : covAll dig (ℓ1, e1) f <;> simp [hc]
          simp_rw [h1, ← Finset.mul_sum]
          ring
  have hgrp :
      (∑ ℓ1 : Fin 32, ∑ e1 : C, ∑ f : Fin n → LR C,
        if covAll dig (ℓ1, e1) f then B_ts (hitL f ℓ1) 0 + 3 * B_tdSat (hitL f ℓ1) 0 else 0) =
      ∑ p ∈ Ico 1 8, (∑ ℓ1 : Fin 32, (locf dig n ℓ1 p : ℚ)) * (B_ts p 0 + 3 * B_tdSat p 0) := by
    have hinner : ∀ ℓ1 : Fin 32,
        (∑ e1 : C, ∑ f : Fin n → LR C,
          if covAll dig (ℓ1, e1) f then B_ts (hitL f ℓ1) 0 + 3 * B_tdSat (hitL f ℓ1) 0 else 0) =
        ∑ p ∈ Ico 1 8, (locf dig n ℓ1 p : ℚ) * (B_ts p 0 + 3 * B_tdSat p 0) := by
      intro ℓ1
      let B := fun p => B_ts p 0 + 3 * B_tdSat p 0
      have hpart : ∀ (e1 : C) (f : Fin n → LR C),
          (if covAll dig (ℓ1, e1) f then B (hitL f ℓ1) else 0) =
            ∑ p ∈ Ico 1 8, if hitL f ℓ1 = p ∧ covAll dig (ℓ1, e1) f then B p else 0 := by
        intro e1 f
        by_cases hc : covAll dig (ℓ1, e1) f
        · have h1 : 1 ≤ hitL f ℓ1 := hitL_pos_of_covAll_sub dig ℓ1 e1 f hc
          have h2 : hitL f ℓ1 < 8 := by have := hitL_le f ℓ1; simp at this; omega
          rw [if_pos hc, Finset.sum_eq_single (hitL f ℓ1)]
          · rw [if_pos ⟨rfl, hc⟩]
          · intro p _ hp; rw [if_neg]; rintro ⟨h1', _⟩; exact hp h1'.symm
          · intro hnm; exact absurd (Finset.mem_Ico.2 ⟨h1, h2⟩) hnm
        · rw [if_neg hc]
          exact (Finset.sum_eq_zero fun p _ => if_neg (by rintro ⟨_, h2⟩; exact hc h2)).symm
      calc (∑ e1 : C, ∑ f : Fin n → LR C, if covAll dig (ℓ1, e1) f then B (hitL f ℓ1) else 0)
          = ∑ e1 : C, ∑ f : Fin n → LR C, ∑ p ∈ Ico 1 8,
              if hitL f ℓ1 = p ∧ covAll dig (ℓ1, e1) f then B p else 0 :=
            Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun f _ => hpart e1 f
        _ = ∑ e1 : C, ∑ p ∈ Ico 1 8, ∑ f : Fin n → LR C,
              if hitL f ℓ1 = p ∧ covAll dig (ℓ1, e1) f then B p else 0 :=
            Finset.sum_congr rfl fun e1 _ => Finset.sum_comm
        _ = ∑ p ∈ Ico 1 8, ∑ e1 : C, ∑ f : Fin n → LR C,
              if hitL f ℓ1 = p ∧ covAll dig (ℓ1, e1) f then B p else 0 :=
            Finset.sum_comm
        _ = ∑ p ∈ Ico 1 8, (locf dig n ℓ1 p : ℚ) * B p := by
            refine Finset.sum_congr rfl fun p _ => ?_
            unfold locf; push_cast; rw [Fintype.sum_prod_type]
            have hrw : ∀ e1 : C,
                (∑ f : Fin n → LR C, if hitL f ℓ1 = p ∧ covAll dig (ℓ1, e1) f then B p else 0) =
                (∑ f : Fin n → LR C, if hitL f ℓ1 = p ∧ covAll dig (ℓ1, e1) f then (1 : ℚ) else 0) * B p := by
              intro e1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun f _ => ?_; split_ifs <;> ring
            simp_rw [hrw, ← Finset.sum_mul]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => by rw [← Finset.sum_mul]
  have hub :
      (∑ p ∈ Ico 1 8, (∑ ℓ1 : Fin 32, (locf dig n ℓ1 p : ℚ)) * (B_ts p 0 + 3 * B_tdSat p 0)) ≤
      (32 * (Fintype.card C : ℚ) ^ (n + 1) / scB96) *
        ∑ p ∈ Ico 1 8, kS1_1 n p * (B_ts p 0 + 3 * B_tdSat p 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Finset.mem_Ico] at hp
    have hb_nn : 0 ≤ B_ts p 0 + 3 * B_tdSat p 0 := by linarith [hBts_nn p 0, hBtd_nn p 0]
    by_cases hpn : p ≤ n
    · have h1 := hTK.hS1 n hn1 hn7 p hp.1 hpn
      have hle : (∑ ℓ1 : Fin 32, (locf dig n ℓ1 p : ℚ)) ≤
          32 * (Fintype.card C : ℚ) ^ (n + 1) / scB96 * kS1_1 n p := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hsB_pos]; exact h1
      refine (mul_le_mul_of_nonneg_right hle hb_nn).trans (le_of_eq (by ring))
    · have hz : (∑ ℓ1 : Fin 32, (locf dig n ℓ1 p : ℚ)) = 0 :=
        Finset.sum_eq_zero fun ℓ1 _ => by simp [locf_gt_zero dig (by omega : n < p) ℓ1]
      rw [hz, zero_mul]
      exact mul_nonneg (by positivity) (mul_nonneg (kS1_1_nonneg n p) hb_nn)
  refine hpeel.trans ?_
  rw [hgrp]
  refine (mul_le_mul_of_nonneg_left hub (by positivity)).trans (le_of_eq ?_)
  dsimp only [CK]; ring

private theorem epv_oneATd_core {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    {q r : ℕ} (hTK : TKSound dig) {K : ℚ} (hK : 0 ≤ K)
    {gts gtdSat : ℕ → ℕ → ℚ}
    (hgts_nn : ∀ x y, 0 ≤ gts x y) (hgts_cl : Clamped2 8 gts)
    (hgtd_nn : ∀ x y, 0 ≤ gtdSat x y) (hgtd_cl : Clamped2 8 gtdSat)
    (hNextTs : NextLayerVts dig q r K gts) (hNextTdSat : NextLayerVtdSat dig q r K gtdSat)
    {A1 A2 : Finset (Fin q)} (hn1 : 1 ≤ A1.card) (h71 : A1.card ≤ 7)
    (g1 g2 : Fin 4) {dist : Fin q → Fin 4 → ℚ} (hV : ValidTdSat q A1 A2 g1 g2 dist)
    (B_ts B_tdSat : ℕ → ℕ → ℚ) (hBts_nn : ∀ p r, 0 ≤ B_ts p r) (hBtd_nn : ∀ p r, 0 ≤ B_tdSat p r)
    (hOutTs : ∀ (ℓ1 ℓ2 : Fin 32), grp ℓ1.val = grp ℓ2.val → ∀ v : ℕ, 1 ≤ v → v ≤ A1.card →
      outFold g1 g2 ℓ1 ℓ2 dist A1ᶜ (fun a b => K * gts a b) v 0 ≤ K * B_ts v 0)
    (hOutTd : ∀ (ℓ1 ℓ2 : Fin 32), grp ℓ1.val ≠ grp ℓ2.val → ∀ v : ℕ, 1 ≤ v → v ≤ A1.card →
      outFold g1 g2 ℓ1 ℓ2 dist A1ᶜ (fun a b => K * gtdSat a b) v 0 ≤ K * B_tdSat v 0)
    (hComb : ∀ p, 1 ≤ p → p ≤ A1.card →
      B_ts p 0 + 3 * B_tdSat p 0 ≤
        (op2 30)^[q - A1.card] gts p 0 + 3 * (op2 30)^[q - A1.card] gtdSat p 0) :
    EPV dig q (r + 1) g1 g2 A1 A2 dist ≤
      (32 * (Fintype.card C : ℚ)) ^ (q + 2) * K /
        (4 * 32 ^ A1.card * scB96 * 32 ^ (q - A1.card)) *
        fOneATd (q - A1.card) A1.card gts gtdSat := by
  by_cases hC0 : IsEmpty C
  · rw [epv_eq_zero_of_isEmpty_C]
    have hf := fOneATd_nonneg (q - A1.card) A1.card hgts_nn hgtd_nn
    have hs := scB96_pos
    positivity
  rw [not_isEmpty_iff] at hC0
  have hC : (0 : ℚ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hsB := scB96_pos
  set n := A1.card
  have hnq : n ≤ q := (Finset.card_le_univ A1).trans_eq (Fintype.card_fin q)
  have hcA : A1ᶜ.card = q - n := card_compl_fin A1
  have hg := hV.1
  have hd := hV.2.2.1
  let P : Fin 32 → Fin 32 → C → C → (↥A1 → LR C) → Prop :=
    fun ℓ1 _ e1 _ y_A => covAll dig (ℓ1, e1) y_A
  have hunf := epv_unfold_splitU_le dig (r := r) g1 g2 A1 A2 A1 P (fun _ _ _ hc => hc.1)
    hd (fun _ => g1) (fun a => hV.2.2.2.1 a.1 a.2)
  let inner : Fin 32 → Fin 32 → (↥A1 → LR C) → ℚ := fun ℓ1 ℓ2 y_A =>
    ∑ ga_s : ↥A1ᶜ → Fin 4, (∏ a : ↥A1ᶜ, dist a.1 (ga_s a)) *
      ∑ y_s : ↥A1ᶜ → LR C,
        let V1 := hitU A1 y_A (fun _ => g1) ℓ1 g1
        let V2 := hitU A1 y_A (fun _ => g1) ℓ2 g2
        let H1 := A1ᶜ.filter fun a => ∃ h : a ∈ A1ᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
        let H2 := A1ᶜ.filter fun a => ∃ h : a ∈ A1ᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
        let d' : Fin q → Fin 4 → ℚ := fun a =>
          if h : a ∈ A1ᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
          else detDist (grp (y_A ⟨a, not_mem_compl_not h⟩).1.val)
        EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d'
  have hV2 : ∀ (ℓ2 : Fin 32) (y_A : ↥A1 → LR C), hitU A1 y_A (fun _ => g1) ℓ2 g2 = ∅ :=
    fun ℓ2 y_A => hitU_empty_of_ne A1 y_A hg ℓ2
  have hrot : ∀ (ℓ1 ℓ2 : Fin 32) (e1 : C),
      (∑ y_A : ↥A1 → LR C, if covAll dig (ℓ1, e1) y_A then inner ℓ1 ℓ2 y_A else 0) =
      ∑ y_A : ↥A1 → LR C, if covAll dig (ℓ1, e1) y_A then
        (1 / 4 : ℚ) ^ n * ∑ k : ↥A1 → Fin 4, inner ℓ1 ℓ2 (rotLREquiv ℓ1 ℓ1 k y_A) else 0 := by
    intro ℓ1 ℓ2 e1
    have hPeq : ∀ (k : ↥A1 → Fin 4) (y_A : ↥A1 → LR C),
        covAll dig (ℓ1, e1) (rotLREquiv ℓ1 ℓ1 k y_A) ↔ covAll dig (ℓ1, e1) y_A := fun k y_A =>
      rotLR_cov1 dig ℓ1 ℓ1 e1 k y_A
    have hk : ∀ k : ↥A1 → Fin 4,
        (∑ y_A : ↥A1 → LR C, if covAll dig (ℓ1, e1) (rotLREquiv ℓ1 ℓ1 k y_A) then
          inner ℓ1 ℓ2 (rotLREquiv ℓ1 ℓ1 k y_A) else 0) =
        ∑ y_A : ↥A1 → LR C, if covAll dig (ℓ1, e1) y_A then inner ℓ1 ℓ2 y_A else 0 :=
      fun k => Fintype.sum_equiv (rotLREquiv ℓ1 ℓ1 k) _ _ (fun _ => rfl)
    calc (∑ y_A : ↥A1 → LR C, if covAll dig (ℓ1, e1) y_A then inner ℓ1 ℓ2 y_A else 0)
        = (1 / 4 : ℚ) ^ n * ∑ k : ↥A1 → Fin 4,
            ∑ y_A : ↥A1 → LR C, if covAll dig (ℓ1, e1) y_A then inner ℓ1 ℓ2 y_A else 0 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
            Fintype.card_fin, nsmul_eq_mul, one_div, inv_pow, ← mul_assoc]
          have h4 : (4 : ℚ) ^ n ≠ 0 := by positivity
          push_cast; rw [inv_mul_cancel₀ h4, one_mul]
      _ = (1 / 4 : ℚ) ^ n * ∑ k : ↥A1 → Fin 4,
            ∑ y_A : ↥A1 → LR C, if covAll dig (ℓ1, e1) (rotLREquiv ℓ1 ℓ1 k y_A) then
              inner ℓ1 ℓ2 (rotLREquiv ℓ1 ℓ1 k y_A) else 0 := by
          congr 1; exact Finset.sum_congr rfl fun k _ => (hk k).symm
      _ = _ := by
          conv_lhs =>
            rw [Finset.mul_sum]; arg 2; ext k; rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y_A _ => ?_
          rw [← Finset.mul_sum]
          by_cases hc : covAll dig (ℓ1, e1) y_A
          · rw [if_pos hc]; congr 1
            exact Finset.sum_congr rfl fun k _ => if_pos ((hPeq k y_A).2 hc)
          · rw [if_neg hc]; apply mul_eq_zero_of_right
            exact Finset.sum_eq_zero fun k _ => if_neg (mt (hPeq k y_A).1 hc)
  let e := subEquivFin A1 (rfl : n = n)
  let eFun : (↥A1 → LR C) ≃ (Fin n → LR C) :=
    { toFun := fun y i => y (e.symm i)
      invFun := fun f u => f (e u)
      left_inv := fun y => funext fun u => congrArg y (e.symm_apply_apply u)
      right_inv := fun f => funext fun i => congrArg f (e.apply_symm_apply i) }
  have heFun_symm : ∀ (f : Fin n → LR C), eFun.symm f = fun u => f (e u) := fun _ => rfl
  have hrewrite :
      (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ e1 : C, ∑ _e2 : C, ∑ y_A : ↥A1 → LR C,
        if P ℓ1 ℓ2 e1 _e2 y_A then inner ℓ1 ℓ2 y_A else 0) =
      ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ e1 : C, ∑ _e2 : C, ∑ f : Fin n → LR C,
        if covAll dig (ℓ1, e1) f then
          if grp ℓ1.val = grp ℓ2.val then
            (1 / 4 : ℚ) ^ n * ∑ k : ↥A1 → Fin 4, inner ℓ1 ℓ2 (rotLREquiv ℓ1 ℓ1 k (fun u => f (e u)))
          else inner ℓ1 ℓ2 (fun u => f (e u))
        else 0 := by
    refine Finset.sum_congr rfl fun ℓ1 _ => Finset.sum_congr rfl fun ℓ2 _ =>
      Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun _e2 _ => ?_
    by_cases hmod : grp ℓ1.val = grp ℓ2.val
    · rw [hrot ℓ1 ℓ2 e1, ← Equiv.sum_comp eFun.symm]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hc : covAll dig (ℓ1, e1) f
      · have hc' : covAll dig (ℓ1, e1) (fun u => f (e u)) :=
          (covAll_single_subEquivFin_iff dig A1 rfl (ℓ1, e1) f).2 hc
        simp only [heFun_symm, hc, hc', ↓reduceIte, hmod]
      · have hc' : ¬ covAll dig (ℓ1, e1) (fun u => f (e u)) :=
          mt (covAll_single_subEquivFin_iff dig A1 rfl (ℓ1, e1) f).1 hc
        simp only [heFun_symm, hc, hc', ↓reduceIte]
    · rw [← Equiv.sum_comp eFun.symm]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hc : covAll dig (ℓ1, e1) f
      · have hc' : covAll dig (ℓ1, e1) (fun u => f (e u)) :=
          (covAll_single_subEquivFin_iff dig A1 rfl (ℓ1, e1) f).2 hc
        simp only [P, heFun_symm, hc, hc', ↓reduceIte, hmod]
      · have hc' : ¬ covAll dig (ℓ1, e1) (fun u => f (e u)) :=
          mt (covAll_single_subEquivFin_iff dig A1 rfl (ℓ1, e1) f).1 hc
        simp only [P, heFun_symm, hc, hc', ↓reduceIte]
  refine hunf.trans ?_
  change (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ e1 : C, ∑ _e2 : C, ∑ y_A : ↥A1 → LR C,
    if P ℓ1 ℓ2 e1 _e2 y_A then inner ℓ1 ℓ2 y_A else 0) ≤ _
  rw [hrewrite]
  have hhit1 : ∀ (ℓ1 : Fin 32) (f : Fin n → LR C),
      (hitU A1 (fun u => f (e u)) (fun _ => g1) ℓ1 g1).card = hitL f ℓ1 := fun ℓ1 f =>
    hitU_single_subEquivFin A1 (rfl : n = n) g1 ℓ1 f
  have hcol := oneATd_collapse dig hTK hK hn1 h71 B_ts B_tdSat hBts_nn hBtd_nn
    (C0 := (Fintype.card C : ℚ) ^ (q - n)) (by positivity)
    (fun ℓ1 ℓ2 _ f => (1 / 4 : ℚ) ^ n * ∑ k : ↥A1 → Fin 4, inner ℓ1 ℓ2 (rotLREquiv ℓ1 ℓ1 k (fun u => f (e u))))
    (fun ℓ1 ℓ2 _ f => inner ℓ1 ℓ2 (fun u => f (e u)))
    (fun ℓ1 ℓ2 e1 f hmod hc => by
      have hpeel := peel_td_to_ts_one_of_out dig hg hmod A1 hd hK hgts_nn hgts_cl hNextTs
        (fun u => f (e u))
      have hpeel' :
          ((1 / 4 : ℚ) ^ n * ∑ k : ↥A1 → Fin 4, inner ℓ1 ℓ2 (rotLREquiv ℓ1 ℓ1 k (fun u => f (e u)))) ≤
          (Fintype.card C : ℚ) ^ A1ᶜ.card *
            outFold g1 g2 ℓ1 ℓ2 dist A1ᶜ (fun a b => K * gts a b)
              (hitU A1 (fun u => f (e u)) (fun _ => g1) ℓ1 g1).card 0 := by
        refine le_trans (le_of_eq ?_) hpeel
        exact congrArg ((1 / 4 : ℚ) ^ n * ·)
          (Finset.sum_congr rfl fun k _ =>
            Finset.sum_congr rfl fun ga_s _ =>
              congrArg ((∏ a, dist a.1 (ga_s a)) * ·)
                (Finset.sum_congr rfl fun y_s _ => by
                  dsimp only [inner]
                  rw [hV2 ℓ2 (rotLREquiv ℓ1 ℓ1 k (fun u => f (e u)))]))
      refine hpeel'.trans ?_
      rw [hcA, hhit1 ℓ1 f]
      have h1 : 1 ≤ hitL f ℓ1 := hitL_pos_of_covAll_sub dig ℓ1 e1 f hc
      have h2 : hitL f ℓ1 ≤ n := by simpa using hitL_le f ℓ1
      exact mul_le_mul_of_nonneg_left (hOutTs ℓ1 ℓ2 hmod _ h1 h2) (by positivity))
    (fun ℓ1 ℓ2 e1 f hmod hc => by
      have hpeel := peel_tdSat_direct_of_out dig hg hmod A1 hd hK hgtd_nn hgtd_cl hNextTdSat
        (fun _ => g1) (fun u => f (e u))
      refine hpeel.trans ?_
      rw [hcA, hhit1 ℓ1 f, hV2 ℓ2 (fun u => f (e u)), Finset.card_empty]
      have h1 : 1 ≤ hitL f ℓ1 := hitL_pos_of_covAll_sub dig ℓ1 e1 f hc
      have h2 : hitL f ℓ1 ≤ n := by simpa using hitL_le f ℓ1
      exact mul_le_mul_of_nonneg_left (hOutTd ℓ1 ℓ2 hmod _ h1 h2) (by positivity))
  refine hcol.trans ?_
  rw [show (Fintype.card C : ℚ) ^ (q - n) * (Fintype.card C : ℚ) * K *
        (32 * (Fintype.card C : ℚ) ^ (n + 1) / scB96) * 8 =
      K * ((Fintype.card C : ℚ) ^ (q - n) * (Fintype.card C : ℚ) *
        (32 * (Fintype.card C : ℚ) ^ (n + 1) / scB96) * 8) by ring,
    alg_oneATd hnq hC hsB,
    show K * ((32 * (Fintype.card C : ℚ)) ^ (q + 2) / (4 * 32 ^ n * scB96 * 32 ^ (q - n))) =
      (32 * (Fintype.card C : ℚ)) ^ (q + 2) * K / (4 * 32 ^ n * scB96 * 32 ^ (q - n)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold fOneATd
  refine Finset.sum_le_sum fun p hp => ?_
  rw [Finset.mem_Ico] at hp
  by_cases hpn : p ≤ n
  · exact mul_le_mul_of_nonneg_left (hComb p hp.1 hpn) (kS1_1_nonneg n p)
  · have hk0 : kS1_1 n p = 0 := by
      unfold kS1_1
      have hnat : ∀ a b : Fin 8, 1 ≤ a.val → a.val < b.val →
          (Fable.T1.RhoKernelsD180.tkD180_S1_1.getD a.val []).getD (b.val - 1) 0 = 0 := by decide
      have hna : n < 8 := Nat.lt_succ_of_le (by simpa [n] using h71)
      have hpa : p < 8 := hp.2
      have hnp : n < p := Nat.lt_of_not_ge hpn
      have hz := hnat ⟨n, hna⟩ ⟨p, hpa⟩ (by simpa [n] using hn1) hnp
      rw [hz]; norm_num
    rw [hk0, zero_mul, zero_mul]

/-- **Case `oneATd`**: `1 ≤ |A1| ≤ 7`, `8 ≤ |A2|`, `g1 ≠ g2`, bounded via `Mono2Upto q`. -/
theorem epv_oneATd_le {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    {q r : ℕ} (hTK : TKSound dig) {K : ℚ} (hK : 0 ≤ K)
    {gts gtdSat : ℕ → ℕ → ℚ}
    (hgts_nn : ∀ x y, 0 ≤ gts x y) (hgts_cl : Clamped2 8 gts) (hgts_m : Mono2Upto q gts)
    (hgtd_nn : ∀ x y, 0 ≤ gtdSat x y) (hgtd_cl : Clamped2 8 gtdSat) (hgtd_m : Mono2Upto q gtdSat)
    (hNextTs : NextLayerVts dig q r K gts) (hNextTdSat : NextLayerVtdSat dig q r K gtdSat)
    {A1 A2 : Finset (Fin q)} (hn1 : 1 ≤ A1.card) (h71 : A1.card ≤ 7)
    (g1 g2 : Fin 4) {dist : Fin q → Fin 4 → ℚ} (hV : ValidTdSat q A1 A2 g1 g2 dist) :
    EPV dig q (r + 1) g1 g2 A1 A2 dist ≤
      (32 * (Fintype.card C : ℚ)) ^ (q + 2) * K /
        (4 * 32 ^ A1.card * scB96 * 32 ^ (q - A1.card)) *
        fOneATd (q - A1.card) A1.card gts gtdSat := by
  let m := q - A1.card
  have hnq : A1.card ≤ q := (Finset.card_le_univ A1).trans_eq (Fintype.card_fin q)
  have hcA : A1ᶜ.card = m := card_compl_fin A1
  have hmonoTs : Mono2Upto q (fun a b => K * gts a b) :=
    ⟨fun x y hxy => mul_le_mul_of_nonneg_left (hgts_m.1 x y hxy) hK,
     fun x y hxy => mul_le_mul_of_nonneg_left (hgts_m.2 x y hxy) hK⟩
  have hmonoTd : Mono2Upto q (fun a b => K * gtdSat a b) :=
    ⟨fun x y hxy => mul_le_mul_of_nonneg_left (hgtd_m.1 x y hxy) hK,
     fun x y hxy => mul_le_mul_of_nonneg_left (hgtd_m.2 x y hxy) hK⟩
  exact epv_oneATd_core dig hTK hK hgts_nn hgts_cl hgtd_nn hgtd_cl hNextTs hNextTdSat
    hn1 h71 g1 g2 hV ((op2 30)^[m] gts) ((op2 30)^[m] gtdSat)
    (op2_iter_nonneg 30 (by norm_num) hgts_nn m)
    (op2_iter_nonneg 30 (by norm_num) hgtd_nn m)
    (fun ℓ1 ℓ2 _ v hv1 hvA => by
      have hB : v + 0 + A1ᶜ.card ≤ q := by rw [hcA]; omega
      have hfold := outFold_td_30_le_upto hV.1 ℓ1 ℓ2 hV.2.2.1 A1ᶜ hmonoTs v 0 hB
      refine hfold.trans (le_of_eq ?_)
      rw [hcA, op2_iter_mul_const])
    (fun ℓ1 ℓ2 _ v hv1 hvA => by
      have hB : v + 0 + A1ᶜ.card ≤ q := by rw [hcA]; omega
      have hfold := outFold_td_30_le_upto hV.1 ℓ1 ℓ2 hV.2.2.1 A1ᶜ hmonoTd v 0 hB
      refine hfold.trans (le_of_eq ?_)
      rw [hcA, op2_iter_mul_const])
    (fun _ _ _ => le_rfl)

/-- **Case `oneATd`** via `worst30Op` (for `q = 9, 10`). -/
theorem epv_oneATd_le_of_worst30 {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    {q r : ℕ} (hTK : TKSound dig) {K : ℚ} (hK : 0 ≤ K)
    {gts gtdSat : ℕ → ℕ → ℚ}
    (hgts_nn : ∀ x y, 0 ≤ gts x y) (hgts_cl : Clamped2 8 gts)
    (hgtd_nn : ∀ x y, 0 ≤ gtdSat x y) (hgtd_cl : Clamped2 8 gtdSat)
    (hNextTs : NextLayerVts dig q r K gts) (hNextTdSat : NextLayerVtdSat dig q r K gtdSat)
    {A1 A2 : Finset (Fin q)} (hn1 : 1 ≤ A1.card) (h71 : A1.card ≤ 7)
    (hw : ∀ p, 1 ≤ p → p ≤ A1.card →
      (worst30Op^[q - A1.card] gts) p 0 + 3 * (worst30Op^[q - A1.card] gtdSat) p 0 ≤
        ((op2 30)^[q - A1.card] gts) p 0 + 3 * ((op2 30)^[q - A1.card] gtdSat) p 0)
    (g1 g2 : Fin 4) {dist : Fin q → Fin 4 → ℚ} (hV : ValidTdSat q A1 A2 g1 g2 dist) :
    EPV dig q (r + 1) g1 g2 A1 A2 dist ≤
      (32 * (Fintype.card C : ℚ)) ^ (q + 2) * K /
        (4 * 32 ^ A1.card * scB96 * 32 ^ (q - A1.card)) *
        fOneATd (q - A1.card) A1.card gts gtdSat := by
  let m := q - A1.card
  have hcA : A1ᶜ.card = m := card_compl_fin A1
  exact epv_oneATd_core dig hTK hK hgts_nn hgts_cl hgtd_nn hgtd_cl hNextTs hNextTdSat
    hn1 h71 g1 g2 hV (worst30Op^[m] gts) (worst30Op^[m] gtdSat)
    (worst30Op_iter_nonneg hgts_nn m) (worst30Op_iter_nonneg hgtd_nn m)
    (fun ℓ1 ℓ2 _ v _ _ => by
      have hfold := outFold_td_worst30_le hV.1 ℓ1 ℓ2 hV.2.2.1 A1ᶜ (fun a b => K * gts a b) v 0
      refine hfold.trans (le_of_eq ?_)
      rw [hcA, worst30Op_iter_mul_const hK gts m v 0])
    (fun ℓ1 ℓ2 _ v _ _ => by
      have hfold := outFold_td_worst30_le hV.1 ℓ1 ℓ2 hV.2.2.1 A1ᶜ (fun a b => K * gtdSat a b) v 0
      refine hfold.trans (le_of_eq ?_)
      rw [hcA, worst30Op_iter_mul_const hK gtdSat m v 0])
    hw

/-- **Case `satSame`**: saturated `Vs` (`11 ≤ |A|`) or both-sided `Vts` (`8 ≤ |A1|, |A2|`). -/
theorem epv_satSame_le {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    {q r : ℕ} {K : ℚ} (hK : 0 ≤ K)
    {gs : ℕ → ℚ} (hgs_nn : ∀ x, 0 ≤ gs x) (hgs_cl : Clamped1 11 gs) (hgs_m : Mono1Upto q gs)
    {gts gtdSat : ℕ → ℕ → ℚ}
    (hgts_nn : ∀ x y, 0 ≤ gts x y) (hgts_cl : Clamped2 8 gts) (hgts_m : Mono2Upto q gts)
    (hgtd_nn : ∀ x y, 0 ≤ gtdSat x y) (hgtd_cl : Clamped2 8 gtdSat) (hgtd_m : Mono2Upto q gtdSat)
    (hNextS : NextLayerVs dig q r K gs) (hNextTs : NextLayerVts dig q r K gts)
    (hNextTdSat : NextLayerVtdSat dig q r K gtdSat)
    (A1 A2 : Finset (Fin q)) (g : Fin 4) {dist : Fin q → Fin 4 → ℚ} (hd : DistValid dist) :
    EPV dig q (r + 1) g g A1 A2 dist ≤
      (32 * (Fintype.card C : ℚ)) ^ (q + 2) * K / (32 * 32 ^ q) *
        fSatSame q gs gts gtdSat := by
  by_cases hC0 : IsEmpty C
  · rw [epv_eq_zero_of_isEmpty_C]
    have hf : 0 ≤ fSatSame q gs gts gtdSat := by
      unfold fSatSame
      have := op1_iter_nonneg 31 (by norm_num) hgs_nn q 0
      have := op2_iter_nonneg 30 (by norm_num) hgts_nn q 0 0
      have := op2_iter_nonneg 30 (by norm_num) hgtd_nn q 0 0
      linarith
    positivity
  rw [not_isEmpty_iff] at hC0
  have hC : (0 : ℚ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  let U : Finset (Fin q) := ∅
  let ga_U : ↥U → Fin 4 := fun a => absurd a.2 (Finset.notMem_empty _)
  have hdet : ∀ a : ↥U, dist a.1 = detDist (ga_U a) := fun a => absurd a.2 (Finset.notMem_empty _)
  have hcU : Uᶜ.card = q := by simp [U]
  let P : Fin 32 → Fin 32 → C → C → (↥U → LR C) → Prop := fun _ _ _ _ _ => True
  have hunf := epv_unfold_splitU_le dig (r := r) g g A1 A2 U P (fun _ _ _ _ => trivial) hd ga_U hdet
  have hmonoS : Mono1Upto q (fun a => K * gs a) :=
    fun x hx => mul_le_mul_of_nonneg_left (hgs_m x hx) hK
  have hmonoTs : Mono2Upto q (fun a b => K * gts a b) :=
    ⟨fun x y hxy => mul_le_mul_of_nonneg_left (hgts_m.1 x y hxy) hK,
     fun x y hxy => mul_le_mul_of_nonneg_left (hgts_m.2 x y hxy) hK⟩
  have hmonoTd : Mono2Upto q (fun a b => K * gtdSat a b) :=
    ⟨fun x y hxy => mul_le_mul_of_nonneg_left (hgtd_m.1 x y hxy) hK,
     fun x y hxy => mul_le_mul_of_nonneg_left (hgtd_m.2 x y hxy) hK⟩
  have hpt : ∀ (ℓ1 ℓ2 : Fin 32) (y_U : ↥U → LR C),
      (∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
        ∑ y_s : ↥Uᶜ → LR C,
          let V1 := hitU U y_U ga_U ℓ1 g
          let V2 := hitU U y_U ga_U ℓ2 g
          let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
          let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g
          let d' : Fin q → Fin 4 → ℚ := fun a =>
            if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
            else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
          EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d') ≤
      (Fintype.card C : ℚ) ^ q * K *
        (if ℓ1 = ℓ2 then (op1 31)^[q] gs 0
         else if grp ℓ1.val = grp ℓ2.val then (op2 30)^[q] gts 0 0
         else (op2 30)^[q] gtdSat 0 0) := by
    intro ℓ1 ℓ2 y_U
    have hy0 : hitU U y_U ga_U ℓ1 g = ∅ := Finset.filter_empty _
    have hy0' : hitU U y_U ga_U ℓ2 g = ∅ := Finset.filter_empty _
    have hyU_eq : ∀ (k : ↥U → Fin 4), rotLREquiv ℓ1 ℓ2 k y_U = y_U := fun k =>
      funext fun u => absurd u.2 (Finset.notMem_empty _)
    have hga_eq : ga_U = fun _ => g := funext fun u => absurd u.2 (Finset.notMem_empty _)
    by_cases heq : ℓ1 = ℓ2
    · subst heq
      have hpeel := peel_rotLR_same_of_out dig g ℓ1 U hd hK hgs_nn hgs_cl hNextS y_U
      have hk0 :
          ((1 / 4 : ℚ) ^ U.card * ∑ k : ↥U → Fin 4,
            ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
              ∑ y_s : ↥Uᶜ → LR C,
                let V1 := hitU U (rotLREquiv ℓ1 ℓ1 k y_U) (fun _ => g) ℓ1 g
                let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
                let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ1 ∧ ga_s ⟨a, h⟩ = g
                let d' : Fin q → Fin 4 → ℚ := fun a =>
                  if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
                  else detDist (grp (rotLREquiv ℓ1 ℓ1 k y_U ⟨a, not_mem_compl_not h⟩).1.val)
                EPV dig q r (grp ℓ1.val) (grp ℓ1.val) (V1 ∪ H1) (V1 ∪ H2) d') =
          (∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
            ∑ y_s : ↥Uᶜ → LR C,
              let V1 := hitU U y_U ga_U ℓ1 g
              let V2 := hitU U y_U ga_U ℓ1 g
              let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
              let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ1 ∧ ga_s ⟨a, h⟩ = g
              let d' : Fin q → Fin 4 → ℚ := fun a =>
                if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
                else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
              EPV dig q r (grp ℓ1.val) (grp ℓ1.val) (V1 ∪ H1) (V2 ∪ H2) d') := by
        have hc0 : U.card = 0 := Finset.card_empty
        rw [hc0, pow_zero, one_mul, Fintype.sum_unique]
        simp only [hyU_eq, hga_eq]
      rw [← hk0]
      refine hpeel.trans ?_
      have hc0 : (hitU U y_U (fun _ => g) ℓ1 g).card = 0 := by simp [U, hitU]
      rw [hcU, hc0, if_pos rfl]
      have hfold := outFold_same_31_le_upto g ℓ1 hd Uᶜ hmonoS 0 (by rw [hcU, zero_add])
      have hmc : (op1 31)^[q] (fun a => K * gs a) 0 = K * (op1 31)^[q] gs 0 :=
        opA_iter_mul_const K 31 1 gs q 0
      rw [hcU, hmc] at hfold
      calc (Fintype.card C : ℚ) ^ q * outFold g g ℓ1 ℓ1 dist Uᶜ (fun a _ => K * gs a) 0 0
          ≤ (Fintype.card C : ℚ) ^ q * (K * (op1 31)^[q] gs 0) :=
            mul_le_mul_of_nonneg_left hfold (by positivity)
        _ = _ := by ring
    · by_cases hmod : grp ℓ1.val = grp ℓ2.val
      · have hpeel := peel_rotLR_ts_of_out dig g heq hmod U hd hK hgts_nn hgts_cl hNextTs y_U
        have hk0 :
            ((1 / 4 : ℚ) ^ U.card * ∑ k : ↥U → Fin 4,
              ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
                ∑ y_s : ↥Uᶜ → LR C,
                  let V1 := hitU U (rotLREquiv ℓ1 ℓ2 k y_U) (fun _ => g) ℓ1 g
                  let V2 := hitU U (rotLREquiv ℓ1 ℓ2 k y_U) (fun _ => g) ℓ2 g
                  let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
                  let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g
                  let d' : Fin q → Fin 4 → ℚ := fun a =>
                    if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
                    else detDist (grp (rotLREquiv ℓ1 ℓ2 k y_U ⟨a, not_mem_compl_not h⟩).1.val)
                  EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d') =
            (∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
              ∑ y_s : ↥Uᶜ → LR C,
                let V1 := hitU U y_U ga_U ℓ1 g
                let V2 := hitU U y_U ga_U ℓ2 g
                let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
                let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g
                let d' : Fin q → Fin 4 → ℚ := fun a =>
                  if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
                  else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
                EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d') := by
          have hc0 : U.card = 0 := Finset.card_empty
          rw [hc0, pow_zero, one_mul, Fintype.sum_unique]
          simp only [hyU_eq, hga_eq]
        rw [← hk0]
        refine hpeel.trans ?_
        have hc01 : (hitU U y_U (fun _ => g) ℓ1 g).card = 0 := by simp [U, hitU]
        have hc02 : (hitU U y_U (fun _ => g) ℓ2 g).card = 0 := by simp [U, hitU]
        rw [hcU, hc01, hc02, if_neg heq, if_pos hmod]
        have hfold := outFold_ts_30_le_upto g heq hd Uᶜ hmonoTs 0 0 (by rw [hcU, zero_add, zero_add])
        rw [hcU, op2_iter_mul_const] at hfold
        calc (Fintype.card C : ℚ) ^ q * outFold g g ℓ1 ℓ2 dist Uᶜ (fun a b => K * gts a b) 0 0
            ≤ (Fintype.card C : ℚ) ^ q * (K * (op2 30)^[q] gts 0 0) :=
              mul_le_mul_of_nonneg_left hfold (by positivity)
          _ = _ := by ring
      · have hpeel := peel_ts_to_tdSat_of_out dig g hmod U hd hK hgtd_nn hgtd_cl hNextTdSat y_U
        have hga_peel :
            (∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
              ∑ y_s : ↥Uᶜ → LR C,
                let V1 := hitU U y_U ga_U ℓ1 g
                let V2 := hitU U y_U ga_U ℓ2 g
                let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
                let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g
                let d' : Fin q → Fin 4 → ℚ := fun a =>
                  if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
                  else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
                EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d') ≤
            (Fintype.card C : ℚ) ^ Uᶜ.card *
              outFold g g ℓ1 ℓ2 dist Uᶜ (fun a b => K * gtdSat a b)
                (hitU U y_U (fun _ => g) ℓ1 g).card (hitU U y_U (fun _ => g) ℓ2 g).card := by
          simpa only [hga_eq] using hpeel
        refine hga_peel.trans ?_
        have hc01 : (hitU U y_U (fun _ => g) ℓ1 g).card = 0 := by simp [U, hitU]
        have hc02 : (hitU U y_U (fun _ => g) ℓ2 g).card = 0 := by simp [U, hitU]
        rw [hcU, hc01, hc02, if_neg heq, if_neg hmod]
        have hfold := outFold_ts_30_le_upto g heq hd Uᶜ hmonoTd 0 0 (by rw [hcU, zero_add, zero_add])
        rw [hcU, op2_iter_mul_const] at hfold
        calc (Fintype.card C : ℚ) ^ q * outFold g g ℓ1 ℓ2 dist Uᶜ (fun a b => K * gtdSat a b) 0 0
            ≤ (Fintype.card C : ℚ) ^ q * (K * (op2 30)^[q] gtdSat 0 0) :=
              mul_le_mul_of_nonneg_left hfold (by positivity)
          _ = _ := by ring
  refine hunf.trans ?_
  have hsum_le :
      (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C,
        if P ℓ1 ℓ2 e1 e2 y_U then
          ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
            ∑ y_s : ↥Uᶜ → LR C,
              let V1 := hitU U y_U ga_U ℓ1 g
              let V2 := hitU U y_U ga_U ℓ2 g
              let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
              let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g
              let d' : Fin q → Fin 4 → ℚ := fun a =>
                if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
                else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
              EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d'
        else 0) ≤
      (Fintype.card C : ℚ) * (Fintype.card C : ℚ) * ((Fintype.card C : ℚ) ^ q * K) *
        (32 * fSatSame q gs gts gtdSat) := by
    have hs1 : ∀ ℓ1 ℓ2 : Fin 32,
        (∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C,
          if P ℓ1 ℓ2 e1 e2 y_U then
            ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
              ∑ y_s : ↥Uᶜ → LR C,
                let V1 := hitU U y_U ga_U ℓ1 g
                let V2 := hitU U y_U ga_U ℓ2 g
                let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
                let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g
                let d' : Fin q → Fin 4 → ℚ := fun a =>
                  if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
                  else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
                EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d'
          else 0) ≤
        (Fintype.card C : ℚ) * (Fintype.card C : ℚ) * ((Fintype.card C : ℚ) ^ q * K) *
          (if ℓ1 = ℓ2 then (op1 31)^[q] gs 0
           else if grp ℓ1.val = grp ℓ2.val then (op2 30)^[q] gts 0 0
           else (op2 30)^[q] gtdSat 0 0) := by
      intro ℓ1 ℓ2
      let rhs := (Fintype.card C : ℚ) ^ q * K *
        (if ℓ1 = ℓ2 then (op1 31)^[q] gs 0
         else if grp ℓ1.val = grp ℓ2.val then (op2 30)^[q] gts 0 0
         else (op2 30)^[q] gtdSat 0 0)
      calc (∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C,
            if P ℓ1 ℓ2 e1 e2 y_U then
              ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
                ∑ y_s : ↥Uᶜ → LR C,
                  let V1 := hitU U y_U ga_U ℓ1 g
                  let V2 := hitU U y_U ga_U ℓ2 g
                  let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
                  let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g
                  let d' : Fin q → Fin 4 → ℚ := fun a =>
                    if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
                    else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
                  EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d'
            else 0)
          ≤ ∑ _e1 : C, ∑ _e2 : C, ∑ _y_U : ↥U → LR C, rhs :=
            Finset.sum_le_sum fun e1 _ => Finset.sum_le_sum fun e2 _ =>
              Finset.sum_le_sum fun y_U _ => by
                rw [if_pos (trivial : P ℓ1 ℓ2 e1 e2 y_U)]
                exact hpt ℓ1 ℓ2 y_U
        _ = (Fintype.card C : ℚ) * (Fintype.card C : ℚ) * ((Fintype.card C : ℚ) ^ q * K) *
              (if ℓ1 = ℓ2 then (op1 31)^[q] gs 0
               else if grp ℓ1.val = grp ℓ2.val then (op2 30)^[q] gts 0 0
               else (op2 30)^[q] gtdSat 0 0) := by
            have hcU0 : Fintype.card (↥U → LR C) = 1 := by simp [U]
            simp only [Finset.sum_const, Finset.card_univ, hcU0, nsmul_eq_mul]
            dsimp only [rhs]; ring
    have hsum_pair := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 32))) fun ℓ1 _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 32))) fun ℓ2 _ => hs1 ℓ1 ℓ2
    refine hsum_pair.trans (le_of_eq ?_)
    simp_rw [← Finset.mul_sum]
    congr 1
    rw [split_32_pairs]
    have h32_1 : (∑ ℓ : Fin 32,
        if ℓ = ℓ then (op1 31)^[q] gs 0
        else if grp ℓ.val = grp ℓ.val then (op2 30)^[q] gts 0 0 else (op2 30)^[q] gtdSat 0 0) =
        32 * (op1 31)^[q] gs 0 := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h32_ts : (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
        if ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val then
          if ℓ1 = ℓ2 then (op1 31)^[q] gs 0
          else if grp ℓ1.val = grp ℓ2.val then (op2 30)^[q] gts 0 0 else (op2 30)^[q] gtdSat 0 0
        else 0) = 32 * 7 * (op2 30)^[q] gts 0 0 := by
      have hp : ∀ ℓ1 ℓ2 : Fin 32,
          (if ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val then
            if ℓ1 = ℓ2 then (op1 31)^[q] gs 0
            else if grp ℓ1.val = grp ℓ2.val then (op2 30)^[q] gts 0 0 else (op2 30)^[q] gtdSat 0 0
           else 0) =
          (if ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val then (1 : ℚ) else 0) * (op2 30)^[q] gts 0 0 := by
        intro ℓ1 ℓ2; by_cases h : ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val <;> simp [h]
      simp_rw [hp, ← Finset.sum_mul]
      have hc : (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
          if ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val then (1 : ℚ) else 0) = 32 * 7 := by
        have hn : (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
            if ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val then (1 : ℕ) else 0) = 32 * 7 := by decide
        exact_mod_cast hn
      rw [hc]
    have h32_td : (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
        if grp ℓ1.val ≠ grp ℓ2.val then
          if ℓ1 = ℓ2 then (op1 31)^[q] gs 0
          else if grp ℓ1.val = grp ℓ2.val then (op2 30)^[q] gts 0 0 else (op2 30)^[q] gtdSat 0 0
        else 0) = 32 * 24 * (op2 30)^[q] gtdSat 0 0 := by
      have hp : ∀ ℓ1 ℓ2 : Fin 32,
          (if grp ℓ1.val ≠ grp ℓ2.val then
            if ℓ1 = ℓ2 then (op1 31)^[q] gs 0
            else if grp ℓ1.val = grp ℓ2.val then (op2 30)^[q] gts 0 0 else (op2 30)^[q] gtdSat 0 0
           else 0) =
          (if grp ℓ1.val ≠ grp ℓ2.val then (1 : ℚ) else 0) * (op2 30)^[q] gtdSat 0 0 := by
        intro ℓ1 ℓ2; by_cases h : grp ℓ1.val ≠ grp ℓ2.val
        · have hne : ℓ1 ≠ ℓ2 := fun h1 => h (congrArg (fun z : Fin 32 => grp z.val) h1)
          simp [h, hne]
        · simp [h]
      simp_rw [hp, ← Finset.sum_mul]
      have hc : (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
          if grp ℓ1.val ≠ grp ℓ2.val then (1 : ℚ) else 0) = 32 * 24 := by
        have hn : (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
            if grp ℓ1.val ≠ grp ℓ2.val then (1 : ℕ) else 0) = 32 * 24 := by decide
        exact_mod_cast hn
      rw [hc]
    rw [h32_1, h32_ts, h32_td, fSatSame]
    ring
  refine hsum_le.trans (le_of_eq ?_)
  calc (Fintype.card C : ℚ) * (Fintype.card C : ℚ) * ((Fintype.card C : ℚ) ^ q * K) *
        (32 * fSatSame q gs gts gtdSat)
      = ((32 : ℚ) * (Fintype.card C : ℚ) * (Fintype.card C : ℚ) * (Fintype.card C : ℚ) ^ q) *
          K * fSatSame q gs gts gtdSat := by ring
    _ = (32 * (Fintype.card C : ℚ)) ^ (q + 2) / (32 * 32 ^ q) * K * fSatSame q gs gts gtdSat := by
        rw [alg_satSame q hC]
    _ = _ := by ring

/-- **Case `satDiff`**: saturated `Vtd`/`VtdSat` (`8 ≤ |A1|, |A2|`, `g1 ≠ g2`). -/
theorem epv_satDiff_le {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    {q r : ℕ} {K : ℚ} (hK : 0 ≤ K)
    {gts gtdSat : ℕ → ℕ → ℚ}
    (hgts_nn : ∀ x y, 0 ≤ gts x y) (hgts_cl : Clamped2 8 gts) (hgts_m : Mono2Upto q gts)
    (hgtd_nn : ∀ x y, 0 ≤ gtdSat x y) (hgtd_cl : Clamped2 8 gtdSat) (hgtd_m : Mono2Upto q gtdSat)
    (hNextTs : NextLayerVts dig q r K gts) (hNextTdSat : NextLayerVtdSat dig q r K gtdSat)
    (A1 A2 : Finset (Fin q)) {g1 g2 : Fin 4} (hg : g1 ≠ g2)
    {dist : Fin q → Fin 4 → ℚ} (hd : DistValid dist) :
    EPV dig q (r + 1) g1 g2 A1 A2 dist ≤
      (32 * (Fintype.card C : ℚ)) ^ (q + 2) * K / (4 * 32 ^ q) *
        fSatDiff q gts gtdSat := by
  by_cases hC0 : IsEmpty C
  · rw [epv_eq_zero_of_isEmpty_C]
    have hf : 0 ≤ fSatDiff q gts gtdSat := by
      unfold fSatDiff
      have := op2_iter_nonneg 30 (by norm_num) hgts_nn q 0 0
      have := op2_iter_nonneg 30 (by norm_num) hgtd_nn q 0 0
      linarith
    positivity
  rw [not_isEmpty_iff] at hC0
  have hC : (0 : ℚ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  let U : Finset (Fin q) := ∅ ∪ ∅
  have hd0 : Disjoint (∅ : Finset (Fin q)) (∅ : Finset (Fin q)) := Finset.disjoint_empty_left ∅
  let ga_U : ↥U → Fin 4 := fun a => absurd a.2 (by simp [U])
  have hdet : ∀ a : ↥U, dist a.1 = detDist (ga_U a) := fun a => absurd a.2 (by simp [U])
  have hcU : Uᶜ.card = q := by simp [U]
  let P : Fin 32 → Fin 32 → C → C → (↥U → LR C) → Prop := fun _ _ _ _ _ => True
  have hunf := epv_unfold_splitU_le dig (r := r) g1 g2 A1 A2 U P (fun _ _ _ _ => trivial) hd ga_U hdet
  have hmonoTs : Mono2Upto q (fun a b => K * gts a b) :=
    ⟨fun x y hxy => mul_le_mul_of_nonneg_left (hgts_m.1 x y hxy) hK,
     fun x y hxy => mul_le_mul_of_nonneg_left (hgts_m.2 x y hxy) hK⟩
  have hmonoTd : Mono2Upto q (fun a b => K * gtdSat a b) :=
    ⟨fun x y hxy => mul_le_mul_of_nonneg_left (hgtd_m.1 x y hxy) hK,
     fun x y hxy => mul_le_mul_of_nonneg_left (hgtd_m.2 x y hxy) hK⟩
  have hpt : ∀ (ℓ1 ℓ2 : Fin 32) (y_U : ↥U → LR C),
      (∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
        ∑ y_s : ↥Uᶜ → LR C,
          let V1 := hitU U y_U ga_U ℓ1 g1
          let V2 := hitU U y_U ga_U ℓ2 g2
          let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
          let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
          let d' : Fin q → Fin 4 → ℚ := fun a =>
            if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
            else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
          EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d') ≤
      (Fintype.card C : ℚ) ^ q * K *
        (if grp ℓ1.val = grp ℓ2.val then (op2 30)^[q] gts 0 0 else (op2 30)^[q] gtdSat 0 0) := by
    intro ℓ1 ℓ2 y_U
    have hyU_eq : ∀ (k : ↥(∅ ∪ ∅ : Finset (Fin q)) → Fin 4), rotLREquivTwo hd0 ℓ1 ℓ2 k y_U = y_U :=
      fun k => funext fun u => absurd u.2 (Finset.notMem_empty _)
    have hga_eq : ga_U = fun a => if a.1 ∈ (∅ : Finset (Fin q)) then g1 else g2 :=
      funext fun u => absurd u.2 (Finset.notMem_empty _)
    by_cases hmod : grp ℓ1.val = grp ℓ2.val
    · have hpeel := peel_td_to_ts_two_of_out dig hg hmod hd0 hd hK hgts_nn hgts_cl hNextTs y_U
      have hk0 :
          ((1 / 4 : ℚ) ^ (∅ ∪ ∅ : Finset (Fin q)).card *
            ∑ k : ↥(∅ ∪ ∅ : Finset (Fin q)) → Fin 4,
              ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
                ∑ y_s : ↥Uᶜ → LR C,
                  let V1 := hitU (∅ ∪ ∅) (rotLREquivTwo hd0 ℓ1 ℓ2 k y_U) (fun a => if a.1 ∈ (∅ : Finset (Fin q)) then g1 else g2) ℓ1 g1
                  let V2 := hitU (∅ ∪ ∅) (rotLREquivTwo hd0 ℓ1 ℓ2 k y_U) (fun a => if a.1 ∈ (∅ : Finset (Fin q)) then g1 else g2) ℓ2 g2
                  let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
                  let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
                  let d' : Fin q → Fin 4 → ℚ := fun a =>
                    if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
                    else detDist (grp (rotLREquivTwo hd0 ℓ1 ℓ2 k y_U ⟨a, not_mem_compl_not h⟩).1.val)
                  EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d') =
          (∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
            ∑ y_s : ↥Uᶜ → LR C,
              let V1 := hitU U y_U ga_U ℓ1 g1
              let V2 := hitU U y_U ga_U ℓ2 g2
              let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
              let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
              let d' : Fin q → Fin 4 → ℚ := fun a =>
                if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
                else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
              EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d') := by
        have hc0 : (∅ ∪ ∅ : Finset (Fin q)).card = 0 := by simp
        have hsng : ∀ k1 k2 : ↥(∅ ∪ ∅ : Finset (Fin q)) → Fin 4, k1 = k2 :=
          fun k1 k2 => funext fun u => absurd u.2 (by simp)
        rw [hc0, pow_zero, one_mul,
          Fintype.sum_eq_single (fun _ => 0) fun k hk => absurd (hsng k (fun _ => 0)) hk]
        simp only [hyU_eq, hga_eq]
        rfl
      rw [← hk0]
      refine hpeel.trans ?_
      have hc01 : (hitU U y_U (fun a => if a.1 ∈ (∅ : Finset (Fin q)) then g1 else g2) ℓ1 g1).card = 0 := by
        simp [U, hitU]
      have hc02 : (hitU U y_U (fun a => if a.1 ∈ (∅ : Finset (Fin q)) then g1 else g2) ℓ2 g2).card = 0 := by
        simp [U, hitU]
      rw [hcU, hc01, hc02, if_pos hmod]
      have hfold := outFold_td_30_le_upto hg ℓ1 ℓ2 hd Uᶜ hmonoTs 0 0 (by rw [hcU, zero_add, zero_add])
      rw [hcU, op2_iter_mul_const] at hfold
      calc (Fintype.card C : ℚ) ^ q * outFold g1 g2 ℓ1 ℓ2 dist Uᶜ (fun a b => K * gts a b) 0 0
          ≤ (Fintype.card C : ℚ) ^ q * (K * (op2 30)^[q] gts 0 0) :=
            mul_le_mul_of_nonneg_left hfold (by positivity)
        _ = _ := by ring
    · have hpeel := peel_tdSat_direct_of_out dig hg hmod U hd hK hgtd_nn hgtd_cl hNextTdSat ga_U y_U
      refine hpeel.trans ?_
      have hc01 : (hitU U y_U ga_U ℓ1 g1).card = 0 := by simp [U, hitU]
      have hc02 : (hitU U y_U ga_U ℓ2 g2).card = 0 := by simp [U, hitU]
      rw [hcU, hc01, hc02, if_neg hmod]
      have hfold := outFold_td_30_le_upto hg ℓ1 ℓ2 hd Uᶜ hmonoTd 0 0 (by rw [hcU, zero_add, zero_add])
      rw [hcU, op2_iter_mul_const] at hfold
      calc (Fintype.card C : ℚ) ^ q * outFold g1 g2 ℓ1 ℓ2 dist Uᶜ (fun a b => K * gtdSat a b) 0 0
          ≤ (Fintype.card C : ℚ) ^ q * (K * (op2 30)^[q] gtdSat 0 0) :=
            mul_le_mul_of_nonneg_left hfold (by positivity)
        _ = _ := by ring
  refine hunf.trans ?_
  have hsum_le :
      (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C,
        if P ℓ1 ℓ2 e1 e2 y_U then
          ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
            ∑ y_s : ↥Uᶜ → LR C,
              let V1 := hitU U y_U ga_U ℓ1 g1
              let V2 := hitU U y_U ga_U ℓ2 g2
              let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
              let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
              let d' : Fin q → Fin 4 → ℚ := fun a =>
                if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
                else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
              EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d'
        else 0) ≤
      (Fintype.card C : ℚ) * (Fintype.card C : ℚ) * ((Fintype.card C : ℚ) ^ q * K) *
        (256 * fSatDiff q gts gtdSat) := by
    have hs1 : ∀ ℓ1 ℓ2 : Fin 32,
        (∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C,
          if P ℓ1 ℓ2 e1 e2 y_U then
            ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
              ∑ y_s : ↥Uᶜ → LR C,
                let V1 := hitU U y_U ga_U ℓ1 g1
                let V2 := hitU U y_U ga_U ℓ2 g2
                let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
                let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
                let d' : Fin q → Fin 4 → ℚ := fun a =>
                  if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
                  else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
                EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d'
          else 0) ≤
        (Fintype.card C : ℚ) * (Fintype.card C : ℚ) * ((Fintype.card C : ℚ) ^ q * K) *
          (if grp ℓ1.val = grp ℓ2.val then (op2 30)^[q] gts 0 0 else (op2 30)^[q] gtdSat 0 0) := by
      intro ℓ1 ℓ2
      let rhs := (Fintype.card C : ℚ) ^ q * K *
        (if grp ℓ1.val = grp ℓ2.val then (op2 30)^[q] gts 0 0 else (op2 30)^[q] gtdSat 0 0)
      calc (∑ e1 : C, ∑ e2 : C, ∑ y_U : ↥U → LR C,
            if P ℓ1 ℓ2 e1 e2 y_U then
              ∑ ga_s : ↥Uᶜ → Fin 4, (∏ a : ↥Uᶜ, dist a.1 (ga_s a)) *
                ∑ y_s : ↥Uᶜ → LR C,
                  let V1 := hitU U y_U ga_U ℓ1 g1
                  let V2 := hitU U y_U ga_U ℓ2 g2
                  let H1 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
                  let H2 := Uᶜ.filter fun a => ∃ h : a ∈ Uᶜ, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
                  let d' : Fin q → Fin 4 → ℚ := fun a =>
                    if h : a ∈ Uᶜ then detDist (grp (y_s ⟨a, h⟩).1.val)
                    else detDist (grp (y_U ⟨a, not_mem_compl_not h⟩).1.val)
                  EPV dig q r (grp ℓ1.val) (grp ℓ2.val) (V1 ∪ H1) (V2 ∪ H2) d'
            else 0)
          ≤ ∑ _e1 : C, ∑ _e2 : C, ∑ _y_U : ↥U → LR C, rhs :=
            Finset.sum_le_sum fun e1 _ => Finset.sum_le_sum fun e2 _ =>
              Finset.sum_le_sum fun y_U _ => by
                rw [if_pos (trivial : P ℓ1 ℓ2 e1 e2 y_U)]
                exact hpt ℓ1 ℓ2 y_U
        _ = (Fintype.card C : ℚ) * (Fintype.card C : ℚ) * ((Fintype.card C : ℚ) ^ q * K) *
              (if grp ℓ1.val = grp ℓ2.val then (op2 30)^[q] gts 0 0 else (op2 30)^[q] gtdSat 0 0) := by
            have hcU0 : Fintype.card (↥U → LR C) = 1 := by simp [U]
            simp only [Finset.sum_const, Finset.card_univ, hcU0, nsmul_eq_mul]
            dsimp only [rhs]; ring
    have hsum_pair := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 32))) fun ℓ1 _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 32))) fun ℓ2 _ => hs1 ℓ1 ℓ2
    refine hsum_pair.trans (le_of_eq ?_)
    simp_rw [← Finset.mul_sum]
    congr 1
    have hcnt :
        (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
          if grp ℓ1.val = grp ℓ2.val then (op2 30)^[q] gts 0 0 else (op2 30)^[q] gtdSat 0 0) =
        256 * ((op2 30)^[q] gts 0 0 + 3 * (op2 30)^[q] gtdSat 0 0) := by
      have hp : ∀ ℓ1 ℓ2 : Fin 32,
          (if grp ℓ1.val = grp ℓ2.val then (op2 30)^[q] gts 0 0 else (op2 30)^[q] gtdSat 0 0) =
          (if grp ℓ1.val = grp ℓ2.val then (1 : ℚ) else 0) * (op2 30)^[q] gts 0 0 +
          (if grp ℓ1.val ≠ grp ℓ2.val then (1 : ℚ) else 0) * (op2 30)^[q] gtdSat 0 0 := by
        intro ℓ1 ℓ2; by_cases h : grp ℓ1.val = grp ℓ2.val <;> simp [h]
      simp_rw [hp, Finset.sum_add_distrib, ← Finset.sum_mul]
      have h1 : (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
          if grp ℓ1.val = grp ℓ2.val then (1 : ℚ) else 0) = 256 := by
        have hn : (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
            if grp ℓ1.val = grp ℓ2.val then (1 : ℕ) else 0) = 256 := by decide
        exact_mod_cast hn
      have h2 : (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
          if grp ℓ1.val ≠ grp ℓ2.val then (1 : ℚ) else 0) = 768 := by
        have hn : (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
            if grp ℓ1.val ≠ grp ℓ2.val then (1 : ℕ) else 0) = 768 := by decide
        exact_mod_cast hn
      rw [h1, h2]
      ring
    rw [hcnt, fSatDiff]
  refine hsum_le.trans (le_of_eq ?_)
  calc (Fintype.card C : ℚ) * (Fintype.card C : ℚ) * ((Fintype.card C : ℚ) ^ q * K) *
        (256 * fSatDiff q gts gtdSat)
      = ((256 : ℚ) * (Fintype.card C : ℚ) * (Fintype.card C : ℚ) * (Fintype.card C : ℚ) ^ q) *
          K * fSatDiff q gts gtdSat := by ring
    _ = (32 * (Fintype.card C : ℚ)) ^ (q + 2) / (4 * 32 ^ q) * K * fSatDiff q gts gtdSat := by
        rw [alg_satDiff q hC]
    _ = _ := by ring

private theorem fin16_eq_avg_clean (u0 : Fin 16) :
    let S := (Finset.univ : Finset (Fin 16)).erase u0
    let p : Fin 4 → ℚ := fun g => ((S.filter fun u => grp u.val = g).card : ℚ) / 15
    Prob4 p ∧ p (grp u0.val) ≤ 1 / 4 := by
  intro S p
  have hS : S.card = 15 := by simp [S]
  have hnonneg : ∀ g : Fin 4, 0 ≤ p g := fun g => by positivity
  have hsum : (∑ g : Fin 4, p g) = 1 := by
    have hs_nat : ∀ u : Fin 16, (∑ g : Fin 4, (Finset.univ.filter fun u' : Fin 16 => u' ≠ u ∧ grp u'.val = g).card) = 15 := by
      decide
    have hs' : (∑ g : Fin 4, (S.filter fun u => grp u.val = g).card) = 15 := by
      have hcard : ∀ g : Fin 4, (S.filter fun u => grp u.val = g).card =
          (Finset.univ.filter fun u' : Fin 16 => u' ≠ u0 ∧ grp u'.val = g).card := by
        intro g; congr 1; ext u; simp [S, and_comm]
      simp_rw [hcard]; exact hs_nat u0
    have hq : (∑ g : Fin 4, ((S.filter fun u => grp u.val = g).card : ℚ)) = 15 := by
      exact_mod_cast hs'
    simp only [p, ← Finset.sum_div, hq]; norm_num
  have hle : p (grp u0.val) ≤ 1 / 4 := by
    have hn : ∀ u : Fin 16, ((Finset.univ.erase u).filter fun x => grp x.val = grp u.val).card = 3 := by
      decide
    have hq : ((S.filter fun x => grp x.val = grp u0.val).card : ℚ) = 3 := by
      exact_mod_cast hn u0
    dsimp only [p]; rw [hq]; norm_num
  exact ⟨⟨hnonneg, hsum⟩, hle⟩

private theorem fin16_ts_avg_clean {u1 u2 : Fin 16} (hne : u1 ≠ u2) (hmod : grp u1.val = grp u2.val) :
    let S : Finset (Fin 16) := Finset.univ \ {u1, u2}
    let p : Fin 4 → ℚ := fun g => ((S.filter fun u => grp u.val = g).card : ℚ) / 14
    Prob4 p ∧ p (grp u1.val) ≤ 1 / 4 := by
  intro S p
  have hnonneg : ∀ g : Fin 4, 0 ≤ p g := fun g => by positivity
  have hsum : (∑ g : Fin 4, p g) = 1 := by
    have hs_nat : ∀ a b : Fin 16, a ≠ b →
        (∑ g : Fin 4, ((Finset.univ \ {a, b}).filter fun u => grp u.val = g).card) = 14 := by
      decide
    have hq : (∑ g : Fin 4, ((S.filter fun u => grp u.val = g).card : ℚ)) = 14 := by
      exact_mod_cast hs_nat u1 u2 hne
    simp only [p, ← Finset.sum_div, hq]; norm_num
  have hle : p (grp u1.val) ≤ 1 / 4 := by
    have hn : ∀ a b : Fin 16, a ≠ b → grp a.val = grp b.val →
        ((Finset.univ \ {a, b}).filter fun x => grp x.val = grp a.val).card = 2 := by decide
    have hq : ((S.filter fun x => grp x.val = grp u1.val).card : ℚ) = 2 := by
      exact_mod_cast hn u1 u2 hne hmod
    dsimp only [p]; rw [hq]; norm_num
  exact ⟨⟨hnonneg, hsum⟩, hle⟩

private theorem fin16_td_avg_clean {u1 u2 : Fin 16} (hmod : grp u1.val ≠ grp u2.val) :
    let S : Finset (Fin 16) := Finset.univ \ {u1, u2}
    let p : Fin 4 → ℚ := fun g => ((S.filter fun u => grp u.val = g).card : ℚ) / 14
    Prob4 p ∧ p (grp u1.val) ≤ 8 / 31 ∧ p (grp u2.val) ≤ 8 / 31 := by
  intro S p
  have hne : u1 ≠ u2 := fun h => hmod (congrArg (fun x : Fin 16 => grp x.val) h)
  have hnonneg : ∀ g : Fin 4, 0 ≤ p g := fun g => by positivity
  have hsum : (∑ g : Fin 4, p g) = 1 := by
    have hs_nat : ∀ a b : Fin 16, a ≠ b →
        (∑ g : Fin 4, ((Finset.univ \ {a, b}).filter fun u => grp u.val = g).card) = 14 := by
      decide
    have hq : (∑ g : Fin 4, ((S.filter fun u => grp u.val = g).card : ℚ)) = 14 := by
      exact_mod_cast hs_nat u1 u2 hne
    simp only [p, ← Finset.sum_div, hq]; norm_num
  have hl : p (grp u1.val) ≤ 8 / 31 := by
    have hn : ∀ a b : Fin 16, grp a.val ≠ grp b.val →
        ((Finset.univ \ {a, b}).filter fun x => grp x.val = grp a.val).card = 3 := by decide
    have hq : ((S.filter fun x => grp x.val = grp u1.val).card : ℚ) = 3 := by
      exact_mod_cast hn u1 u2 hmod
    dsimp only [p]; rw [hq]; norm_num
  have hr : p (grp u2.val) ≤ 8 / 31 := by
    have hn : ∀ a b : Fin 16, grp a.val ≠ grp b.val →
        ((Finset.univ \ {a, b}).filter fun x => grp x.val = grp b.val).card = 3 := by decide
    have hq : ((S.filter fun x => grp x.val = grp u2.val).card : ℚ) = 3 := by
      exact_mod_cast hn u1 u2 hmod
    dsimp only [p]; rw [hq]; norm_num
  exact ⟨⟨hnonneg, hsum⟩, hl, hr⟩

private theorem sum_epv_fin16_linear {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ)
    (q r : ℕ) (g1 g2 : Fin 4) (A1 A2 : Finset (Fin q))
    (d : Fin q → Fin 4 → ℚ) (a0 : Fin q) (S : Finset (Fin 16)) (hS_pos : 0 < S.card) :
    (∑ u0 ∈ S, EPV dig q r g1 g2 A1 A2 (fun x => if x = a0 then detDist (grp u0.val) else d x)) =
      (S.card : ℚ) * EPV dig q r g1 g2 A1 A2
        (fun x => if x = a0 then (fun g => ((S.filter fun u => grp u.val = g).card : ℚ) / S.card) else d x) := by
  let p : Fin 4 → ℚ := fun g => ((S.filter fun u => grp u.val = g).card : ℚ) / S.card
  rw [← EPV_linear dig q r g1 g2 A1 A2 d a0 p, Finset.mul_sum]
  have hsplit : ∀ g : Fin 4,
      (S.card : ℚ) * p g = ∑ u0 ∈ S, if grp u0.val = g then (1 : ℚ) else 0 := by
    intro g
    have hc : (S.card : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hS_pos.ne'
    dsimp only [p]
    rw [mul_div_cancel₀ _ hc, Finset.sum_boole]
  have hL :
      (∑ g : Fin 4, (S.card : ℚ) * p g * EPV dig q r g1 g2 A1 A2 (fun x => if x = a0 then detDist g else d x)) =
      ∑ g : Fin 4, ∑ u0 ∈ S,
        if grp u0.val = g then EPV dig q r g1 g2 A1 A2 (fun x => if x = a0 then detDist g else d x) else 0 := by
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hsplit g, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u0 _ => ?_
    split_ifs <;> simp
  have hrw :
      (∑ g : Fin 4, (S.card : ℚ) * (p g * EPV dig q r g1 g2 A1 A2 (fun x => if x = a0 then detDist g else d x))) =
      ∑ g : Fin 4, (S.card : ℚ) * p g * EPV dig q r g1 g2 A1 A2 (fun x => if x = a0 then detDist g else d x) :=
    Finset.sum_congr rfl fun g _ => by ring
  rw [hrw, hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u0 _ => ?_
  rw [Finset.sum_eq_single (grp u0.val)]
  · rw [if_pos rfl]
  · intro g _ hne; exact if_neg hne.symm
  · intro hnm; exact absurd (Finset.mem_univ _) hnm

private noncomputable def insertFin16Equiv {q : ℕ} {a0 : Fin q} {s : Finset (Fin q)} (ha : a0 ∉ s) :
    (↥(insert a0 s) → Fin 16) ≃ Fin 16 × (↥s → Fin 16) where
  toFun u := (u ⟨a0, Finset.mem_insert_self a0 s⟩, fun x => u ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
  invFun p x := if h : x.1 = a0 then p.1 else p.2 ⟨x.1, (Finset.mem_insert.1 x.2).resolve_left h⟩
  left_inv u := funext fun x => by
    by_cases hx : x.1 = a0
    · simp only [hx, ↓reduceDIte]; exact congrArg u (Subtype.ext hx.symm)
    · simp only [hx, ↓reduceDIte]
  right_inv p := Prod.ext (by simp) (funext fun x => by
    have hne : x.1 ≠ a0 := fun h => ha (h ▸ x.2)
    simp [hne])

private theorem peelFin16_same {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ)
    {q r : ℕ} {K : ℚ} (hK : 0 ≤ K) {gs : ℕ → ℚ} (hgs_cl : Clamped1 11 gs)
    (hNextS : NextLayerVs dig q r K gs) (u0 : Fin 16) :
    ∀ (s : Finset (Fin q)) (A : Finset (Fin q)), Disjoint s A →
      ∀ (dist : Fin q → Fin 4 → ℚ), DistValid dist →
        (∀ a ∈ A, dist a = detDist (grp u0.val)) →
        (∀ a ∉ s ∪ A, dist a (grp u0.val) ≤ 1 / 4) →
        (∑ u_s : ↥s → Fin 16,
          EPV dig q r (grp u0.val) (grp u0.val)
            (A ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u0)
            (A ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u0)
            (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val) else dist a)) ≤
          K * (op1 15)^[s.card] gs A.card := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro A _ dist hdv hA hc
    simp only [Finset.empty_union] at hc
    rw [Finset.card_empty, Function.iterate_zero_apply]
    have heq : ∀ f : ↥(∅ : Finset (Fin q)) → Fin 16,
        (fun a : Fin q => if h : a ∈ (∅ : Finset (Fin q)) then detDist (grp (f ⟨a, h⟩).val) else dist a) = dist := by
      intro f; funext a; simp only [Finset.notMem_empty, ↓reduceDIte]
    have h1 : ∀ f : ↥(∅ : Finset (Fin q)) → Fin 16,
        (A ∪ (∅ : Finset (Fin q)).filter fun a => ∃ h : a ∈ (∅ : Finset (Fin q)), f ⟨a, h⟩ = u0) = A := by
      intro f; ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.notMem_empty, false_and, or_false]
    rw [Fintype.sum_unique, h1 _, heq _]
    have hV : ValidS q A (grp u0.val) dist := ⟨hdv, hA, hc⟩
    exact (hNextS (grp u0.val) A dist hV).trans (le_of_eq (by rw [hgs_cl A.card]))
  | @insert a0 s ha ih =>
    intro A hdisj dist hdv hA hc
    have haA : a0 ∉ A := Finset.disjoint_left.1 hdisj (Finset.mem_insert_self a0 s)
    have hdisj' : Disjoint s A := Finset.disjoint_of_subset_left (Finset.subset_insert a0 s) hdisj
    have hdisj1 : Disjoint s (insert a0 A) := Finset.disjoint_insert_right.2 ⟨ha, hdisj'⟩
    let S := (Finset.univ : Finset (Fin 16)).erase u0
    have hS : S.card = 15 := by simp [S]
    rw [← Equiv.sum_comp (insertFin16Equiv ha).symm, Fintype.sum_prod_type, Finset.sum_comm]
    have hterm : ∀ (u_s : ↥s → Fin 16),
        (∑ u' : Fin 16,
          EPV dig q r (grp u0.val) (grp u0.val)
            (A ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u', u_s) ⟨a, h⟩ = u0)
            (A ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u', u_s) ⟨a, h⟩ = u0)
            (fun a => if h : a ∈ insert a0 s then detDist (grp ((insertFin16Equiv ha).symm (u', u_s) ⟨a, h⟩).val) else dist a)) =
        (∑ u' ∈ S, EPV dig q r (grp u0.val) (grp u0.val)
            (A ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u0)
            (A ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u0)
            (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
              else if a = a0 then detDist (grp u'.val) else dist a)) +
        EPV dig q r (grp u0.val) (grp u0.val)
          ((insert a0 A) ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u0)
          ((insert a0 A) ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u0)
          (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
            else if a = a0 then detDist (grp u0.val) else dist a) := by
      intro u_s
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u0), add_comm]
      have hsame_val :
          EPV dig q r (grp u0.val) (grp u0.val)
            (A ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u0, u_s) ⟨a, h⟩ = u0)
            (A ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u0, u_s) ⟨a, h⟩ = u0)
            (fun a => if h : a ∈ insert a0 s then detDist (grp ((insertFin16Equiv ha).symm (u0, u_s) ⟨a, h⟩).val) else dist a) =
          EPV dig q r (grp u0.val) (grp u0.val)
            ((insert a0 A) ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u0)
            ((insert a0 A) ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u0)
            (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
              else if a = a0 then detDist (grp u0.val) else dist a) := by
        have hs1 : (A ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u0, u_s) ⟨a, h⟩ = u0) =
            (insert a0 A) ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u0 := by
          ext a
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
          by_cases ha0 : a = a0
          · subst ha0; simp [insertFin16Equiv]
          · simp [insertFin16Equiv, ha0]
        have hd1 : (fun a => if h : a ∈ insert a0 s then detDist (grp ((insertFin16Equiv ha).symm (u0, u_s) ⟨a, h⟩).val) else dist a) =
            (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
              else if a = a0 then detDist (grp u0.val) else dist a) := by
          funext a
          by_cases hs' : a ∈ s
          · have ha0 : a ≠ a0 := fun h => ha (h ▸ hs')
            simp [hs', ha0, insertFin16Equiv]
          · by_cases ha0 : a = a0
            · subst ha0; simp [ha, insertFin16Equiv]
            · simp [hs', ha0]
        rw [hs1, hd1]
      have hS_val : ∀ u' ∈ S,
          EPV dig q r (grp u0.val) (grp u0.val)
            (A ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u', u_s) ⟨a, h⟩ = u0)
            (A ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u', u_s) ⟨a, h⟩ = u0)
            (fun a => if h : a ∈ insert a0 s then detDist (grp ((insertFin16Equiv ha).symm (u', u_s) ⟨a, h⟩).val) else dist a) =
          EPV dig q r (grp u0.val) (grp u0.val)
            (A ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u0)
            (A ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u0)
            (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
              else if a = a0 then detDist (grp u'.val) else dist a) := by
        intro u' hu'
        have hne : u' ≠ u0 := (Finset.mem_erase.1 hu').1
        have hs1 : (A ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u', u_s) ⟨a, h⟩ = u0) =
            (A ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u0) := by
          ext a
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
          by_cases ha0 : a = a0
          · subst ha0; simp [insertFin16Equiv, haA, hne, ha]
          · simp [insertFin16Equiv, ha0]
        have hd1 : (fun a => if h : a ∈ insert a0 s then detDist (grp ((insertFin16Equiv ha).symm (u', u_s) ⟨a, h⟩).val) else dist a) =
            (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
              else if a = a0 then detDist (grp u'.val) else dist a) := by
          funext a
          by_cases hs' : a ∈ s
          · have ha0 : a ≠ a0 := fun h => ha (h ▸ hs')
            simp [hs', ha0, insertFin16Equiv]
          · by_cases ha0 : a = a0
            · subst ha0; simp [ha, insertFin16Equiv]
            · simp [hs', ha0]
        rw [hs1, hd1]
      rw [hsame_val]
      refine congrArg (· + _) (Finset.sum_congr rfl fun u' hu' => hS_val u' hu')
    simp_rw [hterm, Finset.sum_add_distrib]
    have hS_lin : ∀ u_s : ↥s → Fin 16,
        (∑ u' ∈ S, EPV dig q r (grp u0.val) (grp u0.val)
            (A ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u0)
            (A ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u0)
            (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
              else if a = a0 then detDist (grp u'.val) else dist a)) =
        (15 : ℚ) * EPV dig q r (grp u0.val) (grp u0.val)
            (A ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u0)
            (A ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u0)
            (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
              else if a = a0 then (fun g => ((S.filter fun u => grp u.val = g).card : ℚ) / 15) else dist a) := by
      intro u_s
      let d_base : Fin q → Fin 4 → ℚ := fun a =>
        if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val) else dist a
      have heq1 : ∀ u' : Fin 16,
          (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
            else if a = a0 then detDist (grp u'.val) else dist a) =
          (fun a => if a = a0 then detDist (grp u'.val) else d_base a) := by
        intro u'; funext a; by_cases ha0 : a = a0 <;> simp [ha0, ha, d_base]
      simp_rw [heq1]
      rw [sum_epv_fin16_linear dig q r _ _ _ _ d_base a0 S (by rw [hS]; norm_num), hS]
      norm_num
      congr 2; funext a; by_cases ha0 : a = a0 <;> simp [ha0, ha, d_base]
    simp_rw [hS_lin, ← Finset.mul_sum]
    have havg := fin16_eq_avg_clean u0
    let p_avg : Fin 4 → ℚ := fun g => (((Finset.univ.erase u0).filter fun u => grp u.val = g).card : ℚ) / 15
    let d_S : Fin q → Fin 4 → ℚ := fun a => if a = a0 then p_avg else dist a
    have hdvS : DistValid d_S :=
      ⟨fun a g => by dsimp only [d_S]; split_ifs; exact havg.1.1 g; exact hdv.1 a g,
       fun a => by dsimp only [d_S]; split_ifs; exact havg.1.2; exact hdv.2 a⟩
    have hAS : ∀ a ∈ A, d_S a = detDist (grp u0.val) := fun a hm => by
      have hne0 : a ≠ a0 := fun h => haA (h ▸ hm)
      simp [d_S, hne0, hA a hm]
    have hcS : ∀ a ∉ s ∪ A, d_S a (grp u0.val) ≤ 1 / 4 := fun a hnm => by
      dsimp only [d_S]; split_ifs with ha0
      · exact havg.2
      · exact hc a (by simp [Finset.mem_union, Finset.mem_insert, ha0] at hnm ⊢; tauto)
    have h1_S :
        (∑ u_s : ↥s → Fin 16,
          EPV dig q r (grp u0.val) (grp u0.val)
            (A ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u0)
            (A ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u0)
            (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
              else if a = a0 then p_avg else dist a)) ≤ K * (op1 15)^[s.card] gs A.card := by
      have heq_s : ∀ u_s : ↥s → Fin 16,
          (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
            else if a = a0 then p_avg else dist a) =
          (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val) else d_S a) := by
        intro u_s; funext a; by_cases hs' : a ∈ s <;> simp [hs', d_S]
      simp_rw [heq_s]
      exact ih A hdisj' d_S hdvS hAS hcS
    let d_A : Fin q → Fin 4 → ℚ := fun a => if a = a0 then detDist (grp u0.val) else dist a
    have hdvA : DistValid d_A :=
      ⟨fun a g => by dsimp only [d_A]; split_ifs; exact (prob4_detDist (grp u0.val)).1 g; exact hdv.1 a g,
       fun a => by dsimp only [d_A]; split_ifs; exact (prob4_detDist (grp u0.val)).2; exact hdv.2 a⟩
    have hAA : ∀ a ∈ insert a0 A, d_A a = detDist (grp u0.val) := fun a hm => by
      dsimp only [d_A]; split_ifs with ha0
      · rfl
      · exact hA a ((Finset.mem_insert.1 hm).resolve_left ha0)
    have hcA : ∀ a ∉ s ∪ insert a0 A, d_A a (grp u0.val) ≤ 1 / 4 := fun a hnm => by
      have ha0 : a ≠ a0 := fun h => hnm (Finset.mem_union_right s (h ▸ Finset.mem_insert_self a0 A))
      simp only [d_A, ha0, ↓reduceIte]
      exact hc a (by simp [Finset.mem_union, Finset.mem_insert] at hnm ⊢; tauto)
    have h1_A :
        (∑ u_s : ↥s → Fin 16,
          EPV dig q r (grp u0.val) (grp u0.val)
            ((insert a0 A) ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u0)
            ((insert a0 A) ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u0)
            (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
              else if a = a0 then detDist (grp u0.val) else dist a)) ≤
        K * (op1 15)^[s.card] gs (A.card + 1) := by
      have heq_s : ∀ u_s : ↥s → Fin 16,
          (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
            else if a = a0 then detDist (grp u0.val) else dist a) =
          (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val) else d_A a) := by
        intro u_s; funext a; by_cases hs' : a ∈ s <;> simp [hs', d_A]
      simp_rw [heq_s]
      simpa [Finset.card_insert_of_notMem haA] using ih (insert a0 A) hdisj1 d_A hdvA hAA hcA
    have hfin1 : (15 : ℚ) * (K * (op1 15)^[s.card] gs A.card) + K * (op1 15)^[s.card] gs (A.card + 1) =
        K * (op1 15)^[(insert a0 s).card] gs A.card := by
      rw [Finset.card_insert_of_notMem ha, Function.iterate_succ_apply']
      simp only [op1, opA_def]; ring
    linarith [mul_le_mul_of_nonneg_left h1_S (by norm_num : (0 : ℚ) ≤ 15)]

private theorem peelFin16_ts {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ)
    {q r : ℕ} {K : ℚ} (hK : 0 ≤ K) {gts : ℕ → ℕ → ℚ} (hgts_cl : Clamped2 8 gts)
    (hNextTs : NextLayerVts dig q r K gts) {u1 u2 : Fin 16} (hne : u1 ≠ u2)
    (hmod : grp u1.val = grp u2.val) :
    ∀ (s : Finset (Fin q)) (A1 A2 : Finset (Fin q)), Disjoint s (A1 ∪ A2) → Disjoint A1 A2 →
      ∀ (dist : Fin q → Fin 4 → ℚ), DistValid dist →
        (∀ a ∈ A1, dist a = detDist (grp u1.val)) →
        (∀ a ∈ A2, dist a = detDist (grp u2.val)) →
        (∀ a ∉ s ∪ A1 ∪ A2, dist a (grp u1.val) ≤ 1 / 4) →
        (∑ u_s : ↥s → Fin 16,
          EPV dig q r (grp u1.val) (grp u2.val)
            (A1 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u1)
            (A2 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u2)
            (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val) else dist a)) ≤
          K * (op2 14)^[s.card] gts A1.card A2.card := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro A1 A2 _ hd12 dist hdv hA1 hA2 hc
    have h1 : ∀ f : ↥(∅ : Finset (Fin q)) → Fin 16,
        (A1 ∪ (∅ : Finset (Fin q)).filter fun a => ∃ h : a ∈ (∅ : Finset (Fin q)), f ⟨a, h⟩ = u1) = A1 := by
      intro f; ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.notMem_empty, false_and, or_false]
    have h2 : ∀ f : ↥(∅ : Finset (Fin q)) → Fin 16,
        (A2 ∪ (∅ : Finset (Fin q)).filter fun a => ∃ h : a ∈ (∅ : Finset (Fin q)), f ⟨a, h⟩ = u2) = A2 := by
      intro f; ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.notMem_empty, false_and, or_false]
    have heq : ∀ f : ↥(∅ : Finset (Fin q)) → Fin 16,
        (fun a : Fin q => if h : a ∈ (∅ : Finset (Fin q)) then detDist (grp (f ⟨a, h⟩).val) else dist a) = dist := by
      intro f; funext a; simp only [Finset.notMem_empty, ↓reduceDIte]
    rw [Finset.card_empty, Function.iterate_zero_apply, Fintype.sum_unique, h1 _, h2 _, heq _]
    have hA2' : ∀ a ∈ A2, dist a = detDist (grp u1.val) := fun a hm => by rw [hA2 a hm, hmod]
    have hV : ValidTs q A1 A2 (grp u1.val) dist := ⟨hd12, hdv, hA1, hA2', fun a hnm =>
      hc a (by simp [Finset.mem_union] at hnm ⊢; tauto)⟩
    rw [← hmod]
    exact (hNextTs (grp u1.val) A1 A2 dist hV).trans (le_of_eq (by rw [hgts_cl A1.card A2.card]))
  | @insert a0 s ha ih =>
    intro A1 A2 hdisj hd12 dist hdv hA1 hA2 hc
    have haA1 : a0 ∉ A1 := Finset.disjoint_left.1 hdisj (Finset.mem_insert_self a0 s) |> fun h =>
      fun m => h (Finset.mem_union_left A2 m)
    have haA2 : a0 ∉ A2 := Finset.disjoint_left.1 hdisj (Finset.mem_insert_self a0 s) |> fun h =>
      fun m => h (Finset.mem_union_right A1 m)
    have hdisj' : Disjoint s (A1 ∪ A2) := Finset.disjoint_of_subset_left (Finset.subset_insert a0 s) hdisj
    have hd_ins1 : Disjoint (insert a0 A1) A2 := Finset.disjoint_insert_left.2 ⟨haA2, hd12⟩
    have hd_ins2 : Disjoint A1 (insert a0 A2) := Finset.disjoint_insert_right.2 ⟨haA1, hd12⟩
    have hdisj1 : Disjoint s ((insert a0 A1) ∪ A2) := by
      rw [Finset.insert_union]; exact Finset.disjoint_insert_right.2 ⟨ha, hdisj'⟩
    have hdisj2 : Disjoint s (A1 ∪ insert a0 A2) := by
      rw [Finset.union_insert]; exact Finset.disjoint_insert_right.2 ⟨ha, hdisj'⟩
    let S : Finset (Fin 16) := Finset.univ \ {u1, u2}
    have hS : S.card = 14 := by
      have hn : ∀ a b : Fin 16, a ≠ b → (Finset.univ \ {a, b} : Finset (Fin 16)).card = 14 := by decide
      exact hn u1 u2 hne
    rw [← Equiv.sum_comp (insertFin16Equiv ha).symm, Fintype.sum_prod_type, Finset.sum_comm]
    have hterm : ∀ (u_s : ↥s → Fin 16),
        (∑ u' : Fin 16,
          EPV dig q r (grp u1.val) (grp u2.val)
            (A1 ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u', u_s) ⟨a, h⟩ = u1)
            (A2 ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u', u_s) ⟨a, h⟩ = u2)
            (fun a => if h : a ∈ insert a0 s then detDist (grp ((insertFin16Equiv ha).symm (u', u_s) ⟨a, h⟩).val) else dist a)) =
        (∑ u' ∈ S, EPV dig q r (grp u1.val) (grp u2.val)
            (A1 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u1)
            (A2 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u2)
            (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
              else if a = a0 then detDist (grp u'.val) else dist a)) +
        EPV dig q r (grp u1.val) (grp u2.val)
          ((insert a0 A1) ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u1)
          (A2 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u2)
          (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
            else if a = a0 then detDist (grp u1.val) else dist a) +
        EPV dig q r (grp u1.val) (grp u2.val)
          (A1 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u1)
          ((insert a0 A2) ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u2)
          (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
            else if a = a0 then detDist (grp u2.val) else dist a) := by
      intro u_s
      have hpart : ∀ f : Fin 16 → ℚ,
          (∑ u' : Fin 16, f u') = (∑ u' ∈ S, f u') + f u1 + f u2 := by
        intro f
        have h1 : f u1 + ∑ u' ∈ Finset.univ.erase u1, f u' = ∑ u' : Fin 16, f u' :=
          Finset.add_sum_erase _ f (Finset.mem_univ u1)
        have hu2m : u2 ∈ Finset.univ.erase u1 := Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ u2⟩
        have h2 : f u2 + ∑ u' ∈ (Finset.univ.erase u1).erase u2, f u' = ∑ u' ∈ Finset.univ.erase u1, f u' :=
          Finset.add_sum_erase _ f hu2m
        have hSe : (Finset.univ.erase u1).erase u2 = S := by
          ext x; simp [S, and_comm]
        rw [← h1, ← h2, hSe]; ring
      rw [hpart]
      have hd_rw : ∀ (u' : Fin 16),
          (fun a => if h : a ∈ insert a0 s then detDist (grp ((insertFin16Equiv ha).symm (u', u_s) ⟨a, h⟩).val) else dist a) =
          (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
            else if a = a0 then detDist (grp u'.val) else dist a) := by
        intro u'; funext a
        by_cases hs' : a ∈ s
        · have ha0 : a ≠ a0 := fun h => ha (h ▸ hs')
          simp [hs', ha0, insertFin16Equiv]
        · by_cases ha0 : a = a0
          · subst ha0; simp [ha, insertFin16Equiv]
          · simp [hs', ha0]
      have hS_term : ∀ u' ∈ S,
          EPV dig q r (grp u1.val) (grp u2.val)
            (A1 ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u', u_s) ⟨a, h⟩ = u1)
            (A2 ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u', u_s) ⟨a, h⟩ = u2)
            (fun a => if h : a ∈ insert a0 s then detDist (grp ((insertFin16Equiv ha).symm (u', u_s) ⟨a, h⟩).val) else dist a) =
          EPV dig q r (grp u1.val) (grp u2.val)
            (A1 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u1)
            (A2 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u2)
            (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
              else if a = a0 then detDist (grp u'.val) else dist a) := by
        intro u' hu'
        have hu1 : u' ≠ u1 := fun h => (Finset.mem_sdiff.1 hu').2 (by simp [h])
        have hu2 : u' ≠ u2 := fun h => (Finset.mem_sdiff.1 hu').2 (by simp [h])
        have hs1 : (A1 ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u', u_s) ⟨a, h⟩ = u1) =
            (A1 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u1) := by
          ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
          by_cases ha0 : a = a0
          · subst ha0; simp [insertFin16Equiv, haA1, hu1, ha]
          · simp [insertFin16Equiv, ha0]
        have hs2 : (A2 ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u', u_s) ⟨a, h⟩ = u2) =
            (A2 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u2) := by
          ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
          by_cases ha0 : a = a0
          · subst ha0; simp [insertFin16Equiv, haA2, hu2, ha]
          · simp [insertFin16Equiv, ha0]
        rw [hs1, hs2, hd_rw u']
      have hu1_term :
          EPV dig q r (grp u1.val) (grp u2.val)
            (A1 ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u1, u_s) ⟨a, h⟩ = u1)
            (A2 ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u1, u_s) ⟨a, h⟩ = u2)
            (fun a => if h : a ∈ insert a0 s then detDist (grp ((insertFin16Equiv ha).symm (u1, u_s) ⟨a, h⟩).val) else dist a) =
          EPV dig q r (grp u1.val) (grp u2.val)
            ((insert a0 A1) ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u1)
            (A2 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u2)
            (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
              else if a = a0 then detDist (grp u1.val) else dist a) := by
        have hs1 : (A1 ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u1, u_s) ⟨a, h⟩ = u1) =
            ((insert a0 A1) ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u1) := by
          ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
          by_cases ha0 : a = a0
          · subst ha0; simp [insertFin16Equiv]
          · simp [insertFin16Equiv, ha0]
        have hs2 : (A2 ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u1, u_s) ⟨a, h⟩ = u2) =
            (A2 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u2) := by
          ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
          by_cases ha0 : a = a0
          · subst ha0; simp [insertFin16Equiv, haA2, hne, ha]
          · simp [insertFin16Equiv, ha0]
        rw [hs1, hs2, hd_rw u1]
      have hu2_term :
          EPV dig q r (grp u1.val) (grp u2.val)
            (A1 ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u2, u_s) ⟨a, h⟩ = u1)
            (A2 ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u2, u_s) ⟨a, h⟩ = u2)
            (fun a => if h : a ∈ insert a0 s then detDist (grp ((insertFin16Equiv ha).symm (u2, u_s) ⟨a, h⟩).val) else dist a) =
          EPV dig q r (grp u1.val) (grp u2.val)
            (A1 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u1)
            ((insert a0 A2) ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u2)
            (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
              else if a = a0 then detDist (grp u2.val) else dist a) := by
        have hs1 : (A1 ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u2, u_s) ⟨a, h⟩ = u1) =
            (A1 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u1) := by
          ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
          by_cases ha0 : a = a0
          · subst ha0; simp [insertFin16Equiv, haA1, hne.symm, ha]
          · simp [insertFin16Equiv, ha0]
        have hs2 : (A2 ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u2, u_s) ⟨a, h⟩ = u2) =
            ((insert a0 A2) ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u2) := by
          ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
          by_cases ha0 : a = a0
          · subst ha0; simp [insertFin16Equiv]
          · simp [insertFin16Equiv, ha0]
        rw [hs1, hs2, hd_rw u2]
      rw [Finset.sum_congr rfl hS_term, hu1_term, hu2_term]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hS_lin : ∀ u_s : ↥s → Fin 16,
        (∑ u' ∈ S, EPV dig q r (grp u1.val) (grp u2.val)
            (A1 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u1)
            (A2 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u2)
            (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
              else if a = a0 then detDist (grp u'.val) else dist a)) =
        (14 : ℚ) * EPV dig q r (grp u1.val) (grp u2.val)
            (A1 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u1)
            (A2 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u2)
            (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
              else if a = a0 then (fun g => ((S.filter fun u => grp u.val = g).card : ℚ) / 14) else dist a) := by
      intro u_s
      let d_base : Fin q → Fin 4 → ℚ := fun a =>
        if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val) else dist a
      have heq1 : ∀ u' : Fin 16,
          (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
            else if a = a0 then detDist (grp u'.val) else dist a) =
          (fun a => if a = a0 then detDist (grp u'.val) else d_base a) := by
        intro u'; funext a; by_cases ha0 : a = a0 <;> simp [ha0, ha, d_base]
      simp_rw [heq1]
      rw [sum_epv_fin16_linear dig q r _ _ _ _ d_base a0 S (by rw [hS]; norm_num), hS]
      norm_num
      congr 2; funext a; by_cases ha0 : a = a0 <;> simp [ha0, ha, d_base]
    simp_rw [hS_lin, ← Finset.mul_sum]
    have havg := fin16_ts_avg_clean hne hmod
    let p_avg : Fin 4 → ℚ := fun g => ((S.filter fun u => grp u.val = g).card : ℚ) / 14
    let d_S : Fin q → Fin 4 → ℚ := fun a => if a = a0 then p_avg else dist a
    have hdvS : DistValid d_S :=
      ⟨fun a g => by dsimp only [d_S]; split_ifs; exact havg.1.1 g; exact hdv.1 a g,
       fun a => by dsimp only [d_S]; split_ifs; exact havg.1.2; exact hdv.2 a⟩
    have h1S :
        (∑ u_s : ↥s → Fin 16,
          EPV dig q r (grp u1.val) (grp u2.val)
            (A1 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u1)
            (A2 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u2)
            (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
              else if a = a0 then p_avg else dist a)) ≤ K * (op2 14)^[s.card] gts A1.card A2.card := by
      have heq_s : ∀ u_s : ↥s → Fin 16,
          (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
            else if a = a0 then p_avg else dist a) =
          (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val) else d_S a) := by
        intro u_s; funext a; by_cases hs' : a ∈ s <;> simp [hs', d_S]
      simp_rw [heq_s]
      exact ih A1 A2 hdisj' hd12 d_S hdvS
        (fun a hm => by have hne0 : a ≠ a0 := fun h => haA1 (h ▸ hm); simp [d_S, hne0, hA1 a hm])
        (fun a hm => by have hne0 : a ≠ a0 := fun h => haA2 (h ▸ hm); simp [d_S, hne0, hA2 a hm])
        (fun a hnm => by
          dsimp only [d_S]; split_ifs with ha0
          · exact havg.2
          · exact hc a (by simp [Finset.mem_union, Finset.mem_insert, ha0] at hnm ⊢; tauto))
    let d_1 : Fin q → Fin 4 → ℚ := fun a => if a = a0 then detDist (grp u1.val) else dist a
    have hdv1 : DistValid d_1 :=
      ⟨fun a g => by dsimp only [d_1]; split_ifs; exact (prob4_detDist (grp u1.val)).1 g; exact hdv.1 a g,
       fun a => by dsimp only [d_1]; split_ifs; exact (prob4_detDist (grp u1.val)).2; exact hdv.2 a⟩
    have h1_1 :
        (∑ u_s : ↥s → Fin 16,
          EPV dig q r (grp u1.val) (grp u2.val)
            ((insert a0 A1) ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u1)
            (A2 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u2)
            (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
              else if a = a0 then detDist (grp u1.val) else dist a)) ≤
        K * (op2 14)^[s.card] gts (A1.card + 1) A2.card := by
      have heq_s : ∀ u_s : ↥s → Fin 16,
          (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
            else if a = a0 then detDist (grp u1.val) else dist a) =
          (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val) else d_1 a) := by
        intro u_s; funext a; by_cases hs' : a ∈ s <;> simp [hs', d_1]
      simp_rw [heq_s]
      simpa [Finset.card_insert_of_notMem haA1] using ih (insert a0 A1) A2 hdisj1 hd_ins1 d_1 hdv1
        (fun a hm => by
          dsimp only [d_1]; split_ifs with ha0
          · rfl
          · exact hA1 a ((Finset.mem_insert.1 hm).resolve_left ha0))
        (fun a hm => by have hne0 : a ≠ a0 := fun h => haA2 (h ▸ hm); simp [d_1, hne0, hA2 a hm])
        (fun a hnm => by
          have ha0 : a ≠ a0 := fun h => hnm (Finset.mem_union_left A2 (Finset.mem_union_right s (h ▸ Finset.mem_insert_self a0 A1)))
          simp only [d_1, ha0, ↓reduceIte]
          exact hc a (by simp [Finset.mem_union, Finset.mem_insert] at hnm ⊢; tauto))
    let d_2 : Fin q → Fin 4 → ℚ := fun a => if a = a0 then detDist (grp u2.val) else dist a
    have hdv2 : DistValid d_2 :=
      ⟨fun a g => by dsimp only [d_2]; split_ifs; exact (prob4_detDist (grp u2.val)).1 g; exact hdv.1 a g,
       fun a => by dsimp only [d_2]; split_ifs; exact (prob4_detDist (grp u2.val)).2; exact hdv.2 a⟩
    have h1_2 :
        (∑ u_s : ↥s → Fin 16,
          EPV dig q r (grp u1.val) (grp u2.val)
            (A1 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u1)
            ((insert a0 A2) ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u2)
            (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
              else if a = a0 then detDist (grp u2.val) else dist a)) ≤
        K * (op2 14)^[s.card] gts A1.card (A2.card + 1) := by
      have heq_s : ∀ u_s : ↥s → Fin 16,
          (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
            else if a = a0 then detDist (grp u2.val) else dist a) =
          (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val) else d_2 a) := by
        intro u_s; funext a; by_cases hs' : a ∈ s <;> simp [hs', d_2]
      simp_rw [heq_s]
      simpa [Finset.card_insert_of_notMem haA2] using ih A1 (insert a0 A2) hdisj2 hd_ins2 d_2 hdv2
        (fun a hm => by have hne0 : a ≠ a0 := fun h => haA1 (h ▸ hm); simp [d_2, hne0, hA1 a hm])
        (fun a hm => by
          dsimp only [d_2]; split_ifs with ha0
          · rfl
          · exact hA2 a ((Finset.mem_insert.1 hm).resolve_left ha0))
        (fun a hnm => by
          have ha0 : a ≠ a0 := fun h => hnm (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self a0 A2))
          simp only [d_2, ha0, ↓reduceIte]
          exact hc a (by simp [Finset.mem_union, Finset.mem_insert] at hnm ⊢; tauto))
    have hfin1 :
        (14 : ℚ) * (K * (op2 14)^[s.card] gts A1.card A2.card) +
          K * (op2 14)^[s.card] gts (A1.card + 1) A2.card +
          K * (op2 14)^[s.card] gts A1.card (A2.card + 1) =
        K * (op2 14)^[(insert a0 s).card] gts A1.card A2.card := by
      rw [Finset.card_insert_of_notMem ha, Function.iterate_succ_apply']
      simp only [op2, opB_def]; ring
    linarith [mul_le_mul_of_nonneg_left h1S (by norm_num : (0 : ℚ) ≤ 14)]

private theorem peelFin16_td {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ)
    {q r : ℕ} {K : ℚ} (hK : 0 ≤ K) {gtd : ℕ → ℕ → ℚ} (hgtd_cl : Clamped2 8 gtd)
    (hNextTd : NextLayerVtd dig q r K gtd) {u1 u2 : Fin 16} (hmod : grp u1.val ≠ grp u2.val) :
    ∀ (s : Finset (Fin q)) (A1 A2 : Finset (Fin q)), Disjoint s (A1 ∪ A2) → Disjoint A1 A2 →
      ∀ (dist : Fin q → Fin 4 → ℚ), DistValid dist →
        (∀ a ∈ A1, dist a = detDist (grp u1.val)) →
        (∀ a ∈ A2, dist a = detDist (grp u2.val)) →
        (∀ a ∉ s ∪ A1 ∪ A2, dist a (grp u1.val) ≤ 8 / 31 ∧ dist a (grp u2.val) ≤ 8 / 31) →
        (∑ u_s : ↥s → Fin 16,
          EPV dig q r (grp u1.val) (grp u2.val)
            (A1 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u1)
            (A2 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u2)
            (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val) else dist a)) ≤
          K * (op2 14)^[s.card] gtd A1.card A2.card := by
  have hne : u1 ≠ u2 := fun h => hmod (congrArg (fun x : Fin 16 => grp x.val) h)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro A1 A2 _ hd12 dist hdv hA1 hA2 hc
    have h1 : ∀ f : ↥(∅ : Finset (Fin q)) → Fin 16,
        (A1 ∪ (∅ : Finset (Fin q)).filter fun a => ∃ h : a ∈ (∅ : Finset (Fin q)), f ⟨a, h⟩ = u1) = A1 := by
      intro f; ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.notMem_empty, false_and, or_false]
    have h2 : ∀ f : ↥(∅ : Finset (Fin q)) → Fin 16,
        (A2 ∪ (∅ : Finset (Fin q)).filter fun a => ∃ h : a ∈ (∅ : Finset (Fin q)), f ⟨a, h⟩ = u2) = A2 := by
      intro f; ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.notMem_empty, false_and, or_false]
    have heq : ∀ f : ↥(∅ : Finset (Fin q)) → Fin 16,
        (fun a : Fin q => if h : a ∈ (∅ : Finset (Fin q)) then detDist (grp (f ⟨a, h⟩).val) else dist a) = dist := by
      intro f; funext a; simp only [Finset.notMem_empty, ↓reduceDIte]
    rw [Finset.card_empty, Function.iterate_zero_apply, Fintype.sum_unique, h1 _, h2 _, heq _]
    have hV : ValidTd q A1 A2 (grp u1.val) (grp u2.val) dist :=
      ⟨hmod, hd12, hdv, hA1, hA2, ∅, Finset.disjoint_empty_left _, by simp, fun a hnm =>
        hc a (by simp [Finset.mem_union] at hnm ⊢; tauto)⟩
    exact (hNextTd (grp u1.val) (grp u2.val) A1 A2 dist hV).trans
      (le_of_eq (by rw [hgtd_cl A1.card A2.card]))
  | @insert a0 s ha ih =>
    intro A1 A2 hdisj hd12 dist hdv hA1 hA2 hc
    have haA1 : a0 ∉ A1 := Finset.disjoint_left.1 hdisj (Finset.mem_insert_self a0 s) |> fun h =>
      fun m => h (Finset.mem_union_left A2 m)
    have haA2 : a0 ∉ A2 := Finset.disjoint_left.1 hdisj (Finset.mem_insert_self a0 s) |> fun h =>
      fun m => h (Finset.mem_union_right A1 m)
    have hdisj' : Disjoint s (A1 ∪ A2) := Finset.disjoint_of_subset_left (Finset.subset_insert a0 s) hdisj
    have hd_ins1 : Disjoint (insert a0 A1) A2 := Finset.disjoint_insert_left.2 ⟨haA2, hd12⟩
    have hd_ins2 : Disjoint A1 (insert a0 A2) := Finset.disjoint_insert_right.2 ⟨haA1, hd12⟩
    have hdisj1 : Disjoint s ((insert a0 A1) ∪ A2) := by
      rw [Finset.insert_union]; exact Finset.disjoint_insert_right.2 ⟨ha, hdisj'⟩
    have hdisj2 : Disjoint s (A1 ∪ insert a0 A2) := by
      rw [Finset.union_insert]; exact Finset.disjoint_insert_right.2 ⟨ha, hdisj'⟩
    let S : Finset (Fin 16) := Finset.univ \ {u1, u2}
    have hS : S.card = 14 := by
      have hn : ∀ a b : Fin 16, a ≠ b → (Finset.univ \ {a, b} : Finset (Fin 16)).card = 14 := by decide
      exact hn u1 u2 hne
    rw [← Equiv.sum_comp (insertFin16Equiv ha).symm, Fintype.sum_prod_type, Finset.sum_comm]
    have hterm : ∀ (u_s : ↥s → Fin 16),
        (∑ u' : Fin 16,
          EPV dig q r (grp u1.val) (grp u2.val)
            (A1 ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u', u_s) ⟨a, h⟩ = u1)
            (A2 ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u', u_s) ⟨a, h⟩ = u2)
            (fun a => if h : a ∈ insert a0 s then detDist (grp ((insertFin16Equiv ha).symm (u', u_s) ⟨a, h⟩).val) else dist a)) =
        (∑ u' ∈ S, EPV dig q r (grp u1.val) (grp u2.val)
            (A1 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u1)
            (A2 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u2)
            (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
              else if a = a0 then detDist (grp u'.val) else dist a)) +
        EPV dig q r (grp u1.val) (grp u2.val)
          ((insert a0 A1) ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u1)
          (A2 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u2)
          (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
            else if a = a0 then detDist (grp u1.val) else dist a) +
        EPV dig q r (grp u1.val) (grp u2.val)
          (A1 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u1)
          ((insert a0 A2) ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u2)
          (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
            else if a = a0 then detDist (grp u2.val) else dist a) := by
      intro u_s
      have hpart : ∀ f : Fin 16 → ℚ,
          (∑ u' : Fin 16, f u') = (∑ u' ∈ S, f u') + f u1 + f u2 := by
        intro f
        have h1 : f u1 + ∑ u' ∈ Finset.univ.erase u1, f u' = ∑ u' : Fin 16, f u' :=
          Finset.add_sum_erase _ f (Finset.mem_univ u1)
        have hu2m : u2 ∈ Finset.univ.erase u1 := Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ u2⟩
        have h2 : f u2 + ∑ u' ∈ (Finset.univ.erase u1).erase u2, f u' = ∑ u' ∈ Finset.univ.erase u1, f u' :=
          Finset.add_sum_erase _ f hu2m
        have hSe : (Finset.univ.erase u1).erase u2 = S := by
          ext x; simp [S, and_comm]
        rw [← h1, ← h2, hSe]; ring
      rw [hpart]
      have hd_rw : ∀ (u' : Fin 16),
          (fun a => if h : a ∈ insert a0 s then detDist (grp ((insertFin16Equiv ha).symm (u', u_s) ⟨a, h⟩).val) else dist a) =
          (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
            else if a = a0 then detDist (grp u'.val) else dist a) := by
        intro u'; funext a
        by_cases hs' : a ∈ s
        · have ha0 : a ≠ a0 := fun h => ha (h ▸ hs')
          simp [hs', ha0, insertFin16Equiv]
        · by_cases ha0 : a = a0
          · subst ha0; simp [ha, insertFin16Equiv]
          · simp [hs', ha0]
      have hS_term : ∀ u' ∈ S,
          EPV dig q r (grp u1.val) (grp u2.val)
            (A1 ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u', u_s) ⟨a, h⟩ = u1)
            (A2 ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u', u_s) ⟨a, h⟩ = u2)
            (fun a => if h : a ∈ insert a0 s then detDist (grp ((insertFin16Equiv ha).symm (u', u_s) ⟨a, h⟩).val) else dist a) =
          EPV dig q r (grp u1.val) (grp u2.val)
            (A1 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u1)
            (A2 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u2)
            (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
              else if a = a0 then detDist (grp u'.val) else dist a) := by
        intro u' hu'
        have hu1 : u' ≠ u1 := fun h => (Finset.mem_sdiff.1 hu').2 (by simp [h])
        have hu2 : u' ≠ u2 := fun h => (Finset.mem_sdiff.1 hu').2 (by simp [h])
        have hs1 : (A1 ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u', u_s) ⟨a, h⟩ = u1) =
            (A1 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u1) := by
          ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
          by_cases ha0 : a = a0
          · subst ha0; simp [insertFin16Equiv, haA1, hu1, ha]
          · simp [insertFin16Equiv, ha0]
        have hs2 : (A2 ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u', u_s) ⟨a, h⟩ = u2) =
            (A2 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u2) := by
          ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
          by_cases ha0 : a = a0
          · subst ha0; simp [insertFin16Equiv, haA2, hu2, ha]
          · simp [insertFin16Equiv, ha0]
        rw [hs1, hs2, hd_rw u']
      have hu1_term :
          EPV dig q r (grp u1.val) (grp u2.val)
            (A1 ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u1, u_s) ⟨a, h⟩ = u1)
            (A2 ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u1, u_s) ⟨a, h⟩ = u2)
            (fun a => if h : a ∈ insert a0 s then detDist (grp ((insertFin16Equiv ha).symm (u1, u_s) ⟨a, h⟩).val) else dist a) =
          EPV dig q r (grp u1.val) (grp u2.val)
            ((insert a0 A1) ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u1)
            (A2 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u2)
            (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
              else if a = a0 then detDist (grp u1.val) else dist a) := by
        have hs1 : (A1 ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u1, u_s) ⟨a, h⟩ = u1) =
            ((insert a0 A1) ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u1) := by
          ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
          by_cases ha0 : a = a0
          · subst ha0; simp [insertFin16Equiv]
          · simp [insertFin16Equiv, ha0]
        have hs2 : (A2 ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u1, u_s) ⟨a, h⟩ = u2) =
            (A2 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u2) := by
          ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
          by_cases ha0 : a = a0
          · subst ha0; simp [insertFin16Equiv, haA2, hne, ha]
          · simp [insertFin16Equiv, ha0]
        rw [hs1, hs2, hd_rw u1]
      have hu2_term :
          EPV dig q r (grp u1.val) (grp u2.val)
            (A1 ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u2, u_s) ⟨a, h⟩ = u1)
            (A2 ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u2, u_s) ⟨a, h⟩ = u2)
            (fun a => if h : a ∈ insert a0 s then detDist (grp ((insertFin16Equiv ha).symm (u2, u_s) ⟨a, h⟩).val) else dist a) =
          EPV dig q r (grp u1.val) (grp u2.val)
            (A1 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u1)
            ((insert a0 A2) ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u2)
            (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
              else if a = a0 then detDist (grp u2.val) else dist a) := by
        have hs1 : (A1 ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u2, u_s) ⟨a, h⟩ = u1) =
            (A1 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u1) := by
          ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
          by_cases ha0 : a = a0
          · subst ha0; simp [insertFin16Equiv, haA1, hne.symm, ha]
          · simp [insertFin16Equiv, ha0]
        have hs2 : (A2 ∪ (insert a0 s).filter fun a => ∃ h : a ∈ insert a0 s, (insertFin16Equiv ha).symm (u2, u_s) ⟨a, h⟩ = u2) =
            ((insert a0 A2) ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u2) := by
          ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
          by_cases ha0 : a = a0
          · subst ha0; simp [insertFin16Equiv]
          · simp [insertFin16Equiv, ha0]
        rw [hs1, hs2, hd_rw u2]
      rw [Finset.sum_congr rfl hS_term, hu1_term, hu2_term]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hS_lin : ∀ u_s : ↥s → Fin 16,
        (∑ u' ∈ S, EPV dig q r (grp u1.val) (grp u2.val)
            (A1 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u1)
            (A2 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u2)
            (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
              else if a = a0 then detDist (grp u'.val) else dist a)) =
        (14 : ℚ) * EPV dig q r (grp u1.val) (grp u2.val)
            (A1 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u1)
            (A2 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u2)
            (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
              else if a = a0 then (fun g => ((S.filter fun u => grp u.val = g).card : ℚ) / 14) else dist a) := by
      intro u_s
      let d_base : Fin q → Fin 4 → ℚ := fun a =>
        if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val) else dist a
      have heq1 : ∀ u' : Fin 16,
          (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
            else if a = a0 then detDist (grp u'.val) else dist a) =
          (fun a => if a = a0 then detDist (grp u'.val) else d_base a) := by
        intro u'; funext a; by_cases ha0 : a = a0 <;> simp [ha0, ha, d_base]
      simp_rw [heq1]
      rw [sum_epv_fin16_linear dig q r _ _ _ _ d_base a0 S (by rw [hS]; norm_num), hS]
      norm_num
      congr 2; funext a; by_cases ha0 : a = a0 <;> simp [ha0, ha, d_base]
    simp_rw [hS_lin, ← Finset.mul_sum]
    have havg := fin16_td_avg_clean hmod
    let p_avg : Fin 4 → ℚ := fun g => ((S.filter fun u => grp u.val = g).card : ℚ) / 14
    let d_S : Fin q → Fin 4 → ℚ := fun a => if a = a0 then p_avg else dist a
    have hdvS : DistValid d_S :=
      ⟨fun a g => by dsimp only [d_S]; split_ifs; exact havg.1.1 g; exact hdv.1 a g,
       fun a => by dsimp only [d_S]; split_ifs; exact havg.1.2; exact hdv.2 a⟩
    have h1S :
        (∑ u_s : ↥s → Fin 16,
          EPV dig q r (grp u1.val) (grp u2.val)
            (A1 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u1)
            (A2 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u2)
            (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
              else if a = a0 then p_avg else dist a)) ≤ K * (op2 14)^[s.card] gtd A1.card A2.card := by
      have heq_s : ∀ u_s : ↥s → Fin 16,
          (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
            else if a = a0 then p_avg else dist a) =
          (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val) else d_S a) := by
        intro u_s; funext a; by_cases hs' : a ∈ s <;> simp [hs', d_S]
      simp_rw [heq_s]
      exact ih A1 A2 hdisj' hd12 d_S hdvS
        (fun a hm => by have hne0 : a ≠ a0 := fun h => haA1 (h ▸ hm); simp [d_S, hne0, hA1 a hm])
        (fun a hm => by have hne0 : a ≠ a0 := fun h => haA2 (h ▸ hm); simp [d_S, hne0, hA2 a hm])
        (fun a hnm => by
          dsimp only [d_S]; split_ifs with ha0
          · exact ⟨havg.2.1, havg.2.2⟩
          · exact hc a (by simp [Finset.mem_union, Finset.mem_insert, ha0] at hnm ⊢; tauto))
    let d_1 : Fin q → Fin 4 → ℚ := fun a => if a = a0 then detDist (grp u1.val) else dist a
    have hdv1 : DistValid d_1 :=
      ⟨fun a g => by dsimp only [d_1]; split_ifs; exact (prob4_detDist (grp u1.val)).1 g; exact hdv.1 a g,
       fun a => by dsimp only [d_1]; split_ifs; exact (prob4_detDist (grp u1.val)).2; exact hdv.2 a⟩
    have h1_1 :
        (∑ u_s : ↥s → Fin 16,
          EPV dig q r (grp u1.val) (grp u2.val)
            ((insert a0 A1) ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u1)
            (A2 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u2)
            (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
              else if a = a0 then detDist (grp u1.val) else dist a)) ≤
        K * (op2 14)^[s.card] gtd (A1.card + 1) A2.card := by
      have heq_s : ∀ u_s : ↥s → Fin 16,
          (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
            else if a = a0 then detDist (grp u1.val) else dist a) =
          (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val) else d_1 a) := by
        intro u_s; funext a; by_cases hs' : a ∈ s <;> simp [hs', d_1]
      simp_rw [heq_s]
      simpa [Finset.card_insert_of_notMem haA1] using ih (insert a0 A1) A2 hdisj1 hd_ins1 d_1 hdv1
        (fun a hm => by
          dsimp only [d_1]; split_ifs with ha0
          · rfl
          · exact hA1 a ((Finset.mem_insert.1 hm).resolve_left ha0))
        (fun a hm => by have hne0 : a ≠ a0 := fun h => haA2 (h ▸ hm); simp [d_1, hne0, hA2 a hm])
        (fun a hnm => by
          have ha0 : a ≠ a0 := fun h => hnm (Finset.mem_union_left A2 (Finset.mem_union_right s (h ▸ Finset.mem_insert_self a0 A1)))
          simp only [d_1, ha0, ↓reduceIte]
          exact hc a (by simp [Finset.mem_union, Finset.mem_insert] at hnm ⊢; tauto))
    let d_2 : Fin q → Fin 4 → ℚ := fun a => if a = a0 then detDist (grp u2.val) else dist a
    have hdv2 : DistValid d_2 :=
      ⟨fun a g => by dsimp only [d_2]; split_ifs; exact (prob4_detDist (grp u2.val)).1 g; exact hdv.1 a g,
       fun a => by dsimp only [d_2]; split_ifs; exact (prob4_detDist (grp u2.val)).2; exact hdv.2 a⟩
    have h1_2 :
        (∑ u_s : ↥s → Fin 16,
          EPV dig q r (grp u1.val) (grp u2.val)
            (A1 ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u1)
            ((insert a0 A2) ∪ s.filter fun a => ∃ h : a ∈ s, u_s ⟨a, h⟩ = u2)
            (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
              else if a = a0 then detDist (grp u2.val) else dist a)) ≤
        K * (op2 14)^[s.card] gtd A1.card (A2.card + 1) := by
      have heq_s : ∀ u_s : ↥s → Fin 16,
          (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val)
            else if a = a0 then detDist (grp u2.val) else dist a) =
          (fun a => if h : a ∈ s then detDist (grp (u_s ⟨a, h⟩).val) else d_2 a) := by
        intro u_s; funext a; by_cases hs' : a ∈ s <;> simp [hs', d_2]
      simp_rw [heq_s]
      simpa [Finset.card_insert_of_notMem haA2] using ih A1 (insert a0 A2) hdisj2 hd_ins2 d_2 hdv2
        (fun a hm => by have hne0 : a ≠ a0 := fun h => haA1 (h ▸ hm); simp [d_2, hne0, hA1 a hm])
        (fun a hm => by
          dsimp only [d_2]; split_ifs with ha0
          · rfl
          · exact hA2 a ((Finset.mem_insert.1 hm).resolve_left ha0))
        (fun a hnm => by
          have ha0 : a ≠ a0 := fun h => hnm (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self a0 A2))
          simp only [d_2, ha0, ↓reduceIte]
          exact hc a (by simp [Finset.mem_union, Finset.mem_insert] at hnm ⊢; tauto))
    have hfin1 :
        (14 : ℚ) * (K * (op2 14)^[s.card] gtd A1.card A2.card) +
          K * (op2 14)^[s.card] gtd (A1.card + 1) A2.card +
          K * (op2 14)^[s.card] gtd A1.card (A2.card + 1) =
        K * (op2 14)^[(insert a0 s).card] gtd A1.card A2.card := by
      rw [Finset.card_insert_of_notMem ha, Function.iterate_succ_apply']
      simp only [op2, opB_def]; ring
    linarith [mul_le_mul_of_nonneg_left h1S (by norm_num : (0 : ℚ) ≤ 14)]

/-- **Layer-0 `Fin 16` top transition (`pairCount`)** over `PV dig q 9`. -/
theorem pairCount_le_top {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ)
    (q : ℕ) {K : ℚ} (hK : 0 ≤ K)
    {gs : ℕ → ℚ} (hgs_cl : Clamped1 11 gs)
    {gts gtd : ℕ → ℕ → ℚ} (hgts_cl : Clamped2 8 gts) (hgtd_cl : Clamped2 8 gtd)
    (hNextS : NextLayerVs dig q 9 K gs)
    (hNextTs : NextLayerVts dig q 9 K gts)
    (hNextTd : NextLayerVtd dig q 9 K gtd) :
    (pairCount dig 16 q : ℚ) ≤ 16 * K * fTop q gs gts gtd := by
  rw [pairCount_eq_PV dig 16 q]
  push_cast
  let eU : (Fin q → Fin 16) ≃ (↥(Finset.univ : Finset (Fin q)) → Fin 16) :=
    { toFun := fun u a => u a.1
      invFun := fun u a => u ⟨a, Finset.mem_univ a⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hterm : ∀ u1 u2 : Fin 16,
      (∑ u : Fin q → Fin 16,
        (PV dig q 9 (grp u1.val) (grp u2.val)
          (Finset.univ.filter fun a => u a = u1)
          (Finset.univ.filter fun a => u a = u2)
          (fun a => grp (u a).val) : ℚ)) ≤
      K * (if u1 = u2 then (op1 15)^[q] gs 0
           else if grp u1.val = grp u2.val then (op2 14)^[q] gts 0 0
           else (op2 14)^[q] gtd 0 0) := by
    intro u1 u2
    have hrw : (∑ u : Fin q → Fin 16,
        (PV dig q 9 (grp u1.val) (grp u2.val)
          (Finset.univ.filter fun a => u a = u1)
          (Finset.univ.filter fun a => u a = u2)
          (fun a => grp (u a).val) : ℚ)) =
      ∑ u_s : ↥(Finset.univ : Finset (Fin q)) → Fin 16,
        EPV dig q 9 (grp u1.val) (grp u2.val)
          (∅ ∪ (Finset.univ : Finset (Fin q)).filter fun a => ∃ h : a ∈ Finset.univ, u_s ⟨a, h⟩ = u1)
          (∅ ∪ (Finset.univ : Finset (Fin q)).filter fun a => ∃ h : a ∈ Finset.univ, u_s ⟨a, h⟩ = u2)
          (fun a => if h : a ∈ (Finset.univ : Finset (Fin q)) then detDist (grp (u_s ⟨a, h⟩).val) else detDist 0) := by
      rw [← Equiv.sum_comp eU.symm]
      refine Finset.sum_congr rfl fun u_s _ => ?_
      rw [← EPV_eq_PV_det]
      congr 1
      · ext a; simp [eU]
      · ext a; simp [eU]
      · funext a; simp [eU]
    rw [hrw]
    have hdv0 : DistValid (fun _ : Fin q => detDist (0 : Fin 4)) :=
      ⟨fun _ => (prob4_detDist 0).1, fun _ => (prob4_detDist 0).2⟩
    by_cases heq : u1 = u2
    · subst heq; rw [if_pos rfl]
      have hp := peelFin16_same dig hK hgs_cl hNextS u1 Finset.univ ∅ (by simp)
        (fun _ => detDist 0) hdv0 (fun _ hm => absurd hm (Finset.notMem_empty _))
        (fun a hnm => absurd (Finset.mem_union_left _ (Finset.mem_univ a)) hnm)
      simpa [Finset.card_univ, Fintype.card_fin] using hp
    · by_cases hmod : grp u1.val = grp u2.val
      · rw [if_neg heq, if_pos hmod]
        have hp := peelFin16_ts dig hK hgts_cl hNextTs heq hmod Finset.univ ∅ ∅
          (by simp) (by simp)
          (fun _ => detDist 0) hdv0
          (fun _ hm => absurd hm (Finset.notMem_empty _))
          (fun _ hm => absurd hm (Finset.notMem_empty _))
          (fun a hnm => absurd (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_univ a))) hnm)
        simpa [Finset.card_univ, Fintype.card_fin] using hp
      · rw [if_neg heq, if_neg hmod]
        have hp := peelFin16_td dig hK hgtd_cl hNextTd hmod Finset.univ ∅ ∅
          (by simp) (by simp)
          (fun _ => detDist 0) hdv0
          (fun _ hm => absurd hm (Finset.notMem_empty _))
          (fun _ hm => absurd hm (Finset.notMem_empty _))
          (fun a hnm => absurd (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_univ a))) hnm)
        simpa [Finset.card_univ, Fintype.card_fin] using hp
  have htot := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 16))) fun u1 _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 16))) fun u2 _ => hterm u1 u2
  refine htot.trans (le_of_eq ?_)
  simp_rw [← Finset.mul_sum]
  have hpart : ∀ (f : Fin 16 → Fin 16 → ℚ),
      (∑ u1 : Fin 16, ∑ u2 : Fin 16, f u1 u2) =
      (∑ u1 : Fin 16, ∑ u2 : Fin 16, if u1 = u2 then f u1 u2 else 0) +
      (∑ u1 : Fin 16, ∑ u2 : Fin 16, if u1 ≠ u2 ∧ grp u1.val = grp u2.val then f u1 u2 else 0) +
      (∑ u1 : Fin 16, ∑ u2 : Fin 16, if grp u1.val ≠ grp u2.val then f u1 u2 else 0) := by
    intro f
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u1 _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u2 _ => ?_
    by_cases h1 : u1 = u2
    · subst h1; simp
    · by_cases h2 : grp u1.val = grp u2.val <;> simp [h1, h2]
  rw [hpart]
  have hc1 : (∑ u1 : Fin 16, ∑ u2 : Fin 16,
      if u1 = u2 then
        if u1 = u2 then (op1 15)^[q] gs 0
        else if grp u1.val = grp u2.val then (op2 14)^[q] gts 0 0 else (op2 14)^[q] gtd 0 0
      else 0) = 16 * (op1 15)^[q] gs 0 := by
    have hp : ∀ u1 u2 : Fin 16,
        (if u1 = u2 then
          if u1 = u2 then (op1 15)^[q] gs 0
          else if grp u1.val = grp u2.val then (op2 14)^[q] gts 0 0 else (op2 14)^[q] gtd 0 0
         else 0) =
        (if u1 = u2 then (1 : ℚ) else 0) * (op1 15)^[q] gs 0 := by
      intro u1 u2; by_cases h : u1 = u2 <;> simp [h]
    simp_rw [hp, ← Finset.sum_mul]
    have hn : (∑ u1 : Fin 16, ∑ u2 : Fin 16, if u1 = u2 then (1 : ℕ) else 0) = 16 := by decide
    have hq : (∑ u1 : Fin 16, ∑ u2 : Fin 16, if u1 = u2 then (1 : ℚ) else 0) = 16 := by exact_mod_cast hn
    rw [hq]
  have hc2 : (∑ u1 : Fin 16, ∑ u2 : Fin 16,
      if u1 ≠ u2 ∧ grp u1.val = grp u2.val then
        if u1 = u2 then (op1 15)^[q] gs 0
        else if grp u1.val = grp u2.val then (op2 14)^[q] gts 0 0 else (op2 14)^[q] gtd 0 0
      else 0) = 48 * (op2 14)^[q] gts 0 0 := by
    have hp : ∀ u1 u2 : Fin 16,
        (if u1 ≠ u2 ∧ grp u1.val = grp u2.val then
          if u1 = u2 then (op1 15)^[q] gs 0
          else if grp u1.val = grp u2.val then (op2 14)^[q] gts 0 0 else (op2 14)^[q] gtd 0 0
         else 0) =
        (if u1 ≠ u2 ∧ grp u1.val = grp u2.val then (1 : ℚ) else 0) * (op2 14)^[q] gts 0 0 := by
      intro u1 u2; by_cases h : u1 ≠ u2 ∧ grp u1.val = grp u2.val <;> simp [h]
    simp_rw [hp, ← Finset.sum_mul]
    have hn : (∑ u1 : Fin 16, ∑ u2 : Fin 16,
        if u1 ≠ u2 ∧ grp u1.val = grp u2.val then (1 : ℕ) else 0) = 48 := by decide
    have hq : (∑ u1 : Fin 16, ∑ u2 : Fin 16,
        if u1 ≠ u2 ∧ grp u1.val = grp u2.val then (1 : ℚ) else 0) = 48 := by exact_mod_cast hn
    rw [hq]
  have hc3 : (∑ u1 : Fin 16, ∑ u2 : Fin 16,
      if grp u1.val ≠ grp u2.val then
        if u1 = u2 then (op1 15)^[q] gs 0
        else if grp u1.val = grp u2.val then (op2 14)^[q] gts 0 0 else (op2 14)^[q] gtd 0 0
      else 0) = 192 * (op2 14)^[q] gtd 0 0 := by
    have hp : ∀ u1 u2 : Fin 16,
        (if grp u1.val ≠ grp u2.val then
          if u1 = u2 then (op1 15)^[q] gs 0
          else if grp u1.val = grp u2.val then (op2 14)^[q] gts 0 0 else (op2 14)^[q] gtd 0 0
         else 0) =
        (if grp u1.val ≠ grp u2.val then (1 : ℚ) else 0) * (op2 14)^[q] gtd 0 0 := by
      intro u1 u2; by_cases h : grp u1.val ≠ grp u2.val
      · have hne : u1 ≠ u2 := fun h1 => h (congrArg (fun x : Fin 16 => grp x.val) h1)
        simp [h, hne]
      · simp [h]
    simp_rw [hp, ← Finset.sum_mul]
    have hn : (∑ u1 : Fin 16, ∑ u2 : Fin 16,
        if grp u1.val ≠ grp u2.val then (1 : ℕ) else 0) = 192 := by decide
    have hq : (∑ u1 : Fin 16, ∑ u2 : Fin 16,
        if grp u1.val ≠ grp u2.val then (1 : ℚ) else 0) = 192 := by exact_mod_cast hn
    rw [hq]
  rw [hc1, hc2, hc3, fTop]
  ring

/-- **Layer-0 normalized probability bound (`pairCoverQ`)**. -/
theorem pairCoverQ_le_top {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ)
    (q : ℕ) {K0 : ℚ} (hK0 : 0 ≤ K0)
    {gs : ℕ → ℚ} (hgs_cl : Clamped1 11 gs)
    {gts gtd : ℕ → ℕ → ℚ} (hgts_cl : Clamped2 8 gts) (hgtd_cl : Clamped2 8 gtd)
    (hNextS : NextLayerVs dig q 9 ((32 * (Fintype.card C : ℚ)) ^ (9 * (q + 2)) * K0) gs)
    (hNextTs : NextLayerVts dig q 9 ((32 * (Fintype.card C : ℚ)) ^ (9 * (q + 2)) * K0) gts)
    (hNextTd : NextLayerVtd dig q 9 ((32 * (Fintype.card C : ℚ)) ^ (9 * (q + 2)) * K0) gtd)
    {M : ℚ} (hM : 0 ≤ M) (hTop : fTop q gs gts gtd / (16 * 16 ^ q) ≤ M) :
    pairCoverQ dig 16 q ≤ K0 * M := by
  by_cases hC0 : IsEmpty C
  · have hcard0 : Fintype.card (Body 16 C) = 0 := by rw [card_body]; simp
    unfold pairCoverQ
    rw [hcard0]; simp [mul_nonneg hK0 hM]
  rw [not_isEmpty_iff] at hC0
  have hC : (0 : ℚ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hK : 0 ≤ (32 * (Fintype.card C : ℚ)) ^ (9 * (q + 2)) * K0 := by positivity
  have htop := pairCount_le_top dig q hK hgs_cl hgts_cl hgtd_cl hNextS hNextTs hNextTd
  have hf : fTop q gs gts gtd ≤ M * (16 * 16 ^ q) :=
    (div_le_iff₀ (by positivity : (0 : ℚ) < 16 * 16 ^ q)).1 hTop
  have hcard : (Fintype.card (Body 16 C) : ℚ) ^ (q + 2) =
      (16 : ℚ) ^ (q + 2) * (32 * (Fintype.card C : ℚ)) ^ (9 * (q + 2)) := by
    rw [card_body, show (16 * 32 ^ 9 * Fintype.card C ^ 9 : ℕ) = 16 * (32 * Fintype.card C) ^ 9 by rw [mul_pow, ← mul_assoc]]
    push_cast
    rw [mul_pow, ← pow_mul, mul_comm 9 (q + 2)]
  have hpos : (0 : ℚ) < (Fintype.card (Body 16 C) : ℚ) ^ (q + 2) := by
    rw [hcard]; positivity
  unfold pairCoverQ
  rw [div_le_iff₀ hpos]
  calc (pairCount dig 16 q : ℚ)
      ≤ 16 * ((32 * (Fintype.card C : ℚ)) ^ (9 * (q + 2)) * K0) * fTop q gs gts gtd := htop
    _ ≤ 16 * ((32 * (Fintype.card C : ℚ)) ^ (9 * (q + 2)) * K0) * (M * (16 * 16 ^ q)) :=
        mul_le_mul_of_nonneg_left hf (by positivity)
    _ = K0 * M * ((16 : ℚ) ^ (q + 2) * (32 * (Fintype.card C : ℚ)) ^ (9 * (q + 2))) := by
        rw [show (16 : ℚ) ^ (q + 2) = 16 * (16 * 16 ^ q) by rw [pow_add]; ring]
        ring
    _ = K0 * M * (Fintype.card (Body 16 C) : ℚ) ^ (q + 2) := by rw [← hcard]

/-- **Layer-0 real-valued probability bound (`exactPairCover`)**. -/
theorem exactPairCover_le_top {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ)
    (q : ℕ) {K0 : ℚ} (hK0 : 0 ≤ K0)
    {gs : ℕ → ℚ} (hgs_cl : Clamped1 11 gs)
    {gts gtd : ℕ → ℕ → ℚ} (hgts_cl : Clamped2 8 gts) (hgtd_cl : Clamped2 8 gtd)
    (hNextS : NextLayerVs dig q 9 ((32 * (Fintype.card C : ℚ)) ^ (9 * (q + 2)) * K0) gs)
    (hNextTs : NextLayerVts dig q 9 ((32 * (Fintype.card C : ℚ)) ^ (9 * (q + 2)) * K0) gts)
    (hNextTd : NextLayerVtd dig q 9 ((32 * (Fintype.card C : ℚ)) ^ (9 * (q + 2)) * K0) gtd)
    {M : ℚ} (hM : 0 ≤ M) (hTop : fTop q gs gts gtd / (16 * 16 ^ q) ≤ M) :
    exactPairCover dig 16 q ≤ ((K0 * M : ℚ) : ℝ) := by
  unfold exactPairCover
  exact_mod_cast pairCoverQ_le_top dig q hK0 hgs_cl hgts_cl hgtd_cl hNextS hNextTs hNextTd hM hTop

end LayerBounds

end ShrincsGolfCandidate.RhoB2


