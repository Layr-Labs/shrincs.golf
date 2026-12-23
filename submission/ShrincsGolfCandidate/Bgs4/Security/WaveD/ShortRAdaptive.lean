-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Bgs4.Security.WaveD.ShortR
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat

namespace ShrincsGolfCandidate.Bgs4.Security.WaveD.ShortRAdaptive

set_option linter.unusedSectionVars false

open Finset
open ShrincsGolfCandidate.Bgs4.Security.WaveD.ShortR (firstAccepted bern bern_nonneg bern_sum)

inductive DTree (G : Type*) where
  | leaf : DTree G
  | query (x : G) (k : Bool → DTree G) : DTree G

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def mu (w : G → Bool → ℝ) (A : G → Bool) : ℝ := ∏ x, w x (A x)

def bw (p : ℝ) : Bool → ℝ := fun b => if b then p else 1 - p

def restrictW (w : G → Bool → ℝ) (x : G) (b : Bool) : G → Bool → ℝ :=
  fun y c => if y = x then (if c = b then w y c else 0) else w y c

omit [AddCommGroup G] in
theorem mu_nonneg {w : G → Bool → ℝ} (hw : ∀ y b, 0 ≤ w y b) (A : G → Bool) : 0 ≤ mu w A :=
  prod_nonneg fun y _ => hw y (A y)

omit [AddCommGroup G] in
theorem restrictW_nonneg {w : G → Bool → ℝ} (hw : ∀ y b, 0 ≤ w y b) (x : G) (b : Bool) :
    ∀ y c, 0 ≤ restrictW w x b y c := by
  intro y c; unfold restrictW; split_ifs <;> first | exact hw y c | exact le_rfl

omit [AddCommGroup G] in

theorem sum_mu_mul (w c : G → Bool → ℝ) :
    ∑ A, mu w A * ∏ x, c x (A x) = ∏ x, ∑ b, w x b * c x b := by
  unfold mu
  simp_rw [← prod_mul_distrib]
  exact (Fintype.prod_sum (fun x b => w x b * c x b)).symm

omit [AddCommGroup G] in
theorem prod_ind_eq (A : G → Bool) (r : G) :
    ∏ x, (if x = r then (if A x then (1 : ℝ) else 0) else 1) = if A r then 1 else 0 := by
  rw [prod_ite_eq' univ r (fun x => if A x then (1 : ℝ) else 0), if_pos (mem_univ r)]

omit [AddCommGroup G] in

theorem sum_mu_ind {p : ℝ} {w : G → Bool → ℝ} {x : G} (hx : w x = bw p) :
    ∑ A, mu w A * (if A x then (1 : ℝ) else 0) = p * ∑ A, mu w A := by
  have h1 : ∑ A, mu w A * (if A x then (1 : ℝ) else 0) =
      ∏ y, ∑ b, w y b * (if y = x then (if b then (1 : ℝ) else 0) else 1) := by
    rw [← sum_mu_mul]; exact sum_congr rfl fun A _ => by rw [prod_ind_eq]
  have h2 : ∑ A, mu w A = ∏ y, ∑ b, w y b * (1 : ℝ) := by
    rw [← sum_mu_mul]; simp
  rw [h1, h2, ← mul_prod_erase univ _ (mem_univ x), ← mul_prod_erase univ _ (mem_univ x)]
  have hrest : ∏ y ∈ univ.erase x, ∑ b, w y b * (if y = x then (if b then (1 : ℝ) else 0) else 1) =
      ∏ y ∈ univ.erase x, ∑ b, w y b * (1 : ℝ) :=
    prod_congr rfl fun y hy => by simp only [if_neg (ne_of_mem_erase hy)]
  rw [hrest]
  simp only [hx, bw, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero]
  ring

variable (d : G) (T : ℕ)

def off : ℕ → G := fun i => i • d

def hitB (S : Finset G) (A : G → Bool) (R₀ : G) : Bool :=
  match firstAccepted (off d) T A R₀ with
  | some r => decide (r ∈ S)
  | none => false

def hits (S : Finset G) (A : G → Bool) : ℕ := (univ.filter fun R₀ => hitB d T S A R₀ = true).card

def window (r : G) (j : ℕ) : Finset G := (Icc 1 j).image fun i => r - i • d

open Classical in

noncomputable def Uset (S : Finset G) (A : G → Bool) (r : G) : Finset ℕ :=
  (Ico 1 T).filter fun j => r - j • d ∉ S ∧ ∀ i ∈ Icc 1 j, A (r - i • d) = false

omit [Fintype G] [DecidableEq G] in
theorem firstAccepted_spec {A : G → Bool} {R₀ r : G}
    (h : firstAccepted (off d) T A R₀ = some r) :
    ∃ i, i < T ∧ A (R₀ + i • d) = true ∧ (∀ j < i, A (R₀ + j • d) = false) ∧ r = R₀ + i • d := by
  unfold firstAccepted at h
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [List.find?_range_eq_some] at hi
  obtain ⟨hA, hmem, hlt⟩ := hi
  refine ⟨i, List.mem_range.mp hmem, hA, fun j hj => ?_, rfl⟩
  have := hlt j hj
  simpa [off] using this

theorem hits_le_pointwise (S : Finset G) (A : G → Bool) :
    (hits d T S A : ℝ) ≤ S.card + ∑ r ∈ S, (if A r then ((Uset d T S A r).card : ℝ) else 0) := by
  have hsub : univ.filter (fun R₀ => hitB d T S A R₀ = true) ⊆
      S ∪ (S.filter fun r => A r = true).biUnion fun r => (Uset d T S A r).image fun j => r - j • d := by
    intro R₀ hR
    simp only [mem_filter, mem_univ, true_and] at hR
    by_cases hS : R₀ ∈ S
    · exact mem_union_left _ hS
    refine mem_union_right _ ?_
    unfold hitB at hR
    split at hR
    next r hfa =>
      have hrS : r ∈ S := of_decide_eq_true hR
      obtain ⟨i, hiT, hAi, hprev, rfl⟩ := firstAccepted_spec d T hfa
      have hi0 : i ≠ 0 := by rintro rfl; simp at hrS; exact hS hrS
      rw [mem_biUnion]
      refine ⟨R₀ + i • d, mem_filter.mpr ⟨hrS, hAi⟩, mem_image.mpr ⟨i, ?_, add_sub_cancel_right _ _⟩⟩
      simp only [Uset, mem_filter, mem_Ico]
      refine ⟨⟨Nat.one_le_iff_ne_zero.mpr hi0, hiT⟩, by rw [add_sub_cancel_right]; exact hS, ?_⟩
      intro i' hi'
      rw [mem_Icc] at hi'
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi'.2
      have : R₀ + (i' + k) • d - i' • d = R₀ + k • d := by rw [add_nsmul]; abel
      rw [this]
      exact hprev k (by omega)
    next => exact absurd hR (by decide)
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  have hb := card_biUnion_le (s := S.filter fun r => A r = true)
    (t := fun r => (Uset d T S A r).image fun j => r - j • d)
  have hsum : ∑ r ∈ S.filter (fun r => A r = true), ((Uset d T S A r).image fun j => r - j • d).card ≤
      ∑ r ∈ S.filter (fun r => A r = true), (Uset d T S A r).card :=
    sum_le_sum fun r _ => card_image_le
  have hnat : hits d T S A ≤ S.card + ∑ r ∈ S.filter (fun r => A r = true), (Uset d T S A r).card := by
    unfold hits; omega
  rw [sum_filter] at hnat
  have := (Nat.cast_le (α := ℝ)).mpr hnat
  push_cast at this
  refine this.trans (le_of_eq ?_)
  congr 1

omit [Fintype G] in
theorem window_mono (r : G) {j j' : ℕ} (h : j ≤ j') : window d r j ⊆ window d r j' :=
  image_subset_image (Icc_subset_Icc le_rfl h)

theorem card_window_strictMonoOn (S : Finset G) (r : G) :
    StrictMonoOn (fun j => (window d r j \ S).card)
      ↑((Ico 1 T).filter fun j => r - j • d ∉ S ∧ r ∉ window d r j) := by
  intro j hj j' hj' hlt
  simp only [coe_filter, Set.mem_ofPred_eq, mem_Ico] at hj hj'
  apply card_lt_card
  rw [ssubset_iff_of_subset (sdiff_subset_sdiff (window_mono d r hlt.le) le_rfl)]
  refine ⟨r - j' • d, mem_sdiff.mpr ⟨mem_image.mpr ⟨j', mem_Icc.mpr ⟨hj'.1.1, le_rfl⟩, rfl⟩, hj'.2.1⟩, ?_⟩
  intro hmem
  obtain ⟨i, hi, hieq⟩ := mem_image.mp (mem_sdiff.mp hmem).1
  rw [mem_Icc] at hi
  apply hj'.2.2
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (lt_of_le_of_lt hi.2 hlt)
  refine mem_image.mpr ⟨k + 1, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  have h1 : j' • d = i • d + (k + 1) • d := by rw [← add_nsmul, hk]; congr 1
  have h2 : i • d = j' • d := sub_right_injective hieq
  rw [h2] at h1
  have h3 : (k + 1) • d = 0 := by
    have := congrArg (fun z => z - j' • d) h1
    simp only [sub_self, add_sub_cancel_left] at this
    exact this.symm
  rw [h3, sub_zero]

theorem sum_mu_window_le {p : ℝ} {S : Finset G} {w : G → Bool → ℝ}
    (hw : ∀ y b, 0 ≤ w y b) (hbern : ∀ y ∉ S, w y = bw p) (r : G) (W : Finset G) :
    ∑ A, mu w A * ((if A r then (1 : ℝ) else 0) * (if ∀ y ∈ W, A y = false then 1 else 0)) ≤
      (if r ∈ W then 0 else (1 - p) ^ (W \ S).card) * ∑ A, mu w A * (if A r then (1 : ℝ) else 0) := by
  set c : G → Bool → ℝ := fun x b =>
    (if x = r then (if b then 1 else 0) else 1) * (if x ∈ W then (if b then 0 else 1) else 1) with hc
  set e : G → Bool → ℝ := fun x b => if x = r then (if b then 1 else 0) else 1 with he
  have hL : ∑ A, mu w A * ((if A r then (1 : ℝ) else 0) * (if ∀ y ∈ W, A y = false then 1 else 0)) =
      ∏ x, ∑ b, w x b * c x b := by
    rw [← sum_mu_mul]
    refine sum_congr rfl fun A _ => ?_
    congr 1
    simp only [hc, prod_mul_distrib]
    rw [prod_ind_eq, prod_ite_mem univ W (fun x => if A x then (0 : ℝ) else 1), univ_inter]
    congr 1
    rw [show (∏ i ∈ W, if A i = true then (0 : ℝ) else 1) = ∏ i ∈ W, if A i = false then (1 : ℝ) else 0
      from prod_congr rfl fun y _ => by cases A y <;> simp, prod_boole]
    by_cases h : (∀ y ∈ W, A y = false) <;> simp [h]
  have hR : ∑ A, mu w A * (if A r then (1 : ℝ) else 0) = ∏ x, ∑ b, w x b * e x b := by
    rw [← sum_mu_mul]
    exact sum_congr rfl fun A _ => by rw [he, prod_ind_eq]
  rw [hL, hR]
  by_cases hrW : r ∈ W
  · rw [if_pos hrW, zero_mul]
    refine le_of_eq (prod_eq_zero (mem_univ r) ?_)
    simp [hc, hrW]
  rw [if_neg hrW]
  have hq : ((1 - p) ^ (W \ S).card : ℝ) = ∏ x, (if x ∈ W \ S then (1 - p) else 1) := by
    rw [prod_ite_mem univ (W \ S), univ_inter, prod_const]
  rw [hq, mul_comm, ← prod_mul_distrib]
  refine prod_le_prod (fun x _ => ?_) (fun x _ => ?_)
  · simp only [hc, Fintype.sum_bool]
    have := hw x true; have := hw x false
    split_ifs <;> simp <;> positivity
  · have ht := hw x true; have hf := hw x false
    simp only [hc, he, Fintype.sum_bool]
    by_cases hxr : x = r
    · subst hxr; simp [hrW]
    by_cases hxW : x ∈ W
    · by_cases hxS : x ∈ S
      · simp [hxr, hxW, hxS]; linarith
      · have hb := hbern x hxS
        simp [hxr, hxW, hxS, hb, bw]
    · simp [hxr, hxW]

theorem sum_window_geom_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (S : Finset G) (r : G) :
    ∑ j ∈ Ico 1 T, (if r - j • d ∉ S then (1 : ℝ) else 0) *
        (if r ∈ window d r j then 0 else (1 - p) ^ (window d r j \ S).card) ≤ (1 - p) / p := by
  set J := (Ico 1 T).filter fun j => r - j • d ∉ S ∧ r ∉ window d r j
  set m : ℕ → ℕ := fun j => (window d r j \ S).card
  have hrw : ∑ j ∈ Ico 1 T, (if r - j • d ∉ S then (1 : ℝ) else 0) *
      (if r ∈ window d r j then 0 else (1 - p) ^ (window d r j \ S).card) = ∑ j ∈ J, (1 - p) ^ m j := by
    rw [sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases h1 : r - j • d ∈ S <;> by_cases h2 : r ∈ window d r j <;> simp [h1, h2, m]
  rw [hrw]
  have hinj : Set.InjOn m ↑J := (card_window_strictMonoOn d T S r).injOn
  rw [← sum_image (f := fun k => (1 - p) ^ k) (fun a ha b hb h => hinj ha hb h)]
  have hsub : J.image m ⊆ Ico 1 (Fintype.card G + 1) := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    simp only [J, mem_filter, mem_Ico] at hj
    rw [mem_Ico]
    refine ⟨card_pos.mpr ⟨r - j • d, mem_sdiff.mpr ⟨mem_image.mpr ⟨j, mem_Icc.mpr ⟨hj.1.1, le_rfl⟩, rfl⟩,
      hj.2.1⟩⟩, Nat.lt_succ_of_le (card_le_univ _)⟩
  have hq0 : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  calc ∑ k ∈ J.image m, (1 - p) ^ k ≤ ∑ k ∈ Ico 1 (Fintype.card G + 1), (1 - p) ^ k :=
        sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => pow_nonneg hq0 k
    _ ≤ (1 - p) ^ 1 / (1 - (1 - p)) := geom_sum_Ico_le_of_lt_one hq0 hq1
    _ = (1 - p) / p := by rw [pow_one, sub_sub_cancel]

noncomputable def pot (p : ℝ) (S : Finset G) (A : G → Bool) : ℝ :=
  S.card + (1 - p) / p * ((S.filter fun x => A x = true).card : ℝ)

theorem leaf_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (S : Finset G) (w : G → Bool → ℝ)
    (hw : ∀ y b, 0 ≤ w y b) (hbern : ∀ y ∉ S, w y = bw p) :
    ∑ A, mu w A * (hits d T S A : ℝ) ≤ ∑ A, mu w A * pot p S A := by
  set κ := (1 - p) / p

  have hU : ∀ r, ∑ A, mu w A * (if A r then ((Uset d T S A r).card : ℝ) else 0) ≤
      κ * ∑ A, mu w A * (if A r then (1 : ℝ) else 0) := by
    intro r
    have hexp : ∀ A, mu w A * (if A r then ((Uset d T S A r).card : ℝ) else 0) =
        ∑ j ∈ Ico 1 T, (if r - j • d ∉ S then (1 : ℝ) else 0) *
          (mu w A * ((if A r then (1 : ℝ) else 0) *
            (if ∀ y ∈ window d r j, A y = false then 1 else 0))) := by
      intro A
      rw [Uset, card_filter]
      push_cast
      rw [mul_ite, mul_zero, mul_sum]
      split_ifs with hAr
      · refine sum_congr rfl fun j _ => ?_
        have hiff : (∀ y ∈ window d r j, A y = false) ↔ ∀ i ∈ Icc 1 j, A (r - i • d) = false := by
          unfold window
          constructor
          · intro h i hi; exact h _ (mem_image.mpr ⟨i, hi, rfl⟩)
          · intro h y hy; obtain ⟨i, hi, rfl⟩ := mem_image.mp hy; exact h i hi
        by_cases h1 : r - j • d ∈ S <;> by_cases h2 : ∀ i ∈ Icc 1 j, A (r - i • d) = false <;>
          simp [h1, h2, hiff]
      · simp
    simp_rw [hexp]
    rw [sum_comm]
    calc ∑ j ∈ Ico 1 T, ∑ A, (if r - j • d ∉ S then (1 : ℝ) else 0) *
          (mu w A * ((if A r then (1 : ℝ) else 0) * (if ∀ y ∈ window d r j, A y = false then 1 else 0)))
        = ∑ j ∈ Ico 1 T, (if r - j • d ∉ S then (1 : ℝ) else 0) *
          ∑ A, mu w A * ((if A r then (1 : ℝ) else 0) *
            (if ∀ y ∈ window d r j, A y = false then 1 else 0)) := by
          simp_rw [← mul_sum]
      _ ≤ ∑ j ∈ Ico 1 T, (if r - j • d ∉ S then (1 : ℝ) else 0) *
          ((if r ∈ window d r j then 0 else (1 - p) ^ (window d r j \ S).card) *
            ∑ A, mu w A * (if A r then (1 : ℝ) else 0)) := by
          refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (sum_mu_window_le hw hbern r _) (by split_ifs <;> norm_num)
      _ = (∑ j ∈ Ico 1 T, (if r - j • d ∉ S then (1 : ℝ) else 0) *
          (if r ∈ window d r j then 0 else (1 - p) ^ (window d r j \ S).card)) *
            ∑ A, mu w A * (if A r then (1 : ℝ) else 0) := by
          rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
      _ ≤ κ * ∑ A, mu w A * (if A r then (1 : ℝ) else 0) :=
          mul_le_mul_of_nonneg_right (sum_window_geom_le d T hp0 hp1 S r)
            (sum_nonneg fun A _ => mul_nonneg (mu_nonneg hw A) (by split_ifs <;> norm_num))
  calc ∑ A, mu w A * (hits d T S A : ℝ)
      ≤ ∑ A, mu w A * (S.card + ∑ r ∈ S, (if A r then ((Uset d T S A r).card : ℝ) else 0)) :=
        sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (hits_le_pointwise d T S A) (mu_nonneg hw A)
    _ = ∑ A, mu w A * S.card + ∑ r ∈ S, ∑ A, mu w A * (if A r then ((Uset d T S A r).card : ℝ) else 0) := by
        simp_rw [mul_add, sum_add_distrib, mul_sum]; rw [sum_comm (s := univ)]
    _ ≤ ∑ A, mu w A * S.card + ∑ r ∈ S, κ * ∑ A, mu w A * (if A r then (1 : ℝ) else 0) :=
        add_le_add le_rfl (sum_le_sum fun r _ => hU r)
    _ = ∑ A, mu w A * pot p S A := by
        have hA : ∀ A, mu w A * pot p S A =
            mu w A * S.card + κ * ∑ r ∈ S, mu w A * (if A r then (1 : ℝ) else 0) := by
          intro A
          unfold pot
          rw [card_filter]
          push_cast
          rw [← mul_sum]
          ring
        rw [sum_congr rfl fun A _ => hA A, sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm (s := S)]

end ShrincsGolfCandidate.Bgs4.Security.WaveD.ShortRAdaptive
