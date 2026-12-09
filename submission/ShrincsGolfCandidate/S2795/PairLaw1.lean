import ShrincsGolfCandidate.S2795.PairStep

/-!
# The local law as one integer sum (`Law.lean`)

`s` signatures of a group draw leaves, the `a` of them with the target's owner also draw words. Their joint effect is one
threshold per level (`tau`). Summation by parts over the grid of thresholds turns the sum over all outcomes into a sum over
800 grid points of a product over the signatures (`count`).
-/

namespace P512S

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

open Finset

/-- Largest digits. -/
def cp : Fin 3 → ℕ := ![8, 8, 6]
theorem dig_le : ∀ (w : Wd) (j : Fin 3), dig w j ≤ cp j := by
  rintro ⟨⟨a, b, c⟩, h⟩ j
  have := a.isLt; have := b.isLt; have := c.isLt
  fin_cases j <;> simp [dig, cp] <;> omega

theorem agree_succ {j : ℕ} {l x : Leaf} (hj : j < 3) (h : agree (j + 1) l x) : agree j l x := by
  unfold agree at *
  have e : 2 ^ (3 - j) = 2 ^ (3 - (j + 1)) * 2 := by rw [← pow_succ]; congr 1; omega
  rw [e, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

/-- Words below a grid point. -/
def Tc (a b c : ℕ) : ℕ := (univ.filter fun w : Wd => dig w 0 < a ∧ dig w 1 < b ∧ dig w 2 < c).card

/-- Sibling leaves at level `d`. -/
def Dl (l : Leaf) (d : Fin 3) : Finset Leaf := univ.filter fun x => agree d l x ∧ ¬ agree (d + 1) l x
/-- Sibling leaves at the levels `Q`. -/
def DQ (l : Leaf) (Q : Finset (Fin 3)) : Finset Leaf := univ.filter fun x => ∃ d ∈ Q, x ∈ Dl l d
def nQ (Q : Finset (Fin 3)) : ℕ := ∑ d ∈ Q, 2 ^ (2 - d.val)
theorem card_DQ : ∀ l Q, (DQ l Q).card = nQ Q := by decide +kernel
theorem not_mem_DQ : ∀ l Q, l ∉ DQ l Q := by decide +kernel

/-- Foreign signatures: no level of `S` has all its sibling leaves visited. -/
def FS (S : Finset (Fin 3)) (b : ℕ) (Y : ℤ) : ℤ :=
  ∑ Q ∈ S.powerset, (-1) ^ Q.card * ∑ j ∈ range (nQ Q + 1), (nQ Q).choose j * ((-1) ^ j * (Y + 7 - j) ^ b)

/-- Own signatures at other leaves that stay below the grid point. -/
def pbn (a b c : ℕ) : ℕ :=
  (if 8 < a then 4 * Tc 9 9 7 else 0) + (if 8 < b then 2 * Tc a 9 7 else 0) + (if 6 < c then Tc a b 7 else 0)

/-- Levels that are not completely covered. -/
def fl (a b c : ℕ) : Finset (Fin 3) := univ.filter fun j => ![a, b, c] j ≤ cp j

/-- Upper difference in all coordinates. -/
def nu (g : ℕ → ℕ → ℕ → ℤ) (a b c : ℕ) : ℤ :=
  (g a b c + g a (b + 1) (c + 1) + g (a + 1) b (c + 1) + g (a + 1) (b + 1) c) -
    (g (a + 1) b c + g a (b + 1) c + g a b (c + 1) + g (a + 1) (b + 1) (c + 1))

section
attribute [local instance 10] Classical.propDecidable

/-- Indicator. -/
noncomputable def ind (p : Prop) : ℤ := @ite _ p (Classical.propDecidable p) 1 0
theorem ind_t {p : Prop} (h : p) : ind p = 1 := if_pos h
theorem ind_f {p : Prop} (h : ¬ p) : ind p = 0 := if_neg h
theorem ind_iff {p q : Prop} (h : p ↔ q) : ind p = ind q := by rw [propext h]
theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]
theorem ind_all {α : Type} (S : Finset α) (p : α → Prop) : ind (∀ d ∈ S, p d) = ∏ d ∈ S, ind (p d) := by
  by_cases h : ∀ d ∈ S, p d
  · rw [ind_t h, prod_eq_one fun d hd => ind_t (h d hd)]
  · rw [ind_f h]
    push Not at h
    obtain ⟨d, hd, h⟩ := h
    exact (prod_eq_zero hd (ind_f h)).symm

/-- Inclusion and exclusion. -/
theorem ie {α : Type} (S : Finset α) (p : α → Prop) :
    ind (∀ d ∈ S, ¬ p d) = ∑ Q ∈ S.powerset, (-1) ^ Q.card * ind (∀ d ∈ Q, p d) := by
  have h : ∀ d, ind (¬ p d) = 1 + (-1) * ind (p d) := fun d => by by_cases hp : p d <;> simp [ind, hp]
  rw [ind_all]
  simp_rw [h]
  rw [prod_one_add]
  refine sum_congr rfl fun Q _ => ?_
  rw [prod_mul_distrib, prod_const, ind_all]

theorem sum_fn {F A : Type} [Fintype F] [DecidableEq F] [Fintype A] (f : A → ℤ) :
    ∑ r : F → A, ∏ i, f (r i) = (∑ x, f x) ^ Fintype.card F := by
  have := prod_univ_sum (fun _ : F => (univ : Finset A)) fun _ x => f x
  rw [Fintype.piFinset_univ, prod_const, card_univ] at this
  exact this.symm

theorem pow_hits {F : Type} [Fintype F] (r : F → Leaf) (l : Leaf) (Y : ℤ) :
    Y ^ (univ.filter fun i => r i = l).card = ∏ i, if r i = l then Y else 1 := by
  rw [prod_ite, prod_const, prod_const_one, mul_one]

theorem foreign {F : Type} [Fintype F] [DecidableEq F] (l : Leaf) (S : Finset (Fin 3)) (Y : ℤ) :
    ∑ r : F → Leaf, ind (∀ d ∈ S, ¬ ∀ x ∈ Dl l d, ∃ i, r i = x) * Y ^ (univ.filter fun i => r i = l).card =
      FS S (Fintype.card F) Y := by
  have h1 : ∀ r : F → Leaf, ind (∀ d ∈ S, ¬ ∀ x ∈ Dl l d, ∃ i, r i = x) =
      ∑ Q ∈ S.powerset, (-1) ^ Q.card * ∑ A ∈ (DQ l Q).powerset, (-1) ^ A.card * ∏ i, ind (r i ∉ A) := fun r => by
    rw [ie]
    refine sum_congr rfl fun Q _ => ?_
    congr 1
    have e : (∀ d ∈ Q, ∀ x ∈ Dl l d, ∃ i, r i = x) ↔ ∀ x ∈ DQ l Q, ¬ ∀ i, r i ≠ x := by
      simp only [DQ, mem_filter, mem_univ, true_and]
      constructor
      · rintro h x ⟨d, hd, hx⟩ h'
        obtain ⟨i, hi⟩ := h d hd x hx
        exact h' i hi
      · intro h d hd x hx
        by_contra h'
        exact h x ⟨d, hd, hx⟩ fun i hi => h' ⟨i, hi⟩
    rw [ind_iff e, ie]
    refine sum_congr rfl fun A _ => ?_
    rw [← ind_all]
    congr 1
    exact ind_iff ⟨fun h i _ hi => h _ hi i rfl, fun h x hx i hi => h i (mem_univ i) (hi ▸ hx)⟩
  have h2 : ∀ A : Finset Leaf, l ∉ A → ∑ r : F → Leaf, (∏ i, ind (r i ∉ A)) *
      Y ^ (univ.filter fun i => r i = l).card = (Y + 7 - A.card) ^ Fintype.card F := fun A hA => by
    simp_rw [pow_hits, ← prod_mul_distrib]
    rw [sum_fn fun x => ind (x ∉ A) * if x = l then Y else 1]
    congr 1
    have e : ∀ x : Leaf, ind (x ∉ A) * (if x = l then Y else 1) = (if x = l then Y - 1 else 0) + (1 - if x ∈ A then 1 else 0) :=
      fun x => by
        by_cases hx : x = l
        · subst hx; simp [ind, hA]
        · by_cases hx' : x ∈ A <;> simp [ind, hx, hx']
    simp_rw [e]
    rw [sum_add_distrib, sum_sub_distrib, sum_ite_eq' univ l, if_pos (mem_univ l), ← sum_filter, filter_mem_eq_inter,
      univ_inter]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
  simp_rw [h1, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun Q _ => ?_
  simp_rw [mul_assoc, ← mul_sum, sum_mul]
  congr 1
  rw [sum_comm, ← card_DQ l Q]
  have := sum_powerset_apply_card (fun j => (-1 : ℤ) ^ j * (Y + 7 - j) ^ Fintype.card F) (x := DQ l Q)
  simp only [nsmul_eq_mul] at this
  rw [← this]
  refine sum_congr rfl fun A hA => ?_
  simp_rw [mul_assoc]
  rw [← mul_sum, h2 A fun h => not_mem_DQ l Q (mem_powerset.mp hA h)]

/-! ### Thresholds -/

variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- Threshold of level `j`: words with a smaller digit are covered there. -/
noncomputable def tau (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) (j : Fin 3) : ℕ :=
  if (∃ i : M, agree j l (r i) ∧ ¬ agree (j + 1) l (r i)) ∨ ∀ x : Leaf, agree j l x → ¬ agree (j + 1) l x → ∃ i, r i = x then
    cp j + 1 else univ.sup fun i : M => if agree (j + 1) l (r i) then dig (v i) j + 1 else 0

theorem tau_cap (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) (j : Fin 3) : tau M l r v j ≤ cp j + 1 := by
  unfold tau
  split_ifs
  · exact le_rfl
  · refine Finset.sup_le fun i _ => ?_
    split_ifs
    · exact Nat.succ_le_succ (dig_le _ _)
    · exact Nat.zero_le _

theorem cov_tau (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) (w : Wd) (h : M.Nonempty ∨ ∃ i, r i = l) :
    covZ M l r v w ↔ ∀ j, dig w j < tau M l r v j := by
  unfold covZ
  rw [and_iff_left h]
  refine forall_congr' fun j => ?_
  unfold tau
  split_ifs with hf
  · refine iff_of_true ?_ (Nat.lt_succ_of_le (dig_le _ _))
    rcases hf with ⟨i, h1, h2⟩ | hf
    · exact Or.inl ⟨i, h1, Or.inl h2⟩
    · exact Or.inr hf
  · rw [Finset.lt_sup_iff]
    push Not at hf
    constructor
    · rintro (⟨i, h1, h2⟩ | h1)
      · have h3 := hf.1 i h1
        refine ⟨i, mem_univ i, ?_⟩
        rw [if_pos h3]
        exact Nat.lt_succ_of_le (h2.resolve_left fun h => h h3)
      · obtain ⟨x, a, b, c⟩ := hf.2
        obtain ⟨i, hi⟩ := h1 x a b
        exact absurd hi (c i)
    · rintro ⟨i, -, h1⟩
      split_ifs at h1 with h2
      · exact Or.inl ⟨i, agree_succ j.isLt h2, Or.inr (Nat.le_of_lt_succ h1)⟩
      · exact absurd h1 (Nat.not_lt_zero _)

/-- One own signature (leaf `x`, word `w`) stays below the grid point. -/
def okS (t : Fin 3 → ℕ) (l x : Leaf) (w : Wd) : Prop :=
  ∀ j : Fin 3, (t j ≤ cp j → ¬ (agree j l x ∧ ¬ agree (j + 1) l x)) ∧ (agree (j + 1) l x → dig w j < t j)

theorem tau_le (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) (t : Fin 3 → ℕ) (ht : ∀ j, t j ≤ cp j + 1) :
    (∀ j, tau M l r v j ≤ t j) ↔ (∀ i ∈ (univ : Finset M), okS t l (r i) (v i)) ∧
      ∀ j ∈ (univ.filter fun j => t j ≤ cp j), ¬ ∀ x ∈ Dl l j, ∃ i : {i : Z // i ∉ M}, r i = x := by
  have key : ∀ j, tau M l r v j ≤ t j ↔ (∀ i : M, (t j ≤ cp j → ¬ (agree j l (r i) ∧ ¬ agree (j + 1) l (r i))) ∧
      (agree (j + 1) l (r i) → dig (v i) j < t j)) ∧ (t j ≤ cp j → ¬ ∀ x ∈ Dl l j, ∃ i : {i : Z // i ∉ M}, r i = x) := by
    intro j
    by_cases hj : t j ≤ cp j
    · simp only [hj, true_imp_iff]
      unfold tau
      split_ifs with hf
      · refine iff_of_false (by omega) ?_
        rintro ⟨h1, h2⟩
        rcases hf with ⟨i, hi⟩ | hf
        · exact (h1 i).1 hi
        · refine h2 fun x hx => ?_
          simp only [Dl, mem_filter, mem_univ, true_and] at hx
          obtain ⟨i, hi⟩ := hf x hx.1 hx.2
          exact ⟨⟨i, fun hM => (h1 ⟨i, hM⟩).1 (by rw [hi]; exact hx)⟩, hi⟩
      · rw [Finset.sup_le_iff]
        constructor
        · intro h
          refine ⟨fun i => ⟨fun hi => hf (Or.inl ⟨i, hi⟩), fun hi => ?_⟩, fun h' => hf (Or.inr fun x a b => ?_)⟩
          · have := h i (mem_univ i); rw [if_pos hi] at this; exact this
          · obtain ⟨i, hi⟩ := h' x (by simp only [Dl, mem_filter, mem_univ, true_and]; exact ⟨a, b⟩)
            exact ⟨i, hi⟩
        · rintro ⟨h, -⟩ i -
          split_ifs with hi
          · exact (h i).2 hi
          · exact Nat.zero_le _
    · have e : t j = cp j + 1 := le_antisymm (ht j) (by omega)
      refine iff_of_true (by rw [e]; exact tau_cap M l r v j) ⟨fun i => ⟨fun h => absurd h hj, fun _ => ?_⟩, fun h => absurd h hj⟩
      rw [e]; exact Nat.lt_succ_of_le (dig_le _ _)
  simp only [key, forall_and, mem_univ, true_imp_iff, mem_filter, true_and, okS]
  constructor
  · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨fun i j => a j i, fun i j => b j i⟩, c⟩
  · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨fun i j => a j i, fun i j => b j i⟩, c⟩

end
end P512S
