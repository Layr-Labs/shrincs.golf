import ShrincsGolfCandidate.S2795.MeanAlg
set_option debug.skipKernelTC true

/-!
# The law of one round (`MeanLaw.lean`)

The target leaf can be taken to be 0 (`stp_zero`). Inclusion and exclusion over the uncovered levels `J`, the levels `P` among them that the
group opens, and the unopened leaves `Y` writes the indicator of coverage as a signed sum of products over the signatures (`ind_cov`).
`law` is the resulting generating function; `kP` is its factor for owner and group.
-/

namespace ShrincsGolfCandidate.S2795.Mean

open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

/-! ### The target leaf is 0 -/

theorem xor_zero_iff {a b : ℕ} : a ^^^ b = 0 ↔ a = b :=
  ⟨fun h => by have := congrArg (· ^^^ b) h; simpa [Nat.xor_assoc] using this, fun h => by rw [h, Nat.xor_self]⟩

theorem agr_xor (L j l x : ℕ) : agr L j l x ↔ agr L j 0 (x ^^^ l) := by
  unfold agr
  rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_xor_distrib, Nat.zero_shiftRight, eq_comm (a := 0), xor_zero_iff, eq_comm]

theorem ml_pow (r : ℕ) : ∃ m, ml r = 2 ^ m := by
  unfold ml; split_ifs
  exacts [⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

theorem nt_xor (r : ℕ) (κ : Fin 4) (l x : ℕ) : nt r κ l x = nt r κ 0 (x ^^^ l) := by
  obtain ⟨m, hm⟩ := ml_pow (r + 1)
  have h : x % 2 ^ m = l % 2 ^ m ↔ (x ^^^ l) % 2 ^ m = 0 % 2 ^ m := by
    rw [Nat.xor_mod_two_pow, Nat.zero_mod, xor_zero_iff]
  unfold nt
  rw [hm]
  simp only [h, xor_zero_iff]

/-- Move all leaves by `l`. -/
def mv (r : ℕ) (l : Fin (2 ^ roundL r)) : (I → Fin (2 ^ roundL r) × Fin (roundN r)) ≃ (I → Fin (2 ^ roundL r) × Fin (roundN r)) where
  toFun ρ i := (⟨(ρ i).1 ^^^ l, Nat.xor_lt_two_pow (ρ i).1.isLt l.isLt⟩, (ρ i).2)
  invFun ρ i := (⟨(ρ i).1 ^^^ l, Nat.xor_lt_two_pow (ρ i).1.isLt l.isLt⟩, (ρ i).2)
  left_inv ρ := by funext i; ext <;> simp [Nat.xor_assoc]
  right_inv ρ := by funext i; ext <;> simp [Nat.xor_assoc]

omit [Fintype I] [DecidableEq I] in
theorem Cov_mv (r : Fin 15) (κ : I → Fin 4) (l : Fin (2 ^ roundL r)) (w : Fin (roundN r)) (ρ : I → Fin (2 ^ roundL r) × Fin (roundN r)) :
    Cov r κ ((l, w), ρ) ↔ Cov r κ ((0, w), mv r l ρ) := by
  have m1 : ∀ (j : ℕ) (x v : ℕ), mt r j l w x v ↔ mt r j 0 w (x ^^^ l) v := fun j x v => by
    unfold mt; rw [agr_xor _ j l x, agr_xor _ (j + 1) l x]
  have m2 : r.val = 14 → ∀ (j : ℕ) (x v : ℕ), mtL r j l w x v ↔ mtL r j 0 w (x ^^^ l) v := fun _ j x v => by
    unfold mtL; rw [m1, agr_xor 2 1 l x]
  unfold Cov CovM CovL
  refine and_congr (forall_congr' fun hr => and_congr (forall₂_congr fun j hj => or_congr ?_ ?_) (or_congr Iff.rfl ?_))
    (forall_congr' fun hr => forall₂_congr fun j hj => exists_congr fun i => and_congr Iff.rfl (m2 hr j _ _))
  · exact exists_congr fun i => and_congr Iff.rfl (m1 j _ _)
  · constructor
    · intro h y hy h1 h2
      obtain ⟨i, hi, e⟩ := h (y ^^^ l) (Nat.xor_lt_two_pow hy l.isLt) ((agr_xor _ _ _ _).mpr (by rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]))
        fun h' => h2 (by have := (agr_xor _ _ _ _).mp h'; rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this)
      exact ⟨i, hi, by change (ρ i).1.val ^^^ l.val = y; change (ρ i).1.val = _ at e; rw [e, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]⟩
    · intro h y hy h1 h2
      obtain ⟨i, hi, e⟩ := h (y ^^^ l) (Nat.xor_lt_two_pow hy l.isLt) ((agr_xor _ _ _ _).mp h1) fun h' => h2 ((agr_xor _ _ _ _).mpr h')
      exact ⟨i, hi, by have := congrArg (· ^^^ l.val) e; simpa [mv, Nat.xor_assoc] using this⟩
  · refine exists_congr fun i => and_congr Iff.rfl ?_
    change (ρ i).1.val = l.val ↔ (ρ i).1.val ^^^ l.val = 0
    rw [xor_zero_iff]

section
attribute [local instance 10] Classical.propDecidable

theorem stp_zero (r : Fin 15) (F : (I → Fin 4) → ℚ) (κ : I → Fin 4) : Stp (Cov r) (Nx r) F κ =
    umean (Fin (roundN r)) fun w => umean (I → Fin (2 ^ roundL r) × Fin (roundN r)) fun ρ =>
      if Cov r κ ((0, w), ρ) then F (fun i => nt r (κ i) 0 (ρ i).1) else 0 := by
  unfold Stp
  rw [umean_prod, umean_prod, ← umean_const (Fin (2 ^ roundL r)) (umean (Fin (roundN r)) _)]
  refine umean_congr fun l => umean_congr fun w => ?_
  rw [← umean_equiv (mv r l) fun ρ => if Cov r κ ((0, w), ρ) then F (fun i => nt r (κ i) 0 (ρ i).1) else 0]
  refine umean_congr fun ρ => ?_
  have e : Nx r κ ((l, w), ρ) = fun i => nt r (κ i) 0 (mv r l ρ i).1 := funext fun i => nt_xor r (κ i) l _
  rw [e]
  simp only [Cov_mv r κ l w ρ]

/-! ### Inclusion and exclusion -/

variable {S : Type} [CommRing S]

noncomputable def ind (S : Type) [CommRing S] (p : Prop) : S := if p then 1 else 0
theorem ind_t {p : Prop} (h : p) : ind S p = 1 := if_pos h
theorem ind_f {p : Prop} (h : ¬ p) : ind S p = 0 := if_neg h
theorem ind_iff {p q : Prop} (h : p ↔ q) : ind S p = ind S q := by rw [propext h]
theorem ind_all {α : Type} (J : Finset α) (p : α → Prop) : ind S (∀ d ∈ J, p d) = ∏ d ∈ J, ind S (p d) := by
  by_cases h : ∀ d ∈ J, p d
  · rw [ind_t h, prod_eq_one fun d hd => ind_t (h d hd)]
  · rw [ind_f h]
    push Not at h
    obtain ⟨d, hd, h⟩ := h
    exact (prod_eq_zero hd (ind_f h)).symm
theorem ind_not (p : Prop) : ind S (¬ p) = 1 - ind S p := by by_cases hp : p <;> simp [ind, hp]

/-- Leaves below the sibling node at level `j` of leaf 0. -/
def Dv (L j : ℕ) : Finset ℕ := (range (2 ^ L)).filter fun y => agr L j 0 y ∧ ¬ agr L (j + 1) 0 y
/-- No level of `J` is helped by a signature of the same owner at leaf `x` with word `v`. -/
def nm (r : ℕ) (J : Finset ℕ) (w x v : ℕ) : Prop := ∀ j ∈ J, ¬ mt r j 0 w x v

/-- Factor of one signature. -/
noncomputable def ph (S : Type) [CommRing S] (r : ℕ) (w : ℕ) (J Y : Finset ℕ) (c : Fin 4) (x v : ℕ) : S :=
  ![ind S (nm r J w x v), ind S (x ∉ Y), 1, 1] c

def sgn (S : Type) [CommRing S] (J P Y : Finset ℕ) : S := (-1) ^ (J \ P).card * (-1) ^ Y.card

/-- `∑` over uncovered levels `J`, opened levels `P ⊆ J`, unopened leaves `Y`. -/
noncomputable def trip (L : ℕ) (f : Finset ℕ → Finset ℕ → Finset ℕ → S) : S :=
  ∑ J ∈ (range L).powerset, ∑ P ∈ J.powerset, ∑ Y ∈ (P.biUnion (Dv L)).powerset, f J P Y

omit [DecidableEq I] in
theorem ind_cov {r : ℕ} (κ : I → Fin 4) (w : Fin (roundN r)) (ρ : I → Fin (2 ^ roundL r) × Fin (roundN r)) :
    ind S (∀ j < roundL r, (∃ i, κ i = 0 ∧ mt r j 0 w (ρ i).1 (ρ i).2) ∨
      ∀ y < 2 ^ roundL r, agr (roundL r) j 0 y → ¬ agr (roundL r) (j + 1) 0 y → ∃ i, κ i ≤ 1 ∧ (ρ i).1.val = y) =
    trip (roundL r) fun J P Y => sgn S J P Y * ∏ i, ph S r w J Y (κ i) (ρ i).1 (ρ i).2 := by
  have h1 : (∀ j < roundL r, (∃ i, κ i = 0 ∧ mt r j 0 w (ρ i).1 (ρ i).2) ∨
      ∀ y < 2 ^ roundL r, agr (roundL r) j 0 y → ¬ agr (roundL r) (j + 1) 0 y → ∃ i, κ i ≤ 1 ∧ (ρ i).1.val = y) ↔
      ∀ j ∈ range (roundL r), (∃ i, κ i = 0 ∧ mt r j 0 w (ρ i).1 (ρ i).2) ∨ ∀ y ∈ Dv (roundL r) j, ∃ i, κ i = 1 ∧ (ρ i).1.val = y := by
    simp only [mem_range, Dv, mem_filter]
    refine forall₂_congr fun j _ => ?_
    by_cases ho : ∃ i, κ i = 0 ∧ mt r j 0 w (ρ i).1 (ρ i).2
    · simp only [ho, true_or]
    · simp only [ho, false_or]
      constructor
      · rintro h y ⟨hy, a, b⟩
        obtain ⟨i, hi, e⟩ := h y hy a b
        refine ⟨i, ?_, e⟩
        by_contra h'
        have h0 : κ i = 0 := by revert hi h'; generalize κ i = c; revert c; decide
        exact ho ⟨i, h0, by rw [e]; exact ⟨a, .inl b⟩⟩
      · intro h y hy a b
        obtain ⟨i, hi, e⟩ := h y ⟨hy, a, b⟩
        exact ⟨i, hi.le, e⟩
  rw [ind_iff h1, ind_all]
  have h2 : ∀ j, ind S ((∃ i, κ i = 0 ∧ mt r j 0 w (ρ i).1 (ρ i).2) ∨ ∀ y ∈ Dv (roundL r) j, ∃ i, κ i = 1 ∧ (ρ i).1.val = y) =
      1 + ind S (¬ ∃ i, κ i = 0 ∧ mt r j 0 w (ρ i).1 (ρ i).2) * (ind S (∀ y ∈ Dv (roundL r) j, ∃ i, κ i = 1 ∧ (ρ i).1.val = y) + -1) := fun j => by
    by_cases a : ∃ i, κ i = 0 ∧ mt r j 0 w (ρ i).1 (ρ i).2
    · rw [ind_t (Or.inl a), ind_f (not_not.mpr a)]; ring
    · rw [ind_iff (or_iff_right a), ind_t a]; ring
  simp_rw [h2]
  rw [prod_one_add, trip]
  refine sum_congr rfl fun J _ => ?_
  rw [prod_mul_distrib, prod_add, mul_sum]
  refine sum_congr rfl fun P _ => ?_
  have h3 : ∏ j ∈ P, ind S (∀ y ∈ Dv (roundL r) j, ∃ i, κ i = 1 ∧ (ρ i).1.val = y) =
      ∑ Y ∈ (P.biUnion (Dv (roundL r))).powerset, (-1) ^ Y.card * ∏ i, ind S (κ i = 1 → (ρ i).1.val ∉ Y) := by
    rw [← ind_all, ind_iff (q := ∀ y ∈ P.biUnion (Dv (roundL r)), ¬ ∀ i, ¬ (κ i = 1 ∧ (ρ i).1.val = y)) (by
      simp only [mem_biUnion, not_forall, not_not]
      exact ⟨fun h y ⟨j, hj, hy⟩ => h j hj y hy, fun h j hj y hy => h y ⟨j, hj, hy⟩⟩), ind_all]
    simp_rw [ind_not, sub_eq_add_neg, neg_eq_neg_one_mul (ind S _)]
    rw [prod_one_add]
    refine sum_congr rfl fun Y _ => ?_
    rw [prod_mul_distrib, prod_const, ← ind_all]
    congr 1
    have e := ind_all (S := S) univ fun i => κ i = 1 → (ρ i).1.val ∉ Y
    rw [← e]
    exact ind_iff ⟨fun h i _ hi hy => h _ hy i ⟨hi, rfl⟩, fun h y hy i hi => h i (mem_univ i) hi.1 (hi.2 ▸ hy)⟩
  have h4 : ∏ j ∈ J, ind S (¬ ∃ i, κ i = 0 ∧ mt r j 0 w (ρ i).1 (ρ i).2) = ∏ i, ind S (κ i = 0 → nm r J w (ρ i).1 (ρ i).2) := by
    have e := ind_all (S := S) univ fun i => κ i = 0 → nm r J w (ρ i).1 (ρ i).2
    rw [← e, ← ind_all]
    exact ind_iff ⟨fun h i _ hi j hj hm => h j hj ⟨i, hi, hm⟩, fun h j hj ⟨i, hi, hm⟩ => h i (mem_univ i) hi j hj hm⟩
  rw [h3, h4, prod_const, sum_mul, mul_sum]
  refine sum_congr rfl fun Y _ => ?_
  have h5 : ∏ i, ph S r w J Y (κ i) (ρ i).1 (ρ i).2 =
      (∏ i, ind S (κ i = 0 → nm r J w (ρ i).1 (ρ i).2)) * ∏ i, ind S (κ i = 1 → (ρ i).1.val ∉ Y) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    unfold ph
    generalize κ i = c
    fin_cases c <;> simp [ind]
  rw [h5, sgn]; ring
end
end ShrincsGolfCandidate.S2795.Mean
