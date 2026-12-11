import Mathlib.Tactic
import Mathlib.Data.List.GetD
/-! # Counting, polynomials, levels (`PairEA.lean`) -/
/-!
# Counting lemma for obligations

`a` own signatures draw a leaf and a word, `b` others only a leaf. An obligation `j` is met by an own signature (`h`), or if all leaves of `D j` are
drawn. The number of outcomes that meet all obligations is a signed sum over the sets of obligations that nobody meets.
-/
namespace P512G
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
open Finset
section
attribute [local instance 10] Classical.propDecidable

/-- Indicator. -/
noncomputable def ind (p : Prop) : ℤ := @ite _ p (Classical.propDecidable p) 1 0
theorem ind_t {p : Prop} (h : p) : ind p = 1 := if_pos h
theorem ind_f {p : Prop} (h : ¬ p) : ind p = 0 := if_neg h
theorem ind_iff {p q : Prop} (h : p ↔ q) : ind p = ind q := by rw [propext h]
theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]
theorem ind_not (p : Prop) : ind (¬ p) = 1 - ind p := by by_cases hp : p <;> simp [ind, hp]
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
theorem sum_prod {F A : Type} [Fintype F] [DecidableEq F] [Fintype A] (f : F → A → ℤ) :
    ∑ r : F → A, ∏ i, f i (r i) = ∏ i, ∑ x, f i x := by
  have := prod_univ_sum (fun _ : F => (univ : Finset A)) fun i x => f i x
  rw [Fintype.piFinset_univ] at this
  exact this.symm

variable {X V J Z : Type} [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq J] [Fintype Z] [DecidableEq Z]

/-- The other signatures leave every `D j`, `j ∈ U`, incomplete. -/
noncomputable def FG (D : J → Finset X) (w : X → ℤ) (U : Finset J) (b : ℕ) : ℤ :=
  ∑ r : Fin b → X, ind (∀ j ∈ U, ¬ ∀ x ∈ D j, ∃ i, r i = x) * ∏ i, w (r i)
/-- Words of an own signature at leaf `x` that meet no obligation in `U`. -/
noncomputable def nn (h : J → X → V → Prop) (U : Finset J) (x : X) : ℤ := ∑ v, ind (∀ j ∈ U, ¬ h j x v)

theorem FG_card {F : Type} [Fintype F] [DecidableEq F] (D : J → Finset X) (w : X → ℤ) (U : Finset J) :
    ∑ r : F → X, ind (∀ j ∈ U, ¬ ∀ x ∈ D j, ∃ i, r i = x) * ∏ i, w (r i) = FG D w U (Fintype.card F) := by
  unfold FG
  have e := Fintype.equivFin F
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl X)) _ _ fun r => ?_
  congr 1
  · refine ind_iff (forall₂_congr fun j _ => not_congr (forall₂_congr fun x _ => ?_))
    exact ⟨fun ⟨i, hi⟩ => ⟨e i, by simpa using hi⟩, fun ⟨i, hi⟩ => ⟨e.symm i, by simpa using hi⟩⟩
  · exact Fintype.prod_equiv e _ _ fun i => by simp

/-- **Counting lemma for fixed leaves.** -/
theorem fixL (M : Finset Z) (J0 : Finset J) (h : J → X → V → Prop) (D : J → Finset X) (r : Z → X) :
    ∑ v : M → V, ind (∀ j ∈ J0, (∃ i : M, h j (r i) (v i)) ∨ ∀ x ∈ D j, ∃ i, r i = x) =
      ∑ U ∈ J0.powerset, (-1) ^ U.card * (ind (∀ j ∈ U, ¬ ∀ x ∈ D j, ∃ i, r i = x) * ∏ i : M, nn h U (r i)) := by
  have e : ∀ v : M → V, ind (∀ j ∈ J0, (∃ i : M, h j (r i) (v i)) ∨ ∀ x ∈ D j, ∃ i, r i = x) = ∑ U ∈ J0.powerset, (-1) ^ U.card *
      (ind (∀ j ∈ U, ¬ ∀ x ∈ D j, ∃ i, r i = x) * ∏ i : M, ind (∀ j ∈ U, ¬ h j (r i) (v i))) := fun v => by
    rw [ind_iff (show _ ↔ ∀ j ∈ J0, ¬ ¬ ((∃ i : M, h j (r i) (v i)) ∨ ∀ x ∈ D j, ∃ i, r i = x) by simp only [not_not]), ie]
    refine sum_congr rfl fun U _ => ?_
    congr 1
    have a := ind_all (univ : Finset M) fun i => ∀ j ∈ U, ¬ h j (r i) (v i)
    rw [← a, ← ind_and]
    refine ind_iff ⟨fun H => ⟨fun j hj => (not_or.mp (H j hj)).2, fun i _ j hj hi => (not_or.mp (H j hj)).1 ⟨i, hi⟩⟩, fun H j hj => ?_⟩
    rintro (⟨i, hi⟩ | h')
    · exact H.2 i (mem_univ i) j hj hi
    · exact H.1 j hj h'
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun U _ => ?_
  rw [← mul_sum, ← mul_sum]
  congr 2
  exact sum_prod fun (i : M) v => ind (∀ j ∈ U, ¬ h j (r i) v)

theorem prod_spl (M : Finset Z) (f : Z → ℤ) : ∏ i, f i = (∏ i : M, f i) * ∏ i : {i // i ∉ M}, f i := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ M) f]
  congr! 1
  congr 1; congr 1; exact Subsingleton.elim _ _

/-- A sum over the leaves of all signatures, if the own ones cannot complete a set `D j`, `j ∈ U`. -/
theorem own_split (M : Finset Z) (D : J → Finset X) (U : Finset J) (w : X → ℤ) (g : X → ℤ) (hg : ∀ j ∈ U, ∀ x ∈ D j, g x = 0) :
    ∑ r : Z → X, ind (∀ j ∈ U, ¬ ∀ x ∈ D j, ∃ i, r i = x) * (∏ i : M, g (r i)) * ∏ i, w (r i) =
      (∑ x, g x * w x) ^ M.card * FG D w U (Fintype.card Z - M.card) := by
  have e : ∀ r : Z → X, ind (∀ j ∈ U, ¬ ∀ x ∈ D j, ∃ i, r i = x) * (∏ i : M, g (r i)) * ∏ i, w (r i) =
      (∏ i : M, g (r i) * w (r i)) * (ind (∀ j ∈ U, ¬ ∀ x ∈ D j, ∃ i : {i // i ∉ M}, r i = x) * ∏ i : {i // i ∉ M}, w (r i)) := fun r => by
    rw [prod_spl M fun i => w (r i), prod_mul_distrib]
    by_cases h0 : ∏ i : M, g (r i) = 0
    · rw [h0]; ring
    · have : (∀ j ∈ U, ¬ ∀ x ∈ D j, ∃ i, r i = x) ↔ ∀ j ∈ U, ¬ ∀ x ∈ D j, ∃ i : {i // i ∉ M}, r i = x := by
        refine forall₂_congr fun j hj => not_congr (forall₂_congr fun x hx => ⟨fun ⟨i, hi⟩ => ⟨⟨i, fun hM => h0 ?_⟩, hi⟩, fun ⟨i, hi⟩ => ⟨i, hi⟩⟩)
        exact prod_eq_zero (mem_univ (⟨i, hM⟩ : M)) (hg j hj _ (by rw [hi]; exact hx))
      rw [ind_iff this]; ring
  simp_rw [e]
  have e2 := Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (fun i => i ∈ M) fun _ : Z => X)
    (fun r => (∏ i : M, g (r i) * w (r i)) * (ind (∀ j ∈ U, ¬ ∀ x ∈ D j, ∃ i : {i // i ∉ M}, r i = x) * ∏ i : {i // i ∉ M}, w (r i)))
    (fun q => (∏ i : M, g (q.1 i) * w (q.1 i)) * (ind (∀ j ∈ U, ¬ ∀ x ∈ D j, ∃ i : {i // i ∉ M}, q.2 i = x) * ∏ i : {i // i ∉ M}, w (q.2 i))) fun r => rfl
  rw [e2, Fintype.sum_prod_type]
  simp_rw [← mul_sum]
  rw [← sum_mul, FG_card, Fintype.card_subtype_compl, Fintype.card_coe]
  congr 1
  have := sum_prod fun (_ : M) x => g x * w x
  rw [prod_const, card_univ, Fintype.card_coe] at this
  exact this

theorem nn_zero {h : J → X → V → Prop} {D : J → Finset X} (hD : ∀ j, ∀ x ∈ D j, ∀ v, h j x v) {U : Finset J} {j : J} (hj : j ∈ U) {x : X} (hx : x ∈ D j) :
    nn h U x = 0 := sum_eq_zero fun v _ => ind_f fun H => H j hj (hD j x hx v)

/-- **Counting lemma.** -/
theorem cntO (M : Finset Z) (J0 : Finset J) (h : J → X → V → Prop) (D : J → Finset X) (hD : ∀ j, ∀ x ∈ D j, ∀ v, h j x v) (w : X → ℤ) :
    ∑ r : Z → X, (∑ v : M → V, ind (∀ j ∈ J0, (∃ i : M, h j (r i) (v i)) ∨ ∀ x ∈ D j, ∃ i, r i = x)) * ∏ i, w (r i) =
      ∑ U ∈ J0.powerset, (-1) ^ U.card * ((∑ x, nn h U x * w x) ^ M.card * FG D w U (Fintype.card Z - M.card)) := by
  simp_rw [fixL, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun U _ => ?_
  rw [← own_split M D U w (nn h U) fun j hj x hx => nn_zero hD hj hx, mul_sum]
  exact sum_congr rfl fun r _ => by ring
end
end P512G
/-!
# The other signatures as a product of polynomials

`ev b` reads a polynomial `∑ c * T ^ β` as `∑ c * β ^ b`. A product of polynomials becomes a binomial convolution (`ev_mul`).
-/
namespace P512G
set_option linter.unusedSectionVars false
open Finset Polynomial
noncomputable def ev (b : ℕ) : ℤ[X] →ₗ[ℤ] ℤ := Polynomial.lsum fun β => (LinearMap.mulRight ℤ ((β : ℤ) ^ b))
theorem ev_mono (b β : ℕ) (c : ℤ) : ev b (monomial β c) = c * (β : ℤ) ^ b := by
  simp [ev, Polynomial.lsum_apply, Polynomial.sum_monomial_index]
theorem ev_X (b β : ℕ) : ev b (X ^ β) = (β : ℤ) ^ b := by rw [X_pow_eq_monomial, ev_mono, one_mul]
theorem ev_one (b : ℕ) : ev b 1 = 0 ^ b := by have := ev_X b 0; simpa using this
theorem ev_mul (b : ℕ) (P Q : ℤ[X]) : ev b (P * Q) = ∑ k ∈ range (b + 1), (b.choose k : ℤ) * (ev k P * ev (b - k) Q) := by
  induction P using Polynomial.induction_on' with
  | add P P' h h' => rw [add_mul, map_add, h, h', ← sum_add_distrib]; exact sum_congr rfl fun k _ => by rw [map_add]; ring
  | monomial n c =>
    induction Q using Polynomial.induction_on' with
    | add P P' h h' => rw [mul_add, map_add, h, h', ← sum_add_distrib]; exact sum_congr rfl fun k _ => by rw [map_add]; ring
    | monomial m d =>
      rw [monomial_mul_monomial, ev_mono]
      push_cast
      rw [add_pow, mul_sum]
      exact sum_congr rfl fun k _ => by rw [ev_mono, ev_mono]; ring

section
attribute [local instance 10] Classical.propDecidable
variable {L J : Type} [Fintype L] [DecidableEq L] [DecidableEq J]
/-- All leaves of `S` allowed; all leaves of `S` drawn. -/
noncomputable def aP (w : L → ℕ) (S : Finset L) : ℤ[X] := ∏ x ∈ S, X ^ w x
noncomputable def uP (w : L → ℕ) (S : Finset L) : ℤ[X] := ∏ x ∈ S, (X ^ w x - 1)

theorem aP_X (w : L → ℕ) (S : Finset L) : aP w S = X ^ ∑ x ∈ S, w x := prod_pow_eq_pow_sum _ _ _
theorem aP_un (w : L → ℕ) {S T : Finset L} (h : Disjoint S T) : aP w (S ∪ T) = aP w S * aP w T := prod_union h
theorem uP_un (w : L → ℕ) {S T : Finset L} (h : Disjoint S T) : uP w (S ∪ T) = uP w S * uP w T := prod_union h

theorem miss_sum (w : L → ℕ) (B : Finset L) : ∑ A ∈ B.powerset, (-1) ^ A.card * aP w Aᶜ = uP w B * aP w Bᶜ := by
  unfold uP
  have e : ∀ x, (X ^ w x - 1 : ℤ[X]) = -1 + X ^ w x := fun x => by ring
  simp_rw [e]
  rw [prod_add, sum_mul]
  refine sum_congr rfl fun A hA => ?_
  have hA := mem_powerset.mp hA
  rw [prod_const, mul_assoc]
  congr 1
  rw [show (∏ x ∈ B \ A, X ^ w x : ℤ[X]) = aP w (B \ A) from rfl, ← aP_un w (disjoint_left.mpr fun x hx hx' => (mem_compl.mp hx') (mem_sdiff.mp hx).1)]
  congr 1
  ext x; by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ B <;> simp [h1, h2]; exact h2 (hA h1)

theorem miss_fn (w : L → ℕ) (A : Finset L) (b : ℕ) : ∑ r : Fin b → L, (∏ i, ind (r i ∉ A)) * ∏ i, (w (r i) : ℤ) = ev b (aP w Aᶜ) := by
  rw [aP_X, ev_X]
  simp_rw [← prod_mul_distrib]
  rw [sum_prod fun _ x => ind (x ∉ A) * (w x : ℤ), prod_const, card_univ, Fintype.card_fin]
  congr 1
  push_cast
  rw [← sum_filter_add_sum_filter_not univ (fun x => x ∈ Aᶜ), sum_eq_zero (s := univ.filter fun x => ¬ x ∈ Aᶜ), add_zero]
  · exact sum_congr (by ext; simp) fun x hx => by rw [ind_t (by simpa using hx), one_mul]
  · intro x hx; rw [ind_f (by simpa using hx), zero_mul]

/-- **Other signatures**: the sets `D j`, `j ∈ U`, are disjoint and stay incomplete. -/
theorem FG_pol (D : J → Finset L) (w : L → ℕ) (U : Finset J) (b : ℕ) (hU : (U : Set J).PairwiseDisjoint D) :
    FG D (fun x => (w x : ℤ)) U b = ev b ((∏ j ∈ U, (aP w (D j) - uP w (D j))) * aP w (U.biUnion D)ᶜ) := by
  have e1 : ∀ r : Fin b → L, ind (∀ j ∈ U, ¬ ∀ x ∈ D j, ∃ i, r i = x) =
      ∑ Q ∈ U.powerset, (-1) ^ Q.card * ∑ A ∈ (Q.biUnion D).powerset, (-1) ^ A.card * ∏ i, ind (r i ∉ A) := fun r => by
    rw [ie]
    refine sum_congr rfl fun Q _ => ?_
    congr 1
    have e : (∀ d ∈ Q, ∀ x ∈ D d, ∃ i, r i = x) ↔ ∀ x ∈ Q.biUnion D, ¬ ∀ i, r i ≠ x := by
      simp only [mem_biUnion]
      exact ⟨fun h x ⟨d, hd, hx⟩ h' => let ⟨i, hi⟩ := h d hd x hx; h' i hi, fun h d hd x hx => by
        by_contra h'; exact h x ⟨d, hd, hx⟩ fun i hi => h' ⟨i, hi⟩⟩
    rw [ind_iff e, ie]
    refine sum_congr rfl fun A _ => ?_
    rw [← ind_all]
    congr 1
    exact ind_iff ⟨fun h i _ hi => h _ hi i rfl, fun h x hx i hi => h i (mem_univ i) (hi ▸ hx)⟩
  have e2 : FG D (fun x => (w x : ℤ)) U b = ev b (∑ Q ∈ U.powerset, (-1) ^ Q.card * ∑ A ∈ (Q.biUnion D).powerset, (-1) ^ A.card * aP w Aᶜ) := by
    have c : ∀ (n : ℕ) (P : ℤ[X]), ev b ((-1) ^ n * P) = (-1) ^ n * ev b P := fun n P => by
      rcases neg_one_pow_eq_or ℤ[X] n with h | h <;> rcases neg_one_pow_eq_or ℤ n with h' | h' <;> rw [h, h']
      · simp
      · exfalso; have := congrArg (Polynomial.eval 0) h; simp at this; rw [this] at h'; norm_num at h'
      · exfalso; have := congrArg (Polynomial.eval 0) h; simp at this; rw [this] at h'; norm_num at h'
      · simp
    unfold FG
    simp_rw [e1, map_sum, c, map_sum, c, ← miss_fn, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun Q _ => ?_
    simp_rw [mul_assoc, ← mul_sum, sum_mul]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun A _ => ?_
    simp_rw [mul_assoc]
    rw [← mul_sum]
  rw [e2]
  congr 1
  have e : ∀ j, aP w (D j) - uP w (D j) = -uP w (D j) + aP w (D j) := fun j => by ring
  simp_rw [miss_sum, e]
  rw [prod_add, sum_mul]
  refine sum_congr rfl fun Q hQ => ?_
  have hQ := mem_powerset.mp hQ
  have p1 : ∏ j ∈ Q, uP w (D j) = uP w (Q.biUnion D) := (prod_biUnion (hU.subset (by exact_mod_cast hQ))).symm
  have p2 : ∏ j ∈ U \ Q, aP w (D j) = aP w ((U \ Q).biUnion D) := (prod_biUnion (hU.subset (by simp))).symm
  have dj : Disjoint ((U \ Q).biUnion D) (U.biUnion D)ᶜ := disjoint_left.mpr fun x hx hx' => by
    simp only [mem_biUnion, mem_sdiff, mem_compl, not_exists, not_and] at hx hx'
    obtain ⟨j, hj, h⟩ := hx; exact hx' j hj.1 h
  rw [prod_neg, p1, p2, mul_assoc, mul_assoc, ← aP_un w dj]
  congr 3
  ext x
  simp only [mem_compl, mem_union, mem_biUnion, mem_sdiff, not_exists, not_and]
  constructor
  · intro h
    by_cases h' : ∃ j ∈ U, x ∈ D j
    · obtain ⟨j, hj, hx⟩ := h'; exact Or.inl ⟨j, ⟨hj, fun hq => h j hq hx⟩, hx⟩
    · exact Or.inr fun j hj hx => h' ⟨j, hj, hx⟩
  · rintro (⟨j, ⟨hj, hn⟩, hx⟩ | h) k hk hx'
    · exact disjoint_left.mp (hU hj (hQ hk) fun e => hn (e ▸ hk)) hx hx'
    · exact h k (hQ hk) hx'
end
end P512G
/-!
# Sixteen leaves, four levels, any code

`lv l x` is the number of common levels of two leaves. `dg v k` is the digit of the word `v` at level `k`, `c k` the cap. A vector of thresholds `t` has
`t k = c k + 1` at the levels without a condition. `nv t p`: words of an own signature with `p` common levels that miss all levels with a condition.
-/
namespace P512G
set_option linter.unusedSectionVars false
open Finset Polynomial
abbrev Lf := Fin 16
def lv (l x : Lf) : ℕ := if l.val = x.val then 4 else if l.val / 2 = x.val / 2 then 3 else if l.val / 4 = x.val / 4 then 2 else if l.val / 8 = x.val / 8 then 1 else 0
/-- Leaves with `k` common levels. -/
def Dk (l : Lf) (k : ℕ) : Finset Lf := univ.filter fun x => lv l x = k
theorem mem_Dk {l : Lf} {k : ℕ} {x : Lf} : x ∈ Dk l k ↔ lv l x = k := by simp [Dk]
theorem lv_le : ∀ l x, lv l x ≤ 4 := by decide
section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] (dg : V → ℕ → ℕ) (c : ℕ → ℕ)
/-- An own signature with `p` common levels and the word `v` meets level `k` of the target word `z`. -/
def hv (z : ℕ → ℕ) (k p : ℕ) (v : V) : Prop := k ≤ p ∧ (p = k ∨ z k ≤ dg v k)
noncomputable def NN (t : ℕ → ℕ) : ℤ := ∑ v, ind (∀ k < 4, dg v k < t k)
def thr (U : Finset ℕ) (z : ℕ → ℕ) (k : ℕ) : ℕ := if k ∈ U then z k else c k + 1
def cut (t : ℕ → ℕ) (p k : ℕ) : ℕ := if k < p then t k else c k + 1
noncomputable def nv (t : ℕ → ℕ) (p : ℕ) : ℤ := if p < 4 ∧ t p ≤ c p then 0 else NN dg (cut c t p)

variable {dg c}
theorem NN_nonneg (t : ℕ → ℕ) : 0 ≤ NN dg t := sum_nonneg fun _ _ => ind_nonneg _
theorem nv_nonneg (t : ℕ → ℕ) (p : ℕ) : 0 ≤ nv dg c t p := by unfold nv; split_ifs; exacts [le_rfl, NN_nonneg _]
theorem thr_le {U : Finset ℕ} {z : ℕ → ℕ} (hz : ∀ k < 4, z k ≤ c k) {p : ℕ} (hp : p < 4) : thr c U z p ≤ c p ↔ p ∈ U := by
  unfold thr; split_ifs with h
  · exact ⟨fun _ => h, fun _ => hz p hp⟩
  · exact ⟨fun h' => absurd h' (by omega), fun h' => absurd h' h⟩

/-- Two targets: levels `A` of the first (`p` common levels), `B` of the second (`q` common levels). -/
theorem nn2 (hdg : ∀ v, ∀ k < 4, dg v k ≤ c k) (A B : Finset ℕ) (hA : A ⊆ range 4) (hB : B ⊆ range 4) (z y : ℕ → ℕ) (p q : ℕ) :
    ∑ v, ind ((∀ k ∈ A, ¬ hv dg z k p v) ∧ ∀ k ∈ B, ¬ hv dg y k q v) = if p ∈ A ∨ q ∈ B then 0 else
      NN dg fun k => min (if k ∈ A ∧ k < p then z k else c k + 1) (if k ∈ B ∧ k < q then y k else c k + 1) := by
  split_ifs with h
  · refine sum_eq_zero fun v _ => ind_f fun H => ?_
    rcases h with h | h
    · exact H.1 p h ⟨le_rfl, Or.inl rfl⟩
    · exact H.2 q h ⟨le_rfl, Or.inl rfl⟩
  · push Not at h
    refine sum_congr rfl fun v _ => ind_iff ⟨fun H k hk => ?_, fun H => ⟨fun k hk hh => ?_, fun k hk hh => ?_⟩⟩
    · have d := hdg v k hk
      refine lt_min ?_ ?_
      · split_ifs with g
        · by_contra h'; exact H.1 k g.1 ⟨g.2.le, Or.inr (by omega)⟩
        · omega
      · split_ifs with g
        · by_contra h'; exact H.2 k g.1 ⟨g.2.le, Or.inr (by omega)⟩
        · omega
    · have h1 := (lt_min_iff.mp (H k (mem_range.mp (hA hk)))).1
      have : p ≠ k := fun e => h.1 (e ▸ hk)
      have h2 := hh.1
      rw [if_pos ⟨hk, by omega⟩] at h1
      rcases hh.2 with h3 | h3 <;> omega
    · have h1 := (lt_min_iff.mp (H k (mem_range.mp (hB hk)))).2
      have : q ≠ k := fun e => h.2 (e ▸ hk)
      have h2 := hh.1
      rw [if_pos ⟨hk, by omega⟩] at h1
      rcases hh.2 with h3 | h3 <;> omega

theorem NN_congr {t t' : ℕ → ℕ} (h : ∀ k < 4, t k = t' k) : NN dg t = NN dg t' :=
  sum_congr rfl fun v _ => ind_iff (forall₂_congr fun k hk => by rw [h k hk])
theorem nv_congr {t t' : ℕ → ℕ} (h : ∀ k < 4, t k = t' k) (p : ℕ) : nv dg c t p = nv dg c t' p := by
  unfold nv
  refine if_congr (and_congr_right fun hp => by rw [h p hp]) rfl (NN_congr fun k hk => ?_)
  unfold cut; rw [h k hk]

theorem nn1 (hdg : ∀ v, ∀ k < 4, dg v k ≤ c k) (A : Finset ℕ) (hA : A ⊆ range 4) {z : ℕ → ℕ} (hz : ∀ k < 4, z k ≤ c k) (p : ℕ) :
    ∑ v, ind (∀ k ∈ A, ¬ hv dg z k p v) = nv dg c (thr c A z) p := by
  have h := nn2 hdg A ∅ hA (empty_subset _) z z p 0
  simp only [notMem_empty, false_implies, implies_true, and_true, or_false, false_and, if_false] at h
  rw [h]
  unfold nv
  have e : p ∈ A ↔ p < 4 ∧ thr c A z p ≤ c p := ⟨fun h => ⟨mem_range.mp (hA h), (thr_le hz (mem_range.mp (hA h))).mpr h⟩, fun h => (thr_le hz h.1).mp h.2⟩
  rw [if_congr e rfl rfl]
  refine if_congr Iff.rfl rfl (NN_congr fun k hk => ?_)
  have := hz k hk
  unfold cut thr
  by_cases h1 : k ∈ A <;> by_cases h2 : k < p <;> simp [h1, h2]; omega

/-- A permutation of the leaves that keeps all common levels. -/
def Aut (σ : Equiv.Perm Lf) : Prop := ∀ x y, lv (σ x) (σ y) = lv x y

variable {Z : Type}
/-- Coverage of the target word `z` at leaf `l` by the own signatures `M` and by complete sibling sets. -/
def cov (dg : V → ℕ → ℕ) (M : Finset Z) (z : ℕ → ℕ) (l : Lf) (r : Z → Lf) (v : M → V) : Prop :=
  ∀ k ∈ range 4, (∃ i : M, hv dg z k (lv l (r i)) (v i)) ∨ ∀ x ∈ Dk l k, ∃ i, r i = x
theorem cov_aut {σ : Equiv.Perm Lf} (h : Aut σ) (M : Finset Z) (z : ℕ → ℕ) (l : Lf) (r : Z → Lf) (v : M → V) :
    cov dg M z (σ l) (fun i => σ (r i)) v ↔ cov dg M z l r v := by
  unfold cov
  refine forall₂_congr fun k _ => or_congr (exists_congr fun i => by rw [h]) ?_
  simp only [mem_Dk]
  refine ⟨fun H x hx => ?_, fun H x hx => ?_⟩
  · obtain ⟨i, hi⟩ := H (σ x) (by rw [h]; exact hx); exact ⟨i, σ.injective hi⟩
  · obtain ⟨i, hi⟩ := H (σ.symm x) (by rw [← h, σ.apply_symm_apply]; exact hx)
    exact ⟨i, by rw [hi, σ.apply_symm_apply]⟩
end
end P512G
/-!
# Two target leaves of one owner

Leaves 0 and `e` part at level `d`. Levels above `d` are shared: one obligation with the larger digit of the two target words. Below, the two sides are
separate; level `d` of one side is met by any own signature on the other side.
-/
namespace P512G
set_option linter.unusedSectionVars false
open Finset Polynomial
abbrev Jb := ℕ ⊕ ℕ
def DD (e : Lf) : Jb → Finset Lf := Sum.elim (Dk 0) (Dk e)
/-- `I` cuts the leaves into disjoint sets. -/
def Part (e : Lf) (I : Finset Jb) : Prop := ∀ x, (I.filter fun j => x ∈ DD e j).card = 1
instance (e : Lf) (I : Finset Jb) : Decidable (Part e I) := inferInstanceAs (Decidable (∀ x, _))
/-- Pieces: shared levels, then each side by levels or (`true`) as a whole. -/
def Pc (d : ℕ) (L M : Bool) : Finset Jb :=
  (range d ∪ (if L then ∅ else Ioc d 4) ∪ if M then {d} else ∅).disjSum ((if M then ∅ else Ioc d 4) ∪ if L then {d} else ∅)
theorem part_ok : ∀ e : Lf, e ≠ 0 → ∀ L M, Part e (Pc (lv 0 e) L M) := by decide +kernel
theorem lv_three : ∀ e : Lf, e ≠ 0 → ∀ x, lv 0 x < lv 0 e ∧ lv e x = lv 0 x ∨ lv 0 e < lv 0 x ∧ lv e x = lv 0 e ∨ lv 0 x = lv 0 e ∧ lv 0 e < lv e x := by
  decide +kernel
theorem d_lt : ∀ e : Lf, e ≠ 0 → lv 0 e < 4 := by decide
theorem lf4 : ∀ l : Lf, Dk l 4 = {l} := by decide

section
attribute [local instance 10] Classical.propDecidable

theorem part_sum {e : Lf} {I : Finset Jb} (h : Part e I) (f : Lf → ℤ) : ∑ x, f x = ∑ j ∈ I, ∑ x ∈ DD e j, f x := by
  have : ∀ j, ∑ x ∈ DD e j, f x = ∑ x, if x ∈ DD e j then f x else 0 := fun j => by rw [sum_ite_mem, univ_inter]
  simp_rw [this]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, sum_const, h x, one_smul]
theorem part_dj {e : Lf} {I : Finset Jb} (h : Part e I) : (I : Set Jb).PairwiseDisjoint (DD e) := fun i hi j hj hij => disjoint_left.mpr fun x hx hx' => by
  obtain ⟨k, hk⟩ := card_eq_one.mp (h x)
  have h1 : i ∈ I.filter fun j => x ∈ DD e j := mem_filter.mpr ⟨hi, hx⟩
  have h2 : j ∈ I.filter fun j => x ∈ DD e j := mem_filter.mpr ⟨hj, hx'⟩
  rw [hk, mem_singleton] at h1 h2
  exact hij (h1.trans h2.symm)
theorem part_un {e : Lf} {I : Finset Jb} (h : Part e I) : I.biUnion (DD e) = univ := eq_univ_of_forall fun x => by
  obtain ⟨k, hk⟩ := card_eq_one.mp (h x)
  have : k ∈ I.filter fun j => x ∈ DD e j := by rw [hk]; exact mem_singleton_self k
  exact mem_biUnion.mpr ⟨k, mem_filter.mp this⟩

/-- Other signatures for a partition of the leaves. -/
theorem FG_part {J : Type} [DecidableEq J] {D : J → Finset Lf} {I U : Finset J} (dj : (I : Set J).PairwiseDisjoint D) (un : I.biUnion D = univ) (hU : U ⊆ I) (w : Lf → ℕ) (b : ℕ) :
    FG D (fun x => (w x : ℤ)) U b = ev b (∏ j ∈ I, if j ∈ U then aP w (D j) - uP w (D j) else aP w (D j)) := by
  rw [FG_pol D w U b (dj.subset (by exact_mod_cast hU))]
  congr 1
  have e : (U.biUnion D)ᶜ = (I \ U).biUnion D := by
    ext x
    obtain ⟨k, hk, hx⟩ := mem_biUnion.mp (un.symm ▸ mem_univ x)
    simp only [mem_compl, mem_biUnion, mem_sdiff, not_exists, not_and]
    refine ⟨fun h => ⟨k, ⟨hk, fun h' => h k h' hx⟩, hx⟩, ?_⟩
    rintro ⟨j, ⟨hj, hn⟩, hx1⟩ i hi hx2
    exact disjoint_left.mp (dj hj (hU hi) fun e => hn (e ▸ hi)) hx1 hx2
  rw [e, prod_ite, filter_mem_eq_inter, inter_eq_right.mpr hU]
  congr 1
  rw [show (I.filter fun x => x ∉ U) = I \ U by ext; simp]
  exact prod_biUnion (dj.subset (by simp))

theorem pw_union {α : Type} [DecidableEq α] {S T : Finset α} (h : Disjoint S T) (f : Finset α → ℤ) :
    ∑ A ∈ (S ∪ T).powerset, f A = ∑ A ∈ S.powerset, ∑ B ∈ T.powerset, f (A ∪ B) := by
  induction T using Finset.induction_on generalizing f with
  | empty => simp
  | insert a T ha ih =>
    have hS : a ∉ S := fun h' => disjoint_left.mp h h' (mem_insert_self a T)
    have h' : Disjoint S T := h.mono_right (subset_insert a T)
    rw [union_insert, sum_powerset_insert (by simp [hS, ha]), ih h', ih h', ← sum_add_distrib]
    refine sum_congr rfl fun A _ => ?_
    rw [sum_powerset_insert ha]
    simp only [union_insert]
theorem pw_sum {α β : Type} [DecidableEq α] [DecidableEq β] (S : Finset α) (T : Finset β) (f : Finset (α ⊕ β) → ℤ) :
    ∑ U ∈ (S.disjSum T).powerset, f U = ∑ A ∈ S.powerset, ∑ B ∈ T.powerset, f (A.disjSum B) := by
  rw [← sum_product']
  refine sum_nbij' (fun U => (U.toLeft, U.toRight)) (fun p => p.1.disjSum p.2) (fun U hU => ?_) (fun p hp => ?_) (fun U _ => ?_) (fun p _ => ?_) fun U _ => ?_
  · have hU := mem_powerset.mp hU
    refine mem_product.mpr ⟨mem_powerset.mpr fun x hx => ?_, mem_powerset.mpr fun x hx => ?_⟩
    · simpa using hU (mem_toLeft.mp hx)
    · simpa using hU (mem_toRight.mp hx)
  · obtain ⟨h1, h2⟩ := mem_product.mp hp
    exact mem_powerset.mpr (disjSum_mono (mem_powerset.mp h1) (mem_powerset.mp h2))
  · exact toLeft_disjSum_toRight
  · simp
  · beta_reduce; rw [toLeft_disjSum_toRight]

/-! ### Polynomials of the blocks -/
variable (w : Lf → ℕ) (e : Lf) (d : ℕ)
/-- Shared levels: the levels in `A` stay incomplete. -/
noncomputable def shP (A : Finset ℕ) : ℤ[X] := ∏ k ∈ range d, if k ∈ A then aP w (Dk 0 k) - uP w (Dk 0 k) else aP w (Dk 0 k)
/-- One side: the levels in `A` stay incomplete. -/
noncomputable def sdP (l : Lf) (A : Finset ℕ) : ℤ[X] := (∏ k ∈ Ioo d 4, if k ∈ A then aP w (Dk l k) - uP w (Dk l k) else aP w (Dk l k)) * aP w (Dk l 4)
/-- One side: all levels complete, target leaf not drawn. -/
noncomputable def sxP (l : Lf) : ℤ[X] := ∏ k ∈ Ioo d 4, uP w (Dk l k)
/-- One side, also incomplete as a whole. -/
noncomputable def swP (l : Lf) (S : Finset Lf) (A : Finset ℕ) : ℤ[X] := if A = ∅ then aP w S - uP w S else sdP w d l A

theorem sg_sum (S : Finset ℕ) (f g : ℕ → ℤ[X]) : ∑ A ∈ S.powerset, (-1) ^ A.card * ∏ k ∈ S, (if k ∈ A then f k - g k else f k) = ∏ k ∈ S, g k := by
  have : ∀ k, g k = -(f k - g k) + f k := fun k => by ring
  conv_rhs => rw [prod_congr rfl fun k _ => this k, prod_add]
  refine sum_congr rfl fun A hA => ?_
  rw [prod_ite, filter_mem_eq_inter, inter_eq_right.mpr (mem_powerset.mp hA), prod_neg, show (S.filter fun x => x ∉ A) = S \ A by ext; simp]
  ring

theorem sx_sum (l : Lf) (S : Finset Lf) (ha : aP w S = (∏ k ∈ Ioo d 4, aP w (Dk l k)) * aP w (Dk l 4)) (hu : uP w S = (∏ k ∈ Ioo d 4, uP w (Dk l k)) * uP w (Dk l 4)) :
    ∑ A ∈ (Ioo d 4).powerset, (-1) ^ A.card * swP w d l S A = sxP w d l := by
  have h1 : ∀ A, (-1 : ℤ[X]) ^ A.card * swP w d l S A = (-1) ^ A.card * sdP w d l A - if A = ∅ then uP w S else 0 := fun A => by
    unfold swP
    split_ifs with h
    · subst h
      have : sdP w d l ∅ = aP w S := by rw [ha]; unfold sdP; congr 1
      rw [this]; simp
    · ring
  simp_rw [h1]
  rw [sum_sub_distrib, sum_ite_eq', if_pos (empty_mem_powerset _)]
  unfold sdP
  simp_rw [← mul_assoc]
  rw [← sum_mul, sg_sum (Ioo d 4) (fun k => aP w (Dk l k)) fun k => uP w (Dk l k), hu, lf4]
  unfold sxP aP uP
  rw [prod_singleton, prod_singleton]
  ring
end
end P512G
/-! # Other signatures for two target leaves -/
namespace P512G
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Finset Polynomial
section
attribute [local instance 10] Classical.propDecidable
theorem side_sub : ∀ e : Lf, e ≠ 0 → ∀ k < 5, lv 0 e < k → Dk e k ⊆ Dk 0 (lv 0 e) ∧ Dk 0 k ⊆ Dk e (lv 0 e) := by decide +kernel
theorem side_un : ∀ e : Lf, e ≠ 0 → (Ioc (lv 0 e) 4).biUnion (Dk e) = Dk 0 (lv 0 e) ∧ (Ioc (lv 0 e) 4).biUnion (Dk 0) = Dk e (lv 0 e) := by decide +kernel
theorem Dk_dj (l : Lf) (S : Set ℕ) : S.PairwiseDisjoint (Dk l) := fun i _ j _ h => disjoint_left.mpr fun x hx hx' => h ((mem_Dk.mp hx).symm.trans (mem_Dk.mp hx'))
theorem Ioc_ins {d : ℕ} (h : d < 4) : Ioc d 4 = insert 4 (Ioo d 4) := by ext; simp; omega
theorem Ico_ins {d : ℕ} (h : d < 4) : Ico d 4 = insert d (Ioo d 4) := by ext; simp; omega

theorem side_prod {d : ℕ} (hd : d < 4) (l : Lf) {S : Finset Lf} (hS : (Ioc d 4).biUnion (Dk l) = S) (f : Lf → ℤ[X]) :
    ∏ x ∈ S, f x = (∏ k ∈ Ioo d 4, ∏ x ∈ Dk l k, f x) * ∏ x ∈ Dk l 4, f x := by
  rw [← hS, prod_biUnion (Dk_dj l _), Ioc_ins hd, prod_insert (by simp), mul_comm]

variable (w : Lf → ℕ) {e : Lf}
/-- **Other signatures, two leaves.** `u`: the side of `e` counts as a level of 0; `v`: the side of 0 as a level of `e`. -/
theorem FG_blk (he : e ≠ 0) {As A B : Finset ℕ} (hs : As ⊆ range (lv 0 e)) (hA : A ⊆ Ioo (lv 0 e) 4) (hB : B ⊆ Ioo (lv 0 e) 4) (u v : Bool) (b : ℕ) :
    FG (DD e) (fun x => (w x : ℤ)) ((As ∪ ((if u then {lv 0 e} else ∅) ∪ A)).disjSum ((if v then {lv 0 e} else ∅) ∪ B)) b =
      ev b (shP w (lv 0 e) As * (if v then swP w (lv 0 e) 0 (Dk e (lv 0 e)) A else sdP w (lv 0 e) 0 A) *
        if u then swP w (lv 0 e) e (Dk 0 (lv 0 e)) B else sdP w (lv 0 e) e B) := by
  have hd := d_lt e he
  have ss := side_sub e he
  have PO := part_ok e he
  generalize hdd : lv 0 e = d at *
  let L : Bool := v && decide (A = ∅)
  let M : Bool := u && decide (B = ∅)
  let U : Finset Jb := (As ∪ A ∪ if M then {d} else ∅).disjSum (B ∪ if L then {d} else ∅)
  have e1 : FG (DD e) (fun x => (w x : ℤ)) ((As ∪ ((if u then {d} else ∅) ∪ A)).disjSum ((if v then {d} else ∅) ∪ B)) b = FG (DD e) (fun x => (w x : ℤ)) U b := by
    unfold FG
    refine sum_congr rfl fun r _ => ?_
    congr 1
    refine ind_iff ⟨fun H j hj => ?_, fun H j hj => ?_⟩
    · refine H j ?_
      simp only [U, L, M, mem_disjSum, mem_union] at hj ⊢
      rcases hj with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · refine Or.inl ⟨k, ?_, rfl⟩
        rcases hk with (h | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
        · cases u <;> simp at h ⊢; split_ifs at h <;> simp at h; exact Or.inr (Or.inl h)
      · refine Or.inr ⟨k, ?_, rfl⟩
        rcases hk with h | h
        · exact Or.inr h
        · cases v <;> simp at h ⊢; split_ifs at h <;> simp at h; exact Or.inl h
    · simp only [mem_disjSum, mem_union] at hj
      have mn : ∀ {S T : Finset Lf}, S ⊆ T → (¬ ∀ x ∈ S, ∃ i, r i = x) → ¬ ∀ x ∈ T, ∃ i, r i = x := fun h h1 h2 => h1 fun x hx => h2 x (h hx)
      rcases hj with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · rcases hk with h | h | h
        · exact H (.inl k) (by simp [U, h])
        · cases u
          · simp at h
          · simp only [if_true, mem_singleton] at h; subst h
            by_cases hB0 : B = ∅
            · exact H (.inl k) (by simp [U, M, hB0])
            · obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hB0
              have hh := mem_Ioo.mp (hB hi)
              exact mn (S := Dk e i) (ss i (by omega) hh.1).1 (H (.inr i) (by simp [U, hi]))
        · exact H (.inl k) (by simp [U, h])
      · rcases hk with h | h
        · cases v
          · simp at h
          · simp only [if_true, mem_singleton] at h; subst h
            by_cases hA0 : A = ∅
            · exact H (.inr k) (by simp [U, L, hA0])
            · obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hA0
              have hh := mem_Ioo.mp (hA hi)
              exact mn (S := Dk 0 i) (ss i (by omega) hh.1).2 (H (.inl i) (by simp [U, hi]))
        · exact H (.inr k) (by simp [U, h])
  have sub : U ⊆ Pc d L M := by
    refine disjSum_mono ?_ ?_
    · intro k hk
      simp only [mem_union] at hk ⊢
      rcases hk with (h | h) | h
      · exact Or.inl (Or.inl (hs h))
      · refine Or.inl (Or.inr ?_)
        have : L = false := by simp [L, ne_empty_of_mem h]
        rw [this]; have := mem_Ioo.mp (hA h); simp; omega
      · exact Or.inr h
    · intro k hk
      simp only [mem_union] at hk ⊢
      rcases hk with h | h
      · refine Or.inl ?_
        have : M = false := by simp [M, ne_empty_of_mem h]
        rw [this]; have := mem_Ioo.mp (hB h); simp; omega
      · exact Or.inr h
  rw [e1, FG_part (part_dj (PO L M)) (part_un (PO L M)) sub w b]
  congr 1
  have nA : ∀ k ∈ A, d < k ∧ k < 4 := fun k hk => mem_Ioo.mp (hA hk)
  have nB : ∀ k ∈ B, d < k ∧ k < 4 := fun k hk => mem_Ioo.mp (hB hk)
  have nS : ∀ k ∈ As, k < d := fun k hk => mem_range.mp (hs hk)
  -- the three kinds of pieces
  have pS : ∏ k ∈ range d, (if (Sum.inl k : Jb) ∈ U then aP w (DD e (.inl k)) - uP w (DD e (.inl k)) else aP w (DD e (.inl k))) = shP w d As := by
    refine prod_congr rfl fun k hk => ?_
    have hk := mem_range.mp hk
    refine if_congr ?_ rfl rfl
    simp only [U, inl_mem_disjSum, mem_union]
    refine ⟨fun h => ?_, fun h => Or.inl (Or.inl h)⟩
    rcases h with (h | h) | h
    · exact h
    · have := nA k h; omega
    · split_ifs at h <;> simp at h; omega
  have pL : ∏ k ∈ Ioc d 4, (if (Sum.inl k : Jb) ∈ U then aP w (DD e (.inl k)) - uP w (DD e (.inl k)) else aP w (DD e (.inl k))) = sdP w d 0 A := by
    have q : ∀ k, d < k → ((Sum.inl k : Jb) ∈ U ↔ k ∈ A) := fun k hk => by
      simp only [U, inl_mem_disjSum, mem_union]
      refine ⟨fun h => ?_, fun h => Or.inl (Or.inr h)⟩
      rcases h with (h | h) | h
      · have := nS k h; omega
      · exact h
      · split_ifs at h <;> simp at h; omega
    rw [Ioc_ins hd, prod_insert (by simp), mul_comm]
    unfold sdP
    rw [if_neg fun h => absurd (nA 4 ((q 4 hd).mp h)).2 (by omega)]
    congr 1
    exact prod_congr rfl fun k hk => if_congr (q k (mem_Ioo.mp hk).1) rfl rfl
  have pM : ∏ k ∈ Ioc d 4, (if (Sum.inr k : Jb) ∈ U then aP w (DD e (.inr k)) - uP w (DD e (.inr k)) else aP w (DD e (.inr k))) = sdP w d e B := by
    have q : ∀ k, d < k → ((Sum.inr k : Jb) ∈ U ↔ k ∈ B) := fun k hk => by
      simp only [U, inr_mem_disjSum, mem_union]
      refine ⟨fun h => ?_, fun h => Or.inl h⟩
      rcases h with h | h
      · exact h
      · split_ifs at h <;> simp at h; omega
    rw [Ioc_ins hd, prod_insert (by simp), mul_comm]
    unfold sdP
    rw [if_neg fun h => absurd (nB 4 ((q 4 hd).mp h)).2 (by omega)]
    congr 1
    exact prod_congr rfl fun k hk => if_congr (q k (mem_Ioo.mp hk).1) rfl rfl
  have dS : Disjoint (range d) (Ioc d 4) := disjoint_left.mpr fun k h h' => by simp at h h'; omega
  have tL : (if v then swP w d 0 (Dk e d) A else sdP w d 0 A) = if L then aP w (Dk e d) - uP w (Dk e d) else sdP w d 0 A := by
    cases v <;> simp [L, swP]
  have tM : (if u then swP w d e (Dk 0 d) B else sdP w d e B) = if M then aP w (Dk 0 d) - uP w (Dk 0 d) else sdP w d e B := by
    cases u <;> simp [M, swP]
  rw [tL, tM]
  have mL : L = true → (Sum.inr d : Jb) ∈ U := fun h => by simp [U, h]
  have mM : M = true → (Sum.inl d : Jb) ∈ U := fun h => by simp [U, h]
  unfold Pc
  rw [prod_disjSum]
  rcases Bool.eq_false_or_eq_true L with hL | hL <;> rcases Bool.eq_false_or_eq_true M with hM | hM
  · simp only [hL, hM, if_true, union_empty, empty_union, prod_singleton]
    rw [prod_union (by simp), pS, prod_singleton, if_pos (mM hM), if_pos (mL hL)]
    simp only [DD, Sum.elim_inl, Sum.elim_inr]; ring
  · simp only [hL, hM, if_true, union_empty, Bool.false_eq_true, if_false]
    rw [prod_union (by simp), pS, pM, prod_singleton, if_pos (mL hL)]
    simp only [DD, Sum.elim_inr]; ring
  · simp only [hL, hM, if_true, empty_union, Bool.false_eq_true, if_false, prod_empty, mul_one]
    rw [prod_union (by simp), prod_union dS, pS, pL, prod_singleton, if_pos (mM hM)]
    simp only [DD, Sum.elim_inl]
  · simp only [hL, hM, union_empty, Bool.false_eq_true, if_false]
    rw [prod_union dS, pS, pL, pM]
end
end P512G
/-! # Own signatures for two target leaves -/
namespace P512G
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Finset Polynomial
section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ} {c : ℕ → ℕ}
/-- Larger digit of two words. -/
def mxd (dg : V → ℕ → ℕ) (w y : V) (k : ℕ) : ℕ := max (dg w k) (dg y k)
/-- Shared thresholds `τ`, then the levels `K` of the word `w`. -/
def tt (c : ℕ → ℕ) (d : ℕ) (τ : ℕ → ℕ) (K : Finset ℕ) (z : ℕ → ℕ) (k : ℕ) : ℕ := if k < d then τ k else thr c K z k
/-- Weight of one own signature at the shared levels; on one side (`S k`: weight of the leaves with `k` common levels). -/
noncomputable def CC (dg : V → ℕ → ℕ) (c : ℕ → ℕ) (d : ℕ) (S : ℕ → ℤ) (t : ℕ → ℕ) : ℤ := ∑ k ∈ range d, nv dg c t k * S k
noncomputable def PH (dg : V → ℕ → ℕ) (c : ℕ → ℕ) (d : ℕ) (S : ℕ → ℤ) (t : ℕ → ℕ) : ℤ := ∑ k ∈ Ioc d 4, nv dg c t k * S k
/-- Weight of the leaves with `k` common levels. -/
def SW (w : Lf → ℤ) (l : Lf) (k : ℕ) : ℤ := ∑ x ∈ Dk l k, w x
/-- The obligations of two targets. -/
def h2 (dg : V → ℕ → ℕ) (d : ℕ) (e : Lf) (w y : V) : Jb → Lf → V → Prop :=
  Sum.elim (fun k x v => hv dg (fun k => if k < d then mxd dg w y k else dg w k) k (lv 0 x) v) fun k x v => hv dg (dg y) k (lv e x) v

theorem cov_two {Z : Type} (M : Finset Z) {e : Lf} (he : e ≠ 0) (w y : V) (r : Z → Lf) (v : M → V) :
    (cov dg M (dg w) 0 r v ∧ cov dg M (dg y) e r v) ↔ ∀ j ∈ (range 4).disjSum (Ico (lv 0 e) 4), (∃ i : M, h2 dg (lv 0 e) e w y j (r i) (v i)) ∨ ∀ x ∈ DD e j, ∃ i, r i = x := by
  have T := lv_three e he
  have hd := d_lt e he
  generalize lv 0 e = d at *
  -- a shared level looks the same from both leaves
  have sh : ∀ (z : ℕ → ℕ) k, k < d → ∀ x (u : V), hv dg z k (lv 0 x) u ↔ hv dg z k (lv e x) u := fun z k hk x u => by
    unfold hv; have := T x; constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨by omega, ?_⟩ <;> rcases h2 with h2 | h2 <;> first | exact Or.inr h2 | (left; omega)
  have sD : ∀ k < d, ∀ x, x ∈ Dk 0 k ↔ x ∈ Dk e k := fun k hk x => by rw [mem_Dk, mem_Dk]; have := T x; omega
  have mx : ∀ (z1 z2 : ℕ → ℕ) k p (u : V), hv dg (fun k => max (z1 k) (z2 k)) k p u → hv dg z1 k p u ∧ hv dg z2 k p u := fun z1 z2 k p u h =>
    ⟨⟨h.1, h.2.imp id fun h => (le_max_left _ _).trans h⟩, ⟨h.1, h.2.imp id fun h => (le_max_right _ _).trans h⟩⟩
  constructor
  · rintro ⟨H1, H2⟩ j hj
    rcases mem_disjSum.mp hj with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · by_cases hkd : k < d
      · rcases H1 k hk with ⟨i, hi⟩ | h
        · rcases H2 k hk with ⟨i', hi'⟩ | h'
          · left
            rw [← sh _ k hkd] at hi'
            rcases le_total (dg w k) (dg y k) with hh | hh
            · refine ⟨i', hi'.1, hi'.2.imp id fun h => ?_⟩
              simp only [hkd, if_true, mxd, max_eq_right hh]; exact h
            · refine ⟨i, hi.1, hi.2.imp id fun h => ?_⟩
              simp only [hkd, if_true, mxd, max_eq_left hh]; exact h
          · exact Or.inr fun x hx => h' x ((sD k hkd x).mp hx)
        · exact Or.inr h
      · rcases H1 k hk with ⟨i, hi⟩ | h
        · left; refine ⟨i, hi.1, hi.2.imp id fun h => ?_⟩; simp only [hkd, if_false]; exact h
        · exact Or.inr h
    · exact H2 k (mem_range.mpr (mem_Ico.mp hk).2)
  · intro H
    have H1 : cov dg M (dg w) 0 r v := fun k hk => by
      rcases H (.inl k) (by simpa using hk) with ⟨i, hi⟩ | h
      · left; refine ⟨i, hi.1, hi.2.imp id fun h => ?_⟩
        by_cases hkd : k < d
        · simp only [hkd, if_true] at h; exact (le_max_left _ _).trans h
        · simp only [hkd, if_false] at h; exact h
      · exact Or.inr h
    refine ⟨H1, fun k hk => ?_⟩
    by_cases hkd : k < d
    · rcases H (.inl k) (by simpa using hk) with ⟨i, hi⟩ | h
      · left; refine ⟨i, ?_⟩
        rw [← sh _ k hkd]
        refine ⟨hi.1, hi.2.imp id fun h => ?_⟩
        simp only [hkd, if_true] at h; exact (le_max_right _ _).trans h
      · exact Or.inr fun x hx => h x ((sD k hkd x).mpr hx)
    · exact H (.inr k) (by simp at hk ⊢; omega)

/-- **Weight of one own signature** for the open obligations `As ∪ u ∪ A` (leaf 0) and `v ∪ B` (leaf `e`). -/
theorem own_two (hdg : ∀ v, ∀ k < 4, dg v k ≤ c k) {e : Lf} (he : e ≠ 0) (w y : V) (wt : Lf → ℤ) {As A B : Finset ℕ} (hs : As ⊆ range (lv 0 e)) (hA : A ⊆ Ico (lv 0 e) 4)
    (hB : B ⊆ Ico (lv 0 e) 4) : ∑ x, nn (h2 dg (lv 0 e) e w y) ((As ∪ A).disjSum B) x * wt x =
      CC dg c (lv 0 e) (SW wt 0) (thr c As (mxd dg w y)) +
      ((if lv 0 e ∈ B then 0 else PH dg c (lv 0 e) (SW wt 0) (tt c (lv 0 e) (thr c As (mxd dg w y)) A (dg w))) +
        if lv 0 e ∈ A then 0 else PH dg c (lv 0 e) (SW wt e) (tt c (lv 0 e) (thr c As (mxd dg w y)) B (dg y))) := by
  have T := lv_three e he
  have hd := d_lt e he
  have PO := part_ok e he false false
  generalize hdd : lv 0 e = d at *
  let z : ℕ → ℕ := fun k => if k < d then mxd dg w y k else dg w k
  have hz : ∀ k < 4, z k ≤ c k := fun k hk => by
    simp only [z, mxd]; split_ifs
    · exact max_le (hdg w k hk) (hdg y k hk)
    · exact hdg w k hk
  have mS : ∀ k ∈ As, k < d := fun k hk => mem_range.mp (hs hk)
  have mA : ∀ k ∈ A, d ≤ k ∧ k < 4 := fun k hk => mem_Ico.mp (hA hk)
  have mB : ∀ k ∈ B, d ≤ k ∧ k < 4 := fun k hk => mem_Ico.mp (hB hk)
  have s1 : As ∪ A ⊆ range 4 := union_subset (fun k hk => by have := mS k hk; simp; omega) fun k hk => by have := mA k hk; simp; omega
  have s2 : B ⊆ range 4 := fun k hk => by have := mB k hk; simp; omega
  have e0 : ∀ x, nn (h2 dg d e w y) ((As ∪ A).disjSum B) x = if lv 0 x ∈ As ∪ A ∨ lv e x ∈ B then 0 else
      NN dg fun k => min (if k ∈ As ∪ A ∧ k < lv 0 x then z k else c k + 1) (if k ∈ B ∧ k < lv e x then dg y k else c k + 1) := fun x => by
    rw [← nn2 hdg (As ∪ A) B s1 s2 z (dg y)]
    refine sum_congr rfl fun v _ => ind_iff ?_
    simp only [mem_disjSum]
    constructor
    · exact fun H => ⟨fun k hk => H (.inl k) (Or.inl ⟨k, hk, rfl⟩), fun k hk => H (.inr k) (Or.inr ⟨k, hk, rfl⟩)⟩
    · rintro H j (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      exacts [H.1 k hk, H.2 k hk]
  have cz : ∀ k < 4, z k ≤ c k := hz
  have cy : ∀ k < 4, dg y k ≤ c k := fun k hk => hdg y k hk
  have cw : ∀ k < 4, dg w k ≤ c k := fun k hk => hdg w k hk
  -- shared leaves
  have k1 : ∀ k < d, ∀ x ∈ Dk 0 k, nn (h2 dg d e w y) ((As ∪ A).disjSum B) x = nv dg c (thr c As (mxd dg w y)) k := fun k hk x hx => by
    have hx := mem_Dk.mp hx
    have hq : lv e x = k := by have := T x; omega
    have nB : k ∉ B := fun h => by have := mB k h; omega
    have nA : k ∉ A := fun h => by have := mA k h; omega
    rw [e0, hx, hq]
    unfold nv
    have t1 : (k < 4 ∧ thr c As (mxd dg w y) k ≤ c k) ↔ k ∈ As ∪ A ∨ k ∈ B := by
      simp only [mem_union, nA, nB, or_false]
      unfold thr; split_ifs with h
      · have := cz k (by omega); simp only [z, hk, if_true] at this; exact ⟨fun _ => h, fun _ => ⟨by omega, this⟩⟩
      · exact ⟨fun h' => absurd h'.2 (by omega), fun h' => absurd h' h⟩
    rw [if_congr t1.symm rfl rfl]
    refine if_congr Iff.rfl rfl (NN_congr fun i hi => ?_)
    have := cz i hi
    unfold cut thr
    by_cases h1 : i < k
    · have n1 : i ∉ A := fun h => by have := mA i h; omega
      have n2 : i ∉ B := fun h => by have := mB i h; omega
      have h2 : i < d := by omega
      simp only [z, h2, if_true] at this
      by_cases h3 : i ∈ As <;> simp [h1, h2, h3, n1, n2, z]; omega
    · simp [h1]
  -- side of 0
  have k2 : ∀ k ∈ Ioc d 4, ∀ x ∈ Dk 0 k, nn (h2 dg d e w y) ((As ∪ A).disjSum B) x = if d ∈ B then 0 else nv dg c (tt c d (thr c As (mxd dg w y)) A (dg w)) k := fun k hk x hx => by
    have hx := mem_Dk.mp hx
    have hk := mem_Ioc.mp hk
    have hq : lv e x = d := by have := T x; omega
    have nS : k ∉ As := fun h => by have := mS k h; omega
    rw [e0, hx, hq]
    by_cases hB0 : d ∈ B
    · rw [if_pos (Or.inr hB0), if_pos hB0]
    rw [if_neg hB0]
    unfold nv
    have t1 : (k < 4 ∧ tt c d (thr c As (mxd dg w y)) A (dg w) k ≤ c k) ↔ k ∈ As ∪ A ∨ d ∈ B := by
      simp only [mem_union, nS, hB0, or_false, false_or]
      unfold tt thr; rw [if_neg (by omega)]; split_ifs with h
      · exact ⟨fun _ => h, fun _ => ⟨(mA k h).2, cw k (mA k h).2⟩⟩
      · exact ⟨fun h' => absurd h'.2 (by omega), fun h' => absurd h' h⟩
    rw [if_congr t1.symm rfl rfl]
    refine if_congr Iff.rfl rfl (NN_congr fun i hi => ?_)
    have h4 := cz i hi
    have h5 := cw i hi
    have n2 : ¬ (i ∈ B ∧ i < d) := fun h => by have := mB i h.1; omega
    unfold cut tt thr
    by_cases h1 : i < k
    · by_cases h2 : i < d
      · have n1 : i ∉ A := fun h => by have := mA i h; omega
        have n3 : i ∉ B := fun h => by have := mB i h; omega
        simp only [z, h2, if_true] at h4
        by_cases h3 : i ∈ As <;> simp [h1, h2, h3, n1, n3, z]; omega
      · have n1 : i ∉ As := fun h => by have := mS i h; omega
        by_cases h3 : i ∈ A <;> simp [h1, h2, h3, n1, z]; omega
    · simp [h1, n2]
  -- side of `e`
  have k3 : ∀ k ∈ Ioc d 4, ∀ x ∈ Dk e k, nn (h2 dg d e w y) ((As ∪ A).disjSum B) x = if d ∈ A then 0 else nv dg c (tt c d (thr c As (mxd dg w y)) B (dg y)) k := fun k hk x hx => by
    have hx := mem_Dk.mp hx
    have hk := mem_Ioc.mp hk
    have hq : lv 0 x = d := by have := T x; omega
    have nS : d ∉ As := fun h => by have := mS d h; omega
    rw [e0, hx, hq]
    by_cases hA0 : d ∈ A
    · rw [if_pos (Or.inl (mem_union_right _ hA0)), if_pos hA0]
    rw [if_neg hA0]
    unfold nv
    have t1 : (k < 4 ∧ tt c d (thr c As (mxd dg w y)) B (dg y) k ≤ c k) ↔ d ∈ As ∪ A ∨ k ∈ B := by
      simp only [mem_union, nS, hA0, or_false, false_or]
      unfold tt thr; rw [if_neg (by omega)]; split_ifs with h
      · exact ⟨fun _ => h, fun _ => ⟨(mB k h).2, cy k (mB k h).2⟩⟩
      · exact ⟨fun h' => absurd h'.2 (by omega), fun h' => absurd h' h⟩
    rw [if_congr t1.symm rfl rfl]
    refine if_congr Iff.rfl rfl (NN_congr fun i hi => ?_)
    have h4 := cz i hi
    have h5 := cy i hi
    unfold cut tt thr
    by_cases h2 : i < d
    · have n1 : i ∉ A := fun h => by have := mA i h; omega
      have n2 : i ∉ B := fun h => by have := mB i h; omega
      have h1 : i < k := by omega
      simp only [z, h2, if_true] at h4
      by_cases h3 : i ∈ As <;> simp [h1, h2, h3, n1, n2, z]; omega
    · by_cases h1 : i < k
      · by_cases h3 : i ∈ B <;> simp [h1, h2, h3]; omega
      · simp [h1, h2]
  rw [part_sum PO]
  unfold Pc
  rw [sum_disjSum]
  simp only [Bool.false_eq_true, if_false, union_empty, DD, Sum.elim_inl, Sum.elim_inr]
  rw [sum_union (disjoint_left.mpr fun k h h' => by simp at h h'; omega)]
  have f1 : ∑ k ∈ range d, ∑ x ∈ Dk 0 k, nn (h2 dg d e w y) ((As ∪ A).disjSum B) x * wt x = CC dg c d (SW wt 0) (thr c As (mxd dg w y)) :=
    sum_congr rfl fun k hk => by rw [SW, mul_sum]; exact sum_congr rfl fun x hx => by rw [k1 k (mem_range.mp hk) x hx]
  have f2 : ∑ k ∈ Ioc d 4, ∑ x ∈ Dk 0 k, nn (h2 dg d e w y) ((As ∪ A).disjSum B) x * wt x =
      if d ∈ B then 0 else PH dg c d (SW wt 0) (tt c d (thr c As (mxd dg w y)) A (dg w)) := by
    rw [sum_congr rfl fun k hk => sum_congr rfl fun x hx => by rw [k2 k hk x hx]]
    split_ifs
    · simp
    · exact sum_congr rfl fun k hk => by rw [SW, mul_sum]
  have f3 : ∑ k ∈ Ioc d 4, ∑ x ∈ Dk e k, nn (h2 dg d e w y) ((As ∪ A).disjSum B) x * wt x =
      if d ∈ A then 0 else PH dg c d (SW wt e) (tt c d (thr c As (mxd dg w y)) B (dg y)) := by
    rw [sum_congr rfl fun k hk => sum_congr rfl fun x hx => by rw [k3 k hk x hx]]
    split_ifs
    · simp
    · exact sum_congr rfl fun k hk => by rw [SW, mul_sum]
  rw [f1, f2, f3, add_assoc]
end
end P512G
/-! # Two target leaves: the whole sum -/
namespace P512G
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Finset Polynomial
section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ} {c : ℕ → ℕ}

theorem ev_sg (b n : ℕ) (P : ℤ[X]) : ev b ((-1) ^ n * P) = (-1) ^ n * ev b P := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, show (-1 : ℤ[X]) ^ n * -1 * P = -((-1) ^ n * P) by ring, map_neg, ih]; ring

/-- Covered (words of the own signatures, two target words). -/
noncomputable def cn2 {Z : Type} [DecidableEq Z] (dg : V → ℕ → ℕ) (M : Finset Z) (l m : Lf) (r : Z → Lf) : ℤ := ∑ v : M → V, ∑ w, ∑ y, ind (cov dg M (dg w) l r v) * ind (cov dg M (dg y) m r v)

/-- Own signatures with both sides free; only side `l` (the other one is an open level of `l`). -/
noncomputable def O0 (dg : V → ℕ → ℕ) (c : ℕ → ℕ) (e : Lf) (wt : Lf → ℤ) (As A B : Finset ℕ) (a : ℕ) : ℤ := ∑ w, ∑ y, (CC dg c (lv 0 e) (SW wt 0) (thr c As (mxd dg w y)) +
  (PH dg c (lv 0 e) (SW wt 0) (tt c (lv 0 e) (thr c As (mxd dg w y)) A (dg w)) + PH dg c (lv 0 e) (SW wt e) (tt c (lv 0 e) (thr c As (mxd dg w y)) B (dg y)))) ^ a
noncomputable def O1 (dg : V → ℕ → ℕ) (c : ℕ → ℕ) (e l : Lf) (wt : Lf → ℤ) (As A : Finset ℕ) (a : ℕ) : ℤ := ∑ w, ∑ y, (CC dg c (lv 0 e) (SW wt 0) (thr c As (mxd dg w y)) +
  PH dg c (lv 0 e) (SW wt l) (tt c (lv 0 e) (thr c As (mxd dg w y)) (insert (lv 0 e) A) (dg w))) ^ a
noncomputable def O2 (dg : V → ℕ → ℕ) (c : ℕ → ℕ) (e : Lf) (wt : Lf → ℤ) (As : Finset ℕ) (a : ℕ) : ℤ := ∑ w, ∑ y, CC dg c (lv 0 e) (SW wt 0) (thr c As (mxd dg w y)) ^ a

def sb (d : ℕ) (t : Bool) : Finset ℕ := if t then {d} else ∅
theorem FG_blk' (w : Lf → ℕ) {e : Lf} (he : e ≠ 0) {As A B : Finset ℕ} (hs : As ⊆ range (lv 0 e)) (hA : A ⊆ Ioo (lv 0 e) 4) (hB : B ⊆ Ioo (lv 0 e) 4) (u v : Bool) (b : ℕ) :
    FG (DD e) (fun x => (w x : ℤ)) ((As ∪ (sb (lv 0 e) u ∪ A)).disjSum (sb (lv 0 e) v ∪ B)) b =
      ev b (shP w (lv 0 e) As * (if v then swP w (lv 0 e) 0 (Dk e (lv 0 e)) A else sdP w (lv 0 e) 0 A) *
        if u then swP w (lv 0 e) e (Dk 0 (lv 0 e)) B else sdP w (lv 0 e) e B) := FG_blk w he hs hA hB u v b

/-- **Two target leaves**: the sum over all outcomes. -/
theorem two_sem (hdg : ∀ v, ∀ k < 4, dg v k ≤ c k) {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) {e : Lf} (he : e ≠ 0) (wt : Lf → ℕ) :
    ∑ r : Z → Lf, cn2 dg M 0 e r * ∏ i, (wt (r i) : ℤ) = ∑ As ∈ (range (lv 0 e)).powerset, (-1) ^ As.card *
      ((∑ A ∈ (Ioo (lv 0 e) 4).powerset, ∑ B ∈ (Ioo (lv 0 e) 4).powerset, (-1) ^ (A.card + B.card) * (O0 dg c e (fun x => (wt x : ℤ)) As A B M.card *
          ev (Fintype.card Z - M.card) (shP wt (lv 0 e) As * sdP wt (lv 0 e) 0 A * sdP wt (lv 0 e) e B))) +
        O2 dg c e (fun x => (wt x : ℤ)) As M.card * ev (Fintype.card Z - M.card) (shP wt (lv 0 e) As * sxP wt (lv 0 e) 0 * sxP wt (lv 0 e) e) -
        (∑ A ∈ (Ioo (lv 0 e) 4).powerset, (-1) ^ A.card * (O1 dg c e 0 (fun x => (wt x : ℤ)) As A M.card *
          ev (Fintype.card Z - M.card) (shP wt (lv 0 e) As * sdP wt (lv 0 e) 0 A * sxP wt (lv 0 e) e))) -
        ∑ B ∈ (Ioo (lv 0 e) 4).powerset, (-1) ^ B.card * (O1 dg c e e (fun x => (wt x : ℤ)) As B M.card *
          ev (Fintype.card Z - M.card) (shP wt (lv 0 e) As * sxP wt (lv 0 e) 0 * sdP wt (lv 0 e) e B))) := by
  have hd := d_lt e he
  have hD : ∀ w y j, ∀ x ∈ DD e j, ∀ v, h2 dg (lv 0 e) e w y j x v := fun w y j x hx v => by
    rcases j with k | k
    · exact ⟨(mem_Dk.mp hx).ge, Or.inl (mem_Dk.mp hx)⟩
    · exact ⟨(mem_Dk.mp hx).ge, Or.inl (mem_Dk.mp hx)⟩
  have e1 : ∑ r : Z → Lf, cn2 dg M 0 e r * ∏ i, (wt (r i) : ℤ) = ∑ w, ∑ y, ∑ U ∈ ((range 4).disjSum (Ico (lv 0 e) 4)).powerset, (-1) ^ U.card *
      ((∑ x, nn (h2 dg (lv 0 e) e w y) U x * (wt x : ℤ)) ^ M.card * FG (DD e) (fun x => (wt x : ℤ)) U (Fintype.card Z - M.card)) := by
    simp_rw [← cntO M _ _ _ (hD _ _)]
    have : ∀ r, cn2 dg M 0 e r = ∑ w, ∑ y, ∑ v : M → V, ind (∀ j ∈ (range 4).disjSum (Ico (lv 0 e) 4), (∃ i : M, h2 dg (lv 0 e) e w y j (r i) (v i)) ∨ ∀ x ∈ DD e j, ∃ i, r i = x) := fun r => by
      unfold cn2
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun v _ => by rw [← ind_and, ind_iff (cov_two M he w y r v)]
    simp_rw [this, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_comm]
  have sX : ∀ l S, ((Ioc (lv 0 e) 4).biUnion (Dk l) = S) → ∑ A ∈ (Ioo (lv 0 e) 4).powerset, (-1) ^ A.card * swP wt (lv 0 e) l S A = sxP wt (lv 0 e) l := fun l S hS =>
    sx_sum wt (lv 0 e) l S (side_prod hd l hS _) (side_prod hd l hS _)
  have sX0 := sX 0 _ (side_un e he).2
  have sXe := sX e _ (side_un e he).1
  rw [e1]
  have sw : ∀ {α : Type} (S : Finset α) (f : V → V → α → ℤ), ∑ w, ∑ y, ∑ U ∈ S, f w y U = ∑ U ∈ S, ∑ w, ∑ y, f w y U := fun S f => by
    rw [sum_congr rfl fun w _ => sum_comm, sum_comm]
  rw [sw, pw_sum, show range 4 = range (lv 0 e) ∪ Ico (lv 0 e) 4 by ext; simp; omega, pw_union (disjoint_left.mpr fun k h h' => by simp at h h'; omega)]
  refine sum_congr rfl fun As hAs => ?_
  have hAs := mem_powerset.mp hAs
  -- one term for each set of open levels
  have tm : ∀ A ⊆ Ioo (lv 0 e) 4, ∀ B ⊆ Ioo (lv 0 e) 4, ∀ u v : Bool, ∑ w, ∑ y, (-1 : ℤ) ^ ((As ∪ (sb (lv 0 e) u ∪ A)).disjSum (sb (lv 0 e) v ∪ B)).card *
      ((∑ x, nn (h2 dg (lv 0 e) e w y) ((As ∪ (sb (lv 0 e) u ∪ A)).disjSum (sb (lv 0 e) v ∪ B)) x * (wt x : ℤ)) ^ M.card *
        FG (DD e) (fun x => (wt x : ℤ)) ((As ∪ (sb (lv 0 e) u ∪ A)).disjSum (sb (lv 0 e) v ∪ B)) (Fintype.card Z - M.card)) =
      (-1) ^ As.card * ((if u then -1 else 1) * (if v then -1 else 1) * ((-1) ^ A.card * (-1) ^ B.card) * ((∑ w, ∑ y, (CC dg c (lv 0 e) (SW (fun x => (wt x : ℤ)) 0) (thr c As (mxd dg w y)) +
        ((if v then 0 else PH dg c (lv 0 e) (SW (fun x => (wt x : ℤ)) 0) (tt c (lv 0 e) (thr c As (mxd dg w y)) (sb (lv 0 e) u ∪ A) (dg w))) +
        if u then 0 else PH dg c (lv 0 e) (SW (fun x => (wt x : ℤ)) e) (tt c (lv 0 e) (thr c As (mxd dg w y)) (sb (lv 0 e) v ∪ B) (dg y)))) ^ M.card) *
        ev (Fintype.card Z - M.card) (shP wt (lv 0 e) As * (if v then swP wt (lv 0 e) 0 (Dk e (lv 0 e)) A else sdP wt (lv 0 e) 0 A) *
          if u then swP wt (lv 0 e) e (Dk 0 (lv 0 e)) B else sdP wt (lv 0 e) e B))) := fun A hA B hB u v => by
    have io : ∀ {C : Finset ℕ} (t : Bool), C ⊆ Ioo (lv 0 e) 4 → (sb (lv 0 e) t ∪ C) ⊆ Ico (lv 0 e) 4 ∧ (lv 0 e ∈ sb (lv 0 e) t ∪ C ↔ t = true) ∧
        (-1 : ℤ) ^ (sb (lv 0 e) t ∪ C).card = (if t then -1 else 1) * (-1) ^ C.card := fun {C} t hC => by
      have n : lv 0 e ∉ C := fun h => by have := mem_Ioo.mp (hC h); omega
      unfold sb
      refine ⟨fun k hk => ?_, ?_, ?_⟩
      · rcases mem_union.mp hk with h | h
        · cases t <;> simp at h ⊢; omega
        · have := mem_Ioo.mp (hC h); simp; omega
      · cases t <;> simp [n]
      · cases t
        · simp
        · simp only [if_true, singleton_union, card_insert_of_notMem n, pow_succ]; ring
    obtain ⟨a1, a2, a3⟩ := io u hA
    obtain ⟨b1, b2, b3⟩ := io v hB
    have cd : (-1 : ℤ) ^ ((As ∪ (sb (lv 0 e) u ∪ A)).disjSum (sb (lv 0 e) v ∪ B)).card =
        (-1) ^ As.card * ((if u then -1 else 1) * (-1) ^ A.card * ((if v then -1 else 1) * (-1) ^ B.card)) := by
      rw [card_disjSum, pow_add, card_union_of_disjoint (disjoint_left.mpr fun k h h' => by have := mem_range.mp (hAs h); have := mem_Ico.mp (a1 h'); omega), pow_add, a3, b3]; ring
    simp_rw [own_two (c := c) hdg he _ _ (fun x => (wt x : ℤ)) hAs a1 b1, FG_blk' wt he hAs hA hB u v, cd, if_congr a2 rfl rfl, if_congr b2 rfl rfl, ← mul_sum, ← sum_mul]
    ring
  have ins : ∀ f : Finset ℕ → ℤ, ∑ A ∈ (Ico (lv 0 e) 4).powerset, f A = ∑ A ∈ (Ioo (lv 0 e) 4).powerset, (f (sb (lv 0 e) false ∪ A) + f (sb (lv 0 e) true ∪ A)) := fun f => by
    rw [Ico_ins hd, sum_powerset_insert (by simp), ← sum_add_distrib]
    refine sum_congr rfl fun A _ => ?_
    simp only [sb, Bool.false_eq_true, if_false, if_true, empty_union, insert_eq]
  rw [ins]
  simp_rw [ins]
  have tm' := fun u v => sum_congr rfl fun A (hA : A ∈ (Ioo (lv 0 e) 4).powerset) => sum_congr rfl fun B (hB : B ∈ (Ioo (lv 0 e) 4).powerset) => tm A (mem_powerset.mp hA) B (mem_powerset.mp hB) u v
  simp_rw [sum_add_distrib]
  rw [tm' false false, tm' false true, tm' true false, tm' true true]
  simp only [sb, Bool.false_eq_true, if_false, if_true, empty_union, add_zero, zero_add]
  -- sums over the levels of a side that counts as a whole
  have c10 : ∀ P : ℤ[X], ∑ B ∈ (Ioo (lv 0 e) 4).powerset, (-1) ^ B.card * ev (Fintype.card Z - M.card) (P * swP wt (lv 0 e) e (Dk 0 (lv 0 e)) B) =
      ev (Fintype.card Z - M.card) (P * sxP wt (lv 0 e) e) := fun P => by
    rw [← sXe, mul_sum, map_sum]
    exact sum_congr rfl fun B _ => by rw [← ev_sg]; congr 1; ring
  have c01 : ∀ P Q : ℤ[X], ∑ A ∈ (Ioo (lv 0 e) 4).powerset, (-1) ^ A.card * ev (Fintype.card Z - M.card) (P * swP wt (lv 0 e) 0 (Dk e (lv 0 e)) A * Q) =
      ev (Fintype.card Z - M.card) (P * sxP wt (lv 0 e) 0 * Q) := fun P Q => by
    rw [← sX0, mul_sum, sum_mul, map_sum]
    exact sum_congr rfl fun B _ => by rw [← ev_sg]; congr 1; ring
  have q00 : ∑ A ∈ (Ioo (lv 0 e) 4).powerset, ∑ B ∈ (Ioo (lv 0 e) 4).powerset, (-1 : ℤ) ^ As.card * (1 * 1 * ((-1) ^ A.card * (-1) ^ B.card) * (O0 dg c e (fun x => (wt x : ℤ)) As A B M.card *
      ev (Fintype.card Z - M.card) (shP wt (lv 0 e) As * sdP wt (lv 0 e) 0 A * sdP wt (lv 0 e) e B))) = (-1) ^ As.card * ∑ A ∈ (Ioo (lv 0 e) 4).powerset, ∑ B ∈ (Ioo (lv 0 e) 4).powerset,
      (-1) ^ (A.card + B.card) * (O0 dg c e (fun x => (wt x : ℤ)) As A B M.card * ev (Fintype.card Z - M.card) (shP wt (lv 0 e) As * sdP wt (lv 0 e) 0 A * sdP wt (lv 0 e) e B)) := by
    simp_rw [← mul_sum]; congr 1; exact sum_congr rfl fun A _ => sum_congr rfl fun B _ => by rw [pow_add]; ring
  have q01 : ∑ A ∈ (Ioo (lv 0 e) 4).powerset, ∑ B ∈ (Ioo (lv 0 e) 4).powerset, (-1 : ℤ) ^ As.card * (1 * -1 * ((-1) ^ A.card * (-1) ^ B.card) * (O1 dg c e e (fun x => (wt x : ℤ)) As B M.card *
      ev (Fintype.card Z - M.card) (shP wt (lv 0 e) As * swP wt (lv 0 e) 0 (Dk e (lv 0 e)) A * sdP wt (lv 0 e) e B))) = -((-1) ^ As.card * ∑ B ∈ (Ioo (lv 0 e) 4).powerset,
      (-1) ^ B.card * (O1 dg c e e (fun x => (wt x : ℤ)) As B M.card * ev (Fintype.card Z - M.card) (shP wt (lv 0 e) As * sxP wt (lv 0 e) 0 * sdP wt (lv 0 e) e B))) := by
    rw [sum_comm, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun B _ => ?_
    rw [← c01, mul_sum, mul_sum, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun A _ => by ring
  have q10 : ∑ A ∈ (Ioo (lv 0 e) 4).powerset, ∑ B ∈ (Ioo (lv 0 e) 4).powerset, (-1 : ℤ) ^ As.card * (-1 * 1 * ((-1) ^ A.card * (-1) ^ B.card) * (O1 dg c e 0 (fun x => (wt x : ℤ)) As A M.card *
      ev (Fintype.card Z - M.card) (shP wt (lv 0 e) As * sdP wt (lv 0 e) 0 A * swP wt (lv 0 e) e (Dk 0 (lv 0 e)) B))) = -((-1) ^ As.card * ∑ A ∈ (Ioo (lv 0 e) 4).powerset,
      (-1) ^ A.card * (O1 dg c e 0 (fun x => (wt x : ℤ)) As A M.card * ev (Fintype.card Z - M.card) (shP wt (lv 0 e) As * sdP wt (lv 0 e) 0 A * sxP wt (lv 0 e) e))) := by
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun A _ => ?_
    rw [← c10, mul_sum, mul_sum, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun B _ => by ring
  have q11 : ∑ A ∈ (Ioo (lv 0 e) 4).powerset, ∑ B ∈ (Ioo (lv 0 e) 4).powerset, (-1 : ℤ) ^ As.card * (-1 * -1 * ((-1) ^ A.card * (-1) ^ B.card) * (O2 dg c e (fun x => (wt x : ℤ)) As M.card *
      ev (Fintype.card Z - M.card) (shP wt (lv 0 e) As * swP wt (lv 0 e) 0 (Dk e (lv 0 e)) A * swP wt (lv 0 e) e (Dk 0 (lv 0 e)) B))) = (-1) ^ As.card *
      (O2 dg c e (fun x => (wt x : ℤ)) As M.card * ev (Fintype.card Z - M.card) (shP wt (lv 0 e) As * sxP wt (lv 0 e) 0 * sxP wt (lv 0 e) e)) := by
    rw [← c01, mul_sum, mul_sum]
    refine sum_congr rfl fun A _ => ?_
    rw [← c10, mul_sum, mul_sum, mul_sum]
    exact sum_congr rfl fun B _ => by ring
  have i1 : ∀ B, ∑ w, ∑ y, (CC dg c (lv 0 e) (SW (fun x => (wt x : ℤ)) 0) (thr c As (mxd dg w y)) +
      PH dg c (lv 0 e) (SW (fun x => (wt x : ℤ)) e) (tt c (lv 0 e) (thr c As (mxd dg w y)) ({lv 0 e} ∪ B) (dg y))) ^ M.card = O1 dg c e e (fun x => (wt x : ℤ)) As B M.card := fun B => by
    rw [sum_comm]
    have : ∀ w y, mxd dg w y = mxd dg y w := fun w y => funext fun k => max_comm _ _
    exact sum_congr rfl fun w _ => sum_congr rfl fun y _ => by rw [this y w]; rfl
  simp_rw [i1]
  refine Eq.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) q00 q01) (congrArg₂ (· + ·) q10 q11)) ?_
  ring
end
end P512G
