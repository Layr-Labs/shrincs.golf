-- Modified from Yukon 51500e80 for the memory-limited Lean build.
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.ApplyFun
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Zify
import ShrincsGolfCandidate.M167_2832.SplitLocalProg
import ShrincsGolfCandidate.M167_2832.SplitProg

/-!
# Generic lemmas from the 2,803 entry (`PairOld.lean`)

Uniform means and list programs, copied with their original names from `OccFirewall`, `OccDPBridge`, `SplitFast` and
`SplitLocalRun` of `M167_2832`, so that the tables behind those files are not imported.
-/

namespace ShrincsGolfCandidate.M167_2832.OccFirewall

noncomputable def umean (A : Type*) [Fintype A] (f : A → ℚ) : ℚ :=
  (∑ a : A, f a) / (Fintype.card A : ℚ)

theorem umean_const (A : Type*) [Fintype A] [Nonempty A] (c : ℚ) :
    umean A (fun _ => c) = c := by
  unfold umean
  have hc : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [Finset.sum_const, nsmul_eq_mul, hc]

theorem umean_mono {A : Type*} [Fintype A] {f g : A → ℚ} (h : ∀ a, f a ≤ g a) :
    umean A f ≤ umean A g := by
  unfold umean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

theorem umean_nonneg {A : Type*} [Fintype A] {f : A → ℚ} (h : ∀ a, 0 ≤ f a) :
    0 ≤ umean A f := by
  unfold umean
  exact div_nonneg (Finset.sum_nonneg fun a _ => h a) (Nat.cast_nonneg _)

theorem umean_congr {A : Type*} [Fintype A] {f g : A → ℚ} (h : ∀ a, f a = g a) :
    umean A f = umean A g := by
  unfold umean; congr 1; exact Finset.sum_congr rfl fun a _ => h a

theorem umean_add {A : Type*} [Fintype A] (f g : A → ℚ) :
    umean A (fun a => f a + g a) = umean A f + umean A g := by
  unfold umean; rw [Finset.sum_add_distrib, add_div]

theorem umean_mul_left {A : Type*} [Fintype A] (c : ℚ) (f : A → ℚ) :
    umean A (fun a => c * f a) = c * umean A f := by
  unfold umean; rw [← Finset.mul_sum, mul_div_assoc]

theorem umean_mul_right {A : Type*} [Fintype A] (f : A → ℚ) (c : ℚ) :
    umean A (fun a => f a * c) = umean A f * c := by
  unfold umean; rw [← Finset.sum_mul, div_mul_eq_mul_div]

theorem umean_sum {A J : Type*} [Fintype A] (s : Finset J) (f : J → A → ℚ) :
    umean A (fun a => ∑ j ∈ s, f j a) = ∑ j ∈ s, umean A (f j) := by
  unfold umean; rw [Finset.sum_comm, Finset.sum_div]

theorem umean_prod {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℚ) :
    umean (A × B) f = umean A (fun a => umean B (fun b => f (a, b))) := by
  unfold umean
  simp only [Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div, mul_comm (Fintype.card B : ℚ)]
  rw [Fintype.sum_prod_type]

theorem umean_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℚ) :
    umean A (fun a => f (e a)) = umean B f := by
  unfold umean
  rw [Fintype.card_congr e, Fintype.sum_equiv e (fun a => f (e a)) f (fun _ => rfl)]

end ShrincsGolfCandidate.M167_2832.OccFirewall

namespace ShrincsGolfCandidate.M167_2832.OccDPBridge

open ShrincsGolfCandidate.M167_2832.OccFirewall

def funProdEquiv (I A B : Type*) : (I → A × B) ≃ (I → A) × (I → B) where
  toFun f := (fun i => (f i).1, fun i => (f i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem umean_comm {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℚ) :
    umean A (fun a => umean B (fun b => f a b)) = umean B (fun b => umean A (fun a => f a b)) := by
  rw [← umean_prod (f := fun p : A × B => f p.1 p.2),
      ← umean_prod (f := fun p : B × A => f p.2 p.1),
      ← umean_equiv (Equiv.prodComm B A)]
  rfl

def funSplitEquiv {α A : Type*} [DecidableEq α] (S : Finset α) :
    (α → A) ≃ (S → A) × ({i : α // i ∉ S} → A) where
  toFun f := (fun i => f i.val, fun i => f i.val)
  invFun p i := if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
  left_inv f := by funext i; by_cases hi : i ∈ S <;> simp [hi]
  right_inv p := by
    apply Prod.ext
    · funext ⟨i, hi⟩; simp [hi]
    · funext ⟨i, hi⟩; simp [hi]

theorem umean_split_finset {α A : Type*} [Fintype α] [DecidableEq α] [Fintype A]
    (S : Finset α) (f : (α → A) → ℚ) :
    umean (α → A) f =
      umean (S → A) fun g1 =>
        umean ({i : α // i ∉ S} → A) fun g2 =>
          f (fun i => if hi : i ∈ S then g1 ⟨i, hi⟩ else g2 ⟨i, hi⟩) := by
  rw [← umean_equiv (funSplitEquiv S).symm, umean_prod]
  rfl

theorem umean_restrict_finset {α A : Type*} [Fintype α] [DecidableEq α] [Fintype A] [Nonempty A]
    (S : Finset α) (f : (S → A) → ℚ) :
    umean (α → A) (fun g => f (fun i => g i.val)) = umean (S → A) f := by
  rw [umean_split_finset S]
  apply umean_congr; intro g1
  have hconst : ∀ g2 : {i : α // i ∉ S} → A,
      f (fun i => if hi : i.val ∈ S then g1 ⟨i.val, hi⟩ else g2 ⟨i.val, hi⟩) = f g1 := by
    intro g2; congr 1; funext ⟨i, hi⟩; simp [hi]
  rw [umean_congr hconst, umean_const]

end ShrincsGolfCandidate.M167_2832.OccDPBridge

namespace ShrincsGolfCandidate.M167_2832.SplitFast

theorem force_eq {β : Type} (n : ℕ) (k : ℕ → β) : force n k = k n := by
  unfold force; cases Nat.ble n 0 <;> rfl

theorem forceL_eq {α β : Type} {F : α → (α → β) → β} (hF : ∀ a k, F a k = k a) (l : List α) :
    ∀ k, forceL F l k = k l := by
  induction l with
  | nil => intro k; rfl
  | cons a l ih => intro k; exact (hF a _).trans (ih _)

theorem force1_eq {β : Type} (l : List ℕ) (k : List ℕ → β) : force1 l k = k l := forceL_eq force_eq l k

theorem force2_eq {β : Type} (l : List (List ℕ)) (k : List (List ℕ) → β) : force2 l k = k l :=
  forceL_eq force1_eq l k

theorem mp_eq {α β : Type} (f : α → β) (l : List α) : mp f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (f a :: ·) ih

theorem nth_eq {α : Type} (d : α) (l : List α) : ∀ n, nth d l n = l.getD n d := by
  induction l with
  | nil => intro n; rfl
  | cons a l ih => intro n; cases n with
    | zero => rfl
    | succ n => exact (ih n).trans (by simp)

theorem nth_map {α : Type} (d : α) (f : ℕ → α) {n i : ℕ} (h : i < n) : nth d ((List.range n).map f) i = f i := by
  rw [nth_eq]; simp [List.getD, h]

theorem sum_range_map (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem cond_ble {α : Type} (m z : ℕ) (a b : α) : cond (Nat.ble m z) a b = if m ≤ z then a else b := by
  by_cases h : m ≤ z
  · rw [if_pos h, Nat.ble_eq.mpr h]; rfl
  · rw [if_neg h, show Nat.ble m z = false by rw [← Bool.not_eq_true, Nat.ble_eq]; exact h]; rfl

end ShrincsGolfCandidate.M167_2832.SplitFast

namespace ShrincsGolfCandidate.M167_2832.SplitLocal

open Finset

theorem get_mp {α β : Type} (f : α → β) {d : α} {d' : β} (h : f d = d') (l : List α) (i : ℕ) :
    get d' (mp f l) i = f (get d l i) := by
  induction l generalizing i with
  | nil => exact h.symm
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem get_lt {α β : Type} (f : α → β) (d : α) (d' : β) (l : List α) {i : ℕ} (hi : i < l.length) :
    get d' (mp f l) i = f (get d l i) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (by simpa using hi)

theorem get_eq {α : Type} (d : α) (l : List α) (i : ℕ) : get d l i = l.getD i d := by
  induction l generalizing i with
  | nil => simp [get]
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => exact (ih i).trans (by simp)

theorem get_tab {α : Type} (d : α) {n i : ℕ} (f : ℕ → α) (hi : i < n) : get d (tab n f) i = f i := by
  rw [tab, get_lt f 0 d _ (by simpa using hi), get_eq]
  simp [hi]

theorem ac_eq {α : Type} (f : α → ℕ) (l : List α) (s : ℕ) : ac f l s = s + (l.map f).sum := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    refine (fN_eq _ _).trans ((ih _).trans ?_)
    rw [List.map_cons, List.sum_cons, Nat.add_eq, add_assoc]

theorem sumR {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem fo_eq {α β : Type} (f : α → β → β) (r : β) (l : List α) : fo f r l = List.foldr f r l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (f a) ih

end ShrincsGolfCandidate.M167_2832.SplitLocal
