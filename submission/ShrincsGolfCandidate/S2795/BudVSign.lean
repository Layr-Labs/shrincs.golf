import ShrincsGolfCandidate.S2795.BudVDigest

/-! # Active Finset sum-filter helpers -/

namespace ShrincsGolfCandidate.S2795.Budgets.SignV

open scoped BigOperators

theorem sum_filter_mono {α : Type} [Fintype α] (f : α → Nat) (S T : α → Prop) [DecidablePred S] [DecidablePred T] (h : ∀ a, S a → T a) :
    ∑ a ∈ Finset.univ.filter S, f a ≤ ∑ a ∈ Finset.univ.filter T, f a :=
  Finset.sum_le_sum_of_subset fun a ha => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact h a ha

theorem sum_filter_or {α : Type} [Fintype α] [DecidableEq α] (f : α → Nat) (S T U : α → Prop) [DecidablePred S] [DecidablePred T] [DecidablePred U]
    (h : ∀ a, U a → S a ∨ T a) : ∑ a ∈ Finset.univ.filter U, f a ≤ ∑ a ∈ Finset.univ.filter S, f a + ∑ a ∈ Finset.univ.filter T, f a := by
  rw [← Finset.sum_union_inter, ← Finset.filter_or]
  exact (sum_filter_mono f U _ h).trans (Nat.le_add_right _ _)

end ShrincsGolfCandidate.S2795.Budgets.SignV
