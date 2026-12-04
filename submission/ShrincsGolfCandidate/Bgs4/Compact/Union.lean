import ShrincsGolfCandidate.Bgs4.Budgets

namespace ShrincsGolfCandidate.Bgs4.CompactUnion
open scoped BigOperators ENNReal

/-- Finite uniform union bound, including overlaps between prefix events. -/
theorem ratio_union {A I : Type} [Fintype A] [Fintype I] [DecidableEq A]
    (bad : A → Prop) [DecidablePred bad]
    (p : I → A → Prop) [∀ i, DecidablePred (p i)]
    (imp : ∀ a, bad a → ∃ i, p i a) :
    (Fintype.card {a // bad a} : ENNReal) / Fintype.card A ≤
      ∑ i, (Fintype.card {a // p i a} : ENNReal) / Fintype.card A := by
  classical
  have subset : (Finset.univ.filter bad) ⊆ Finset.univ.biUnion (fun i : I => Finset.univ.filter (p i)) := by
    intro a ha
    obtain ⟨i,hi⟩ := imp a (Finset.mem_filter.mp ha).2
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have card : Fintype.card {a // bad a} ≤ ∑ i, Fintype.card {a // p i a} := by
    rw [Fintype.card_subtype]
    refine (Finset.card_le_card subset).trans (Finset.card_biUnion_le.trans ?_)
    exact le_of_eq (Finset.sum_congr rfl fun _ _ => (Fintype.card_subtype _).symm)
  calc _ ≤ (((∑ i, Fintype.card {a // p i a} : Nat) : ENNReal)) / Fintype.card A :=
        ENNReal.div_le_div_right (Nat.cast_le.mpr card) _
    _ = _ := by
      rw [Nat.cast_sum, ENNReal.div_eq_inv_mul, Finset.mul_sum]
      simp only [ENNReal.div_eq_inv_mul]

theorem cardInstance {X : Type} (inst : Fintype X) : @Fintype.card X inst = Nat.card X :=
  (@Nat.card_eq_fintype_card X inst).symm

theorem nat_ratio_union {A I : Type} [Fintype A] [Fintype I] [DecidableEq A]
    (bad : A → Prop) (p : I → A → Prop) (imp : ∀ a, bad a → ∃ i, p i a) :
    (Nat.card {a // bad a} : ENNReal) / Nat.card A ≤
      ∑ i, (Nat.card {a // p i a} : ENNReal) / Nat.card A := by
  classical
  simpa only [cardInstance] using ratio_union bad p imp

end ShrincsGolfCandidate.Bgs4.CompactUnion
