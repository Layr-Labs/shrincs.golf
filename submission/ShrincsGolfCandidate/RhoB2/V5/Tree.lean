import ShrincsGolfCandidate.RhoB2.V5.LocalModel

/-! Leaf divergence and counts by depth in a V5 owner tree. -/

namespace ShrincsGolfCandidate.RhoB2.V5

open scoped BigOperators
open Finset

theorem sharesPrefix_mono {k j : Nat} {a b : Fin 32}
    (hk : k ≤ j) (hj : j ≤ 5) (h : sharesPrefix j a b) : sharesPrefix k a b := by
  unfold sharesPrefix at h ⊢
  have hsub : 5 - k = (5 - j) + (j - k) := by omega
  rw [hsub, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]


export Bgs4.Ext2899.D180.BgsLocal (sharesPrefix_of_divergesAt_lt not_sharesPrefix_of_divergesAt_gt
  not_divergesAt_of_ne exists_unique_divergesAt card_divergesAt)

theorem sharesPrefix_symm (j : ℕ) (a b : Fin 32) : sharesPrefix j a b ↔ sharesPrefix j b a := by
  unfold sharesPrefix; exact eq_comm

theorem divergesAt_symm (j : Fin 5) (a b : Fin 32) : divergesAt j a b ↔ divergesAt j b a := by
  unfold divergesAt; rw [sharesPrefix_symm, sharesPrefix_symm (j.val + 1)]

theorem not_divergesAt_self (j : Fin 5) (a : Fin 32) : ¬ divergesAt j a a := fun h => h.2 rfl

/-- Partition of ordered distinct leaf pairs by LCA depth: `32 · 2^(4-d)` pairs at depth `d`. -/
theorem off_sum_le (F : Fin 32 → Fin 32 → ℚ) (G : Fin 5 → ℚ)
    (hF : ∀ (ℓ1 ℓ2 : Fin 32) (d : Fin 5), divergesAt d ℓ2 ℓ1 → F ℓ1 ℓ2 ≤ G d) :
    ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, (if ℓ1 = ℓ2 then 0 else F ℓ1 ℓ2) ≤
      32 * ∑ d : Fin 5, (2 : ℚ) ^ (4 - d.val) * G d := by
  have key : ∀ ℓ1 : Fin 32, (∑ ℓ2 : Fin 32, (if ℓ1 = ℓ2 then 0 else F ℓ1 ℓ2)) =
      ∑ d : Fin 5, ∑ ℓ2 : Fin 32, (if divergesAt d ℓ2 ℓ1 then F ℓ1 ℓ2 else 0) := by
    intro ℓ1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ℓ2 _
    by_cases h : ℓ1 = ℓ2
    · subst h; rw [if_pos rfl]
      symm; apply Finset.sum_eq_zero; intro d _
      rw [if_neg (not_divergesAt_self d ℓ1)]
    · rw [if_neg h]
      obtain ⟨d0, hd0, huniq⟩ := exists_unique_divergesAt ℓ1 ℓ2 (Ne.symm h)
      rw [Finset.sum_eq_single d0]
      · rw [if_pos hd0]
      · intro d _ hd; rw [if_neg (fun h' => hd (huniq d h'))]
      · intro h'; exact absurd (Finset.mem_univ d0) h'
  have hcard : ∀ (ℓ1 : Fin 32) (d : Fin 5),
      (∑ ℓ2 : Fin 32, (if divergesAt d ℓ2 ℓ1 then F ℓ1 ℓ2 else 0)) ≤ (2 : ℚ) ^ (4 - d.val) * G d := by
    intro ℓ1 d
    calc (∑ ℓ2 : Fin 32, (if divergesAt d ℓ2 ℓ1 then F ℓ1 ℓ2 else 0))
        ≤ ∑ ℓ2 : Fin 32, (if divergesAt d ℓ2 ℓ1 then G d else 0) := by
          apply Finset.sum_le_sum; intro ℓ2 _
          split_ifs with h
          · exact hF ℓ1 ℓ2 d h
          · exact le_rfl
      _ = (2 : ℚ) ^ (4 - d.val) * G d := by
          rw [← Finset.sum_filter, Finset.sum_const, card_divergesAt, nsmul_eq_mul]
          push_cast; ring
  calc (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, (if ℓ1 = ℓ2 then 0 else F ℓ1 ℓ2))
      = ∑ ℓ1 : Fin 32, ∑ d : Fin 5, ∑ ℓ2 : Fin 32, (if divergesAt d ℓ2 ℓ1 then F ℓ1 ℓ2 else 0) :=
        Finset.sum_congr rfl (fun ℓ1 _ => key ℓ1)
    _ ≤ ∑ _ℓ1 : Fin 32, ∑ d : Fin 5, (2 : ℚ) ^ (4 - d.val) * G d :=
        Finset.sum_le_sum (fun ℓ1 _ => Finset.sum_le_sum (fun d _ => hcard ℓ1 d))
    _ = 32 * ∑ d : Fin 5, (2 : ℚ) ^ (4 - d.val) * G d := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

end ShrincsGolfCandidate.RhoB2.V5
