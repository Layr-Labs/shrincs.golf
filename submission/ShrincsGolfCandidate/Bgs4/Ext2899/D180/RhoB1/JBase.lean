import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.JBridge5
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.Assemble2

/-!
# RHO-B1 · `J`: dead pair states give a zero `J` leaf (needed to split `jTop` into slices)
Kernel-checked, standard axioms only.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

open ShrincsGolfCandidate.Bgs4.Ext2899.D180 ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal

attribute [local irreducible] XB XH

theorem conv_zero_l (q : Nat × Nat) : conv (0, 0) q = (0, 0) := by
  simp only [conv, blk_zero, zero_mul, add_zero, Finset.sum_const_zero]

theorem conv_zero_r (p : Nat × Nat) : conv p (0, 0) = (0, 0) := by
  simp only [conv, blk_zero, mul_zero, add_zero, zero_mul, Finset.sum_const_zero]

theorem sg_zero2 (s : Bool) : sg s (0, 0) = (0, 0) := by cases s <;> rfl

theorem leafJ_zero (d : Nat) (st : PSt) (h : st.am = 0 ∨ st.e1 = 0 ∨ st.e2 = 0) : leafJ d st = (0, 0) := by
  unfold leafJ
  rw [jComb_eq]
  rcases h with h | h | h
  · rw [dfs1_zero leafH leafH_zero (rows (d + 1) (5 - d)) (d + 1) ⟨st.am, st.e1, st.D, 0, true⟩ (Or.inl h),
      conv_zero_l, sg_zero2]
  · rw [dfs1_zero leafH leafH_zero (rows (d + 1) (5 - d)) (d + 1) ⟨st.am, st.e1, st.D, 0, true⟩ (Or.inr h),
      conv_zero_l, sg_zero2]
  · rw [dfs1_zero leafH leafH_zero (rows (d + 1) (5 - d)) (d + 1) ⟨st.am, st.e2, 0, 0, true⟩ (Or.inr h),
      conv_zero_r, sg_zero2]

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
