import ShrincsGolfCandidate.ShrincsForsAuthStep

/-! The typed address context remains available at successive authentication levels. -/
namespace ShrincsGolfCandidate.ShrincsForsAuthParameters
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64
open ShrincsForsAuthIteration ShrincsForsAuthStep
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

structure Parameters (s : MachineState) (tree : BitVec 36) (leaf : BitVec 9) : Prop where
  layer : s.getMem 16776120#64 = 0
  treeField : s.getMem 16776128#64 = tree.setWidth 64
  typeField : (s.getMem 16776136#64).setWidth 32 = 3
  leafField : (s.getMem 16776136#64 >>> 32).setWidth 32 = leaf.setWidth 32

theorem parameters_next (s : MachineState) (answer : BitVec 256)
    (tree : BitVec 36) (leaf : BitVec 9) (h : Parameters s tree leaf) :
    Parameters (afterIteration s answer) tree leaf := by
  have h1 := ShrincsForsAuthSaved.iteration_saved s answer ⟨1, by decide⟩
  have h2 := ShrincsForsAuthSaved.iteration_saved s answer ⟨2, by decide⟩
  have h3 := ShrincsForsAuthSaved.iteration_saved s answer ⟨3, by decide⟩
  have h4 := ShrincsForsAuthSaved.iteration_saved s answer ⟨3, by decide⟩
  change (afterIteration s answer).getMem 16776120#64 = s.getMem 16776120#64 at h1
  change (afterIteration s answer).getMem 16776128#64 = s.getMem 16776128#64 at h2
  change (afterIteration s answer).getMem 16776136#64 = s.getMem 16776136#64 at h3
  change (afterIteration s answer).getMem 16776136#64 = s.getMem 16776136#64 at h4
  exact ⟨h1.trans h.layer, h2.trans h.treeField, (by rw [h3]; exact h.typeField), (by rw [h4]; exact h.leafField)⟩

theorem step_context (s : MachineState) (tree : BitVec 36) (leaf : BitVec 9)
    (height : BitVec 6) (index : BitVec 19) (h : Parameters s tree leaf)
    (hh : s.getReg .x23 = height.setWidth 64)
    (hi : s.getReg .x14 = index.setWidth 64) :
    Context s tree leaf height (index >>> 1) := by
  refine ⟨h.layer, h.treeField, h.typeField, h.leafField, hh, ?_⟩
  rw [hi, parent_word19]

theorem walk_parameters (hash : Hash) (n : Nat) (s : MachineState)
    (tree : BitVec 36) (leaf : BitVec 9) (h : Parameters s tree leaf) :
    Parameters (evalWithAnswerFn hash (ShrincsForsAuthCost.walk n s)).state tree leaf := by
  induction n generalizing s with
  | zero => simpa [ShrincsForsAuthCost.walk, evalWithAnswerFn_pure] using h
  | succ n ih =>
    simp only [ShrincsForsAuthCost.walk, evalWithAnswerFn_bind,
      evalWithAnswerFn_pure]
    exact ih _ (parameters_next s _ tree leaf h)

theorem walk_index (hash : Hash) (n : Nat) (s : MachineState) (index : BitVec 19)
    (hi : s.getReg .x14 = index.setWidth 64) :
    (evalWithAnswerFn hash (ShrincsForsAuthCost.walk n s)).state.getReg .x14 =
      (index >>> n).setWidth 64 := by
  induction n generalizing s index with
  | zero => simpa [ShrincsForsAuthCost.walk, evalWithAnswerFn_pure] using hi
  | succ n ih =>
    simp only [ShrincsForsAuthCost.walk, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    rw [ih _ (index >>> 1) (index_after s _ index hi)]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight]
    rw [← Nat.shiftRight_add, Nat.add_comm 1 n]

end ShrincsGolfCandidate.ShrincsForsAuthParameters
#print axioms ShrincsGolfCandidate.ShrincsForsAuthParameters.walk_parameters

#print axioms ShrincsGolfCandidate.ShrincsForsAuthParameters.walk_index
