import ShrincsGolfCandidate.ShrincsForsLeafRefinement
import ShrincsGolfCandidate.ShrincsForsRootMemory
import ShrincsGolfCandidate.ShrincsForsDecodedIndices

/-! Every stored FORS root is recovered from the original signature and digest. -/
namespace ShrincsGolfCandidate.ShrincsForsRecoveredRoots
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsForsAuthRoot (inputNode)
open ShrincsForsAuthStep (currentNode)
open ShrincsForsAuthRecovery (publicPrimitives)
open ShrincsForsDecodedIndices (globalBits)
open ShrincsSignatureMemory (forsTree)
open ShrincsForsLoopInvariant (Invariant)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

def node (s : MachineState) (i : Fin 10) : Bytes 16 := inputNode s 16776424 i.val

def expected (hash : Hash) (source : MachineState) (digest : BitVec 256)
    (tree : BitVec 36) (leaf : BitVec 9) (i : Fin 10) : ShrincsSha2.Node :=
  PerfectMerkleTree.climb
    (SLHDSA.forsNodeHash (publicPrimitives hash) ShrincsMachine.publicSeed
      (ShrincsBoundedAddress.address 0 tree 3 leaf 0 0))
    (globalBits digest i).toNat
    ((publicPrimitives hash).F ShrincsMachine.publicSeed
      (ShrincsBoundedAddress.address 0 tree 3 leaf 0 (globalBits digest i)) (forsTree source i).sk)
    (forsTree source i).auth.toList

theorem signature_memory (s source : MachineState) (i : Fin 10)
    (hm : ∀ a : Word, a.toNat < 6000 → s.getMem a = source.getMem a) :
    forsTree s i = forsTree source i := by
  unfold forsTree
  apply congrArg₂ SLHDSA.ForsTreeSigCore.mk
  · apply congrArg ShrincsBytes.unpack
    unfold inputNode
    apply congrArg₂ BitVec.append
    all_goals
      apply hm
      simp only [BitVec.toNat_ofNat]
      apply lt_of_le_of_lt (Nat.mod_le _ _)
      have := i.isLt
      omega
  · apply congrArg Vector.ofFn
    funext j
    apply congrArg ShrincsBytes.unpack
    unfold inputNode
    apply congrArg₂ BitVec.append
    all_goals
      apply hm
      simp only [BitVec.toNat_ofNat]
      apply lt_of_le_of_lt (Nat.mod_le _ _)
      have := i.isLt
      have := j.isLt
      omega

theorem next_position (hash : Hash) (s : MachineState) (i : Fin 10)
    (r : Reg) (hr : r = .x8 ∨ r = .x9) :
    (ShrincsForsTreeAdvance.next hash s i).getReg r = s.getReg r := by
  have ha (t : MachineState) : (ShrincsForsStoreAdvance.advanced t).getReg r = t.getReg r := by
    rcases hr with rfl | rfl <;> rfl
  have hc (t : MachineState) : (ShrincsForsAuthEntry.callAuth.res.toState t).getReg r = t.getReg r := by
    rcases hr with rfl | rfl <;> rfl
  rw [ShrincsForsTreeAdvance.next, ha]
  rcases hr with rfl | rfl
  · have h := ShrincsForsTreeAdvance.returned_register hash s i ⟨11, by decide⟩
    change (ShrincsForsTreeAdvance.returned hash s i).getReg .x8 =
      (ShrincsForsTreeExecution.start hash s i).getReg .x8 at h
    apply h.trans
    rw [ShrincsForsTreeExecution.start, ShrincsForsLeafPreserved.authStart, hc,
      ShrincsForsLeafHelperReturn.returned_tree, ShrincsForsLeafPreserved.called_tree]
  · have h := ShrincsForsTreeAdvance.returned_register hash s i ⟨10, by decide⟩
    change (ShrincsForsTreeAdvance.returned hash s i).getReg .x9 =
      (ShrincsForsTreeExecution.start hash s i).getReg .x9 at h
    apply h.trans
    rw [ShrincsForsTreeExecution.start, ShrincsForsLeafPreserved.authStart, hc,
      ShrincsForsLeafPreserved.returned_leaf, ShrincsForsLeafPreserved.called_leaf]

theorem next_previous (hash : Hash) (s : MachineState) (i j : Fin 10)
    (hp : s.getReg .x22 = BitVec.ofNat 64 (16776431+16*i.val)) (hj : j.val < i.val) :
    node (ShrincsForsTreeAdvance.next hash s i) j = node s j := by
  have hm (off : Nat) (hoff : off = 0 ∨ off = 8) :
      (ShrincsForsTreeAdvance.next hash s i).getMem (BitVec.ofNat 64 (16776424+16*j.val+off)) =
        s.getMem (BitVec.ofNat 64 (16776424+16*j.val+off)) := by
    have hji := j.isLt
    have hii := i.isLt
    apply ShrincsForsRootMemory.next_other hash s i _ hp
    · simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    all_goals
      intro he
      have hn := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat] at hn
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hn
      omega
  exact congrArg₂ BitVec.append (hm 8 (Or.inr rfl)) (hm 0 (Or.inl rfl))

theorem next_node (hash : Hash) (s source : MachineState) (digest : BitVec 256)
    (tree : BitVec 36) (leaf : BitVec 9) (i : Fin 10)
    (hp : s.getReg .x22 = BitVec.ofNat 64 (16776431+16*i.val))
    (ht : s.getReg .x8 = tree.setWidth 64) (hl : s.getReg .x9 = leaf.setWidth 64)
    (hi : ShrincsForsLeafCall.globalIndex s i = (globalBits digest i).setWidth 64)
    (hm : ∀ a : Word, a.toNat < 6000 → s.getMem a = source.getMem a) :
    ShrincsBytes.unpack (node (ShrincsForsTreeAdvance.next hash s i) i) =
      expected hash source digest tree leaf i := by
  have h := (congrArg ShrincsBytes.unpack (ShrincsForsTreeAdvance.next_root hash s i hp)).trans
    (ShrincsForsLeafRefinement.tree_root hash s i tree leaf (globalBits digest i) ht hl hi)
  rw [signature_memory s source i hm] at h
  exact h

structure Values (hash : Hash) (source : MachineState) (digest : BitVec 256)
    (tree : BitVec 36) (leaf : BitVec 9) (n : Nat) (s : MachineState) : Prop where
  machine : Invariant n s
  treeReg : s.getReg .x8 = tree.setWidth 64
  leafReg : s.getReg .x9 = leaf.setWidth 64
  indices : ∀ j, ShrincsForsLeafCall.globalIndex s j = (globalBits digest j).setWidth 64
  input : ∀ a : Word, a.toNat < 6000 → s.getMem a = source.getMem a
  nodes : ∀ j : Fin 10, j.val < n →
    ShrincsBytes.unpack (node s j) = expected hash source digest tree leaf j

theorem next_values (hash : Hash) (source : MachineState) (digest : BitVec 256)
    (tree : BitVec 36) (leaf : BitVec 9) (s : MachineState) (i : Fin 10)
    (h : Values hash source digest tree leaf i.val s) :
    Values hash source digest tree leaf (i.val+1) (ShrincsForsTreeAdvance.next hash s i) := by
  refine ⟨ShrincsForsLoopInvariant.next_invariant hash s i h.machine,
    (next_position hash s i .x8 (Or.inl rfl)).trans h.treeReg,
    (next_position hash s i .x9 (Or.inr rfl)).trans h.leafReg, ?_, ?_, ?_⟩
  · intro j
    exact (ShrincsForsIndicesMemory.globalIndex_preserved s _
      (ShrincsForsIndicesMemory.next hash s i h.machine.rootPointer) j).trans (h.indices j)
  · intro a ha
    exact (ShrincsForsInputMemory.next_input hash s i h.machine.rootPointer a ha).trans (h.input a ha)
  · intro j hj
    by_cases he : j.val = i.val
    · have hji : j = i := Fin.ext he
      subst j
      exact next_node hash s source digest tree leaf i h.machine.rootPointer h.treeReg h.leafReg
        (h.indices i) h.input
    · rw [next_previous hash s i j h.machine.rootPointer (by omega)]
      exact h.nodes j (by omega)

theorem loop_values (hash : Hash) (source : MachineState) (digest : BitVec 256)
    (tree : BitVec 36) (leaf : BitVec 9) (n i : Nat) (s : MachineState)
    (hn : i+n ≤ 10) (hs : Values hash source digest tree leaf i s) :
    Values hash source digest tree leaf (i+n) (ShrincsForsLoopExecution.run hash n i s).state := by
  induction n generalizing i s with
  | zero => simpa only [ShrincsForsLoopExecution.run, Nat.add_zero] using hs
  | succ n ih =>
      have hi : i < 10 := by omega
      rw [ShrincsForsLoopExecution.run, dif_pos hi]
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        ih (i+1) _ (by omega) (next_values hash source digest tree leaf s ⟨i, hi⟩ hs)

theorem all_roots (hash : Hash) (source s : MachineState) (digest : BitVec 256)
    (tree : BitVec 36) (leaf : BitVec 9) (hs : Invariant 0 s)
    (ht : s.getReg .x8 = tree.setWidth 64) (hl : s.getReg .x9 = leaf.setWidth 64)
    (hi : ∀ j, ShrincsForsLeafCall.globalIndex s j = (globalBits digest j).setWidth 64)
    (hm : ∀ a : Word, a.toNat < 6000 → s.getMem a = source.getMem a) (j : Fin 10) :
    ShrincsBytes.unpack (node (ShrincsForsLoopExecution.run hash 10 0 s).state j) =
      expected hash source digest tree leaf j := by
  have initial : Values hash source digest tree leaf 0 s :=
    ⟨hs, ht, hl, hi, hm, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  exact (loop_values hash source digest tree leaf 10 0 s (by decide) initial).nodes j j.isLt

end ShrincsGolfCandidate.ShrincsForsRecoveredRoots
#print axioms ShrincsGolfCandidate.ShrincsForsRecoveredRoots.all_roots
