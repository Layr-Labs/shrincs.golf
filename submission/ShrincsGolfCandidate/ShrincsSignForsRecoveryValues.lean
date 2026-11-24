import ShrincsGolfCandidate.ShrincsSignForsRecoveryStores
import ShrincsGolfCandidate.ShrincsSignForsRecoveryTreeValue
import ShrincsGolfCandidate.ShrincsForsRefinement
/-! The signer recovers all ten FORS roots from its generated signature and digest. -/
namespace ShrincsGolfCandidate.ShrincsSignForsRecoveryValues
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsSignForsRecoveryIteration (Invariant next root start)
open ShrincsForsRecoveredRoots (node expected)
open ShrincsSignForsDecodeSelection (localIndex)
open ShrincsForsDecodedIndices (globalBits)
open ShrincsSignForsRecoveryStores (next_mem protectedWord)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

theorem next_position (hash : Hash) (s : MachineState) (i : Fin 10) :
    (next hash s i).getReg .x8 = s.getReg .x8 ∧ (next hash s i).getReg .x9 = s.getReg .x9 := by
  have store (j : Fin 10) (t : MachineState) :
      ((ShrincsSignForsRecoveryStore.frame j).toState t).getReg .x8 = t.getReg .x8 ∧
      ((ShrincsSignForsRecoveryStore.frame j).toState t).getReg .x9 = t.getReg .x9 := by
    fin_cases j <;> exact ⟨rfl,rfl⟩
  have h := store i (root hash s i)
  have ht := ShrincsSignForsRecoveryIteration.root_register hash s i ⟨11,by decide⟩
  have hl := ShrincsSignForsRecoveryIteration.root_register hash s i ⟨10,by decide⟩
  rw [show ShrincsSignAuthExit.savedReg ⟨11, by decide⟩ = .x8 from rfl] at ht
  rw [show ShrincsSignAuthExit.savedReg ⟨10, by decide⟩ = .x9 from rfl] at hl
  have hf := ShrincsSignForsRecoveryArguments.fields i s (ShrincsSignForsRecoveryIteration.answer hash s i)
  exact ⟨h.1.trans (ht.trans hf.2.2.2.2.2.1), h.2.trans (hl.trans hf.2.2.2.2.2.2)⟩

theorem local_preserved (hash : Hash) (s : MachineState) (i j : Fin 10) :
    localIndex (next hash s i) j = localIndex s j := by
  rw [ShrincsSignForsDecodeSelection.local_word, ShrincsSignForsDecodeSelection.local_word]
  apply congrArg (fun w : Word => w.extractLsb' (32*(j.val%2)) 32)
  apply next_mem
  right; left
  have hj := j.isLt
  change 16776208 ≤ (BitVec.ofNat 64 (16776208+8*(j.val/2))).toNat ∧ _
  simp only [ShrincsSignForsDecodeSelection.address, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16776208+8*(j.val/2) < 2^64)]
  omega

theorem prior (hash : Hash) (s : MachineState) (i j : Fin 10) (h : j.val < i.val) :
    node (next hash s i) j = node s j := by
  have hm (b : Nat) (hb : 16776424 ≤ b ∧ b < 16776424+16*i.val) :
      (next hash s i).getMem (BitVec.ofNat 64 b) = s.getMem (BitVec.ofNat 64 b) := by
    have hi := i.isLt
    have hn : (BitVec.ofNat 64 b).toNat = b := Nat.mod_eq_of_lt (by omega)
    exact next_mem hash s i _ (Or.inr (Or.inr (by rwa [hn])))
  exact congrArg₂ BitVec.append (hm (16776424+16*j.val+8) (by omega)) (hm (16776424+16*j.val) (by omega))

structure Values (hash : Hash) (input : MachineState) (d : BitVec 256) (tree : BitVec 36) (leaf : BitVec 9)
    (i : Nat) (s : MachineState) : Prop where
  machine : Invariant i s
  treeReg : s.getReg .x8 = tree.setWidth 64
  leafReg : s.getReg .x9 = leaf.setWidth 64
  localIndices : ∀ j, localIndex s j = ShrincsForsIndices.indexBits d j
  signature : ∀ a : Word, a.toNat < 6000 → s.getMem a = input.getMem a
  roots : ∀ j : Fin 10, j.val < i → ShrincsBytes.unpack (node s j) = expected hash input d tree leaf j

theorem next_values (hash : Hash) (input : MachineState) (d : BitVec 256) (tree : BitVec 36) (leaf : BitVec 9)
    (i : Fin 10) (s : MachineState) (h : Values hash input d tree leaf i.val s) :
    Values hash input d tree leaf (i.val+1) (next hash s i) := by
  refine ⟨ShrincsSignForsRecoveryIteration.next_invariant hash s i,
    (next_position hash s i).1.trans h.treeReg, (next_position hash s i).2.trans h.leafReg,
    fun j => (local_preserved hash s i j).trans (h.localIndices j),
    fun a ha => (next_mem hash s i a (Or.inl ha)).trans (h.signature a ha), ?_⟩
  intro j hj
  by_cases he : j.val < i.val
  · exact (congrArg ShrincsBytes.unpack (prior hash s i j he)).trans (h.roots j he)
  · have hji : j = i := Fin.ext (by omega)
    subst j
    have hnode := ShrincsSignForsRecoveryTreeValue.tree_root hash s i tree leaf (globalBits d i) h.treeReg h.leafReg
      (ShrincsSignForsRecoveryArguments.global s i d h.machine.indexBase (h.localIndices i))
    rw [ShrincsForsRecoveredRoots.signature_memory s input i h.signature] at hnode
    exact (congrArg ShrincsBytes.unpack (ShrincsSignForsRecoveryStores.stored hash i s)).trans hnode

theorem loop_values (hash : Hash) (input : MachineState) (d : BitVec 256) (tree : BitVec 36) (leaf : BitVec 9)
    (n i : Nat) (s : MachineState) (hn : i+n ≤ 10) (h : Values hash input d tree leaf i s) :
    Values hash input d tree leaf (i+n) (ShrincsSignForsRecoveryLoop.run hash n i s).state := by
  induction n generalizing i s with
  | zero => simpa only [ShrincsSignForsRecoveryLoop.run,Nat.add_zero] using h
  | succ n ih =>
    have hi : i < 10 := by omega
    rw [ShrincsSignForsRecoveryLoop.run_succ hash n i s hi]
    have hv := ih (i+1) (next hash s ⟨i,hi⟩) (by omega) (next_values hash input d tree leaf ⟨i,hi⟩ s h)
    simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hv

theorem recovery_values (hash : Hash) (source : MachineState) (d : BitVec 256) (tree : BitVec 36) (leaf : BitVec 9)
    (ht : source.getReg .x8 = tree.setWidth 64) (hl : source.getReg .x9 = leaf.setWidth 64)
    (hindices : ∀ j, localIndex source j = ShrincsForsIndices.indexBits d j) :
    Values hash source d tree leaf 10 (ShrincsSignForsRecovery.recovery hash source).state := by
  apply loop_values hash source d tree leaf 10 0 _ (by decide)
  exact ⟨ShrincsSignForsRecovery.initialized source, ht, hl, hindices, fun _ _ => rfl, fun j h => (Nat.not_lt_zero j.val h).elim⟩

end ShrincsGolfCandidate.ShrincsSignForsRecoveryValues
#print axioms ShrincsGolfCandidate.ShrincsSignForsRecoveryValues.recovery_values
