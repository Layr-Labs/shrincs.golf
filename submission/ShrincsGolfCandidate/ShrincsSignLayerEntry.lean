import ShrincsGolfCandidate.ShrincsSignLayerInvariant
import ShrincsGolfCandidate.ShrincsSignPrefixReturn

/-! The FORS prefix establishes the first hypertree layer's invariant. -/
namespace ShrincsGolfCandidate.ShrincsSignLayerEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignPrefixReturn (frame hash_memory)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem leaf_frame (tree : Fin 10) (s : MachineState) :
    ((ShrincsSignForsRecoveryLeaf.frame tree).toState s).getMem 16777208 = s.getMem 16777208 := by
  apply frame
  fin_cases tree <;> rfl

theorem leaf (tree : Fin 10) (s : MachineState) (a : BitVec 256) :
    (ShrincsSignForsRecoveryLeaf.returned tree s a).getMem 16777208 = s.getMem 16777208 := by
  have ho : ((ShrincsSignForsRecoveryLeaf.frame tree).toState s).getReg .x12 = 16775448 := by fin_cases tree <;> rfl
  exact (frame ShrincsSignForsRecoveryLeaf.returnFrame.res (by rfl) _).trans
    ((hash_memory _ a 16775448 ho (by decide) (by decide) (by decide) (by decide)).trans (leaf_frame tree s))

theorem root (hash : Hash) (s : MachineState) (tree : Fin 10) :
    (ShrincsSignForsRecoveryIteration.root hash s tree).getMem 16777208 = s.getMem 16777208 := by
  unfold ShrincsSignForsRecoveryIteration.root
  rw [ShrincsSignAuthHighMemory.epilogue]
  exact (ShrincsSignAuthHighMemory.walk hash 13 _ 16777208 (by decide)).trans
    ((frame ShrincsSignAuthSetup.setup.res (by rfl) _).trans (leaf tree s _))

theorem store (tree : Fin 10) (s : MachineState) :
    ((ShrincsSignForsRecoveryStore.frame tree).toState s).getMem 16777208 = s.getMem 16777208 := by
  apply frame
  fin_cases tree <;> rfl

theorem iteration (hash : Hash) (s : MachineState) (tree : Fin 10) :
    (ShrincsSignForsRecoveryIteration.next hash s tree).getMem 16777208 = s.getMem 16777208 :=
  (store tree _).trans (root hash s tree)

theorem loop (hash : Hash) (n i : Nat) (s : MachineState) :
    (ShrincsSignForsRecoveryLoop.run hash n i s).state.getMem 16777208 = s.getMem 16777208 := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    rw [ShrincsSignForsRecoveryLoop.run]
    split
    · rename_i hi
      exact (ih (i+1) _).trans (iteration hash s ⟨i,hi⟩)
    · rfl

theorem compression (s : MachineState) (a : BitVec 256) :
    (ShrincsSignForsRootCompression.returned s a).getMem 16777208 = s.getMem 16777208 :=
  (frame ShrincsSignForsRootCompression.returnFrame.res (by rfl) _).trans
    ((hash_memory (ShrincsSignForsRootCompression.frame.res.toState s) a 16775448 rfl
      (by decide) (by decide) (by decide) (by decide)).trans
      (frame ShrincsSignForsRootCompression.frame.res (by rfl) s))

theorem return_address (hash : Hash) (s : MachineState) :
    (ShrincsSignForsRecovery.result hash s).getMem 16777208 = 4104 :=
  (compression _ _).trans ((loop hash 10 0 _).trans
    ((frame ShrincsSignForsRecovery.prepare.res (by rfl) _).trans (ShrincsSignPrefixReturn.generated hash s)))

theorem invariant (hash : Hash) (s : MachineState) :
    ShrincsSignLayerInvariant.Invariant 0 (ShrincsSignForsRecovery.result hash s) := by
  refine ⟨?_,ShrincsSignXmssFirstPath.initialized _ _,rfl⟩
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,return_address hash s⟩

end ShrincsGolfCandidate.ShrincsSignLayerEntry
#print axioms ShrincsGolfCandidate.ShrincsSignLayerEntry.return_address
#print axioms ShrincsGolfCandidate.ShrincsSignLayerEntry.invariant
