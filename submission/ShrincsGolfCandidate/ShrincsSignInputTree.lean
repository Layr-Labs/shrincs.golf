import ShrincsGolfCandidate.ShrincsSignInputLeaves
import ShrincsGolfCandidate.ShrincsSignTreeCaller
import ShrincsGolfCandidate.ShrincsSignRootExecution

/-! The initial signing XMSS tree preserves the contract input buffers. -/
namespace ShrincsGolfCandidate.ShrincsSignInputTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignSecretHelper (stack)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem helper_saved (depth : Fin 10) (s : MachineState) (a : BitVec 256) (addr : Word)
    (ha : addr.toNat < 6000) :
    (ShrincsSignPairHelper.returned depth s a).getMem addr = s.getMem addr := by
  have hout : ((ShrincsSignPairHelper.frame depth).toState s).getReg .x12 =
      BitVec.ofNat 64 (stack depth-680) := by fin_cases depth <;> rfl
  exact (ShrincsSignInputFrames.pair_return depth _ addr ha).trans
    ((ShrincsSignInputFrames.hash_saved depth _ a addr ha hout).trans (ShrincsSignInputFrames.pair_frame depth s addr ha))

theorem hashed_saved (hash : Hash) (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 6000) :
    (ShrincsSignPairExecution.hashed hash depth s).getMem addr = s.getMem addr :=
  (helper_saved depth _ _ addr ha).trans (ShrincsSignInputFrames.pair_call depth s addr ha)

theorem result_saved (hash : Hash) (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 6000) :
    (ShrincsSignPairExecution.result hash depth s).getMem addr = s.getMem addr :=
  (ShrincsSignInputFrames.epilogue _ addr).trans (hashed_saved hash depth s addr ha)

theorem tree (hash : Hash) (n : Nat) (depth : Fin 10) (s : MachineState)
    (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsSignTreeCaller.run hash n depth s).getMem addr = s.getMem addr := by
  induction n generalizing depth s with
  | zero => exact ShrincsSignInputLeaves.ancestor hash depth s addr ha
  | succ n ih =>
    by_cases h : n < 9 ∧ depth.val < 9
    · rw [ShrincsSignTreeCaller.run, dif_pos h, result_saved hash depth _ addr ha,
        ih, ShrincsSignXmssRightCall.memory_preserved, ih,
        ShrincsSignInputFrames.descent depth ⟨n, h.1⟩ s addr ha]
    · rw [ShrincsSignTreeCaller.run, dif_neg h]

theorem setup (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsSignEntry.setup.res.toState s).getMem addr = s.getMem addr :=
  ShrincsSignEntry.input_memory s addr (by omega)

theorem root (hash : Hash) (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsSignRootExecution.result hash s).getMem addr = s.getMem addr :=
  (tree hash 9 0 _ addr ha).trans (setup s addr ha)

end ShrincsGolfCandidate.ShrincsSignInputTree
#print axioms ShrincsGolfCandidate.ShrincsSignInputTree.root
