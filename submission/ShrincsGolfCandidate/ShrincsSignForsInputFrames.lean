import ShrincsGolfCandidate.ShrincsSignForsTreeCaller
import ShrincsGolfCandidate.ShrincsForsAuthInputMemory
/-! Signing FORS recursion preserves the original input buffers. -/
namespace ShrincsGolfCandidate.ShrincsSignForsInputFrames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsLeaf (stack)
open ShrincsForsAuthInputMemory (preserves_input)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem secret_frame (depth : Fin 13) (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    ((ShrincsSignForsLeaf.secretFrame depth).toState s).getMem addr = s.getMem addr := by
  apply preserves_input _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem leaf_frame (depth : Fin 13) (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    ((ShrincsSignForsLeaf.leafFrame depth).toState s).getMem addr = s.getMem addr := by
  apply preserves_input _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem return_frame (depth : Fin 13) (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    ((ShrincsSignForsLeaf.returnFrame depth).toState s).getMem addr = s.getMem addr := by
  apply preserves_input _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem pair_frame (depth : Fin 13) (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    ((ShrincsSignForsPair.frame depth).toState s).getMem addr = s.getMem addr := by
  apply preserves_input _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem descent (depth : Fin 13) (height : Fin 12) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 6000) :
    ((ShrincsSignForsDescent.left depth height).toState s).getMem addr = s.getMem addr := by
  apply preserves_input _ _ s addr ha
  fin_cases depth <;> fin_cases height <;> shrincs_eval

theorem hash_saved (depth : Fin 13) (s : MachineState) (a : BitVec 256) (addr : Word)
    (ha : addr.toNat < 6000)
    (hout : s.getReg .x12 = BitVec.ofNat 64 (stack depth-680)) :
    (writeHash s a).getMem addr = s.getMem addr := by
  have ne (w : Word) (hw : 6000 ≤ w.toNat) : addr ≠ w := by
    intro he
    subst addr
    omega
  simp only [writeHash, MachineState.writeWords, MachineState.getMem_setPC, hout]
  have h0 : addr ≠ BitVec.ofNat 64 (stack depth-680) := ne _ (by fin_cases depth <;> decide)
  have h1 : addr ≠ BitVec.ofNat 64 (stack depth-680) + 8 := ne _ (by fin_cases depth <;> decide)
  have h2 : addr ≠ BitVec.ofNat 64 (stack depth-680) + 8 + 8 := ne _ (by fin_cases depth <;> decide)
  have h3 : addr ≠ BitVec.ofNat 64 (stack depth-680) + 8 + 8 + 8 := ne _ (by fin_cases depth <;> decide)
  simp only [MachineState.getMem_setMem_ne h3, MachineState.getMem_setMem_ne h2,
    MachineState.getMem_setMem_ne h1, MachineState.getMem_setMem_ne h0]

theorem first_saved (hash : Hash) (depth : Fin 13) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 6000) :
    (ShrincsSignForsLeaf.afterFirst hash depth s).getMem addr = s.getMem addr :=
  (hash_saved depth _ _ addr ha (by fin_cases depth <;> rfl)).trans (secret_frame depth s addr ha)

theorem second_saved (hash : Hash) (depth : Fin 13) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 6000) :
    (ShrincsSignForsLeaf.afterSecond hash depth s).getMem addr = s.getMem addr :=
  (hash_saved depth _ _ addr ha (by fin_cases depth <;> rfl)).trans
    ((leaf_frame depth _ addr ha).trans (first_saved hash depth s addr ha))

theorem leaf (hash : Hash) (depth : Fin 13) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 6000) :
    (ShrincsSignForsLeaf.result hash depth s).getMem addr = s.getMem addr :=
  (ShrincsSignForsMemory.epilogue_memory _ addr).trans
    ((return_frame depth _ addr ha).trans (second_saved hash depth s addr ha))

theorem pair_hashed (hash : Hash) (depth : Fin 13) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 6000) :
    (ShrincsSignForsPair.afterHash hash depth s).getMem addr = s.getMem addr :=
  (hash_saved depth _ _ addr ha (by fin_cases depth <;> rfl)).trans (pair_frame depth s addr ha)

theorem pair (hash : Hash) (depth : Fin 13) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 6000) :
    (ShrincsSignForsPair.result hash depth s).getMem addr = s.getMem addr :=
  (ShrincsSignForsMemory.epilogue_memory _ addr).trans
    ((return_frame depth _ addr ha).trans (pair_hashed hash depth s addr ha))

theorem tree (hash : Hash) (n : Nat) (depth : Fin 13) (s : MachineState)
    (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsSignForsTreeCaller.run hash n depth s).getMem addr = s.getMem addr := by
  induction n generalizing depth s with
  | zero => exact leaf hash depth s addr ha
  | succ n ih =>
    by_cases h : n < 12 ∧ depth.val < 12
    · rw [ShrincsSignForsTreeCaller.run, dif_pos h, pair hash depth _ addr ha,
        ih, ShrincsSignForsRightCall.memory_preserved, ih, descent depth ⟨n,h.1⟩ s addr ha]
    · rw [ShrincsSignForsTreeCaller.run, dif_neg h]

end ShrincsGolfCandidate.ShrincsSignForsInputFrames
#print axioms ShrincsGolfCandidate.ShrincsSignForsInputFrames.tree
