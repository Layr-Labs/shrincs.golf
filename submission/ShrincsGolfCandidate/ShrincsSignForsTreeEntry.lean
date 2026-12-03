import ShrincsGolfCandidate.ShrincsSignForsTreeCaller

/-! Entry and child-call facts for recursive signing-tree execution. -/
namespace ShrincsGolfCandidate.ShrincsSignForsTreeEntry
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsTreeCaller (nodeStack childDepth)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem stack_eq (depth : Fin 16) : ShrincsSignForsDescent.nodeStack depth = nodeStack depth := by
  fin_cases depth <;> rfl

theorem entry_eq (s : MachineState) (depth height : Fin 16) (hp : s.pc = 6000)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (nodeStack depth))
    (hh : s.getReg .x12 = BitVec.ofNat 64 height.val) :
    (ShrincsSignForsDescent.entry depth height).toState s 6000 = s := by
  have hsp' : s.getReg .x2 = BitVec.ofNat 64 (ShrincsSignForsDescent.nodeStack depth) := by
    rw [stack_eq]; exact hsp
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hh.symm | exact hsp'.symm | rfl
  · exact hp.symm

theorem left_facts (depth : Fin 16) (height : Fin 15) (s : MachineState) :
    ((ShrincsSignForsDescent.left depth height).toState s).pc = 6000 ∧
    ((ShrincsSignForsDescent.left depth height).toState s).getReg .x20 = BitVec.ofNat 64 height.val := by
  fin_cases depth <;> fin_cases height <;> exact ⟨rfl,rfl⟩

theorem left_stack (depth : Fin 16) (height : Fin 15) (hd : depth.val < 15) (s : MachineState) :
    ((ShrincsSignForsDescent.left depth height).toState s).getReg .x2 =
      BitVec.ofNat 64 (nodeStack (childDepth depth hd)) := by
  rw [(ShrincsSignForsDescent.child_arguments s depth height).2.2.2.2.2.1,
    stack_eq, ShrincsSignForsTreeCaller.child_stack]
  simp only [nodeStack, Nat.add_sub_cancel]

theorem leaf_entry_eq (s : MachineState) (depth : Fin 16) (hp : s.pc = 6000)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (nodeStack depth)) (hh : s.getReg .x12 = 0) :
    (ShrincsSignForsLeaf.entry depth).toState s 6000 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hh.symm | exact hsp.symm | rfl
  · exact hp.symm

end ShrincsGolfCandidate.ShrincsSignForsTreeEntry
#print axioms ShrincsGolfCandidate.ShrincsSignForsTreeEntry.entry_eq
#print axioms ShrincsGolfCandidate.ShrincsSignForsTreeEntry.left_stack
