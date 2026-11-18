import ShrincsGolfCandidate.ShrincsSignTreeCaller

/-! Entry and child-call facts for recursive signing-tree execution. -/
namespace ShrincsGolfCandidate.ShrincsSignTreeEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignTreeCaller (nodeStack childDepth)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem stack_eq (depth : Fin 10) : ShrincsSignXmssDescent.stack depth = nodeStack depth := by
  fin_cases depth <;> rfl

theorem entry_eq (s : MachineState) (depth height : Fin 10) (hp : s.pc = 8512)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (nodeStack depth))
    (hh : s.getReg .x12 = BitVec.ofNat 64 height.val) :
    (ShrincsSignXmssDescent.entry depth height).toState s 8512 = s := by
  have hsp' : s.getReg .x2 = BitVec.ofNat 64 (ShrincsSignXmssDescent.stack depth) := by
    rw [stack_eq]; exact hsp
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hh.symm | exact hsp'.symm | rfl
  · exact hp.symm

theorem left_facts (depth : Fin 10) (height : Fin 9) (s : MachineState) :
    ((ShrincsSignXmssDescent.left depth height).toState s).pc = 8512 ∧
    ((ShrincsSignXmssDescent.left depth height).toState s).getReg .x20 = BitVec.ofNat 64 height.val := by
  fin_cases depth <;> fin_cases height <;> exact ⟨rfl,rfl⟩

theorem left_stack (depth : Fin 10) (height : Fin 9) (hd : depth.val < 9) (s : MachineState) :
    ((ShrincsSignXmssDescent.left depth height).toState s).getReg .x2 =
      BitVec.ofNat 64 (nodeStack (childDepth depth hd)) := by
  rw [(ShrincsSignXmssDescent.child_arguments s depth height).2.2.2.2.1,
    stack_eq, ShrincsSignTreeCaller.child_stack]
  simp only [nodeStack, Nat.add_sub_cancel]

end ShrincsGolfCandidate.ShrincsSignTreeEntry
#print axioms ShrincsGolfCandidate.ShrincsSignTreeEntry.entry_eq
#print axioms ShrincsGolfCandidate.ShrincsSignTreeEntry.left_stack
