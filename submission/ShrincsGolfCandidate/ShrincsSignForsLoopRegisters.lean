import ShrincsGolfCandidate.ShrincsSignForsSiblingStore
import ShrincsGolfCandidate.ShrincsSignForsSecret
import ShrincsGolfCandidate.ShrincsSignForsSecretStore

/-! Signing context preserved while storing authentication nodes and computing FORS secrets. -/
namespace ShrincsGolfCandidate.ShrincsSignForsLoopRegisters
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def reg (i : Fin 9) : Reg :=
  match i.val with
  | 0 => .x8
  | 1 => .x9
  | 2 => .x19
  | 3 => .x21
  | 4 => .x22
  | 5 => .x24
  | 6 => .x25
  | 7 => .x26
  | _ => .x27

private theorem store_x8 (tree : Fin 10) (height : Fin 13) (s : MachineState) :
    ((ShrincsSignForsSiblingStore.frame tree height).toState s).getReg .x8 = s.getReg .x8 := by
  fin_cases tree <;> fin_cases height <;> rfl

private theorem store_x9 (tree : Fin 10) (height : Fin 13) (s : MachineState) :
    ((ShrincsSignForsSiblingStore.frame tree height).toState s).getReg .x9 = s.getReg .x9 := by
  fin_cases tree <;> fin_cases height <;> rfl

private theorem store_x19 (tree : Fin 10) (height : Fin 13) (s : MachineState) :
    ((ShrincsSignForsSiblingStore.frame tree height).toState s).getReg .x19 = s.getReg .x19 := by
  fin_cases tree <;> fin_cases height <;> rfl

private theorem store_x21 (tree : Fin 10) (height : Fin 13) (s : MachineState) :
    ((ShrincsSignForsSiblingStore.frame tree height).toState s).getReg .x21 = s.getReg .x21 := by
  fin_cases tree <;> fin_cases height <;> rfl

private theorem store_x22 (tree : Fin 10) (height : Fin 13) (s : MachineState) :
    ((ShrincsSignForsSiblingStore.frame tree height).toState s).getReg .x22 = s.getReg .x22 := by
  fin_cases tree <;> fin_cases height <;> rfl

private theorem store_x24 (tree : Fin 10) (height : Fin 13) (s : MachineState) :
    ((ShrincsSignForsSiblingStore.frame tree height).toState s).getReg .x24 = s.getReg .x24 := by
  fin_cases tree <;> fin_cases height <;> rfl

private theorem store_x25 (tree : Fin 10) (height : Fin 13) (s : MachineState) :
    ((ShrincsSignForsSiblingStore.frame tree height).toState s).getReg .x25 = s.getReg .x25 := by
  fin_cases tree <;> fin_cases height <;> rfl

private theorem store_x26 (tree : Fin 10) (height : Fin 13) (s : MachineState) :
    ((ShrincsSignForsSiblingStore.frame tree height).toState s).getReg .x26 = s.getReg .x26 := by
  fin_cases tree <;> fin_cases height <;> rfl

private theorem store_x27 (tree : Fin 10) (height : Fin 13) (s : MachineState) :
    ((ShrincsSignForsSiblingStore.frame tree height).toState s).getReg .x27 = s.getReg .x27 := by
  fin_cases tree <;> fin_cases height <;> rfl

theorem store (tree : Fin 10) (height : Fin 13) (s : MachineState) (i : Fin 9) :
    ((ShrincsSignForsSiblingStore.frame tree height).toState s).getReg (reg i) = s.getReg (reg i) := by
  fin_cases i
  · exact store_x8 tree height s
  · exact store_x9 tree height s
  · exact store_x19 tree height s
  · exact store_x21 tree height s
  · exact store_x22 tree height s
  · exact store_x24 tree height s
  · exact store_x25 tree height s
  · exact store_x26 tree height s
  · exact store_x27 tree height s

theorem secret (s : MachineState) (answer : BitVec 256) (i : Fin 9)
    (hkind : s.getReg .x24 = 6) :
    (ShrincsSignForsSecret.returned s answer).getReg (reg i) = s.getReg (reg i) := by
  fin_cases i <;> first | rfl | exact hkind.symm

theorem secret_store_context (tree : Fin 10) (s : MachineState) :
    ((ShrincsSignForsSecretStore.frame tree).toState s).getReg .x8 = s.getReg .x8 ∧
    ((ShrincsSignForsSecretStore.frame tree).toState s).getReg .x9 = s.getReg .x9 := by
  fin_cases tree <;> exact ⟨rfl,rfl⟩

end ShrincsGolfCandidate.ShrincsSignForsLoopRegisters
#print axioms ShrincsGolfCandidate.ShrincsSignForsLoopRegisters.store
#print axioms ShrincsGolfCandidate.ShrincsSignForsLoopRegisters.secret
