import ShrincsGolfCandidate.ShrincsSignForsLeaf
/-! The FORS leaf caller's address and secret payload before the common hash helper. -/
namespace ShrincsGolfCandidate.ShrincsSignForsSecretCall
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsLeaf (stack entry)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

shrincs_block firstCall := pathRun {} ShrincsMachine.signImage 6056 40 5732 (entry 0)
def callHash (depth : Fin 16) : Result :=
  (pathRun {} ShrincsMachine.signImage 6056 40 5732 (entry depth)).getD firstCall.res

theorem computed (depth : Fin 16) :
    pathRun {} ShrincsMachine.signImage 6056 40 5732 (entry depth) = some (callHash depth) := by
  fin_cases depth <;> rfl

theorem helper_arguments (s : MachineState) (depth : Fin 16) :
    ((callHash depth).toState s).pc = 6056 ∧
    ((callHash depth).toState s).getReg .x2 = BitVec.ofNat 64 (stack depth) ∧
    ((callHash depth).toState s).getReg .x1 = 5956 ∧
    ((callHash depth).toState s).getReg .x10 = BitVec.ofNat 64 (stack depth+40) ∧
    ((callHash depth).toState s).getReg .x11 = 128 ∧
    ((callHash depth).toState s).getReg .x12 = 16 ∧
    ((callHash depth).toState s).getReg .x13 = 1 := by
  fin_cases depth <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
end ShrincsGolfCandidate.ShrincsSignForsSecretCall
#print axioms ShrincsGolfCandidate.ShrincsSignForsSecretCall.helper_arguments
