import ShrincsGolfCandidate.ShrincsSignForsSecret
/-! The selected FORS secret's caller before the common PRF helper. -/
namespace ShrincsGolfCandidate.ShrincsSignForsSelectedCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
shrincs_block callHash := pathRun {} ShrincsMachine.signImage 7832 40 5600 ShrincsSignForsSecret.entry
theorem helper_arguments (s : MachineState) :
    (callHash.res.toState s).pc = 7832 ∧
    (callHash.res.toState s).getReg .x2 = 16776128 ∧
    (callHash.res.toState s).getReg .x1 = 5648 ∧
    (callHash.res.toState s).getReg .x10 = 16776176 ∧
    (callHash.res.toState s).getReg .x11 = 128 ∧
    (callHash.res.toState s).getReg .x12 = 16 ∧
    (callHash.res.toState s).getReg .x13 = 1 := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
end ShrincsGolfCandidate.ShrincsSignForsSelectedCall
#print axioms ShrincsGolfCandidate.ShrincsSignForsSelectedCall.helper_arguments
