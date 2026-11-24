import ShrincsGolfCandidate.ShrincsSignWotsSecret
/-! The WOTS signing caller supplies a 16-byte secret to the common PRF helper. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsPrfCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
shrincs_block callHash := pathRun {} ShrincsMachine.signImage 7832 60 6700 ShrincsSignWotsSecret.entry
theorem helper (s : MachineState) : (callHash.res.toState s).pc = 7832 ∧
    (callHash.res.toState s).getReg .x10 = 16777064 ∧
    (callHash.res.toState s).getReg .x11 = 128 ∧ (callHash.res.toState s).getReg .x12 = 16 ∧
    (callHash.res.toState s).getReg .x13 = 1 := ⟨rfl,rfl,rfl,rfl,rfl⟩
end ShrincsGolfCandidate.ShrincsSignWotsPrfCall
#print axioms ShrincsGolfCandidate.ShrincsSignWotsPrfCall.helper
