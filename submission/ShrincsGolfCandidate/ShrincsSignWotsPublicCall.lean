import ShrincsGolfCandidate.ShrincsSignWotsChainHash
/-! Addresses used by the common public-hash helper for one signing chain step. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsPublicCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
shrincs_block callHash := pathRun {} ShrincsMachine.signImage 7832 60 6772 ShrincsSignWotsChainHash.entry
theorem helper (s : MachineState) : (callHash.res.toState s).pc = 7832 ∧
    (callHash.res.toState s).getReg .x10 = 16776344 ∧ (callHash.res.toState s).getReg .x11 = 16777096 ∧
    (callHash.res.toState s).getReg .x12 = 16 ∧ (callHash.res.toState s).getReg .x13 = 0 := ⟨rfl,rfl,rfl,rfl,rfl⟩
end ShrincsGolfCandidate.ShrincsSignWotsPublicCall
#print axioms ShrincsGolfCandidate.ShrincsSignWotsPublicCall.helper
