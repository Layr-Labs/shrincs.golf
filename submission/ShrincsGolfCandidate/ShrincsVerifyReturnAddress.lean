import ShrincsGolfCandidate.ShrincsHypertreeTerminal

/-! The loop setup leaves the top stack slot unchanged. -/
namespace ShrincsGolfCandidate.ShrincsVerifyReturnAddress
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem setup_saved (s : MachineState) :
    (ShrincsForsLoopSetup.setup.res.toState s).getMem 16777208#64 = s.getMem 16777208#64 := rfl

end ShrincsGolfCandidate.ShrincsVerifyReturnAddress
#print axioms ShrincsGolfCandidate.ShrincsVerifyReturnAddress.setup_saved
