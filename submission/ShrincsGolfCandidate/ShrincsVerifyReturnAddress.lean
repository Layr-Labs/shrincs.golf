import ShrincsGolfCandidate.ShrincsHypertreeTerminal

/-! The verifier halts directly; no return address is saved at startup. -/
namespace ShrincsGolfCandidate.ShrincsVerifyReturnAddress
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

end ShrincsGolfCandidate.ShrincsVerifyReturnAddress
