-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.DPPlan

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace DP
set_option maxRecDepth 140000
set_option maxHeartbeats 26000000
theorem equal : dataCheck 0 plan = true := by decide +kernel
end DP
end A156.Compact
