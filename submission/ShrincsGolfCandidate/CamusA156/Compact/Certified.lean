-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Caller

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000
namespace A156.Shrink.Witness
open A156.Sign ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64

theorem ready : bundle.ready 6 = true := by decide +kernel
theorem width : bundle.newCode.length = 14355 := by decide +kernel
theorem decoded : decodes bundle.newCode = true := by decide +kernel

end A156.Shrink.Witness
