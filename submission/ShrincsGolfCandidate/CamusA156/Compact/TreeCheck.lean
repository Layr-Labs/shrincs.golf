-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.TreeData

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace Trees
set_option maxRecDepth 160000
set_option maxHeartbeats 20000000
theorem equal1 : expand sym1 0 0 = Setup.pages .top := by
  apply eq_of_beq
  decide +kernel
theorem equal2 : expand sym2 0 0 = later := by
  apply eq_of_beq
  decide +kernel
end Trees
end A156.Compact
