-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Q28
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Wide.Test28
open P512K
theorem hd0 : stD 28 PDW.A91R28.S0 c 0 11 = true := by decide +kernel
theorem hd11 : stD 28 PDW.A91R28.S0 c 11 5 = true := by decide +kernel
theorem hd16 : stD 28 PDW.A91R28.S0 c 16 5 = true := by decide +kernel
theorem hd21 : stD 28 PDW.A91R28.S0 c 21 8 = true := by decide +kernel
end Pair54.Wide.Test28
