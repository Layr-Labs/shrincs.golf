-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.R9BindRaw
import ShrincsGolfCandidate.S54W.Last
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Window
theorem edgeCut2 : termCut 2 PDW.A91R2.S12 = true := by decide +kernel
theorem edgeCut14 : termCut 14 PDW.A91R14.S12 = true := by decide +kernel
theorem edgeCut28 : termCut 28 PDW.A91R28.S12 = true := by decide +kernel
end Pair54.Window
