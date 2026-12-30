import ShrincsGolfCandidate.Match.Machine.SgRelocRows
namespace ShrincsGolfCandidate.S2769.Machine.Survive.SgReloc
set_option maxRecDepth 512
set_option maxHeartbeats 3000000
set_option Elab.async false
theorem b6000 : batch 6000 250 = true := by decide +kernel
theorem b6250 : batch 6250 250 = true := by decide +kernel
theorem b6500 : batch 6500 250 = true := by decide +kernel
theorem b6750 : batch 6750 250 = true := by decide +kernel
theorem b7000 : batch 7000 250 = true := by decide +kernel
theorem b7250 : batch 7250 250 = true := by decide +kernel
theorem b7500 : batch 7500 250 = true := by decide +kernel
theorem b7750 : batch 7750 91 = true := by decide +kernel
end ShrincsGolfCandidate.S2769.Machine.Survive.SgReloc
