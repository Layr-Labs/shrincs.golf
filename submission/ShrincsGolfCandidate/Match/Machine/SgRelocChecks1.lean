import ShrincsGolfCandidate.Match.Machine.SgRelocRows
namespace ShrincsGolfCandidate.S2769.Machine.Survive.SgReloc
set_option maxRecDepth 512
set_option maxHeartbeats 3000000
set_option Elab.async false
theorem b2000 : batch 2000 250 = true := by decide +kernel
theorem b2250 : batch 2250 250 = true := by decide +kernel
theorem b2500 : batch 2500 250 = true := by decide +kernel
theorem b2750 : batch 2750 250 = true := by decide +kernel
theorem b3000 : batch 3000 250 = true := by decide +kernel
theorem b3250 : batch 3250 250 = true := by decide +kernel
theorem b3500 : batch 3500 250 = true := by decide +kernel
theorem b3750 : batch 3750 250 = true := by decide +kernel
end ShrincsGolfCandidate.S2769.Machine.Survive.SgReloc
