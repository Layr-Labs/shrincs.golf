import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SourceRank
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows26

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine
open Memory Memory.L4
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem layer4_live (op : Bool) : LiveColumns op 4 0 caps := by
  refine ⟨⟨⟨d0,by decide,d0_safe,by decide,(d0_header op).1,(d0_header op).2,d0_cells op,d0_spec⟩⟩,?_⟩
  refine ⟨⟨⟨d1,by decide,d1_safe,by decide,(d1_header op).1,(d1_header op).2,d1_cells op,d1_spec⟩⟩,?_⟩
  refine ⟨⟨⟨d2,by decide,d2_safe,by decide,(d2_header op).1,(d2_header op).2,d2_cells op,d2_spec⟩⟩,?_⟩
  refine ⟨⟨⟨d3,by decide,d3_safe,by decide,(d3_header op).1,(d3_header op).2,d3_cells op,d3_spec⟩⟩,?_⟩
  refine ⟨⟨⟨d4,by decide,d4_safe,by decide,(d4_header op).1,(d4_header op).2,d4_cells op,d4_spec⟩⟩,?_⟩
  refine ⟨⟨⟨d5,by decide,d5_safe,by decide,(d5_header op).1,(d5_header op).2,d5_cells op,d5_spec⟩⟩,?_⟩
  refine ⟨⟨⟨d6,by decide,d6_safe,by decide,(d6_header op).1,(d6_header op).2,d6_cells op,d6_spec⟩⟩,?_⟩
  refine ⟨⟨⟨d7,by decide,d7_safe,by decide,(d7_header op).1,(d7_header op).2,d7_cells op,d7_spec⟩⟩,?_⟩
  refine ⟨⟨⟨d8,by decide,d8_safe,by decide,(d8_header op).1,(d8_header op).2,d8_cells op,d8_spec⟩⟩,?_⟩
  refine ⟨⟨⟨d9,by decide,d9_safe,by decide,(d9_header op).1,(d9_header op).2,d9_cells op,d9_spec⟩⟩,?_⟩
  refine ⟨⟨⟨d10,by decide,d10_safe,by decide,(d10_header op).1,(d10_header op).2,d10_cells op,d10_spec⟩⟩,?_⟩
  refine ⟨⟨⟨d11,by decide,d11_safe,by decide,(d11_header op).1,(d11_header op).2,d11_cells op,d11_spec⟩⟩,?_⟩
  refine ⟨⟨⟨d12,by decide,d12_safe,by decide,(d12_header op).1,(d12_header op).2,d12_cells op,d12_spec⟩⟩,?_⟩
  refine ⟨⟨⟨d13,by decide,d13_safe,by decide,(d13_header op).1,(d13_header op).2,d13_cells op,d13_spec⟩⟩,?_⟩
  refine ⟨⟨⟨d14,by decide,d14_safe,by decide,(d14_header op).1,(d14_header op).2,d14_cells op,d14_spec⟩⟩,?_⟩
  refine ⟨⟨⟨d15,by decide,d15_safe,by decide,(d15_header op).1,(d15_header op).2,d15_cells op,d15_spec⟩⟩,?_⟩
  refine ⟨⟨⟨d16,by decide,d16_safe,by decide,(d16_header op).1,(d16_header op).2,d16_cells op,d16_spec⟩⟩,?_⟩
  refine ⟨⟨⟨d17,by decide,d17_safe,by decide,(d17_header op).1,(d17_header op).2,d17_cells op,d17_spec⟩⟩,?_⟩
  refine ⟨⟨⟨d18,by decide,d18_safe,by decide,(d18_header op).1,(d18_header op).2,d18_cells op,d18_spec⟩⟩,?_⟩
  refine ⟨⟨⟨d19,by decide,d19_safe,by decide,(d19_header op).1,(d19_header op).2,d19_cells op,d19_spec⟩⟩,?_⟩
  refine ⟨⟨⟨d20,by decide,d20_safe,by decide,(d20_header op).1,(d20_header op).2,d20_cells op,d20_spec⟩⟩,?_⟩
  refine ⟨⟨⟨d21,by decide,d21_safe,by decide,(d21_header op).1,(d21_header op).2,d21_cells op,d21_spec⟩⟩,?_⟩
  refine ⟨⟨⟨d22,by decide,d22_safe,by decide,(d22_header op).1,(d22_header op).2,d22_cells op,d22_spec⟩⟩,?_⟩
  exact True.intro
#print axioms layer4_live
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine
