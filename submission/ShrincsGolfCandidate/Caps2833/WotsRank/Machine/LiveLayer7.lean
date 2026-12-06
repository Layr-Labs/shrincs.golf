import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SourceRank
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows41
import ShrincsGolfCandidate.Caps2833.Logical.Digits
import ShrincsGolfCandidate.Caps2833.WotsRank.Layers
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.LiveLayer0
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.LiveLayer1
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.LiveLayer2
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.LiveLayer3
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.LiveLayer4
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.LiveLayer5
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.LiveLayer6

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine
open Memory Memory.L7
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem layer7_live (op : Bool) : LiveColumns op 7 0 caps := by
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
  exact True.intro
#print axioms layer7_live
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.LayerContract
open ShrincsGolfCandidate.Caps2833.Logical
open ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
def index (short : Bool) (k : Fin 4) := (if short then 4 else 0)+k.val
theorem metadata (op short : Bool) (k : Fin 4) :
    let l:=index short k
    let z:=params short k.val
    LayerHeader op l z.caps.length z.weight z.words (z.words*z.divisor) ∧
    LiveColumns op l 0 z.caps ∧ ways z.caps z.weight=z.words := by
  cases short <;> fin_cases k
  · exact ⟨L0.header op,layer0_live op,layerCount0⟩
  · exact ⟨L1.header op,layer1_live op,layerCount1⟩
  · exact ⟨L2.header op,layer2_live op,layerCount2⟩
  · exact ⟨L3.header op,layer3_live op,layerCount3⟩
  · exact ⟨L4.header op,layer4_live op,layerCount4⟩
  · exact ⟨L5.header op,layer5_live op,layerCount5⟩
  · exact ⟨L6.header op,layer6_live op,layerCount6⟩
  · exact ⟨L7.header op,layer7_live op,layerCount7⟩
theorem bounds (short : Bool) (k : Fin 4) :
    let z:=params short k.val
    index short k<8 ∧ z.caps.length≤23 ∧ 2<z.caps.length ∧ z.weight<2048 ∧ z.caps.length=z.len := by
  cases short <;> fin_cases k <;> decide +kernel
theorem length (short : Bool) (k : Fin 4) (rank : Nat) (inside : rank<(params short k.val).words) :
    let z:=params short k.val
    (unrank 7 z.caps z.weight rank).length=z.len := by
  cases short <;> fin_cases k
  · exact (layerDigits0 rank inside).2.1
  · exact (layerDigits1 rank inside).2.1
  · exact (layerDigits2 rank inside).2.1
  · exact (layerDigits3 rank inside).2.1
  · exact (layerDigits4 rank inside).2.1
  · exact (layerDigits5 rank inside).2.1
  · exact (layerDigits6 rank inside).2.1
  · exact (layerDigits7 rank inside).2.1
#print axioms metadata
#print axioms length
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.LayerContract
end
