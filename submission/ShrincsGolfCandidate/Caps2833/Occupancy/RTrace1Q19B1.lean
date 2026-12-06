import ShrincsGolfCandidate.Caps2833.Occupancy.CapsFixture
import ShrincsGolfCandidate.Caps2833.Occupancy.StreamKernel
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK1J9A48
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK1J0A48
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK1J1A48
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK1J3A48
import ShrincsGolfCandidate.Caps2833.Occupancy.RTrace1Q12B0
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK1J5A48
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK1J7A48

set_option Elab.async false

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B1
def s0:Vec:=capsFixture 1 1 19 0 0
def s1:Vec:=capsFixture 1 1 19 1 0
def d1:Vec:=capsFixture 1 1 19 1 1
def t1:Vec:=capsFixture 1 1 19 1 2
def s2:Vec:=capsFixture 1 1 19 2 0
def d2:Vec:=capsFixture 1 1 19 2 1
def t2:Vec:=capsFixture 1 1 19 2 2
def s3:Vec:=capsFixture 1 1 19 3 0
def d3:Vec:=capsFixture 1 1 19 3 1
def t3:Vec:=capsFixture 1 1 19 3 2
def s4:Vec:=capsFixture 1 1 19 4 0
def d4:Vec:=capsFixture 1 1 19 4 1
def t4:Vec:=capsFixture 1 1 19 4 2
def s5:Vec:=capsFixture 1 1 19 5 0
def d5:Vec:=capsFixture 1 1 19 5 1
def t5:Vec:=capsFixture 1 1 19 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q19B1.s0 PEnds1J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.startCheck PTrace1Q19B1.s0 PEnds1J5.ends i=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 19 i (Stream.powers 19) PTrace1Q19B1.s0 PTrace1Q19B1.d1 PTrace1Q19B1.t1 PTrace1Q19B1.s1 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.singleCheck 19 i (Stream.powers 19) PTrace1Q19B1.s0 PTrace1Q19B1.d1 PTrace1Q19B1.t1 PTrace1Q19B1.s1 (Bank1J4.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 19 i (Stream.powers 19) PTrace1Q19B1.s1 PTrace1Q19B1.d2 PTrace1Q19B1.t2 PTrace1Q19B1.s2 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.singleCheck 19 i (Stream.powers 19) PTrace1Q19B1.s1 PTrace1Q19B1.d2 PTrace1Q19B1.t2 PTrace1Q19B1.s2 (Bank1J3.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 19 i (Stream.powers 19) PTrace1Q19B1.s2 PTrace1Q19B1.d3 PTrace1Q19B1.t3 PTrace1Q19B1.s3 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.singleCheck 19 i (Stream.powers 19) PTrace1Q19B1.s2 PTrace1Q19B1.d3 PTrace1Q19B1.t3 PTrace1Q19B1.s3 (Bank1J2.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 19 i (Stream.powers 19) PTrace1Q19B1.s3 PTrace1Q19B1.d4 PTrace1Q19B1.t4 PTrace1Q19B1.s4 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.singleCheck 19 i (Stream.powers 19) PTrace1Q19B1.s3 PTrace1Q19B1.d4 PTrace1Q19B1.t4 PTrace1Q19B1.s4 (Bank1J1.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 19 i (Stream.powers 19) PTrace1Q19B1.s4 PTrace1Q19B1.d5 PTrace1Q19B1.t5 PTrace1Q19B1.s5 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.singleCheck 19 i (Stream.powers 19) PTrace1Q19B1.s4 PTrace1Q19B1.d5 PTrace1Q19B1.t5 PTrace1Q19B1.s5 (Bank1J0.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q19
theorem values:(Stream.cost 16 19 PTrace1Q19B0.s11,Stream.cost 16 19 PTrace1Q19B0.s5,Stream.cost 16 19 PTrace1Q19B1.s5)=(590860897424074965457057920115631835,14037504666044448769480659815822333726095649928287519,3564094812702826718032264143277386985991734707224903):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q19
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B0
def s0:Vec:=capsFixture 1 0 20 0 0
def s1:Vec:=capsFixture 1 0 20 1 0
def d1:Vec:=capsFixture 1 0 20 1 1
def t1:Vec:=capsFixture 1 0 20 1 2
def s2:Vec:=capsFixture 1 0 20 2 0
def d2:Vec:=capsFixture 1 0 20 2 1
def t2:Vec:=capsFixture 1 0 20 2 2
def s3:Vec:=capsFixture 1 0 20 3 0
def d3:Vec:=capsFixture 1 0 20 3 1
def t3:Vec:=capsFixture 1 0 20 3 2
def s4:Vec:=capsFixture 1 0 20 4 0
def d4:Vec:=capsFixture 1 0 20 4 1
def t4:Vec:=capsFixture 1 0 20 4 2
def s5:Vec:=capsFixture 1 0 20 5 0
def d5:Vec:=capsFixture 1 0 20 5 1
def t5:Vec:=capsFixture 1 0 20 5 2
def s6:Vec:=capsFixture 1 0 20 6 0
def d6:Vec:=capsFixture 1 0 20 6 1
def t6:Vec:=capsFixture 1 0 20 6 2
def s7:Vec:=capsFixture 1 0 20 7 0
def d7:Vec:=capsFixture 1 0 20 7 1
def t7:Vec:=capsFixture 1 0 20 7 2
def s8:Vec:=capsFixture 1 0 20 8 0
def d8:Vec:=capsFixture 1 0 20 8 1
def t8:Vec:=capsFixture 1 0 20 8 2
def s9:Vec:=capsFixture 1 0 20 9 0
def d9:Vec:=capsFixture 1 0 20 9 1
def t9:Vec:=capsFixture 1 0 20 9 2
def s10:Vec:=capsFixture 1 0 20 10 0
def d10:Vec:=capsFixture 1 0 20 10 1
def t10:Vec:=capsFixture 1 0 20 10 2
def s11:Vec:=capsFixture 1 0 20 11 0
def d11:Vec:=capsFixture 1 0 20 11 1
def t11:Vec:=capsFixture 1 0 20 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q20B0.s0 PEnds1J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.startCheck PTrace1Q20B0.s0 PEnds1J11.ends i=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 20 i (Stream.powers 20) PTrace1Q20B0.s0 PTrace1Q20B0.d1 PTrace1Q20B0.t1 PTrace1Q20B0.s1 (Bank1J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.singleCheck 20 i (Stream.powers 20) PTrace1Q20B0.s0 PTrace1Q20B0.d1 PTrace1Q20B0.t1 PTrace1Q20B0.s1 (Bank1J10.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 20 i (Stream.powers 20) PTrace1Q20B0.s1 PTrace1Q20B0.d2 PTrace1Q20B0.t2 PTrace1Q20B0.s2 (Bank1J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.singleCheck 20 i (Stream.powers 20) PTrace1Q20B0.s1 PTrace1Q20B0.d2 PTrace1Q20B0.t2 PTrace1Q20B0.s2 (Bank1J9.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 20 i (Stream.powers 20) PTrace1Q20B0.s2 PTrace1Q20B0.d3 PTrace1Q20B0.t3 PTrace1Q20B0.s3 (Bank1J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.singleCheck 20 i (Stream.powers 20) PTrace1Q20B0.s2 PTrace1Q20B0.d3 PTrace1Q20B0.t3 PTrace1Q20B0.s3 (Bank1J8.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 20 i (Stream.powers 20) PTrace1Q20B0.s3 PTrace1Q20B0.d4 PTrace1Q20B0.t4 PTrace1Q20B0.s4 (Bank1J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.singleCheck 20 i (Stream.powers 20) PTrace1Q20B0.s3 PTrace1Q20B0.d4 PTrace1Q20B0.t4 PTrace1Q20B0.s4 (Bank1J7.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 20 i (Stream.powers 20) PTrace1Q20B0.s4 PTrace1Q20B0.d5 PTrace1Q20B0.t5 PTrace1Q20B0.s5 (Bank1J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.singleCheck 20 i (Stream.powers 20) PTrace1Q20B0.s4 PTrace1Q20B0.d5 PTrace1Q20B0.t5 PTrace1Q20B0.s5 (Bank1J6.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 20 i (Stream.powers 20) PTrace1Q20B0.s5 PTrace1Q20B0.d6 PTrace1Q20B0.t6 PTrace1Q20B0.s6 (Bank1J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.singleCheck 20 i (Stream.powers 20) PTrace1Q20B0.s5 PTrace1Q20B0.d6 PTrace1Q20B0.t6 PTrace1Q20B0.s6 (Bank1J5.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 20 i (Stream.powers 20) PTrace1Q20B0.s6 PTrace1Q20B0.d7 PTrace1Q20B0.t7 PTrace1Q20B0.s7 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.singleCheck 20 i (Stream.powers 20) PTrace1Q20B0.s6 PTrace1Q20B0.d7 PTrace1Q20B0.t7 PTrace1Q20B0.s7 (Bank1J4.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 20 i (Stream.powers 20) PTrace1Q20B0.s7 PTrace1Q20B0.d8 PTrace1Q20B0.t8 PTrace1Q20B0.s8 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.singleCheck 20 i (Stream.powers 20) PTrace1Q20B0.s7 PTrace1Q20B0.d8 PTrace1Q20B0.t8 PTrace1Q20B0.s8 (Bank1J3.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 20 i (Stream.powers 20) PTrace1Q20B0.s8 PTrace1Q20B0.d9 PTrace1Q20B0.t9 PTrace1Q20B0.s9 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.singleCheck 20 i (Stream.powers 20) PTrace1Q20B0.s8 PTrace1Q20B0.d9 PTrace1Q20B0.t9 PTrace1Q20B0.s9 (Bank1J2.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 20 i (Stream.powers 20) PTrace1Q20B0.s9 PTrace1Q20B0.d10 PTrace1Q20B0.t10 PTrace1Q20B0.s10 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.singleCheck 20 i (Stream.powers 20) PTrace1Q20B0.s9 PTrace1Q20B0.d10 PTrace1Q20B0.t10 PTrace1Q20B0.s10 (Bank1J1.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 20 i (Stream.powers 20) PTrace1Q20B0.s10 PTrace1Q20B0.d11 PTrace1Q20B0.t11 PTrace1Q20B0.s11 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.singleCheck 20 i (Stream.powers 20) PTrace1Q20B0.s10 PTrace1Q20B0.d11 PTrace1Q20B0.t11 PTrace1Q20B0.s11 (Bank1J0.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B1
def s0:Vec:=capsFixture 1 1 20 0 0
def s1:Vec:=capsFixture 1 1 20 1 0
def d1:Vec:=capsFixture 1 1 20 1 1
def t1:Vec:=capsFixture 1 1 20 1 2
def s2:Vec:=capsFixture 1 1 20 2 0
def d2:Vec:=capsFixture 1 1 20 2 1
def t2:Vec:=capsFixture 1 1 20 2 2
def s3:Vec:=capsFixture 1 1 20 3 0
def d3:Vec:=capsFixture 1 1 20 3 1
def t3:Vec:=capsFixture 1 1 20 3 2
def s4:Vec:=capsFixture 1 1 20 4 0
def d4:Vec:=capsFixture 1 1 20 4 1
def t4:Vec:=capsFixture 1 1 20 4 2
def s5:Vec:=capsFixture 1 1 20 5 0
def d5:Vec:=capsFixture 1 1 20 5 1
def t5:Vec:=capsFixture 1 1 20 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q20B1.s0 PEnds1J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.startCheck PTrace1Q20B1.s0 PEnds1J5.ends i=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 20 i (Stream.powers 20) PTrace1Q20B1.s0 PTrace1Q20B1.d1 PTrace1Q20B1.t1 PTrace1Q20B1.s1 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.singleCheck 20 i (Stream.powers 20) PTrace1Q20B1.s0 PTrace1Q20B1.d1 PTrace1Q20B1.t1 PTrace1Q20B1.s1 (Bank1J4.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 20 i (Stream.powers 20) PTrace1Q20B1.s1 PTrace1Q20B1.d2 PTrace1Q20B1.t2 PTrace1Q20B1.s2 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.singleCheck 20 i (Stream.powers 20) PTrace1Q20B1.s1 PTrace1Q20B1.d2 PTrace1Q20B1.t2 PTrace1Q20B1.s2 (Bank1J3.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 20 i (Stream.powers 20) PTrace1Q20B1.s2 PTrace1Q20B1.d3 PTrace1Q20B1.t3 PTrace1Q20B1.s3 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.singleCheck 20 i (Stream.powers 20) PTrace1Q20B1.s2 PTrace1Q20B1.d3 PTrace1Q20B1.t3 PTrace1Q20B1.s3 (Bank1J2.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 20 i (Stream.powers 20) PTrace1Q20B1.s3 PTrace1Q20B1.d4 PTrace1Q20B1.t4 PTrace1Q20B1.s4 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.singleCheck 20 i (Stream.powers 20) PTrace1Q20B1.s3 PTrace1Q20B1.d4 PTrace1Q20B1.t4 PTrace1Q20B1.s4 (Bank1J1.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 20 i (Stream.powers 20) PTrace1Q20B1.s4 PTrace1Q20B1.d5 PTrace1Q20B1.t5 PTrace1Q20B1.s5 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.singleCheck 20 i (Stream.powers 20) PTrace1Q20B1.s4 PTrace1Q20B1.d5 PTrace1Q20B1.t5 PTrace1Q20B1.s5 (Bank1J0.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q20B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q20
theorem values:(Stream.cost 16 20 PTrace1Q20B0.s11,Stream.cost 16 20 PTrace1Q20B0.s5,Stream.cost 16 20 PTrace1Q20B1.s5)=(1069601218757539958036675739726504407,19318967835593662777283503137934396062899474769991341,4925833711611422085657481702325381987899348612418110):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q20
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B0
def s0:Vec:=capsFixture 1 0 21 0 0
def s1:Vec:=capsFixture 1 0 21 1 0
def d1:Vec:=capsFixture 1 0 21 1 1
def t1:Vec:=capsFixture 1 0 21 1 2
def s2:Vec:=capsFixture 1 0 21 2 0
def d2:Vec:=capsFixture 1 0 21 2 1
def t2:Vec:=capsFixture 1 0 21 2 2
def s3:Vec:=capsFixture 1 0 21 3 0
def d3:Vec:=capsFixture 1 0 21 3 1
def t3:Vec:=capsFixture 1 0 21 3 2
def s4:Vec:=capsFixture 1 0 21 4 0
def d4:Vec:=capsFixture 1 0 21 4 1
def t4:Vec:=capsFixture 1 0 21 4 2
def s5:Vec:=capsFixture 1 0 21 5 0
def d5:Vec:=capsFixture 1 0 21 5 1
def t5:Vec:=capsFixture 1 0 21 5 2
def s6:Vec:=capsFixture 1 0 21 6 0
def d6:Vec:=capsFixture 1 0 21 6 1
def t6:Vec:=capsFixture 1 0 21 6 2
def s7:Vec:=capsFixture 1 0 21 7 0
def d7:Vec:=capsFixture 1 0 21 7 1
def t7:Vec:=capsFixture 1 0 21 7 2
def s8:Vec:=capsFixture 1 0 21 8 0
def d8:Vec:=capsFixture 1 0 21 8 1
def t8:Vec:=capsFixture 1 0 21 8 2
def s9:Vec:=capsFixture 1 0 21 9 0
def d9:Vec:=capsFixture 1 0 21 9 1
def t9:Vec:=capsFixture 1 0 21 9 2
def s10:Vec:=capsFixture 1 0 21 10 0
def d10:Vec:=capsFixture 1 0 21 10 1
def t10:Vec:=capsFixture 1 0 21 10 2
def s11:Vec:=capsFixture 1 0 21 11 0
def d11:Vec:=capsFixture 1 0 21 11 1
def t11:Vec:=capsFixture 1 0 21 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q21B0.s0 PEnds1J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.startCheck PTrace1Q21B0.s0 PEnds1J11.ends i=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 21 i (Stream.powers 21) PTrace1Q21B0.s0 PTrace1Q21B0.d1 PTrace1Q21B0.t1 PTrace1Q21B0.s1 (Bank1J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.singleCheck 21 i (Stream.powers 21) PTrace1Q21B0.s0 PTrace1Q21B0.d1 PTrace1Q21B0.t1 PTrace1Q21B0.s1 (Bank1J10.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 21 i (Stream.powers 21) PTrace1Q21B0.s1 PTrace1Q21B0.d2 PTrace1Q21B0.t2 PTrace1Q21B0.s2 (Bank1J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.singleCheck 21 i (Stream.powers 21) PTrace1Q21B0.s1 PTrace1Q21B0.d2 PTrace1Q21B0.t2 PTrace1Q21B0.s2 (Bank1J9.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 21 i (Stream.powers 21) PTrace1Q21B0.s2 PTrace1Q21B0.d3 PTrace1Q21B0.t3 PTrace1Q21B0.s3 (Bank1J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.singleCheck 21 i (Stream.powers 21) PTrace1Q21B0.s2 PTrace1Q21B0.d3 PTrace1Q21B0.t3 PTrace1Q21B0.s3 (Bank1J8.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 21 i (Stream.powers 21) PTrace1Q21B0.s3 PTrace1Q21B0.d4 PTrace1Q21B0.t4 PTrace1Q21B0.s4 (Bank1J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.singleCheck 21 i (Stream.powers 21) PTrace1Q21B0.s3 PTrace1Q21B0.d4 PTrace1Q21B0.t4 PTrace1Q21B0.s4 (Bank1J7.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 21 i (Stream.powers 21) PTrace1Q21B0.s4 PTrace1Q21B0.d5 PTrace1Q21B0.t5 PTrace1Q21B0.s5 (Bank1J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.singleCheck 21 i (Stream.powers 21) PTrace1Q21B0.s4 PTrace1Q21B0.d5 PTrace1Q21B0.t5 PTrace1Q21B0.s5 (Bank1J6.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 21 i (Stream.powers 21) PTrace1Q21B0.s5 PTrace1Q21B0.d6 PTrace1Q21B0.t6 PTrace1Q21B0.s6 (Bank1J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.singleCheck 21 i (Stream.powers 21) PTrace1Q21B0.s5 PTrace1Q21B0.d6 PTrace1Q21B0.t6 PTrace1Q21B0.s6 (Bank1J5.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 21 i (Stream.powers 21) PTrace1Q21B0.s6 PTrace1Q21B0.d7 PTrace1Q21B0.t7 PTrace1Q21B0.s7 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.singleCheck 21 i (Stream.powers 21) PTrace1Q21B0.s6 PTrace1Q21B0.d7 PTrace1Q21B0.t7 PTrace1Q21B0.s7 (Bank1J4.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 21 i (Stream.powers 21) PTrace1Q21B0.s7 PTrace1Q21B0.d8 PTrace1Q21B0.t8 PTrace1Q21B0.s8 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.singleCheck 21 i (Stream.powers 21) PTrace1Q21B0.s7 PTrace1Q21B0.d8 PTrace1Q21B0.t8 PTrace1Q21B0.s8 (Bank1J3.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 21 i (Stream.powers 21) PTrace1Q21B0.s8 PTrace1Q21B0.d9 PTrace1Q21B0.t9 PTrace1Q21B0.s9 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.singleCheck 21 i (Stream.powers 21) PTrace1Q21B0.s8 PTrace1Q21B0.d9 PTrace1Q21B0.t9 PTrace1Q21B0.s9 (Bank1J2.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 21 i (Stream.powers 21) PTrace1Q21B0.s9 PTrace1Q21B0.d10 PTrace1Q21B0.t10 PTrace1Q21B0.s10 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.singleCheck 21 i (Stream.powers 21) PTrace1Q21B0.s9 PTrace1Q21B0.d10 PTrace1Q21B0.t10 PTrace1Q21B0.s10 (Bank1J1.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 21 i (Stream.powers 21) PTrace1Q21B0.s10 PTrace1Q21B0.d11 PTrace1Q21B0.t11 PTrace1Q21B0.s11 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.singleCheck 21 i (Stream.powers 21) PTrace1Q21B0.s10 PTrace1Q21B0.d11 PTrace1Q21B0.t11 PTrace1Q21B0.s11 (Bank1J0.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B1
def s0:Vec:=capsFixture 1 1 21 0 0
def s1:Vec:=capsFixture 1 1 21 1 0
def d1:Vec:=capsFixture 1 1 21 1 1
def t1:Vec:=capsFixture 1 1 21 1 2
def s2:Vec:=capsFixture 1 1 21 2 0
def d2:Vec:=capsFixture 1 1 21 2 1
def t2:Vec:=capsFixture 1 1 21 2 2
def s3:Vec:=capsFixture 1 1 21 3 0
def d3:Vec:=capsFixture 1 1 21 3 1
def t3:Vec:=capsFixture 1 1 21 3 2
def s4:Vec:=capsFixture 1 1 21 4 0
def d4:Vec:=capsFixture 1 1 21 4 1
def t4:Vec:=capsFixture 1 1 21 4 2
def s5:Vec:=capsFixture 1 1 21 5 0
def d5:Vec:=capsFixture 1 1 21 5 1
def t5:Vec:=capsFixture 1 1 21 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q21B1.s0 PEnds1J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.startCheck PTrace1Q21B1.s0 PEnds1J5.ends i=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 21 i (Stream.powers 21) PTrace1Q21B1.s0 PTrace1Q21B1.d1 PTrace1Q21B1.t1 PTrace1Q21B1.s1 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.singleCheck 21 i (Stream.powers 21) PTrace1Q21B1.s0 PTrace1Q21B1.d1 PTrace1Q21B1.t1 PTrace1Q21B1.s1 (Bank1J4.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 21 i (Stream.powers 21) PTrace1Q21B1.s1 PTrace1Q21B1.d2 PTrace1Q21B1.t2 PTrace1Q21B1.s2 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.singleCheck 21 i (Stream.powers 21) PTrace1Q21B1.s1 PTrace1Q21B1.d2 PTrace1Q21B1.t2 PTrace1Q21B1.s2 (Bank1J3.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 21 i (Stream.powers 21) PTrace1Q21B1.s2 PTrace1Q21B1.d3 PTrace1Q21B1.t3 PTrace1Q21B1.s3 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.singleCheck 21 i (Stream.powers 21) PTrace1Q21B1.s2 PTrace1Q21B1.d3 PTrace1Q21B1.t3 PTrace1Q21B1.s3 (Bank1J2.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 21 i (Stream.powers 21) PTrace1Q21B1.s3 PTrace1Q21B1.d4 PTrace1Q21B1.t4 PTrace1Q21B1.s4 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.singleCheck 21 i (Stream.powers 21) PTrace1Q21B1.s3 PTrace1Q21B1.d4 PTrace1Q21B1.t4 PTrace1Q21B1.s4 (Bank1J1.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 21 i (Stream.powers 21) PTrace1Q21B1.s4 PTrace1Q21B1.d5 PTrace1Q21B1.t5 PTrace1Q21B1.s5 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.singleCheck 21 i (Stream.powers 21) PTrace1Q21B1.s4 PTrace1Q21B1.d5 PTrace1Q21B1.t5 PTrace1Q21B1.s5 (Bank1J0.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q21B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q21
theorem values:(Stream.cost 16 21 PTrace1Q21B0.s11,Stream.cost 16 21 PTrace1Q21B0.s5,Stream.cost 16 21 PTrace1Q21B1.s5)=(1897847536353695602528022417760759395,26275553928891296651965652685140687017770132512598654,6727036232427070873240504141406127137716302882185105):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q21
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B0
def s0:Vec:=capsFixture 1 0 22 0 0
def s1:Vec:=capsFixture 1 0 22 1 0
def d1:Vec:=capsFixture 1 0 22 1 1
def t1:Vec:=capsFixture 1 0 22 1 2
def s2:Vec:=capsFixture 1 0 22 2 0
def d2:Vec:=capsFixture 1 0 22 2 1
def t2:Vec:=capsFixture 1 0 22 2 2
def s3:Vec:=capsFixture 1 0 22 3 0
def d3:Vec:=capsFixture 1 0 22 3 1
def t3:Vec:=capsFixture 1 0 22 3 2
def s4:Vec:=capsFixture 1 0 22 4 0
def d4:Vec:=capsFixture 1 0 22 4 1
def t4:Vec:=capsFixture 1 0 22 4 2
def s5:Vec:=capsFixture 1 0 22 5 0
def d5:Vec:=capsFixture 1 0 22 5 1
def t5:Vec:=capsFixture 1 0 22 5 2
def s6:Vec:=capsFixture 1 0 22 6 0
def d6:Vec:=capsFixture 1 0 22 6 1
def t6:Vec:=capsFixture 1 0 22 6 2
def s7:Vec:=capsFixture 1 0 22 7 0
def d7:Vec:=capsFixture 1 0 22 7 1
def t7:Vec:=capsFixture 1 0 22 7 2
def s8:Vec:=capsFixture 1 0 22 8 0
def d8:Vec:=capsFixture 1 0 22 8 1
def t8:Vec:=capsFixture 1 0 22 8 2
def s9:Vec:=capsFixture 1 0 22 9 0
def d9:Vec:=capsFixture 1 0 22 9 1
def t9:Vec:=capsFixture 1 0 22 9 2
def s10:Vec:=capsFixture 1 0 22 10 0
def d10:Vec:=capsFixture 1 0 22 10 1
def t10:Vec:=capsFixture 1 0 22 10 2
def s11:Vec:=capsFixture 1 0 22 11 0
def d11:Vec:=capsFixture 1 0 22 11 1
def t11:Vec:=capsFixture 1 0 22 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q22B0.s0 PEnds1J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.startCheck PTrace1Q22B0.s0 PEnds1J11.ends i=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 22 i (Stream.powers 22) PTrace1Q22B0.s0 PTrace1Q22B0.d1 PTrace1Q22B0.t1 PTrace1Q22B0.s1 (Bank1J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.singleCheck 22 i (Stream.powers 22) PTrace1Q22B0.s0 PTrace1Q22B0.d1 PTrace1Q22B0.t1 PTrace1Q22B0.s1 (Bank1J10.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 22 i (Stream.powers 22) PTrace1Q22B0.s1 PTrace1Q22B0.d2 PTrace1Q22B0.t2 PTrace1Q22B0.s2 (Bank1J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.singleCheck 22 i (Stream.powers 22) PTrace1Q22B0.s1 PTrace1Q22B0.d2 PTrace1Q22B0.t2 PTrace1Q22B0.s2 (Bank1J9.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 22 i (Stream.powers 22) PTrace1Q22B0.s2 PTrace1Q22B0.d3 PTrace1Q22B0.t3 PTrace1Q22B0.s3 (Bank1J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.singleCheck 22 i (Stream.powers 22) PTrace1Q22B0.s2 PTrace1Q22B0.d3 PTrace1Q22B0.t3 PTrace1Q22B0.s3 (Bank1J8.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 22 i (Stream.powers 22) PTrace1Q22B0.s3 PTrace1Q22B0.d4 PTrace1Q22B0.t4 PTrace1Q22B0.s4 (Bank1J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.singleCheck 22 i (Stream.powers 22) PTrace1Q22B0.s3 PTrace1Q22B0.d4 PTrace1Q22B0.t4 PTrace1Q22B0.s4 (Bank1J7.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 22 i (Stream.powers 22) PTrace1Q22B0.s4 PTrace1Q22B0.d5 PTrace1Q22B0.t5 PTrace1Q22B0.s5 (Bank1J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.singleCheck 22 i (Stream.powers 22) PTrace1Q22B0.s4 PTrace1Q22B0.d5 PTrace1Q22B0.t5 PTrace1Q22B0.s5 (Bank1J6.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 22 i (Stream.powers 22) PTrace1Q22B0.s5 PTrace1Q22B0.d6 PTrace1Q22B0.t6 PTrace1Q22B0.s6 (Bank1J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.singleCheck 22 i (Stream.powers 22) PTrace1Q22B0.s5 PTrace1Q22B0.d6 PTrace1Q22B0.t6 PTrace1Q22B0.s6 (Bank1J5.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 22 i (Stream.powers 22) PTrace1Q22B0.s6 PTrace1Q22B0.d7 PTrace1Q22B0.t7 PTrace1Q22B0.s7 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.singleCheck 22 i (Stream.powers 22) PTrace1Q22B0.s6 PTrace1Q22B0.d7 PTrace1Q22B0.t7 PTrace1Q22B0.s7 (Bank1J4.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 22 i (Stream.powers 22) PTrace1Q22B0.s7 PTrace1Q22B0.d8 PTrace1Q22B0.t8 PTrace1Q22B0.s8 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.singleCheck 22 i (Stream.powers 22) PTrace1Q22B0.s7 PTrace1Q22B0.d8 PTrace1Q22B0.t8 PTrace1Q22B0.s8 (Bank1J3.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 22 i (Stream.powers 22) PTrace1Q22B0.s8 PTrace1Q22B0.d9 PTrace1Q22B0.t9 PTrace1Q22B0.s9 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.singleCheck 22 i (Stream.powers 22) PTrace1Q22B0.s8 PTrace1Q22B0.d9 PTrace1Q22B0.t9 PTrace1Q22B0.s9 (Bank1J2.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 22 i (Stream.powers 22) PTrace1Q22B0.s9 PTrace1Q22B0.d10 PTrace1Q22B0.t10 PTrace1Q22B0.s10 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.singleCheck 22 i (Stream.powers 22) PTrace1Q22B0.s9 PTrace1Q22B0.d10 PTrace1Q22B0.t10 PTrace1Q22B0.s10 (Bank1J1.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 22 i (Stream.powers 22) PTrace1Q22B0.s10 PTrace1Q22B0.d11 PTrace1Q22B0.t11 PTrace1Q22B0.s11 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.singleCheck 22 i (Stream.powers 22) PTrace1Q22B0.s10 PTrace1Q22B0.d11 PTrace1Q22B0.t11 PTrace1Q22B0.s11 (Bank1J0.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B1
def s0:Vec:=capsFixture 1 1 22 0 0
def s1:Vec:=capsFixture 1 1 22 1 0
def d1:Vec:=capsFixture 1 1 22 1 1
def t1:Vec:=capsFixture 1 1 22 1 2
def s2:Vec:=capsFixture 1 1 22 2 0
def d2:Vec:=capsFixture 1 1 22 2 1
def t2:Vec:=capsFixture 1 1 22 2 2
def s3:Vec:=capsFixture 1 1 22 3 0
def d3:Vec:=capsFixture 1 1 22 3 1
def t3:Vec:=capsFixture 1 1 22 3 2
def s4:Vec:=capsFixture 1 1 22 4 0
def d4:Vec:=capsFixture 1 1 22 4 1
def t4:Vec:=capsFixture 1 1 22 4 2
def s5:Vec:=capsFixture 1 1 22 5 0
def d5:Vec:=capsFixture 1 1 22 5 1
def t5:Vec:=capsFixture 1 1 22 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q22B1.s0 PEnds1J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.startCheck PTrace1Q22B1.s0 PEnds1J5.ends i=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 22 i (Stream.powers 22) PTrace1Q22B1.s0 PTrace1Q22B1.d1 PTrace1Q22B1.t1 PTrace1Q22B1.s1 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.singleCheck 22 i (Stream.powers 22) PTrace1Q22B1.s0 PTrace1Q22B1.d1 PTrace1Q22B1.t1 PTrace1Q22B1.s1 (Bank1J4.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 22 i (Stream.powers 22) PTrace1Q22B1.s1 PTrace1Q22B1.d2 PTrace1Q22B1.t2 PTrace1Q22B1.s2 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.singleCheck 22 i (Stream.powers 22) PTrace1Q22B1.s1 PTrace1Q22B1.d2 PTrace1Q22B1.t2 PTrace1Q22B1.s2 (Bank1J3.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 22 i (Stream.powers 22) PTrace1Q22B1.s2 PTrace1Q22B1.d3 PTrace1Q22B1.t3 PTrace1Q22B1.s3 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.singleCheck 22 i (Stream.powers 22) PTrace1Q22B1.s2 PTrace1Q22B1.d3 PTrace1Q22B1.t3 PTrace1Q22B1.s3 (Bank1J2.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 22 i (Stream.powers 22) PTrace1Q22B1.s3 PTrace1Q22B1.d4 PTrace1Q22B1.t4 PTrace1Q22B1.s4 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.singleCheck 22 i (Stream.powers 22) PTrace1Q22B1.s3 PTrace1Q22B1.d4 PTrace1Q22B1.t4 PTrace1Q22B1.s4 (Bank1J1.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 22 i (Stream.powers 22) PTrace1Q22B1.s4 PTrace1Q22B1.d5 PTrace1Q22B1.t5 PTrace1Q22B1.s5 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.singleCheck 22 i (Stream.powers 22) PTrace1Q22B1.s4 PTrace1Q22B1.d5 PTrace1Q22B1.t5 PTrace1Q22B1.s5 (Bank1J0.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q22B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q22
theorem values:(Stream.cost 16 22 PTrace1Q22B0.s11,Stream.cost 16 22 PTrace1Q22B0.s5,Stream.cost 16 22 PTrace1Q22B1.s5)=(3305783843893498816166437513717092164,35351631840840212623327093424155659848081911389179430,9086578456668349850213713981453212940011550841602776):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q22
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B0
def s0:Vec:=capsFixture 1 0 23 0 0
def s1:Vec:=capsFixture 1 0 23 1 0
def d1:Vec:=capsFixture 1 0 23 1 1
def t1:Vec:=capsFixture 1 0 23 1 2
def s2:Vec:=capsFixture 1 0 23 2 0
def d2:Vec:=capsFixture 1 0 23 2 1
def t2:Vec:=capsFixture 1 0 23 2 2
def s3:Vec:=capsFixture 1 0 23 3 0
def d3:Vec:=capsFixture 1 0 23 3 1
def t3:Vec:=capsFixture 1 0 23 3 2
def s4:Vec:=capsFixture 1 0 23 4 0
def d4:Vec:=capsFixture 1 0 23 4 1
def t4:Vec:=capsFixture 1 0 23 4 2
def s5:Vec:=capsFixture 1 0 23 5 0
def d5:Vec:=capsFixture 1 0 23 5 1
def t5:Vec:=capsFixture 1 0 23 5 2
def s6:Vec:=capsFixture 1 0 23 6 0
def d6:Vec:=capsFixture 1 0 23 6 1
def t6:Vec:=capsFixture 1 0 23 6 2
def s7:Vec:=capsFixture 1 0 23 7 0
def d7:Vec:=capsFixture 1 0 23 7 1
def t7:Vec:=capsFixture 1 0 23 7 2
def s8:Vec:=capsFixture 1 0 23 8 0
def d8:Vec:=capsFixture 1 0 23 8 1
def t8:Vec:=capsFixture 1 0 23 8 2
def s9:Vec:=capsFixture 1 0 23 9 0
def d9:Vec:=capsFixture 1 0 23 9 1
def t9:Vec:=capsFixture 1 0 23 9 2
def s10:Vec:=capsFixture 1 0 23 10 0
def d10:Vec:=capsFixture 1 0 23 10 1
def t10:Vec:=capsFixture 1 0 23 10 2
def s11:Vec:=capsFixture 1 0 23 11 0
def d11:Vec:=capsFixture 1 0 23 11 1
def t11:Vec:=capsFixture 1 0 23 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q23B0.s0 PEnds1J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤23):Stream.startCheck PTrace1Q23B0.s0 PEnds1J11.ends i=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 23 i (Stream.powers 23) PTrace1Q23B0.s0 PTrace1Q23B0.d1 PTrace1Q23B0.t1 PTrace1Q23B0.s1 (Bank1J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤23):Stream.singleCheck 23 i (Stream.powers 23) PTrace1Q23B0.s0 PTrace1Q23B0.d1 PTrace1Q23B0.t1 PTrace1Q23B0.s1 (Bank1J10.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 23 i (Stream.powers 23) PTrace1Q23B0.s1 PTrace1Q23B0.d2 PTrace1Q23B0.t2 PTrace1Q23B0.s2 (Bank1J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤23):Stream.singleCheck 23 i (Stream.powers 23) PTrace1Q23B0.s1 PTrace1Q23B0.d2 PTrace1Q23B0.t2 PTrace1Q23B0.s2 (Bank1J9.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 23 i (Stream.powers 23) PTrace1Q23B0.s2 PTrace1Q23B0.d3 PTrace1Q23B0.t3 PTrace1Q23B0.s3 (Bank1J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤23):Stream.singleCheck 23 i (Stream.powers 23) PTrace1Q23B0.s2 PTrace1Q23B0.d3 PTrace1Q23B0.t3 PTrace1Q23B0.s3 (Bank1J8.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 23 i (Stream.powers 23) PTrace1Q23B0.s3 PTrace1Q23B0.d4 PTrace1Q23B0.t4 PTrace1Q23B0.s4 (Bank1J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤23):Stream.singleCheck 23 i (Stream.powers 23) PTrace1Q23B0.s3 PTrace1Q23B0.d4 PTrace1Q23B0.t4 PTrace1Q23B0.s4 (Bank1J7.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 23 i (Stream.powers 23) PTrace1Q23B0.s4 PTrace1Q23B0.d5 PTrace1Q23B0.t5 PTrace1Q23B0.s5 (Bank1J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤23):Stream.singleCheck 23 i (Stream.powers 23) PTrace1Q23B0.s4 PTrace1Q23B0.d5 PTrace1Q23B0.t5 PTrace1Q23B0.s5 (Bank1J6.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 23 i (Stream.powers 23) PTrace1Q23B0.s5 PTrace1Q23B0.d6 PTrace1Q23B0.t6 PTrace1Q23B0.s6 (Bank1J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤23):Stream.singleCheck 23 i (Stream.powers 23) PTrace1Q23B0.s5 PTrace1Q23B0.d6 PTrace1Q23B0.t6 PTrace1Q23B0.s6 (Bank1J5.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 23 i (Stream.powers 23) PTrace1Q23B0.s6 PTrace1Q23B0.d7 PTrace1Q23B0.t7 PTrace1Q23B0.s7 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤23):Stream.singleCheck 23 i (Stream.powers 23) PTrace1Q23B0.s6 PTrace1Q23B0.d7 PTrace1Q23B0.t7 PTrace1Q23B0.s7 (Bank1J4.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 23 i (Stream.powers 23) PTrace1Q23B0.s7 PTrace1Q23B0.d8 PTrace1Q23B0.t8 PTrace1Q23B0.s8 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤23):Stream.singleCheck 23 i (Stream.powers 23) PTrace1Q23B0.s7 PTrace1Q23B0.d8 PTrace1Q23B0.t8 PTrace1Q23B0.s8 (Bank1J3.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 23 i (Stream.powers 23) PTrace1Q23B0.s8 PTrace1Q23B0.d9 PTrace1Q23B0.t9 PTrace1Q23B0.s9 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤23):Stream.singleCheck 23 i (Stream.powers 23) PTrace1Q23B0.s8 PTrace1Q23B0.d9 PTrace1Q23B0.t9 PTrace1Q23B0.s9 (Bank1J2.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 23 i (Stream.powers 23) PTrace1Q23B0.s9 PTrace1Q23B0.d10 PTrace1Q23B0.t10 PTrace1Q23B0.s10 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤23):Stream.singleCheck 23 i (Stream.powers 23) PTrace1Q23B0.s9 PTrace1Q23B0.d10 PTrace1Q23B0.t10 PTrace1Q23B0.s10 (Bank1J1.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 23 i (Stream.powers 23) PTrace1Q23B0.s10 PTrace1Q23B0.d11 PTrace1Q23B0.t11 PTrace1Q23B0.s11 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤23):Stream.singleCheck 23 i (Stream.powers 23) PTrace1Q23B0.s10 PTrace1Q23B0.d11 PTrace1Q23B0.t11 PTrace1Q23B0.s11 (Bank1J0.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B1
def s0:Vec:=capsFixture 1 1 23 0 0
def s1:Vec:=capsFixture 1 1 23 1 0
def d1:Vec:=capsFixture 1 1 23 1 1
def t1:Vec:=capsFixture 1 1 23 1 2
def s2:Vec:=capsFixture 1 1 23 2 0
def d2:Vec:=capsFixture 1 1 23 2 1
def t2:Vec:=capsFixture 1 1 23 2 2
def s3:Vec:=capsFixture 1 1 23 3 0
def d3:Vec:=capsFixture 1 1 23 3 1
def t3:Vec:=capsFixture 1 1 23 3 2
def s4:Vec:=capsFixture 1 1 23 4 0
def d4:Vec:=capsFixture 1 1 23 4 1
def t4:Vec:=capsFixture 1 1 23 4 2
def s5:Vec:=capsFixture 1 1 23 5 0
def d5:Vec:=capsFixture 1 1 23 5 1
def t5:Vec:=capsFixture 1 1 23 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q23B1.s0 PEnds1J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤23):Stream.startCheck PTrace1Q23B1.s0 PEnds1J5.ends i=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 23 i (Stream.powers 23) PTrace1Q23B1.s0 PTrace1Q23B1.d1 PTrace1Q23B1.t1 PTrace1Q23B1.s1 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤23):Stream.singleCheck 23 i (Stream.powers 23) PTrace1Q23B1.s0 PTrace1Q23B1.d1 PTrace1Q23B1.t1 PTrace1Q23B1.s1 (Bank1J4.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 23 i (Stream.powers 23) PTrace1Q23B1.s1 PTrace1Q23B1.d2 PTrace1Q23B1.t2 PTrace1Q23B1.s2 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤23):Stream.singleCheck 23 i (Stream.powers 23) PTrace1Q23B1.s1 PTrace1Q23B1.d2 PTrace1Q23B1.t2 PTrace1Q23B1.s2 (Bank1J3.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 23 i (Stream.powers 23) PTrace1Q23B1.s2 PTrace1Q23B1.d3 PTrace1Q23B1.t3 PTrace1Q23B1.s3 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤23):Stream.singleCheck 23 i (Stream.powers 23) PTrace1Q23B1.s2 PTrace1Q23B1.d3 PTrace1Q23B1.t3 PTrace1Q23B1.s3 (Bank1J2.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 23 i (Stream.powers 23) PTrace1Q23B1.s3 PTrace1Q23B1.d4 PTrace1Q23B1.t4 PTrace1Q23B1.s4 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤23):Stream.singleCheck 23 i (Stream.powers 23) PTrace1Q23B1.s3 PTrace1Q23B1.d4 PTrace1Q23B1.t4 PTrace1Q23B1.s4 (Bank1J1.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 23 i (Stream.powers 23) PTrace1Q23B1.s4 PTrace1Q23B1.d5 PTrace1Q23B1.t5 PTrace1Q23B1.s5 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤23):Stream.singleCheck 23 i (Stream.powers 23) PTrace1Q23B1.s4 PTrace1Q23B1.d5 PTrace1Q23B1.t5 PTrace1Q23B1.s5 (Bank1J0.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q23B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q23
theorem values:(Stream.cost 16 23 PTrace1Q23B0.s11,Stream.cost 16 23 PTrace1Q23B0.s5,Stream.cost 16 23 PTrace1Q23B1.s5)=(5660479395127568537144824324166428023,47089227604813466431634660428807786942632720551241429,12150037399193551436593010213499337710459022295583808):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q23
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B0
def s0:Vec:=capsFixture 1 0 24 0 0
def s1:Vec:=capsFixture 1 0 24 1 0
def d1:Vec:=capsFixture 1 0 24 1 1
def t1:Vec:=capsFixture 1 0 24 1 2
def s2:Vec:=capsFixture 1 0 24 2 0
def d2:Vec:=capsFixture 1 0 24 2 1
def t2:Vec:=capsFixture 1 0 24 2 2
def s3:Vec:=capsFixture 1 0 24 3 0
def d3:Vec:=capsFixture 1 0 24 3 1
def t3:Vec:=capsFixture 1 0 24 3 2
def s4:Vec:=capsFixture 1 0 24 4 0
def d4:Vec:=capsFixture 1 0 24 4 1
def t4:Vec:=capsFixture 1 0 24 4 2
def s5:Vec:=capsFixture 1 0 24 5 0
def d5:Vec:=capsFixture 1 0 24 5 1
def t5:Vec:=capsFixture 1 0 24 5 2
def s6:Vec:=capsFixture 1 0 24 6 0
def d6:Vec:=capsFixture 1 0 24 6 1
def t6:Vec:=capsFixture 1 0 24 6 2
def s7:Vec:=capsFixture 1 0 24 7 0
def d7:Vec:=capsFixture 1 0 24 7 1
def t7:Vec:=capsFixture 1 0 24 7 2
def s8:Vec:=capsFixture 1 0 24 8 0
def d8:Vec:=capsFixture 1 0 24 8 1
def t8:Vec:=capsFixture 1 0 24 8 2
def s9:Vec:=capsFixture 1 0 24 9 0
def d9:Vec:=capsFixture 1 0 24 9 1
def t9:Vec:=capsFixture 1 0 24 9 2
def s10:Vec:=capsFixture 1 0 24 10 0
def d10:Vec:=capsFixture 1 0 24 10 1
def t10:Vec:=capsFixture 1 0 24 10 2
def s11:Vec:=capsFixture 1 0 24 11 0
def d11:Vec:=capsFixture 1 0 24 11 1
def t11:Vec:=capsFixture 1 0 24 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q24B0.s0 PEnds1J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.startCheck PTrace1Q24B0.s0 PEnds1J11.ends i=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 24 i (Stream.powers 24) PTrace1Q24B0.s0 PTrace1Q24B0.d1 PTrace1Q24B0.t1 PTrace1Q24B0.s1 (Bank1J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.singleCheck 24 i (Stream.powers 24) PTrace1Q24B0.s0 PTrace1Q24B0.d1 PTrace1Q24B0.t1 PTrace1Q24B0.s1 (Bank1J10.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 24 i (Stream.powers 24) PTrace1Q24B0.s1 PTrace1Q24B0.d2 PTrace1Q24B0.t2 PTrace1Q24B0.s2 (Bank1J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.singleCheck 24 i (Stream.powers 24) PTrace1Q24B0.s1 PTrace1Q24B0.d2 PTrace1Q24B0.t2 PTrace1Q24B0.s2 (Bank1J9.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 24 i (Stream.powers 24) PTrace1Q24B0.s2 PTrace1Q24B0.d3 PTrace1Q24B0.t3 PTrace1Q24B0.s3 (Bank1J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.singleCheck 24 i (Stream.powers 24) PTrace1Q24B0.s2 PTrace1Q24B0.d3 PTrace1Q24B0.t3 PTrace1Q24B0.s3 (Bank1J8.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 24 i (Stream.powers 24) PTrace1Q24B0.s3 PTrace1Q24B0.d4 PTrace1Q24B0.t4 PTrace1Q24B0.s4 (Bank1J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.singleCheck 24 i (Stream.powers 24) PTrace1Q24B0.s3 PTrace1Q24B0.d4 PTrace1Q24B0.t4 PTrace1Q24B0.s4 (Bank1J7.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 24 i (Stream.powers 24) PTrace1Q24B0.s4 PTrace1Q24B0.d5 PTrace1Q24B0.t5 PTrace1Q24B0.s5 (Bank1J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.singleCheck 24 i (Stream.powers 24) PTrace1Q24B0.s4 PTrace1Q24B0.d5 PTrace1Q24B0.t5 PTrace1Q24B0.s5 (Bank1J6.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 24 i (Stream.powers 24) PTrace1Q24B0.s5 PTrace1Q24B0.d6 PTrace1Q24B0.t6 PTrace1Q24B0.s6 (Bank1J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.singleCheck 24 i (Stream.powers 24) PTrace1Q24B0.s5 PTrace1Q24B0.d6 PTrace1Q24B0.t6 PTrace1Q24B0.s6 (Bank1J5.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 24 i (Stream.powers 24) PTrace1Q24B0.s6 PTrace1Q24B0.d7 PTrace1Q24B0.t7 PTrace1Q24B0.s7 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.singleCheck 24 i (Stream.powers 24) PTrace1Q24B0.s6 PTrace1Q24B0.d7 PTrace1Q24B0.t7 PTrace1Q24B0.s7 (Bank1J4.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 24 i (Stream.powers 24) PTrace1Q24B0.s7 PTrace1Q24B0.d8 PTrace1Q24B0.t8 PTrace1Q24B0.s8 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.singleCheck 24 i (Stream.powers 24) PTrace1Q24B0.s7 PTrace1Q24B0.d8 PTrace1Q24B0.t8 PTrace1Q24B0.s8 (Bank1J3.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 24 i (Stream.powers 24) PTrace1Q24B0.s8 PTrace1Q24B0.d9 PTrace1Q24B0.t9 PTrace1Q24B0.s9 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.singleCheck 24 i (Stream.powers 24) PTrace1Q24B0.s8 PTrace1Q24B0.d9 PTrace1Q24B0.t9 PTrace1Q24B0.s9 (Bank1J2.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 24 i (Stream.powers 24) PTrace1Q24B0.s9 PTrace1Q24B0.d10 PTrace1Q24B0.t10 PTrace1Q24B0.s10 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.singleCheck 24 i (Stream.powers 24) PTrace1Q24B0.s9 PTrace1Q24B0.d10 PTrace1Q24B0.t10 PTrace1Q24B0.s10 (Bank1J1.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 24 i (Stream.powers 24) PTrace1Q24B0.s10 PTrace1Q24B0.d11 PTrace1Q24B0.t11 PTrace1Q24B0.s11 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.singleCheck 24 i (Stream.powers 24) PTrace1Q24B0.s10 PTrace1Q24B0.d11 PTrace1Q24B0.t11 PTrace1Q24B0.s11 (Bank1J0.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B1
def s0:Vec:=capsFixture 1 1 24 0 0
def s1:Vec:=capsFixture 1 1 24 1 0
def d1:Vec:=capsFixture 1 1 24 1 1
def t1:Vec:=capsFixture 1 1 24 1 2
def s2:Vec:=capsFixture 1 1 24 2 0
def d2:Vec:=capsFixture 1 1 24 2 1
def t2:Vec:=capsFixture 1 1 24 2 2
def s3:Vec:=capsFixture 1 1 24 3 0
def d3:Vec:=capsFixture 1 1 24 3 1
def t3:Vec:=capsFixture 1 1 24 3 2
def s4:Vec:=capsFixture 1 1 24 4 0
def d4:Vec:=capsFixture 1 1 24 4 1
def t4:Vec:=capsFixture 1 1 24 4 2
def s5:Vec:=capsFixture 1 1 24 5 0
def d5:Vec:=capsFixture 1 1 24 5 1
def t5:Vec:=capsFixture 1 1 24 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q24B1.s0 PEnds1J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.startCheck PTrace1Q24B1.s0 PEnds1J5.ends i=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 24 i (Stream.powers 24) PTrace1Q24B1.s0 PTrace1Q24B1.d1 PTrace1Q24B1.t1 PTrace1Q24B1.s1 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.singleCheck 24 i (Stream.powers 24) PTrace1Q24B1.s0 PTrace1Q24B1.d1 PTrace1Q24B1.t1 PTrace1Q24B1.s1 (Bank1J4.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 24 i (Stream.powers 24) PTrace1Q24B1.s1 PTrace1Q24B1.d2 PTrace1Q24B1.t2 PTrace1Q24B1.s2 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.singleCheck 24 i (Stream.powers 24) PTrace1Q24B1.s1 PTrace1Q24B1.d2 PTrace1Q24B1.t2 PTrace1Q24B1.s2 (Bank1J3.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 24 i (Stream.powers 24) PTrace1Q24B1.s2 PTrace1Q24B1.d3 PTrace1Q24B1.t3 PTrace1Q24B1.s3 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.singleCheck 24 i (Stream.powers 24) PTrace1Q24B1.s2 PTrace1Q24B1.d3 PTrace1Q24B1.t3 PTrace1Q24B1.s3 (Bank1J2.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 24 i (Stream.powers 24) PTrace1Q24B1.s3 PTrace1Q24B1.d4 PTrace1Q24B1.t4 PTrace1Q24B1.s4 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.singleCheck 24 i (Stream.powers 24) PTrace1Q24B1.s3 PTrace1Q24B1.d4 PTrace1Q24B1.t4 PTrace1Q24B1.s4 (Bank1J1.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 24 i (Stream.powers 24) PTrace1Q24B1.s4 PTrace1Q24B1.d5 PTrace1Q24B1.t5 PTrace1Q24B1.s5 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.singleCheck 24 i (Stream.powers 24) PTrace1Q24B1.s4 PTrace1Q24B1.d5 PTrace1Q24B1.t5 PTrace1Q24B1.s5 (Bank1J0.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q24B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q24
theorem values:(Stream.cost 16 24 PTrace1Q24B0.s11,Stream.cost 16 24 PTrace1Q24B0.s5,Stream.cost 16 24 PTrace1Q24B1.s5)=(9539439670949652906577121980375207265,62145610283850087883450766710518988754129009867125440,16094616539619111407090279018642222439787889195857756):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q24
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B0
def s0:Vec:=capsFixture 1 0 25 0 0
def s1:Vec:=capsFixture 1 0 25 1 0
def d1:Vec:=capsFixture 1 0 25 1 1
def t1:Vec:=capsFixture 1 0 25 1 2
def s2:Vec:=capsFixture 1 0 25 2 0
def d2:Vec:=capsFixture 1 0 25 2 1
def t2:Vec:=capsFixture 1 0 25 2 2
def s3:Vec:=capsFixture 1 0 25 3 0
def d3:Vec:=capsFixture 1 0 25 3 1
def t3:Vec:=capsFixture 1 0 25 3 2
def s4:Vec:=capsFixture 1 0 25 4 0
def d4:Vec:=capsFixture 1 0 25 4 1
def t4:Vec:=capsFixture 1 0 25 4 2
def s5:Vec:=capsFixture 1 0 25 5 0
def d5:Vec:=capsFixture 1 0 25 5 1
def t5:Vec:=capsFixture 1 0 25 5 2
def s6:Vec:=capsFixture 1 0 25 6 0
def d6:Vec:=capsFixture 1 0 25 6 1
def t6:Vec:=capsFixture 1 0 25 6 2
def s7:Vec:=capsFixture 1 0 25 7 0
def d7:Vec:=capsFixture 1 0 25 7 1
def t7:Vec:=capsFixture 1 0 25 7 2
def s8:Vec:=capsFixture 1 0 25 8 0
def d8:Vec:=capsFixture 1 0 25 8 1
def t8:Vec:=capsFixture 1 0 25 8 2
def s9:Vec:=capsFixture 1 0 25 9 0
def d9:Vec:=capsFixture 1 0 25 9 1
def t9:Vec:=capsFixture 1 0 25 9 2
def s10:Vec:=capsFixture 1 0 25 10 0
def d10:Vec:=capsFixture 1 0 25 10 1
def t10:Vec:=capsFixture 1 0 25 10 2
def s11:Vec:=capsFixture 1 0 25 11 0
def d11:Vec:=capsFixture 1 0 25 11 1
def t11:Vec:=capsFixture 1 0 25 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q25B0.s0 PEnds1J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 2 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 26 checkIt=true:=Stream.together 0 24 2 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤25):Stream.startCheck PTrace1Q25B0.s0 PEnds1J11.ends i=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 25 i (Stream.powers 25) PTrace1Q25B0.s0 PTrace1Q25B0.d1 PTrace1Q25B0.t1 PTrace1Q25B0.s1 (Bank1J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 2 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 26 checkIt=true:=Stream.together 0 24 2 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤25):Stream.singleCheck 25 i (Stream.powers 25) PTrace1Q25B0.s0 PTrace1Q25B0.d1 PTrace1Q25B0.t1 PTrace1Q25B0.s1 (Bank1J10.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 25 i (Stream.powers 25) PTrace1Q25B0.s1 PTrace1Q25B0.d2 PTrace1Q25B0.t2 PTrace1Q25B0.s2 (Bank1J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 2 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 26 checkIt=true:=Stream.together 0 24 2 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤25):Stream.singleCheck 25 i (Stream.powers 25) PTrace1Q25B0.s1 PTrace1Q25B0.d2 PTrace1Q25B0.t2 PTrace1Q25B0.s2 (Bank1J9.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 25 i (Stream.powers 25) PTrace1Q25B0.s2 PTrace1Q25B0.d3 PTrace1Q25B0.t3 PTrace1Q25B0.s3 (Bank1J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 2 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 26 checkIt=true:=Stream.together 0 24 2 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤25):Stream.singleCheck 25 i (Stream.powers 25) PTrace1Q25B0.s2 PTrace1Q25B0.d3 PTrace1Q25B0.t3 PTrace1Q25B0.s3 (Bank1J8.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 25 i (Stream.powers 25) PTrace1Q25B0.s3 PTrace1Q25B0.d4 PTrace1Q25B0.t4 PTrace1Q25B0.s4 (Bank1J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 2 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 26 checkIt=true:=Stream.together 0 24 2 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤25):Stream.singleCheck 25 i (Stream.powers 25) PTrace1Q25B0.s3 PTrace1Q25B0.d4 PTrace1Q25B0.t4 PTrace1Q25B0.s4 (Bank1J7.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 25 i (Stream.powers 25) PTrace1Q25B0.s4 PTrace1Q25B0.d5 PTrace1Q25B0.t5 PTrace1Q25B0.s5 (Bank1J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 2 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 26 checkIt=true:=Stream.together 0 24 2 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤25):Stream.singleCheck 25 i (Stream.powers 25) PTrace1Q25B0.s4 PTrace1Q25B0.d5 PTrace1Q25B0.t5 PTrace1Q25B0.s5 (Bank1J6.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 25 i (Stream.powers 25) PTrace1Q25B0.s5 PTrace1Q25B0.d6 PTrace1Q25B0.t6 PTrace1Q25B0.s6 (Bank1J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 2 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 26 checkIt=true:=Stream.together 0 24 2 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤25):Stream.singleCheck 25 i (Stream.powers 25) PTrace1Q25B0.s5 PTrace1Q25B0.d6 PTrace1Q25B0.t6 PTrace1Q25B0.s6 (Bank1J5.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 25 i (Stream.powers 25) PTrace1Q25B0.s6 PTrace1Q25B0.d7 PTrace1Q25B0.t7 PTrace1Q25B0.s7 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 2 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 26 checkIt=true:=Stream.together 0 24 2 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤25):Stream.singleCheck 25 i (Stream.powers 25) PTrace1Q25B0.s6 PTrace1Q25B0.d7 PTrace1Q25B0.t7 PTrace1Q25B0.s7 (Bank1J4.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 25 i (Stream.powers 25) PTrace1Q25B0.s7 PTrace1Q25B0.d8 PTrace1Q25B0.t8 PTrace1Q25B0.s8 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 2 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 26 checkIt=true:=Stream.together 0 24 2 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤25):Stream.singleCheck 25 i (Stream.powers 25) PTrace1Q25B0.s7 PTrace1Q25B0.d8 PTrace1Q25B0.t8 PTrace1Q25B0.s8 (Bank1J3.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 25 i (Stream.powers 25) PTrace1Q25B0.s8 PTrace1Q25B0.d9 PTrace1Q25B0.t9 PTrace1Q25B0.s9 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 2 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 26 checkIt=true:=Stream.together 0 24 2 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤25):Stream.singleCheck 25 i (Stream.powers 25) PTrace1Q25B0.s8 PTrace1Q25B0.d9 PTrace1Q25B0.t9 PTrace1Q25B0.s9 (Bank1J2.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 25 i (Stream.powers 25) PTrace1Q25B0.s9 PTrace1Q25B0.d10 PTrace1Q25B0.t10 PTrace1Q25B0.s10 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 2 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 26 checkIt=true:=Stream.together 0 24 2 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤25):Stream.singleCheck 25 i (Stream.powers 25) PTrace1Q25B0.s9 PTrace1Q25B0.d10 PTrace1Q25B0.t10 PTrace1Q25B0.s10 (Bank1J1.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 25 i (Stream.powers 25) PTrace1Q25B0.s10 PTrace1Q25B0.d11 PTrace1Q25B0.t11 PTrace1Q25B0.s11 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 2 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 26 checkIt=true:=Stream.together 0 24 2 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤25):Stream.singleCheck 25 i (Stream.powers 25) PTrace1Q25B0.s10 PTrace1Q25B0.d11 PTrace1Q25B0.t11 PTrace1Q25B0.s11 (Bank1J0.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B1
def s0:Vec:=capsFixture 1 1 25 0 0
def s1:Vec:=capsFixture 1 1 25 1 0
def d1:Vec:=capsFixture 1 1 25 1 1
def t1:Vec:=capsFixture 1 1 25 1 2
def s2:Vec:=capsFixture 1 1 25 2 0
def d2:Vec:=capsFixture 1 1 25 2 1
def t2:Vec:=capsFixture 1 1 25 2 2
def s3:Vec:=capsFixture 1 1 25 3 0
def d3:Vec:=capsFixture 1 1 25 3 1
def t3:Vec:=capsFixture 1 1 25 3 2
def s4:Vec:=capsFixture 1 1 25 4 0
def d4:Vec:=capsFixture 1 1 25 4 1
def t4:Vec:=capsFixture 1 1 25 4 2
def s5:Vec:=capsFixture 1 1 25 5 0
def d5:Vec:=capsFixture 1 1 25 5 1
def t5:Vec:=capsFixture 1 1 25 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q25B1.s0 PEnds1J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 2 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 26 checkIt=true:=Stream.together 0 24 2 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤25):Stream.startCheck PTrace1Q25B1.s0 PEnds1J5.ends i=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 25 i (Stream.powers 25) PTrace1Q25B1.s0 PTrace1Q25B1.d1 PTrace1Q25B1.t1 PTrace1Q25B1.s1 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 2 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 26 checkIt=true:=Stream.together 0 24 2 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤25):Stream.singleCheck 25 i (Stream.powers 25) PTrace1Q25B1.s0 PTrace1Q25B1.d1 PTrace1Q25B1.t1 PTrace1Q25B1.s1 (Bank1J4.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 25 i (Stream.powers 25) PTrace1Q25B1.s1 PTrace1Q25B1.d2 PTrace1Q25B1.t2 PTrace1Q25B1.s2 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 2 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 26 checkIt=true:=Stream.together 0 24 2 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤25):Stream.singleCheck 25 i (Stream.powers 25) PTrace1Q25B1.s1 PTrace1Q25B1.d2 PTrace1Q25B1.t2 PTrace1Q25B1.s2 (Bank1J3.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 25 i (Stream.powers 25) PTrace1Q25B1.s2 PTrace1Q25B1.d3 PTrace1Q25B1.t3 PTrace1Q25B1.s3 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 2 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 26 checkIt=true:=Stream.together 0 24 2 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤25):Stream.singleCheck 25 i (Stream.powers 25) PTrace1Q25B1.s2 PTrace1Q25B1.d3 PTrace1Q25B1.t3 PTrace1Q25B1.s3 (Bank1J2.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 25 i (Stream.powers 25) PTrace1Q25B1.s3 PTrace1Q25B1.d4 PTrace1Q25B1.t4 PTrace1Q25B1.s4 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 2 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 26 checkIt=true:=Stream.together 0 24 2 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤25):Stream.singleCheck 25 i (Stream.powers 25) PTrace1Q25B1.s3 PTrace1Q25B1.d4 PTrace1Q25B1.t4 PTrace1Q25B1.s4 (Bank1J1.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 25 i (Stream.powers 25) PTrace1Q25B1.s4 PTrace1Q25B1.d5 PTrace1Q25B1.t5 PTrace1Q25B1.s5 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 2 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 26 checkIt=true:=Stream.together 0 24 2 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤25):Stream.singleCheck 25 i (Stream.powers 25) PTrace1Q25B1.s4 PTrace1Q25B1.d5 PTrace1Q25B1.t5 PTrace1Q25B1.s5 (Bank1J0.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q25B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q25
theorem values:(Stream.cost 16 25 PTrace1Q25B0.s11,Stream.cost 16 25 PTrace1Q25B0.s5,Stream.cost 16 25 PTrace1Q25B1.s5)=(15839882740230391953648970053418120887,81313442802023889836602355518533938931815916128898815,21134808743424988175175613098305392601737386304822866):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q25
end
