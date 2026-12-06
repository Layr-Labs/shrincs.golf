import ShrincsGolfCandidate.Caps2833.Occupancy.CapsFixture
import ShrincsGolfCandidate.Caps2833.Occupancy.StreamKernel
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK1J9A48
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK1J0A48
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK1J1A48
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK1J3A48
import ShrincsGolfCandidate.Caps2833.Occupancy.RTrace1Q26B0
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK1J5A48
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK1J7A48

set_option Elab.async false

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B1
def s0:Vec:=capsFixture 1 1 42 0 0
def s1:Vec:=capsFixture 1 1 42 1 0
def d1:Vec:=capsFixture 1 1 42 1 1
def t1:Vec:=capsFixture 1 1 42 1 2
def s2:Vec:=capsFixture 1 1 42 2 0
def d2:Vec:=capsFixture 1 1 42 2 1
def t2:Vec:=capsFixture 1 1 42 2 2
def s3:Vec:=capsFixture 1 1 42 3 0
def d3:Vec:=capsFixture 1 1 42 3 1
def t3:Vec:=capsFixture 1 1 42 3 2
def s4:Vec:=capsFixture 1 1 42 4 0
def d4:Vec:=capsFixture 1 1 42 4 1
def t4:Vec:=capsFixture 1 1 42 4 2
def s5:Vec:=capsFixture 1 1 42 5 0
def d5:Vec:=capsFixture 1 1 42 5 1
def t5:Vec:=capsFixture 1 1 42 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q42B1.s0 PEnds1J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 3 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 43 checkIt=true:=Stream.together 0 40 3 checkIt through32 block40
theorem bounded (i:Nat) (hi:i≤42):Stream.startCheck PTrace1Q42B1.s0 PEnds1J5.ends i=true:=Stream.within through40 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 42 i (Stream.powers 42) PTrace1Q42B1.s0 PTrace1Q42B1.d1 PTrace1Q42B1.t1 PTrace1Q42B1.s1 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 3 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 43 checkIt=true:=Stream.together 0 40 3 checkIt through32 block40
theorem bounded (i:Nat) (hi:i≤42):Stream.singleCheck 42 i (Stream.powers 42) PTrace1Q42B1.s0 PTrace1Q42B1.d1 PTrace1Q42B1.t1 PTrace1Q42B1.s1 (Bank1J4.cols.getD i #[])=true:=Stream.within through40 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 42 i (Stream.powers 42) PTrace1Q42B1.s1 PTrace1Q42B1.d2 PTrace1Q42B1.t2 PTrace1Q42B1.s2 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 3 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 43 checkIt=true:=Stream.together 0 40 3 checkIt through32 block40
theorem bounded (i:Nat) (hi:i≤42):Stream.singleCheck 42 i (Stream.powers 42) PTrace1Q42B1.s1 PTrace1Q42B1.d2 PTrace1Q42B1.t2 PTrace1Q42B1.s2 (Bank1J3.cols.getD i #[])=true:=Stream.within through40 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 42 i (Stream.powers 42) PTrace1Q42B1.s2 PTrace1Q42B1.d3 PTrace1Q42B1.t3 PTrace1Q42B1.s3 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 3 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 43 checkIt=true:=Stream.together 0 40 3 checkIt through32 block40
theorem bounded (i:Nat) (hi:i≤42):Stream.singleCheck 42 i (Stream.powers 42) PTrace1Q42B1.s2 PTrace1Q42B1.d3 PTrace1Q42B1.t3 PTrace1Q42B1.s3 (Bank1J2.cols.getD i #[])=true:=Stream.within through40 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 42 i (Stream.powers 42) PTrace1Q42B1.s3 PTrace1Q42B1.d4 PTrace1Q42B1.t4 PTrace1Q42B1.s4 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 3 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 43 checkIt=true:=Stream.together 0 40 3 checkIt through32 block40
theorem bounded (i:Nat) (hi:i≤42):Stream.singleCheck 42 i (Stream.powers 42) PTrace1Q42B1.s3 PTrace1Q42B1.d4 PTrace1Q42B1.t4 PTrace1Q42B1.s4 (Bank1J1.cols.getD i #[])=true:=Stream.within through40 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 42 i (Stream.powers 42) PTrace1Q42B1.s4 PTrace1Q42B1.d5 PTrace1Q42B1.t5 PTrace1Q42B1.s5 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 3 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 43 checkIt=true:=Stream.together 0 40 3 checkIt through32 block40
theorem bounded (i:Nat) (hi:i≤42):Stream.singleCheck 42 i (Stream.powers 42) PTrace1Q42B1.s4 PTrace1Q42B1.d5 PTrace1Q42B1.t5 PTrace1Q42B1.s5 (Bank1J0.cols.getD i #[])=true:=Stream.within through40 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q42
theorem values:(Stream.cost 16 42 PTrace1Q42B0.s11,Stream.cost 16 42 PTrace1Q42B0.s5,Stream.cost 16 42 PTrace1Q42B1.s5)=(17756905789759089242356217412162468098078,3150881049257725527690063366943944805131006052593276733,859704361433836018113878013855325246482266369341265031):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q42
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B0
def s0:Vec:=capsFixture 1 0 4 0 0
def s1:Vec:=capsFixture 1 0 4 1 0
def d1:Vec:=capsFixture 1 0 4 1 1
def t1:Vec:=capsFixture 1 0 4 1 2
def s2:Vec:=capsFixture 1 0 4 2 0
def d2:Vec:=capsFixture 1 0 4 2 1
def t2:Vec:=capsFixture 1 0 4 2 2
def s3:Vec:=capsFixture 1 0 4 3 0
def d3:Vec:=capsFixture 1 0 4 3 1
def t3:Vec:=capsFixture 1 0 4 3 2
def s4:Vec:=capsFixture 1 0 4 4 0
def d4:Vec:=capsFixture 1 0 4 4 1
def t4:Vec:=capsFixture 1 0 4 4 2
def s5:Vec:=capsFixture 1 0 4 5 0
def d5:Vec:=capsFixture 1 0 4 5 1
def t5:Vec:=capsFixture 1 0 4 5 2
def s6:Vec:=capsFixture 1 0 4 6 0
def d6:Vec:=capsFixture 1 0 4 6 1
def t6:Vec:=capsFixture 1 0 4 6 2
def s7:Vec:=capsFixture 1 0 4 7 0
def d7:Vec:=capsFixture 1 0 4 7 1
def t7:Vec:=capsFixture 1 0 4 7 2
def s8:Vec:=capsFixture 1 0 4 8 0
def d8:Vec:=capsFixture 1 0 4 8 1
def t8:Vec:=capsFixture 1 0 4 8 2
def s9:Vec:=capsFixture 1 0 4 9 0
def d9:Vec:=capsFixture 1 0 4 9 1
def t9:Vec:=capsFixture 1 0 4 9 2
def s10:Vec:=capsFixture 1 0 4 10 0
def d10:Vec:=capsFixture 1 0 4 10 1
def t10:Vec:=capsFixture 1 0 4 10 2
def s11:Vec:=capsFixture 1 0 4 11 0
def d11:Vec:=capsFixture 1 0 4 11 1
def t11:Vec:=capsFixture 1 0 4 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q4B0.s0 PEnds1J11.ends i
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.startCheck PTrace1Q4B0.s0 PEnds1J11.ends i=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 4 i (Stream.powers 4) PTrace1Q4B0.s0 PTrace1Q4B0.d1 PTrace1Q4B0.t1 PTrace1Q4B0.s1 (Bank1J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.singleCheck 4 i (Stream.powers 4) PTrace1Q4B0.s0 PTrace1Q4B0.d1 PTrace1Q4B0.t1 PTrace1Q4B0.s1 (Bank1J10.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 4 i (Stream.powers 4) PTrace1Q4B0.s1 PTrace1Q4B0.d2 PTrace1Q4B0.t2 PTrace1Q4B0.s2 (Bank1J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.singleCheck 4 i (Stream.powers 4) PTrace1Q4B0.s1 PTrace1Q4B0.d2 PTrace1Q4B0.t2 PTrace1Q4B0.s2 (Bank1J9.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 4 i (Stream.powers 4) PTrace1Q4B0.s2 PTrace1Q4B0.d3 PTrace1Q4B0.t3 PTrace1Q4B0.s3 (Bank1J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.singleCheck 4 i (Stream.powers 4) PTrace1Q4B0.s2 PTrace1Q4B0.d3 PTrace1Q4B0.t3 PTrace1Q4B0.s3 (Bank1J8.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 4 i (Stream.powers 4) PTrace1Q4B0.s3 PTrace1Q4B0.d4 PTrace1Q4B0.t4 PTrace1Q4B0.s4 (Bank1J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.singleCheck 4 i (Stream.powers 4) PTrace1Q4B0.s3 PTrace1Q4B0.d4 PTrace1Q4B0.t4 PTrace1Q4B0.s4 (Bank1J7.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 4 i (Stream.powers 4) PTrace1Q4B0.s4 PTrace1Q4B0.d5 PTrace1Q4B0.t5 PTrace1Q4B0.s5 (Bank1J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.singleCheck 4 i (Stream.powers 4) PTrace1Q4B0.s4 PTrace1Q4B0.d5 PTrace1Q4B0.t5 PTrace1Q4B0.s5 (Bank1J6.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 4 i (Stream.powers 4) PTrace1Q4B0.s5 PTrace1Q4B0.d6 PTrace1Q4B0.t6 PTrace1Q4B0.s6 (Bank1J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.singleCheck 4 i (Stream.powers 4) PTrace1Q4B0.s5 PTrace1Q4B0.d6 PTrace1Q4B0.t6 PTrace1Q4B0.s6 (Bank1J5.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 4 i (Stream.powers 4) PTrace1Q4B0.s6 PTrace1Q4B0.d7 PTrace1Q4B0.t7 PTrace1Q4B0.s7 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.singleCheck 4 i (Stream.powers 4) PTrace1Q4B0.s6 PTrace1Q4B0.d7 PTrace1Q4B0.t7 PTrace1Q4B0.s7 (Bank1J4.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 4 i (Stream.powers 4) PTrace1Q4B0.s7 PTrace1Q4B0.d8 PTrace1Q4B0.t8 PTrace1Q4B0.s8 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.singleCheck 4 i (Stream.powers 4) PTrace1Q4B0.s7 PTrace1Q4B0.d8 PTrace1Q4B0.t8 PTrace1Q4B0.s8 (Bank1J3.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 4 i (Stream.powers 4) PTrace1Q4B0.s8 PTrace1Q4B0.d9 PTrace1Q4B0.t9 PTrace1Q4B0.s9 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.singleCheck 4 i (Stream.powers 4) PTrace1Q4B0.s8 PTrace1Q4B0.d9 PTrace1Q4B0.t9 PTrace1Q4B0.s9 (Bank1J2.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 4 i (Stream.powers 4) PTrace1Q4B0.s9 PTrace1Q4B0.d10 PTrace1Q4B0.t10 PTrace1Q4B0.s10 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.singleCheck 4 i (Stream.powers 4) PTrace1Q4B0.s9 PTrace1Q4B0.d10 PTrace1Q4B0.t10 PTrace1Q4B0.s10 (Bank1J1.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 4 i (Stream.powers 4) PTrace1Q4B0.s10 PTrace1Q4B0.d11 PTrace1Q4B0.t11 PTrace1Q4B0.s11 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.singleCheck 4 i (Stream.powers 4) PTrace1Q4B0.s10 PTrace1Q4B0.d11 PTrace1Q4B0.t11 PTrace1Q4B0.s11 (Bank1J0.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B1
def s0:Vec:=capsFixture 1 1 4 0 0
def s1:Vec:=capsFixture 1 1 4 1 0
def d1:Vec:=capsFixture 1 1 4 1 1
def t1:Vec:=capsFixture 1 1 4 1 2
def s2:Vec:=capsFixture 1 1 4 2 0
def d2:Vec:=capsFixture 1 1 4 2 1
def t2:Vec:=capsFixture 1 1 4 2 2
def s3:Vec:=capsFixture 1 1 4 3 0
def d3:Vec:=capsFixture 1 1 4 3 1
def t3:Vec:=capsFixture 1 1 4 3 2
def s4:Vec:=capsFixture 1 1 4 4 0
def d4:Vec:=capsFixture 1 1 4 4 1
def t4:Vec:=capsFixture 1 1 4 4 2
def s5:Vec:=capsFixture 1 1 4 5 0
def d5:Vec:=capsFixture 1 1 4 5 1
def t5:Vec:=capsFixture 1 1 4 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q4B1.s0 PEnds1J5.ends i
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.startCheck PTrace1Q4B1.s0 PEnds1J5.ends i=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 4 i (Stream.powers 4) PTrace1Q4B1.s0 PTrace1Q4B1.d1 PTrace1Q4B1.t1 PTrace1Q4B1.s1 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.singleCheck 4 i (Stream.powers 4) PTrace1Q4B1.s0 PTrace1Q4B1.d1 PTrace1Q4B1.t1 PTrace1Q4B1.s1 (Bank1J4.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 4 i (Stream.powers 4) PTrace1Q4B1.s1 PTrace1Q4B1.d2 PTrace1Q4B1.t2 PTrace1Q4B1.s2 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.singleCheck 4 i (Stream.powers 4) PTrace1Q4B1.s1 PTrace1Q4B1.d2 PTrace1Q4B1.t2 PTrace1Q4B1.s2 (Bank1J3.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 4 i (Stream.powers 4) PTrace1Q4B1.s2 PTrace1Q4B1.d3 PTrace1Q4B1.t3 PTrace1Q4B1.s3 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.singleCheck 4 i (Stream.powers 4) PTrace1Q4B1.s2 PTrace1Q4B1.d3 PTrace1Q4B1.t3 PTrace1Q4B1.s3 (Bank1J2.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 4 i (Stream.powers 4) PTrace1Q4B1.s3 PTrace1Q4B1.d4 PTrace1Q4B1.t4 PTrace1Q4B1.s4 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.singleCheck 4 i (Stream.powers 4) PTrace1Q4B1.s3 PTrace1Q4B1.d4 PTrace1Q4B1.t4 PTrace1Q4B1.s4 (Bank1J1.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 4 i (Stream.powers 4) PTrace1Q4B1.s4 PTrace1Q4B1.d5 PTrace1Q4B1.t5 PTrace1Q4B1.s5 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.singleCheck 4 i (Stream.powers 4) PTrace1Q4B1.s4 PTrace1Q4B1.d5 PTrace1Q4B1.t5 PTrace1Q4B1.s5 (Bank1J0.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q4B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q4
theorem values:(Stream.cost 16 4 PTrace1Q4B0.s11,Stream.cost 16 4 PTrace1Q4B0.s5,Stream.cost 16 4 PTrace1Q4B1.s5)=(467159490972770059778063078667,4643472502645517867871610611198406734778037702729,1081948533443141734487246379729350864326219541919):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q4
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B0
def s0:Vec:=capsFixture 1 0 5 0 0
def s1:Vec:=capsFixture 1 0 5 1 0
def d1:Vec:=capsFixture 1 0 5 1 1
def t1:Vec:=capsFixture 1 0 5 1 2
def s2:Vec:=capsFixture 1 0 5 2 0
def d2:Vec:=capsFixture 1 0 5 2 1
def t2:Vec:=capsFixture 1 0 5 2 2
def s3:Vec:=capsFixture 1 0 5 3 0
def d3:Vec:=capsFixture 1 0 5 3 1
def t3:Vec:=capsFixture 1 0 5 3 2
def s4:Vec:=capsFixture 1 0 5 4 0
def d4:Vec:=capsFixture 1 0 5 4 1
def t4:Vec:=capsFixture 1 0 5 4 2
def s5:Vec:=capsFixture 1 0 5 5 0
def d5:Vec:=capsFixture 1 0 5 5 1
def t5:Vec:=capsFixture 1 0 5 5 2
def s6:Vec:=capsFixture 1 0 5 6 0
def d6:Vec:=capsFixture 1 0 5 6 1
def t6:Vec:=capsFixture 1 0 5 6 2
def s7:Vec:=capsFixture 1 0 5 7 0
def d7:Vec:=capsFixture 1 0 5 7 1
def t7:Vec:=capsFixture 1 0 5 7 2
def s8:Vec:=capsFixture 1 0 5 8 0
def d8:Vec:=capsFixture 1 0 5 8 1
def t8:Vec:=capsFixture 1 0 5 8 2
def s9:Vec:=capsFixture 1 0 5 9 0
def d9:Vec:=capsFixture 1 0 5 9 1
def t9:Vec:=capsFixture 1 0 5 9 2
def s10:Vec:=capsFixture 1 0 5 10 0
def d10:Vec:=capsFixture 1 0 5 10 1
def t10:Vec:=capsFixture 1 0 5 10 2
def s11:Vec:=capsFixture 1 0 5 11 0
def d11:Vec:=capsFixture 1 0 5 11 1
def t11:Vec:=capsFixture 1 0 5 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q5B0.s0 PEnds1J11.ends i
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.startCheck PTrace1Q5B0.s0 PEnds1J11.ends i=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 5 i (Stream.powers 5) PTrace1Q5B0.s0 PTrace1Q5B0.d1 PTrace1Q5B0.t1 PTrace1Q5B0.s1 (Bank1J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.singleCheck 5 i (Stream.powers 5) PTrace1Q5B0.s0 PTrace1Q5B0.d1 PTrace1Q5B0.t1 PTrace1Q5B0.s1 (Bank1J10.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 5 i (Stream.powers 5) PTrace1Q5B0.s1 PTrace1Q5B0.d2 PTrace1Q5B0.t2 PTrace1Q5B0.s2 (Bank1J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.singleCheck 5 i (Stream.powers 5) PTrace1Q5B0.s1 PTrace1Q5B0.d2 PTrace1Q5B0.t2 PTrace1Q5B0.s2 (Bank1J9.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 5 i (Stream.powers 5) PTrace1Q5B0.s2 PTrace1Q5B0.d3 PTrace1Q5B0.t3 PTrace1Q5B0.s3 (Bank1J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.singleCheck 5 i (Stream.powers 5) PTrace1Q5B0.s2 PTrace1Q5B0.d3 PTrace1Q5B0.t3 PTrace1Q5B0.s3 (Bank1J8.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 5 i (Stream.powers 5) PTrace1Q5B0.s3 PTrace1Q5B0.d4 PTrace1Q5B0.t4 PTrace1Q5B0.s4 (Bank1J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.singleCheck 5 i (Stream.powers 5) PTrace1Q5B0.s3 PTrace1Q5B0.d4 PTrace1Q5B0.t4 PTrace1Q5B0.s4 (Bank1J7.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 5 i (Stream.powers 5) PTrace1Q5B0.s4 PTrace1Q5B0.d5 PTrace1Q5B0.t5 PTrace1Q5B0.s5 (Bank1J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.singleCheck 5 i (Stream.powers 5) PTrace1Q5B0.s4 PTrace1Q5B0.d5 PTrace1Q5B0.t5 PTrace1Q5B0.s5 (Bank1J6.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 5 i (Stream.powers 5) PTrace1Q5B0.s5 PTrace1Q5B0.d6 PTrace1Q5B0.t6 PTrace1Q5B0.s6 (Bank1J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.singleCheck 5 i (Stream.powers 5) PTrace1Q5B0.s5 PTrace1Q5B0.d6 PTrace1Q5B0.t6 PTrace1Q5B0.s6 (Bank1J5.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 5 i (Stream.powers 5) PTrace1Q5B0.s6 PTrace1Q5B0.d7 PTrace1Q5B0.t7 PTrace1Q5B0.s7 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.singleCheck 5 i (Stream.powers 5) PTrace1Q5B0.s6 PTrace1Q5B0.d7 PTrace1Q5B0.t7 PTrace1Q5B0.s7 (Bank1J4.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 5 i (Stream.powers 5) PTrace1Q5B0.s7 PTrace1Q5B0.d8 PTrace1Q5B0.t8 PTrace1Q5B0.s8 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.singleCheck 5 i (Stream.powers 5) PTrace1Q5B0.s7 PTrace1Q5B0.d8 PTrace1Q5B0.t8 PTrace1Q5B0.s8 (Bank1J3.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 5 i (Stream.powers 5) PTrace1Q5B0.s8 PTrace1Q5B0.d9 PTrace1Q5B0.t9 PTrace1Q5B0.s9 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.singleCheck 5 i (Stream.powers 5) PTrace1Q5B0.s8 PTrace1Q5B0.d9 PTrace1Q5B0.t9 PTrace1Q5B0.s9 (Bank1J2.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 5 i (Stream.powers 5) PTrace1Q5B0.s9 PTrace1Q5B0.d10 PTrace1Q5B0.t10 PTrace1Q5B0.s10 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.singleCheck 5 i (Stream.powers 5) PTrace1Q5B0.s9 PTrace1Q5B0.d10 PTrace1Q5B0.t10 PTrace1Q5B0.s10 (Bank1J1.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 5 i (Stream.powers 5) PTrace1Q5B0.s10 PTrace1Q5B0.d11 PTrace1Q5B0.t11 PTrace1Q5B0.s11 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.singleCheck 5 i (Stream.powers 5) PTrace1Q5B0.s10 PTrace1Q5B0.d11 PTrace1Q5B0.t11 PTrace1Q5B0.s11 (Bank1J0.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B1
def s0:Vec:=capsFixture 1 1 5 0 0
def s1:Vec:=capsFixture 1 1 5 1 0
def d1:Vec:=capsFixture 1 1 5 1 1
def t1:Vec:=capsFixture 1 1 5 1 2
def s2:Vec:=capsFixture 1 1 5 2 0
def d2:Vec:=capsFixture 1 1 5 2 1
def t2:Vec:=capsFixture 1 1 5 2 2
def s3:Vec:=capsFixture 1 1 5 3 0
def d3:Vec:=capsFixture 1 1 5 3 1
def t3:Vec:=capsFixture 1 1 5 3 2
def s4:Vec:=capsFixture 1 1 5 4 0
def d4:Vec:=capsFixture 1 1 5 4 1
def t4:Vec:=capsFixture 1 1 5 4 2
def s5:Vec:=capsFixture 1 1 5 5 0
def d5:Vec:=capsFixture 1 1 5 5 1
def t5:Vec:=capsFixture 1 1 5 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q5B1.s0 PEnds1J5.ends i
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.startCheck PTrace1Q5B1.s0 PEnds1J5.ends i=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 5 i (Stream.powers 5) PTrace1Q5B1.s0 PTrace1Q5B1.d1 PTrace1Q5B1.t1 PTrace1Q5B1.s1 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.singleCheck 5 i (Stream.powers 5) PTrace1Q5B1.s0 PTrace1Q5B1.d1 PTrace1Q5B1.t1 PTrace1Q5B1.s1 (Bank1J4.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 5 i (Stream.powers 5) PTrace1Q5B1.s1 PTrace1Q5B1.d2 PTrace1Q5B1.t2 PTrace1Q5B1.s2 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.singleCheck 5 i (Stream.powers 5) PTrace1Q5B1.s1 PTrace1Q5B1.d2 PTrace1Q5B1.t2 PTrace1Q5B1.s2 (Bank1J3.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 5 i (Stream.powers 5) PTrace1Q5B1.s2 PTrace1Q5B1.d3 PTrace1Q5B1.t3 PTrace1Q5B1.s3 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.singleCheck 5 i (Stream.powers 5) PTrace1Q5B1.s2 PTrace1Q5B1.d3 PTrace1Q5B1.t3 PTrace1Q5B1.s3 (Bank1J2.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 5 i (Stream.powers 5) PTrace1Q5B1.s3 PTrace1Q5B1.d4 PTrace1Q5B1.t4 PTrace1Q5B1.s4 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.singleCheck 5 i (Stream.powers 5) PTrace1Q5B1.s3 PTrace1Q5B1.d4 PTrace1Q5B1.t4 PTrace1Q5B1.s4 (Bank1J1.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 5 i (Stream.powers 5) PTrace1Q5B1.s4 PTrace1Q5B1.d5 PTrace1Q5B1.t5 PTrace1Q5B1.s5 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.singleCheck 5 i (Stream.powers 5) PTrace1Q5B1.s4 PTrace1Q5B1.d5 PTrace1Q5B1.t5 PTrace1Q5B1.s5 (Bank1J0.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q5B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q5
theorem values:(Stream.cost 16 5 PTrace1Q5B0.s11,Stream.cost 16 5 PTrace1Q5B0.s5,Stream.cost 16 5 PTrace1Q5B1.s5)=(2335239496318651700099064176705,12382859175693936424090537150754896385007471230752,2904792210853618580014575747995552719453472894983):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q5
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B0
def s0:Vec:=capsFixture 1 0 63 0 0
def s1:Vec:=capsFixture 1 0 63 1 0
def d1:Vec:=capsFixture 1 0 63 1 1
def t1:Vec:=capsFixture 1 0 63 1 2
def s2:Vec:=capsFixture 1 0 63 2 0
def d2:Vec:=capsFixture 1 0 63 2 1
def t2:Vec:=capsFixture 1 0 63 2 2
def s3:Vec:=capsFixture 1 0 63 3 0
def d3:Vec:=capsFixture 1 0 63 3 1
def t3:Vec:=capsFixture 1 0 63 3 2
def s4:Vec:=capsFixture 1 0 63 4 0
def d4:Vec:=capsFixture 1 0 63 4 1
def t4:Vec:=capsFixture 1 0 63 4 2
def s5:Vec:=capsFixture 1 0 63 5 0
def d5:Vec:=capsFixture 1 0 63 5 1
def t5:Vec:=capsFixture 1 0 63 5 2
def s6:Vec:=capsFixture 1 0 63 6 0
def d6:Vec:=capsFixture 1 0 63 6 1
def t6:Vec:=capsFixture 1 0 63 6 2
def s7:Vec:=capsFixture 1 0 63 7 0
def d7:Vec:=capsFixture 1 0 63 7 1
def t7:Vec:=capsFixture 1 0 63 7 2
def s8:Vec:=capsFixture 1 0 63 8 0
def d8:Vec:=capsFixture 1 0 63 8 1
def t8:Vec:=capsFixture 1 0 63 8 2
def s9:Vec:=capsFixture 1 0 63 9 0
def d9:Vec:=capsFixture 1 0 63 9 1
def t9:Vec:=capsFixture 1 0 63 9 2
def s10:Vec:=capsFixture 1 0 63 10 0
def d10:Vec:=capsFixture 1 0 63 10 1
def t10:Vec:=capsFixture 1 0 63 10 2
def s11:Vec:=capsFixture 1 0 63 11 0
def d11:Vec:=capsFixture 1 0 63 11 1
def t11:Vec:=capsFixture 1 0 63 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q63B0.s0 PEnds1J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 8 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 48 checkIt=true:=Stream.together 0 40 8 checkIt through32 block40
private theorem block48:Stream.checkRange 48 8 checkIt=true:=by decide +kernel
private theorem through48:Stream.checkRange 0 56 checkIt=true:=Stream.together 0 48 8 checkIt through40 block48
private theorem block56:Stream.checkRange 56 8 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 64 checkIt=true:=Stream.together 0 56 8 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤63):Stream.startCheck PTrace1Q63B0.s0 PEnds1J11.ends i=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 63 i (Stream.powers 63) PTrace1Q63B0.s0 PTrace1Q63B0.d1 PTrace1Q63B0.t1 PTrace1Q63B0.s1 (Bank1J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 8 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 48 checkIt=true:=Stream.together 0 40 8 checkIt through32 block40
private theorem block48:Stream.checkRange 48 8 checkIt=true:=by decide +kernel
private theorem through48:Stream.checkRange 0 56 checkIt=true:=Stream.together 0 48 8 checkIt through40 block48
private theorem block56:Stream.checkRange 56 8 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 64 checkIt=true:=Stream.together 0 56 8 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤63):Stream.singleCheck 63 i (Stream.powers 63) PTrace1Q63B0.s0 PTrace1Q63B0.d1 PTrace1Q63B0.t1 PTrace1Q63B0.s1 (Bank1J10.cols.getD i #[])=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 63 i (Stream.powers 63) PTrace1Q63B0.s1 PTrace1Q63B0.d2 PTrace1Q63B0.t2 PTrace1Q63B0.s2 (Bank1J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 8 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 48 checkIt=true:=Stream.together 0 40 8 checkIt through32 block40
private theorem block48:Stream.checkRange 48 8 checkIt=true:=by decide +kernel
private theorem through48:Stream.checkRange 0 56 checkIt=true:=Stream.together 0 48 8 checkIt through40 block48
private theorem block56:Stream.checkRange 56 8 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 64 checkIt=true:=Stream.together 0 56 8 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤63):Stream.singleCheck 63 i (Stream.powers 63) PTrace1Q63B0.s1 PTrace1Q63B0.d2 PTrace1Q63B0.t2 PTrace1Q63B0.s2 (Bank1J9.cols.getD i #[])=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 63 i (Stream.powers 63) PTrace1Q63B0.s2 PTrace1Q63B0.d3 PTrace1Q63B0.t3 PTrace1Q63B0.s3 (Bank1J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 8 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 48 checkIt=true:=Stream.together 0 40 8 checkIt through32 block40
private theorem block48:Stream.checkRange 48 8 checkIt=true:=by decide +kernel
private theorem through48:Stream.checkRange 0 56 checkIt=true:=Stream.together 0 48 8 checkIt through40 block48
private theorem block56:Stream.checkRange 56 8 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 64 checkIt=true:=Stream.together 0 56 8 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤63):Stream.singleCheck 63 i (Stream.powers 63) PTrace1Q63B0.s2 PTrace1Q63B0.d3 PTrace1Q63B0.t3 PTrace1Q63B0.s3 (Bank1J8.cols.getD i #[])=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 63 i (Stream.powers 63) PTrace1Q63B0.s3 PTrace1Q63B0.d4 PTrace1Q63B0.t4 PTrace1Q63B0.s4 (Bank1J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 8 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 48 checkIt=true:=Stream.together 0 40 8 checkIt through32 block40
private theorem block48:Stream.checkRange 48 8 checkIt=true:=by decide +kernel
private theorem through48:Stream.checkRange 0 56 checkIt=true:=Stream.together 0 48 8 checkIt through40 block48
private theorem block56:Stream.checkRange 56 8 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 64 checkIt=true:=Stream.together 0 56 8 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤63):Stream.singleCheck 63 i (Stream.powers 63) PTrace1Q63B0.s3 PTrace1Q63B0.d4 PTrace1Q63B0.t4 PTrace1Q63B0.s4 (Bank1J7.cols.getD i #[])=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 63 i (Stream.powers 63) PTrace1Q63B0.s4 PTrace1Q63B0.d5 PTrace1Q63B0.t5 PTrace1Q63B0.s5 (Bank1J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 8 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 48 checkIt=true:=Stream.together 0 40 8 checkIt through32 block40
private theorem block48:Stream.checkRange 48 8 checkIt=true:=by decide +kernel
private theorem through48:Stream.checkRange 0 56 checkIt=true:=Stream.together 0 48 8 checkIt through40 block48
private theorem block56:Stream.checkRange 56 8 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 64 checkIt=true:=Stream.together 0 56 8 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤63):Stream.singleCheck 63 i (Stream.powers 63) PTrace1Q63B0.s4 PTrace1Q63B0.d5 PTrace1Q63B0.t5 PTrace1Q63B0.s5 (Bank1J6.cols.getD i #[])=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 63 i (Stream.powers 63) PTrace1Q63B0.s5 PTrace1Q63B0.d6 PTrace1Q63B0.t6 PTrace1Q63B0.s6 (Bank1J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 8 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 48 checkIt=true:=Stream.together 0 40 8 checkIt through32 block40
private theorem block48:Stream.checkRange 48 8 checkIt=true:=by decide +kernel
private theorem through48:Stream.checkRange 0 56 checkIt=true:=Stream.together 0 48 8 checkIt through40 block48
private theorem block56:Stream.checkRange 56 8 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 64 checkIt=true:=Stream.together 0 56 8 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤63):Stream.singleCheck 63 i (Stream.powers 63) PTrace1Q63B0.s5 PTrace1Q63B0.d6 PTrace1Q63B0.t6 PTrace1Q63B0.s6 (Bank1J5.cols.getD i #[])=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 63 i (Stream.powers 63) PTrace1Q63B0.s6 PTrace1Q63B0.d7 PTrace1Q63B0.t7 PTrace1Q63B0.s7 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 8 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 48 checkIt=true:=Stream.together 0 40 8 checkIt through32 block40
private theorem block48:Stream.checkRange 48 8 checkIt=true:=by decide +kernel
private theorem through48:Stream.checkRange 0 56 checkIt=true:=Stream.together 0 48 8 checkIt through40 block48
private theorem block56:Stream.checkRange 56 8 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 64 checkIt=true:=Stream.together 0 56 8 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤63):Stream.singleCheck 63 i (Stream.powers 63) PTrace1Q63B0.s6 PTrace1Q63B0.d7 PTrace1Q63B0.t7 PTrace1Q63B0.s7 (Bank1J4.cols.getD i #[])=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 63 i (Stream.powers 63) PTrace1Q63B0.s7 PTrace1Q63B0.d8 PTrace1Q63B0.t8 PTrace1Q63B0.s8 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 8 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 48 checkIt=true:=Stream.together 0 40 8 checkIt through32 block40
private theorem block48:Stream.checkRange 48 8 checkIt=true:=by decide +kernel
private theorem through48:Stream.checkRange 0 56 checkIt=true:=Stream.together 0 48 8 checkIt through40 block48
private theorem block56:Stream.checkRange 56 8 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 64 checkIt=true:=Stream.together 0 56 8 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤63):Stream.singleCheck 63 i (Stream.powers 63) PTrace1Q63B0.s7 PTrace1Q63B0.d8 PTrace1Q63B0.t8 PTrace1Q63B0.s8 (Bank1J3.cols.getD i #[])=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 63 i (Stream.powers 63) PTrace1Q63B0.s8 PTrace1Q63B0.d9 PTrace1Q63B0.t9 PTrace1Q63B0.s9 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 8 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 48 checkIt=true:=Stream.together 0 40 8 checkIt through32 block40
private theorem block48:Stream.checkRange 48 8 checkIt=true:=by decide +kernel
private theorem through48:Stream.checkRange 0 56 checkIt=true:=Stream.together 0 48 8 checkIt through40 block48
private theorem block56:Stream.checkRange 56 8 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 64 checkIt=true:=Stream.together 0 56 8 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤63):Stream.singleCheck 63 i (Stream.powers 63) PTrace1Q63B0.s8 PTrace1Q63B0.d9 PTrace1Q63B0.t9 PTrace1Q63B0.s9 (Bank1J2.cols.getD i #[])=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 63 i (Stream.powers 63) PTrace1Q63B0.s9 PTrace1Q63B0.d10 PTrace1Q63B0.t10 PTrace1Q63B0.s10 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 8 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 48 checkIt=true:=Stream.together 0 40 8 checkIt through32 block40
private theorem block48:Stream.checkRange 48 8 checkIt=true:=by decide +kernel
private theorem through48:Stream.checkRange 0 56 checkIt=true:=Stream.together 0 48 8 checkIt through40 block48
private theorem block56:Stream.checkRange 56 8 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 64 checkIt=true:=Stream.together 0 56 8 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤63):Stream.singleCheck 63 i (Stream.powers 63) PTrace1Q63B0.s9 PTrace1Q63B0.d10 PTrace1Q63B0.t10 PTrace1Q63B0.s10 (Bank1J1.cols.getD i #[])=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 63 i (Stream.powers 63) PTrace1Q63B0.s10 PTrace1Q63B0.d11 PTrace1Q63B0.t11 PTrace1Q63B0.s11 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 8 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 48 checkIt=true:=Stream.together 0 40 8 checkIt through32 block40
private theorem block48:Stream.checkRange 48 8 checkIt=true:=by decide +kernel
private theorem through48:Stream.checkRange 0 56 checkIt=true:=Stream.together 0 48 8 checkIt through40 block48
private theorem block56:Stream.checkRange 56 8 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 64 checkIt=true:=Stream.together 0 56 8 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤63):Stream.singleCheck 63 i (Stream.powers 63) PTrace1Q63B0.s10 PTrace1Q63B0.d11 PTrace1Q63B0.t11 PTrace1Q63B0.s11 (Bank1J0.cols.getD i #[])=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B1
def s0:Vec:=capsFixture 1 1 63 0 0
def s1:Vec:=capsFixture 1 1 63 1 0
def d1:Vec:=capsFixture 1 1 63 1 1
def t1:Vec:=capsFixture 1 1 63 1 2
def s2:Vec:=capsFixture 1 1 63 2 0
def d2:Vec:=capsFixture 1 1 63 2 1
def t2:Vec:=capsFixture 1 1 63 2 2
def s3:Vec:=capsFixture 1 1 63 3 0
def d3:Vec:=capsFixture 1 1 63 3 1
def t3:Vec:=capsFixture 1 1 63 3 2
def s4:Vec:=capsFixture 1 1 63 4 0
def d4:Vec:=capsFixture 1 1 63 4 1
def t4:Vec:=capsFixture 1 1 63 4 2
def s5:Vec:=capsFixture 1 1 63 5 0
def d5:Vec:=capsFixture 1 1 63 5 1
def t5:Vec:=capsFixture 1 1 63 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q63B1.s0 PEnds1J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 8 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 48 checkIt=true:=Stream.together 0 40 8 checkIt through32 block40
private theorem block48:Stream.checkRange 48 8 checkIt=true:=by decide +kernel
private theorem through48:Stream.checkRange 0 56 checkIt=true:=Stream.together 0 48 8 checkIt through40 block48
private theorem block56:Stream.checkRange 56 8 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 64 checkIt=true:=Stream.together 0 56 8 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤63):Stream.startCheck PTrace1Q63B1.s0 PEnds1J5.ends i=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 63 i (Stream.powers 63) PTrace1Q63B1.s0 PTrace1Q63B1.d1 PTrace1Q63B1.t1 PTrace1Q63B1.s1 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 8 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 48 checkIt=true:=Stream.together 0 40 8 checkIt through32 block40
private theorem block48:Stream.checkRange 48 8 checkIt=true:=by decide +kernel
private theorem through48:Stream.checkRange 0 56 checkIt=true:=Stream.together 0 48 8 checkIt through40 block48
private theorem block56:Stream.checkRange 56 8 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 64 checkIt=true:=Stream.together 0 56 8 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤63):Stream.singleCheck 63 i (Stream.powers 63) PTrace1Q63B1.s0 PTrace1Q63B1.d1 PTrace1Q63B1.t1 PTrace1Q63B1.s1 (Bank1J4.cols.getD i #[])=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 63 i (Stream.powers 63) PTrace1Q63B1.s1 PTrace1Q63B1.d2 PTrace1Q63B1.t2 PTrace1Q63B1.s2 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 8 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 48 checkIt=true:=Stream.together 0 40 8 checkIt through32 block40
private theorem block48:Stream.checkRange 48 8 checkIt=true:=by decide +kernel
private theorem through48:Stream.checkRange 0 56 checkIt=true:=Stream.together 0 48 8 checkIt through40 block48
private theorem block56:Stream.checkRange 56 8 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 64 checkIt=true:=Stream.together 0 56 8 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤63):Stream.singleCheck 63 i (Stream.powers 63) PTrace1Q63B1.s1 PTrace1Q63B1.d2 PTrace1Q63B1.t2 PTrace1Q63B1.s2 (Bank1J3.cols.getD i #[])=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 63 i (Stream.powers 63) PTrace1Q63B1.s2 PTrace1Q63B1.d3 PTrace1Q63B1.t3 PTrace1Q63B1.s3 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 8 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 48 checkIt=true:=Stream.together 0 40 8 checkIt through32 block40
private theorem block48:Stream.checkRange 48 8 checkIt=true:=by decide +kernel
private theorem through48:Stream.checkRange 0 56 checkIt=true:=Stream.together 0 48 8 checkIt through40 block48
private theorem block56:Stream.checkRange 56 8 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 64 checkIt=true:=Stream.together 0 56 8 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤63):Stream.singleCheck 63 i (Stream.powers 63) PTrace1Q63B1.s2 PTrace1Q63B1.d3 PTrace1Q63B1.t3 PTrace1Q63B1.s3 (Bank1J2.cols.getD i #[])=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 63 i (Stream.powers 63) PTrace1Q63B1.s3 PTrace1Q63B1.d4 PTrace1Q63B1.t4 PTrace1Q63B1.s4 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 8 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 48 checkIt=true:=Stream.together 0 40 8 checkIt through32 block40
private theorem block48:Stream.checkRange 48 8 checkIt=true:=by decide +kernel
private theorem through48:Stream.checkRange 0 56 checkIt=true:=Stream.together 0 48 8 checkIt through40 block48
private theorem block56:Stream.checkRange 56 8 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 64 checkIt=true:=Stream.together 0 56 8 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤63):Stream.singleCheck 63 i (Stream.powers 63) PTrace1Q63B1.s3 PTrace1Q63B1.d4 PTrace1Q63B1.t4 PTrace1Q63B1.s4 (Bank1J1.cols.getD i #[])=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 63 i (Stream.powers 63) PTrace1Q63B1.s4 PTrace1Q63B1.d5 PTrace1Q63B1.t5 PTrace1Q63B1.s5 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 8 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 48 checkIt=true:=Stream.together 0 40 8 checkIt through32 block40
private theorem block48:Stream.checkRange 48 8 checkIt=true:=by decide +kernel
private theorem through48:Stream.checkRange 0 56 checkIt=true:=Stream.together 0 48 8 checkIt through40 block48
private theorem block56:Stream.checkRange 56 8 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 64 checkIt=true:=Stream.together 0 56 8 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤63):Stream.singleCheck 63 i (Stream.powers 63) PTrace1Q63B1.s4 PTrace1Q63B1.d5 PTrace1Q63B1.t5 PTrace1Q63B1.s5 (Bank1J0.cols.getD i #[])=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q63B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q63
theorem values:(Stream.cost 16 63 PTrace1Q63B0.s11,Stream.cost 16 63 PTrace1Q63B0.s5,Stream.cost 16 63 PTrace1Q63B1.s5)=(9592765425343850111374072257426692912182759,76560026047931965273470446410202650889657989402768855120,21745688542381770458030640234424614887320604047796114918):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q63
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B0
def s0:Vec:=capsFixture 1 0 6 0 0
def s1:Vec:=capsFixture 1 0 6 1 0
def d1:Vec:=capsFixture 1 0 6 1 1
def t1:Vec:=capsFixture 1 0 6 1 2
def s2:Vec:=capsFixture 1 0 6 2 0
def d2:Vec:=capsFixture 1 0 6 2 1
def t2:Vec:=capsFixture 1 0 6 2 2
def s3:Vec:=capsFixture 1 0 6 3 0
def d3:Vec:=capsFixture 1 0 6 3 1
def t3:Vec:=capsFixture 1 0 6 3 2
def s4:Vec:=capsFixture 1 0 6 4 0
def d4:Vec:=capsFixture 1 0 6 4 1
def t4:Vec:=capsFixture 1 0 6 4 2
def s5:Vec:=capsFixture 1 0 6 5 0
def d5:Vec:=capsFixture 1 0 6 5 1
def t5:Vec:=capsFixture 1 0 6 5 2
def s6:Vec:=capsFixture 1 0 6 6 0
def d6:Vec:=capsFixture 1 0 6 6 1
def t6:Vec:=capsFixture 1 0 6 6 2
def s7:Vec:=capsFixture 1 0 6 7 0
def d7:Vec:=capsFixture 1 0 6 7 1
def t7:Vec:=capsFixture 1 0 6 7 2
def s8:Vec:=capsFixture 1 0 6 8 0
def d8:Vec:=capsFixture 1 0 6 8 1
def t8:Vec:=capsFixture 1 0 6 8 2
def s9:Vec:=capsFixture 1 0 6 9 0
def d9:Vec:=capsFixture 1 0 6 9 1
def t9:Vec:=capsFixture 1 0 6 9 2
def s10:Vec:=capsFixture 1 0 6 10 0
def d10:Vec:=capsFixture 1 0 6 10 1
def t10:Vec:=capsFixture 1 0 6 10 2
def s11:Vec:=capsFixture 1 0 6 11 0
def d11:Vec:=capsFixture 1 0 6 11 1
def t11:Vec:=capsFixture 1 0 6 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q6B0.s0 PEnds1J11.ends i
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.startCheck PTrace1Q6B0.s0 PEnds1J11.ends i=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 6 i (Stream.powers 6) PTrace1Q6B0.s0 PTrace1Q6B0.d1 PTrace1Q6B0.t1 PTrace1Q6B0.s1 (Bank1J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.singleCheck 6 i (Stream.powers 6) PTrace1Q6B0.s0 PTrace1Q6B0.d1 PTrace1Q6B0.t1 PTrace1Q6B0.s1 (Bank1J10.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 6 i (Stream.powers 6) PTrace1Q6B0.s1 PTrace1Q6B0.d2 PTrace1Q6B0.t2 PTrace1Q6B0.s2 (Bank1J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.singleCheck 6 i (Stream.powers 6) PTrace1Q6B0.s1 PTrace1Q6B0.d2 PTrace1Q6B0.t2 PTrace1Q6B0.s2 (Bank1J9.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 6 i (Stream.powers 6) PTrace1Q6B0.s2 PTrace1Q6B0.d3 PTrace1Q6B0.t3 PTrace1Q6B0.s3 (Bank1J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.singleCheck 6 i (Stream.powers 6) PTrace1Q6B0.s2 PTrace1Q6B0.d3 PTrace1Q6B0.t3 PTrace1Q6B0.s3 (Bank1J8.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 6 i (Stream.powers 6) PTrace1Q6B0.s3 PTrace1Q6B0.d4 PTrace1Q6B0.t4 PTrace1Q6B0.s4 (Bank1J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.singleCheck 6 i (Stream.powers 6) PTrace1Q6B0.s3 PTrace1Q6B0.d4 PTrace1Q6B0.t4 PTrace1Q6B0.s4 (Bank1J7.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 6 i (Stream.powers 6) PTrace1Q6B0.s4 PTrace1Q6B0.d5 PTrace1Q6B0.t5 PTrace1Q6B0.s5 (Bank1J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.singleCheck 6 i (Stream.powers 6) PTrace1Q6B0.s4 PTrace1Q6B0.d5 PTrace1Q6B0.t5 PTrace1Q6B0.s5 (Bank1J6.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 6 i (Stream.powers 6) PTrace1Q6B0.s5 PTrace1Q6B0.d6 PTrace1Q6B0.t6 PTrace1Q6B0.s6 (Bank1J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.singleCheck 6 i (Stream.powers 6) PTrace1Q6B0.s5 PTrace1Q6B0.d6 PTrace1Q6B0.t6 PTrace1Q6B0.s6 (Bank1J5.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 6 i (Stream.powers 6) PTrace1Q6B0.s6 PTrace1Q6B0.d7 PTrace1Q6B0.t7 PTrace1Q6B0.s7 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.singleCheck 6 i (Stream.powers 6) PTrace1Q6B0.s6 PTrace1Q6B0.d7 PTrace1Q6B0.t7 PTrace1Q6B0.s7 (Bank1J4.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 6 i (Stream.powers 6) PTrace1Q6B0.s7 PTrace1Q6B0.d8 PTrace1Q6B0.t8 PTrace1Q6B0.s8 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.singleCheck 6 i (Stream.powers 6) PTrace1Q6B0.s7 PTrace1Q6B0.d8 PTrace1Q6B0.t8 PTrace1Q6B0.s8 (Bank1J3.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 6 i (Stream.powers 6) PTrace1Q6B0.s8 PTrace1Q6B0.d9 PTrace1Q6B0.t9 PTrace1Q6B0.s9 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.singleCheck 6 i (Stream.powers 6) PTrace1Q6B0.s8 PTrace1Q6B0.d9 PTrace1Q6B0.t9 PTrace1Q6B0.s9 (Bank1J2.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 6 i (Stream.powers 6) PTrace1Q6B0.s9 PTrace1Q6B0.d10 PTrace1Q6B0.t10 PTrace1Q6B0.s10 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.singleCheck 6 i (Stream.powers 6) PTrace1Q6B0.s9 PTrace1Q6B0.d10 PTrace1Q6B0.t10 PTrace1Q6B0.s10 (Bank1J1.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 6 i (Stream.powers 6) PTrace1Q6B0.s10 PTrace1Q6B0.d11 PTrace1Q6B0.t11 PTrace1Q6B0.s11 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.singleCheck 6 i (Stream.powers 6) PTrace1Q6B0.s10 PTrace1Q6B0.d11 PTrace1Q6B0.t11 PTrace1Q6B0.s11 (Bank1J0.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B1
def s0:Vec:=capsFixture 1 1 6 0 0
def s1:Vec:=capsFixture 1 1 6 1 0
def d1:Vec:=capsFixture 1 1 6 1 1
def t1:Vec:=capsFixture 1 1 6 1 2
def s2:Vec:=capsFixture 1 1 6 2 0
def d2:Vec:=capsFixture 1 1 6 2 1
def t2:Vec:=capsFixture 1 1 6 2 2
def s3:Vec:=capsFixture 1 1 6 3 0
def d3:Vec:=capsFixture 1 1 6 3 1
def t3:Vec:=capsFixture 1 1 6 3 2
def s4:Vec:=capsFixture 1 1 6 4 0
def d4:Vec:=capsFixture 1 1 6 4 1
def t4:Vec:=capsFixture 1 1 6 4 2
def s5:Vec:=capsFixture 1 1 6 5 0
def d5:Vec:=capsFixture 1 1 6 5 1
def t5:Vec:=capsFixture 1 1 6 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q6B1.s0 PEnds1J5.ends i
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.startCheck PTrace1Q6B1.s0 PEnds1J5.ends i=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 6 i (Stream.powers 6) PTrace1Q6B1.s0 PTrace1Q6B1.d1 PTrace1Q6B1.t1 PTrace1Q6B1.s1 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.singleCheck 6 i (Stream.powers 6) PTrace1Q6B1.s0 PTrace1Q6B1.d1 PTrace1Q6B1.t1 PTrace1Q6B1.s1 (Bank1J4.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 6 i (Stream.powers 6) PTrace1Q6B1.s1 PTrace1Q6B1.d2 PTrace1Q6B1.t2 PTrace1Q6B1.s2 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.singleCheck 6 i (Stream.powers 6) PTrace1Q6B1.s1 PTrace1Q6B1.d2 PTrace1Q6B1.t2 PTrace1Q6B1.s2 (Bank1J3.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 6 i (Stream.powers 6) PTrace1Q6B1.s2 PTrace1Q6B1.d3 PTrace1Q6B1.t3 PTrace1Q6B1.s3 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.singleCheck 6 i (Stream.powers 6) PTrace1Q6B1.s2 PTrace1Q6B1.d3 PTrace1Q6B1.t3 PTrace1Q6B1.s3 (Bank1J2.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 6 i (Stream.powers 6) PTrace1Q6B1.s3 PTrace1Q6B1.d4 PTrace1Q6B1.t4 PTrace1Q6B1.s4 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.singleCheck 6 i (Stream.powers 6) PTrace1Q6B1.s3 PTrace1Q6B1.d4 PTrace1Q6B1.t4 PTrace1Q6B1.s4 (Bank1J1.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 6 i (Stream.powers 6) PTrace1Q6B1.s4 PTrace1Q6B1.d5 PTrace1Q6B1.t5 PTrace1Q6B1.s5 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.singleCheck 6 i (Stream.powers 6) PTrace1Q6B1.s4 PTrace1Q6B1.d5 PTrace1Q6B1.t5 PTrace1Q6B1.s5 (Bank1J0.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q6B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q6
theorem values:(Stream.cost 16 6 PTrace1Q6B0.s11,Stream.cost 16 6 PTrace1Q6B0.s5,Stream.cost 16 6 PTrace1Q6B1.s5)=(9454395691617496523182997700504,28509735367735259235678986127126004770898536150243,6734553225799835157080545995131030481733504801961):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q6
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B0
def s0:Vec:=capsFixture 1 0 7 0 0
def s1:Vec:=capsFixture 1 0 7 1 0
def d1:Vec:=capsFixture 1 0 7 1 1
def t1:Vec:=capsFixture 1 0 7 1 2
def s2:Vec:=capsFixture 1 0 7 2 0
def d2:Vec:=capsFixture 1 0 7 2 1
def t2:Vec:=capsFixture 1 0 7 2 2
def s3:Vec:=capsFixture 1 0 7 3 0
def d3:Vec:=capsFixture 1 0 7 3 1
def t3:Vec:=capsFixture 1 0 7 3 2
def s4:Vec:=capsFixture 1 0 7 4 0
def d4:Vec:=capsFixture 1 0 7 4 1
def t4:Vec:=capsFixture 1 0 7 4 2
def s5:Vec:=capsFixture 1 0 7 5 0
def d5:Vec:=capsFixture 1 0 7 5 1
def t5:Vec:=capsFixture 1 0 7 5 2
def s6:Vec:=capsFixture 1 0 7 6 0
def d6:Vec:=capsFixture 1 0 7 6 1
def t6:Vec:=capsFixture 1 0 7 6 2
def s7:Vec:=capsFixture 1 0 7 7 0
def d7:Vec:=capsFixture 1 0 7 7 1
def t7:Vec:=capsFixture 1 0 7 7 2
def s8:Vec:=capsFixture 1 0 7 8 0
def d8:Vec:=capsFixture 1 0 7 8 1
def t8:Vec:=capsFixture 1 0 7 8 2
def s9:Vec:=capsFixture 1 0 7 9 0
def d9:Vec:=capsFixture 1 0 7 9 1
def t9:Vec:=capsFixture 1 0 7 9 2
def s10:Vec:=capsFixture 1 0 7 10 0
def d10:Vec:=capsFixture 1 0 7 10 1
def t10:Vec:=capsFixture 1 0 7 10 2
def s11:Vec:=capsFixture 1 0 7 11 0
def d11:Vec:=capsFixture 1 0 7 11 1
def t11:Vec:=capsFixture 1 0 7 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q7B0.s0 PEnds1J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.startCheck PTrace1Q7B0.s0 PEnds1J11.ends i=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 7 i (Stream.powers 7) PTrace1Q7B0.s0 PTrace1Q7B0.d1 PTrace1Q7B0.t1 PTrace1Q7B0.s1 (Bank1J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.singleCheck 7 i (Stream.powers 7) PTrace1Q7B0.s0 PTrace1Q7B0.d1 PTrace1Q7B0.t1 PTrace1Q7B0.s1 (Bank1J10.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 7 i (Stream.powers 7) PTrace1Q7B0.s1 PTrace1Q7B0.d2 PTrace1Q7B0.t2 PTrace1Q7B0.s2 (Bank1J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.singleCheck 7 i (Stream.powers 7) PTrace1Q7B0.s1 PTrace1Q7B0.d2 PTrace1Q7B0.t2 PTrace1Q7B0.s2 (Bank1J9.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 7 i (Stream.powers 7) PTrace1Q7B0.s2 PTrace1Q7B0.d3 PTrace1Q7B0.t3 PTrace1Q7B0.s3 (Bank1J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.singleCheck 7 i (Stream.powers 7) PTrace1Q7B0.s2 PTrace1Q7B0.d3 PTrace1Q7B0.t3 PTrace1Q7B0.s3 (Bank1J8.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 7 i (Stream.powers 7) PTrace1Q7B0.s3 PTrace1Q7B0.d4 PTrace1Q7B0.t4 PTrace1Q7B0.s4 (Bank1J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.singleCheck 7 i (Stream.powers 7) PTrace1Q7B0.s3 PTrace1Q7B0.d4 PTrace1Q7B0.t4 PTrace1Q7B0.s4 (Bank1J7.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 7 i (Stream.powers 7) PTrace1Q7B0.s4 PTrace1Q7B0.d5 PTrace1Q7B0.t5 PTrace1Q7B0.s5 (Bank1J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.singleCheck 7 i (Stream.powers 7) PTrace1Q7B0.s4 PTrace1Q7B0.d5 PTrace1Q7B0.t5 PTrace1Q7B0.s5 (Bank1J6.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 7 i (Stream.powers 7) PTrace1Q7B0.s5 PTrace1Q7B0.d6 PTrace1Q7B0.t6 PTrace1Q7B0.s6 (Bank1J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.singleCheck 7 i (Stream.powers 7) PTrace1Q7B0.s5 PTrace1Q7B0.d6 PTrace1Q7B0.t6 PTrace1Q7B0.s6 (Bank1J5.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 7 i (Stream.powers 7) PTrace1Q7B0.s6 PTrace1Q7B0.d7 PTrace1Q7B0.t7 PTrace1Q7B0.s7 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.singleCheck 7 i (Stream.powers 7) PTrace1Q7B0.s6 PTrace1Q7B0.d7 PTrace1Q7B0.t7 PTrace1Q7B0.s7 (Bank1J4.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 7 i (Stream.powers 7) PTrace1Q7B0.s7 PTrace1Q7B0.d8 PTrace1Q7B0.t8 PTrace1Q7B0.s8 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.singleCheck 7 i (Stream.powers 7) PTrace1Q7B0.s7 PTrace1Q7B0.d8 PTrace1Q7B0.t8 PTrace1Q7B0.s8 (Bank1J3.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 7 i (Stream.powers 7) PTrace1Q7B0.s8 PTrace1Q7B0.d9 PTrace1Q7B0.t9 PTrace1Q7B0.s9 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.singleCheck 7 i (Stream.powers 7) PTrace1Q7B0.s8 PTrace1Q7B0.d9 PTrace1Q7B0.t9 PTrace1Q7B0.s9 (Bank1J2.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 7 i (Stream.powers 7) PTrace1Q7B0.s9 PTrace1Q7B0.d10 PTrace1Q7B0.t10 PTrace1Q7B0.s10 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.singleCheck 7 i (Stream.powers 7) PTrace1Q7B0.s9 PTrace1Q7B0.d10 PTrace1Q7B0.t10 PTrace1Q7B0.s10 (Bank1J1.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 7 i (Stream.powers 7) PTrace1Q7B0.s10 PTrace1Q7B0.d11 PTrace1Q7B0.t11 PTrace1Q7B0.s11 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.singleCheck 7 i (Stream.powers 7) PTrace1Q7B0.s10 PTrace1Q7B0.d11 PTrace1Q7B0.t11 PTrace1Q7B0.s11 (Bank1J0.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B1
def s0:Vec:=capsFixture 1 1 7 0 0
def s1:Vec:=capsFixture 1 1 7 1 0
def d1:Vec:=capsFixture 1 1 7 1 1
def t1:Vec:=capsFixture 1 1 7 1 2
def s2:Vec:=capsFixture 1 1 7 2 0
def d2:Vec:=capsFixture 1 1 7 2 1
def t2:Vec:=capsFixture 1 1 7 2 2
def s3:Vec:=capsFixture 1 1 7 3 0
def d3:Vec:=capsFixture 1 1 7 3 1
def t3:Vec:=capsFixture 1 1 7 3 2
def s4:Vec:=capsFixture 1 1 7 4 0
def d4:Vec:=capsFixture 1 1 7 4 1
def t4:Vec:=capsFixture 1 1 7 4 2
def s5:Vec:=capsFixture 1 1 7 5 0
def d5:Vec:=capsFixture 1 1 7 5 1
def t5:Vec:=capsFixture 1 1 7 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q7B1.s0 PEnds1J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.startCheck PTrace1Q7B1.s0 PEnds1J5.ends i=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 7 i (Stream.powers 7) PTrace1Q7B1.s0 PTrace1Q7B1.d1 PTrace1Q7B1.t1 PTrace1Q7B1.s1 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.singleCheck 7 i (Stream.powers 7) PTrace1Q7B1.s0 PTrace1Q7B1.d1 PTrace1Q7B1.t1 PTrace1Q7B1.s1 (Bank1J4.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 7 i (Stream.powers 7) PTrace1Q7B1.s1 PTrace1Q7B1.d2 PTrace1Q7B1.t2 PTrace1Q7B1.s2 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.singleCheck 7 i (Stream.powers 7) PTrace1Q7B1.s1 PTrace1Q7B1.d2 PTrace1Q7B1.t2 PTrace1Q7B1.s2 (Bank1J3.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 7 i (Stream.powers 7) PTrace1Q7B1.s2 PTrace1Q7B1.d3 PTrace1Q7B1.t3 PTrace1Q7B1.s3 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.singleCheck 7 i (Stream.powers 7) PTrace1Q7B1.s2 PTrace1Q7B1.d3 PTrace1Q7B1.t3 PTrace1Q7B1.s3 (Bank1J2.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 7 i (Stream.powers 7) PTrace1Q7B1.s3 PTrace1Q7B1.d4 PTrace1Q7B1.t4 PTrace1Q7B1.s4 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.singleCheck 7 i (Stream.powers 7) PTrace1Q7B1.s3 PTrace1Q7B1.d4 PTrace1Q7B1.t4 PTrace1Q7B1.s4 (Bank1J1.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 7 i (Stream.powers 7) PTrace1Q7B1.s4 PTrace1Q7B1.d5 PTrace1Q7B1.t5 PTrace1Q7B1.s5 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.singleCheck 7 i (Stream.powers 7) PTrace1Q7B1.s4 PTrace1Q7B1.d5 PTrace1Q7B1.t5 PTrace1Q7B1.s5 (Bank1J0.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q7B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q7
theorem values:(Stream.cost 16 7 PTrace1Q7B0.s11,Stream.cost 16 7 PTrace1Q7B0.s5,Stream.cost 16 7 PTrace1Q7B1.s5)=(32909394820871346727574018804504,59256737542808458671989876597377463882092523277109,14094192753580201844592994116287677353477112606162):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q7
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B0
def s0:Vec:=capsFixture 1 0 8 0 0
def s1:Vec:=capsFixture 1 0 8 1 0
def d1:Vec:=capsFixture 1 0 8 1 1
def t1:Vec:=capsFixture 1 0 8 1 2
def s2:Vec:=capsFixture 1 0 8 2 0
def d2:Vec:=capsFixture 1 0 8 2 1
def t2:Vec:=capsFixture 1 0 8 2 2
def s3:Vec:=capsFixture 1 0 8 3 0
def d3:Vec:=capsFixture 1 0 8 3 1
def t3:Vec:=capsFixture 1 0 8 3 2
def s4:Vec:=capsFixture 1 0 8 4 0
def d4:Vec:=capsFixture 1 0 8 4 1
def t4:Vec:=capsFixture 1 0 8 4 2
def s5:Vec:=capsFixture 1 0 8 5 0
def d5:Vec:=capsFixture 1 0 8 5 1
def t5:Vec:=capsFixture 1 0 8 5 2
def s6:Vec:=capsFixture 1 0 8 6 0
def d6:Vec:=capsFixture 1 0 8 6 1
def t6:Vec:=capsFixture 1 0 8 6 2
def s7:Vec:=capsFixture 1 0 8 7 0
def d7:Vec:=capsFixture 1 0 8 7 1
def t7:Vec:=capsFixture 1 0 8 7 2
def s8:Vec:=capsFixture 1 0 8 8 0
def d8:Vec:=capsFixture 1 0 8 8 1
def t8:Vec:=capsFixture 1 0 8 8 2
def s9:Vec:=capsFixture 1 0 8 9 0
def d9:Vec:=capsFixture 1 0 8 9 1
def t9:Vec:=capsFixture 1 0 8 9 2
def s10:Vec:=capsFixture 1 0 8 10 0
def d10:Vec:=capsFixture 1 0 8 10 1
def t10:Vec:=capsFixture 1 0 8 10 2
def s11:Vec:=capsFixture 1 0 8 11 0
def d11:Vec:=capsFixture 1 0 8 11 1
def t11:Vec:=capsFixture 1 0 8 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q8B0.s0 PEnds1J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.startCheck PTrace1Q8B0.s0 PEnds1J11.ends i=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 8 i (Stream.powers 8) PTrace1Q8B0.s0 PTrace1Q8B0.d1 PTrace1Q8B0.t1 PTrace1Q8B0.s1 (Bank1J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.singleCheck 8 i (Stream.powers 8) PTrace1Q8B0.s0 PTrace1Q8B0.d1 PTrace1Q8B0.t1 PTrace1Q8B0.s1 (Bank1J10.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 8 i (Stream.powers 8) PTrace1Q8B0.s1 PTrace1Q8B0.d2 PTrace1Q8B0.t2 PTrace1Q8B0.s2 (Bank1J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.singleCheck 8 i (Stream.powers 8) PTrace1Q8B0.s1 PTrace1Q8B0.d2 PTrace1Q8B0.t2 PTrace1Q8B0.s2 (Bank1J9.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 8 i (Stream.powers 8) PTrace1Q8B0.s2 PTrace1Q8B0.d3 PTrace1Q8B0.t3 PTrace1Q8B0.s3 (Bank1J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.singleCheck 8 i (Stream.powers 8) PTrace1Q8B0.s2 PTrace1Q8B0.d3 PTrace1Q8B0.t3 PTrace1Q8B0.s3 (Bank1J8.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 8 i (Stream.powers 8) PTrace1Q8B0.s3 PTrace1Q8B0.d4 PTrace1Q8B0.t4 PTrace1Q8B0.s4 (Bank1J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.singleCheck 8 i (Stream.powers 8) PTrace1Q8B0.s3 PTrace1Q8B0.d4 PTrace1Q8B0.t4 PTrace1Q8B0.s4 (Bank1J7.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 8 i (Stream.powers 8) PTrace1Q8B0.s4 PTrace1Q8B0.d5 PTrace1Q8B0.t5 PTrace1Q8B0.s5 (Bank1J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.singleCheck 8 i (Stream.powers 8) PTrace1Q8B0.s4 PTrace1Q8B0.d5 PTrace1Q8B0.t5 PTrace1Q8B0.s5 (Bank1J6.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 8 i (Stream.powers 8) PTrace1Q8B0.s5 PTrace1Q8B0.d6 PTrace1Q8B0.t6 PTrace1Q8B0.s6 (Bank1J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.singleCheck 8 i (Stream.powers 8) PTrace1Q8B0.s5 PTrace1Q8B0.d6 PTrace1Q8B0.t6 PTrace1Q8B0.s6 (Bank1J5.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 8 i (Stream.powers 8) PTrace1Q8B0.s6 PTrace1Q8B0.d7 PTrace1Q8B0.t7 PTrace1Q8B0.s7 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.singleCheck 8 i (Stream.powers 8) PTrace1Q8B0.s6 PTrace1Q8B0.d7 PTrace1Q8B0.t7 PTrace1Q8B0.s7 (Bank1J4.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 8 i (Stream.powers 8) PTrace1Q8B0.s7 PTrace1Q8B0.d8 PTrace1Q8B0.t8 PTrace1Q8B0.s8 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.singleCheck 8 i (Stream.powers 8) PTrace1Q8B0.s7 PTrace1Q8B0.d8 PTrace1Q8B0.t8 PTrace1Q8B0.s8 (Bank1J3.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 8 i (Stream.powers 8) PTrace1Q8B0.s8 PTrace1Q8B0.d9 PTrace1Q8B0.t9 PTrace1Q8B0.s9 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.singleCheck 8 i (Stream.powers 8) PTrace1Q8B0.s8 PTrace1Q8B0.d9 PTrace1Q8B0.t9 PTrace1Q8B0.s9 (Bank1J2.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 8 i (Stream.powers 8) PTrace1Q8B0.s9 PTrace1Q8B0.d10 PTrace1Q8B0.t10 PTrace1Q8B0.s10 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.singleCheck 8 i (Stream.powers 8) PTrace1Q8B0.s9 PTrace1Q8B0.d10 PTrace1Q8B0.t10 PTrace1Q8B0.s10 (Bank1J1.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 8 i (Stream.powers 8) PTrace1Q8B0.s10 PTrace1Q8B0.d11 PTrace1Q8B0.t11 PTrace1Q8B0.s11 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.singleCheck 8 i (Stream.powers 8) PTrace1Q8B0.s10 PTrace1Q8B0.d11 PTrace1Q8B0.t11 PTrace1Q8B0.s11 (Bank1J0.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B1
def s0:Vec:=capsFixture 1 1 8 0 0
def s1:Vec:=capsFixture 1 1 8 1 0
def d1:Vec:=capsFixture 1 1 8 1 1
def t1:Vec:=capsFixture 1 1 8 1 2
def s2:Vec:=capsFixture 1 1 8 2 0
def d2:Vec:=capsFixture 1 1 8 2 1
def t2:Vec:=capsFixture 1 1 8 2 2
def s3:Vec:=capsFixture 1 1 8 3 0
def d3:Vec:=capsFixture 1 1 8 3 1
def t3:Vec:=capsFixture 1 1 8 3 2
def s4:Vec:=capsFixture 1 1 8 4 0
def d4:Vec:=capsFixture 1 1 8 4 1
def t4:Vec:=capsFixture 1 1 8 4 2
def s5:Vec:=capsFixture 1 1 8 5 0
def d5:Vec:=capsFixture 1 1 8 5 1
def t5:Vec:=capsFixture 1 1 8 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q8B1.s0 PEnds1J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.startCheck PTrace1Q8B1.s0 PEnds1J5.ends i=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 8 i (Stream.powers 8) PTrace1Q8B1.s0 PTrace1Q8B1.d1 PTrace1Q8B1.t1 PTrace1Q8B1.s1 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.singleCheck 8 i (Stream.powers 8) PTrace1Q8B1.s0 PTrace1Q8B1.d1 PTrace1Q8B1.t1 PTrace1Q8B1.s1 (Bank1J4.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 8 i (Stream.powers 8) PTrace1Q8B1.s1 PTrace1Q8B1.d2 PTrace1Q8B1.t2 PTrace1Q8B1.s2 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.singleCheck 8 i (Stream.powers 8) PTrace1Q8B1.s1 PTrace1Q8B1.d2 PTrace1Q8B1.t2 PTrace1Q8B1.s2 (Bank1J3.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 8 i (Stream.powers 8) PTrace1Q8B1.s2 PTrace1Q8B1.d3 PTrace1Q8B1.t3 PTrace1Q8B1.s3 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.singleCheck 8 i (Stream.powers 8) PTrace1Q8B1.s2 PTrace1Q8B1.d3 PTrace1Q8B1.t3 PTrace1Q8B1.s3 (Bank1J2.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 8 i (Stream.powers 8) PTrace1Q8B1.s3 PTrace1Q8B1.d4 PTrace1Q8B1.t4 PTrace1Q8B1.s4 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.singleCheck 8 i (Stream.powers 8) PTrace1Q8B1.s3 PTrace1Q8B1.d4 PTrace1Q8B1.t4 PTrace1Q8B1.s4 (Bank1J1.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 8 i (Stream.powers 8) PTrace1Q8B1.s4 PTrace1Q8B1.d5 PTrace1Q8B1.t5 PTrace1Q8B1.s5 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.singleCheck 8 i (Stream.powers 8) PTrace1Q8B1.s4 PTrace1Q8B1.d5 PTrace1Q8B1.t5 PTrace1Q8B1.s5 (Bank1J0.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q8B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q8
theorem values:(Stream.cost 16 8 PTrace1Q8B0.s11,Stream.cost 16 8 PTrace1Q8B0.s5,Stream.cost 16 8 PTrace1Q8B1.s5)=(102093066156945426148982691669849,114121283840418479161900551008107877311688153870693,27325739130404638002953272939648510998162154891978):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q8
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B0
def s0:Vec:=capsFixture 1 0 9 0 0
def s1:Vec:=capsFixture 1 0 9 1 0
def d1:Vec:=capsFixture 1 0 9 1 1
def t1:Vec:=capsFixture 1 0 9 1 2
def s2:Vec:=capsFixture 1 0 9 2 0
def d2:Vec:=capsFixture 1 0 9 2 1
def t2:Vec:=capsFixture 1 0 9 2 2
def s3:Vec:=capsFixture 1 0 9 3 0
def d3:Vec:=capsFixture 1 0 9 3 1
def t3:Vec:=capsFixture 1 0 9 3 2
def s4:Vec:=capsFixture 1 0 9 4 0
def d4:Vec:=capsFixture 1 0 9 4 1
def t4:Vec:=capsFixture 1 0 9 4 2
def s5:Vec:=capsFixture 1 0 9 5 0
def d5:Vec:=capsFixture 1 0 9 5 1
def t5:Vec:=capsFixture 1 0 9 5 2
def s6:Vec:=capsFixture 1 0 9 6 0
def d6:Vec:=capsFixture 1 0 9 6 1
def t6:Vec:=capsFixture 1 0 9 6 2
def s7:Vec:=capsFixture 1 0 9 7 0
def d7:Vec:=capsFixture 1 0 9 7 1
def t7:Vec:=capsFixture 1 0 9 7 2
def s8:Vec:=capsFixture 1 0 9 8 0
def d8:Vec:=capsFixture 1 0 9 8 1
def t8:Vec:=capsFixture 1 0 9 8 2
def s9:Vec:=capsFixture 1 0 9 9 0
def d9:Vec:=capsFixture 1 0 9 9 1
def t9:Vec:=capsFixture 1 0 9 9 2
def s10:Vec:=capsFixture 1 0 9 10 0
def d10:Vec:=capsFixture 1 0 9 10 1
def t10:Vec:=capsFixture 1 0 9 10 2
def s11:Vec:=capsFixture 1 0 9 11 0
def d11:Vec:=capsFixture 1 0 9 11 1
def t11:Vec:=capsFixture 1 0 9 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q9B0.s0 PEnds1J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.startCheck PTrace1Q9B0.s0 PEnds1J11.ends i=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 9 i (Stream.powers 9) PTrace1Q9B0.s0 PTrace1Q9B0.d1 PTrace1Q9B0.t1 PTrace1Q9B0.s1 (Bank1J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.singleCheck 9 i (Stream.powers 9) PTrace1Q9B0.s0 PTrace1Q9B0.d1 PTrace1Q9B0.t1 PTrace1Q9B0.s1 (Bank1J10.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 9 i (Stream.powers 9) PTrace1Q9B0.s1 PTrace1Q9B0.d2 PTrace1Q9B0.t2 PTrace1Q9B0.s2 (Bank1J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.singleCheck 9 i (Stream.powers 9) PTrace1Q9B0.s1 PTrace1Q9B0.d2 PTrace1Q9B0.t2 PTrace1Q9B0.s2 (Bank1J9.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 9 i (Stream.powers 9) PTrace1Q9B0.s2 PTrace1Q9B0.d3 PTrace1Q9B0.t3 PTrace1Q9B0.s3 (Bank1J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.singleCheck 9 i (Stream.powers 9) PTrace1Q9B0.s2 PTrace1Q9B0.d3 PTrace1Q9B0.t3 PTrace1Q9B0.s3 (Bank1J8.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 9 i (Stream.powers 9) PTrace1Q9B0.s3 PTrace1Q9B0.d4 PTrace1Q9B0.t4 PTrace1Q9B0.s4 (Bank1J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.singleCheck 9 i (Stream.powers 9) PTrace1Q9B0.s3 PTrace1Q9B0.d4 PTrace1Q9B0.t4 PTrace1Q9B0.s4 (Bank1J7.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 9 i (Stream.powers 9) PTrace1Q9B0.s4 PTrace1Q9B0.d5 PTrace1Q9B0.t5 PTrace1Q9B0.s5 (Bank1J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.singleCheck 9 i (Stream.powers 9) PTrace1Q9B0.s4 PTrace1Q9B0.d5 PTrace1Q9B0.t5 PTrace1Q9B0.s5 (Bank1J6.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 9 i (Stream.powers 9) PTrace1Q9B0.s5 PTrace1Q9B0.d6 PTrace1Q9B0.t6 PTrace1Q9B0.s6 (Bank1J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.singleCheck 9 i (Stream.powers 9) PTrace1Q9B0.s5 PTrace1Q9B0.d6 PTrace1Q9B0.t6 PTrace1Q9B0.s6 (Bank1J5.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 9 i (Stream.powers 9) PTrace1Q9B0.s6 PTrace1Q9B0.d7 PTrace1Q9B0.t7 PTrace1Q9B0.s7 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.singleCheck 9 i (Stream.powers 9) PTrace1Q9B0.s6 PTrace1Q9B0.d7 PTrace1Q9B0.t7 PTrace1Q9B0.s7 (Bank1J4.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 9 i (Stream.powers 9) PTrace1Q9B0.s7 PTrace1Q9B0.d8 PTrace1Q9B0.t8 PTrace1Q9B0.s8 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.singleCheck 9 i (Stream.powers 9) PTrace1Q9B0.s7 PTrace1Q9B0.d8 PTrace1Q9B0.t8 PTrace1Q9B0.s8 (Bank1J3.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 9 i (Stream.powers 9) PTrace1Q9B0.s8 PTrace1Q9B0.d9 PTrace1Q9B0.t9 PTrace1Q9B0.s9 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.singleCheck 9 i (Stream.powers 9) PTrace1Q9B0.s8 PTrace1Q9B0.d9 PTrace1Q9B0.t9 PTrace1Q9B0.s9 (Bank1J2.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 9 i (Stream.powers 9) PTrace1Q9B0.s9 PTrace1Q9B0.d10 PTrace1Q9B0.t10 PTrace1Q9B0.s10 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.singleCheck 9 i (Stream.powers 9) PTrace1Q9B0.s9 PTrace1Q9B0.d10 PTrace1Q9B0.t10 PTrace1Q9B0.s10 (Bank1J1.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 9 i (Stream.powers 9) PTrace1Q9B0.s10 PTrace1Q9B0.d11 PTrace1Q9B0.t11 PTrace1Q9B0.s11 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.singleCheck 9 i (Stream.powers 9) PTrace1Q9B0.s10 PTrace1Q9B0.d11 PTrace1Q9B0.t11 PTrace1Q9B0.s11 (Bank1J0.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B1
def s0:Vec:=capsFixture 1 1 9 0 0
def s1:Vec:=capsFixture 1 1 9 1 0
def d1:Vec:=capsFixture 1 1 9 1 1
def t1:Vec:=capsFixture 1 1 9 1 2
def s2:Vec:=capsFixture 1 1 9 2 0
def d2:Vec:=capsFixture 1 1 9 2 1
def t2:Vec:=capsFixture 1 1 9 2 2
def s3:Vec:=capsFixture 1 1 9 3 0
def d3:Vec:=capsFixture 1 1 9 3 1
def t3:Vec:=capsFixture 1 1 9 3 2
def s4:Vec:=capsFixture 1 1 9 4 0
def d4:Vec:=capsFixture 1 1 9 4 1
def t4:Vec:=capsFixture 1 1 9 4 2
def s5:Vec:=capsFixture 1 1 9 5 0
def d5:Vec:=capsFixture 1 1 9 5 1
def t5:Vec:=capsFixture 1 1 9 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q9B1.s0 PEnds1J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.startCheck PTrace1Q9B1.s0 PEnds1J5.ends i=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 9 i (Stream.powers 9) PTrace1Q9B1.s0 PTrace1Q9B1.d1 PTrace1Q9B1.t1 PTrace1Q9B1.s1 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.singleCheck 9 i (Stream.powers 9) PTrace1Q9B1.s0 PTrace1Q9B1.d1 PTrace1Q9B1.t1 PTrace1Q9B1.s1 (Bank1J4.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 9 i (Stream.powers 9) PTrace1Q9B1.s1 PTrace1Q9B1.d2 PTrace1Q9B1.t2 PTrace1Q9B1.s2 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.singleCheck 9 i (Stream.powers 9) PTrace1Q9B1.s1 PTrace1Q9B1.d2 PTrace1Q9B1.t2 PTrace1Q9B1.s2 (Bank1J3.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 9 i (Stream.powers 9) PTrace1Q9B1.s2 PTrace1Q9B1.d3 PTrace1Q9B1.t3 PTrace1Q9B1.s3 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.singleCheck 9 i (Stream.powers 9) PTrace1Q9B1.s2 PTrace1Q9B1.d3 PTrace1Q9B1.t3 PTrace1Q9B1.s3 (Bank1J2.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 9 i (Stream.powers 9) PTrace1Q9B1.s3 PTrace1Q9B1.d4 PTrace1Q9B1.t4 PTrace1Q9B1.s4 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.singleCheck 9 i (Stream.powers 9) PTrace1Q9B1.s3 PTrace1Q9B1.d4 PTrace1Q9B1.t4 PTrace1Q9B1.s4 (Bank1J1.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 9 i (Stream.powers 9) PTrace1Q9B1.s4 PTrace1Q9B1.d5 PTrace1Q9B1.t5 PTrace1Q9B1.s5 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.singleCheck 9 i (Stream.powers 9) PTrace1Q9B1.s4 PTrace1Q9B1.d5 PTrace1Q9B1.t5 PTrace1Q9B1.s5 (Bank1J0.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q9B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q9
theorem values:(Stream.cost 16 9 PTrace1Q9B0.s11,Stream.cost 16 9 PTrace1Q9B0.s5,Stream.cost 16 9 PTrace1Q9B1.s5)=(289023461698495158552624909109020,207085387409615699886600273363877514498319756859068,49906198756397091204015978120897778594862642455139):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q9
end
