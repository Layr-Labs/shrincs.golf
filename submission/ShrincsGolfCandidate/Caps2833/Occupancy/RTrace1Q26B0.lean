import ShrincsGolfCandidate.Caps2833.Occupancy.CapsFixture
import ShrincsGolfCandidate.Caps2833.Occupancy.StreamKernel
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK1J9A48
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK1J0A48
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK1J1A48
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK1J3A48
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK1J5A48
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK1J7A48

set_option Elab.async false

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B0
def s0:Vec:=capsFixture 1 0 26 0 0
def s1:Vec:=capsFixture 1 0 26 1 0
def d1:Vec:=capsFixture 1 0 26 1 1
def t1:Vec:=capsFixture 1 0 26 1 2
def s2:Vec:=capsFixture 1 0 26 2 0
def d2:Vec:=capsFixture 1 0 26 2 1
def t2:Vec:=capsFixture 1 0 26 2 2
def s3:Vec:=capsFixture 1 0 26 3 0
def d3:Vec:=capsFixture 1 0 26 3 1
def t3:Vec:=capsFixture 1 0 26 3 2
def s4:Vec:=capsFixture 1 0 26 4 0
def d4:Vec:=capsFixture 1 0 26 4 1
def t4:Vec:=capsFixture 1 0 26 4 2
def s5:Vec:=capsFixture 1 0 26 5 0
def d5:Vec:=capsFixture 1 0 26 5 1
def t5:Vec:=capsFixture 1 0 26 5 2
def s6:Vec:=capsFixture 1 0 26 6 0
def d6:Vec:=capsFixture 1 0 26 6 1
def t6:Vec:=capsFixture 1 0 26 6 2
def s7:Vec:=capsFixture 1 0 26 7 0
def d7:Vec:=capsFixture 1 0 26 7 1
def t7:Vec:=capsFixture 1 0 26 7 2
def s8:Vec:=capsFixture 1 0 26 8 0
def d8:Vec:=capsFixture 1 0 26 8 1
def t8:Vec:=capsFixture 1 0 26 8 2
def s9:Vec:=capsFixture 1 0 26 9 0
def d9:Vec:=capsFixture 1 0 26 9 1
def t9:Vec:=capsFixture 1 0 26 9 2
def s10:Vec:=capsFixture 1 0 26 10 0
def d10:Vec:=capsFixture 1 0 26 10 1
def t10:Vec:=capsFixture 1 0 26 10 2
def s11:Vec:=capsFixture 1 0 26 11 0
def d11:Vec:=capsFixture 1 0 26 11 1
def t11:Vec:=capsFixture 1 0 26 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q26B0.s0 PEnds1J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 3 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 27 checkIt=true:=Stream.together 0 24 3 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤26):Stream.startCheck PTrace1Q26B0.s0 PEnds1J11.ends i=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 26 i (Stream.powers 26) PTrace1Q26B0.s0 PTrace1Q26B0.d1 PTrace1Q26B0.t1 PTrace1Q26B0.s1 (Bank1J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 3 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 27 checkIt=true:=Stream.together 0 24 3 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤26):Stream.singleCheck 26 i (Stream.powers 26) PTrace1Q26B0.s0 PTrace1Q26B0.d1 PTrace1Q26B0.t1 PTrace1Q26B0.s1 (Bank1J10.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 26 i (Stream.powers 26) PTrace1Q26B0.s1 PTrace1Q26B0.d2 PTrace1Q26B0.t2 PTrace1Q26B0.s2 (Bank1J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 3 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 27 checkIt=true:=Stream.together 0 24 3 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤26):Stream.singleCheck 26 i (Stream.powers 26) PTrace1Q26B0.s1 PTrace1Q26B0.d2 PTrace1Q26B0.t2 PTrace1Q26B0.s2 (Bank1J9.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 26 i (Stream.powers 26) PTrace1Q26B0.s2 PTrace1Q26B0.d3 PTrace1Q26B0.t3 PTrace1Q26B0.s3 (Bank1J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 3 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 27 checkIt=true:=Stream.together 0 24 3 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤26):Stream.singleCheck 26 i (Stream.powers 26) PTrace1Q26B0.s2 PTrace1Q26B0.d3 PTrace1Q26B0.t3 PTrace1Q26B0.s3 (Bank1J8.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 26 i (Stream.powers 26) PTrace1Q26B0.s3 PTrace1Q26B0.d4 PTrace1Q26B0.t4 PTrace1Q26B0.s4 (Bank1J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 3 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 27 checkIt=true:=Stream.together 0 24 3 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤26):Stream.singleCheck 26 i (Stream.powers 26) PTrace1Q26B0.s3 PTrace1Q26B0.d4 PTrace1Q26B0.t4 PTrace1Q26B0.s4 (Bank1J7.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 26 i (Stream.powers 26) PTrace1Q26B0.s4 PTrace1Q26B0.d5 PTrace1Q26B0.t5 PTrace1Q26B0.s5 (Bank1J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 3 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 27 checkIt=true:=Stream.together 0 24 3 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤26):Stream.singleCheck 26 i (Stream.powers 26) PTrace1Q26B0.s4 PTrace1Q26B0.d5 PTrace1Q26B0.t5 PTrace1Q26B0.s5 (Bank1J6.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 26 i (Stream.powers 26) PTrace1Q26B0.s5 PTrace1Q26B0.d6 PTrace1Q26B0.t6 PTrace1Q26B0.s6 (Bank1J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 3 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 27 checkIt=true:=Stream.together 0 24 3 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤26):Stream.singleCheck 26 i (Stream.powers 26) PTrace1Q26B0.s5 PTrace1Q26B0.d6 PTrace1Q26B0.t6 PTrace1Q26B0.s6 (Bank1J5.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 26 i (Stream.powers 26) PTrace1Q26B0.s6 PTrace1Q26B0.d7 PTrace1Q26B0.t7 PTrace1Q26B0.s7 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 3 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 27 checkIt=true:=Stream.together 0 24 3 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤26):Stream.singleCheck 26 i (Stream.powers 26) PTrace1Q26B0.s6 PTrace1Q26B0.d7 PTrace1Q26B0.t7 PTrace1Q26B0.s7 (Bank1J4.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 26 i (Stream.powers 26) PTrace1Q26B0.s7 PTrace1Q26B0.d8 PTrace1Q26B0.t8 PTrace1Q26B0.s8 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 3 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 27 checkIt=true:=Stream.together 0 24 3 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤26):Stream.singleCheck 26 i (Stream.powers 26) PTrace1Q26B0.s7 PTrace1Q26B0.d8 PTrace1Q26B0.t8 PTrace1Q26B0.s8 (Bank1J3.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 26 i (Stream.powers 26) PTrace1Q26B0.s8 PTrace1Q26B0.d9 PTrace1Q26B0.t9 PTrace1Q26B0.s9 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 3 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 27 checkIt=true:=Stream.together 0 24 3 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤26):Stream.singleCheck 26 i (Stream.powers 26) PTrace1Q26B0.s8 PTrace1Q26B0.d9 PTrace1Q26B0.t9 PTrace1Q26B0.s9 (Bank1J2.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 26 i (Stream.powers 26) PTrace1Q26B0.s9 PTrace1Q26B0.d10 PTrace1Q26B0.t10 PTrace1Q26B0.s10 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 3 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 27 checkIt=true:=Stream.together 0 24 3 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤26):Stream.singleCheck 26 i (Stream.powers 26) PTrace1Q26B0.s9 PTrace1Q26B0.d10 PTrace1Q26B0.t10 PTrace1Q26B0.s10 (Bank1J1.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 26 i (Stream.powers 26) PTrace1Q26B0.s10 PTrace1Q26B0.d11 PTrace1Q26B0.t11 PTrace1Q26B0.s11 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 3 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 27 checkIt=true:=Stream.together 0 24 3 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤26):Stream.singleCheck 26 i (Stream.powers 26) PTrace1Q26B0.s10 PTrace1Q26B0.d11 PTrace1Q26B0.t11 PTrace1Q26B0.s11 (Bank1J0.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B1
def s0:Vec:=capsFixture 1 1 26 0 0
def s1:Vec:=capsFixture 1 1 26 1 0
def d1:Vec:=capsFixture 1 1 26 1 1
def t1:Vec:=capsFixture 1 1 26 1 2
def s2:Vec:=capsFixture 1 1 26 2 0
def d2:Vec:=capsFixture 1 1 26 2 1
def t2:Vec:=capsFixture 1 1 26 2 2
def s3:Vec:=capsFixture 1 1 26 3 0
def d3:Vec:=capsFixture 1 1 26 3 1
def t3:Vec:=capsFixture 1 1 26 3 2
def s4:Vec:=capsFixture 1 1 26 4 0
def d4:Vec:=capsFixture 1 1 26 4 1
def t4:Vec:=capsFixture 1 1 26 4 2
def s5:Vec:=capsFixture 1 1 26 5 0
def d5:Vec:=capsFixture 1 1 26 5 1
def t5:Vec:=capsFixture 1 1 26 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q26B1.s0 PEnds1J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 3 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 27 checkIt=true:=Stream.together 0 24 3 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤26):Stream.startCheck PTrace1Q26B1.s0 PEnds1J5.ends i=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 26 i (Stream.powers 26) PTrace1Q26B1.s0 PTrace1Q26B1.d1 PTrace1Q26B1.t1 PTrace1Q26B1.s1 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 3 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 27 checkIt=true:=Stream.together 0 24 3 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤26):Stream.singleCheck 26 i (Stream.powers 26) PTrace1Q26B1.s0 PTrace1Q26B1.d1 PTrace1Q26B1.t1 PTrace1Q26B1.s1 (Bank1J4.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 26 i (Stream.powers 26) PTrace1Q26B1.s1 PTrace1Q26B1.d2 PTrace1Q26B1.t2 PTrace1Q26B1.s2 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 3 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 27 checkIt=true:=Stream.together 0 24 3 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤26):Stream.singleCheck 26 i (Stream.powers 26) PTrace1Q26B1.s1 PTrace1Q26B1.d2 PTrace1Q26B1.t2 PTrace1Q26B1.s2 (Bank1J3.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 26 i (Stream.powers 26) PTrace1Q26B1.s2 PTrace1Q26B1.d3 PTrace1Q26B1.t3 PTrace1Q26B1.s3 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 3 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 27 checkIt=true:=Stream.together 0 24 3 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤26):Stream.singleCheck 26 i (Stream.powers 26) PTrace1Q26B1.s2 PTrace1Q26B1.d3 PTrace1Q26B1.t3 PTrace1Q26B1.s3 (Bank1J2.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 26 i (Stream.powers 26) PTrace1Q26B1.s3 PTrace1Q26B1.d4 PTrace1Q26B1.t4 PTrace1Q26B1.s4 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 3 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 27 checkIt=true:=Stream.together 0 24 3 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤26):Stream.singleCheck 26 i (Stream.powers 26) PTrace1Q26B1.s3 PTrace1Q26B1.d4 PTrace1Q26B1.t4 PTrace1Q26B1.s4 (Bank1J1.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 26 i (Stream.powers 26) PTrace1Q26B1.s4 PTrace1Q26B1.d5 PTrace1Q26B1.t5 PTrace1Q26B1.s5 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 3 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 27 checkIt=true:=Stream.together 0 24 3 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤26):Stream.singleCheck 26 i (Stream.powers 26) PTrace1Q26B1.s4 PTrace1Q26B1.d5 PTrace1Q26B1.t5 PTrace1Q26B1.s5 (Bank1J0.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q26B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q26
theorem values:(Stream.cost 16 26 PTrace1Q26B0.s11,Stream.cost 16 26 PTrace1Q26B0.s5,Stream.cost 16 26 PTrace1Q26B1.s5)=(25939432764617546273319459341409031513,105543797630581470859441336056665550278918952485531185,27528885184888074708770889978397418593263562883803627):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q26
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B0
def s0:Vec:=capsFixture 1 0 28 0 0
def s1:Vec:=capsFixture 1 0 28 1 0
def d1:Vec:=capsFixture 1 0 28 1 1
def t1:Vec:=capsFixture 1 0 28 1 2
def s2:Vec:=capsFixture 1 0 28 2 0
def d2:Vec:=capsFixture 1 0 28 2 1
def t2:Vec:=capsFixture 1 0 28 2 2
def s3:Vec:=capsFixture 1 0 28 3 0
def d3:Vec:=capsFixture 1 0 28 3 1
def t3:Vec:=capsFixture 1 0 28 3 2
def s4:Vec:=capsFixture 1 0 28 4 0
def d4:Vec:=capsFixture 1 0 28 4 1
def t4:Vec:=capsFixture 1 0 28 4 2
def s5:Vec:=capsFixture 1 0 28 5 0
def d5:Vec:=capsFixture 1 0 28 5 1
def t5:Vec:=capsFixture 1 0 28 5 2
def s6:Vec:=capsFixture 1 0 28 6 0
def d6:Vec:=capsFixture 1 0 28 6 1
def t6:Vec:=capsFixture 1 0 28 6 2
def s7:Vec:=capsFixture 1 0 28 7 0
def d7:Vec:=capsFixture 1 0 28 7 1
def t7:Vec:=capsFixture 1 0 28 7 2
def s8:Vec:=capsFixture 1 0 28 8 0
def d8:Vec:=capsFixture 1 0 28 8 1
def t8:Vec:=capsFixture 1 0 28 8 2
def s9:Vec:=capsFixture 1 0 28 9 0
def d9:Vec:=capsFixture 1 0 28 9 1
def t9:Vec:=capsFixture 1 0 28 9 2
def s10:Vec:=capsFixture 1 0 28 10 0
def d10:Vec:=capsFixture 1 0 28 10 1
def t10:Vec:=capsFixture 1 0 28 10 2
def s11:Vec:=capsFixture 1 0 28 11 0
def d11:Vec:=capsFixture 1 0 28 11 1
def t11:Vec:=capsFixture 1 0 28 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q28B0.s0 PEnds1J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.startCheck PTrace1Q28B0.s0 PEnds1J11.ends i=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 28 i (Stream.powers 28) PTrace1Q28B0.s0 PTrace1Q28B0.d1 PTrace1Q28B0.t1 PTrace1Q28B0.s1 (Bank1J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.singleCheck 28 i (Stream.powers 28) PTrace1Q28B0.s0 PTrace1Q28B0.d1 PTrace1Q28B0.t1 PTrace1Q28B0.s1 (Bank1J10.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 28 i (Stream.powers 28) PTrace1Q28B0.s1 PTrace1Q28B0.d2 PTrace1Q28B0.t2 PTrace1Q28B0.s2 (Bank1J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.singleCheck 28 i (Stream.powers 28) PTrace1Q28B0.s1 PTrace1Q28B0.d2 PTrace1Q28B0.t2 PTrace1Q28B0.s2 (Bank1J9.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 28 i (Stream.powers 28) PTrace1Q28B0.s2 PTrace1Q28B0.d3 PTrace1Q28B0.t3 PTrace1Q28B0.s3 (Bank1J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.singleCheck 28 i (Stream.powers 28) PTrace1Q28B0.s2 PTrace1Q28B0.d3 PTrace1Q28B0.t3 PTrace1Q28B0.s3 (Bank1J8.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 28 i (Stream.powers 28) PTrace1Q28B0.s3 PTrace1Q28B0.d4 PTrace1Q28B0.t4 PTrace1Q28B0.s4 (Bank1J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.singleCheck 28 i (Stream.powers 28) PTrace1Q28B0.s3 PTrace1Q28B0.d4 PTrace1Q28B0.t4 PTrace1Q28B0.s4 (Bank1J7.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 28 i (Stream.powers 28) PTrace1Q28B0.s4 PTrace1Q28B0.d5 PTrace1Q28B0.t5 PTrace1Q28B0.s5 (Bank1J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.singleCheck 28 i (Stream.powers 28) PTrace1Q28B0.s4 PTrace1Q28B0.d5 PTrace1Q28B0.t5 PTrace1Q28B0.s5 (Bank1J6.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 28 i (Stream.powers 28) PTrace1Q28B0.s5 PTrace1Q28B0.d6 PTrace1Q28B0.t6 PTrace1Q28B0.s6 (Bank1J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.singleCheck 28 i (Stream.powers 28) PTrace1Q28B0.s5 PTrace1Q28B0.d6 PTrace1Q28B0.t6 PTrace1Q28B0.s6 (Bank1J5.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 28 i (Stream.powers 28) PTrace1Q28B0.s6 PTrace1Q28B0.d7 PTrace1Q28B0.t7 PTrace1Q28B0.s7 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.singleCheck 28 i (Stream.powers 28) PTrace1Q28B0.s6 PTrace1Q28B0.d7 PTrace1Q28B0.t7 PTrace1Q28B0.s7 (Bank1J4.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 28 i (Stream.powers 28) PTrace1Q28B0.s7 PTrace1Q28B0.d8 PTrace1Q28B0.t8 PTrace1Q28B0.s8 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.singleCheck 28 i (Stream.powers 28) PTrace1Q28B0.s7 PTrace1Q28B0.d8 PTrace1Q28B0.t8 PTrace1Q28B0.s8 (Bank1J3.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 28 i (Stream.powers 28) PTrace1Q28B0.s8 PTrace1Q28B0.d9 PTrace1Q28B0.t9 PTrace1Q28B0.s9 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.singleCheck 28 i (Stream.powers 28) PTrace1Q28B0.s8 PTrace1Q28B0.d9 PTrace1Q28B0.t9 PTrace1Q28B0.s9 (Bank1J2.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 28 i (Stream.powers 28) PTrace1Q28B0.s9 PTrace1Q28B0.d10 PTrace1Q28B0.t10 PTrace1Q28B0.s10 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.singleCheck 28 i (Stream.powers 28) PTrace1Q28B0.s9 PTrace1Q28B0.d10 PTrace1Q28B0.t10 PTrace1Q28B0.s10 (Bank1J1.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 28 i (Stream.powers 28) PTrace1Q28B0.s10 PTrace1Q28B0.d11 PTrace1Q28B0.t11 PTrace1Q28B0.s11 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.singleCheck 28 i (Stream.powers 28) PTrace1Q28B0.s10 PTrace1Q28B0.d11 PTrace1Q28B0.t11 PTrace1Q28B0.s11 (Bank1J0.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B1
def s0:Vec:=capsFixture 1 1 28 0 0
def s1:Vec:=capsFixture 1 1 28 1 0
def d1:Vec:=capsFixture 1 1 28 1 1
def t1:Vec:=capsFixture 1 1 28 1 2
def s2:Vec:=capsFixture 1 1 28 2 0
def d2:Vec:=capsFixture 1 1 28 2 1
def t2:Vec:=capsFixture 1 1 28 2 2
def s3:Vec:=capsFixture 1 1 28 3 0
def d3:Vec:=capsFixture 1 1 28 3 1
def t3:Vec:=capsFixture 1 1 28 3 2
def s4:Vec:=capsFixture 1 1 28 4 0
def d4:Vec:=capsFixture 1 1 28 4 1
def t4:Vec:=capsFixture 1 1 28 4 2
def s5:Vec:=capsFixture 1 1 28 5 0
def d5:Vec:=capsFixture 1 1 28 5 1
def t5:Vec:=capsFixture 1 1 28 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q28B1.s0 PEnds1J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.startCheck PTrace1Q28B1.s0 PEnds1J5.ends i=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 28 i (Stream.powers 28) PTrace1Q28B1.s0 PTrace1Q28B1.d1 PTrace1Q28B1.t1 PTrace1Q28B1.s1 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.singleCheck 28 i (Stream.powers 28) PTrace1Q28B1.s0 PTrace1Q28B1.d1 PTrace1Q28B1.t1 PTrace1Q28B1.s1 (Bank1J4.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 28 i (Stream.powers 28) PTrace1Q28B1.s1 PTrace1Q28B1.d2 PTrace1Q28B1.t2 PTrace1Q28B1.s2 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.singleCheck 28 i (Stream.powers 28) PTrace1Q28B1.s1 PTrace1Q28B1.d2 PTrace1Q28B1.t2 PTrace1Q28B1.s2 (Bank1J3.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 28 i (Stream.powers 28) PTrace1Q28B1.s2 PTrace1Q28B1.d3 PTrace1Q28B1.t3 PTrace1Q28B1.s3 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.singleCheck 28 i (Stream.powers 28) PTrace1Q28B1.s2 PTrace1Q28B1.d3 PTrace1Q28B1.t3 PTrace1Q28B1.s3 (Bank1J2.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 28 i (Stream.powers 28) PTrace1Q28B1.s3 PTrace1Q28B1.d4 PTrace1Q28B1.t4 PTrace1Q28B1.s4 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.singleCheck 28 i (Stream.powers 28) PTrace1Q28B1.s3 PTrace1Q28B1.d4 PTrace1Q28B1.t4 PTrace1Q28B1.s4 (Bank1J1.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 28 i (Stream.powers 28) PTrace1Q28B1.s4 PTrace1Q28B1.d5 PTrace1Q28B1.t5 PTrace1Q28B1.s5 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.singleCheck 28 i (Stream.powers 28) PTrace1Q28B1.s4 PTrace1Q28B1.d5 PTrace1Q28B1.t5 PTrace1Q28B1.s5 (Bank1J0.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q28B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q28
theorem values:(Stream.cost 16 28 PTrace1Q28B0.s11,Stream.cost 16 28 PTrace1Q28B0.s5,Stream.cost 16 28 PTrace1Q28B1.s5)=(66956345576689562777092340952364747177,173949213429403137375335169369963280202779850238395609,45676168698045894218164119379880160383609646334213504):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q28
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B0
def s0:Vec:=capsFixture 1 0 2 0 0
def s1:Vec:=capsFixture 1 0 2 1 0
def d1:Vec:=capsFixture 1 0 2 1 1
def t1:Vec:=capsFixture 1 0 2 1 2
def s2:Vec:=capsFixture 1 0 2 2 0
def d2:Vec:=capsFixture 1 0 2 2 1
def t2:Vec:=capsFixture 1 0 2 2 2
def s3:Vec:=capsFixture 1 0 2 3 0
def d3:Vec:=capsFixture 1 0 2 3 1
def t3:Vec:=capsFixture 1 0 2 3 2
def s4:Vec:=capsFixture 1 0 2 4 0
def d4:Vec:=capsFixture 1 0 2 4 1
def t4:Vec:=capsFixture 1 0 2 4 2
def s5:Vec:=capsFixture 1 0 2 5 0
def d5:Vec:=capsFixture 1 0 2 5 1
def t5:Vec:=capsFixture 1 0 2 5 2
def s6:Vec:=capsFixture 1 0 2 6 0
def d6:Vec:=capsFixture 1 0 2 6 1
def t6:Vec:=capsFixture 1 0 2 6 2
def s7:Vec:=capsFixture 1 0 2 7 0
def d7:Vec:=capsFixture 1 0 2 7 1
def t7:Vec:=capsFixture 1 0 2 7 2
def s8:Vec:=capsFixture 1 0 2 8 0
def d8:Vec:=capsFixture 1 0 2 8 1
def t8:Vec:=capsFixture 1 0 2 8 2
def s9:Vec:=capsFixture 1 0 2 9 0
def d9:Vec:=capsFixture 1 0 2 9 1
def t9:Vec:=capsFixture 1 0 2 9 2
def s10:Vec:=capsFixture 1 0 2 10 0
def d10:Vec:=capsFixture 1 0 2 10 1
def t10:Vec:=capsFixture 1 0 2 10 2
def s11:Vec:=capsFixture 1 0 2 11 0
def d11:Vec:=capsFixture 1 0 2 11 1
def t11:Vec:=capsFixture 1 0 2 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q2B0.s0 PEnds1J11.ends i
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.startCheck PTrace1Q2B0.s0 PEnds1J11.ends i=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 2 i (Stream.powers 2) PTrace1Q2B0.s0 PTrace1Q2B0.d1 PTrace1Q2B0.t1 PTrace1Q2B0.s1 (Bank1J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.singleCheck 2 i (Stream.powers 2) PTrace1Q2B0.s0 PTrace1Q2B0.d1 PTrace1Q2B0.t1 PTrace1Q2B0.s1 (Bank1J10.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 2 i (Stream.powers 2) PTrace1Q2B0.s1 PTrace1Q2B0.d2 PTrace1Q2B0.t2 PTrace1Q2B0.s2 (Bank1J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.singleCheck 2 i (Stream.powers 2) PTrace1Q2B0.s1 PTrace1Q2B0.d2 PTrace1Q2B0.t2 PTrace1Q2B0.s2 (Bank1J9.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 2 i (Stream.powers 2) PTrace1Q2B0.s2 PTrace1Q2B0.d3 PTrace1Q2B0.t3 PTrace1Q2B0.s3 (Bank1J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.singleCheck 2 i (Stream.powers 2) PTrace1Q2B0.s2 PTrace1Q2B0.d3 PTrace1Q2B0.t3 PTrace1Q2B0.s3 (Bank1J8.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 2 i (Stream.powers 2) PTrace1Q2B0.s3 PTrace1Q2B0.d4 PTrace1Q2B0.t4 PTrace1Q2B0.s4 (Bank1J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.singleCheck 2 i (Stream.powers 2) PTrace1Q2B0.s3 PTrace1Q2B0.d4 PTrace1Q2B0.t4 PTrace1Q2B0.s4 (Bank1J7.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 2 i (Stream.powers 2) PTrace1Q2B0.s4 PTrace1Q2B0.d5 PTrace1Q2B0.t5 PTrace1Q2B0.s5 (Bank1J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.singleCheck 2 i (Stream.powers 2) PTrace1Q2B0.s4 PTrace1Q2B0.d5 PTrace1Q2B0.t5 PTrace1Q2B0.s5 (Bank1J6.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 2 i (Stream.powers 2) PTrace1Q2B0.s5 PTrace1Q2B0.d6 PTrace1Q2B0.t6 PTrace1Q2B0.s6 (Bank1J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.singleCheck 2 i (Stream.powers 2) PTrace1Q2B0.s5 PTrace1Q2B0.d6 PTrace1Q2B0.t6 PTrace1Q2B0.s6 (Bank1J5.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 2 i (Stream.powers 2) PTrace1Q2B0.s6 PTrace1Q2B0.d7 PTrace1Q2B0.t7 PTrace1Q2B0.s7 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.singleCheck 2 i (Stream.powers 2) PTrace1Q2B0.s6 PTrace1Q2B0.d7 PTrace1Q2B0.t7 PTrace1Q2B0.s7 (Bank1J4.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 2 i (Stream.powers 2) PTrace1Q2B0.s7 PTrace1Q2B0.d8 PTrace1Q2B0.t8 PTrace1Q2B0.s8 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.singleCheck 2 i (Stream.powers 2) PTrace1Q2B0.s7 PTrace1Q2B0.d8 PTrace1Q2B0.t8 PTrace1Q2B0.s8 (Bank1J3.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 2 i (Stream.powers 2) PTrace1Q2B0.s8 PTrace1Q2B0.d9 PTrace1Q2B0.t9 PTrace1Q2B0.s9 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.singleCheck 2 i (Stream.powers 2) PTrace1Q2B0.s8 PTrace1Q2B0.d9 PTrace1Q2B0.t9 PTrace1Q2B0.s9 (Bank1J2.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 2 i (Stream.powers 2) PTrace1Q2B0.s9 PTrace1Q2B0.d10 PTrace1Q2B0.t10 PTrace1Q2B0.s10 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.singleCheck 2 i (Stream.powers 2) PTrace1Q2B0.s9 PTrace1Q2B0.d10 PTrace1Q2B0.t10 PTrace1Q2B0.s10 (Bank1J1.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 2 i (Stream.powers 2) PTrace1Q2B0.s10 PTrace1Q2B0.d11 PTrace1Q2B0.t11 PTrace1Q2B0.s11 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.singleCheck 2 i (Stream.powers 2) PTrace1Q2B0.s10 PTrace1Q2B0.d11 PTrace1Q2B0.t11 PTrace1Q2B0.s11 (Bank1J0.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B1
def s0:Vec:=capsFixture 1 1 2 0 0
def s1:Vec:=capsFixture 1 1 2 1 0
def d1:Vec:=capsFixture 1 1 2 1 1
def t1:Vec:=capsFixture 1 1 2 1 2
def s2:Vec:=capsFixture 1 1 2 2 0
def d2:Vec:=capsFixture 1 1 2 2 1
def t2:Vec:=capsFixture 1 1 2 2 2
def s3:Vec:=capsFixture 1 1 2 3 0
def d3:Vec:=capsFixture 1 1 2 3 1
def t3:Vec:=capsFixture 1 1 2 3 2
def s4:Vec:=capsFixture 1 1 2 4 0
def d4:Vec:=capsFixture 1 1 2 4 1
def t4:Vec:=capsFixture 1 1 2 4 2
def s5:Vec:=capsFixture 1 1 2 5 0
def d5:Vec:=capsFixture 1 1 2 5 1
def t5:Vec:=capsFixture 1 1 2 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q2B1.s0 PEnds1J5.ends i
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.startCheck PTrace1Q2B1.s0 PEnds1J5.ends i=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 2 i (Stream.powers 2) PTrace1Q2B1.s0 PTrace1Q2B1.d1 PTrace1Q2B1.t1 PTrace1Q2B1.s1 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.singleCheck 2 i (Stream.powers 2) PTrace1Q2B1.s0 PTrace1Q2B1.d1 PTrace1Q2B1.t1 PTrace1Q2B1.s1 (Bank1J4.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 2 i (Stream.powers 2) PTrace1Q2B1.s1 PTrace1Q2B1.d2 PTrace1Q2B1.t2 PTrace1Q2B1.s2 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.singleCheck 2 i (Stream.powers 2) PTrace1Q2B1.s1 PTrace1Q2B1.d2 PTrace1Q2B1.t2 PTrace1Q2B1.s2 (Bank1J3.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 2 i (Stream.powers 2) PTrace1Q2B1.s2 PTrace1Q2B1.d3 PTrace1Q2B1.t3 PTrace1Q2B1.s3 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.singleCheck 2 i (Stream.powers 2) PTrace1Q2B1.s2 PTrace1Q2B1.d3 PTrace1Q2B1.t3 PTrace1Q2B1.s3 (Bank1J2.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 2 i (Stream.powers 2) PTrace1Q2B1.s3 PTrace1Q2B1.d4 PTrace1Q2B1.t4 PTrace1Q2B1.s4 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.singleCheck 2 i (Stream.powers 2) PTrace1Q2B1.s3 PTrace1Q2B1.d4 PTrace1Q2B1.t4 PTrace1Q2B1.s4 (Bank1J1.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 2 i (Stream.powers 2) PTrace1Q2B1.s4 PTrace1Q2B1.d5 PTrace1Q2B1.t5 PTrace1Q2B1.s5 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.singleCheck 2 i (Stream.powers 2) PTrace1Q2B1.s4 PTrace1Q2B1.d5 PTrace1Q2B1.t5 PTrace1Q2B1.s5 (Bank1J0.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q2B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q2
theorem values:(Stream.cost 16 2 PTrace1Q2B0.s11,Stream.cost 16 2 PTrace1Q2B0.s5,Stream.cost 16 2 PTrace1Q2B1.s5)=(5252774521574639202341294883,252637112548742138165522823874878473587364768571,58459848621879178856466227615212752623246295972):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q2
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B0
def s0:Vec:=capsFixture 1 0 30 0 0
def s1:Vec:=capsFixture 1 0 30 1 0
def d1:Vec:=capsFixture 1 0 30 1 1
def t1:Vec:=capsFixture 1 0 30 1 2
def s2:Vec:=capsFixture 1 0 30 2 0
def d2:Vec:=capsFixture 1 0 30 2 1
def t2:Vec:=capsFixture 1 0 30 2 2
def s3:Vec:=capsFixture 1 0 30 3 0
def d3:Vec:=capsFixture 1 0 30 3 1
def t3:Vec:=capsFixture 1 0 30 3 2
def s4:Vec:=capsFixture 1 0 30 4 0
def d4:Vec:=capsFixture 1 0 30 4 1
def t4:Vec:=capsFixture 1 0 30 4 2
def s5:Vec:=capsFixture 1 0 30 5 0
def d5:Vec:=capsFixture 1 0 30 5 1
def t5:Vec:=capsFixture 1 0 30 5 2
def s6:Vec:=capsFixture 1 0 30 6 0
def d6:Vec:=capsFixture 1 0 30 6 1
def t6:Vec:=capsFixture 1 0 30 6 2
def s7:Vec:=capsFixture 1 0 30 7 0
def d7:Vec:=capsFixture 1 0 30 7 1
def t7:Vec:=capsFixture 1 0 30 7 2
def s8:Vec:=capsFixture 1 0 30 8 0
def d8:Vec:=capsFixture 1 0 30 8 1
def t8:Vec:=capsFixture 1 0 30 8 2
def s9:Vec:=capsFixture 1 0 30 9 0
def d9:Vec:=capsFixture 1 0 30 9 1
def t9:Vec:=capsFixture 1 0 30 9 2
def s10:Vec:=capsFixture 1 0 30 10 0
def d10:Vec:=capsFixture 1 0 30 10 1
def t10:Vec:=capsFixture 1 0 30 10 2
def s11:Vec:=capsFixture 1 0 30 11 0
def d11:Vec:=capsFixture 1 0 30 11 1
def t11:Vec:=capsFixture 1 0 30 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q30B0.s0 PEnds1J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 7 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 31 checkIt=true:=Stream.together 0 24 7 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤30):Stream.startCheck PTrace1Q30B0.s0 PEnds1J11.ends i=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 30 i (Stream.powers 30) PTrace1Q30B0.s0 PTrace1Q30B0.d1 PTrace1Q30B0.t1 PTrace1Q30B0.s1 (Bank1J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 7 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 31 checkIt=true:=Stream.together 0 24 7 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤30):Stream.singleCheck 30 i (Stream.powers 30) PTrace1Q30B0.s0 PTrace1Q30B0.d1 PTrace1Q30B0.t1 PTrace1Q30B0.s1 (Bank1J10.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 30 i (Stream.powers 30) PTrace1Q30B0.s1 PTrace1Q30B0.d2 PTrace1Q30B0.t2 PTrace1Q30B0.s2 (Bank1J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 7 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 31 checkIt=true:=Stream.together 0 24 7 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤30):Stream.singleCheck 30 i (Stream.powers 30) PTrace1Q30B0.s1 PTrace1Q30B0.d2 PTrace1Q30B0.t2 PTrace1Q30B0.s2 (Bank1J9.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 30 i (Stream.powers 30) PTrace1Q30B0.s2 PTrace1Q30B0.d3 PTrace1Q30B0.t3 PTrace1Q30B0.s3 (Bank1J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 7 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 31 checkIt=true:=Stream.together 0 24 7 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤30):Stream.singleCheck 30 i (Stream.powers 30) PTrace1Q30B0.s2 PTrace1Q30B0.d3 PTrace1Q30B0.t3 PTrace1Q30B0.s3 (Bank1J8.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 30 i (Stream.powers 30) PTrace1Q30B0.s3 PTrace1Q30B0.d4 PTrace1Q30B0.t4 PTrace1Q30B0.s4 (Bank1J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 7 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 31 checkIt=true:=Stream.together 0 24 7 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤30):Stream.singleCheck 30 i (Stream.powers 30) PTrace1Q30B0.s3 PTrace1Q30B0.d4 PTrace1Q30B0.t4 PTrace1Q30B0.s4 (Bank1J7.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 30 i (Stream.powers 30) PTrace1Q30B0.s4 PTrace1Q30B0.d5 PTrace1Q30B0.t5 PTrace1Q30B0.s5 (Bank1J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 7 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 31 checkIt=true:=Stream.together 0 24 7 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤30):Stream.singleCheck 30 i (Stream.powers 30) PTrace1Q30B0.s4 PTrace1Q30B0.d5 PTrace1Q30B0.t5 PTrace1Q30B0.s5 (Bank1J6.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 30 i (Stream.powers 30) PTrace1Q30B0.s5 PTrace1Q30B0.d6 PTrace1Q30B0.t6 PTrace1Q30B0.s6 (Bank1J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 7 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 31 checkIt=true:=Stream.together 0 24 7 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤30):Stream.singleCheck 30 i (Stream.powers 30) PTrace1Q30B0.s5 PTrace1Q30B0.d6 PTrace1Q30B0.t6 PTrace1Q30B0.s6 (Bank1J5.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 30 i (Stream.powers 30) PTrace1Q30B0.s6 PTrace1Q30B0.d7 PTrace1Q30B0.t7 PTrace1Q30B0.s7 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 7 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 31 checkIt=true:=Stream.together 0 24 7 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤30):Stream.singleCheck 30 i (Stream.powers 30) PTrace1Q30B0.s6 PTrace1Q30B0.d7 PTrace1Q30B0.t7 PTrace1Q30B0.s7 (Bank1J4.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 30 i (Stream.powers 30) PTrace1Q30B0.s7 PTrace1Q30B0.d8 PTrace1Q30B0.t8 PTrace1Q30B0.s8 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 7 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 31 checkIt=true:=Stream.together 0 24 7 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤30):Stream.singleCheck 30 i (Stream.powers 30) PTrace1Q30B0.s7 PTrace1Q30B0.d8 PTrace1Q30B0.t8 PTrace1Q30B0.s8 (Bank1J3.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 30 i (Stream.powers 30) PTrace1Q30B0.s8 PTrace1Q30B0.d9 PTrace1Q30B0.t9 PTrace1Q30B0.s9 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 7 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 31 checkIt=true:=Stream.together 0 24 7 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤30):Stream.singleCheck 30 i (Stream.powers 30) PTrace1Q30B0.s8 PTrace1Q30B0.d9 PTrace1Q30B0.t9 PTrace1Q30B0.s9 (Bank1J2.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 30 i (Stream.powers 30) PTrace1Q30B0.s9 PTrace1Q30B0.d10 PTrace1Q30B0.t10 PTrace1Q30B0.s10 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 7 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 31 checkIt=true:=Stream.together 0 24 7 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤30):Stream.singleCheck 30 i (Stream.powers 30) PTrace1Q30B0.s9 PTrace1Q30B0.d10 PTrace1Q30B0.t10 PTrace1Q30B0.s10 (Bank1J1.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 30 i (Stream.powers 30) PTrace1Q30B0.s10 PTrace1Q30B0.d11 PTrace1Q30B0.t11 PTrace1Q30B0.s11 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 7 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 31 checkIt=true:=Stream.together 0 24 7 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤30):Stream.singleCheck 30 i (Stream.powers 30) PTrace1Q30B0.s10 PTrace1Q30B0.d11 PTrace1Q30B0.t11 PTrace1Q30B0.s11 (Bank1J0.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B1
def s0:Vec:=capsFixture 1 1 30 0 0
def s1:Vec:=capsFixture 1 1 30 1 0
def d1:Vec:=capsFixture 1 1 30 1 1
def t1:Vec:=capsFixture 1 1 30 1 2
def s2:Vec:=capsFixture 1 1 30 2 0
def d2:Vec:=capsFixture 1 1 30 2 1
def t2:Vec:=capsFixture 1 1 30 2 2
def s3:Vec:=capsFixture 1 1 30 3 0
def d3:Vec:=capsFixture 1 1 30 3 1
def t3:Vec:=capsFixture 1 1 30 3 2
def s4:Vec:=capsFixture 1 1 30 4 0
def d4:Vec:=capsFixture 1 1 30 4 1
def t4:Vec:=capsFixture 1 1 30 4 2
def s5:Vec:=capsFixture 1 1 30 5 0
def d5:Vec:=capsFixture 1 1 30 5 1
def t5:Vec:=capsFixture 1 1 30 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q30B1.s0 PEnds1J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 7 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 31 checkIt=true:=Stream.together 0 24 7 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤30):Stream.startCheck PTrace1Q30B1.s0 PEnds1J5.ends i=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 30 i (Stream.powers 30) PTrace1Q30B1.s0 PTrace1Q30B1.d1 PTrace1Q30B1.t1 PTrace1Q30B1.s1 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 7 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 31 checkIt=true:=Stream.together 0 24 7 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤30):Stream.singleCheck 30 i (Stream.powers 30) PTrace1Q30B1.s0 PTrace1Q30B1.d1 PTrace1Q30B1.t1 PTrace1Q30B1.s1 (Bank1J4.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 30 i (Stream.powers 30) PTrace1Q30B1.s1 PTrace1Q30B1.d2 PTrace1Q30B1.t2 PTrace1Q30B1.s2 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 7 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 31 checkIt=true:=Stream.together 0 24 7 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤30):Stream.singleCheck 30 i (Stream.powers 30) PTrace1Q30B1.s1 PTrace1Q30B1.d2 PTrace1Q30B1.t2 PTrace1Q30B1.s2 (Bank1J3.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 30 i (Stream.powers 30) PTrace1Q30B1.s2 PTrace1Q30B1.d3 PTrace1Q30B1.t3 PTrace1Q30B1.s3 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 7 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 31 checkIt=true:=Stream.together 0 24 7 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤30):Stream.singleCheck 30 i (Stream.powers 30) PTrace1Q30B1.s2 PTrace1Q30B1.d3 PTrace1Q30B1.t3 PTrace1Q30B1.s3 (Bank1J2.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 30 i (Stream.powers 30) PTrace1Q30B1.s3 PTrace1Q30B1.d4 PTrace1Q30B1.t4 PTrace1Q30B1.s4 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 7 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 31 checkIt=true:=Stream.together 0 24 7 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤30):Stream.singleCheck 30 i (Stream.powers 30) PTrace1Q30B1.s3 PTrace1Q30B1.d4 PTrace1Q30B1.t4 PTrace1Q30B1.s4 (Bank1J1.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 30 i (Stream.powers 30) PTrace1Q30B1.s4 PTrace1Q30B1.d5 PTrace1Q30B1.t5 PTrace1Q30B1.s5 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 7 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 31 checkIt=true:=Stream.together 0 24 7 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤30):Stream.singleCheck 30 i (Stream.powers 30) PTrace1Q30B1.s4 PTrace1Q30B1.d5 PTrace1Q30B1.t5 PTrace1Q30B1.s5 (Bank1J0.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q30B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q30
theorem values:(Stream.cost 16 30 PTrace1Q30B0.s11,Stream.cost 16 30 PTrace1Q30B0.s5,Stream.cost 16 30 PTrace1Q30B1.s5)=(165056435145727376860392643649634962221,279226478708989203283225460464457778881546403677740722,73786535593180844838514575556418765369285244738077986):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q30
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B0
def s0:Vec:=capsFixture 1 0 34 0 0
def s1:Vec:=capsFixture 1 0 34 1 0
def d1:Vec:=capsFixture 1 0 34 1 1
def t1:Vec:=capsFixture 1 0 34 1 2
def s2:Vec:=capsFixture 1 0 34 2 0
def d2:Vec:=capsFixture 1 0 34 2 1
def t2:Vec:=capsFixture 1 0 34 2 2
def s3:Vec:=capsFixture 1 0 34 3 0
def d3:Vec:=capsFixture 1 0 34 3 1
def t3:Vec:=capsFixture 1 0 34 3 2
def s4:Vec:=capsFixture 1 0 34 4 0
def d4:Vec:=capsFixture 1 0 34 4 1
def t4:Vec:=capsFixture 1 0 34 4 2
def s5:Vec:=capsFixture 1 0 34 5 0
def d5:Vec:=capsFixture 1 0 34 5 1
def t5:Vec:=capsFixture 1 0 34 5 2
def s6:Vec:=capsFixture 1 0 34 6 0
def d6:Vec:=capsFixture 1 0 34 6 1
def t6:Vec:=capsFixture 1 0 34 6 2
def s7:Vec:=capsFixture 1 0 34 7 0
def d7:Vec:=capsFixture 1 0 34 7 1
def t7:Vec:=capsFixture 1 0 34 7 2
def s8:Vec:=capsFixture 1 0 34 8 0
def d8:Vec:=capsFixture 1 0 34 8 1
def t8:Vec:=capsFixture 1 0 34 8 2
def s9:Vec:=capsFixture 1 0 34 9 0
def d9:Vec:=capsFixture 1 0 34 9 1
def t9:Vec:=capsFixture 1 0 34 9 2
def s10:Vec:=capsFixture 1 0 34 10 0
def d10:Vec:=capsFixture 1 0 34 10 1
def t10:Vec:=capsFixture 1 0 34 10 2
def s11:Vec:=capsFixture 1 0 34 11 0
def d11:Vec:=capsFixture 1 0 34 11 1
def t11:Vec:=capsFixture 1 0 34 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q34B0.s0 PEnds1J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 3 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 35 checkIt=true:=Stream.together 0 32 3 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤34):Stream.startCheck PTrace1Q34B0.s0 PEnds1J11.ends i=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 34 i (Stream.powers 34) PTrace1Q34B0.s0 PTrace1Q34B0.d1 PTrace1Q34B0.t1 PTrace1Q34B0.s1 (Bank1J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 3 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 35 checkIt=true:=Stream.together 0 32 3 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤34):Stream.singleCheck 34 i (Stream.powers 34) PTrace1Q34B0.s0 PTrace1Q34B0.d1 PTrace1Q34B0.t1 PTrace1Q34B0.s1 (Bank1J10.cols.getD i #[])=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 34 i (Stream.powers 34) PTrace1Q34B0.s1 PTrace1Q34B0.d2 PTrace1Q34B0.t2 PTrace1Q34B0.s2 (Bank1J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 3 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 35 checkIt=true:=Stream.together 0 32 3 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤34):Stream.singleCheck 34 i (Stream.powers 34) PTrace1Q34B0.s1 PTrace1Q34B0.d2 PTrace1Q34B0.t2 PTrace1Q34B0.s2 (Bank1J9.cols.getD i #[])=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 34 i (Stream.powers 34) PTrace1Q34B0.s2 PTrace1Q34B0.d3 PTrace1Q34B0.t3 PTrace1Q34B0.s3 (Bank1J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 3 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 35 checkIt=true:=Stream.together 0 32 3 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤34):Stream.singleCheck 34 i (Stream.powers 34) PTrace1Q34B0.s2 PTrace1Q34B0.d3 PTrace1Q34B0.t3 PTrace1Q34B0.s3 (Bank1J8.cols.getD i #[])=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 34 i (Stream.powers 34) PTrace1Q34B0.s3 PTrace1Q34B0.d4 PTrace1Q34B0.t4 PTrace1Q34B0.s4 (Bank1J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 3 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 35 checkIt=true:=Stream.together 0 32 3 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤34):Stream.singleCheck 34 i (Stream.powers 34) PTrace1Q34B0.s3 PTrace1Q34B0.d4 PTrace1Q34B0.t4 PTrace1Q34B0.s4 (Bank1J7.cols.getD i #[])=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 34 i (Stream.powers 34) PTrace1Q34B0.s4 PTrace1Q34B0.d5 PTrace1Q34B0.t5 PTrace1Q34B0.s5 (Bank1J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 3 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 35 checkIt=true:=Stream.together 0 32 3 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤34):Stream.singleCheck 34 i (Stream.powers 34) PTrace1Q34B0.s4 PTrace1Q34B0.d5 PTrace1Q34B0.t5 PTrace1Q34B0.s5 (Bank1J6.cols.getD i #[])=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 34 i (Stream.powers 34) PTrace1Q34B0.s5 PTrace1Q34B0.d6 PTrace1Q34B0.t6 PTrace1Q34B0.s6 (Bank1J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 3 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 35 checkIt=true:=Stream.together 0 32 3 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤34):Stream.singleCheck 34 i (Stream.powers 34) PTrace1Q34B0.s5 PTrace1Q34B0.d6 PTrace1Q34B0.t6 PTrace1Q34B0.s6 (Bank1J5.cols.getD i #[])=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 34 i (Stream.powers 34) PTrace1Q34B0.s6 PTrace1Q34B0.d7 PTrace1Q34B0.t7 PTrace1Q34B0.s7 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 3 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 35 checkIt=true:=Stream.together 0 32 3 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤34):Stream.singleCheck 34 i (Stream.powers 34) PTrace1Q34B0.s6 PTrace1Q34B0.d7 PTrace1Q34B0.t7 PTrace1Q34B0.s7 (Bank1J4.cols.getD i #[])=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 34 i (Stream.powers 34) PTrace1Q34B0.s7 PTrace1Q34B0.d8 PTrace1Q34B0.t8 PTrace1Q34B0.s8 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 3 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 35 checkIt=true:=Stream.together 0 32 3 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤34):Stream.singleCheck 34 i (Stream.powers 34) PTrace1Q34B0.s7 PTrace1Q34B0.d8 PTrace1Q34B0.t8 PTrace1Q34B0.s8 (Bank1J3.cols.getD i #[])=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 34 i (Stream.powers 34) PTrace1Q34B0.s8 PTrace1Q34B0.d9 PTrace1Q34B0.t9 PTrace1Q34B0.s9 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 3 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 35 checkIt=true:=Stream.together 0 32 3 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤34):Stream.singleCheck 34 i (Stream.powers 34) PTrace1Q34B0.s8 PTrace1Q34B0.d9 PTrace1Q34B0.t9 PTrace1Q34B0.s9 (Bank1J2.cols.getD i #[])=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 34 i (Stream.powers 34) PTrace1Q34B0.s9 PTrace1Q34B0.d10 PTrace1Q34B0.t10 PTrace1Q34B0.s10 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 3 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 35 checkIt=true:=Stream.together 0 32 3 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤34):Stream.singleCheck 34 i (Stream.powers 34) PTrace1Q34B0.s9 PTrace1Q34B0.d10 PTrace1Q34B0.t10 PTrace1Q34B0.s10 (Bank1J1.cols.getD i #[])=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 34 i (Stream.powers 34) PTrace1Q34B0.s10 PTrace1Q34B0.d11 PTrace1Q34B0.t11 PTrace1Q34B0.s11 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 3 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 35 checkIt=true:=Stream.together 0 32 3 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤34):Stream.singleCheck 34 i (Stream.powers 34) PTrace1Q34B0.s10 PTrace1Q34B0.d11 PTrace1Q34B0.t11 PTrace1Q34B0.s11 (Bank1J0.cols.getD i #[])=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B1
def s0:Vec:=capsFixture 1 1 34 0 0
def s1:Vec:=capsFixture 1 1 34 1 0
def d1:Vec:=capsFixture 1 1 34 1 1
def t1:Vec:=capsFixture 1 1 34 1 2
def s2:Vec:=capsFixture 1 1 34 2 0
def d2:Vec:=capsFixture 1 1 34 2 1
def t2:Vec:=capsFixture 1 1 34 2 2
def s3:Vec:=capsFixture 1 1 34 3 0
def d3:Vec:=capsFixture 1 1 34 3 1
def t3:Vec:=capsFixture 1 1 34 3 2
def s4:Vec:=capsFixture 1 1 34 4 0
def d4:Vec:=capsFixture 1 1 34 4 1
def t4:Vec:=capsFixture 1 1 34 4 2
def s5:Vec:=capsFixture 1 1 34 5 0
def d5:Vec:=capsFixture 1 1 34 5 1
def t5:Vec:=capsFixture 1 1 34 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q34B1.s0 PEnds1J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 3 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 35 checkIt=true:=Stream.together 0 32 3 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤34):Stream.startCheck PTrace1Q34B1.s0 PEnds1J5.ends i=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 34 i (Stream.powers 34) PTrace1Q34B1.s0 PTrace1Q34B1.d1 PTrace1Q34B1.t1 PTrace1Q34B1.s1 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 3 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 35 checkIt=true:=Stream.together 0 32 3 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤34):Stream.singleCheck 34 i (Stream.powers 34) PTrace1Q34B1.s0 PTrace1Q34B1.d1 PTrace1Q34B1.t1 PTrace1Q34B1.s1 (Bank1J4.cols.getD i #[])=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 34 i (Stream.powers 34) PTrace1Q34B1.s1 PTrace1Q34B1.d2 PTrace1Q34B1.t2 PTrace1Q34B1.s2 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 3 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 35 checkIt=true:=Stream.together 0 32 3 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤34):Stream.singleCheck 34 i (Stream.powers 34) PTrace1Q34B1.s1 PTrace1Q34B1.d2 PTrace1Q34B1.t2 PTrace1Q34B1.s2 (Bank1J3.cols.getD i #[])=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 34 i (Stream.powers 34) PTrace1Q34B1.s2 PTrace1Q34B1.d3 PTrace1Q34B1.t3 PTrace1Q34B1.s3 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 3 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 35 checkIt=true:=Stream.together 0 32 3 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤34):Stream.singleCheck 34 i (Stream.powers 34) PTrace1Q34B1.s2 PTrace1Q34B1.d3 PTrace1Q34B1.t3 PTrace1Q34B1.s3 (Bank1J2.cols.getD i #[])=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 34 i (Stream.powers 34) PTrace1Q34B1.s3 PTrace1Q34B1.d4 PTrace1Q34B1.t4 PTrace1Q34B1.s4 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 3 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 35 checkIt=true:=Stream.together 0 32 3 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤34):Stream.singleCheck 34 i (Stream.powers 34) PTrace1Q34B1.s3 PTrace1Q34B1.d4 PTrace1Q34B1.t4 PTrace1Q34B1.s4 (Bank1J1.cols.getD i #[])=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 34 i (Stream.powers 34) PTrace1Q34B1.s4 PTrace1Q34B1.d5 PTrace1Q34B1.t5 PTrace1Q34B1.s5 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 3 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 35 checkIt=true:=Stream.together 0 32 3 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤34):Stream.singleCheck 34 i (Stream.powers 34) PTrace1Q34B1.s4 PTrace1Q34B1.d5 PTrace1Q34B1.t5 PTrace1Q34B1.s5 (Bank1J0.cols.getD i #[])=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q34B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q34
theorem values:(Stream.cost 16 34 PTrace1Q34B0.s11,Stream.cost 16 34 PTrace1Q34B0.s5,Stream.cost 16 34 PTrace1Q34B1.s5)=(890551900972244142195672450505972357825,672406365707098339394119312969004282676250741036114570,179779678775454706039087191581206654357565237984415644):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q34
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B0
def s0:Vec:=capsFixture 1 0 3 0 0
def s1:Vec:=capsFixture 1 0 3 1 0
def d1:Vec:=capsFixture 1 0 3 1 1
def t1:Vec:=capsFixture 1 0 3 1 2
def s2:Vec:=capsFixture 1 0 3 2 0
def d2:Vec:=capsFixture 1 0 3 2 1
def t2:Vec:=capsFixture 1 0 3 2 2
def s3:Vec:=capsFixture 1 0 3 3 0
def d3:Vec:=capsFixture 1 0 3 3 1
def t3:Vec:=capsFixture 1 0 3 3 2
def s4:Vec:=capsFixture 1 0 3 4 0
def d4:Vec:=capsFixture 1 0 3 4 1
def t4:Vec:=capsFixture 1 0 3 4 2
def s5:Vec:=capsFixture 1 0 3 5 0
def d5:Vec:=capsFixture 1 0 3 5 1
def t5:Vec:=capsFixture 1 0 3 5 2
def s6:Vec:=capsFixture 1 0 3 6 0
def d6:Vec:=capsFixture 1 0 3 6 1
def t6:Vec:=capsFixture 1 0 3 6 2
def s7:Vec:=capsFixture 1 0 3 7 0
def d7:Vec:=capsFixture 1 0 3 7 1
def t7:Vec:=capsFixture 1 0 3 7 2
def s8:Vec:=capsFixture 1 0 3 8 0
def d8:Vec:=capsFixture 1 0 3 8 1
def t8:Vec:=capsFixture 1 0 3 8 2
def s9:Vec:=capsFixture 1 0 3 9 0
def d9:Vec:=capsFixture 1 0 3 9 1
def t9:Vec:=capsFixture 1 0 3 9 2
def s10:Vec:=capsFixture 1 0 3 10 0
def d10:Vec:=capsFixture 1 0 3 10 1
def t10:Vec:=capsFixture 1 0 3 10 2
def s11:Vec:=capsFixture 1 0 3 11 0
def d11:Vec:=capsFixture 1 0 3 11 1
def t11:Vec:=capsFixture 1 0 3 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q3B0.s0 PEnds1J11.ends i
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.startCheck PTrace1Q3B0.s0 PEnds1J11.ends i=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 3 i (Stream.powers 3) PTrace1Q3B0.s0 PTrace1Q3B0.d1 PTrace1Q3B0.t1 PTrace1Q3B0.s1 (Bank1J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.singleCheck 3 i (Stream.powers 3) PTrace1Q3B0.s0 PTrace1Q3B0.d1 PTrace1Q3B0.t1 PTrace1Q3B0.s1 (Bank1J10.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 3 i (Stream.powers 3) PTrace1Q3B0.s1 PTrace1Q3B0.d2 PTrace1Q3B0.t2 PTrace1Q3B0.s2 (Bank1J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.singleCheck 3 i (Stream.powers 3) PTrace1Q3B0.s1 PTrace1Q3B0.d2 PTrace1Q3B0.t2 PTrace1Q3B0.s2 (Bank1J9.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 3 i (Stream.powers 3) PTrace1Q3B0.s2 PTrace1Q3B0.d3 PTrace1Q3B0.t3 PTrace1Q3B0.s3 (Bank1J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.singleCheck 3 i (Stream.powers 3) PTrace1Q3B0.s2 PTrace1Q3B0.d3 PTrace1Q3B0.t3 PTrace1Q3B0.s3 (Bank1J8.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 3 i (Stream.powers 3) PTrace1Q3B0.s3 PTrace1Q3B0.d4 PTrace1Q3B0.t4 PTrace1Q3B0.s4 (Bank1J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.singleCheck 3 i (Stream.powers 3) PTrace1Q3B0.s3 PTrace1Q3B0.d4 PTrace1Q3B0.t4 PTrace1Q3B0.s4 (Bank1J7.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 3 i (Stream.powers 3) PTrace1Q3B0.s4 PTrace1Q3B0.d5 PTrace1Q3B0.t5 PTrace1Q3B0.s5 (Bank1J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.singleCheck 3 i (Stream.powers 3) PTrace1Q3B0.s4 PTrace1Q3B0.d5 PTrace1Q3B0.t5 PTrace1Q3B0.s5 (Bank1J6.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 3 i (Stream.powers 3) PTrace1Q3B0.s5 PTrace1Q3B0.d6 PTrace1Q3B0.t6 PTrace1Q3B0.s6 (Bank1J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.singleCheck 3 i (Stream.powers 3) PTrace1Q3B0.s5 PTrace1Q3B0.d6 PTrace1Q3B0.t6 PTrace1Q3B0.s6 (Bank1J5.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 3 i (Stream.powers 3) PTrace1Q3B0.s6 PTrace1Q3B0.d7 PTrace1Q3B0.t7 PTrace1Q3B0.s7 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.singleCheck 3 i (Stream.powers 3) PTrace1Q3B0.s6 PTrace1Q3B0.d7 PTrace1Q3B0.t7 PTrace1Q3B0.s7 (Bank1J4.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 3 i (Stream.powers 3) PTrace1Q3B0.s7 PTrace1Q3B0.d8 PTrace1Q3B0.t8 PTrace1Q3B0.s8 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.singleCheck 3 i (Stream.powers 3) PTrace1Q3B0.s7 PTrace1Q3B0.d8 PTrace1Q3B0.t8 PTrace1Q3B0.s8 (Bank1J3.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 3 i (Stream.powers 3) PTrace1Q3B0.s8 PTrace1Q3B0.d9 PTrace1Q3B0.t9 PTrace1Q3B0.s9 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.singleCheck 3 i (Stream.powers 3) PTrace1Q3B0.s8 PTrace1Q3B0.d9 PTrace1Q3B0.t9 PTrace1Q3B0.s9 (Bank1J2.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 3 i (Stream.powers 3) PTrace1Q3B0.s9 PTrace1Q3B0.d10 PTrace1Q3B0.t10 PTrace1Q3B0.s10 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.singleCheck 3 i (Stream.powers 3) PTrace1Q3B0.s9 PTrace1Q3B0.d10 PTrace1Q3B0.t10 PTrace1Q3B0.s10 (Bank1J1.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 3 i (Stream.powers 3) PTrace1Q3B0.s10 PTrace1Q3B0.d11 PTrace1Q3B0.t11 PTrace1Q3B0.s11 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.singleCheck 3 i (Stream.powers 3) PTrace1Q3B0.s10 PTrace1Q3B0.d11 PTrace1Q3B0.t11 PTrace1Q3B0.s11 (Bank1J0.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B1
def s0:Vec:=capsFixture 1 1 3 0 0
def s1:Vec:=capsFixture 1 1 3 1 0
def d1:Vec:=capsFixture 1 1 3 1 1
def t1:Vec:=capsFixture 1 1 3 1 2
def s2:Vec:=capsFixture 1 1 3 2 0
def d2:Vec:=capsFixture 1 1 3 2 1
def t2:Vec:=capsFixture 1 1 3 2 2
def s3:Vec:=capsFixture 1 1 3 3 0
def d3:Vec:=capsFixture 1 1 3 3 1
def t3:Vec:=capsFixture 1 1 3 3 2
def s4:Vec:=capsFixture 1 1 3 4 0
def d4:Vec:=capsFixture 1 1 3 4 1
def t4:Vec:=capsFixture 1 1 3 4 2
def s5:Vec:=capsFixture 1 1 3 5 0
def d5:Vec:=capsFixture 1 1 3 5 1
def t5:Vec:=capsFixture 1 1 3 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q3B1.s0 PEnds1J5.ends i
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.startCheck PTrace1Q3B1.s0 PEnds1J5.ends i=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 3 i (Stream.powers 3) PTrace1Q3B1.s0 PTrace1Q3B1.d1 PTrace1Q3B1.t1 PTrace1Q3B1.s1 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.singleCheck 3 i (Stream.powers 3) PTrace1Q3B1.s0 PTrace1Q3B1.d1 PTrace1Q3B1.t1 PTrace1Q3B1.s1 (Bank1J4.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 3 i (Stream.powers 3) PTrace1Q3B1.s1 PTrace1Q3B1.d2 PTrace1Q3B1.t2 PTrace1Q3B1.s2 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.singleCheck 3 i (Stream.powers 3) PTrace1Q3B1.s1 PTrace1Q3B1.d2 PTrace1Q3B1.t2 PTrace1Q3B1.s2 (Bank1J3.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 3 i (Stream.powers 3) PTrace1Q3B1.s2 PTrace1Q3B1.d3 PTrace1Q3B1.t3 PTrace1Q3B1.s3 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.singleCheck 3 i (Stream.powers 3) PTrace1Q3B1.s2 PTrace1Q3B1.d3 PTrace1Q3B1.t3 PTrace1Q3B1.s3 (Bank1J2.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 3 i (Stream.powers 3) PTrace1Q3B1.s3 PTrace1Q3B1.d4 PTrace1Q3B1.t4 PTrace1Q3B1.s4 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.singleCheck 3 i (Stream.powers 3) PTrace1Q3B1.s3 PTrace1Q3B1.d4 PTrace1Q3B1.t4 PTrace1Q3B1.s4 (Bank1J1.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 3 i (Stream.powers 3) PTrace1Q3B1.s4 PTrace1Q3B1.d5 PTrace1Q3B1.t5 PTrace1Q3B1.s5 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.singleCheck 3 i (Stream.powers 3) PTrace1Q3B1.s4 PTrace1Q3B1.d5 PTrace1Q3B1.t5 PTrace1Q3B1.s5 (Bank1J0.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q3B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q3
theorem values:(Stream.cost 16 3 PTrace1Q3B0.s11,Stream.cost 16 3 PTrace1Q3B0.s5,Stream.cost 16 3 PTrace1Q3B1.s5)=(67483816171545296951568444828,1375076385366538628045584076636076361373559712341,318573955533545352631327848810921109065633851457):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q3
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B0
def s0:Vec:=capsFixture 1 0 42 0 0
def s1:Vec:=capsFixture 1 0 42 1 0
def d1:Vec:=capsFixture 1 0 42 1 1
def t1:Vec:=capsFixture 1 0 42 1 2
def s2:Vec:=capsFixture 1 0 42 2 0
def d2:Vec:=capsFixture 1 0 42 2 1
def t2:Vec:=capsFixture 1 0 42 2 2
def s3:Vec:=capsFixture 1 0 42 3 0
def d3:Vec:=capsFixture 1 0 42 3 1
def t3:Vec:=capsFixture 1 0 42 3 2
def s4:Vec:=capsFixture 1 0 42 4 0
def d4:Vec:=capsFixture 1 0 42 4 1
def t4:Vec:=capsFixture 1 0 42 4 2
def s5:Vec:=capsFixture 1 0 42 5 0
def d5:Vec:=capsFixture 1 0 42 5 1
def t5:Vec:=capsFixture 1 0 42 5 2
def s6:Vec:=capsFixture 1 0 42 6 0
def d6:Vec:=capsFixture 1 0 42 6 1
def t6:Vec:=capsFixture 1 0 42 6 2
def s7:Vec:=capsFixture 1 0 42 7 0
def d7:Vec:=capsFixture 1 0 42 7 1
def t7:Vec:=capsFixture 1 0 42 7 2
def s8:Vec:=capsFixture 1 0 42 8 0
def d8:Vec:=capsFixture 1 0 42 8 1
def t8:Vec:=capsFixture 1 0 42 8 2
def s9:Vec:=capsFixture 1 0 42 9 0
def d9:Vec:=capsFixture 1 0 42 9 1
def t9:Vec:=capsFixture 1 0 42 9 2
def s10:Vec:=capsFixture 1 0 42 10 0
def d10:Vec:=capsFixture 1 0 42 10 1
def t10:Vec:=capsFixture 1 0 42 10 2
def s11:Vec:=capsFixture 1 0 42 11 0
def d11:Vec:=capsFixture 1 0 42 11 1
def t11:Vec:=capsFixture 1 0 42 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q42B0.s0 PEnds1J11.ends i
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
theorem bounded (i:Nat) (hi:i≤42):Stream.startCheck PTrace1Q42B0.s0 PEnds1J11.ends i=true:=Stream.within through40 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 42 i (Stream.powers 42) PTrace1Q42B0.s0 PTrace1Q42B0.d1 PTrace1Q42B0.t1 PTrace1Q42B0.s1 (Bank1J10.cols.getD i #[])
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
theorem bounded (i:Nat) (hi:i≤42):Stream.singleCheck 42 i (Stream.powers 42) PTrace1Q42B0.s0 PTrace1Q42B0.d1 PTrace1Q42B0.t1 PTrace1Q42B0.s1 (Bank1J10.cols.getD i #[])=true:=Stream.within through40 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 42 i (Stream.powers 42) PTrace1Q42B0.s1 PTrace1Q42B0.d2 PTrace1Q42B0.t2 PTrace1Q42B0.s2 (Bank1J9.cols.getD i #[])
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
theorem bounded (i:Nat) (hi:i≤42):Stream.singleCheck 42 i (Stream.powers 42) PTrace1Q42B0.s1 PTrace1Q42B0.d2 PTrace1Q42B0.t2 PTrace1Q42B0.s2 (Bank1J9.cols.getD i #[])=true:=Stream.within through40 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 42 i (Stream.powers 42) PTrace1Q42B0.s2 PTrace1Q42B0.d3 PTrace1Q42B0.t3 PTrace1Q42B0.s3 (Bank1J8.cols.getD i #[])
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
theorem bounded (i:Nat) (hi:i≤42):Stream.singleCheck 42 i (Stream.powers 42) PTrace1Q42B0.s2 PTrace1Q42B0.d3 PTrace1Q42B0.t3 PTrace1Q42B0.s3 (Bank1J8.cols.getD i #[])=true:=Stream.within through40 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 42 i (Stream.powers 42) PTrace1Q42B0.s3 PTrace1Q42B0.d4 PTrace1Q42B0.t4 PTrace1Q42B0.s4 (Bank1J7.cols.getD i #[])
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
theorem bounded (i:Nat) (hi:i≤42):Stream.singleCheck 42 i (Stream.powers 42) PTrace1Q42B0.s3 PTrace1Q42B0.d4 PTrace1Q42B0.t4 PTrace1Q42B0.s4 (Bank1J7.cols.getD i #[])=true:=Stream.within through40 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 42 i (Stream.powers 42) PTrace1Q42B0.s4 PTrace1Q42B0.d5 PTrace1Q42B0.t5 PTrace1Q42B0.s5 (Bank1J6.cols.getD i #[])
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
theorem bounded (i:Nat) (hi:i≤42):Stream.singleCheck 42 i (Stream.powers 42) PTrace1Q42B0.s4 PTrace1Q42B0.d5 PTrace1Q42B0.t5 PTrace1Q42B0.s5 (Bank1J6.cols.getD i #[])=true:=Stream.within through40 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 42 i (Stream.powers 42) PTrace1Q42B0.s5 PTrace1Q42B0.d6 PTrace1Q42B0.t6 PTrace1Q42B0.s6 (Bank1J5.cols.getD i #[])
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
theorem bounded (i:Nat) (hi:i≤42):Stream.singleCheck 42 i (Stream.powers 42) PTrace1Q42B0.s5 PTrace1Q42B0.d6 PTrace1Q42B0.t6 PTrace1Q42B0.s6 (Bank1J5.cols.getD i #[])=true:=Stream.within through40 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 42 i (Stream.powers 42) PTrace1Q42B0.s6 PTrace1Q42B0.d7 PTrace1Q42B0.t7 PTrace1Q42B0.s7 (Bank1J4.cols.getD i #[])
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
theorem bounded (i:Nat) (hi:i≤42):Stream.singleCheck 42 i (Stream.powers 42) PTrace1Q42B0.s6 PTrace1Q42B0.d7 PTrace1Q42B0.t7 PTrace1Q42B0.s7 (Bank1J4.cols.getD i #[])=true:=Stream.within through40 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 42 i (Stream.powers 42) PTrace1Q42B0.s7 PTrace1Q42B0.d8 PTrace1Q42B0.t8 PTrace1Q42B0.s8 (Bank1J3.cols.getD i #[])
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
theorem bounded (i:Nat) (hi:i≤42):Stream.singleCheck 42 i (Stream.powers 42) PTrace1Q42B0.s7 PTrace1Q42B0.d8 PTrace1Q42B0.t8 PTrace1Q42B0.s8 (Bank1J3.cols.getD i #[])=true:=Stream.within through40 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 42 i (Stream.powers 42) PTrace1Q42B0.s8 PTrace1Q42B0.d9 PTrace1Q42B0.t9 PTrace1Q42B0.s9 (Bank1J2.cols.getD i #[])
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
theorem bounded (i:Nat) (hi:i≤42):Stream.singleCheck 42 i (Stream.powers 42) PTrace1Q42B0.s8 PTrace1Q42B0.d9 PTrace1Q42B0.t9 PTrace1Q42B0.s9 (Bank1J2.cols.getD i #[])=true:=Stream.within through40 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 42 i (Stream.powers 42) PTrace1Q42B0.s9 PTrace1Q42B0.d10 PTrace1Q42B0.t10 PTrace1Q42B0.s10 (Bank1J1.cols.getD i #[])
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
theorem bounded (i:Nat) (hi:i≤42):Stream.singleCheck 42 i (Stream.powers 42) PTrace1Q42B0.s9 PTrace1Q42B0.d10 PTrace1Q42B0.t10 PTrace1Q42B0.s10 (Bank1J1.cols.getD i #[])=true:=Stream.within through40 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 42 i (Stream.powers 42) PTrace1Q42B0.s10 PTrace1Q42B0.d11 PTrace1Q42B0.t11 PTrace1Q42B0.s11 (Bank1J0.cols.getD i #[])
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
theorem bounded (i:Nat) (hi:i≤42):Stream.singleCheck 42 i (Stream.powers 42) PTrace1Q42B0.s10 PTrace1Q42B0.d11 PTrace1Q42B0.t11 PTrace1Q42B0.s11 (Bank1J0.cols.getD i #[])=true:=Stream.within through40 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q42B0I11
end
