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
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B0
def s0:Vec:=capsFixture 1 0 12 0 0
def s1:Vec:=capsFixture 1 0 12 1 0
def d1:Vec:=capsFixture 1 0 12 1 1
def t1:Vec:=capsFixture 1 0 12 1 2
def s2:Vec:=capsFixture 1 0 12 2 0
def d2:Vec:=capsFixture 1 0 12 2 1
def t2:Vec:=capsFixture 1 0 12 2 2
def s3:Vec:=capsFixture 1 0 12 3 0
def d3:Vec:=capsFixture 1 0 12 3 1
def t3:Vec:=capsFixture 1 0 12 3 2
def s4:Vec:=capsFixture 1 0 12 4 0
def d4:Vec:=capsFixture 1 0 12 4 1
def t4:Vec:=capsFixture 1 0 12 4 2
def s5:Vec:=capsFixture 1 0 12 5 0
def d5:Vec:=capsFixture 1 0 12 5 1
def t5:Vec:=capsFixture 1 0 12 5 2
def s6:Vec:=capsFixture 1 0 12 6 0
def d6:Vec:=capsFixture 1 0 12 6 1
def t6:Vec:=capsFixture 1 0 12 6 2
def s7:Vec:=capsFixture 1 0 12 7 0
def d7:Vec:=capsFixture 1 0 12 7 1
def t7:Vec:=capsFixture 1 0 12 7 2
def s8:Vec:=capsFixture 1 0 12 8 0
def d8:Vec:=capsFixture 1 0 12 8 1
def t8:Vec:=capsFixture 1 0 12 8 2
def s9:Vec:=capsFixture 1 0 12 9 0
def d9:Vec:=capsFixture 1 0 12 9 1
def t9:Vec:=capsFixture 1 0 12 9 2
def s10:Vec:=capsFixture 1 0 12 10 0
def d10:Vec:=capsFixture 1 0 12 10 1
def t10:Vec:=capsFixture 1 0 12 10 2
def s11:Vec:=capsFixture 1 0 12 11 0
def d11:Vec:=capsFixture 1 0 12 11 1
def t11:Vec:=capsFixture 1 0 12 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q12B0.s0 PEnds1J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.startCheck PTrace1Q12B0.s0 PEnds1J11.ends i=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 12 i (Stream.powers 12) PTrace1Q12B0.s0 PTrace1Q12B0.d1 PTrace1Q12B0.t1 PTrace1Q12B0.s1 (Bank1J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.singleCheck 12 i (Stream.powers 12) PTrace1Q12B0.s0 PTrace1Q12B0.d1 PTrace1Q12B0.t1 PTrace1Q12B0.s1 (Bank1J10.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 12 i (Stream.powers 12) PTrace1Q12B0.s1 PTrace1Q12B0.d2 PTrace1Q12B0.t2 PTrace1Q12B0.s2 (Bank1J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.singleCheck 12 i (Stream.powers 12) PTrace1Q12B0.s1 PTrace1Q12B0.d2 PTrace1Q12B0.t2 PTrace1Q12B0.s2 (Bank1J9.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 12 i (Stream.powers 12) PTrace1Q12B0.s2 PTrace1Q12B0.d3 PTrace1Q12B0.t3 PTrace1Q12B0.s3 (Bank1J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.singleCheck 12 i (Stream.powers 12) PTrace1Q12B0.s2 PTrace1Q12B0.d3 PTrace1Q12B0.t3 PTrace1Q12B0.s3 (Bank1J8.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 12 i (Stream.powers 12) PTrace1Q12B0.s3 PTrace1Q12B0.d4 PTrace1Q12B0.t4 PTrace1Q12B0.s4 (Bank1J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.singleCheck 12 i (Stream.powers 12) PTrace1Q12B0.s3 PTrace1Q12B0.d4 PTrace1Q12B0.t4 PTrace1Q12B0.s4 (Bank1J7.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 12 i (Stream.powers 12) PTrace1Q12B0.s4 PTrace1Q12B0.d5 PTrace1Q12B0.t5 PTrace1Q12B0.s5 (Bank1J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.singleCheck 12 i (Stream.powers 12) PTrace1Q12B0.s4 PTrace1Q12B0.d5 PTrace1Q12B0.t5 PTrace1Q12B0.s5 (Bank1J6.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 12 i (Stream.powers 12) PTrace1Q12B0.s5 PTrace1Q12B0.d6 PTrace1Q12B0.t6 PTrace1Q12B0.s6 (Bank1J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.singleCheck 12 i (Stream.powers 12) PTrace1Q12B0.s5 PTrace1Q12B0.d6 PTrace1Q12B0.t6 PTrace1Q12B0.s6 (Bank1J5.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 12 i (Stream.powers 12) PTrace1Q12B0.s6 PTrace1Q12B0.d7 PTrace1Q12B0.t7 PTrace1Q12B0.s7 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.singleCheck 12 i (Stream.powers 12) PTrace1Q12B0.s6 PTrace1Q12B0.d7 PTrace1Q12B0.t7 PTrace1Q12B0.s7 (Bank1J4.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 12 i (Stream.powers 12) PTrace1Q12B0.s7 PTrace1Q12B0.d8 PTrace1Q12B0.t8 PTrace1Q12B0.s8 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.singleCheck 12 i (Stream.powers 12) PTrace1Q12B0.s7 PTrace1Q12B0.d8 PTrace1Q12B0.t8 PTrace1Q12B0.s8 (Bank1J3.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 12 i (Stream.powers 12) PTrace1Q12B0.s8 PTrace1Q12B0.d9 PTrace1Q12B0.t9 PTrace1Q12B0.s9 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.singleCheck 12 i (Stream.powers 12) PTrace1Q12B0.s8 PTrace1Q12B0.d9 PTrace1Q12B0.t9 PTrace1Q12B0.s9 (Bank1J2.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 12 i (Stream.powers 12) PTrace1Q12B0.s9 PTrace1Q12B0.d10 PTrace1Q12B0.t10 PTrace1Q12B0.s10 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.singleCheck 12 i (Stream.powers 12) PTrace1Q12B0.s9 PTrace1Q12B0.d10 PTrace1Q12B0.t10 PTrace1Q12B0.s10 (Bank1J1.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 12 i (Stream.powers 12) PTrace1Q12B0.s10 PTrace1Q12B0.d11 PTrace1Q12B0.t11 PTrace1Q12B0.s11 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.singleCheck 12 i (Stream.powers 12) PTrace1Q12B0.s10 PTrace1Q12B0.d11 PTrace1Q12B0.t11 PTrace1Q12B0.s11 (Bank1J0.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B1
def s0:Vec:=capsFixture 1 1 12 0 0
def s1:Vec:=capsFixture 1 1 12 1 0
def d1:Vec:=capsFixture 1 1 12 1 1
def t1:Vec:=capsFixture 1 1 12 1 2
def s2:Vec:=capsFixture 1 1 12 2 0
def d2:Vec:=capsFixture 1 1 12 2 1
def t2:Vec:=capsFixture 1 1 12 2 2
def s3:Vec:=capsFixture 1 1 12 3 0
def d3:Vec:=capsFixture 1 1 12 3 1
def t3:Vec:=capsFixture 1 1 12 3 2
def s4:Vec:=capsFixture 1 1 12 4 0
def d4:Vec:=capsFixture 1 1 12 4 1
def t4:Vec:=capsFixture 1 1 12 4 2
def s5:Vec:=capsFixture 1 1 12 5 0
def d5:Vec:=capsFixture 1 1 12 5 1
def t5:Vec:=capsFixture 1 1 12 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q12B1.s0 PEnds1J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.startCheck PTrace1Q12B1.s0 PEnds1J5.ends i=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 12 i (Stream.powers 12) PTrace1Q12B1.s0 PTrace1Q12B1.d1 PTrace1Q12B1.t1 PTrace1Q12B1.s1 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.singleCheck 12 i (Stream.powers 12) PTrace1Q12B1.s0 PTrace1Q12B1.d1 PTrace1Q12B1.t1 PTrace1Q12B1.s1 (Bank1J4.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 12 i (Stream.powers 12) PTrace1Q12B1.s1 PTrace1Q12B1.d2 PTrace1Q12B1.t2 PTrace1Q12B1.s2 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.singleCheck 12 i (Stream.powers 12) PTrace1Q12B1.s1 PTrace1Q12B1.d2 PTrace1Q12B1.t2 PTrace1Q12B1.s2 (Bank1J3.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 12 i (Stream.powers 12) PTrace1Q12B1.s2 PTrace1Q12B1.d3 PTrace1Q12B1.t3 PTrace1Q12B1.s3 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.singleCheck 12 i (Stream.powers 12) PTrace1Q12B1.s2 PTrace1Q12B1.d3 PTrace1Q12B1.t3 PTrace1Q12B1.s3 (Bank1J2.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 12 i (Stream.powers 12) PTrace1Q12B1.s3 PTrace1Q12B1.d4 PTrace1Q12B1.t4 PTrace1Q12B1.s4 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.singleCheck 12 i (Stream.powers 12) PTrace1Q12B1.s3 PTrace1Q12B1.d4 PTrace1Q12B1.t4 PTrace1Q12B1.s4 (Bank1J1.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 12 i (Stream.powers 12) PTrace1Q12B1.s4 PTrace1Q12B1.d5 PTrace1Q12B1.t5 PTrace1Q12B1.s5 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.singleCheck 12 i (Stream.powers 12) PTrace1Q12B1.s4 PTrace1Q12B1.d5 PTrace1Q12B1.t5 PTrace1Q12B1.s5 (Bank1J0.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q12B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q12
theorem values:(Stream.cost 16 12 PTrace1Q12B0.s11,Stream.cost 16 12 PTrace1Q12B0.s5,Stream.cost 16 12 PTrace1Q12B1.s5)=(4377984525326794852706357599823188,956885806578097881479804436671539445399469773910230,234757888117773699738057662825985046167335788950796):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q12
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B0
def s0:Vec:=capsFixture 1 0 13 0 0
def s1:Vec:=capsFixture 1 0 13 1 0
def d1:Vec:=capsFixture 1 0 13 1 1
def t1:Vec:=capsFixture 1 0 13 1 2
def s2:Vec:=capsFixture 1 0 13 2 0
def d2:Vec:=capsFixture 1 0 13 2 1
def t2:Vec:=capsFixture 1 0 13 2 2
def s3:Vec:=capsFixture 1 0 13 3 0
def d3:Vec:=capsFixture 1 0 13 3 1
def t3:Vec:=capsFixture 1 0 13 3 2
def s4:Vec:=capsFixture 1 0 13 4 0
def d4:Vec:=capsFixture 1 0 13 4 1
def t4:Vec:=capsFixture 1 0 13 4 2
def s5:Vec:=capsFixture 1 0 13 5 0
def d5:Vec:=capsFixture 1 0 13 5 1
def t5:Vec:=capsFixture 1 0 13 5 2
def s6:Vec:=capsFixture 1 0 13 6 0
def d6:Vec:=capsFixture 1 0 13 6 1
def t6:Vec:=capsFixture 1 0 13 6 2
def s7:Vec:=capsFixture 1 0 13 7 0
def d7:Vec:=capsFixture 1 0 13 7 1
def t7:Vec:=capsFixture 1 0 13 7 2
def s8:Vec:=capsFixture 1 0 13 8 0
def d8:Vec:=capsFixture 1 0 13 8 1
def t8:Vec:=capsFixture 1 0 13 8 2
def s9:Vec:=capsFixture 1 0 13 9 0
def d9:Vec:=capsFixture 1 0 13 9 1
def t9:Vec:=capsFixture 1 0 13 9 2
def s10:Vec:=capsFixture 1 0 13 10 0
def d10:Vec:=capsFixture 1 0 13 10 1
def t10:Vec:=capsFixture 1 0 13 10 2
def s11:Vec:=capsFixture 1 0 13 11 0
def d11:Vec:=capsFixture 1 0 13 11 1
def t11:Vec:=capsFixture 1 0 13 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q13B0.s0 PEnds1J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.startCheck PTrace1Q13B0.s0 PEnds1J11.ends i=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 13 i (Stream.powers 13) PTrace1Q13B0.s0 PTrace1Q13B0.d1 PTrace1Q13B0.t1 PTrace1Q13B0.s1 (Bank1J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.singleCheck 13 i (Stream.powers 13) PTrace1Q13B0.s0 PTrace1Q13B0.d1 PTrace1Q13B0.t1 PTrace1Q13B0.s1 (Bank1J10.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 13 i (Stream.powers 13) PTrace1Q13B0.s1 PTrace1Q13B0.d2 PTrace1Q13B0.t2 PTrace1Q13B0.s2 (Bank1J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.singleCheck 13 i (Stream.powers 13) PTrace1Q13B0.s1 PTrace1Q13B0.d2 PTrace1Q13B0.t2 PTrace1Q13B0.s2 (Bank1J9.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 13 i (Stream.powers 13) PTrace1Q13B0.s2 PTrace1Q13B0.d3 PTrace1Q13B0.t3 PTrace1Q13B0.s3 (Bank1J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.singleCheck 13 i (Stream.powers 13) PTrace1Q13B0.s2 PTrace1Q13B0.d3 PTrace1Q13B0.t3 PTrace1Q13B0.s3 (Bank1J8.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 13 i (Stream.powers 13) PTrace1Q13B0.s3 PTrace1Q13B0.d4 PTrace1Q13B0.t4 PTrace1Q13B0.s4 (Bank1J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.singleCheck 13 i (Stream.powers 13) PTrace1Q13B0.s3 PTrace1Q13B0.d4 PTrace1Q13B0.t4 PTrace1Q13B0.s4 (Bank1J7.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 13 i (Stream.powers 13) PTrace1Q13B0.s4 PTrace1Q13B0.d5 PTrace1Q13B0.t5 PTrace1Q13B0.s5 (Bank1J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.singleCheck 13 i (Stream.powers 13) PTrace1Q13B0.s4 PTrace1Q13B0.d5 PTrace1Q13B0.t5 PTrace1Q13B0.s5 (Bank1J6.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 13 i (Stream.powers 13) PTrace1Q13B0.s5 PTrace1Q13B0.d6 PTrace1Q13B0.t6 PTrace1Q13B0.s6 (Bank1J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.singleCheck 13 i (Stream.powers 13) PTrace1Q13B0.s5 PTrace1Q13B0.d6 PTrace1Q13B0.t6 PTrace1Q13B0.s6 (Bank1J5.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 13 i (Stream.powers 13) PTrace1Q13B0.s6 PTrace1Q13B0.d7 PTrace1Q13B0.t7 PTrace1Q13B0.s7 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.singleCheck 13 i (Stream.powers 13) PTrace1Q13B0.s6 PTrace1Q13B0.d7 PTrace1Q13B0.t7 PTrace1Q13B0.s7 (Bank1J4.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 13 i (Stream.powers 13) PTrace1Q13B0.s7 PTrace1Q13B0.d8 PTrace1Q13B0.t8 PTrace1Q13B0.s8 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.singleCheck 13 i (Stream.powers 13) PTrace1Q13B0.s7 PTrace1Q13B0.d8 PTrace1Q13B0.t8 PTrace1Q13B0.s8 (Bank1J3.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 13 i (Stream.powers 13) PTrace1Q13B0.s8 PTrace1Q13B0.d9 PTrace1Q13B0.t9 PTrace1Q13B0.s9 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.singleCheck 13 i (Stream.powers 13) PTrace1Q13B0.s8 PTrace1Q13B0.d9 PTrace1Q13B0.t9 PTrace1Q13B0.s9 (Bank1J2.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 13 i (Stream.powers 13) PTrace1Q13B0.s9 PTrace1Q13B0.d10 PTrace1Q13B0.t10 PTrace1Q13B0.s10 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.singleCheck 13 i (Stream.powers 13) PTrace1Q13B0.s9 PTrace1Q13B0.d10 PTrace1Q13B0.t10 PTrace1Q13B0.s10 (Bank1J1.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 13 i (Stream.powers 13) PTrace1Q13B0.s10 PTrace1Q13B0.d11 PTrace1Q13B0.t11 PTrace1Q13B0.s11 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.singleCheck 13 i (Stream.powers 13) PTrace1Q13B0.s10 PTrace1Q13B0.d11 PTrace1Q13B0.t11 PTrace1Q13B0.s11 (Bank1J0.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B1
def s0:Vec:=capsFixture 1 1 13 0 0
def s1:Vec:=capsFixture 1 1 13 1 0
def d1:Vec:=capsFixture 1 1 13 1 1
def t1:Vec:=capsFixture 1 1 13 1 2
def s2:Vec:=capsFixture 1 1 13 2 0
def d2:Vec:=capsFixture 1 1 13 2 1
def t2:Vec:=capsFixture 1 1 13 2 2
def s3:Vec:=capsFixture 1 1 13 3 0
def d3:Vec:=capsFixture 1 1 13 3 1
def t3:Vec:=capsFixture 1 1 13 3 2
def s4:Vec:=capsFixture 1 1 13 4 0
def d4:Vec:=capsFixture 1 1 13 4 1
def t4:Vec:=capsFixture 1 1 13 4 2
def s5:Vec:=capsFixture 1 1 13 5 0
def d5:Vec:=capsFixture 1 1 13 5 1
def t5:Vec:=capsFixture 1 1 13 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q13B1.s0 PEnds1J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.startCheck PTrace1Q13B1.s0 PEnds1J5.ends i=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 13 i (Stream.powers 13) PTrace1Q13B1.s0 PTrace1Q13B1.d1 PTrace1Q13B1.t1 PTrace1Q13B1.s1 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.singleCheck 13 i (Stream.powers 13) PTrace1Q13B1.s0 PTrace1Q13B1.d1 PTrace1Q13B1.t1 PTrace1Q13B1.s1 (Bank1J4.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 13 i (Stream.powers 13) PTrace1Q13B1.s1 PTrace1Q13B1.d2 PTrace1Q13B1.t2 PTrace1Q13B1.s2 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.singleCheck 13 i (Stream.powers 13) PTrace1Q13B1.s1 PTrace1Q13B1.d2 PTrace1Q13B1.t2 PTrace1Q13B1.s2 (Bank1J3.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 13 i (Stream.powers 13) PTrace1Q13B1.s2 PTrace1Q13B1.d3 PTrace1Q13B1.t3 PTrace1Q13B1.s3 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.singleCheck 13 i (Stream.powers 13) PTrace1Q13B1.s2 PTrace1Q13B1.d3 PTrace1Q13B1.t3 PTrace1Q13B1.s3 (Bank1J2.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 13 i (Stream.powers 13) PTrace1Q13B1.s3 PTrace1Q13B1.d4 PTrace1Q13B1.t4 PTrace1Q13B1.s4 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.singleCheck 13 i (Stream.powers 13) PTrace1Q13B1.s3 PTrace1Q13B1.d4 PTrace1Q13B1.t4 PTrace1Q13B1.s4 (Bank1J1.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 13 i (Stream.powers 13) PTrace1Q13B1.s4 PTrace1Q13B1.d5 PTrace1Q13B1.t5 PTrace1Q13B1.s5 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.singleCheck 13 i (Stream.powers 13) PTrace1Q13B1.s4 PTrace1Q13B1.d5 PTrace1Q13B1.t5 PTrace1Q13B1.s5 (Bank1J0.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q13B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q13
theorem values:(Stream.cost 16 13 PTrace1Q13B0.s11,Stream.cost 16 13 PTrace1Q13B0.s5,Stream.cost 16 13 PTrace1Q13B1.s5)=(9771523609240527757440715387454724,1494453488094130788836868858615471316487046707579286,368658132506401504380401806662933806161518013330720):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q13
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B0
def s0:Vec:=capsFixture 1 0 14 0 0
def s1:Vec:=capsFixture 1 0 14 1 0
def d1:Vec:=capsFixture 1 0 14 1 1
def t1:Vec:=capsFixture 1 0 14 1 2
def s2:Vec:=capsFixture 1 0 14 2 0
def d2:Vec:=capsFixture 1 0 14 2 1
def t2:Vec:=capsFixture 1 0 14 2 2
def s3:Vec:=capsFixture 1 0 14 3 0
def d3:Vec:=capsFixture 1 0 14 3 1
def t3:Vec:=capsFixture 1 0 14 3 2
def s4:Vec:=capsFixture 1 0 14 4 0
def d4:Vec:=capsFixture 1 0 14 4 1
def t4:Vec:=capsFixture 1 0 14 4 2
def s5:Vec:=capsFixture 1 0 14 5 0
def d5:Vec:=capsFixture 1 0 14 5 1
def t5:Vec:=capsFixture 1 0 14 5 2
def s6:Vec:=capsFixture 1 0 14 6 0
def d6:Vec:=capsFixture 1 0 14 6 1
def t6:Vec:=capsFixture 1 0 14 6 2
def s7:Vec:=capsFixture 1 0 14 7 0
def d7:Vec:=capsFixture 1 0 14 7 1
def t7:Vec:=capsFixture 1 0 14 7 2
def s8:Vec:=capsFixture 1 0 14 8 0
def d8:Vec:=capsFixture 1 0 14 8 1
def t8:Vec:=capsFixture 1 0 14 8 2
def s9:Vec:=capsFixture 1 0 14 9 0
def d9:Vec:=capsFixture 1 0 14 9 1
def t9:Vec:=capsFixture 1 0 14 9 2
def s10:Vec:=capsFixture 1 0 14 10 0
def d10:Vec:=capsFixture 1 0 14 10 1
def t10:Vec:=capsFixture 1 0 14 10 2
def s11:Vec:=capsFixture 1 0 14 11 0
def d11:Vec:=capsFixture 1 0 14 11 1
def t11:Vec:=capsFixture 1 0 14 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q14B0.s0 PEnds1J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.startCheck PTrace1Q14B0.s0 PEnds1J11.ends i=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 14 i (Stream.powers 14) PTrace1Q14B0.s0 PTrace1Q14B0.d1 PTrace1Q14B0.t1 PTrace1Q14B0.s1 (Bank1J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.singleCheck 14 i (Stream.powers 14) PTrace1Q14B0.s0 PTrace1Q14B0.d1 PTrace1Q14B0.t1 PTrace1Q14B0.s1 (Bank1J10.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 14 i (Stream.powers 14) PTrace1Q14B0.s1 PTrace1Q14B0.d2 PTrace1Q14B0.t2 PTrace1Q14B0.s2 (Bank1J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.singleCheck 14 i (Stream.powers 14) PTrace1Q14B0.s1 PTrace1Q14B0.d2 PTrace1Q14B0.t2 PTrace1Q14B0.s2 (Bank1J9.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 14 i (Stream.powers 14) PTrace1Q14B0.s2 PTrace1Q14B0.d3 PTrace1Q14B0.t3 PTrace1Q14B0.s3 (Bank1J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.singleCheck 14 i (Stream.powers 14) PTrace1Q14B0.s2 PTrace1Q14B0.d3 PTrace1Q14B0.t3 PTrace1Q14B0.s3 (Bank1J8.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 14 i (Stream.powers 14) PTrace1Q14B0.s3 PTrace1Q14B0.d4 PTrace1Q14B0.t4 PTrace1Q14B0.s4 (Bank1J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.singleCheck 14 i (Stream.powers 14) PTrace1Q14B0.s3 PTrace1Q14B0.d4 PTrace1Q14B0.t4 PTrace1Q14B0.s4 (Bank1J7.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 14 i (Stream.powers 14) PTrace1Q14B0.s4 PTrace1Q14B0.d5 PTrace1Q14B0.t5 PTrace1Q14B0.s5 (Bank1J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.singleCheck 14 i (Stream.powers 14) PTrace1Q14B0.s4 PTrace1Q14B0.d5 PTrace1Q14B0.t5 PTrace1Q14B0.s5 (Bank1J6.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 14 i (Stream.powers 14) PTrace1Q14B0.s5 PTrace1Q14B0.d6 PTrace1Q14B0.t6 PTrace1Q14B0.s6 (Bank1J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.singleCheck 14 i (Stream.powers 14) PTrace1Q14B0.s5 PTrace1Q14B0.d6 PTrace1Q14B0.t6 PTrace1Q14B0.s6 (Bank1J5.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 14 i (Stream.powers 14) PTrace1Q14B0.s6 PTrace1Q14B0.d7 PTrace1Q14B0.t7 PTrace1Q14B0.s7 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.singleCheck 14 i (Stream.powers 14) PTrace1Q14B0.s6 PTrace1Q14B0.d7 PTrace1Q14B0.t7 PTrace1Q14B0.s7 (Bank1J4.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 14 i (Stream.powers 14) PTrace1Q14B0.s7 PTrace1Q14B0.d8 PTrace1Q14B0.t8 PTrace1Q14B0.s8 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.singleCheck 14 i (Stream.powers 14) PTrace1Q14B0.s7 PTrace1Q14B0.d8 PTrace1Q14B0.t8 PTrace1Q14B0.s8 (Bank1J3.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 14 i (Stream.powers 14) PTrace1Q14B0.s8 PTrace1Q14B0.d9 PTrace1Q14B0.t9 PTrace1Q14B0.s9 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.singleCheck 14 i (Stream.powers 14) PTrace1Q14B0.s8 PTrace1Q14B0.d9 PTrace1Q14B0.t9 PTrace1Q14B0.s9 (Bank1J2.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 14 i (Stream.powers 14) PTrace1Q14B0.s9 PTrace1Q14B0.d10 PTrace1Q14B0.t10 PTrace1Q14B0.s10 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.singleCheck 14 i (Stream.powers 14) PTrace1Q14B0.s9 PTrace1Q14B0.d10 PTrace1Q14B0.t10 PTrace1Q14B0.s10 (Bank1J1.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 14 i (Stream.powers 14) PTrace1Q14B0.s10 PTrace1Q14B0.d11 PTrace1Q14B0.t11 PTrace1Q14B0.s11 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.singleCheck 14 i (Stream.powers 14) PTrace1Q14B0.s10 PTrace1Q14B0.d11 PTrace1Q14B0.t11 PTrace1Q14B0.s11 (Bank1J0.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B1
def s0:Vec:=capsFixture 1 1 14 0 0
def s1:Vec:=capsFixture 1 1 14 1 0
def d1:Vec:=capsFixture 1 1 14 1 1
def t1:Vec:=capsFixture 1 1 14 1 2
def s2:Vec:=capsFixture 1 1 14 2 0
def d2:Vec:=capsFixture 1 1 14 2 1
def t2:Vec:=capsFixture 1 1 14 2 2
def s3:Vec:=capsFixture 1 1 14 3 0
def d3:Vec:=capsFixture 1 1 14 3 1
def t3:Vec:=capsFixture 1 1 14 3 2
def s4:Vec:=capsFixture 1 1 14 4 0
def d4:Vec:=capsFixture 1 1 14 4 1
def t4:Vec:=capsFixture 1 1 14 4 2
def s5:Vec:=capsFixture 1 1 14 5 0
def d5:Vec:=capsFixture 1 1 14 5 1
def t5:Vec:=capsFixture 1 1 14 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q14B1.s0 PEnds1J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.startCheck PTrace1Q14B1.s0 PEnds1J5.ends i=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 14 i (Stream.powers 14) PTrace1Q14B1.s0 PTrace1Q14B1.d1 PTrace1Q14B1.t1 PTrace1Q14B1.s1 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.singleCheck 14 i (Stream.powers 14) PTrace1Q14B1.s0 PTrace1Q14B1.d1 PTrace1Q14B1.t1 PTrace1Q14B1.s1 (Bank1J4.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 14 i (Stream.powers 14) PTrace1Q14B1.s1 PTrace1Q14B1.d2 PTrace1Q14B1.t2 PTrace1Q14B1.s2 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.singleCheck 14 i (Stream.powers 14) PTrace1Q14B1.s1 PTrace1Q14B1.d2 PTrace1Q14B1.t2 PTrace1Q14B1.s2 (Bank1J3.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 14 i (Stream.powers 14) PTrace1Q14B1.s2 PTrace1Q14B1.d3 PTrace1Q14B1.t3 PTrace1Q14B1.s3 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.singleCheck 14 i (Stream.powers 14) PTrace1Q14B1.s2 PTrace1Q14B1.d3 PTrace1Q14B1.t3 PTrace1Q14B1.s3 (Bank1J2.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 14 i (Stream.powers 14) PTrace1Q14B1.s3 PTrace1Q14B1.d4 PTrace1Q14B1.t4 PTrace1Q14B1.s4 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.singleCheck 14 i (Stream.powers 14) PTrace1Q14B1.s3 PTrace1Q14B1.d4 PTrace1Q14B1.t4 PTrace1Q14B1.s4 (Bank1J1.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 14 i (Stream.powers 14) PTrace1Q14B1.s4 PTrace1Q14B1.d5 PTrace1Q14B1.t5 PTrace1Q14B1.s5 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.singleCheck 14 i (Stream.powers 14) PTrace1Q14B1.s4 PTrace1Q14B1.d5 PTrace1Q14B1.t5 PTrace1Q14B1.s5 (Bank1J0.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q14B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q14
theorem values:(Stream.cost 16 14 PTrace1Q14B0.s11,Stream.cost 16 14 PTrace1Q14B0.s5,Stream.cost 16 14 PTrace1Q14B1.s5)=(20940798304505057807301150704898578,2276438945946680592977772026125243674521108858145635,564528199764078256139747422954764346532990623641347):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q14
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B0
def s0:Vec:=capsFixture 1 0 15 0 0
def s1:Vec:=capsFixture 1 0 15 1 0
def d1:Vec:=capsFixture 1 0 15 1 1
def t1:Vec:=capsFixture 1 0 15 1 2
def s2:Vec:=capsFixture 1 0 15 2 0
def d2:Vec:=capsFixture 1 0 15 2 1
def t2:Vec:=capsFixture 1 0 15 2 2
def s3:Vec:=capsFixture 1 0 15 3 0
def d3:Vec:=capsFixture 1 0 15 3 1
def t3:Vec:=capsFixture 1 0 15 3 2
def s4:Vec:=capsFixture 1 0 15 4 0
def d4:Vec:=capsFixture 1 0 15 4 1
def t4:Vec:=capsFixture 1 0 15 4 2
def s5:Vec:=capsFixture 1 0 15 5 0
def d5:Vec:=capsFixture 1 0 15 5 1
def t5:Vec:=capsFixture 1 0 15 5 2
def s6:Vec:=capsFixture 1 0 15 6 0
def d6:Vec:=capsFixture 1 0 15 6 1
def t6:Vec:=capsFixture 1 0 15 6 2
def s7:Vec:=capsFixture 1 0 15 7 0
def d7:Vec:=capsFixture 1 0 15 7 1
def t7:Vec:=capsFixture 1 0 15 7 2
def s8:Vec:=capsFixture 1 0 15 8 0
def d8:Vec:=capsFixture 1 0 15 8 1
def t8:Vec:=capsFixture 1 0 15 8 2
def s9:Vec:=capsFixture 1 0 15 9 0
def d9:Vec:=capsFixture 1 0 15 9 1
def t9:Vec:=capsFixture 1 0 15 9 2
def s10:Vec:=capsFixture 1 0 15 10 0
def d10:Vec:=capsFixture 1 0 15 10 1
def t10:Vec:=capsFixture 1 0 15 10 2
def s11:Vec:=capsFixture 1 0 15 11 0
def d11:Vec:=capsFixture 1 0 15 11 1
def t11:Vec:=capsFixture 1 0 15 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q15B0.s0 PEnds1J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.startCheck PTrace1Q15B0.s0 PEnds1J11.ends i=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 15 i (Stream.powers 15) PTrace1Q15B0.s0 PTrace1Q15B0.d1 PTrace1Q15B0.t1 PTrace1Q15B0.s1 (Bank1J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.singleCheck 15 i (Stream.powers 15) PTrace1Q15B0.s0 PTrace1Q15B0.d1 PTrace1Q15B0.t1 PTrace1Q15B0.s1 (Bank1J10.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 15 i (Stream.powers 15) PTrace1Q15B0.s1 PTrace1Q15B0.d2 PTrace1Q15B0.t2 PTrace1Q15B0.s2 (Bank1J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.singleCheck 15 i (Stream.powers 15) PTrace1Q15B0.s1 PTrace1Q15B0.d2 PTrace1Q15B0.t2 PTrace1Q15B0.s2 (Bank1J9.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 15 i (Stream.powers 15) PTrace1Q15B0.s2 PTrace1Q15B0.d3 PTrace1Q15B0.t3 PTrace1Q15B0.s3 (Bank1J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.singleCheck 15 i (Stream.powers 15) PTrace1Q15B0.s2 PTrace1Q15B0.d3 PTrace1Q15B0.t3 PTrace1Q15B0.s3 (Bank1J8.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 15 i (Stream.powers 15) PTrace1Q15B0.s3 PTrace1Q15B0.d4 PTrace1Q15B0.t4 PTrace1Q15B0.s4 (Bank1J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.singleCheck 15 i (Stream.powers 15) PTrace1Q15B0.s3 PTrace1Q15B0.d4 PTrace1Q15B0.t4 PTrace1Q15B0.s4 (Bank1J7.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 15 i (Stream.powers 15) PTrace1Q15B0.s4 PTrace1Q15B0.d5 PTrace1Q15B0.t5 PTrace1Q15B0.s5 (Bank1J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.singleCheck 15 i (Stream.powers 15) PTrace1Q15B0.s4 PTrace1Q15B0.d5 PTrace1Q15B0.t5 PTrace1Q15B0.s5 (Bank1J6.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 15 i (Stream.powers 15) PTrace1Q15B0.s5 PTrace1Q15B0.d6 PTrace1Q15B0.t6 PTrace1Q15B0.s6 (Bank1J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.singleCheck 15 i (Stream.powers 15) PTrace1Q15B0.s5 PTrace1Q15B0.d6 PTrace1Q15B0.t6 PTrace1Q15B0.s6 (Bank1J5.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 15 i (Stream.powers 15) PTrace1Q15B0.s6 PTrace1Q15B0.d7 PTrace1Q15B0.t7 PTrace1Q15B0.s7 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.singleCheck 15 i (Stream.powers 15) PTrace1Q15B0.s6 PTrace1Q15B0.d7 PTrace1Q15B0.t7 PTrace1Q15B0.s7 (Bank1J4.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 15 i (Stream.powers 15) PTrace1Q15B0.s7 PTrace1Q15B0.d8 PTrace1Q15B0.t8 PTrace1Q15B0.s8 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.singleCheck 15 i (Stream.powers 15) PTrace1Q15B0.s7 PTrace1Q15B0.d8 PTrace1Q15B0.t8 PTrace1Q15B0.s8 (Bank1J3.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 15 i (Stream.powers 15) PTrace1Q15B0.s8 PTrace1Q15B0.d9 PTrace1Q15B0.t9 PTrace1Q15B0.s9 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.singleCheck 15 i (Stream.powers 15) PTrace1Q15B0.s8 PTrace1Q15B0.d9 PTrace1Q15B0.t9 PTrace1Q15B0.s9 (Bank1J2.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 15 i (Stream.powers 15) PTrace1Q15B0.s9 PTrace1Q15B0.d10 PTrace1Q15B0.t10 PTrace1Q15B0.s10 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.singleCheck 15 i (Stream.powers 15) PTrace1Q15B0.s9 PTrace1Q15B0.d10 PTrace1Q15B0.t10 PTrace1Q15B0.s10 (Bank1J1.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 15 i (Stream.powers 15) PTrace1Q15B0.s10 PTrace1Q15B0.d11 PTrace1Q15B0.t11 PTrace1Q15B0.s11 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.singleCheck 15 i (Stream.powers 15) PTrace1Q15B0.s10 PTrace1Q15B0.d11 PTrace1Q15B0.t11 PTrace1Q15B0.s11 (Bank1J0.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B1
def s0:Vec:=capsFixture 1 1 15 0 0
def s1:Vec:=capsFixture 1 1 15 1 0
def d1:Vec:=capsFixture 1 1 15 1 1
def t1:Vec:=capsFixture 1 1 15 1 2
def s2:Vec:=capsFixture 1 1 15 2 0
def d2:Vec:=capsFixture 1 1 15 2 1
def t2:Vec:=capsFixture 1 1 15 2 2
def s3:Vec:=capsFixture 1 1 15 3 0
def d3:Vec:=capsFixture 1 1 15 3 1
def t3:Vec:=capsFixture 1 1 15 3 2
def s4:Vec:=capsFixture 1 1 15 4 0
def d4:Vec:=capsFixture 1 1 15 4 1
def t4:Vec:=capsFixture 1 1 15 4 2
def s5:Vec:=capsFixture 1 1 15 5 0
def d5:Vec:=capsFixture 1 1 15 5 1
def t5:Vec:=capsFixture 1 1 15 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q15B1.s0 PEnds1J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.startCheck PTrace1Q15B1.s0 PEnds1J5.ends i=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 15 i (Stream.powers 15) PTrace1Q15B1.s0 PTrace1Q15B1.d1 PTrace1Q15B1.t1 PTrace1Q15B1.s1 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.singleCheck 15 i (Stream.powers 15) PTrace1Q15B1.s0 PTrace1Q15B1.d1 PTrace1Q15B1.t1 PTrace1Q15B1.s1 (Bank1J4.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 15 i (Stream.powers 15) PTrace1Q15B1.s1 PTrace1Q15B1.d2 PTrace1Q15B1.t2 PTrace1Q15B1.s2 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.singleCheck 15 i (Stream.powers 15) PTrace1Q15B1.s1 PTrace1Q15B1.d2 PTrace1Q15B1.t2 PTrace1Q15B1.s2 (Bank1J3.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 15 i (Stream.powers 15) PTrace1Q15B1.s2 PTrace1Q15B1.d3 PTrace1Q15B1.t3 PTrace1Q15B1.s3 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.singleCheck 15 i (Stream.powers 15) PTrace1Q15B1.s2 PTrace1Q15B1.d3 PTrace1Q15B1.t3 PTrace1Q15B1.s3 (Bank1J2.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 15 i (Stream.powers 15) PTrace1Q15B1.s3 PTrace1Q15B1.d4 PTrace1Q15B1.t4 PTrace1Q15B1.s4 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.singleCheck 15 i (Stream.powers 15) PTrace1Q15B1.s3 PTrace1Q15B1.d4 PTrace1Q15B1.t4 PTrace1Q15B1.s4 (Bank1J1.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 15 i (Stream.powers 15) PTrace1Q15B1.s4 PTrace1Q15B1.d5 PTrace1Q15B1.t5 PTrace1Q15B1.s5 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.singleCheck 15 i (Stream.powers 15) PTrace1Q15B1.s4 PTrace1Q15B1.d5 PTrace1Q15B1.t5 PTrace1Q15B1.s5 (Bank1J0.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q15B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q15
theorem values:(Stream.cost 16 15 PTrace1Q15B0.s11,Stream.cost 16 15 PTrace1Q15B0.s5,Stream.cost 16 15 PTrace1Q15B1.s5)=(43290779834845912440330757863906434,3392349671128940891944662308876048870899681199441899,845533650093388516528055859479298789775639069935732):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q15
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B0
def s0:Vec:=capsFixture 1 0 16 0 0
def s1:Vec:=capsFixture 1 0 16 1 0
def d1:Vec:=capsFixture 1 0 16 1 1
def t1:Vec:=capsFixture 1 0 16 1 2
def s2:Vec:=capsFixture 1 0 16 2 0
def d2:Vec:=capsFixture 1 0 16 2 1
def t2:Vec:=capsFixture 1 0 16 2 2
def s3:Vec:=capsFixture 1 0 16 3 0
def d3:Vec:=capsFixture 1 0 16 3 1
def t3:Vec:=capsFixture 1 0 16 3 2
def s4:Vec:=capsFixture 1 0 16 4 0
def d4:Vec:=capsFixture 1 0 16 4 1
def t4:Vec:=capsFixture 1 0 16 4 2
def s5:Vec:=capsFixture 1 0 16 5 0
def d5:Vec:=capsFixture 1 0 16 5 1
def t5:Vec:=capsFixture 1 0 16 5 2
def s6:Vec:=capsFixture 1 0 16 6 0
def d6:Vec:=capsFixture 1 0 16 6 1
def t6:Vec:=capsFixture 1 0 16 6 2
def s7:Vec:=capsFixture 1 0 16 7 0
def d7:Vec:=capsFixture 1 0 16 7 1
def t7:Vec:=capsFixture 1 0 16 7 2
def s8:Vec:=capsFixture 1 0 16 8 0
def d8:Vec:=capsFixture 1 0 16 8 1
def t8:Vec:=capsFixture 1 0 16 8 2
def s9:Vec:=capsFixture 1 0 16 9 0
def d9:Vec:=capsFixture 1 0 16 9 1
def t9:Vec:=capsFixture 1 0 16 9 2
def s10:Vec:=capsFixture 1 0 16 10 0
def d10:Vec:=capsFixture 1 0 16 10 1
def t10:Vec:=capsFixture 1 0 16 10 2
def s11:Vec:=capsFixture 1 0 16 11 0
def d11:Vec:=capsFixture 1 0 16 11 1
def t11:Vec:=capsFixture 1 0 16 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q16B0.s0 PEnds1J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.startCheck PTrace1Q16B0.s0 PEnds1J11.ends i=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 16 i (Stream.powers 16) PTrace1Q16B0.s0 PTrace1Q16B0.d1 PTrace1Q16B0.t1 PTrace1Q16B0.s1 (Bank1J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.singleCheck 16 i (Stream.powers 16) PTrace1Q16B0.s0 PTrace1Q16B0.d1 PTrace1Q16B0.t1 PTrace1Q16B0.s1 (Bank1J10.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 16 i (Stream.powers 16) PTrace1Q16B0.s1 PTrace1Q16B0.d2 PTrace1Q16B0.t2 PTrace1Q16B0.s2 (Bank1J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.singleCheck 16 i (Stream.powers 16) PTrace1Q16B0.s1 PTrace1Q16B0.d2 PTrace1Q16B0.t2 PTrace1Q16B0.s2 (Bank1J9.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 16 i (Stream.powers 16) PTrace1Q16B0.s2 PTrace1Q16B0.d3 PTrace1Q16B0.t3 PTrace1Q16B0.s3 (Bank1J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.singleCheck 16 i (Stream.powers 16) PTrace1Q16B0.s2 PTrace1Q16B0.d3 PTrace1Q16B0.t3 PTrace1Q16B0.s3 (Bank1J8.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 16 i (Stream.powers 16) PTrace1Q16B0.s3 PTrace1Q16B0.d4 PTrace1Q16B0.t4 PTrace1Q16B0.s4 (Bank1J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.singleCheck 16 i (Stream.powers 16) PTrace1Q16B0.s3 PTrace1Q16B0.d4 PTrace1Q16B0.t4 PTrace1Q16B0.s4 (Bank1J7.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 16 i (Stream.powers 16) PTrace1Q16B0.s4 PTrace1Q16B0.d5 PTrace1Q16B0.t5 PTrace1Q16B0.s5 (Bank1J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.singleCheck 16 i (Stream.powers 16) PTrace1Q16B0.s4 PTrace1Q16B0.d5 PTrace1Q16B0.t5 PTrace1Q16B0.s5 (Bank1J6.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 16 i (Stream.powers 16) PTrace1Q16B0.s5 PTrace1Q16B0.d6 PTrace1Q16B0.t6 PTrace1Q16B0.s6 (Bank1J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.singleCheck 16 i (Stream.powers 16) PTrace1Q16B0.s5 PTrace1Q16B0.d6 PTrace1Q16B0.t6 PTrace1Q16B0.s6 (Bank1J5.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 16 i (Stream.powers 16) PTrace1Q16B0.s6 PTrace1Q16B0.d7 PTrace1Q16B0.t7 PTrace1Q16B0.s7 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.singleCheck 16 i (Stream.powers 16) PTrace1Q16B0.s6 PTrace1Q16B0.d7 PTrace1Q16B0.t7 PTrace1Q16B0.s7 (Bank1J4.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 16 i (Stream.powers 16) PTrace1Q16B0.s7 PTrace1Q16B0.d8 PTrace1Q16B0.t8 PTrace1Q16B0.s8 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.singleCheck 16 i (Stream.powers 16) PTrace1Q16B0.s7 PTrace1Q16B0.d8 PTrace1Q16B0.t8 PTrace1Q16B0.s8 (Bank1J3.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 16 i (Stream.powers 16) PTrace1Q16B0.s8 PTrace1Q16B0.d9 PTrace1Q16B0.t9 PTrace1Q16B0.s9 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.singleCheck 16 i (Stream.powers 16) PTrace1Q16B0.s8 PTrace1Q16B0.d9 PTrace1Q16B0.t9 PTrace1Q16B0.s9 (Bank1J2.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 16 i (Stream.powers 16) PTrace1Q16B0.s9 PTrace1Q16B0.d10 PTrace1Q16B0.t10 PTrace1Q16B0.s10 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.singleCheck 16 i (Stream.powers 16) PTrace1Q16B0.s9 PTrace1Q16B0.d10 PTrace1Q16B0.t10 PTrace1Q16B0.s10 (Bank1J1.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 16 i (Stream.powers 16) PTrace1Q16B0.s10 PTrace1Q16B0.d11 PTrace1Q16B0.t11 PTrace1Q16B0.s11 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.singleCheck 16 i (Stream.powers 16) PTrace1Q16B0.s10 PTrace1Q16B0.d11 PTrace1Q16B0.t11 PTrace1Q16B0.s11 (Bank1J0.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B1
def s0:Vec:=capsFixture 1 1 16 0 0
def s1:Vec:=capsFixture 1 1 16 1 0
def d1:Vec:=capsFixture 1 1 16 1 1
def t1:Vec:=capsFixture 1 1 16 1 2
def s2:Vec:=capsFixture 1 1 16 2 0
def d2:Vec:=capsFixture 1 1 16 2 1
def t2:Vec:=capsFixture 1 1 16 2 2
def s3:Vec:=capsFixture 1 1 16 3 0
def d3:Vec:=capsFixture 1 1 16 3 1
def t3:Vec:=capsFixture 1 1 16 3 2
def s4:Vec:=capsFixture 1 1 16 4 0
def d4:Vec:=capsFixture 1 1 16 4 1
def t4:Vec:=capsFixture 1 1 16 4 2
def s5:Vec:=capsFixture 1 1 16 5 0
def d5:Vec:=capsFixture 1 1 16 5 1
def t5:Vec:=capsFixture 1 1 16 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q16B1.s0 PEnds1J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.startCheck PTrace1Q16B1.s0 PEnds1J5.ends i=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 16 i (Stream.powers 16) PTrace1Q16B1.s0 PTrace1Q16B1.d1 PTrace1Q16B1.t1 PTrace1Q16B1.s1 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.singleCheck 16 i (Stream.powers 16) PTrace1Q16B1.s0 PTrace1Q16B1.d1 PTrace1Q16B1.t1 PTrace1Q16B1.s1 (Bank1J4.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 16 i (Stream.powers 16) PTrace1Q16B1.s1 PTrace1Q16B1.d2 PTrace1Q16B1.t2 PTrace1Q16B1.s2 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.singleCheck 16 i (Stream.powers 16) PTrace1Q16B1.s1 PTrace1Q16B1.d2 PTrace1Q16B1.t2 PTrace1Q16B1.s2 (Bank1J3.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 16 i (Stream.powers 16) PTrace1Q16B1.s2 PTrace1Q16B1.d3 PTrace1Q16B1.t3 PTrace1Q16B1.s3 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.singleCheck 16 i (Stream.powers 16) PTrace1Q16B1.s2 PTrace1Q16B1.d3 PTrace1Q16B1.t3 PTrace1Q16B1.s3 (Bank1J2.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 16 i (Stream.powers 16) PTrace1Q16B1.s3 PTrace1Q16B1.d4 PTrace1Q16B1.t4 PTrace1Q16B1.s4 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.singleCheck 16 i (Stream.powers 16) PTrace1Q16B1.s3 PTrace1Q16B1.d4 PTrace1Q16B1.t4 PTrace1Q16B1.s4 (Bank1J1.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 16 i (Stream.powers 16) PTrace1Q16B1.s4 PTrace1Q16B1.d5 PTrace1Q16B1.t5 PTrace1Q16B1.s5 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.singleCheck 16 i (Stream.powers 16) PTrace1Q16B1.s4 PTrace1Q16B1.d5 PTrace1Q16B1.t5 PTrace1Q16B1.s5 (Bank1J0.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q16B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q16
theorem values:(Stream.cost 16 16 PTrace1Q16B0.s11,Stream.cost 16 16 PTrace1Q16B0.s5,Stream.cost 16 16 PTrace1Q16B1.s5)=(86665224947123165883064814412529628,4957890670559698742827281753386439762313285884295562,1241782851327047922959630463813814867361174377886472):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q16
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B0
def s0:Vec:=capsFixture 1 0 17 0 0
def s1:Vec:=capsFixture 1 0 17 1 0
def d1:Vec:=capsFixture 1 0 17 1 1
def t1:Vec:=capsFixture 1 0 17 1 2
def s2:Vec:=capsFixture 1 0 17 2 0
def d2:Vec:=capsFixture 1 0 17 2 1
def t2:Vec:=capsFixture 1 0 17 2 2
def s3:Vec:=capsFixture 1 0 17 3 0
def d3:Vec:=capsFixture 1 0 17 3 1
def t3:Vec:=capsFixture 1 0 17 3 2
def s4:Vec:=capsFixture 1 0 17 4 0
def d4:Vec:=capsFixture 1 0 17 4 1
def t4:Vec:=capsFixture 1 0 17 4 2
def s5:Vec:=capsFixture 1 0 17 5 0
def d5:Vec:=capsFixture 1 0 17 5 1
def t5:Vec:=capsFixture 1 0 17 5 2
def s6:Vec:=capsFixture 1 0 17 6 0
def d6:Vec:=capsFixture 1 0 17 6 1
def t6:Vec:=capsFixture 1 0 17 6 2
def s7:Vec:=capsFixture 1 0 17 7 0
def d7:Vec:=capsFixture 1 0 17 7 1
def t7:Vec:=capsFixture 1 0 17 7 2
def s8:Vec:=capsFixture 1 0 17 8 0
def d8:Vec:=capsFixture 1 0 17 8 1
def t8:Vec:=capsFixture 1 0 17 8 2
def s9:Vec:=capsFixture 1 0 17 9 0
def d9:Vec:=capsFixture 1 0 17 9 1
def t9:Vec:=capsFixture 1 0 17 9 2
def s10:Vec:=capsFixture 1 0 17 10 0
def d10:Vec:=capsFixture 1 0 17 10 1
def t10:Vec:=capsFixture 1 0 17 10 2
def s11:Vec:=capsFixture 1 0 17 11 0
def d11:Vec:=capsFixture 1 0 17 11 1
def t11:Vec:=capsFixture 1 0 17 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q17B0.s0 PEnds1J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.startCheck PTrace1Q17B0.s0 PEnds1J11.ends i=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 17 i (Stream.powers 17) PTrace1Q17B0.s0 PTrace1Q17B0.d1 PTrace1Q17B0.t1 PTrace1Q17B0.s1 (Bank1J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.singleCheck 17 i (Stream.powers 17) PTrace1Q17B0.s0 PTrace1Q17B0.d1 PTrace1Q17B0.t1 PTrace1Q17B0.s1 (Bank1J10.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 17 i (Stream.powers 17) PTrace1Q17B0.s1 PTrace1Q17B0.d2 PTrace1Q17B0.t2 PTrace1Q17B0.s2 (Bank1J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.singleCheck 17 i (Stream.powers 17) PTrace1Q17B0.s1 PTrace1Q17B0.d2 PTrace1Q17B0.t2 PTrace1Q17B0.s2 (Bank1J9.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 17 i (Stream.powers 17) PTrace1Q17B0.s2 PTrace1Q17B0.d3 PTrace1Q17B0.t3 PTrace1Q17B0.s3 (Bank1J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.singleCheck 17 i (Stream.powers 17) PTrace1Q17B0.s2 PTrace1Q17B0.d3 PTrace1Q17B0.t3 PTrace1Q17B0.s3 (Bank1J8.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 17 i (Stream.powers 17) PTrace1Q17B0.s3 PTrace1Q17B0.d4 PTrace1Q17B0.t4 PTrace1Q17B0.s4 (Bank1J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.singleCheck 17 i (Stream.powers 17) PTrace1Q17B0.s3 PTrace1Q17B0.d4 PTrace1Q17B0.t4 PTrace1Q17B0.s4 (Bank1J7.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 17 i (Stream.powers 17) PTrace1Q17B0.s4 PTrace1Q17B0.d5 PTrace1Q17B0.t5 PTrace1Q17B0.s5 (Bank1J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.singleCheck 17 i (Stream.powers 17) PTrace1Q17B0.s4 PTrace1Q17B0.d5 PTrace1Q17B0.t5 PTrace1Q17B0.s5 (Bank1J6.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 17 i (Stream.powers 17) PTrace1Q17B0.s5 PTrace1Q17B0.d6 PTrace1Q17B0.t6 PTrace1Q17B0.s6 (Bank1J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.singleCheck 17 i (Stream.powers 17) PTrace1Q17B0.s5 PTrace1Q17B0.d6 PTrace1Q17B0.t6 PTrace1Q17B0.s6 (Bank1J5.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 17 i (Stream.powers 17) PTrace1Q17B0.s6 PTrace1Q17B0.d7 PTrace1Q17B0.t7 PTrace1Q17B0.s7 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.singleCheck 17 i (Stream.powers 17) PTrace1Q17B0.s6 PTrace1Q17B0.d7 PTrace1Q17B0.t7 PTrace1Q17B0.s7 (Bank1J4.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 17 i (Stream.powers 17) PTrace1Q17B0.s7 PTrace1Q17B0.d8 PTrace1Q17B0.t8 PTrace1Q17B0.s8 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.singleCheck 17 i (Stream.powers 17) PTrace1Q17B0.s7 PTrace1Q17B0.d8 PTrace1Q17B0.t8 PTrace1Q17B0.s8 (Bank1J3.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 17 i (Stream.powers 17) PTrace1Q17B0.s8 PTrace1Q17B0.d9 PTrace1Q17B0.t9 PTrace1Q17B0.s9 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.singleCheck 17 i (Stream.powers 17) PTrace1Q17B0.s8 PTrace1Q17B0.d9 PTrace1Q17B0.t9 PTrace1Q17B0.s9 (Bank1J2.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 17 i (Stream.powers 17) PTrace1Q17B0.s9 PTrace1Q17B0.d10 PTrace1Q17B0.t10 PTrace1Q17B0.s10 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.singleCheck 17 i (Stream.powers 17) PTrace1Q17B0.s9 PTrace1Q17B0.d10 PTrace1Q17B0.t10 PTrace1Q17B0.s10 (Bank1J1.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 17 i (Stream.powers 17) PTrace1Q17B0.s10 PTrace1Q17B0.d11 PTrace1Q17B0.t11 PTrace1Q17B0.s11 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.singleCheck 17 i (Stream.powers 17) PTrace1Q17B0.s10 PTrace1Q17B0.d11 PTrace1Q17B0.t11 PTrace1Q17B0.s11 (Bank1J0.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B1
def s0:Vec:=capsFixture 1 1 17 0 0
def s1:Vec:=capsFixture 1 1 17 1 0
def d1:Vec:=capsFixture 1 1 17 1 1
def t1:Vec:=capsFixture 1 1 17 1 2
def s2:Vec:=capsFixture 1 1 17 2 0
def d2:Vec:=capsFixture 1 1 17 2 1
def t2:Vec:=capsFixture 1 1 17 2 2
def s3:Vec:=capsFixture 1 1 17 3 0
def d3:Vec:=capsFixture 1 1 17 3 1
def t3:Vec:=capsFixture 1 1 17 3 2
def s4:Vec:=capsFixture 1 1 17 4 0
def d4:Vec:=capsFixture 1 1 17 4 1
def t4:Vec:=capsFixture 1 1 17 4 2
def s5:Vec:=capsFixture 1 1 17 5 0
def d5:Vec:=capsFixture 1 1 17 5 1
def t5:Vec:=capsFixture 1 1 17 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q17B1.s0 PEnds1J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.startCheck PTrace1Q17B1.s0 PEnds1J5.ends i=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 17 i (Stream.powers 17) PTrace1Q17B1.s0 PTrace1Q17B1.d1 PTrace1Q17B1.t1 PTrace1Q17B1.s1 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.singleCheck 17 i (Stream.powers 17) PTrace1Q17B1.s0 PTrace1Q17B1.d1 PTrace1Q17B1.t1 PTrace1Q17B1.s1 (Bank1J4.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 17 i (Stream.powers 17) PTrace1Q17B1.s1 PTrace1Q17B1.d2 PTrace1Q17B1.t2 PTrace1Q17B1.s2 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.singleCheck 17 i (Stream.powers 17) PTrace1Q17B1.s1 PTrace1Q17B1.d2 PTrace1Q17B1.t2 PTrace1Q17B1.s2 (Bank1J3.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 17 i (Stream.powers 17) PTrace1Q17B1.s2 PTrace1Q17B1.d3 PTrace1Q17B1.t3 PTrace1Q17B1.s3 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.singleCheck 17 i (Stream.powers 17) PTrace1Q17B1.s2 PTrace1Q17B1.d3 PTrace1Q17B1.t3 PTrace1Q17B1.s3 (Bank1J2.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 17 i (Stream.powers 17) PTrace1Q17B1.s3 PTrace1Q17B1.d4 PTrace1Q17B1.t4 PTrace1Q17B1.s4 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.singleCheck 17 i (Stream.powers 17) PTrace1Q17B1.s3 PTrace1Q17B1.d4 PTrace1Q17B1.t4 PTrace1Q17B1.s4 (Bank1J1.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 17 i (Stream.powers 17) PTrace1Q17B1.s4 PTrace1Q17B1.d5 PTrace1Q17B1.t5 PTrace1Q17B1.s5 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.singleCheck 17 i (Stream.powers 17) PTrace1Q17B1.s4 PTrace1Q17B1.d5 PTrace1Q17B1.t5 PTrace1Q17B1.s5 (Bank1J0.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q17B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q17
theorem values:(Stream.cost 16 17 PTrace1Q17B0.s11,Stream.cost 16 17 PTrace1Q17B0.s5,Stream.cost 16 17 PTrace1Q17B1.s5)=(168556427860946701495637678257666203,7121029404297465914189384879260323682659684144863878,1791978258348589482080229589437236345933876518031993):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q17
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B0
def s0:Vec:=capsFixture 1 0 18 0 0
def s1:Vec:=capsFixture 1 0 18 1 0
def d1:Vec:=capsFixture 1 0 18 1 1
def t1:Vec:=capsFixture 1 0 18 1 2
def s2:Vec:=capsFixture 1 0 18 2 0
def d2:Vec:=capsFixture 1 0 18 2 1
def t2:Vec:=capsFixture 1 0 18 2 2
def s3:Vec:=capsFixture 1 0 18 3 0
def d3:Vec:=capsFixture 1 0 18 3 1
def t3:Vec:=capsFixture 1 0 18 3 2
def s4:Vec:=capsFixture 1 0 18 4 0
def d4:Vec:=capsFixture 1 0 18 4 1
def t4:Vec:=capsFixture 1 0 18 4 2
def s5:Vec:=capsFixture 1 0 18 5 0
def d5:Vec:=capsFixture 1 0 18 5 1
def t5:Vec:=capsFixture 1 0 18 5 2
def s6:Vec:=capsFixture 1 0 18 6 0
def d6:Vec:=capsFixture 1 0 18 6 1
def t6:Vec:=capsFixture 1 0 18 6 2
def s7:Vec:=capsFixture 1 0 18 7 0
def d7:Vec:=capsFixture 1 0 18 7 1
def t7:Vec:=capsFixture 1 0 18 7 2
def s8:Vec:=capsFixture 1 0 18 8 0
def d8:Vec:=capsFixture 1 0 18 8 1
def t8:Vec:=capsFixture 1 0 18 8 2
def s9:Vec:=capsFixture 1 0 18 9 0
def d9:Vec:=capsFixture 1 0 18 9 1
def t9:Vec:=capsFixture 1 0 18 9 2
def s10:Vec:=capsFixture 1 0 18 10 0
def d10:Vec:=capsFixture 1 0 18 10 1
def t10:Vec:=capsFixture 1 0 18 10 2
def s11:Vec:=capsFixture 1 0 18 11 0
def d11:Vec:=capsFixture 1 0 18 11 1
def t11:Vec:=capsFixture 1 0 18 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q18B0.s0 PEnds1J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.startCheck PTrace1Q18B0.s0 PEnds1J11.ends i=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 18 i (Stream.powers 18) PTrace1Q18B0.s0 PTrace1Q18B0.d1 PTrace1Q18B0.t1 PTrace1Q18B0.s1 (Bank1J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.singleCheck 18 i (Stream.powers 18) PTrace1Q18B0.s0 PTrace1Q18B0.d1 PTrace1Q18B0.t1 PTrace1Q18B0.s1 (Bank1J10.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 18 i (Stream.powers 18) PTrace1Q18B0.s1 PTrace1Q18B0.d2 PTrace1Q18B0.t2 PTrace1Q18B0.s2 (Bank1J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.singleCheck 18 i (Stream.powers 18) PTrace1Q18B0.s1 PTrace1Q18B0.d2 PTrace1Q18B0.t2 PTrace1Q18B0.s2 (Bank1J9.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 18 i (Stream.powers 18) PTrace1Q18B0.s2 PTrace1Q18B0.d3 PTrace1Q18B0.t3 PTrace1Q18B0.s3 (Bank1J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.singleCheck 18 i (Stream.powers 18) PTrace1Q18B0.s2 PTrace1Q18B0.d3 PTrace1Q18B0.t3 PTrace1Q18B0.s3 (Bank1J8.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 18 i (Stream.powers 18) PTrace1Q18B0.s3 PTrace1Q18B0.d4 PTrace1Q18B0.t4 PTrace1Q18B0.s4 (Bank1J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.singleCheck 18 i (Stream.powers 18) PTrace1Q18B0.s3 PTrace1Q18B0.d4 PTrace1Q18B0.t4 PTrace1Q18B0.s4 (Bank1J7.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 18 i (Stream.powers 18) PTrace1Q18B0.s4 PTrace1Q18B0.d5 PTrace1Q18B0.t5 PTrace1Q18B0.s5 (Bank1J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.singleCheck 18 i (Stream.powers 18) PTrace1Q18B0.s4 PTrace1Q18B0.d5 PTrace1Q18B0.t5 PTrace1Q18B0.s5 (Bank1J6.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 18 i (Stream.powers 18) PTrace1Q18B0.s5 PTrace1Q18B0.d6 PTrace1Q18B0.t6 PTrace1Q18B0.s6 (Bank1J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.singleCheck 18 i (Stream.powers 18) PTrace1Q18B0.s5 PTrace1Q18B0.d6 PTrace1Q18B0.t6 PTrace1Q18B0.s6 (Bank1J5.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 18 i (Stream.powers 18) PTrace1Q18B0.s6 PTrace1Q18B0.d7 PTrace1Q18B0.t7 PTrace1Q18B0.s7 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.singleCheck 18 i (Stream.powers 18) PTrace1Q18B0.s6 PTrace1Q18B0.d7 PTrace1Q18B0.t7 PTrace1Q18B0.s7 (Bank1J4.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 18 i (Stream.powers 18) PTrace1Q18B0.s7 PTrace1Q18B0.d8 PTrace1Q18B0.t8 PTrace1Q18B0.s8 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.singleCheck 18 i (Stream.powers 18) PTrace1Q18B0.s7 PTrace1Q18B0.d8 PTrace1Q18B0.t8 PTrace1Q18B0.s8 (Bank1J3.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 18 i (Stream.powers 18) PTrace1Q18B0.s8 PTrace1Q18B0.d9 PTrace1Q18B0.t9 PTrace1Q18B0.s9 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.singleCheck 18 i (Stream.powers 18) PTrace1Q18B0.s8 PTrace1Q18B0.d9 PTrace1Q18B0.t9 PTrace1Q18B0.s9 (Bank1J2.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 18 i (Stream.powers 18) PTrace1Q18B0.s9 PTrace1Q18B0.d10 PTrace1Q18B0.t10 PTrace1Q18B0.s10 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.singleCheck 18 i (Stream.powers 18) PTrace1Q18B0.s9 PTrace1Q18B0.d10 PTrace1Q18B0.t10 PTrace1Q18B0.s10 (Bank1J1.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 18 i (Stream.powers 18) PTrace1Q18B0.s10 PTrace1Q18B0.d11 PTrace1Q18B0.t11 PTrace1Q18B0.s11 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.singleCheck 18 i (Stream.powers 18) PTrace1Q18B0.s10 PTrace1Q18B0.d11 PTrace1Q18B0.t11 PTrace1Q18B0.s11 (Bank1J0.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B1
def s0:Vec:=capsFixture 1 1 18 0 0
def s1:Vec:=capsFixture 1 1 18 1 0
def d1:Vec:=capsFixture 1 1 18 1 1
def t1:Vec:=capsFixture 1 1 18 1 2
def s2:Vec:=capsFixture 1 1 18 2 0
def d2:Vec:=capsFixture 1 1 18 2 1
def t2:Vec:=capsFixture 1 1 18 2 2
def s3:Vec:=capsFixture 1 1 18 3 0
def d3:Vec:=capsFixture 1 1 18 3 1
def t3:Vec:=capsFixture 1 1 18 3 2
def s4:Vec:=capsFixture 1 1 18 4 0
def d4:Vec:=capsFixture 1 1 18 4 1
def t4:Vec:=capsFixture 1 1 18 4 2
def s5:Vec:=capsFixture 1 1 18 5 0
def d5:Vec:=capsFixture 1 1 18 5 1
def t5:Vec:=capsFixture 1 1 18 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q18B1.s0 PEnds1J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.startCheck PTrace1Q18B1.s0 PEnds1J5.ends i=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 18 i (Stream.powers 18) PTrace1Q18B1.s0 PTrace1Q18B1.d1 PTrace1Q18B1.t1 PTrace1Q18B1.s1 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.singleCheck 18 i (Stream.powers 18) PTrace1Q18B1.s0 PTrace1Q18B1.d1 PTrace1Q18B1.t1 PTrace1Q18B1.s1 (Bank1J4.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 18 i (Stream.powers 18) PTrace1Q18B1.s1 PTrace1Q18B1.d2 PTrace1Q18B1.t2 PTrace1Q18B1.s2 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.singleCheck 18 i (Stream.powers 18) PTrace1Q18B1.s1 PTrace1Q18B1.d2 PTrace1Q18B1.t2 PTrace1Q18B1.s2 (Bank1J3.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 18 i (Stream.powers 18) PTrace1Q18B1.s2 PTrace1Q18B1.d3 PTrace1Q18B1.t3 PTrace1Q18B1.s3 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.singleCheck 18 i (Stream.powers 18) PTrace1Q18B1.s2 PTrace1Q18B1.d3 PTrace1Q18B1.t3 PTrace1Q18B1.s3 (Bank1J2.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 18 i (Stream.powers 18) PTrace1Q18B1.s3 PTrace1Q18B1.d4 PTrace1Q18B1.t4 PTrace1Q18B1.s4 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.singleCheck 18 i (Stream.powers 18) PTrace1Q18B1.s3 PTrace1Q18B1.d4 PTrace1Q18B1.t4 PTrace1Q18B1.s4 (Bank1J1.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 18 i (Stream.powers 18) PTrace1Q18B1.s4 PTrace1Q18B1.d5 PTrace1Q18B1.t5 PTrace1Q18B1.s5 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.singleCheck 18 i (Stream.powers 18) PTrace1Q18B1.s4 PTrace1Q18B1.d5 PTrace1Q18B1.t5 PTrace1Q18B1.s5 (Bank1J0.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q18B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q18
theorem values:(Stream.cost 16 18 PTrace1Q18B0.s11,Stream.cost 16 18 PTrace1Q18B0.s5,Stream.cost 16 18 PTrace1Q18B1.s5)=(319364112286024742745861733144830555,10069157814140989258679425498847809315236241088358274,2545375519914448296753196647666558012834130445796094):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q18
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B0
def s0:Vec:=capsFixture 1 0 19 0 0
def s1:Vec:=capsFixture 1 0 19 1 0
def d1:Vec:=capsFixture 1 0 19 1 1
def t1:Vec:=capsFixture 1 0 19 1 2
def s2:Vec:=capsFixture 1 0 19 2 0
def d2:Vec:=capsFixture 1 0 19 2 1
def t2:Vec:=capsFixture 1 0 19 2 2
def s3:Vec:=capsFixture 1 0 19 3 0
def d3:Vec:=capsFixture 1 0 19 3 1
def t3:Vec:=capsFixture 1 0 19 3 2
def s4:Vec:=capsFixture 1 0 19 4 0
def d4:Vec:=capsFixture 1 0 19 4 1
def t4:Vec:=capsFixture 1 0 19 4 2
def s5:Vec:=capsFixture 1 0 19 5 0
def d5:Vec:=capsFixture 1 0 19 5 1
def t5:Vec:=capsFixture 1 0 19 5 2
def s6:Vec:=capsFixture 1 0 19 6 0
def d6:Vec:=capsFixture 1 0 19 6 1
def t6:Vec:=capsFixture 1 0 19 6 2
def s7:Vec:=capsFixture 1 0 19 7 0
def d7:Vec:=capsFixture 1 0 19 7 1
def t7:Vec:=capsFixture 1 0 19 7 2
def s8:Vec:=capsFixture 1 0 19 8 0
def d8:Vec:=capsFixture 1 0 19 8 1
def t8:Vec:=capsFixture 1 0 19 8 2
def s9:Vec:=capsFixture 1 0 19 9 0
def d9:Vec:=capsFixture 1 0 19 9 1
def t9:Vec:=capsFixture 1 0 19 9 2
def s10:Vec:=capsFixture 1 0 19 10 0
def d10:Vec:=capsFixture 1 0 19 10 1
def t10:Vec:=capsFixture 1 0 19 10 2
def s11:Vec:=capsFixture 1 0 19 11 0
def d11:Vec:=capsFixture 1 0 19 11 1
def t11:Vec:=capsFixture 1 0 19 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q19B0.s0 PEnds1J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.startCheck PTrace1Q19B0.s0 PEnds1J11.ends i=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 19 i (Stream.powers 19) PTrace1Q19B0.s0 PTrace1Q19B0.d1 PTrace1Q19B0.t1 PTrace1Q19B0.s1 (Bank1J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.singleCheck 19 i (Stream.powers 19) PTrace1Q19B0.s0 PTrace1Q19B0.d1 PTrace1Q19B0.t1 PTrace1Q19B0.s1 (Bank1J10.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 19 i (Stream.powers 19) PTrace1Q19B0.s1 PTrace1Q19B0.d2 PTrace1Q19B0.t2 PTrace1Q19B0.s2 (Bank1J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.singleCheck 19 i (Stream.powers 19) PTrace1Q19B0.s1 PTrace1Q19B0.d2 PTrace1Q19B0.t2 PTrace1Q19B0.s2 (Bank1J9.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 19 i (Stream.powers 19) PTrace1Q19B0.s2 PTrace1Q19B0.d3 PTrace1Q19B0.t3 PTrace1Q19B0.s3 (Bank1J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.singleCheck 19 i (Stream.powers 19) PTrace1Q19B0.s2 PTrace1Q19B0.d3 PTrace1Q19B0.t3 PTrace1Q19B0.s3 (Bank1J8.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 19 i (Stream.powers 19) PTrace1Q19B0.s3 PTrace1Q19B0.d4 PTrace1Q19B0.t4 PTrace1Q19B0.s4 (Bank1J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.singleCheck 19 i (Stream.powers 19) PTrace1Q19B0.s3 PTrace1Q19B0.d4 PTrace1Q19B0.t4 PTrace1Q19B0.s4 (Bank1J7.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 19 i (Stream.powers 19) PTrace1Q19B0.s4 PTrace1Q19B0.d5 PTrace1Q19B0.t5 PTrace1Q19B0.s5 (Bank1J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.singleCheck 19 i (Stream.powers 19) PTrace1Q19B0.s4 PTrace1Q19B0.d5 PTrace1Q19B0.t5 PTrace1Q19B0.s5 (Bank1J6.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 19 i (Stream.powers 19) PTrace1Q19B0.s5 PTrace1Q19B0.d6 PTrace1Q19B0.t6 PTrace1Q19B0.s6 (Bank1J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.singleCheck 19 i (Stream.powers 19) PTrace1Q19B0.s5 PTrace1Q19B0.d6 PTrace1Q19B0.t6 PTrace1Q19B0.s6 (Bank1J5.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 19 i (Stream.powers 19) PTrace1Q19B0.s6 PTrace1Q19B0.d7 PTrace1Q19B0.t7 PTrace1Q19B0.s7 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.singleCheck 19 i (Stream.powers 19) PTrace1Q19B0.s6 PTrace1Q19B0.d7 PTrace1Q19B0.t7 PTrace1Q19B0.s7 (Bank1J4.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 19 i (Stream.powers 19) PTrace1Q19B0.s7 PTrace1Q19B0.d8 PTrace1Q19B0.t8 PTrace1Q19B0.s8 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.singleCheck 19 i (Stream.powers 19) PTrace1Q19B0.s7 PTrace1Q19B0.d8 PTrace1Q19B0.t8 PTrace1Q19B0.s8 (Bank1J3.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 19 i (Stream.powers 19) PTrace1Q19B0.s8 PTrace1Q19B0.d9 PTrace1Q19B0.t9 PTrace1Q19B0.s9 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.singleCheck 19 i (Stream.powers 19) PTrace1Q19B0.s8 PTrace1Q19B0.d9 PTrace1Q19B0.t9 PTrace1Q19B0.s9 (Bank1J2.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 19 i (Stream.powers 19) PTrace1Q19B0.s9 PTrace1Q19B0.d10 PTrace1Q19B0.t10 PTrace1Q19B0.s10 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.singleCheck 19 i (Stream.powers 19) PTrace1Q19B0.s9 PTrace1Q19B0.d10 PTrace1Q19B0.t10 PTrace1Q19B0.s10 (Bank1J1.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 19 i (Stream.powers 19) PTrace1Q19B0.s10 PTrace1Q19B0.d11 PTrace1Q19B0.t11 PTrace1Q19B0.s11 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.singleCheck 19 i (Stream.powers 19) PTrace1Q19B0.s10 PTrace1Q19B0.d11 PTrace1Q19B0.t11 PTrace1Q19B0.s11 (Bank1J0.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q19B0I11
end
