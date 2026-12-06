import ShrincsGolfCandidate.Caps2833.Occupancy.CapsFixture
import ShrincsGolfCandidate.Caps2833.Occupancy.StreamKernel
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK1J9A48
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK0J1A32
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK0J3A48
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK0J6A0
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK0J8A32

set_option Elab.async false

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B0
def s0:Vec:=capsFixture 0 0 22 0 0
def s1:Vec:=capsFixture 0 0 22 1 0
def d1:Vec:=capsFixture 0 0 22 1 1
def t1:Vec:=capsFixture 0 0 22 1 2
def s2:Vec:=capsFixture 0 0 22 2 0
def d2:Vec:=capsFixture 0 0 22 2 1
def t2:Vec:=capsFixture 0 0 22 2 2
def s3:Vec:=capsFixture 0 0 22 3 0
def d3:Vec:=capsFixture 0 0 22 3 1
def t3:Vec:=capsFixture 0 0 22 3 2
def s4:Vec:=capsFixture 0 0 22 4 0
def d4:Vec:=capsFixture 0 0 22 4 1
def t4:Vec:=capsFixture 0 0 22 4 2
def s5:Vec:=capsFixture 0 0 22 5 0
def d5:Vec:=capsFixture 0 0 22 5 1
def t5:Vec:=capsFixture 0 0 22 5 2
def s6:Vec:=capsFixture 0 0 22 6 0
def d6:Vec:=capsFixture 0 0 22 6 1
def t6:Vec:=capsFixture 0 0 22 6 2
def s7:Vec:=capsFixture 0 0 22 7 0
def d7:Vec:=capsFixture 0 0 22 7 1
def t7:Vec:=capsFixture 0 0 22 7 2
def s8:Vec:=capsFixture 0 0 22 8 0
def d8:Vec:=capsFixture 0 0 22 8 1
def t8:Vec:=capsFixture 0 0 22 8 2
def s9:Vec:=capsFixture 0 0 22 9 0
def d9:Vec:=capsFixture 0 0 22 9 1
def t9:Vec:=capsFixture 0 0 22 9 2
def s10:Vec:=capsFixture 0 0 22 10 0
def d10:Vec:=capsFixture 0 0 22 10 1
def t10:Vec:=capsFixture 0 0 22 10 2
def s11:Vec:=capsFixture 0 0 22 11 0
def d11:Vec:=capsFixture 0 0 22 11 1
def t11:Vec:=capsFixture 0 0 22 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q22B0.s0 PEnds0J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.startCheck PTrace0Q22B0.s0 PEnds0J11.ends i=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 22 i (Stream.powers 22) PTrace0Q22B0.s0 PTrace0Q22B0.d1 PTrace0Q22B0.t1 PTrace0Q22B0.s1 (Bank0J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.singleCheck 22 i (Stream.powers 22) PTrace0Q22B0.s0 PTrace0Q22B0.d1 PTrace0Q22B0.t1 PTrace0Q22B0.s1 (Bank0J10.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 22 i (Stream.powers 22) PTrace0Q22B0.s1 PTrace0Q22B0.d2 PTrace0Q22B0.t2 PTrace0Q22B0.s2 (Bank0J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.singleCheck 22 i (Stream.powers 22) PTrace0Q22B0.s1 PTrace0Q22B0.d2 PTrace0Q22B0.t2 PTrace0Q22B0.s2 (Bank0J9.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 22 i (Stream.powers 22) PTrace0Q22B0.s2 PTrace0Q22B0.d3 PTrace0Q22B0.t3 PTrace0Q22B0.s3 (Bank0J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.singleCheck 22 i (Stream.powers 22) PTrace0Q22B0.s2 PTrace0Q22B0.d3 PTrace0Q22B0.t3 PTrace0Q22B0.s3 (Bank0J8.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 22 i (Stream.powers 22) PTrace0Q22B0.s3 PTrace0Q22B0.d4 PTrace0Q22B0.t4 PTrace0Q22B0.s4 (Bank0J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.singleCheck 22 i (Stream.powers 22) PTrace0Q22B0.s3 PTrace0Q22B0.d4 PTrace0Q22B0.t4 PTrace0Q22B0.s4 (Bank0J7.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 22 i (Stream.powers 22) PTrace0Q22B0.s4 PTrace0Q22B0.d5 PTrace0Q22B0.t5 PTrace0Q22B0.s5 (Bank0J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.singleCheck 22 i (Stream.powers 22) PTrace0Q22B0.s4 PTrace0Q22B0.d5 PTrace0Q22B0.t5 PTrace0Q22B0.s5 (Bank0J6.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 22 i (Stream.powers 22) PTrace0Q22B0.s5 PTrace0Q22B0.d6 PTrace0Q22B0.t6 PTrace0Q22B0.s6 (Bank0J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.singleCheck 22 i (Stream.powers 22) PTrace0Q22B0.s5 PTrace0Q22B0.d6 PTrace0Q22B0.t6 PTrace0Q22B0.s6 (Bank0J5.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 22 i (Stream.powers 22) PTrace0Q22B0.s6 PTrace0Q22B0.d7 PTrace0Q22B0.t7 PTrace0Q22B0.s7 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.singleCheck 22 i (Stream.powers 22) PTrace0Q22B0.s6 PTrace0Q22B0.d7 PTrace0Q22B0.t7 PTrace0Q22B0.s7 (Bank0J4.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 22 i (Stream.powers 22) PTrace0Q22B0.s7 PTrace0Q22B0.d8 PTrace0Q22B0.t8 PTrace0Q22B0.s8 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.singleCheck 22 i (Stream.powers 22) PTrace0Q22B0.s7 PTrace0Q22B0.d8 PTrace0Q22B0.t8 PTrace0Q22B0.s8 (Bank0J3.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 22 i (Stream.powers 22) PTrace0Q22B0.s8 PTrace0Q22B0.d9 PTrace0Q22B0.t9 PTrace0Q22B0.s9 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.singleCheck 22 i (Stream.powers 22) PTrace0Q22B0.s8 PTrace0Q22B0.d9 PTrace0Q22B0.t9 PTrace0Q22B0.s9 (Bank0J2.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 22 i (Stream.powers 22) PTrace0Q22B0.s9 PTrace0Q22B0.d10 PTrace0Q22B0.t10 PTrace0Q22B0.s10 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.singleCheck 22 i (Stream.powers 22) PTrace0Q22B0.s9 PTrace0Q22B0.d10 PTrace0Q22B0.t10 PTrace0Q22B0.s10 (Bank0J1.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 22 i (Stream.powers 22) PTrace0Q22B0.s10 PTrace0Q22B0.d11 PTrace0Q22B0.t11 PTrace0Q22B0.s11 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.singleCheck 22 i (Stream.powers 22) PTrace0Q22B0.s10 PTrace0Q22B0.d11 PTrace0Q22B0.t11 PTrace0Q22B0.s11 (Bank0J0.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B1
def s0:Vec:=capsFixture 0 1 22 0 0
def s1:Vec:=capsFixture 0 1 22 1 0
def d1:Vec:=capsFixture 0 1 22 1 1
def t1:Vec:=capsFixture 0 1 22 1 2
def s2:Vec:=capsFixture 0 1 22 2 0
def d2:Vec:=capsFixture 0 1 22 2 1
def t2:Vec:=capsFixture 0 1 22 2 2
def s3:Vec:=capsFixture 0 1 22 3 0
def d3:Vec:=capsFixture 0 1 22 3 1
def t3:Vec:=capsFixture 0 1 22 3 2
def s4:Vec:=capsFixture 0 1 22 4 0
def d4:Vec:=capsFixture 0 1 22 4 1
def t4:Vec:=capsFixture 0 1 22 4 2
def s5:Vec:=capsFixture 0 1 22 5 0
def d5:Vec:=capsFixture 0 1 22 5 1
def t5:Vec:=capsFixture 0 1 22 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q22B1.s0 PEnds0J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.startCheck PTrace0Q22B1.s0 PEnds0J5.ends i=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 22 i (Stream.powers 22) PTrace0Q22B1.s0 PTrace0Q22B1.d1 PTrace0Q22B1.t1 PTrace0Q22B1.s1 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.singleCheck 22 i (Stream.powers 22) PTrace0Q22B1.s0 PTrace0Q22B1.d1 PTrace0Q22B1.t1 PTrace0Q22B1.s1 (Bank0J4.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 22 i (Stream.powers 22) PTrace0Q22B1.s1 PTrace0Q22B1.d2 PTrace0Q22B1.t2 PTrace0Q22B1.s2 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.singleCheck 22 i (Stream.powers 22) PTrace0Q22B1.s1 PTrace0Q22B1.d2 PTrace0Q22B1.t2 PTrace0Q22B1.s2 (Bank0J3.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 22 i (Stream.powers 22) PTrace0Q22B1.s2 PTrace0Q22B1.d3 PTrace0Q22B1.t3 PTrace0Q22B1.s3 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.singleCheck 22 i (Stream.powers 22) PTrace0Q22B1.s2 PTrace0Q22B1.d3 PTrace0Q22B1.t3 PTrace0Q22B1.s3 (Bank0J2.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 22 i (Stream.powers 22) PTrace0Q22B1.s3 PTrace0Q22B1.d4 PTrace0Q22B1.t4 PTrace0Q22B1.s4 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.singleCheck 22 i (Stream.powers 22) PTrace0Q22B1.s3 PTrace0Q22B1.d4 PTrace0Q22B1.t4 PTrace0Q22B1.s4 (Bank0J1.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 22 i (Stream.powers 22) PTrace0Q22B1.s4 PTrace0Q22B1.d5 PTrace0Q22B1.t5 PTrace0Q22B1.s5 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.singleCheck 22 i (Stream.powers 22) PTrace0Q22B1.s4 PTrace0Q22B1.d5 PTrace0Q22B1.t5 PTrace0Q22B1.s5 (Bank0J0.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q22B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q22
theorem values:(Stream.cost 8 22 PTrace0Q22B0.s11,Stream.cost 16 22 PTrace0Q22B0.s5,Stream.cost 8 22 PTrace0Q22B1.s5)=(17534494678055548224904253569181203673,35630048324227466099117598842201979086653453552842483,47570080591719866576763303848501755678131449381904109):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q22
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B0
def s0:Vec:=capsFixture 0 0 24 0 0
def s1:Vec:=capsFixture 0 0 24 1 0
def d1:Vec:=capsFixture 0 0 24 1 1
def t1:Vec:=capsFixture 0 0 24 1 2
def s2:Vec:=capsFixture 0 0 24 2 0
def d2:Vec:=capsFixture 0 0 24 2 1
def t2:Vec:=capsFixture 0 0 24 2 2
def s3:Vec:=capsFixture 0 0 24 3 0
def d3:Vec:=capsFixture 0 0 24 3 1
def t3:Vec:=capsFixture 0 0 24 3 2
def s4:Vec:=capsFixture 0 0 24 4 0
def d4:Vec:=capsFixture 0 0 24 4 1
def t4:Vec:=capsFixture 0 0 24 4 2
def s5:Vec:=capsFixture 0 0 24 5 0
def d5:Vec:=capsFixture 0 0 24 5 1
def t5:Vec:=capsFixture 0 0 24 5 2
def s6:Vec:=capsFixture 0 0 24 6 0
def d6:Vec:=capsFixture 0 0 24 6 1
def t6:Vec:=capsFixture 0 0 24 6 2
def s7:Vec:=capsFixture 0 0 24 7 0
def d7:Vec:=capsFixture 0 0 24 7 1
def t7:Vec:=capsFixture 0 0 24 7 2
def s8:Vec:=capsFixture 0 0 24 8 0
def d8:Vec:=capsFixture 0 0 24 8 1
def t8:Vec:=capsFixture 0 0 24 8 2
def s9:Vec:=capsFixture 0 0 24 9 0
def d9:Vec:=capsFixture 0 0 24 9 1
def t9:Vec:=capsFixture 0 0 24 9 2
def s10:Vec:=capsFixture 0 0 24 10 0
def d10:Vec:=capsFixture 0 0 24 10 1
def t10:Vec:=capsFixture 0 0 24 10 2
def s11:Vec:=capsFixture 0 0 24 11 0
def d11:Vec:=capsFixture 0 0 24 11 1
def t11:Vec:=capsFixture 0 0 24 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q24B0.s0 PEnds0J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.startCheck PTrace0Q24B0.s0 PEnds0J11.ends i=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 24 i (Stream.powers 24) PTrace0Q24B0.s0 PTrace0Q24B0.d1 PTrace0Q24B0.t1 PTrace0Q24B0.s1 (Bank0J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.singleCheck 24 i (Stream.powers 24) PTrace0Q24B0.s0 PTrace0Q24B0.d1 PTrace0Q24B0.t1 PTrace0Q24B0.s1 (Bank0J10.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 24 i (Stream.powers 24) PTrace0Q24B0.s1 PTrace0Q24B0.d2 PTrace0Q24B0.t2 PTrace0Q24B0.s2 (Bank0J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.singleCheck 24 i (Stream.powers 24) PTrace0Q24B0.s1 PTrace0Q24B0.d2 PTrace0Q24B0.t2 PTrace0Q24B0.s2 (Bank0J9.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 24 i (Stream.powers 24) PTrace0Q24B0.s2 PTrace0Q24B0.d3 PTrace0Q24B0.t3 PTrace0Q24B0.s3 (Bank0J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.singleCheck 24 i (Stream.powers 24) PTrace0Q24B0.s2 PTrace0Q24B0.d3 PTrace0Q24B0.t3 PTrace0Q24B0.s3 (Bank0J8.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 24 i (Stream.powers 24) PTrace0Q24B0.s3 PTrace0Q24B0.d4 PTrace0Q24B0.t4 PTrace0Q24B0.s4 (Bank0J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.singleCheck 24 i (Stream.powers 24) PTrace0Q24B0.s3 PTrace0Q24B0.d4 PTrace0Q24B0.t4 PTrace0Q24B0.s4 (Bank0J7.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 24 i (Stream.powers 24) PTrace0Q24B0.s4 PTrace0Q24B0.d5 PTrace0Q24B0.t5 PTrace0Q24B0.s5 (Bank0J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.singleCheck 24 i (Stream.powers 24) PTrace0Q24B0.s4 PTrace0Q24B0.d5 PTrace0Q24B0.t5 PTrace0Q24B0.s5 (Bank0J6.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 24 i (Stream.powers 24) PTrace0Q24B0.s5 PTrace0Q24B0.d6 PTrace0Q24B0.t6 PTrace0Q24B0.s6 (Bank0J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.singleCheck 24 i (Stream.powers 24) PTrace0Q24B0.s5 PTrace0Q24B0.d6 PTrace0Q24B0.t6 PTrace0Q24B0.s6 (Bank0J5.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 24 i (Stream.powers 24) PTrace0Q24B0.s6 PTrace0Q24B0.d7 PTrace0Q24B0.t7 PTrace0Q24B0.s7 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.singleCheck 24 i (Stream.powers 24) PTrace0Q24B0.s6 PTrace0Q24B0.d7 PTrace0Q24B0.t7 PTrace0Q24B0.s7 (Bank0J4.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 24 i (Stream.powers 24) PTrace0Q24B0.s7 PTrace0Q24B0.d8 PTrace0Q24B0.t8 PTrace0Q24B0.s8 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.singleCheck 24 i (Stream.powers 24) PTrace0Q24B0.s7 PTrace0Q24B0.d8 PTrace0Q24B0.t8 PTrace0Q24B0.s8 (Bank0J3.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 24 i (Stream.powers 24) PTrace0Q24B0.s8 PTrace0Q24B0.d9 PTrace0Q24B0.t9 PTrace0Q24B0.s9 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.singleCheck 24 i (Stream.powers 24) PTrace0Q24B0.s8 PTrace0Q24B0.d9 PTrace0Q24B0.t9 PTrace0Q24B0.s9 (Bank0J2.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 24 i (Stream.powers 24) PTrace0Q24B0.s9 PTrace0Q24B0.d10 PTrace0Q24B0.t10 PTrace0Q24B0.s10 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.singleCheck 24 i (Stream.powers 24) PTrace0Q24B0.s9 PTrace0Q24B0.d10 PTrace0Q24B0.t10 PTrace0Q24B0.s10 (Bank0J1.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 24 i (Stream.powers 24) PTrace0Q24B0.s10 PTrace0Q24B0.d11 PTrace0Q24B0.t11 PTrace0Q24B0.s11 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.singleCheck 24 i (Stream.powers 24) PTrace0Q24B0.s10 PTrace0Q24B0.d11 PTrace0Q24B0.t11 PTrace0Q24B0.s11 (Bank0J0.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B1
def s0:Vec:=capsFixture 0 1 24 0 0
def s1:Vec:=capsFixture 0 1 24 1 0
def d1:Vec:=capsFixture 0 1 24 1 1
def t1:Vec:=capsFixture 0 1 24 1 2
def s2:Vec:=capsFixture 0 1 24 2 0
def d2:Vec:=capsFixture 0 1 24 2 1
def t2:Vec:=capsFixture 0 1 24 2 2
def s3:Vec:=capsFixture 0 1 24 3 0
def d3:Vec:=capsFixture 0 1 24 3 1
def t3:Vec:=capsFixture 0 1 24 3 2
def s4:Vec:=capsFixture 0 1 24 4 0
def d4:Vec:=capsFixture 0 1 24 4 1
def t4:Vec:=capsFixture 0 1 24 4 2
def s5:Vec:=capsFixture 0 1 24 5 0
def d5:Vec:=capsFixture 0 1 24 5 1
def t5:Vec:=capsFixture 0 1 24 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q24B1.s0 PEnds0J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.startCheck PTrace0Q24B1.s0 PEnds0J5.ends i=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 24 i (Stream.powers 24) PTrace0Q24B1.s0 PTrace0Q24B1.d1 PTrace0Q24B1.t1 PTrace0Q24B1.s1 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.singleCheck 24 i (Stream.powers 24) PTrace0Q24B1.s0 PTrace0Q24B1.d1 PTrace0Q24B1.t1 PTrace0Q24B1.s1 (Bank0J4.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 24 i (Stream.powers 24) PTrace0Q24B1.s1 PTrace0Q24B1.d2 PTrace0Q24B1.t2 PTrace0Q24B1.s2 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.singleCheck 24 i (Stream.powers 24) PTrace0Q24B1.s1 PTrace0Q24B1.d2 PTrace0Q24B1.t2 PTrace0Q24B1.s2 (Bank0J3.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 24 i (Stream.powers 24) PTrace0Q24B1.s2 PTrace0Q24B1.d3 PTrace0Q24B1.t3 PTrace0Q24B1.s3 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.singleCheck 24 i (Stream.powers 24) PTrace0Q24B1.s2 PTrace0Q24B1.d3 PTrace0Q24B1.t3 PTrace0Q24B1.s3 (Bank0J2.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 24 i (Stream.powers 24) PTrace0Q24B1.s3 PTrace0Q24B1.d4 PTrace0Q24B1.t4 PTrace0Q24B1.s4 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.singleCheck 24 i (Stream.powers 24) PTrace0Q24B1.s3 PTrace0Q24B1.d4 PTrace0Q24B1.t4 PTrace0Q24B1.s4 (Bank0J1.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 24 i (Stream.powers 24) PTrace0Q24B1.s4 PTrace0Q24B1.d5 PTrace0Q24B1.t5 PTrace0Q24B1.s5 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.singleCheck 24 i (Stream.powers 24) PTrace0Q24B1.s4 PTrace0Q24B1.d5 PTrace0Q24B1.t5 PTrace0Q24B1.s5 (Bank0J0.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q24B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q24
theorem values:(Stream.cost 8 24 PTrace0Q24B0.s11,Stream.cost 16 24 PTrace0Q24B0.s5,Stream.cost 8 24 PTrace0Q24B1.s5)=(50385221075431868141358778996591260531,62706291666617408161657009240664746097382428029899983,83831960811199183503540067877328688134400116584715907):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q24
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B0
def s0:Vec:=capsFixture 0 0 28 0 0
def s1:Vec:=capsFixture 0 0 28 1 0
def d1:Vec:=capsFixture 0 0 28 1 1
def t1:Vec:=capsFixture 0 0 28 1 2
def s2:Vec:=capsFixture 0 0 28 2 0
def d2:Vec:=capsFixture 0 0 28 2 1
def t2:Vec:=capsFixture 0 0 28 2 2
def s3:Vec:=capsFixture 0 0 28 3 0
def d3:Vec:=capsFixture 0 0 28 3 1
def t3:Vec:=capsFixture 0 0 28 3 2
def s4:Vec:=capsFixture 0 0 28 4 0
def d4:Vec:=capsFixture 0 0 28 4 1
def t4:Vec:=capsFixture 0 0 28 4 2
def s5:Vec:=capsFixture 0 0 28 5 0
def d5:Vec:=capsFixture 0 0 28 5 1
def t5:Vec:=capsFixture 0 0 28 5 2
def s6:Vec:=capsFixture 0 0 28 6 0
def d6:Vec:=capsFixture 0 0 28 6 1
def t6:Vec:=capsFixture 0 0 28 6 2
def s7:Vec:=capsFixture 0 0 28 7 0
def d7:Vec:=capsFixture 0 0 28 7 1
def t7:Vec:=capsFixture 0 0 28 7 2
def s8:Vec:=capsFixture 0 0 28 8 0
def d8:Vec:=capsFixture 0 0 28 8 1
def t8:Vec:=capsFixture 0 0 28 8 2
def s9:Vec:=capsFixture 0 0 28 9 0
def d9:Vec:=capsFixture 0 0 28 9 1
def t9:Vec:=capsFixture 0 0 28 9 2
def s10:Vec:=capsFixture 0 0 28 10 0
def d10:Vec:=capsFixture 0 0 28 10 1
def t10:Vec:=capsFixture 0 0 28 10 2
def s11:Vec:=capsFixture 0 0 28 11 0
def d11:Vec:=capsFixture 0 0 28 11 1
def t11:Vec:=capsFixture 0 0 28 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q28B0.s0 PEnds0J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.startCheck PTrace0Q28B0.s0 PEnds0J11.ends i=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 28 i (Stream.powers 28) PTrace0Q28B0.s0 PTrace0Q28B0.d1 PTrace0Q28B0.t1 PTrace0Q28B0.s1 (Bank0J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.singleCheck 28 i (Stream.powers 28) PTrace0Q28B0.s0 PTrace0Q28B0.d1 PTrace0Q28B0.t1 PTrace0Q28B0.s1 (Bank0J10.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 28 i (Stream.powers 28) PTrace0Q28B0.s1 PTrace0Q28B0.d2 PTrace0Q28B0.t2 PTrace0Q28B0.s2 (Bank0J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.singleCheck 28 i (Stream.powers 28) PTrace0Q28B0.s1 PTrace0Q28B0.d2 PTrace0Q28B0.t2 PTrace0Q28B0.s2 (Bank0J9.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 28 i (Stream.powers 28) PTrace0Q28B0.s2 PTrace0Q28B0.d3 PTrace0Q28B0.t3 PTrace0Q28B0.s3 (Bank0J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.singleCheck 28 i (Stream.powers 28) PTrace0Q28B0.s2 PTrace0Q28B0.d3 PTrace0Q28B0.t3 PTrace0Q28B0.s3 (Bank0J8.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 28 i (Stream.powers 28) PTrace0Q28B0.s3 PTrace0Q28B0.d4 PTrace0Q28B0.t4 PTrace0Q28B0.s4 (Bank0J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.singleCheck 28 i (Stream.powers 28) PTrace0Q28B0.s3 PTrace0Q28B0.d4 PTrace0Q28B0.t4 PTrace0Q28B0.s4 (Bank0J7.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 28 i (Stream.powers 28) PTrace0Q28B0.s4 PTrace0Q28B0.d5 PTrace0Q28B0.t5 PTrace0Q28B0.s5 (Bank0J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.singleCheck 28 i (Stream.powers 28) PTrace0Q28B0.s4 PTrace0Q28B0.d5 PTrace0Q28B0.t5 PTrace0Q28B0.s5 (Bank0J6.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 28 i (Stream.powers 28) PTrace0Q28B0.s5 PTrace0Q28B0.d6 PTrace0Q28B0.t6 PTrace0Q28B0.s6 (Bank0J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.singleCheck 28 i (Stream.powers 28) PTrace0Q28B0.s5 PTrace0Q28B0.d6 PTrace0Q28B0.t6 PTrace0Q28B0.s6 (Bank0J5.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 28 i (Stream.powers 28) PTrace0Q28B0.s6 PTrace0Q28B0.d7 PTrace0Q28B0.t7 PTrace0Q28B0.s7 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.singleCheck 28 i (Stream.powers 28) PTrace0Q28B0.s6 PTrace0Q28B0.d7 PTrace0Q28B0.t7 PTrace0Q28B0.s7 (Bank0J4.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 28 i (Stream.powers 28) PTrace0Q28B0.s7 PTrace0Q28B0.d8 PTrace0Q28B0.t8 PTrace0Q28B0.s8 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.singleCheck 28 i (Stream.powers 28) PTrace0Q28B0.s7 PTrace0Q28B0.d8 PTrace0Q28B0.t8 PTrace0Q28B0.s8 (Bank0J3.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 28 i (Stream.powers 28) PTrace0Q28B0.s8 PTrace0Q28B0.d9 PTrace0Q28B0.t9 PTrace0Q28B0.s9 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.singleCheck 28 i (Stream.powers 28) PTrace0Q28B0.s8 PTrace0Q28B0.d9 PTrace0Q28B0.t9 PTrace0Q28B0.s9 (Bank0J2.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 28 i (Stream.powers 28) PTrace0Q28B0.s9 PTrace0Q28B0.d10 PTrace0Q28B0.t10 PTrace0Q28B0.s10 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.singleCheck 28 i (Stream.powers 28) PTrace0Q28B0.s9 PTrace0Q28B0.d10 PTrace0Q28B0.t10 PTrace0Q28B0.s10 (Bank0J1.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 28 i (Stream.powers 28) PTrace0Q28B0.s10 PTrace0Q28B0.d11 PTrace0Q28B0.t11 PTrace0Q28B0.s11 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.singleCheck 28 i (Stream.powers 28) PTrace0Q28B0.s10 PTrace0Q28B0.d11 PTrace0Q28B0.t11 PTrace0Q28B0.s11 (Bank0J0.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B1
def s0:Vec:=capsFixture 0 1 28 0 0
def s1:Vec:=capsFixture 0 1 28 1 0
def d1:Vec:=capsFixture 0 1 28 1 1
def t1:Vec:=capsFixture 0 1 28 1 2
def s2:Vec:=capsFixture 0 1 28 2 0
def d2:Vec:=capsFixture 0 1 28 2 1
def t2:Vec:=capsFixture 0 1 28 2 2
def s3:Vec:=capsFixture 0 1 28 3 0
def d3:Vec:=capsFixture 0 1 28 3 1
def t3:Vec:=capsFixture 0 1 28 3 2
def s4:Vec:=capsFixture 0 1 28 4 0
def d4:Vec:=capsFixture 0 1 28 4 1
def t4:Vec:=capsFixture 0 1 28 4 2
def s5:Vec:=capsFixture 0 1 28 5 0
def d5:Vec:=capsFixture 0 1 28 5 1
def t5:Vec:=capsFixture 0 1 28 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q28B1.s0 PEnds0J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.startCheck PTrace0Q28B1.s0 PEnds0J5.ends i=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 28 i (Stream.powers 28) PTrace0Q28B1.s0 PTrace0Q28B1.d1 PTrace0Q28B1.t1 PTrace0Q28B1.s1 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.singleCheck 28 i (Stream.powers 28) PTrace0Q28B1.s0 PTrace0Q28B1.d1 PTrace0Q28B1.t1 PTrace0Q28B1.s1 (Bank0J4.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 28 i (Stream.powers 28) PTrace0Q28B1.s1 PTrace0Q28B1.d2 PTrace0Q28B1.t2 PTrace0Q28B1.s2 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.singleCheck 28 i (Stream.powers 28) PTrace0Q28B1.s1 PTrace0Q28B1.d2 PTrace0Q28B1.t2 PTrace0Q28B1.s2 (Bank0J3.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 28 i (Stream.powers 28) PTrace0Q28B1.s2 PTrace0Q28B1.d3 PTrace0Q28B1.t3 PTrace0Q28B1.s3 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.singleCheck 28 i (Stream.powers 28) PTrace0Q28B1.s2 PTrace0Q28B1.d3 PTrace0Q28B1.t3 PTrace0Q28B1.s3 (Bank0J2.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 28 i (Stream.powers 28) PTrace0Q28B1.s3 PTrace0Q28B1.d4 PTrace0Q28B1.t4 PTrace0Q28B1.s4 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.singleCheck 28 i (Stream.powers 28) PTrace0Q28B1.s3 PTrace0Q28B1.d4 PTrace0Q28B1.t4 PTrace0Q28B1.s4 (Bank0J1.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 28 i (Stream.powers 28) PTrace0Q28B1.s4 PTrace0Q28B1.d5 PTrace0Q28B1.t5 PTrace0Q28B1.s5 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.singleCheck 28 i (Stream.powers 28) PTrace0Q28B1.s4 PTrace0Q28B1.d5 PTrace0Q28B1.t5 PTrace0Q28B1.s5 (Bank0J0.cols.getD i #[])=true:=Stream.within through24 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q28B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q28
theorem values:(Stream.cost 8 28 PTrace0Q28B0.s11,Stream.cost 16 28 PTrace0Q28B0.s5,Stream.cost 8 28 PTrace0Q28B1.s5)=(349389511875334348285008033024436584742,175832599300283368482038054652580442049191102709459967,234745133195403541973252185426951176610809542771324555):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q28
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B0
def s0:Vec:=capsFixture 0 0 2 0 0
def s1:Vec:=capsFixture 0 0 2 1 0
def d1:Vec:=capsFixture 0 0 2 1 1
def t1:Vec:=capsFixture 0 0 2 1 2
def s2:Vec:=capsFixture 0 0 2 2 0
def d2:Vec:=capsFixture 0 0 2 2 1
def t2:Vec:=capsFixture 0 0 2 2 2
def s3:Vec:=capsFixture 0 0 2 3 0
def d3:Vec:=capsFixture 0 0 2 3 1
def t3:Vec:=capsFixture 0 0 2 3 2
def s4:Vec:=capsFixture 0 0 2 4 0
def d4:Vec:=capsFixture 0 0 2 4 1
def t4:Vec:=capsFixture 0 0 2 4 2
def s5:Vec:=capsFixture 0 0 2 5 0
def d5:Vec:=capsFixture 0 0 2 5 1
def t5:Vec:=capsFixture 0 0 2 5 2
def s6:Vec:=capsFixture 0 0 2 6 0
def d6:Vec:=capsFixture 0 0 2 6 1
def t6:Vec:=capsFixture 0 0 2 6 2
def s7:Vec:=capsFixture 0 0 2 7 0
def d7:Vec:=capsFixture 0 0 2 7 1
def t7:Vec:=capsFixture 0 0 2 7 2
def s8:Vec:=capsFixture 0 0 2 8 0
def d8:Vec:=capsFixture 0 0 2 8 1
def t8:Vec:=capsFixture 0 0 2 8 2
def s9:Vec:=capsFixture 0 0 2 9 0
def d9:Vec:=capsFixture 0 0 2 9 1
def t9:Vec:=capsFixture 0 0 2 9 2
def s10:Vec:=capsFixture 0 0 2 10 0
def d10:Vec:=capsFixture 0 0 2 10 1
def t10:Vec:=capsFixture 0 0 2 10 2
def s11:Vec:=capsFixture 0 0 2 11 0
def d11:Vec:=capsFixture 0 0 2 11 1
def t11:Vec:=capsFixture 0 0 2 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q2B0.s0 PEnds0J11.ends i
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.startCheck PTrace0Q2B0.s0 PEnds0J11.ends i=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 2 i (Stream.powers 2) PTrace0Q2B0.s0 PTrace0Q2B0.d1 PTrace0Q2B0.t1 PTrace0Q2B0.s1 (Bank0J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.singleCheck 2 i (Stream.powers 2) PTrace0Q2B0.s0 PTrace0Q2B0.d1 PTrace0Q2B0.t1 PTrace0Q2B0.s1 (Bank0J10.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 2 i (Stream.powers 2) PTrace0Q2B0.s1 PTrace0Q2B0.d2 PTrace0Q2B0.t2 PTrace0Q2B0.s2 (Bank0J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.singleCheck 2 i (Stream.powers 2) PTrace0Q2B0.s1 PTrace0Q2B0.d2 PTrace0Q2B0.t2 PTrace0Q2B0.s2 (Bank0J9.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 2 i (Stream.powers 2) PTrace0Q2B0.s2 PTrace0Q2B0.d3 PTrace0Q2B0.t3 PTrace0Q2B0.s3 (Bank0J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.singleCheck 2 i (Stream.powers 2) PTrace0Q2B0.s2 PTrace0Q2B0.d3 PTrace0Q2B0.t3 PTrace0Q2B0.s3 (Bank0J8.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 2 i (Stream.powers 2) PTrace0Q2B0.s3 PTrace0Q2B0.d4 PTrace0Q2B0.t4 PTrace0Q2B0.s4 (Bank0J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.singleCheck 2 i (Stream.powers 2) PTrace0Q2B0.s3 PTrace0Q2B0.d4 PTrace0Q2B0.t4 PTrace0Q2B0.s4 (Bank0J7.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 2 i (Stream.powers 2) PTrace0Q2B0.s4 PTrace0Q2B0.d5 PTrace0Q2B0.t5 PTrace0Q2B0.s5 (Bank0J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.singleCheck 2 i (Stream.powers 2) PTrace0Q2B0.s4 PTrace0Q2B0.d5 PTrace0Q2B0.t5 PTrace0Q2B0.s5 (Bank0J6.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 2 i (Stream.powers 2) PTrace0Q2B0.s5 PTrace0Q2B0.d6 PTrace0Q2B0.t6 PTrace0Q2B0.s6 (Bank0J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.singleCheck 2 i (Stream.powers 2) PTrace0Q2B0.s5 PTrace0Q2B0.d6 PTrace0Q2B0.t6 PTrace0Q2B0.s6 (Bank0J5.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 2 i (Stream.powers 2) PTrace0Q2B0.s6 PTrace0Q2B0.d7 PTrace0Q2B0.t7 PTrace0Q2B0.s7 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.singleCheck 2 i (Stream.powers 2) PTrace0Q2B0.s6 PTrace0Q2B0.d7 PTrace0Q2B0.t7 PTrace0Q2B0.s7 (Bank0J4.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 2 i (Stream.powers 2) PTrace0Q2B0.s7 PTrace0Q2B0.d8 PTrace0Q2B0.t8 PTrace0Q2B0.s8 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.singleCheck 2 i (Stream.powers 2) PTrace0Q2B0.s7 PTrace0Q2B0.d8 PTrace0Q2B0.t8 PTrace0Q2B0.s8 (Bank0J3.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 2 i (Stream.powers 2) PTrace0Q2B0.s8 PTrace0Q2B0.d9 PTrace0Q2B0.t9 PTrace0Q2B0.s9 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.singleCheck 2 i (Stream.powers 2) PTrace0Q2B0.s8 PTrace0Q2B0.d9 PTrace0Q2B0.t9 PTrace0Q2B0.s9 (Bank0J2.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 2 i (Stream.powers 2) PTrace0Q2B0.s9 PTrace0Q2B0.d10 PTrace0Q2B0.t10 PTrace0Q2B0.s10 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.singleCheck 2 i (Stream.powers 2) PTrace0Q2B0.s9 PTrace0Q2B0.d10 PTrace0Q2B0.t10 PTrace0Q2B0.s10 (Bank0J1.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 2 i (Stream.powers 2) PTrace0Q2B0.s10 PTrace0Q2B0.d11 PTrace0Q2B0.t11 PTrace0Q2B0.s11 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.singleCheck 2 i (Stream.powers 2) PTrace0Q2B0.s10 PTrace0Q2B0.d11 PTrace0Q2B0.t11 PTrace0Q2B0.s11 (Bank0J0.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B1
def s0:Vec:=capsFixture 0 1 2 0 0
def s1:Vec:=capsFixture 0 1 2 1 0
def d1:Vec:=capsFixture 0 1 2 1 1
def t1:Vec:=capsFixture 0 1 2 1 2
def s2:Vec:=capsFixture 0 1 2 2 0
def d2:Vec:=capsFixture 0 1 2 2 1
def t2:Vec:=capsFixture 0 1 2 2 2
def s3:Vec:=capsFixture 0 1 2 3 0
def d3:Vec:=capsFixture 0 1 2 3 1
def t3:Vec:=capsFixture 0 1 2 3 2
def s4:Vec:=capsFixture 0 1 2 4 0
def d4:Vec:=capsFixture 0 1 2 4 1
def t4:Vec:=capsFixture 0 1 2 4 2
def s5:Vec:=capsFixture 0 1 2 5 0
def d5:Vec:=capsFixture 0 1 2 5 1
def t5:Vec:=capsFixture 0 1 2 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q2B1.s0 PEnds0J5.ends i
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.startCheck PTrace0Q2B1.s0 PEnds0J5.ends i=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 2 i (Stream.powers 2) PTrace0Q2B1.s0 PTrace0Q2B1.d1 PTrace0Q2B1.t1 PTrace0Q2B1.s1 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.singleCheck 2 i (Stream.powers 2) PTrace0Q2B1.s0 PTrace0Q2B1.d1 PTrace0Q2B1.t1 PTrace0Q2B1.s1 (Bank0J4.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 2 i (Stream.powers 2) PTrace0Q2B1.s1 PTrace0Q2B1.d2 PTrace0Q2B1.t2 PTrace0Q2B1.s2 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.singleCheck 2 i (Stream.powers 2) PTrace0Q2B1.s1 PTrace0Q2B1.d2 PTrace0Q2B1.t2 PTrace0Q2B1.s2 (Bank0J3.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 2 i (Stream.powers 2) PTrace0Q2B1.s2 PTrace0Q2B1.d3 PTrace0Q2B1.t3 PTrace0Q2B1.s3 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.singleCheck 2 i (Stream.powers 2) PTrace0Q2B1.s2 PTrace0Q2B1.d3 PTrace0Q2B1.t3 PTrace0Q2B1.s3 (Bank0J2.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 2 i (Stream.powers 2) PTrace0Q2B1.s3 PTrace0Q2B1.d4 PTrace0Q2B1.t4 PTrace0Q2B1.s4 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.singleCheck 2 i (Stream.powers 2) PTrace0Q2B1.s3 PTrace0Q2B1.d4 PTrace0Q2B1.t4 PTrace0Q2B1.s4 (Bank0J1.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 2 i (Stream.powers 2) PTrace0Q2B1.s4 PTrace0Q2B1.d5 PTrace0Q2B1.t5 PTrace0Q2B1.s5 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.singleCheck 2 i (Stream.powers 2) PTrace0Q2B1.s4 PTrace0Q2B1.d5 PTrace0Q2B1.t5 PTrace0Q2B1.s5 (Bank0J0.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q2B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q2
theorem values:(Stream.cost 8 2 PTrace0Q2B0.s11,Stream.cost 16 2 PTrace0Q2B0.s5,Stream.cost 8 2 PTrace0Q2B1.s5)=(20186975395963003796242723248,243757607021617235615086117868264269830174907424,228104616618241120269033149953633092547514340271):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q2
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B0
def s0:Vec:=capsFixture 0 0 36 0 0
def s1:Vec:=capsFixture 0 0 36 1 0
def d1:Vec:=capsFixture 0 0 36 1 1
def t1:Vec:=capsFixture 0 0 36 1 2
def s2:Vec:=capsFixture 0 0 36 2 0
def d2:Vec:=capsFixture 0 0 36 2 1
def t2:Vec:=capsFixture 0 0 36 2 2
def s3:Vec:=capsFixture 0 0 36 3 0
def d3:Vec:=capsFixture 0 0 36 3 1
def t3:Vec:=capsFixture 0 0 36 3 2
def s4:Vec:=capsFixture 0 0 36 4 0
def d4:Vec:=capsFixture 0 0 36 4 1
def t4:Vec:=capsFixture 0 0 36 4 2
def s5:Vec:=capsFixture 0 0 36 5 0
def d5:Vec:=capsFixture 0 0 36 5 1
def t5:Vec:=capsFixture 0 0 36 5 2
def s6:Vec:=capsFixture 0 0 36 6 0
def d6:Vec:=capsFixture 0 0 36 6 1
def t6:Vec:=capsFixture 0 0 36 6 2
def s7:Vec:=capsFixture 0 0 36 7 0
def d7:Vec:=capsFixture 0 0 36 7 1
def t7:Vec:=capsFixture 0 0 36 7 2
def s8:Vec:=capsFixture 0 0 36 8 0
def d8:Vec:=capsFixture 0 0 36 8 1
def t8:Vec:=capsFixture 0 0 36 8 2
def s9:Vec:=capsFixture 0 0 36 9 0
def d9:Vec:=capsFixture 0 0 36 9 1
def t9:Vec:=capsFixture 0 0 36 9 2
def s10:Vec:=capsFixture 0 0 36 10 0
def d10:Vec:=capsFixture 0 0 36 10 1
def t10:Vec:=capsFixture 0 0 36 10 2
def s11:Vec:=capsFixture 0 0 36 11 0
def d11:Vec:=capsFixture 0 0 36 11 1
def t11:Vec:=capsFixture 0 0 36 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q36B0.s0 PEnds0J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 5 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 37 checkIt=true:=Stream.together 0 32 5 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤36):Stream.startCheck PTrace0Q36B0.s0 PEnds0J11.ends i=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 36 i (Stream.powers 36) PTrace0Q36B0.s0 PTrace0Q36B0.d1 PTrace0Q36B0.t1 PTrace0Q36B0.s1 (Bank0J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 5 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 37 checkIt=true:=Stream.together 0 32 5 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤36):Stream.singleCheck 36 i (Stream.powers 36) PTrace0Q36B0.s0 PTrace0Q36B0.d1 PTrace0Q36B0.t1 PTrace0Q36B0.s1 (Bank0J10.cols.getD i #[])=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 36 i (Stream.powers 36) PTrace0Q36B0.s1 PTrace0Q36B0.d2 PTrace0Q36B0.t2 PTrace0Q36B0.s2 (Bank0J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 5 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 37 checkIt=true:=Stream.together 0 32 5 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤36):Stream.singleCheck 36 i (Stream.powers 36) PTrace0Q36B0.s1 PTrace0Q36B0.d2 PTrace0Q36B0.t2 PTrace0Q36B0.s2 (Bank0J9.cols.getD i #[])=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 36 i (Stream.powers 36) PTrace0Q36B0.s2 PTrace0Q36B0.d3 PTrace0Q36B0.t3 PTrace0Q36B0.s3 (Bank0J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 5 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 37 checkIt=true:=Stream.together 0 32 5 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤36):Stream.singleCheck 36 i (Stream.powers 36) PTrace0Q36B0.s2 PTrace0Q36B0.d3 PTrace0Q36B0.t3 PTrace0Q36B0.s3 (Bank0J8.cols.getD i #[])=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 36 i (Stream.powers 36) PTrace0Q36B0.s3 PTrace0Q36B0.d4 PTrace0Q36B0.t4 PTrace0Q36B0.s4 (Bank0J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 5 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 37 checkIt=true:=Stream.together 0 32 5 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤36):Stream.singleCheck 36 i (Stream.powers 36) PTrace0Q36B0.s3 PTrace0Q36B0.d4 PTrace0Q36B0.t4 PTrace0Q36B0.s4 (Bank0J7.cols.getD i #[])=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 36 i (Stream.powers 36) PTrace0Q36B0.s4 PTrace0Q36B0.d5 PTrace0Q36B0.t5 PTrace0Q36B0.s5 (Bank0J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 5 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 37 checkIt=true:=Stream.together 0 32 5 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤36):Stream.singleCheck 36 i (Stream.powers 36) PTrace0Q36B0.s4 PTrace0Q36B0.d5 PTrace0Q36B0.t5 PTrace0Q36B0.s5 (Bank0J6.cols.getD i #[])=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 36 i (Stream.powers 36) PTrace0Q36B0.s5 PTrace0Q36B0.d6 PTrace0Q36B0.t6 PTrace0Q36B0.s6 (Bank0J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 5 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 37 checkIt=true:=Stream.together 0 32 5 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤36):Stream.singleCheck 36 i (Stream.powers 36) PTrace0Q36B0.s5 PTrace0Q36B0.d6 PTrace0Q36B0.t6 PTrace0Q36B0.s6 (Bank0J5.cols.getD i #[])=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 36 i (Stream.powers 36) PTrace0Q36B0.s6 PTrace0Q36B0.d7 PTrace0Q36B0.t7 PTrace0Q36B0.s7 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 5 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 37 checkIt=true:=Stream.together 0 32 5 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤36):Stream.singleCheck 36 i (Stream.powers 36) PTrace0Q36B0.s6 PTrace0Q36B0.d7 PTrace0Q36B0.t7 PTrace0Q36B0.s7 (Bank0J4.cols.getD i #[])=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 36 i (Stream.powers 36) PTrace0Q36B0.s7 PTrace0Q36B0.d8 PTrace0Q36B0.t8 PTrace0Q36B0.s8 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 5 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 37 checkIt=true:=Stream.together 0 32 5 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤36):Stream.singleCheck 36 i (Stream.powers 36) PTrace0Q36B0.s7 PTrace0Q36B0.d8 PTrace0Q36B0.t8 PTrace0Q36B0.s8 (Bank0J3.cols.getD i #[])=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 36 i (Stream.powers 36) PTrace0Q36B0.s8 PTrace0Q36B0.d9 PTrace0Q36B0.t9 PTrace0Q36B0.s9 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 5 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 37 checkIt=true:=Stream.together 0 32 5 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤36):Stream.singleCheck 36 i (Stream.powers 36) PTrace0Q36B0.s8 PTrace0Q36B0.d9 PTrace0Q36B0.t9 PTrace0Q36B0.s9 (Bank0J2.cols.getD i #[])=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 36 i (Stream.powers 36) PTrace0Q36B0.s9 PTrace0Q36B0.d10 PTrace0Q36B0.t10 PTrace0Q36B0.s10 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 5 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 37 checkIt=true:=Stream.together 0 32 5 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤36):Stream.singleCheck 36 i (Stream.powers 36) PTrace0Q36B0.s9 PTrace0Q36B0.d10 PTrace0Q36B0.t10 PTrace0Q36B0.s10 (Bank0J1.cols.getD i #[])=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 36 i (Stream.powers 36) PTrace0Q36B0.s10 PTrace0Q36B0.d11 PTrace0Q36B0.t11 PTrace0Q36B0.s11 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 5 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 37 checkIt=true:=Stream.together 0 32 5 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤36):Stream.singleCheck 36 i (Stream.powers 36) PTrace0Q36B0.s10 PTrace0Q36B0.d11 PTrace0Q36B0.t11 PTrace0Q36B0.s11 (Bank0J0.cols.getD i #[])=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B1
def s0:Vec:=capsFixture 0 1 36 0 0
def s1:Vec:=capsFixture 0 1 36 1 0
def d1:Vec:=capsFixture 0 1 36 1 1
def t1:Vec:=capsFixture 0 1 36 1 2
def s2:Vec:=capsFixture 0 1 36 2 0
def d2:Vec:=capsFixture 0 1 36 2 1
def t2:Vec:=capsFixture 0 1 36 2 2
def s3:Vec:=capsFixture 0 1 36 3 0
def d3:Vec:=capsFixture 0 1 36 3 1
def t3:Vec:=capsFixture 0 1 36 3 2
def s4:Vec:=capsFixture 0 1 36 4 0
def d4:Vec:=capsFixture 0 1 36 4 1
def t4:Vec:=capsFixture 0 1 36 4 2
def s5:Vec:=capsFixture 0 1 36 5 0
def d5:Vec:=capsFixture 0 1 36 5 1
def t5:Vec:=capsFixture 0 1 36 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q36B1.s0 PEnds0J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 5 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 37 checkIt=true:=Stream.together 0 32 5 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤36):Stream.startCheck PTrace0Q36B1.s0 PEnds0J5.ends i=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 36 i (Stream.powers 36) PTrace0Q36B1.s0 PTrace0Q36B1.d1 PTrace0Q36B1.t1 PTrace0Q36B1.s1 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 5 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 37 checkIt=true:=Stream.together 0 32 5 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤36):Stream.singleCheck 36 i (Stream.powers 36) PTrace0Q36B1.s0 PTrace0Q36B1.d1 PTrace0Q36B1.t1 PTrace0Q36B1.s1 (Bank0J4.cols.getD i #[])=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 36 i (Stream.powers 36) PTrace0Q36B1.s1 PTrace0Q36B1.d2 PTrace0Q36B1.t2 PTrace0Q36B1.s2 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 5 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 37 checkIt=true:=Stream.together 0 32 5 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤36):Stream.singleCheck 36 i (Stream.powers 36) PTrace0Q36B1.s1 PTrace0Q36B1.d2 PTrace0Q36B1.t2 PTrace0Q36B1.s2 (Bank0J3.cols.getD i #[])=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 36 i (Stream.powers 36) PTrace0Q36B1.s2 PTrace0Q36B1.d3 PTrace0Q36B1.t3 PTrace0Q36B1.s3 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 5 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 37 checkIt=true:=Stream.together 0 32 5 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤36):Stream.singleCheck 36 i (Stream.powers 36) PTrace0Q36B1.s2 PTrace0Q36B1.d3 PTrace0Q36B1.t3 PTrace0Q36B1.s3 (Bank0J2.cols.getD i #[])=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 36 i (Stream.powers 36) PTrace0Q36B1.s3 PTrace0Q36B1.d4 PTrace0Q36B1.t4 PTrace0Q36B1.s4 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 5 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 37 checkIt=true:=Stream.together 0 32 5 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤36):Stream.singleCheck 36 i (Stream.powers 36) PTrace0Q36B1.s3 PTrace0Q36B1.d4 PTrace0Q36B1.t4 PTrace0Q36B1.s4 (Bank0J1.cols.getD i #[])=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 36 i (Stream.powers 36) PTrace0Q36B1.s4 PTrace0Q36B1.d5 PTrace0Q36B1.t5 PTrace0Q36B1.s5 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 5 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 37 checkIt=true:=Stream.together 0 32 5 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤36):Stream.singleCheck 36 i (Stream.powers 36) PTrace0Q36B1.s4 PTrace0Q36B1.d5 PTrace0Q36B1.t5 PTrace0Q36B1.s5 (Bank0J0.cols.getD i #[])=true:=Stream.within through32 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q36B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q36
theorem values:(Stream.cost 8 36 PTrace0Q36B0.s11,Stream.cost 16 36 PTrace0Q36B0.s5,Stream.cost 8 36 PTrace0Q36B1.s5)=(9946902310752559219757741307860624689123,1026646305201506727097887717491774343818693017880043827,1356612531657387218688589432977941425752037091940447473):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q36
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B0
def s0:Vec:=capsFixture 0 0 3 0 0
def s1:Vec:=capsFixture 0 0 3 1 0
def d1:Vec:=capsFixture 0 0 3 1 1
def t1:Vec:=capsFixture 0 0 3 1 2
def s2:Vec:=capsFixture 0 0 3 2 0
def d2:Vec:=capsFixture 0 0 3 2 1
def t2:Vec:=capsFixture 0 0 3 2 2
def s3:Vec:=capsFixture 0 0 3 3 0
def d3:Vec:=capsFixture 0 0 3 3 1
def t3:Vec:=capsFixture 0 0 3 3 2
def s4:Vec:=capsFixture 0 0 3 4 0
def d4:Vec:=capsFixture 0 0 3 4 1
def t4:Vec:=capsFixture 0 0 3 4 2
def s5:Vec:=capsFixture 0 0 3 5 0
def d5:Vec:=capsFixture 0 0 3 5 1
def t5:Vec:=capsFixture 0 0 3 5 2
def s6:Vec:=capsFixture 0 0 3 6 0
def d6:Vec:=capsFixture 0 0 3 6 1
def t6:Vec:=capsFixture 0 0 3 6 2
def s7:Vec:=capsFixture 0 0 3 7 0
def d7:Vec:=capsFixture 0 0 3 7 1
def t7:Vec:=capsFixture 0 0 3 7 2
def s8:Vec:=capsFixture 0 0 3 8 0
def d8:Vec:=capsFixture 0 0 3 8 1
def t8:Vec:=capsFixture 0 0 3 8 2
def s9:Vec:=capsFixture 0 0 3 9 0
def d9:Vec:=capsFixture 0 0 3 9 1
def t9:Vec:=capsFixture 0 0 3 9 2
def s10:Vec:=capsFixture 0 0 3 10 0
def d10:Vec:=capsFixture 0 0 3 10 1
def t10:Vec:=capsFixture 0 0 3 10 2
def s11:Vec:=capsFixture 0 0 3 11 0
def d11:Vec:=capsFixture 0 0 3 11 1
def t11:Vec:=capsFixture 0 0 3 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q3B0.s0 PEnds0J11.ends i
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.startCheck PTrace0Q3B0.s0 PEnds0J11.ends i=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 3 i (Stream.powers 3) PTrace0Q3B0.s0 PTrace0Q3B0.d1 PTrace0Q3B0.t1 PTrace0Q3B0.s1 (Bank0J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.singleCheck 3 i (Stream.powers 3) PTrace0Q3B0.s0 PTrace0Q3B0.d1 PTrace0Q3B0.t1 PTrace0Q3B0.s1 (Bank0J10.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 3 i (Stream.powers 3) PTrace0Q3B0.s1 PTrace0Q3B0.d2 PTrace0Q3B0.t2 PTrace0Q3B0.s2 (Bank0J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.singleCheck 3 i (Stream.powers 3) PTrace0Q3B0.s1 PTrace0Q3B0.d2 PTrace0Q3B0.t2 PTrace0Q3B0.s2 (Bank0J9.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 3 i (Stream.powers 3) PTrace0Q3B0.s2 PTrace0Q3B0.d3 PTrace0Q3B0.t3 PTrace0Q3B0.s3 (Bank0J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.singleCheck 3 i (Stream.powers 3) PTrace0Q3B0.s2 PTrace0Q3B0.d3 PTrace0Q3B0.t3 PTrace0Q3B0.s3 (Bank0J8.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 3 i (Stream.powers 3) PTrace0Q3B0.s3 PTrace0Q3B0.d4 PTrace0Q3B0.t4 PTrace0Q3B0.s4 (Bank0J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.singleCheck 3 i (Stream.powers 3) PTrace0Q3B0.s3 PTrace0Q3B0.d4 PTrace0Q3B0.t4 PTrace0Q3B0.s4 (Bank0J7.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 3 i (Stream.powers 3) PTrace0Q3B0.s4 PTrace0Q3B0.d5 PTrace0Q3B0.t5 PTrace0Q3B0.s5 (Bank0J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.singleCheck 3 i (Stream.powers 3) PTrace0Q3B0.s4 PTrace0Q3B0.d5 PTrace0Q3B0.t5 PTrace0Q3B0.s5 (Bank0J6.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 3 i (Stream.powers 3) PTrace0Q3B0.s5 PTrace0Q3B0.d6 PTrace0Q3B0.t6 PTrace0Q3B0.s6 (Bank0J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.singleCheck 3 i (Stream.powers 3) PTrace0Q3B0.s5 PTrace0Q3B0.d6 PTrace0Q3B0.t6 PTrace0Q3B0.s6 (Bank0J5.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 3 i (Stream.powers 3) PTrace0Q3B0.s6 PTrace0Q3B0.d7 PTrace0Q3B0.t7 PTrace0Q3B0.s7 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.singleCheck 3 i (Stream.powers 3) PTrace0Q3B0.s6 PTrace0Q3B0.d7 PTrace0Q3B0.t7 PTrace0Q3B0.s7 (Bank0J4.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 3 i (Stream.powers 3) PTrace0Q3B0.s7 PTrace0Q3B0.d8 PTrace0Q3B0.t8 PTrace0Q3B0.s8 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.singleCheck 3 i (Stream.powers 3) PTrace0Q3B0.s7 PTrace0Q3B0.d8 PTrace0Q3B0.t8 PTrace0Q3B0.s8 (Bank0J3.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 3 i (Stream.powers 3) PTrace0Q3B0.s8 PTrace0Q3B0.d9 PTrace0Q3B0.t9 PTrace0Q3B0.s9 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.singleCheck 3 i (Stream.powers 3) PTrace0Q3B0.s8 PTrace0Q3B0.d9 PTrace0Q3B0.t9 PTrace0Q3B0.s9 (Bank0J2.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 3 i (Stream.powers 3) PTrace0Q3B0.s9 PTrace0Q3B0.d10 PTrace0Q3B0.t10 PTrace0Q3B0.s10 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.singleCheck 3 i (Stream.powers 3) PTrace0Q3B0.s9 PTrace0Q3B0.d10 PTrace0Q3B0.t10 PTrace0Q3B0.s10 (Bank0J1.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 3 i (Stream.powers 3) PTrace0Q3B0.s10 PTrace0Q3B0.d11 PTrace0Q3B0.t11 PTrace0Q3B0.s11 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.singleCheck 3 i (Stream.powers 3) PTrace0Q3B0.s10 PTrace0Q3B0.d11 PTrace0Q3B0.t11 PTrace0Q3B0.s11 (Bank0J0.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B1
def s0:Vec:=capsFixture 0 1 3 0 0
def s1:Vec:=capsFixture 0 1 3 1 0
def d1:Vec:=capsFixture 0 1 3 1 1
def t1:Vec:=capsFixture 0 1 3 1 2
def s2:Vec:=capsFixture 0 1 3 2 0
def d2:Vec:=capsFixture 0 1 3 2 1
def t2:Vec:=capsFixture 0 1 3 2 2
def s3:Vec:=capsFixture 0 1 3 3 0
def d3:Vec:=capsFixture 0 1 3 3 1
def t3:Vec:=capsFixture 0 1 3 3 2
def s4:Vec:=capsFixture 0 1 3 4 0
def d4:Vec:=capsFixture 0 1 3 4 1
def t4:Vec:=capsFixture 0 1 3 4 2
def s5:Vec:=capsFixture 0 1 3 5 0
def d5:Vec:=capsFixture 0 1 3 5 1
def t5:Vec:=capsFixture 0 1 3 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q3B1.s0 PEnds0J5.ends i
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.startCheck PTrace0Q3B1.s0 PEnds0J5.ends i=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 3 i (Stream.powers 3) PTrace0Q3B1.s0 PTrace0Q3B1.d1 PTrace0Q3B1.t1 PTrace0Q3B1.s1 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.singleCheck 3 i (Stream.powers 3) PTrace0Q3B1.s0 PTrace0Q3B1.d1 PTrace0Q3B1.t1 PTrace0Q3B1.s1 (Bank0J4.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 3 i (Stream.powers 3) PTrace0Q3B1.s1 PTrace0Q3B1.d2 PTrace0Q3B1.t2 PTrace0Q3B1.s2 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.singleCheck 3 i (Stream.powers 3) PTrace0Q3B1.s1 PTrace0Q3B1.d2 PTrace0Q3B1.t2 PTrace0Q3B1.s2 (Bank0J3.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 3 i (Stream.powers 3) PTrace0Q3B1.s2 PTrace0Q3B1.d3 PTrace0Q3B1.t3 PTrace0Q3B1.s3 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.singleCheck 3 i (Stream.powers 3) PTrace0Q3B1.s2 PTrace0Q3B1.d3 PTrace0Q3B1.t3 PTrace0Q3B1.s3 (Bank0J2.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 3 i (Stream.powers 3) PTrace0Q3B1.s3 PTrace0Q3B1.d4 PTrace0Q3B1.t4 PTrace0Q3B1.s4 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.singleCheck 3 i (Stream.powers 3) PTrace0Q3B1.s3 PTrace0Q3B1.d4 PTrace0Q3B1.t4 PTrace0Q3B1.s4 (Bank0J1.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 3 i (Stream.powers 3) PTrace0Q3B1.s4 PTrace0Q3B1.d5 PTrace0Q3B1.t5 PTrace0Q3B1.s5 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.singleCheck 3 i (Stream.powers 3) PTrace0Q3B1.s4 PTrace0Q3B1.d5 PTrace0Q3B1.t5 PTrace0Q3B1.s5 (Bank0J0.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q3B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q3
theorem values:(Stream.cost 8 3 PTrace0Q3B0.s11,Stream.cost 16 3 PTrace0Q3B0.s5,Stream.cost 8 3 PTrace0Q3B1.s5)=(278634223107218021856326680805,1335946599554592150109680844224560692003098664399,1332784128597052861747930545437241406739820527798):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q3
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B0
def s0:Vec:=capsFixture 0 0 4 0 0
def s1:Vec:=capsFixture 0 0 4 1 0
def d1:Vec:=capsFixture 0 0 4 1 1
def t1:Vec:=capsFixture 0 0 4 1 2
def s2:Vec:=capsFixture 0 0 4 2 0
def d2:Vec:=capsFixture 0 0 4 2 1
def t2:Vec:=capsFixture 0 0 4 2 2
def s3:Vec:=capsFixture 0 0 4 3 0
def d3:Vec:=capsFixture 0 0 4 3 1
def t3:Vec:=capsFixture 0 0 4 3 2
def s4:Vec:=capsFixture 0 0 4 4 0
def d4:Vec:=capsFixture 0 0 4 4 1
def t4:Vec:=capsFixture 0 0 4 4 2
def s5:Vec:=capsFixture 0 0 4 5 0
def d5:Vec:=capsFixture 0 0 4 5 1
def t5:Vec:=capsFixture 0 0 4 5 2
def s6:Vec:=capsFixture 0 0 4 6 0
def d6:Vec:=capsFixture 0 0 4 6 1
def t6:Vec:=capsFixture 0 0 4 6 2
def s7:Vec:=capsFixture 0 0 4 7 0
def d7:Vec:=capsFixture 0 0 4 7 1
def t7:Vec:=capsFixture 0 0 4 7 2
def s8:Vec:=capsFixture 0 0 4 8 0
def d8:Vec:=capsFixture 0 0 4 8 1
def t8:Vec:=capsFixture 0 0 4 8 2
def s9:Vec:=capsFixture 0 0 4 9 0
def d9:Vec:=capsFixture 0 0 4 9 1
def t9:Vec:=capsFixture 0 0 4 9 2
def s10:Vec:=capsFixture 0 0 4 10 0
def d10:Vec:=capsFixture 0 0 4 10 1
def t10:Vec:=capsFixture 0 0 4 10 2
def s11:Vec:=capsFixture 0 0 4 11 0
def d11:Vec:=capsFixture 0 0 4 11 1
def t11:Vec:=capsFixture 0 0 4 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q4B0.s0 PEnds0J11.ends i
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.startCheck PTrace0Q4B0.s0 PEnds0J11.ends i=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 4 i (Stream.powers 4) PTrace0Q4B0.s0 PTrace0Q4B0.d1 PTrace0Q4B0.t1 PTrace0Q4B0.s1 (Bank0J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.singleCheck 4 i (Stream.powers 4) PTrace0Q4B0.s0 PTrace0Q4B0.d1 PTrace0Q4B0.t1 PTrace0Q4B0.s1 (Bank0J10.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 4 i (Stream.powers 4) PTrace0Q4B0.s1 PTrace0Q4B0.d2 PTrace0Q4B0.t2 PTrace0Q4B0.s2 (Bank0J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.singleCheck 4 i (Stream.powers 4) PTrace0Q4B0.s1 PTrace0Q4B0.d2 PTrace0Q4B0.t2 PTrace0Q4B0.s2 (Bank0J9.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 4 i (Stream.powers 4) PTrace0Q4B0.s2 PTrace0Q4B0.d3 PTrace0Q4B0.t3 PTrace0Q4B0.s3 (Bank0J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.singleCheck 4 i (Stream.powers 4) PTrace0Q4B0.s2 PTrace0Q4B0.d3 PTrace0Q4B0.t3 PTrace0Q4B0.s3 (Bank0J8.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 4 i (Stream.powers 4) PTrace0Q4B0.s3 PTrace0Q4B0.d4 PTrace0Q4B0.t4 PTrace0Q4B0.s4 (Bank0J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.singleCheck 4 i (Stream.powers 4) PTrace0Q4B0.s3 PTrace0Q4B0.d4 PTrace0Q4B0.t4 PTrace0Q4B0.s4 (Bank0J7.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 4 i (Stream.powers 4) PTrace0Q4B0.s4 PTrace0Q4B0.d5 PTrace0Q4B0.t5 PTrace0Q4B0.s5 (Bank0J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.singleCheck 4 i (Stream.powers 4) PTrace0Q4B0.s4 PTrace0Q4B0.d5 PTrace0Q4B0.t5 PTrace0Q4B0.s5 (Bank0J6.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 4 i (Stream.powers 4) PTrace0Q4B0.s5 PTrace0Q4B0.d6 PTrace0Q4B0.t6 PTrace0Q4B0.s6 (Bank0J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.singleCheck 4 i (Stream.powers 4) PTrace0Q4B0.s5 PTrace0Q4B0.d6 PTrace0Q4B0.t6 PTrace0Q4B0.s6 (Bank0J5.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 4 i (Stream.powers 4) PTrace0Q4B0.s6 PTrace0Q4B0.d7 PTrace0Q4B0.t7 PTrace0Q4B0.s7 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.singleCheck 4 i (Stream.powers 4) PTrace0Q4B0.s6 PTrace0Q4B0.d7 PTrace0Q4B0.t7 PTrace0Q4B0.s7 (Bank0J4.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 4 i (Stream.powers 4) PTrace0Q4B0.s7 PTrace0Q4B0.d8 PTrace0Q4B0.t8 PTrace0Q4B0.s8 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.singleCheck 4 i (Stream.powers 4) PTrace0Q4B0.s7 PTrace0Q4B0.d8 PTrace0Q4B0.t8 PTrace0Q4B0.s8 (Bank0J3.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 4 i (Stream.powers 4) PTrace0Q4B0.s8 PTrace0Q4B0.d9 PTrace0Q4B0.t9 PTrace0Q4B0.s9 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.singleCheck 4 i (Stream.powers 4) PTrace0Q4B0.s8 PTrace0Q4B0.d9 PTrace0Q4B0.t9 PTrace0Q4B0.s9 (Bank0J2.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 4 i (Stream.powers 4) PTrace0Q4B0.s9 PTrace0Q4B0.d10 PTrace0Q4B0.t10 PTrace0Q4B0.s10 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.singleCheck 4 i (Stream.powers 4) PTrace0Q4B0.s9 PTrace0Q4B0.d10 PTrace0Q4B0.t10 PTrace0Q4B0.s10 (Bank0J1.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 4 i (Stream.powers 4) PTrace0Q4B0.s10 PTrace0Q4B0.d11 PTrace0Q4B0.t11 PTrace0Q4B0.s11 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.singleCheck 4 i (Stream.powers 4) PTrace0Q4B0.s10 PTrace0Q4B0.d11 PTrace0Q4B0.t11 PTrace0Q4B0.s11 (Bank0J0.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B1
def s0:Vec:=capsFixture 0 1 4 0 0
def s1:Vec:=capsFixture 0 1 4 1 0
def d1:Vec:=capsFixture 0 1 4 1 1
def t1:Vec:=capsFixture 0 1 4 1 2
def s2:Vec:=capsFixture 0 1 4 2 0
def d2:Vec:=capsFixture 0 1 4 2 1
def t2:Vec:=capsFixture 0 1 4 2 2
def s3:Vec:=capsFixture 0 1 4 3 0
def d3:Vec:=capsFixture 0 1 4 3 1
def t3:Vec:=capsFixture 0 1 4 3 2
def s4:Vec:=capsFixture 0 1 4 4 0
def d4:Vec:=capsFixture 0 1 4 4 1
def t4:Vec:=capsFixture 0 1 4 4 2
def s5:Vec:=capsFixture 0 1 4 5 0
def d5:Vec:=capsFixture 0 1 4 5 1
def t5:Vec:=capsFixture 0 1 4 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q4B1.s0 PEnds0J5.ends i
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.startCheck PTrace0Q4B1.s0 PEnds0J5.ends i=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 4 i (Stream.powers 4) PTrace0Q4B1.s0 PTrace0Q4B1.d1 PTrace0Q4B1.t1 PTrace0Q4B1.s1 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.singleCheck 4 i (Stream.powers 4) PTrace0Q4B1.s0 PTrace0Q4B1.d1 PTrace0Q4B1.t1 PTrace0Q4B1.s1 (Bank0J4.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 4 i (Stream.powers 4) PTrace0Q4B1.s1 PTrace0Q4B1.d2 PTrace0Q4B1.t2 PTrace0Q4B1.s2 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.singleCheck 4 i (Stream.powers 4) PTrace0Q4B1.s1 PTrace0Q4B1.d2 PTrace0Q4B1.t2 PTrace0Q4B1.s2 (Bank0J3.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 4 i (Stream.powers 4) PTrace0Q4B1.s2 PTrace0Q4B1.d3 PTrace0Q4B1.t3 PTrace0Q4B1.s3 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.singleCheck 4 i (Stream.powers 4) PTrace0Q4B1.s2 PTrace0Q4B1.d3 PTrace0Q4B1.t3 PTrace0Q4B1.s3 (Bank0J2.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 4 i (Stream.powers 4) PTrace0Q4B1.s3 PTrace0Q4B1.d4 PTrace0Q4B1.t4 PTrace0Q4B1.s4 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.singleCheck 4 i (Stream.powers 4) PTrace0Q4B1.s3 PTrace0Q4B1.d4 PTrace0Q4B1.t4 PTrace0Q4B1.s4 (Bank0J1.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 4 i (Stream.powers 4) PTrace0Q4B1.s4 PTrace0Q4B1.d5 PTrace0Q4B1.t5 PTrace0Q4B1.s5 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.singleCheck 4 i (Stream.powers 4) PTrace0Q4B1.s4 PTrace0Q4B1.d5 PTrace0Q4B1.t5 PTrace0Q4B1.s5 (Bank0J0.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q4B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q4
theorem values:(Stream.cost 8 4 PTrace0Q4B0.s11,Stream.cost 16 4 PTrace0Q4B0.s5,Stream.cost 8 4 PTrace0Q4B1.s5)=(2035297845500888900015363753850,4535106041033108989133818724952192404937833011652,4761904641181402925805701445347565352619808889005):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q4
end
