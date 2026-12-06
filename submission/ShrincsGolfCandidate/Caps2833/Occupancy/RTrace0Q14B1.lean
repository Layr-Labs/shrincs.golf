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
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B1
def s0:Vec:=capsFixture 0 1 14 0 0
def s1:Vec:=capsFixture 0 1 14 1 0
def d1:Vec:=capsFixture 0 1 14 1 1
def t1:Vec:=capsFixture 0 1 14 1 2
def s2:Vec:=capsFixture 0 1 14 2 0
def d2:Vec:=capsFixture 0 1 14 2 1
def t2:Vec:=capsFixture 0 1 14 2 2
def s3:Vec:=capsFixture 0 1 14 3 0
def d3:Vec:=capsFixture 0 1 14 3 1
def t3:Vec:=capsFixture 0 1 14 3 2
def s4:Vec:=capsFixture 0 1 14 4 0
def d4:Vec:=capsFixture 0 1 14 4 1
def t4:Vec:=capsFixture 0 1 14 4 2
def s5:Vec:=capsFixture 0 1 14 5 0
def d5:Vec:=capsFixture 0 1 14 5 1
def t5:Vec:=capsFixture 0 1 14 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q14B1.s0 PEnds0J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.startCheck PTrace0Q14B1.s0 PEnds0J5.ends i=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 14 i (Stream.powers 14) PTrace0Q14B1.s0 PTrace0Q14B1.d1 PTrace0Q14B1.t1 PTrace0Q14B1.s1 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.singleCheck 14 i (Stream.powers 14) PTrace0Q14B1.s0 PTrace0Q14B1.d1 PTrace0Q14B1.t1 PTrace0Q14B1.s1 (Bank0J4.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 14 i (Stream.powers 14) PTrace0Q14B1.s1 PTrace0Q14B1.d2 PTrace0Q14B1.t2 PTrace0Q14B1.s2 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.singleCheck 14 i (Stream.powers 14) PTrace0Q14B1.s1 PTrace0Q14B1.d2 PTrace0Q14B1.t2 PTrace0Q14B1.s2 (Bank0J3.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 14 i (Stream.powers 14) PTrace0Q14B1.s2 PTrace0Q14B1.d3 PTrace0Q14B1.t3 PTrace0Q14B1.s3 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.singleCheck 14 i (Stream.powers 14) PTrace0Q14B1.s2 PTrace0Q14B1.d3 PTrace0Q14B1.t3 PTrace0Q14B1.s3 (Bank0J2.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 14 i (Stream.powers 14) PTrace0Q14B1.s3 PTrace0Q14B1.d4 PTrace0Q14B1.t4 PTrace0Q14B1.s4 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.singleCheck 14 i (Stream.powers 14) PTrace0Q14B1.s3 PTrace0Q14B1.d4 PTrace0Q14B1.t4 PTrace0Q14B1.s4 (Bank0J1.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 14 i (Stream.powers 14) PTrace0Q14B1.s4 PTrace0Q14B1.d5 PTrace0Q14B1.t5 PTrace0Q14B1.s5 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.singleCheck 14 i (Stream.powers 14) PTrace0Q14B1.s4 PTrace0Q14B1.d5 PTrace0Q14B1.t5 PTrace0Q14B1.s5 (Bank0J0.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q14
theorem values:(Stream.cost 8 14 PTrace0Q14B0.s11,Stream.cost 16 14 PTrace0Q14B0.s5,Stream.cost 8 14 PTrace0Q14B1.s5)=(110180181351790027331986329365175676,2277999394463028946972511655044243611248994924257000,2947742335934584576810959992503168681698810239903234):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q14
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B0
def s0:Vec:=capsFixture 0 0 15 0 0
def s1:Vec:=capsFixture 0 0 15 1 0
def d1:Vec:=capsFixture 0 0 15 1 1
def t1:Vec:=capsFixture 0 0 15 1 2
def s2:Vec:=capsFixture 0 0 15 2 0
def d2:Vec:=capsFixture 0 0 15 2 1
def t2:Vec:=capsFixture 0 0 15 2 2
def s3:Vec:=capsFixture 0 0 15 3 0
def d3:Vec:=capsFixture 0 0 15 3 1
def t3:Vec:=capsFixture 0 0 15 3 2
def s4:Vec:=capsFixture 0 0 15 4 0
def d4:Vec:=capsFixture 0 0 15 4 1
def t4:Vec:=capsFixture 0 0 15 4 2
def s5:Vec:=capsFixture 0 0 15 5 0
def d5:Vec:=capsFixture 0 0 15 5 1
def t5:Vec:=capsFixture 0 0 15 5 2
def s6:Vec:=capsFixture 0 0 15 6 0
def d6:Vec:=capsFixture 0 0 15 6 1
def t6:Vec:=capsFixture 0 0 15 6 2
def s7:Vec:=capsFixture 0 0 15 7 0
def d7:Vec:=capsFixture 0 0 15 7 1
def t7:Vec:=capsFixture 0 0 15 7 2
def s8:Vec:=capsFixture 0 0 15 8 0
def d8:Vec:=capsFixture 0 0 15 8 1
def t8:Vec:=capsFixture 0 0 15 8 2
def s9:Vec:=capsFixture 0 0 15 9 0
def d9:Vec:=capsFixture 0 0 15 9 1
def t9:Vec:=capsFixture 0 0 15 9 2
def s10:Vec:=capsFixture 0 0 15 10 0
def d10:Vec:=capsFixture 0 0 15 10 1
def t10:Vec:=capsFixture 0 0 15 10 2
def s11:Vec:=capsFixture 0 0 15 11 0
def d11:Vec:=capsFixture 0 0 15 11 1
def t11:Vec:=capsFixture 0 0 15 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q15B0.s0 PEnds0J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.startCheck PTrace0Q15B0.s0 PEnds0J11.ends i=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 15 i (Stream.powers 15) PTrace0Q15B0.s0 PTrace0Q15B0.d1 PTrace0Q15B0.t1 PTrace0Q15B0.s1 (Bank0J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.singleCheck 15 i (Stream.powers 15) PTrace0Q15B0.s0 PTrace0Q15B0.d1 PTrace0Q15B0.t1 PTrace0Q15B0.s1 (Bank0J10.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 15 i (Stream.powers 15) PTrace0Q15B0.s1 PTrace0Q15B0.d2 PTrace0Q15B0.t2 PTrace0Q15B0.s2 (Bank0J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.singleCheck 15 i (Stream.powers 15) PTrace0Q15B0.s1 PTrace0Q15B0.d2 PTrace0Q15B0.t2 PTrace0Q15B0.s2 (Bank0J9.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 15 i (Stream.powers 15) PTrace0Q15B0.s2 PTrace0Q15B0.d3 PTrace0Q15B0.t3 PTrace0Q15B0.s3 (Bank0J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.singleCheck 15 i (Stream.powers 15) PTrace0Q15B0.s2 PTrace0Q15B0.d3 PTrace0Q15B0.t3 PTrace0Q15B0.s3 (Bank0J8.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 15 i (Stream.powers 15) PTrace0Q15B0.s3 PTrace0Q15B0.d4 PTrace0Q15B0.t4 PTrace0Q15B0.s4 (Bank0J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.singleCheck 15 i (Stream.powers 15) PTrace0Q15B0.s3 PTrace0Q15B0.d4 PTrace0Q15B0.t4 PTrace0Q15B0.s4 (Bank0J7.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 15 i (Stream.powers 15) PTrace0Q15B0.s4 PTrace0Q15B0.d5 PTrace0Q15B0.t5 PTrace0Q15B0.s5 (Bank0J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.singleCheck 15 i (Stream.powers 15) PTrace0Q15B0.s4 PTrace0Q15B0.d5 PTrace0Q15B0.t5 PTrace0Q15B0.s5 (Bank0J6.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 15 i (Stream.powers 15) PTrace0Q15B0.s5 PTrace0Q15B0.d6 PTrace0Q15B0.t6 PTrace0Q15B0.s6 (Bank0J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.singleCheck 15 i (Stream.powers 15) PTrace0Q15B0.s5 PTrace0Q15B0.d6 PTrace0Q15B0.t6 PTrace0Q15B0.s6 (Bank0J5.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 15 i (Stream.powers 15) PTrace0Q15B0.s6 PTrace0Q15B0.d7 PTrace0Q15B0.t7 PTrace0Q15B0.s7 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.singleCheck 15 i (Stream.powers 15) PTrace0Q15B0.s6 PTrace0Q15B0.d7 PTrace0Q15B0.t7 PTrace0Q15B0.s7 (Bank0J4.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 15 i (Stream.powers 15) PTrace0Q15B0.s7 PTrace0Q15B0.d8 PTrace0Q15B0.t8 PTrace0Q15B0.s8 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.singleCheck 15 i (Stream.powers 15) PTrace0Q15B0.s7 PTrace0Q15B0.d8 PTrace0Q15B0.t8 PTrace0Q15B0.s8 (Bank0J3.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 15 i (Stream.powers 15) PTrace0Q15B0.s8 PTrace0Q15B0.d9 PTrace0Q15B0.t9 PTrace0Q15B0.s9 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.singleCheck 15 i (Stream.powers 15) PTrace0Q15B0.s8 PTrace0Q15B0.d9 PTrace0Q15B0.t9 PTrace0Q15B0.s9 (Bank0J2.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 15 i (Stream.powers 15) PTrace0Q15B0.s9 PTrace0Q15B0.d10 PTrace0Q15B0.t10 PTrace0Q15B0.s10 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.singleCheck 15 i (Stream.powers 15) PTrace0Q15B0.s9 PTrace0Q15B0.d10 PTrace0Q15B0.t10 PTrace0Q15B0.s10 (Bank0J1.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 15 i (Stream.powers 15) PTrace0Q15B0.s10 PTrace0Q15B0.d11 PTrace0Q15B0.t11 PTrace0Q15B0.s11 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.singleCheck 15 i (Stream.powers 15) PTrace0Q15B0.s10 PTrace0Q15B0.d11 PTrace0Q15B0.t11 PTrace0Q15B0.s11 (Bank0J0.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B1
def s0:Vec:=capsFixture 0 1 15 0 0
def s1:Vec:=capsFixture 0 1 15 1 0
def d1:Vec:=capsFixture 0 1 15 1 1
def t1:Vec:=capsFixture 0 1 15 1 2
def s2:Vec:=capsFixture 0 1 15 2 0
def d2:Vec:=capsFixture 0 1 15 2 1
def t2:Vec:=capsFixture 0 1 15 2 2
def s3:Vec:=capsFixture 0 1 15 3 0
def d3:Vec:=capsFixture 0 1 15 3 1
def t3:Vec:=capsFixture 0 1 15 3 2
def s4:Vec:=capsFixture 0 1 15 4 0
def d4:Vec:=capsFixture 0 1 15 4 1
def t4:Vec:=capsFixture 0 1 15 4 2
def s5:Vec:=capsFixture 0 1 15 5 0
def d5:Vec:=capsFixture 0 1 15 5 1
def t5:Vec:=capsFixture 0 1 15 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q15B1.s0 PEnds0J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.startCheck PTrace0Q15B1.s0 PEnds0J5.ends i=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 15 i (Stream.powers 15) PTrace0Q15B1.s0 PTrace0Q15B1.d1 PTrace0Q15B1.t1 PTrace0Q15B1.s1 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.singleCheck 15 i (Stream.powers 15) PTrace0Q15B1.s0 PTrace0Q15B1.d1 PTrace0Q15B1.t1 PTrace0Q15B1.s1 (Bank0J4.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 15 i (Stream.powers 15) PTrace0Q15B1.s1 PTrace0Q15B1.d2 PTrace0Q15B1.t2 PTrace0Q15B1.s2 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.singleCheck 15 i (Stream.powers 15) PTrace0Q15B1.s1 PTrace0Q15B1.d2 PTrace0Q15B1.t2 PTrace0Q15B1.s2 (Bank0J3.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 15 i (Stream.powers 15) PTrace0Q15B1.s2 PTrace0Q15B1.d3 PTrace0Q15B1.t3 PTrace0Q15B1.s3 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.singleCheck 15 i (Stream.powers 15) PTrace0Q15B1.s2 PTrace0Q15B1.d3 PTrace0Q15B1.t3 PTrace0Q15B1.s3 (Bank0J2.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 15 i (Stream.powers 15) PTrace0Q15B1.s3 PTrace0Q15B1.d4 PTrace0Q15B1.t4 PTrace0Q15B1.s4 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.singleCheck 15 i (Stream.powers 15) PTrace0Q15B1.s3 PTrace0Q15B1.d4 PTrace0Q15B1.t4 PTrace0Q15B1.s4 (Bank0J1.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 15 i (Stream.powers 15) PTrace0Q15B1.s4 PTrace0Q15B1.d5 PTrace0Q15B1.t5 PTrace0Q15B1.s5 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.singleCheck 15 i (Stream.powers 15) PTrace0Q15B1.s4 PTrace0Q15B1.d5 PTrace0Q15B1.t5 PTrace0Q15B1.s5 (Bank0J0.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q15B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q15
theorem values:(Stream.cost 8 15 PTrace0Q15B0.s11,Stream.cost 16 15 PTrace0Q15B0.s5,Stream.cost 8 15 PTrace0Q15B1.s5)=(228752188475436094469634358301234286,3398781157892337757432499438870850254955690501860237,4429844550148278758126541093614140556312120464566487):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q15
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B0
def s0:Vec:=capsFixture 0 0 16 0 0
def s1:Vec:=capsFixture 0 0 16 1 0
def d1:Vec:=capsFixture 0 0 16 1 1
def t1:Vec:=capsFixture 0 0 16 1 2
def s2:Vec:=capsFixture 0 0 16 2 0
def d2:Vec:=capsFixture 0 0 16 2 1
def t2:Vec:=capsFixture 0 0 16 2 2
def s3:Vec:=capsFixture 0 0 16 3 0
def d3:Vec:=capsFixture 0 0 16 3 1
def t3:Vec:=capsFixture 0 0 16 3 2
def s4:Vec:=capsFixture 0 0 16 4 0
def d4:Vec:=capsFixture 0 0 16 4 1
def t4:Vec:=capsFixture 0 0 16 4 2
def s5:Vec:=capsFixture 0 0 16 5 0
def d5:Vec:=capsFixture 0 0 16 5 1
def t5:Vec:=capsFixture 0 0 16 5 2
def s6:Vec:=capsFixture 0 0 16 6 0
def d6:Vec:=capsFixture 0 0 16 6 1
def t6:Vec:=capsFixture 0 0 16 6 2
def s7:Vec:=capsFixture 0 0 16 7 0
def d7:Vec:=capsFixture 0 0 16 7 1
def t7:Vec:=capsFixture 0 0 16 7 2
def s8:Vec:=capsFixture 0 0 16 8 0
def d8:Vec:=capsFixture 0 0 16 8 1
def t8:Vec:=capsFixture 0 0 16 8 2
def s9:Vec:=capsFixture 0 0 16 9 0
def d9:Vec:=capsFixture 0 0 16 9 1
def t9:Vec:=capsFixture 0 0 16 9 2
def s10:Vec:=capsFixture 0 0 16 10 0
def d10:Vec:=capsFixture 0 0 16 10 1
def t10:Vec:=capsFixture 0 0 16 10 2
def s11:Vec:=capsFixture 0 0 16 11 0
def d11:Vec:=capsFixture 0 0 16 11 1
def t11:Vec:=capsFixture 0 0 16 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q16B0.s0 PEnds0J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.startCheck PTrace0Q16B0.s0 PEnds0J11.ends i=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 16 i (Stream.powers 16) PTrace0Q16B0.s0 PTrace0Q16B0.d1 PTrace0Q16B0.t1 PTrace0Q16B0.s1 (Bank0J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.singleCheck 16 i (Stream.powers 16) PTrace0Q16B0.s0 PTrace0Q16B0.d1 PTrace0Q16B0.t1 PTrace0Q16B0.s1 (Bank0J10.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 16 i (Stream.powers 16) PTrace0Q16B0.s1 PTrace0Q16B0.d2 PTrace0Q16B0.t2 PTrace0Q16B0.s2 (Bank0J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.singleCheck 16 i (Stream.powers 16) PTrace0Q16B0.s1 PTrace0Q16B0.d2 PTrace0Q16B0.t2 PTrace0Q16B0.s2 (Bank0J9.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 16 i (Stream.powers 16) PTrace0Q16B0.s2 PTrace0Q16B0.d3 PTrace0Q16B0.t3 PTrace0Q16B0.s3 (Bank0J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.singleCheck 16 i (Stream.powers 16) PTrace0Q16B0.s2 PTrace0Q16B0.d3 PTrace0Q16B0.t3 PTrace0Q16B0.s3 (Bank0J8.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 16 i (Stream.powers 16) PTrace0Q16B0.s3 PTrace0Q16B0.d4 PTrace0Q16B0.t4 PTrace0Q16B0.s4 (Bank0J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.singleCheck 16 i (Stream.powers 16) PTrace0Q16B0.s3 PTrace0Q16B0.d4 PTrace0Q16B0.t4 PTrace0Q16B0.s4 (Bank0J7.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 16 i (Stream.powers 16) PTrace0Q16B0.s4 PTrace0Q16B0.d5 PTrace0Q16B0.t5 PTrace0Q16B0.s5 (Bank0J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.singleCheck 16 i (Stream.powers 16) PTrace0Q16B0.s4 PTrace0Q16B0.d5 PTrace0Q16B0.t5 PTrace0Q16B0.s5 (Bank0J6.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 16 i (Stream.powers 16) PTrace0Q16B0.s5 PTrace0Q16B0.d6 PTrace0Q16B0.t6 PTrace0Q16B0.s6 (Bank0J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.singleCheck 16 i (Stream.powers 16) PTrace0Q16B0.s5 PTrace0Q16B0.d6 PTrace0Q16B0.t6 PTrace0Q16B0.s6 (Bank0J5.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 16 i (Stream.powers 16) PTrace0Q16B0.s6 PTrace0Q16B0.d7 PTrace0Q16B0.t7 PTrace0Q16B0.s7 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.singleCheck 16 i (Stream.powers 16) PTrace0Q16B0.s6 PTrace0Q16B0.d7 PTrace0Q16B0.t7 PTrace0Q16B0.s7 (Bank0J4.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 16 i (Stream.powers 16) PTrace0Q16B0.s7 PTrace0Q16B0.d8 PTrace0Q16B0.t8 PTrace0Q16B0.s8 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.singleCheck 16 i (Stream.powers 16) PTrace0Q16B0.s7 PTrace0Q16B0.d8 PTrace0Q16B0.t8 PTrace0Q16B0.s8 (Bank0J3.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 16 i (Stream.powers 16) PTrace0Q16B0.s8 PTrace0Q16B0.d9 PTrace0Q16B0.t9 PTrace0Q16B0.s9 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.singleCheck 16 i (Stream.powers 16) PTrace0Q16B0.s8 PTrace0Q16B0.d9 PTrace0Q16B0.t9 PTrace0Q16B0.s9 (Bank0J2.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 16 i (Stream.powers 16) PTrace0Q16B0.s9 PTrace0Q16B0.d10 PTrace0Q16B0.t10 PTrace0Q16B0.s10 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.singleCheck 16 i (Stream.powers 16) PTrace0Q16B0.s9 PTrace0Q16B0.d10 PTrace0Q16B0.t10 PTrace0Q16B0.s10 (Bank0J1.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 16 i (Stream.powers 16) PTrace0Q16B0.s10 PTrace0Q16B0.d11 PTrace0Q16B0.t11 PTrace0Q16B0.s11 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.singleCheck 16 i (Stream.powers 16) PTrace0Q16B0.s10 PTrace0Q16B0.d11 PTrace0Q16B0.t11 PTrace0Q16B0.s11 (Bank0J0.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B1
def s0:Vec:=capsFixture 0 1 16 0 0
def s1:Vec:=capsFixture 0 1 16 1 0
def d1:Vec:=capsFixture 0 1 16 1 1
def t1:Vec:=capsFixture 0 1 16 1 2
def s2:Vec:=capsFixture 0 1 16 2 0
def d2:Vec:=capsFixture 0 1 16 2 1
def t2:Vec:=capsFixture 0 1 16 2 2
def s3:Vec:=capsFixture 0 1 16 3 0
def d3:Vec:=capsFixture 0 1 16 3 1
def t3:Vec:=capsFixture 0 1 16 3 2
def s4:Vec:=capsFixture 0 1 16 4 0
def d4:Vec:=capsFixture 0 1 16 4 1
def t4:Vec:=capsFixture 0 1 16 4 2
def s5:Vec:=capsFixture 0 1 16 5 0
def d5:Vec:=capsFixture 0 1 16 5 1
def t5:Vec:=capsFixture 0 1 16 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q16B1.s0 PEnds0J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.startCheck PTrace0Q16B1.s0 PEnds0J5.ends i=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 16 i (Stream.powers 16) PTrace0Q16B1.s0 PTrace0Q16B1.d1 PTrace0Q16B1.t1 PTrace0Q16B1.s1 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.singleCheck 16 i (Stream.powers 16) PTrace0Q16B1.s0 PTrace0Q16B1.d1 PTrace0Q16B1.t1 PTrace0Q16B1.s1 (Bank0J4.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 16 i (Stream.powers 16) PTrace0Q16B1.s1 PTrace0Q16B1.d2 PTrace0Q16B1.t2 PTrace0Q16B1.s2 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.singleCheck 16 i (Stream.powers 16) PTrace0Q16B1.s1 PTrace0Q16B1.d2 PTrace0Q16B1.t2 PTrace0Q16B1.s2 (Bank0J3.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 16 i (Stream.powers 16) PTrace0Q16B1.s2 PTrace0Q16B1.d3 PTrace0Q16B1.t3 PTrace0Q16B1.s3 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.singleCheck 16 i (Stream.powers 16) PTrace0Q16B1.s2 PTrace0Q16B1.d3 PTrace0Q16B1.t3 PTrace0Q16B1.s3 (Bank0J2.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 16 i (Stream.powers 16) PTrace0Q16B1.s3 PTrace0Q16B1.d4 PTrace0Q16B1.t4 PTrace0Q16B1.s4 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.singleCheck 16 i (Stream.powers 16) PTrace0Q16B1.s3 PTrace0Q16B1.d4 PTrace0Q16B1.t4 PTrace0Q16B1.s4 (Bank0J1.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 16 i (Stream.powers 16) PTrace0Q16B1.s4 PTrace0Q16B1.d5 PTrace0Q16B1.t5 PTrace0Q16B1.s5 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.singleCheck 16 i (Stream.powers 16) PTrace0Q16B1.s4 PTrace0Q16B1.d5 PTrace0Q16B1.t5 PTrace0Q16B1.s5 (Bank0J0.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q16B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q16
theorem values:(Stream.cost 8 16 PTrace0Q16B0.s11,Stream.cost 16 16 PTrace0Q16B0.s5,Stream.cost 8 16 PTrace0Q16B1.s5)=(459356824763199541784996857556289856,4972746017864489613123965436104530967051296005242837,6520348411939509337226439327432429567792750966232806):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q16
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B0
def s0:Vec:=capsFixture 0 0 17 0 0
def s1:Vec:=capsFixture 0 0 17 1 0
def d1:Vec:=capsFixture 0 0 17 1 1
def t1:Vec:=capsFixture 0 0 17 1 2
def s2:Vec:=capsFixture 0 0 17 2 0
def d2:Vec:=capsFixture 0 0 17 2 1
def t2:Vec:=capsFixture 0 0 17 2 2
def s3:Vec:=capsFixture 0 0 17 3 0
def d3:Vec:=capsFixture 0 0 17 3 1
def t3:Vec:=capsFixture 0 0 17 3 2
def s4:Vec:=capsFixture 0 0 17 4 0
def d4:Vec:=capsFixture 0 0 17 4 1
def t4:Vec:=capsFixture 0 0 17 4 2
def s5:Vec:=capsFixture 0 0 17 5 0
def d5:Vec:=capsFixture 0 0 17 5 1
def t5:Vec:=capsFixture 0 0 17 5 2
def s6:Vec:=capsFixture 0 0 17 6 0
def d6:Vec:=capsFixture 0 0 17 6 1
def t6:Vec:=capsFixture 0 0 17 6 2
def s7:Vec:=capsFixture 0 0 17 7 0
def d7:Vec:=capsFixture 0 0 17 7 1
def t7:Vec:=capsFixture 0 0 17 7 2
def s8:Vec:=capsFixture 0 0 17 8 0
def d8:Vec:=capsFixture 0 0 17 8 1
def t8:Vec:=capsFixture 0 0 17 8 2
def s9:Vec:=capsFixture 0 0 17 9 0
def d9:Vec:=capsFixture 0 0 17 9 1
def t9:Vec:=capsFixture 0 0 17 9 2
def s10:Vec:=capsFixture 0 0 17 10 0
def d10:Vec:=capsFixture 0 0 17 10 1
def t10:Vec:=capsFixture 0 0 17 10 2
def s11:Vec:=capsFixture 0 0 17 11 0
def d11:Vec:=capsFixture 0 0 17 11 1
def t11:Vec:=capsFixture 0 0 17 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q17B0.s0 PEnds0J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.startCheck PTrace0Q17B0.s0 PEnds0J11.ends i=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 17 i (Stream.powers 17) PTrace0Q17B0.s0 PTrace0Q17B0.d1 PTrace0Q17B0.t1 PTrace0Q17B0.s1 (Bank0J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.singleCheck 17 i (Stream.powers 17) PTrace0Q17B0.s0 PTrace0Q17B0.d1 PTrace0Q17B0.t1 PTrace0Q17B0.s1 (Bank0J10.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 17 i (Stream.powers 17) PTrace0Q17B0.s1 PTrace0Q17B0.d2 PTrace0Q17B0.t2 PTrace0Q17B0.s2 (Bank0J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.singleCheck 17 i (Stream.powers 17) PTrace0Q17B0.s1 PTrace0Q17B0.d2 PTrace0Q17B0.t2 PTrace0Q17B0.s2 (Bank0J9.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 17 i (Stream.powers 17) PTrace0Q17B0.s2 PTrace0Q17B0.d3 PTrace0Q17B0.t3 PTrace0Q17B0.s3 (Bank0J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.singleCheck 17 i (Stream.powers 17) PTrace0Q17B0.s2 PTrace0Q17B0.d3 PTrace0Q17B0.t3 PTrace0Q17B0.s3 (Bank0J8.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 17 i (Stream.powers 17) PTrace0Q17B0.s3 PTrace0Q17B0.d4 PTrace0Q17B0.t4 PTrace0Q17B0.s4 (Bank0J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.singleCheck 17 i (Stream.powers 17) PTrace0Q17B0.s3 PTrace0Q17B0.d4 PTrace0Q17B0.t4 PTrace0Q17B0.s4 (Bank0J7.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 17 i (Stream.powers 17) PTrace0Q17B0.s4 PTrace0Q17B0.d5 PTrace0Q17B0.t5 PTrace0Q17B0.s5 (Bank0J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.singleCheck 17 i (Stream.powers 17) PTrace0Q17B0.s4 PTrace0Q17B0.d5 PTrace0Q17B0.t5 PTrace0Q17B0.s5 (Bank0J6.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 17 i (Stream.powers 17) PTrace0Q17B0.s5 PTrace0Q17B0.d6 PTrace0Q17B0.t6 PTrace0Q17B0.s6 (Bank0J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.singleCheck 17 i (Stream.powers 17) PTrace0Q17B0.s5 PTrace0Q17B0.d6 PTrace0Q17B0.t6 PTrace0Q17B0.s6 (Bank0J5.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 17 i (Stream.powers 17) PTrace0Q17B0.s6 PTrace0Q17B0.d7 PTrace0Q17B0.t7 PTrace0Q17B0.s7 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.singleCheck 17 i (Stream.powers 17) PTrace0Q17B0.s6 PTrace0Q17B0.d7 PTrace0Q17B0.t7 PTrace0Q17B0.s7 (Bank0J4.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 17 i (Stream.powers 17) PTrace0Q17B0.s7 PTrace0Q17B0.d8 PTrace0Q17B0.t8 PTrace0Q17B0.s8 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.singleCheck 17 i (Stream.powers 17) PTrace0Q17B0.s7 PTrace0Q17B0.d8 PTrace0Q17B0.t8 PTrace0Q17B0.s8 (Bank0J3.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 17 i (Stream.powers 17) PTrace0Q17B0.s8 PTrace0Q17B0.d9 PTrace0Q17B0.t9 PTrace0Q17B0.s9 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.singleCheck 17 i (Stream.powers 17) PTrace0Q17B0.s8 PTrace0Q17B0.d9 PTrace0Q17B0.t9 PTrace0Q17B0.s9 (Bank0J2.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 17 i (Stream.powers 17) PTrace0Q17B0.s9 PTrace0Q17B0.d10 PTrace0Q17B0.t10 PTrace0Q17B0.s10 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.singleCheck 17 i (Stream.powers 17) PTrace0Q17B0.s9 PTrace0Q17B0.d10 PTrace0Q17B0.t10 PTrace0Q17B0.s10 (Bank0J1.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 17 i (Stream.powers 17) PTrace0Q17B0.s10 PTrace0Q17B0.d11 PTrace0Q17B0.t11 PTrace0Q17B0.s11 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.singleCheck 17 i (Stream.powers 17) PTrace0Q17B0.s10 PTrace0Q17B0.d11 PTrace0Q17B0.t11 PTrace0Q17B0.s11 (Bank0J0.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B1
def s0:Vec:=capsFixture 0 1 17 0 0
def s1:Vec:=capsFixture 0 1 17 1 0
def d1:Vec:=capsFixture 0 1 17 1 1
def t1:Vec:=capsFixture 0 1 17 1 2
def s2:Vec:=capsFixture 0 1 17 2 0
def d2:Vec:=capsFixture 0 1 17 2 1
def t2:Vec:=capsFixture 0 1 17 2 2
def s3:Vec:=capsFixture 0 1 17 3 0
def d3:Vec:=capsFixture 0 1 17 3 1
def t3:Vec:=capsFixture 0 1 17 3 2
def s4:Vec:=capsFixture 0 1 17 4 0
def d4:Vec:=capsFixture 0 1 17 4 1
def t4:Vec:=capsFixture 0 1 17 4 2
def s5:Vec:=capsFixture 0 1 17 5 0
def d5:Vec:=capsFixture 0 1 17 5 1
def t5:Vec:=capsFixture 0 1 17 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q17B1.s0 PEnds0J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.startCheck PTrace0Q17B1.s0 PEnds0J5.ends i=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 17 i (Stream.powers 17) PTrace0Q17B1.s0 PTrace0Q17B1.d1 PTrace0Q17B1.t1 PTrace0Q17B1.s1 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.singleCheck 17 i (Stream.powers 17) PTrace0Q17B1.s0 PTrace0Q17B1.d1 PTrace0Q17B1.t1 PTrace0Q17B1.s1 (Bank0J4.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 17 i (Stream.powers 17) PTrace0Q17B1.s1 PTrace0Q17B1.d2 PTrace0Q17B1.t2 PTrace0Q17B1.s2 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.singleCheck 17 i (Stream.powers 17) PTrace0Q17B1.s1 PTrace0Q17B1.d2 PTrace0Q17B1.t2 PTrace0Q17B1.s2 (Bank0J3.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 17 i (Stream.powers 17) PTrace0Q17B1.s2 PTrace0Q17B1.d3 PTrace0Q17B1.t3 PTrace0Q17B1.s3 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.singleCheck 17 i (Stream.powers 17) PTrace0Q17B1.s2 PTrace0Q17B1.d3 PTrace0Q17B1.t3 PTrace0Q17B1.s3 (Bank0J2.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 17 i (Stream.powers 17) PTrace0Q17B1.s3 PTrace0Q17B1.d4 PTrace0Q17B1.t4 PTrace0Q17B1.s4 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.singleCheck 17 i (Stream.powers 17) PTrace0Q17B1.s3 PTrace0Q17B1.d4 PTrace0Q17B1.t4 PTrace0Q17B1.s4 (Bank0J1.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 17 i (Stream.powers 17) PTrace0Q17B1.s4 PTrace0Q17B1.d5 PTrace0Q17B1.t5 PTrace0Q17B1.s5 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.singleCheck 17 i (Stream.powers 17) PTrace0Q17B1.s4 PTrace0Q17B1.d5 PTrace0Q17B1.t5 PTrace0Q17B1.s5 (Bank0J0.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q17B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q17
theorem values:(Stream.cost 8 17 PTrace0Q17B0.s11,Stream.cost 16 17 PTrace0Q17B0.s5,Stream.cost 8 17 PTrace0Q17B1.s5)=(895225880462363907357439366438553581,7149507892366822245849694654804542128187654559832185,9421192469714120727344026693059404606127029459750999):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q17
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B0
def s0:Vec:=capsFixture 0 0 18 0 0
def s1:Vec:=capsFixture 0 0 18 1 0
def d1:Vec:=capsFixture 0 0 18 1 1
def t1:Vec:=capsFixture 0 0 18 1 2
def s2:Vec:=capsFixture 0 0 18 2 0
def d2:Vec:=capsFixture 0 0 18 2 1
def t2:Vec:=capsFixture 0 0 18 2 2
def s3:Vec:=capsFixture 0 0 18 3 0
def d3:Vec:=capsFixture 0 0 18 3 1
def t3:Vec:=capsFixture 0 0 18 3 2
def s4:Vec:=capsFixture 0 0 18 4 0
def d4:Vec:=capsFixture 0 0 18 4 1
def t4:Vec:=capsFixture 0 0 18 4 2
def s5:Vec:=capsFixture 0 0 18 5 0
def d5:Vec:=capsFixture 0 0 18 5 1
def t5:Vec:=capsFixture 0 0 18 5 2
def s6:Vec:=capsFixture 0 0 18 6 0
def d6:Vec:=capsFixture 0 0 18 6 1
def t6:Vec:=capsFixture 0 0 18 6 2
def s7:Vec:=capsFixture 0 0 18 7 0
def d7:Vec:=capsFixture 0 0 18 7 1
def t7:Vec:=capsFixture 0 0 18 7 2
def s8:Vec:=capsFixture 0 0 18 8 0
def d8:Vec:=capsFixture 0 0 18 8 1
def t8:Vec:=capsFixture 0 0 18 8 2
def s9:Vec:=capsFixture 0 0 18 9 0
def d9:Vec:=capsFixture 0 0 18 9 1
def t9:Vec:=capsFixture 0 0 18 9 2
def s10:Vec:=capsFixture 0 0 18 10 0
def d10:Vec:=capsFixture 0 0 18 10 1
def t10:Vec:=capsFixture 0 0 18 10 2
def s11:Vec:=capsFixture 0 0 18 11 0
def d11:Vec:=capsFixture 0 0 18 11 1
def t11:Vec:=capsFixture 0 0 18 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q18B0.s0 PEnds0J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.startCheck PTrace0Q18B0.s0 PEnds0J11.ends i=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 18 i (Stream.powers 18) PTrace0Q18B0.s0 PTrace0Q18B0.d1 PTrace0Q18B0.t1 PTrace0Q18B0.s1 (Bank0J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.singleCheck 18 i (Stream.powers 18) PTrace0Q18B0.s0 PTrace0Q18B0.d1 PTrace0Q18B0.t1 PTrace0Q18B0.s1 (Bank0J10.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 18 i (Stream.powers 18) PTrace0Q18B0.s1 PTrace0Q18B0.d2 PTrace0Q18B0.t2 PTrace0Q18B0.s2 (Bank0J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.singleCheck 18 i (Stream.powers 18) PTrace0Q18B0.s1 PTrace0Q18B0.d2 PTrace0Q18B0.t2 PTrace0Q18B0.s2 (Bank0J9.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 18 i (Stream.powers 18) PTrace0Q18B0.s2 PTrace0Q18B0.d3 PTrace0Q18B0.t3 PTrace0Q18B0.s3 (Bank0J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.singleCheck 18 i (Stream.powers 18) PTrace0Q18B0.s2 PTrace0Q18B0.d3 PTrace0Q18B0.t3 PTrace0Q18B0.s3 (Bank0J8.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 18 i (Stream.powers 18) PTrace0Q18B0.s3 PTrace0Q18B0.d4 PTrace0Q18B0.t4 PTrace0Q18B0.s4 (Bank0J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.singleCheck 18 i (Stream.powers 18) PTrace0Q18B0.s3 PTrace0Q18B0.d4 PTrace0Q18B0.t4 PTrace0Q18B0.s4 (Bank0J7.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 18 i (Stream.powers 18) PTrace0Q18B0.s4 PTrace0Q18B0.d5 PTrace0Q18B0.t5 PTrace0Q18B0.s5 (Bank0J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.singleCheck 18 i (Stream.powers 18) PTrace0Q18B0.s4 PTrace0Q18B0.d5 PTrace0Q18B0.t5 PTrace0Q18B0.s5 (Bank0J6.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 18 i (Stream.powers 18) PTrace0Q18B0.s5 PTrace0Q18B0.d6 PTrace0Q18B0.t6 PTrace0Q18B0.s6 (Bank0J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.singleCheck 18 i (Stream.powers 18) PTrace0Q18B0.s5 PTrace0Q18B0.d6 PTrace0Q18B0.t6 PTrace0Q18B0.s6 (Bank0J5.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 18 i (Stream.powers 18) PTrace0Q18B0.s6 PTrace0Q18B0.d7 PTrace0Q18B0.t7 PTrace0Q18B0.s7 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.singleCheck 18 i (Stream.powers 18) PTrace0Q18B0.s6 PTrace0Q18B0.d7 PTrace0Q18B0.t7 PTrace0Q18B0.s7 (Bank0J4.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 18 i (Stream.powers 18) PTrace0Q18B0.s7 PTrace0Q18B0.d8 PTrace0Q18B0.t8 PTrace0Q18B0.s8 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.singleCheck 18 i (Stream.powers 18) PTrace0Q18B0.s7 PTrace0Q18B0.d8 PTrace0Q18B0.t8 PTrace0Q18B0.s8 (Bank0J3.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 18 i (Stream.powers 18) PTrace0Q18B0.s8 PTrace0Q18B0.d9 PTrace0Q18B0.t9 PTrace0Q18B0.s9 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.singleCheck 18 i (Stream.powers 18) PTrace0Q18B0.s8 PTrace0Q18B0.d9 PTrace0Q18B0.t9 PTrace0Q18B0.s9 (Bank0J2.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 18 i (Stream.powers 18) PTrace0Q18B0.s9 PTrace0Q18B0.d10 PTrace0Q18B0.t10 PTrace0Q18B0.s10 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.singleCheck 18 i (Stream.powers 18) PTrace0Q18B0.s9 PTrace0Q18B0.d10 PTrace0Q18B0.t10 PTrace0Q18B0.s10 (Bank0J1.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 18 i (Stream.powers 18) PTrace0Q18B0.s10 PTrace0Q18B0.d11 PTrace0Q18B0.t11 PTrace0Q18B0.s11 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.singleCheck 18 i (Stream.powers 18) PTrace0Q18B0.s10 PTrace0Q18B0.d11 PTrace0Q18B0.t11 PTrace0Q18B0.s11 (Bank0J0.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B1
def s0:Vec:=capsFixture 0 1 18 0 0
def s1:Vec:=capsFixture 0 1 18 1 0
def d1:Vec:=capsFixture 0 1 18 1 1
def t1:Vec:=capsFixture 0 1 18 1 2
def s2:Vec:=capsFixture 0 1 18 2 0
def d2:Vec:=capsFixture 0 1 18 2 1
def t2:Vec:=capsFixture 0 1 18 2 2
def s3:Vec:=capsFixture 0 1 18 3 0
def d3:Vec:=capsFixture 0 1 18 3 1
def t3:Vec:=capsFixture 0 1 18 3 2
def s4:Vec:=capsFixture 0 1 18 4 0
def d4:Vec:=capsFixture 0 1 18 4 1
def t4:Vec:=capsFixture 0 1 18 4 2
def s5:Vec:=capsFixture 0 1 18 5 0
def d5:Vec:=capsFixture 0 1 18 5 1
def t5:Vec:=capsFixture 0 1 18 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q18B1.s0 PEnds0J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.startCheck PTrace0Q18B1.s0 PEnds0J5.ends i=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 18 i (Stream.powers 18) PTrace0Q18B1.s0 PTrace0Q18B1.d1 PTrace0Q18B1.t1 PTrace0Q18B1.s1 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.singleCheck 18 i (Stream.powers 18) PTrace0Q18B1.s0 PTrace0Q18B1.d1 PTrace0Q18B1.t1 PTrace0Q18B1.s1 (Bank0J4.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 18 i (Stream.powers 18) PTrace0Q18B1.s1 PTrace0Q18B1.d2 PTrace0Q18B1.t2 PTrace0Q18B1.s2 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.singleCheck 18 i (Stream.powers 18) PTrace0Q18B1.s1 PTrace0Q18B1.d2 PTrace0Q18B1.t2 PTrace0Q18B1.s2 (Bank0J3.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 18 i (Stream.powers 18) PTrace0Q18B1.s2 PTrace0Q18B1.d3 PTrace0Q18B1.t3 PTrace0Q18B1.s3 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.singleCheck 18 i (Stream.powers 18) PTrace0Q18B1.s2 PTrace0Q18B1.d3 PTrace0Q18B1.t3 PTrace0Q18B1.s3 (Bank0J2.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 18 i (Stream.powers 18) PTrace0Q18B1.s3 PTrace0Q18B1.d4 PTrace0Q18B1.t4 PTrace0Q18B1.s4 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.singleCheck 18 i (Stream.powers 18) PTrace0Q18B1.s3 PTrace0Q18B1.d4 PTrace0Q18B1.t4 PTrace0Q18B1.s4 (Bank0J1.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 18 i (Stream.powers 18) PTrace0Q18B1.s4 PTrace0Q18B1.d5 PTrace0Q18B1.t5 PTrace0Q18B1.s5 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.singleCheck 18 i (Stream.powers 18) PTrace0Q18B1.s4 PTrace0Q18B1.d5 PTrace0Q18B1.t5 PTrace0Q18B1.s5 (Bank0J0.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q18B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q18
theorem values:(Stream.cost 8 18 PTrace0Q18B0.s11,Stream.cost 16 18 PTrace0Q18B0.s5,Stream.cost 8 18 PTrace0Q18B1.s5)=(1698094373471868640490543985058581730,10118649942280580638420205988421742606715412620476183,13387816171141585366885249667248087214567789498280664):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q18
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B0
def s0:Vec:=capsFixture 0 0 19 0 0
def s1:Vec:=capsFixture 0 0 19 1 0
def d1:Vec:=capsFixture 0 0 19 1 1
def t1:Vec:=capsFixture 0 0 19 1 2
def s2:Vec:=capsFixture 0 0 19 2 0
def d2:Vec:=capsFixture 0 0 19 2 1
def t2:Vec:=capsFixture 0 0 19 2 2
def s3:Vec:=capsFixture 0 0 19 3 0
def d3:Vec:=capsFixture 0 0 19 3 1
def t3:Vec:=capsFixture 0 0 19 3 2
def s4:Vec:=capsFixture 0 0 19 4 0
def d4:Vec:=capsFixture 0 0 19 4 1
def t4:Vec:=capsFixture 0 0 19 4 2
def s5:Vec:=capsFixture 0 0 19 5 0
def d5:Vec:=capsFixture 0 0 19 5 1
def t5:Vec:=capsFixture 0 0 19 5 2
def s6:Vec:=capsFixture 0 0 19 6 0
def d6:Vec:=capsFixture 0 0 19 6 1
def t6:Vec:=capsFixture 0 0 19 6 2
def s7:Vec:=capsFixture 0 0 19 7 0
def d7:Vec:=capsFixture 0 0 19 7 1
def t7:Vec:=capsFixture 0 0 19 7 2
def s8:Vec:=capsFixture 0 0 19 8 0
def d8:Vec:=capsFixture 0 0 19 8 1
def t8:Vec:=capsFixture 0 0 19 8 2
def s9:Vec:=capsFixture 0 0 19 9 0
def d9:Vec:=capsFixture 0 0 19 9 1
def t9:Vec:=capsFixture 0 0 19 9 2
def s10:Vec:=capsFixture 0 0 19 10 0
def d10:Vec:=capsFixture 0 0 19 10 1
def t10:Vec:=capsFixture 0 0 19 10 2
def s11:Vec:=capsFixture 0 0 19 11 0
def d11:Vec:=capsFixture 0 0 19 11 1
def t11:Vec:=capsFixture 0 0 19 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q19B0.s0 PEnds0J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.startCheck PTrace0Q19B0.s0 PEnds0J11.ends i=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 19 i (Stream.powers 19) PTrace0Q19B0.s0 PTrace0Q19B0.d1 PTrace0Q19B0.t1 PTrace0Q19B0.s1 (Bank0J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.singleCheck 19 i (Stream.powers 19) PTrace0Q19B0.s0 PTrace0Q19B0.d1 PTrace0Q19B0.t1 PTrace0Q19B0.s1 (Bank0J10.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 19 i (Stream.powers 19) PTrace0Q19B0.s1 PTrace0Q19B0.d2 PTrace0Q19B0.t2 PTrace0Q19B0.s2 (Bank0J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.singleCheck 19 i (Stream.powers 19) PTrace0Q19B0.s1 PTrace0Q19B0.d2 PTrace0Q19B0.t2 PTrace0Q19B0.s2 (Bank0J9.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 19 i (Stream.powers 19) PTrace0Q19B0.s2 PTrace0Q19B0.d3 PTrace0Q19B0.t3 PTrace0Q19B0.s3 (Bank0J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.singleCheck 19 i (Stream.powers 19) PTrace0Q19B0.s2 PTrace0Q19B0.d3 PTrace0Q19B0.t3 PTrace0Q19B0.s3 (Bank0J8.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 19 i (Stream.powers 19) PTrace0Q19B0.s3 PTrace0Q19B0.d4 PTrace0Q19B0.t4 PTrace0Q19B0.s4 (Bank0J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.singleCheck 19 i (Stream.powers 19) PTrace0Q19B0.s3 PTrace0Q19B0.d4 PTrace0Q19B0.t4 PTrace0Q19B0.s4 (Bank0J7.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 19 i (Stream.powers 19) PTrace0Q19B0.s4 PTrace0Q19B0.d5 PTrace0Q19B0.t5 PTrace0Q19B0.s5 (Bank0J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.singleCheck 19 i (Stream.powers 19) PTrace0Q19B0.s4 PTrace0Q19B0.d5 PTrace0Q19B0.t5 PTrace0Q19B0.s5 (Bank0J6.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 19 i (Stream.powers 19) PTrace0Q19B0.s5 PTrace0Q19B0.d6 PTrace0Q19B0.t6 PTrace0Q19B0.s6 (Bank0J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.singleCheck 19 i (Stream.powers 19) PTrace0Q19B0.s5 PTrace0Q19B0.d6 PTrace0Q19B0.t6 PTrace0Q19B0.s6 (Bank0J5.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 19 i (Stream.powers 19) PTrace0Q19B0.s6 PTrace0Q19B0.d7 PTrace0Q19B0.t7 PTrace0Q19B0.s7 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.singleCheck 19 i (Stream.powers 19) PTrace0Q19B0.s6 PTrace0Q19B0.d7 PTrace0Q19B0.t7 PTrace0Q19B0.s7 (Bank0J4.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 19 i (Stream.powers 19) PTrace0Q19B0.s7 PTrace0Q19B0.d8 PTrace0Q19B0.t8 PTrace0Q19B0.s8 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.singleCheck 19 i (Stream.powers 19) PTrace0Q19B0.s7 PTrace0Q19B0.d8 PTrace0Q19B0.t8 PTrace0Q19B0.s8 (Bank0J3.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 19 i (Stream.powers 19) PTrace0Q19B0.s8 PTrace0Q19B0.d9 PTrace0Q19B0.t9 PTrace0Q19B0.s9 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.singleCheck 19 i (Stream.powers 19) PTrace0Q19B0.s8 PTrace0Q19B0.d9 PTrace0Q19B0.t9 PTrace0Q19B0.s9 (Bank0J2.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 19 i (Stream.powers 19) PTrace0Q19B0.s9 PTrace0Q19B0.d10 PTrace0Q19B0.t10 PTrace0Q19B0.s10 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.singleCheck 19 i (Stream.powers 19) PTrace0Q19B0.s9 PTrace0Q19B0.d10 PTrace0Q19B0.t10 PTrace0Q19B0.s10 (Bank0J1.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 19 i (Stream.powers 19) PTrace0Q19B0.s10 PTrace0Q19B0.d11 PTrace0Q19B0.t11 PTrace0Q19B0.s11 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.singleCheck 19 i (Stream.powers 19) PTrace0Q19B0.s10 PTrace0Q19B0.d11 PTrace0Q19B0.t11 PTrace0Q19B0.s11 (Bank0J0.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B1
def s0:Vec:=capsFixture 0 1 19 0 0
def s1:Vec:=capsFixture 0 1 19 1 0
def d1:Vec:=capsFixture 0 1 19 1 1
def t1:Vec:=capsFixture 0 1 19 1 2
def s2:Vec:=capsFixture 0 1 19 2 0
def d2:Vec:=capsFixture 0 1 19 2 1
def t2:Vec:=capsFixture 0 1 19 2 2
def s3:Vec:=capsFixture 0 1 19 3 0
def d3:Vec:=capsFixture 0 1 19 3 1
def t3:Vec:=capsFixture 0 1 19 3 2
def s4:Vec:=capsFixture 0 1 19 4 0
def d4:Vec:=capsFixture 0 1 19 4 1
def t4:Vec:=capsFixture 0 1 19 4 2
def s5:Vec:=capsFixture 0 1 19 5 0
def d5:Vec:=capsFixture 0 1 19 5 1
def t5:Vec:=capsFixture 0 1 19 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q19B1.s0 PEnds0J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.startCheck PTrace0Q19B1.s0 PEnds0J5.ends i=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 19 i (Stream.powers 19) PTrace0Q19B1.s0 PTrace0Q19B1.d1 PTrace0Q19B1.t1 PTrace0Q19B1.s1 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.singleCheck 19 i (Stream.powers 19) PTrace0Q19B1.s0 PTrace0Q19B1.d1 PTrace0Q19B1.t1 PTrace0Q19B1.s1 (Bank0J4.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 19 i (Stream.powers 19) PTrace0Q19B1.s1 PTrace0Q19B1.d2 PTrace0Q19B1.t2 PTrace0Q19B1.s2 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.singleCheck 19 i (Stream.powers 19) PTrace0Q19B1.s1 PTrace0Q19B1.d2 PTrace0Q19B1.t2 PTrace0Q19B1.s2 (Bank0J3.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 19 i (Stream.powers 19) PTrace0Q19B1.s2 PTrace0Q19B1.d3 PTrace0Q19B1.t3 PTrace0Q19B1.s3 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.singleCheck 19 i (Stream.powers 19) PTrace0Q19B1.s2 PTrace0Q19B1.d3 PTrace0Q19B1.t3 PTrace0Q19B1.s3 (Bank0J2.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 19 i (Stream.powers 19) PTrace0Q19B1.s3 PTrace0Q19B1.d4 PTrace0Q19B1.t4 PTrace0Q19B1.s4 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.singleCheck 19 i (Stream.powers 19) PTrace0Q19B1.s3 PTrace0Q19B1.d4 PTrace0Q19B1.t4 PTrace0Q19B1.s4 (Bank0J1.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 19 i (Stream.powers 19) PTrace0Q19B1.s4 PTrace0Q19B1.d5 PTrace0Q19B1.t5 PTrace0Q19B1.s5 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.singleCheck 19 i (Stream.powers 19) PTrace0Q19B1.s4 PTrace0Q19B1.d5 PTrace0Q19B1.t5 PTrace0Q19B1.s5 (Bank0J0.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q19B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q19
theorem values:(Stream.cost 8 19 PTrace0Q19B0.s11,Stream.cost 16 19 PTrace0Q19B0.s5,Stream.cost 8 19 PTrace0Q19B1.s5)=(3142728885707423406705334260134972874,14118268963032133079636610334560316078469762305546672,18740306006691627369471768934008858921976712270964474):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q19
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B0
def s0:Vec:=capsFixture 0 0 20 0 0
def s1:Vec:=capsFixture 0 0 20 1 0
def d1:Vec:=capsFixture 0 0 20 1 1
def t1:Vec:=capsFixture 0 0 20 1 2
def s2:Vec:=capsFixture 0 0 20 2 0
def d2:Vec:=capsFixture 0 0 20 2 1
def t2:Vec:=capsFixture 0 0 20 2 2
def s3:Vec:=capsFixture 0 0 20 3 0
def d3:Vec:=capsFixture 0 0 20 3 1
def t3:Vec:=capsFixture 0 0 20 3 2
def s4:Vec:=capsFixture 0 0 20 4 0
def d4:Vec:=capsFixture 0 0 20 4 1
def t4:Vec:=capsFixture 0 0 20 4 2
def s5:Vec:=capsFixture 0 0 20 5 0
def d5:Vec:=capsFixture 0 0 20 5 1
def t5:Vec:=capsFixture 0 0 20 5 2
def s6:Vec:=capsFixture 0 0 20 6 0
def d6:Vec:=capsFixture 0 0 20 6 1
def t6:Vec:=capsFixture 0 0 20 6 2
def s7:Vec:=capsFixture 0 0 20 7 0
def d7:Vec:=capsFixture 0 0 20 7 1
def t7:Vec:=capsFixture 0 0 20 7 2
def s8:Vec:=capsFixture 0 0 20 8 0
def d8:Vec:=capsFixture 0 0 20 8 1
def t8:Vec:=capsFixture 0 0 20 8 2
def s9:Vec:=capsFixture 0 0 20 9 0
def d9:Vec:=capsFixture 0 0 20 9 1
def t9:Vec:=capsFixture 0 0 20 9 2
def s10:Vec:=capsFixture 0 0 20 10 0
def d10:Vec:=capsFixture 0 0 20 10 1
def t10:Vec:=capsFixture 0 0 20 10 2
def s11:Vec:=capsFixture 0 0 20 11 0
def d11:Vec:=capsFixture 0 0 20 11 1
def t11:Vec:=capsFixture 0 0 20 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q20B0.s0 PEnds0J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.startCheck PTrace0Q20B0.s0 PEnds0J11.ends i=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 20 i (Stream.powers 20) PTrace0Q20B0.s0 PTrace0Q20B0.d1 PTrace0Q20B0.t1 PTrace0Q20B0.s1 (Bank0J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.singleCheck 20 i (Stream.powers 20) PTrace0Q20B0.s0 PTrace0Q20B0.d1 PTrace0Q20B0.t1 PTrace0Q20B0.s1 (Bank0J10.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 20 i (Stream.powers 20) PTrace0Q20B0.s1 PTrace0Q20B0.d2 PTrace0Q20B0.t2 PTrace0Q20B0.s2 (Bank0J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.singleCheck 20 i (Stream.powers 20) PTrace0Q20B0.s1 PTrace0Q20B0.d2 PTrace0Q20B0.t2 PTrace0Q20B0.s2 (Bank0J9.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 20 i (Stream.powers 20) PTrace0Q20B0.s2 PTrace0Q20B0.d3 PTrace0Q20B0.t3 PTrace0Q20B0.s3 (Bank0J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.singleCheck 20 i (Stream.powers 20) PTrace0Q20B0.s2 PTrace0Q20B0.d3 PTrace0Q20B0.t3 PTrace0Q20B0.s3 (Bank0J8.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 20 i (Stream.powers 20) PTrace0Q20B0.s3 PTrace0Q20B0.d4 PTrace0Q20B0.t4 PTrace0Q20B0.s4 (Bank0J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.singleCheck 20 i (Stream.powers 20) PTrace0Q20B0.s3 PTrace0Q20B0.d4 PTrace0Q20B0.t4 PTrace0Q20B0.s4 (Bank0J7.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 20 i (Stream.powers 20) PTrace0Q20B0.s4 PTrace0Q20B0.d5 PTrace0Q20B0.t5 PTrace0Q20B0.s5 (Bank0J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.singleCheck 20 i (Stream.powers 20) PTrace0Q20B0.s4 PTrace0Q20B0.d5 PTrace0Q20B0.t5 PTrace0Q20B0.s5 (Bank0J6.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 20 i (Stream.powers 20) PTrace0Q20B0.s5 PTrace0Q20B0.d6 PTrace0Q20B0.t6 PTrace0Q20B0.s6 (Bank0J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.singleCheck 20 i (Stream.powers 20) PTrace0Q20B0.s5 PTrace0Q20B0.d6 PTrace0Q20B0.t6 PTrace0Q20B0.s6 (Bank0J5.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 20 i (Stream.powers 20) PTrace0Q20B0.s6 PTrace0Q20B0.d7 PTrace0Q20B0.t7 PTrace0Q20B0.s7 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.singleCheck 20 i (Stream.powers 20) PTrace0Q20B0.s6 PTrace0Q20B0.d7 PTrace0Q20B0.t7 PTrace0Q20B0.s7 (Bank0J4.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 20 i (Stream.powers 20) PTrace0Q20B0.s7 PTrace0Q20B0.d8 PTrace0Q20B0.t8 PTrace0Q20B0.s8 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.singleCheck 20 i (Stream.powers 20) PTrace0Q20B0.s7 PTrace0Q20B0.d8 PTrace0Q20B0.t8 PTrace0Q20B0.s8 (Bank0J3.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 20 i (Stream.powers 20) PTrace0Q20B0.s8 PTrace0Q20B0.d9 PTrace0Q20B0.t9 PTrace0Q20B0.s9 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.singleCheck 20 i (Stream.powers 20) PTrace0Q20B0.s8 PTrace0Q20B0.d9 PTrace0Q20B0.t9 PTrace0Q20B0.s9 (Bank0J2.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 20 i (Stream.powers 20) PTrace0Q20B0.s9 PTrace0Q20B0.d10 PTrace0Q20B0.t10 PTrace0Q20B0.s10 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.singleCheck 20 i (Stream.powers 20) PTrace0Q20B0.s9 PTrace0Q20B0.d10 PTrace0Q20B0.t10 PTrace0Q20B0.s10 (Bank0J1.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 20 i (Stream.powers 20) PTrace0Q20B0.s10 PTrace0Q20B0.d11 PTrace0Q20B0.t11 PTrace0Q20B0.s11 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.singleCheck 20 i (Stream.powers 20) PTrace0Q20B0.s10 PTrace0Q20B0.d11 PTrace0Q20B0.t11 PTrace0Q20B0.s11 (Bank0J0.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B1
def s0:Vec:=capsFixture 0 1 20 0 0
def s1:Vec:=capsFixture 0 1 20 1 0
def d1:Vec:=capsFixture 0 1 20 1 1
def t1:Vec:=capsFixture 0 1 20 1 2
def s2:Vec:=capsFixture 0 1 20 2 0
def d2:Vec:=capsFixture 0 1 20 2 1
def t2:Vec:=capsFixture 0 1 20 2 2
def s3:Vec:=capsFixture 0 1 20 3 0
def d3:Vec:=capsFixture 0 1 20 3 1
def t3:Vec:=capsFixture 0 1 20 3 2
def s4:Vec:=capsFixture 0 1 20 4 0
def d4:Vec:=capsFixture 0 1 20 4 1
def t4:Vec:=capsFixture 0 1 20 4 2
def s5:Vec:=capsFixture 0 1 20 5 0
def d5:Vec:=capsFixture 0 1 20 5 1
def t5:Vec:=capsFixture 0 1 20 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q20B1.s0 PEnds0J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.startCheck PTrace0Q20B1.s0 PEnds0J5.ends i=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 20 i (Stream.powers 20) PTrace0Q20B1.s0 PTrace0Q20B1.d1 PTrace0Q20B1.t1 PTrace0Q20B1.s1 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.singleCheck 20 i (Stream.powers 20) PTrace0Q20B1.s0 PTrace0Q20B1.d1 PTrace0Q20B1.t1 PTrace0Q20B1.s1 (Bank0J4.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 20 i (Stream.powers 20) PTrace0Q20B1.s1 PTrace0Q20B1.d2 PTrace0Q20B1.t2 PTrace0Q20B1.s2 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.singleCheck 20 i (Stream.powers 20) PTrace0Q20B1.s1 PTrace0Q20B1.d2 PTrace0Q20B1.t2 PTrace0Q20B1.s2 (Bank0J3.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 20 i (Stream.powers 20) PTrace0Q20B1.s2 PTrace0Q20B1.d3 PTrace0Q20B1.t3 PTrace0Q20B1.s3 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.singleCheck 20 i (Stream.powers 20) PTrace0Q20B1.s2 PTrace0Q20B1.d3 PTrace0Q20B1.t3 PTrace0Q20B1.s3 (Bank0J2.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 20 i (Stream.powers 20) PTrace0Q20B1.s3 PTrace0Q20B1.d4 PTrace0Q20B1.t4 PTrace0Q20B1.s4 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.singleCheck 20 i (Stream.powers 20) PTrace0Q20B1.s3 PTrace0Q20B1.d4 PTrace0Q20B1.t4 PTrace0Q20B1.s4 (Bank0J1.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 20 i (Stream.powers 20) PTrace0Q20B1.s4 PTrace0Q20B1.d5 PTrace0Q20B1.t5 PTrace0Q20B1.s5 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.singleCheck 20 i (Stream.powers 20) PTrace0Q20B1.s4 PTrace0Q20B1.d5 PTrace0Q20B1.t5 PTrace0Q20B1.s5 (Bank0J0.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q20B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q20
theorem values:(Stream.cost 8 20 PTrace0Q20B0.s11,Stream.cost 16 20 PTrace0Q20B0.s5,Stream.cost 8 20 PTrace0Q20B1.s5)=(5687104547736531842224122680456317569,19444963106869881940093392603518743245021081556104652,25876348236320437716003801981402677929489717781677284):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q20
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B0
def s0:Vec:=capsFixture 0 0 21 0 0
def s1:Vec:=capsFixture 0 0 21 1 0
def d1:Vec:=capsFixture 0 0 21 1 1
def t1:Vec:=capsFixture 0 0 21 1 2
def s2:Vec:=capsFixture 0 0 21 2 0
def d2:Vec:=capsFixture 0 0 21 2 1
def t2:Vec:=capsFixture 0 0 21 2 2
def s3:Vec:=capsFixture 0 0 21 3 0
def d3:Vec:=capsFixture 0 0 21 3 1
def t3:Vec:=capsFixture 0 0 21 3 2
def s4:Vec:=capsFixture 0 0 21 4 0
def d4:Vec:=capsFixture 0 0 21 4 1
def t4:Vec:=capsFixture 0 0 21 4 2
def s5:Vec:=capsFixture 0 0 21 5 0
def d5:Vec:=capsFixture 0 0 21 5 1
def t5:Vec:=capsFixture 0 0 21 5 2
def s6:Vec:=capsFixture 0 0 21 6 0
def d6:Vec:=capsFixture 0 0 21 6 1
def t6:Vec:=capsFixture 0 0 21 6 2
def s7:Vec:=capsFixture 0 0 21 7 0
def d7:Vec:=capsFixture 0 0 21 7 1
def t7:Vec:=capsFixture 0 0 21 7 2
def s8:Vec:=capsFixture 0 0 21 8 0
def d8:Vec:=capsFixture 0 0 21 8 1
def t8:Vec:=capsFixture 0 0 21 8 2
def s9:Vec:=capsFixture 0 0 21 9 0
def d9:Vec:=capsFixture 0 0 21 9 1
def t9:Vec:=capsFixture 0 0 21 9 2
def s10:Vec:=capsFixture 0 0 21 10 0
def d10:Vec:=capsFixture 0 0 21 10 1
def t10:Vec:=capsFixture 0 0 21 10 2
def s11:Vec:=capsFixture 0 0 21 11 0
def d11:Vec:=capsFixture 0 0 21 11 1
def t11:Vec:=capsFixture 0 0 21 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q21B0.s0 PEnds0J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.startCheck PTrace0Q21B0.s0 PEnds0J11.ends i=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 21 i (Stream.powers 21) PTrace0Q21B0.s0 PTrace0Q21B0.d1 PTrace0Q21B0.t1 PTrace0Q21B0.s1 (Bank0J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.singleCheck 21 i (Stream.powers 21) PTrace0Q21B0.s0 PTrace0Q21B0.d1 PTrace0Q21B0.t1 PTrace0Q21B0.s1 (Bank0J10.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 21 i (Stream.powers 21) PTrace0Q21B0.s1 PTrace0Q21B0.d2 PTrace0Q21B0.t2 PTrace0Q21B0.s2 (Bank0J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.singleCheck 21 i (Stream.powers 21) PTrace0Q21B0.s1 PTrace0Q21B0.d2 PTrace0Q21B0.t2 PTrace0Q21B0.s2 (Bank0J9.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 21 i (Stream.powers 21) PTrace0Q21B0.s2 PTrace0Q21B0.d3 PTrace0Q21B0.t3 PTrace0Q21B0.s3 (Bank0J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.singleCheck 21 i (Stream.powers 21) PTrace0Q21B0.s2 PTrace0Q21B0.d3 PTrace0Q21B0.t3 PTrace0Q21B0.s3 (Bank0J8.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 21 i (Stream.powers 21) PTrace0Q21B0.s3 PTrace0Q21B0.d4 PTrace0Q21B0.t4 PTrace0Q21B0.s4 (Bank0J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.singleCheck 21 i (Stream.powers 21) PTrace0Q21B0.s3 PTrace0Q21B0.d4 PTrace0Q21B0.t4 PTrace0Q21B0.s4 (Bank0J7.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 21 i (Stream.powers 21) PTrace0Q21B0.s4 PTrace0Q21B0.d5 PTrace0Q21B0.t5 PTrace0Q21B0.s5 (Bank0J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.singleCheck 21 i (Stream.powers 21) PTrace0Q21B0.s4 PTrace0Q21B0.d5 PTrace0Q21B0.t5 PTrace0Q21B0.s5 (Bank0J6.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 21 i (Stream.powers 21) PTrace0Q21B0.s5 PTrace0Q21B0.d6 PTrace0Q21B0.t6 PTrace0Q21B0.s6 (Bank0J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.singleCheck 21 i (Stream.powers 21) PTrace0Q21B0.s5 PTrace0Q21B0.d6 PTrace0Q21B0.t6 PTrace0Q21B0.s6 (Bank0J5.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 21 i (Stream.powers 21) PTrace0Q21B0.s6 PTrace0Q21B0.d7 PTrace0Q21B0.t7 PTrace0Q21B0.s7 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.singleCheck 21 i (Stream.powers 21) PTrace0Q21B0.s6 PTrace0Q21B0.d7 PTrace0Q21B0.t7 PTrace0Q21B0.s7 (Bank0J4.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 21 i (Stream.powers 21) PTrace0Q21B0.s7 PTrace0Q21B0.d8 PTrace0Q21B0.t8 PTrace0Q21B0.s8 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.singleCheck 21 i (Stream.powers 21) PTrace0Q21B0.s7 PTrace0Q21B0.d8 PTrace0Q21B0.t8 PTrace0Q21B0.s8 (Bank0J3.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 21 i (Stream.powers 21) PTrace0Q21B0.s8 PTrace0Q21B0.d9 PTrace0Q21B0.t9 PTrace0Q21B0.s9 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.singleCheck 21 i (Stream.powers 21) PTrace0Q21B0.s8 PTrace0Q21B0.d9 PTrace0Q21B0.t9 PTrace0Q21B0.s9 (Bank0J2.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 21 i (Stream.powers 21) PTrace0Q21B0.s9 PTrace0Q21B0.d10 PTrace0Q21B0.t10 PTrace0Q21B0.s10 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.singleCheck 21 i (Stream.powers 21) PTrace0Q21B0.s9 PTrace0Q21B0.d10 PTrace0Q21B0.t10 PTrace0Q21B0.s10 (Bank0J1.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 21 i (Stream.powers 21) PTrace0Q21B0.s10 PTrace0Q21B0.d11 PTrace0Q21B0.t11 PTrace0Q21B0.s11 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.singleCheck 21 i (Stream.powers 21) PTrace0Q21B0.s10 PTrace0Q21B0.d11 PTrace0Q21B0.t11 PTrace0Q21B0.s11 (Bank0J0.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B1
def s0:Vec:=capsFixture 0 1 21 0 0
def s1:Vec:=capsFixture 0 1 21 1 0
def d1:Vec:=capsFixture 0 1 21 1 1
def t1:Vec:=capsFixture 0 1 21 1 2
def s2:Vec:=capsFixture 0 1 21 2 0
def d2:Vec:=capsFixture 0 1 21 2 1
def t2:Vec:=capsFixture 0 1 21 2 2
def s3:Vec:=capsFixture 0 1 21 3 0
def d3:Vec:=capsFixture 0 1 21 3 1
def t3:Vec:=capsFixture 0 1 21 3 2
def s4:Vec:=capsFixture 0 1 21 4 0
def d4:Vec:=capsFixture 0 1 21 4 1
def t4:Vec:=capsFixture 0 1 21 4 2
def s5:Vec:=capsFixture 0 1 21 5 0
def d5:Vec:=capsFixture 0 1 21 5 1
def t5:Vec:=capsFixture 0 1 21 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q21B1.s0 PEnds0J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.startCheck PTrace0Q21B1.s0 PEnds0J5.ends i=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 21 i (Stream.powers 21) PTrace0Q21B1.s0 PTrace0Q21B1.d1 PTrace0Q21B1.t1 PTrace0Q21B1.s1 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.singleCheck 21 i (Stream.powers 21) PTrace0Q21B1.s0 PTrace0Q21B1.d1 PTrace0Q21B1.t1 PTrace0Q21B1.s1 (Bank0J4.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 21 i (Stream.powers 21) PTrace0Q21B1.s1 PTrace0Q21B1.d2 PTrace0Q21B1.t2 PTrace0Q21B1.s2 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.singleCheck 21 i (Stream.powers 21) PTrace0Q21B1.s1 PTrace0Q21B1.d2 PTrace0Q21B1.t2 PTrace0Q21B1.s2 (Bank0J3.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 21 i (Stream.powers 21) PTrace0Q21B1.s2 PTrace0Q21B1.d3 PTrace0Q21B1.t3 PTrace0Q21B1.s3 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.singleCheck 21 i (Stream.powers 21) PTrace0Q21B1.s2 PTrace0Q21B1.d3 PTrace0Q21B1.t3 PTrace0Q21B1.s3 (Bank0J2.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 21 i (Stream.powers 21) PTrace0Q21B1.s3 PTrace0Q21B1.d4 PTrace0Q21B1.t4 PTrace0Q21B1.s4 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.singleCheck 21 i (Stream.powers 21) PTrace0Q21B1.s3 PTrace0Q21B1.d4 PTrace0Q21B1.t4 PTrace0Q21B1.s4 (Bank0J1.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 21 i (Stream.powers 21) PTrace0Q21B1.s4 PTrace0Q21B1.d5 PTrace0Q21B1.t5 PTrace0Q21B1.s5 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.singleCheck 21 i (Stream.powers 21) PTrace0Q21B1.s4 PTrace0Q21B1.d5 PTrace0Q21B1.t5 PTrace0Q21B1.s5 (Bank0J0.cols.getD i #[])=true:=Stream.within through16 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q21B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q21
theorem values:(Stream.cost 8 21 PTrace0Q21B0.s11,Stream.cost 16 21 PTrace0Q21B0.s5,Stream.cost 8 21 PTrace0Q21B1.s5)=(10081344000998950105854581540405025648,26465453315270563214323609663338966135237696205936064,35286220419709523606100452100883293858239957393226190):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q21
end
