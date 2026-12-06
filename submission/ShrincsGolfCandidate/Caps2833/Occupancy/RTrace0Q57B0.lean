import ShrincsGolfCandidate.Caps2833.Occupancy.CapsFixture
import ShrincsGolfCandidate.Caps2833.Occupancy.StreamKernel
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK1J9A48
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK0J1A32
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK0J3A48
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK0J6A0
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK0J8A32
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
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B0
def s0:Vec:=capsFixture 0 0 57 0 0
def s1:Vec:=capsFixture 0 0 57 1 0
def d1:Vec:=capsFixture 0 0 57 1 1
def t1:Vec:=capsFixture 0 0 57 1 2
def s2:Vec:=capsFixture 0 0 57 2 0
def d2:Vec:=capsFixture 0 0 57 2 1
def t2:Vec:=capsFixture 0 0 57 2 2
def s3:Vec:=capsFixture 0 0 57 3 0
def d3:Vec:=capsFixture 0 0 57 3 1
def t3:Vec:=capsFixture 0 0 57 3 2
def s4:Vec:=capsFixture 0 0 57 4 0
def d4:Vec:=capsFixture 0 0 57 4 1
def t4:Vec:=capsFixture 0 0 57 4 2
def s5:Vec:=capsFixture 0 0 57 5 0
def d5:Vec:=capsFixture 0 0 57 5 1
def t5:Vec:=capsFixture 0 0 57 5 2
def s6:Vec:=capsFixture 0 0 57 6 0
def d6:Vec:=capsFixture 0 0 57 6 1
def t6:Vec:=capsFixture 0 0 57 6 2
def s7:Vec:=capsFixture 0 0 57 7 0
def d7:Vec:=capsFixture 0 0 57 7 1
def t7:Vec:=capsFixture 0 0 57 7 2
def s8:Vec:=capsFixture 0 0 57 8 0
def d8:Vec:=capsFixture 0 0 57 8 1
def t8:Vec:=capsFixture 0 0 57 8 2
def s9:Vec:=capsFixture 0 0 57 9 0
def d9:Vec:=capsFixture 0 0 57 9 1
def t9:Vec:=capsFixture 0 0 57 9 2
def s10:Vec:=capsFixture 0 0 57 10 0
def d10:Vec:=capsFixture 0 0 57 10 1
def t10:Vec:=capsFixture 0 0 57 10 2
def s11:Vec:=capsFixture 0 0 57 11 0
def d11:Vec:=capsFixture 0 0 57 11 1
def t11:Vec:=capsFixture 0 0 57 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q57B0.s0 PEnds0J11.ends i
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
private theorem block56:Stream.checkRange 56 2 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 58 checkIt=true:=Stream.together 0 56 2 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤57):Stream.startCheck PTrace0Q57B0.s0 PEnds0J11.ends i=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 57 i (Stream.powers 57) PTrace0Q57B0.s0 PTrace0Q57B0.d1 PTrace0Q57B0.t1 PTrace0Q57B0.s1 (Bank0J10.cols.getD i #[])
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
private theorem block56:Stream.checkRange 56 2 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 58 checkIt=true:=Stream.together 0 56 2 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤57):Stream.singleCheck 57 i (Stream.powers 57) PTrace0Q57B0.s0 PTrace0Q57B0.d1 PTrace0Q57B0.t1 PTrace0Q57B0.s1 (Bank0J10.cols.getD i #[])=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 57 i (Stream.powers 57) PTrace0Q57B0.s1 PTrace0Q57B0.d2 PTrace0Q57B0.t2 PTrace0Q57B0.s2 (Bank0J9.cols.getD i #[])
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
private theorem block56:Stream.checkRange 56 2 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 58 checkIt=true:=Stream.together 0 56 2 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤57):Stream.singleCheck 57 i (Stream.powers 57) PTrace0Q57B0.s1 PTrace0Q57B0.d2 PTrace0Q57B0.t2 PTrace0Q57B0.s2 (Bank0J9.cols.getD i #[])=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 57 i (Stream.powers 57) PTrace0Q57B0.s2 PTrace0Q57B0.d3 PTrace0Q57B0.t3 PTrace0Q57B0.s3 (Bank0J8.cols.getD i #[])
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
private theorem block56:Stream.checkRange 56 2 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 58 checkIt=true:=Stream.together 0 56 2 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤57):Stream.singleCheck 57 i (Stream.powers 57) PTrace0Q57B0.s2 PTrace0Q57B0.d3 PTrace0Q57B0.t3 PTrace0Q57B0.s3 (Bank0J8.cols.getD i #[])=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 57 i (Stream.powers 57) PTrace0Q57B0.s3 PTrace0Q57B0.d4 PTrace0Q57B0.t4 PTrace0Q57B0.s4 (Bank0J7.cols.getD i #[])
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
private theorem block56:Stream.checkRange 56 2 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 58 checkIt=true:=Stream.together 0 56 2 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤57):Stream.singleCheck 57 i (Stream.powers 57) PTrace0Q57B0.s3 PTrace0Q57B0.d4 PTrace0Q57B0.t4 PTrace0Q57B0.s4 (Bank0J7.cols.getD i #[])=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 57 i (Stream.powers 57) PTrace0Q57B0.s4 PTrace0Q57B0.d5 PTrace0Q57B0.t5 PTrace0Q57B0.s5 (Bank0J6.cols.getD i #[])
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
private theorem block56:Stream.checkRange 56 2 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 58 checkIt=true:=Stream.together 0 56 2 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤57):Stream.singleCheck 57 i (Stream.powers 57) PTrace0Q57B0.s4 PTrace0Q57B0.d5 PTrace0Q57B0.t5 PTrace0Q57B0.s5 (Bank0J6.cols.getD i #[])=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 57 i (Stream.powers 57) PTrace0Q57B0.s5 PTrace0Q57B0.d6 PTrace0Q57B0.t6 PTrace0Q57B0.s6 (Bank0J5.cols.getD i #[])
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
private theorem block56:Stream.checkRange 56 2 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 58 checkIt=true:=Stream.together 0 56 2 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤57):Stream.singleCheck 57 i (Stream.powers 57) PTrace0Q57B0.s5 PTrace0Q57B0.d6 PTrace0Q57B0.t6 PTrace0Q57B0.s6 (Bank0J5.cols.getD i #[])=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 57 i (Stream.powers 57) PTrace0Q57B0.s6 PTrace0Q57B0.d7 PTrace0Q57B0.t7 PTrace0Q57B0.s7 (Bank0J4.cols.getD i #[])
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
private theorem block56:Stream.checkRange 56 2 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 58 checkIt=true:=Stream.together 0 56 2 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤57):Stream.singleCheck 57 i (Stream.powers 57) PTrace0Q57B0.s6 PTrace0Q57B0.d7 PTrace0Q57B0.t7 PTrace0Q57B0.s7 (Bank0J4.cols.getD i #[])=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 57 i (Stream.powers 57) PTrace0Q57B0.s7 PTrace0Q57B0.d8 PTrace0Q57B0.t8 PTrace0Q57B0.s8 (Bank0J3.cols.getD i #[])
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
private theorem block56:Stream.checkRange 56 2 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 58 checkIt=true:=Stream.together 0 56 2 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤57):Stream.singleCheck 57 i (Stream.powers 57) PTrace0Q57B0.s7 PTrace0Q57B0.d8 PTrace0Q57B0.t8 PTrace0Q57B0.s8 (Bank0J3.cols.getD i #[])=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 57 i (Stream.powers 57) PTrace0Q57B0.s8 PTrace0Q57B0.d9 PTrace0Q57B0.t9 PTrace0Q57B0.s9 (Bank0J2.cols.getD i #[])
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
private theorem block56:Stream.checkRange 56 2 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 58 checkIt=true:=Stream.together 0 56 2 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤57):Stream.singleCheck 57 i (Stream.powers 57) PTrace0Q57B0.s8 PTrace0Q57B0.d9 PTrace0Q57B0.t9 PTrace0Q57B0.s9 (Bank0J2.cols.getD i #[])=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 57 i (Stream.powers 57) PTrace0Q57B0.s9 PTrace0Q57B0.d10 PTrace0Q57B0.t10 PTrace0Q57B0.s10 (Bank0J1.cols.getD i #[])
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
private theorem block56:Stream.checkRange 56 2 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 58 checkIt=true:=Stream.together 0 56 2 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤57):Stream.singleCheck 57 i (Stream.powers 57) PTrace0Q57B0.s9 PTrace0Q57B0.d10 PTrace0Q57B0.t10 PTrace0Q57B0.s10 (Bank0J1.cols.getD i #[])=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 57 i (Stream.powers 57) PTrace0Q57B0.s10 PTrace0Q57B0.d11 PTrace0Q57B0.t11 PTrace0Q57B0.s11 (Bank0J0.cols.getD i #[])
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
private theorem block56:Stream.checkRange 56 2 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 58 checkIt=true:=Stream.together 0 56 2 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤57):Stream.singleCheck 57 i (Stream.powers 57) PTrace0Q57B0.s10 PTrace0Q57B0.d11 PTrace0Q57B0.t11 PTrace0Q57B0.s11 (Bank0J0.cols.getD i #[])=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B1
def s0:Vec:=capsFixture 0 1 57 0 0
def s1:Vec:=capsFixture 0 1 57 1 0
def d1:Vec:=capsFixture 0 1 57 1 1
def t1:Vec:=capsFixture 0 1 57 1 2
def s2:Vec:=capsFixture 0 1 57 2 0
def d2:Vec:=capsFixture 0 1 57 2 1
def t2:Vec:=capsFixture 0 1 57 2 2
def s3:Vec:=capsFixture 0 1 57 3 0
def d3:Vec:=capsFixture 0 1 57 3 1
def t3:Vec:=capsFixture 0 1 57 3 2
def s4:Vec:=capsFixture 0 1 57 4 0
def d4:Vec:=capsFixture 0 1 57 4 1
def t4:Vec:=capsFixture 0 1 57 4 2
def s5:Vec:=capsFixture 0 1 57 5 0
def d5:Vec:=capsFixture 0 1 57 5 1
def t5:Vec:=capsFixture 0 1 57 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q57B1.s0 PEnds0J5.ends i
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
private theorem block56:Stream.checkRange 56 2 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 58 checkIt=true:=Stream.together 0 56 2 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤57):Stream.startCheck PTrace0Q57B1.s0 PEnds0J5.ends i=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 57 i (Stream.powers 57) PTrace0Q57B1.s0 PTrace0Q57B1.d1 PTrace0Q57B1.t1 PTrace0Q57B1.s1 (Bank0J4.cols.getD i #[])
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
private theorem block56:Stream.checkRange 56 2 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 58 checkIt=true:=Stream.together 0 56 2 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤57):Stream.singleCheck 57 i (Stream.powers 57) PTrace0Q57B1.s0 PTrace0Q57B1.d1 PTrace0Q57B1.t1 PTrace0Q57B1.s1 (Bank0J4.cols.getD i #[])=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 57 i (Stream.powers 57) PTrace0Q57B1.s1 PTrace0Q57B1.d2 PTrace0Q57B1.t2 PTrace0Q57B1.s2 (Bank0J3.cols.getD i #[])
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
private theorem block56:Stream.checkRange 56 2 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 58 checkIt=true:=Stream.together 0 56 2 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤57):Stream.singleCheck 57 i (Stream.powers 57) PTrace0Q57B1.s1 PTrace0Q57B1.d2 PTrace0Q57B1.t2 PTrace0Q57B1.s2 (Bank0J3.cols.getD i #[])=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 57 i (Stream.powers 57) PTrace0Q57B1.s2 PTrace0Q57B1.d3 PTrace0Q57B1.t3 PTrace0Q57B1.s3 (Bank0J2.cols.getD i #[])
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
private theorem block56:Stream.checkRange 56 2 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 58 checkIt=true:=Stream.together 0 56 2 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤57):Stream.singleCheck 57 i (Stream.powers 57) PTrace0Q57B1.s2 PTrace0Q57B1.d3 PTrace0Q57B1.t3 PTrace0Q57B1.s3 (Bank0J2.cols.getD i #[])=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 57 i (Stream.powers 57) PTrace0Q57B1.s3 PTrace0Q57B1.d4 PTrace0Q57B1.t4 PTrace0Q57B1.s4 (Bank0J1.cols.getD i #[])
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
private theorem block56:Stream.checkRange 56 2 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 58 checkIt=true:=Stream.together 0 56 2 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤57):Stream.singleCheck 57 i (Stream.powers 57) PTrace0Q57B1.s3 PTrace0Q57B1.d4 PTrace0Q57B1.t4 PTrace0Q57B1.s4 (Bank0J1.cols.getD i #[])=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 57 i (Stream.powers 57) PTrace0Q57B1.s4 PTrace0Q57B1.d5 PTrace0Q57B1.t5 PTrace0Q57B1.s5 (Bank0J0.cols.getD i #[])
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
private theorem block56:Stream.checkRange 56 2 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 58 checkIt=true:=Stream.together 0 56 2 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤57):Stream.singleCheck 57 i (Stream.powers 57) PTrace0Q57B1.s4 PTrace0Q57B1.d5 PTrace0Q57B1.t5 PTrace0Q57B1.s5 (Bank0J0.cols.getD i #[])=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q57B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q57
theorem values:(Stream.cost 8 57 PTrace0Q57B0.s11,Stream.cost 16 57 PTrace0Q57B0.s5,Stream.cost 8 57 PTrace0Q57B1.s5)=(9062997772240749856012129508595913295907499,34345156857615479666757326782048873759902860494858684509,44784506336596467491723566382001823000592035855891849325):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q57
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B0
def s0:Vec:=capsFixture 0 0 5 0 0
def s1:Vec:=capsFixture 0 0 5 1 0
def d1:Vec:=capsFixture 0 0 5 1 1
def t1:Vec:=capsFixture 0 0 5 1 2
def s2:Vec:=capsFixture 0 0 5 2 0
def d2:Vec:=capsFixture 0 0 5 2 1
def t2:Vec:=capsFixture 0 0 5 2 2
def s3:Vec:=capsFixture 0 0 5 3 0
def d3:Vec:=capsFixture 0 0 5 3 1
def t3:Vec:=capsFixture 0 0 5 3 2
def s4:Vec:=capsFixture 0 0 5 4 0
def d4:Vec:=capsFixture 0 0 5 4 1
def t4:Vec:=capsFixture 0 0 5 4 2
def s5:Vec:=capsFixture 0 0 5 5 0
def d5:Vec:=capsFixture 0 0 5 5 1
def t5:Vec:=capsFixture 0 0 5 5 2
def s6:Vec:=capsFixture 0 0 5 6 0
def d6:Vec:=capsFixture 0 0 5 6 1
def t6:Vec:=capsFixture 0 0 5 6 2
def s7:Vec:=capsFixture 0 0 5 7 0
def d7:Vec:=capsFixture 0 0 5 7 1
def t7:Vec:=capsFixture 0 0 5 7 2
def s8:Vec:=capsFixture 0 0 5 8 0
def d8:Vec:=capsFixture 0 0 5 8 1
def t8:Vec:=capsFixture 0 0 5 8 2
def s9:Vec:=capsFixture 0 0 5 9 0
def d9:Vec:=capsFixture 0 0 5 9 1
def t9:Vec:=capsFixture 0 0 5 9 2
def s10:Vec:=capsFixture 0 0 5 10 0
def d10:Vec:=capsFixture 0 0 5 10 1
def t10:Vec:=capsFixture 0 0 5 10 2
def s11:Vec:=capsFixture 0 0 5 11 0
def d11:Vec:=capsFixture 0 0 5 11 1
def t11:Vec:=capsFixture 0 0 5 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q5B0.s0 PEnds0J11.ends i
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.startCheck PTrace0Q5B0.s0 PEnds0J11.ends i=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 5 i (Stream.powers 5) PTrace0Q5B0.s0 PTrace0Q5B0.d1 PTrace0Q5B0.t1 PTrace0Q5B0.s1 (Bank0J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.singleCheck 5 i (Stream.powers 5) PTrace0Q5B0.s0 PTrace0Q5B0.d1 PTrace0Q5B0.t1 PTrace0Q5B0.s1 (Bank0J10.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 5 i (Stream.powers 5) PTrace0Q5B0.s1 PTrace0Q5B0.d2 PTrace0Q5B0.t2 PTrace0Q5B0.s2 (Bank0J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.singleCheck 5 i (Stream.powers 5) PTrace0Q5B0.s1 PTrace0Q5B0.d2 PTrace0Q5B0.t2 PTrace0Q5B0.s2 (Bank0J9.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 5 i (Stream.powers 5) PTrace0Q5B0.s2 PTrace0Q5B0.d3 PTrace0Q5B0.t3 PTrace0Q5B0.s3 (Bank0J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.singleCheck 5 i (Stream.powers 5) PTrace0Q5B0.s2 PTrace0Q5B0.d3 PTrace0Q5B0.t3 PTrace0Q5B0.s3 (Bank0J8.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 5 i (Stream.powers 5) PTrace0Q5B0.s3 PTrace0Q5B0.d4 PTrace0Q5B0.t4 PTrace0Q5B0.s4 (Bank0J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.singleCheck 5 i (Stream.powers 5) PTrace0Q5B0.s3 PTrace0Q5B0.d4 PTrace0Q5B0.t4 PTrace0Q5B0.s4 (Bank0J7.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 5 i (Stream.powers 5) PTrace0Q5B0.s4 PTrace0Q5B0.d5 PTrace0Q5B0.t5 PTrace0Q5B0.s5 (Bank0J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.singleCheck 5 i (Stream.powers 5) PTrace0Q5B0.s4 PTrace0Q5B0.d5 PTrace0Q5B0.t5 PTrace0Q5B0.s5 (Bank0J6.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 5 i (Stream.powers 5) PTrace0Q5B0.s5 PTrace0Q5B0.d6 PTrace0Q5B0.t6 PTrace0Q5B0.s6 (Bank0J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.singleCheck 5 i (Stream.powers 5) PTrace0Q5B0.s5 PTrace0Q5B0.d6 PTrace0Q5B0.t6 PTrace0Q5B0.s6 (Bank0J5.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 5 i (Stream.powers 5) PTrace0Q5B0.s6 PTrace0Q5B0.d7 PTrace0Q5B0.t7 PTrace0Q5B0.s7 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.singleCheck 5 i (Stream.powers 5) PTrace0Q5B0.s6 PTrace0Q5B0.d7 PTrace0Q5B0.t7 PTrace0Q5B0.s7 (Bank0J4.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 5 i (Stream.powers 5) PTrace0Q5B0.s7 PTrace0Q5B0.d8 PTrace0Q5B0.t8 PTrace0Q5B0.s8 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.singleCheck 5 i (Stream.powers 5) PTrace0Q5B0.s7 PTrace0Q5B0.d8 PTrace0Q5B0.t8 PTrace0Q5B0.s8 (Bank0J3.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 5 i (Stream.powers 5) PTrace0Q5B0.s8 PTrace0Q5B0.d9 PTrace0Q5B0.t9 PTrace0Q5B0.s9 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.singleCheck 5 i (Stream.powers 5) PTrace0Q5B0.s8 PTrace0Q5B0.d9 PTrace0Q5B0.t9 PTrace0Q5B0.s9 (Bank0J2.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 5 i (Stream.powers 5) PTrace0Q5B0.s9 PTrace0Q5B0.d10 PTrace0Q5B0.t10 PTrace0Q5B0.s10 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.singleCheck 5 i (Stream.powers 5) PTrace0Q5B0.s9 PTrace0Q5B0.d10 PTrace0Q5B0.t10 PTrace0Q5B0.s10 (Bank0J1.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 5 i (Stream.powers 5) PTrace0Q5B0.s10 PTrace0Q5B0.d11 PTrace0Q5B0.t11 PTrace0Q5B0.s11 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.singleCheck 5 i (Stream.powers 5) PTrace0Q5B0.s10 PTrace0Q5B0.d11 PTrace0Q5B0.t11 PTrace0Q5B0.s11 (Bank0J0.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B1
def s0:Vec:=capsFixture 0 1 5 0 0
def s1:Vec:=capsFixture 0 1 5 1 0
def d1:Vec:=capsFixture 0 1 5 1 1
def t1:Vec:=capsFixture 0 1 5 1 2
def s2:Vec:=capsFixture 0 1 5 2 0
def d2:Vec:=capsFixture 0 1 5 2 1
def t2:Vec:=capsFixture 0 1 5 2 2
def s3:Vec:=capsFixture 0 1 5 3 0
def d3:Vec:=capsFixture 0 1 5 3 1
def t3:Vec:=capsFixture 0 1 5 3 2
def s4:Vec:=capsFixture 0 1 5 4 0
def d4:Vec:=capsFixture 0 1 5 4 1
def t4:Vec:=capsFixture 0 1 5 4 2
def s5:Vec:=capsFixture 0 1 5 5 0
def d5:Vec:=capsFixture 0 1 5 5 1
def t5:Vec:=capsFixture 0 1 5 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q5B1.s0 PEnds0J5.ends i
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.startCheck PTrace0Q5B1.s0 PEnds0J5.ends i=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 5 i (Stream.powers 5) PTrace0Q5B1.s0 PTrace0Q5B1.d1 PTrace0Q5B1.t1 PTrace0Q5B1.s1 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.singleCheck 5 i (Stream.powers 5) PTrace0Q5B1.s0 PTrace0Q5B1.d1 PTrace0Q5B1.t1 PTrace0Q5B1.s1 (Bank0J4.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 5 i (Stream.powers 5) PTrace0Q5B1.s1 PTrace0Q5B1.d2 PTrace0Q5B1.t2 PTrace0Q5B1.s2 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.singleCheck 5 i (Stream.powers 5) PTrace0Q5B1.s1 PTrace0Q5B1.d2 PTrace0Q5B1.t2 PTrace0Q5B1.s2 (Bank0J3.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 5 i (Stream.powers 5) PTrace0Q5B1.s2 PTrace0Q5B1.d3 PTrace0Q5B1.t3 PTrace0Q5B1.s3 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.singleCheck 5 i (Stream.powers 5) PTrace0Q5B1.s2 PTrace0Q5B1.d3 PTrace0Q5B1.t3 PTrace0Q5B1.s3 (Bank0J2.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 5 i (Stream.powers 5) PTrace0Q5B1.s3 PTrace0Q5B1.d4 PTrace0Q5B1.t4 PTrace0Q5B1.s4 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.singleCheck 5 i (Stream.powers 5) PTrace0Q5B1.s3 PTrace0Q5B1.d4 PTrace0Q5B1.t4 PTrace0Q5B1.s4 (Bank0J1.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 5 i (Stream.powers 5) PTrace0Q5B1.s4 PTrace0Q5B1.d5 PTrace0Q5B1.t5 PTrace0Q5B1.s5 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.singleCheck 5 i (Stream.powers 5) PTrace0Q5B1.s4 PTrace0Q5B1.d5 PTrace0Q5B1.t5 PTrace0Q5B1.s5 (Bank0J0.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q5B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q5
theorem values:(Stream.cost 8 5 PTrace0Q5B0.s11,Stream.cost 16 5 PTrace0Q5B0.s5,Stream.cost 8 5 PTrace0Q5B1.s5)=(10607877391186922310640807120621,12145661431761000248481302978453314503245539057543,13292291557229677303502491800024969479893454820725):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q5
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B0
def s0:Vec:=capsFixture 0 0 6 0 0
def s1:Vec:=capsFixture 0 0 6 1 0
def d1:Vec:=capsFixture 0 0 6 1 1
def t1:Vec:=capsFixture 0 0 6 1 2
def s2:Vec:=capsFixture 0 0 6 2 0
def d2:Vec:=capsFixture 0 0 6 2 1
def t2:Vec:=capsFixture 0 0 6 2 2
def s3:Vec:=capsFixture 0 0 6 3 0
def d3:Vec:=capsFixture 0 0 6 3 1
def t3:Vec:=capsFixture 0 0 6 3 2
def s4:Vec:=capsFixture 0 0 6 4 0
def d4:Vec:=capsFixture 0 0 6 4 1
def t4:Vec:=capsFixture 0 0 6 4 2
def s5:Vec:=capsFixture 0 0 6 5 0
def d5:Vec:=capsFixture 0 0 6 5 1
def t5:Vec:=capsFixture 0 0 6 5 2
def s6:Vec:=capsFixture 0 0 6 6 0
def d6:Vec:=capsFixture 0 0 6 6 1
def t6:Vec:=capsFixture 0 0 6 6 2
def s7:Vec:=capsFixture 0 0 6 7 0
def d7:Vec:=capsFixture 0 0 6 7 1
def t7:Vec:=capsFixture 0 0 6 7 2
def s8:Vec:=capsFixture 0 0 6 8 0
def d8:Vec:=capsFixture 0 0 6 8 1
def t8:Vec:=capsFixture 0 0 6 8 2
def s9:Vec:=capsFixture 0 0 6 9 0
def d9:Vec:=capsFixture 0 0 6 9 1
def t9:Vec:=capsFixture 0 0 6 9 2
def s10:Vec:=capsFixture 0 0 6 10 0
def d10:Vec:=capsFixture 0 0 6 10 1
def t10:Vec:=capsFixture 0 0 6 10 2
def s11:Vec:=capsFixture 0 0 6 11 0
def d11:Vec:=capsFixture 0 0 6 11 1
def t11:Vec:=capsFixture 0 0 6 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q6B0.s0 PEnds0J11.ends i
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.startCheck PTrace0Q6B0.s0 PEnds0J11.ends i=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 6 i (Stream.powers 6) PTrace0Q6B0.s0 PTrace0Q6B0.d1 PTrace0Q6B0.t1 PTrace0Q6B0.s1 (Bank0J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.singleCheck 6 i (Stream.powers 6) PTrace0Q6B0.s0 PTrace0Q6B0.d1 PTrace0Q6B0.t1 PTrace0Q6B0.s1 (Bank0J10.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 6 i (Stream.powers 6) PTrace0Q6B0.s1 PTrace0Q6B0.d2 PTrace0Q6B0.t2 PTrace0Q6B0.s2 (Bank0J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.singleCheck 6 i (Stream.powers 6) PTrace0Q6B0.s1 PTrace0Q6B0.d2 PTrace0Q6B0.t2 PTrace0Q6B0.s2 (Bank0J9.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 6 i (Stream.powers 6) PTrace0Q6B0.s2 PTrace0Q6B0.d3 PTrace0Q6B0.t3 PTrace0Q6B0.s3 (Bank0J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.singleCheck 6 i (Stream.powers 6) PTrace0Q6B0.s2 PTrace0Q6B0.d3 PTrace0Q6B0.t3 PTrace0Q6B0.s3 (Bank0J8.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 6 i (Stream.powers 6) PTrace0Q6B0.s3 PTrace0Q6B0.d4 PTrace0Q6B0.t4 PTrace0Q6B0.s4 (Bank0J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.singleCheck 6 i (Stream.powers 6) PTrace0Q6B0.s3 PTrace0Q6B0.d4 PTrace0Q6B0.t4 PTrace0Q6B0.s4 (Bank0J7.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 6 i (Stream.powers 6) PTrace0Q6B0.s4 PTrace0Q6B0.d5 PTrace0Q6B0.t5 PTrace0Q6B0.s5 (Bank0J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.singleCheck 6 i (Stream.powers 6) PTrace0Q6B0.s4 PTrace0Q6B0.d5 PTrace0Q6B0.t5 PTrace0Q6B0.s5 (Bank0J6.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 6 i (Stream.powers 6) PTrace0Q6B0.s5 PTrace0Q6B0.d6 PTrace0Q6B0.t6 PTrace0Q6B0.s6 (Bank0J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.singleCheck 6 i (Stream.powers 6) PTrace0Q6B0.s5 PTrace0Q6B0.d6 PTrace0Q6B0.t6 PTrace0Q6B0.s6 (Bank0J5.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 6 i (Stream.powers 6) PTrace0Q6B0.s6 PTrace0Q6B0.d7 PTrace0Q6B0.t7 PTrace0Q6B0.s7 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.singleCheck 6 i (Stream.powers 6) PTrace0Q6B0.s6 PTrace0Q6B0.d7 PTrace0Q6B0.t7 PTrace0Q6B0.s7 (Bank0J4.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 6 i (Stream.powers 6) PTrace0Q6B0.s7 PTrace0Q6B0.d8 PTrace0Q6B0.t8 PTrace0Q6B0.s8 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.singleCheck 6 i (Stream.powers 6) PTrace0Q6B0.s7 PTrace0Q6B0.d8 PTrace0Q6B0.t8 PTrace0Q6B0.s8 (Bank0J3.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 6 i (Stream.powers 6) PTrace0Q6B0.s8 PTrace0Q6B0.d9 PTrace0Q6B0.t9 PTrace0Q6B0.s9 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.singleCheck 6 i (Stream.powers 6) PTrace0Q6B0.s8 PTrace0Q6B0.d9 PTrace0Q6B0.t9 PTrace0Q6B0.s9 (Bank0J2.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 6 i (Stream.powers 6) PTrace0Q6B0.s9 PTrace0Q6B0.d10 PTrace0Q6B0.t10 PTrace0Q6B0.s10 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.singleCheck 6 i (Stream.powers 6) PTrace0Q6B0.s9 PTrace0Q6B0.d10 PTrace0Q6B0.t10 PTrace0Q6B0.s10 (Bank0J1.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 6 i (Stream.powers 6) PTrace0Q6B0.s10 PTrace0Q6B0.d11 PTrace0Q6B0.t11 PTrace0Q6B0.s11 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.singleCheck 6 i (Stream.powers 6) PTrace0Q6B0.s10 PTrace0Q6B0.d11 PTrace0Q6B0.t11 PTrace0Q6B0.s11 (Bank0J0.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B1
def s0:Vec:=capsFixture 0 1 6 0 0
def s1:Vec:=capsFixture 0 1 6 1 0
def d1:Vec:=capsFixture 0 1 6 1 1
def t1:Vec:=capsFixture 0 1 6 1 2
def s2:Vec:=capsFixture 0 1 6 2 0
def d2:Vec:=capsFixture 0 1 6 2 1
def t2:Vec:=capsFixture 0 1 6 2 2
def s3:Vec:=capsFixture 0 1 6 3 0
def d3:Vec:=capsFixture 0 1 6 3 1
def t3:Vec:=capsFixture 0 1 6 3 2
def s4:Vec:=capsFixture 0 1 6 4 0
def d4:Vec:=capsFixture 0 1 6 4 1
def t4:Vec:=capsFixture 0 1 6 4 2
def s5:Vec:=capsFixture 0 1 6 5 0
def d5:Vec:=capsFixture 0 1 6 5 1
def t5:Vec:=capsFixture 0 1 6 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q6B1.s0 PEnds0J5.ends i
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.startCheck PTrace0Q6B1.s0 PEnds0J5.ends i=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 6 i (Stream.powers 6) PTrace0Q6B1.s0 PTrace0Q6B1.d1 PTrace0Q6B1.t1 PTrace0Q6B1.s1 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.singleCheck 6 i (Stream.powers 6) PTrace0Q6B1.s0 PTrace0Q6B1.d1 PTrace0Q6B1.t1 PTrace0Q6B1.s1 (Bank0J4.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 6 i (Stream.powers 6) PTrace0Q6B1.s1 PTrace0Q6B1.d2 PTrace0Q6B1.t2 PTrace0Q6B1.s2 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.singleCheck 6 i (Stream.powers 6) PTrace0Q6B1.s1 PTrace0Q6B1.d2 PTrace0Q6B1.t2 PTrace0Q6B1.s2 (Bank0J3.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 6 i (Stream.powers 6) PTrace0Q6B1.s2 PTrace0Q6B1.d3 PTrace0Q6B1.t3 PTrace0Q6B1.s3 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.singleCheck 6 i (Stream.powers 6) PTrace0Q6B1.s2 PTrace0Q6B1.d3 PTrace0Q6B1.t3 PTrace0Q6B1.s3 (Bank0J2.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 6 i (Stream.powers 6) PTrace0Q6B1.s3 PTrace0Q6B1.d4 PTrace0Q6B1.t4 PTrace0Q6B1.s4 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.singleCheck 6 i (Stream.powers 6) PTrace0Q6B1.s3 PTrace0Q6B1.d4 PTrace0Q6B1.t4 PTrace0Q6B1.s4 (Bank0J1.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 6 i (Stream.powers 6) PTrace0Q6B1.s4 PTrace0Q6B1.d5 PTrace0Q6B1.t5 PTrace0Q6B1.s5 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.singleCheck 6 i (Stream.powers 6) PTrace0Q6B1.s4 PTrace0Q6B1.d5 PTrace0Q6B1.t5 PTrace0Q6B1.s5 (Bank0J0.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q6B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q6
theorem values:(Stream.cost 8 6 PTrace0Q6B0.s11,Stream.cost 16 6 PTrace0Q6B0.s5,Stream.cost 8 6 PTrace0Q6B1.s5)=(44394423593115042253529363620553,28064090457654087485848912603186682919864501516319,31775781951958750527423471389118670479435678565783):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q6
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B0
def s0:Vec:=capsFixture 0 0 7 0 0
def s1:Vec:=capsFixture 0 0 7 1 0
def d1:Vec:=capsFixture 0 0 7 1 1
def t1:Vec:=capsFixture 0 0 7 1 2
def s2:Vec:=capsFixture 0 0 7 2 0
def d2:Vec:=capsFixture 0 0 7 2 1
def t2:Vec:=capsFixture 0 0 7 2 2
def s3:Vec:=capsFixture 0 0 7 3 0
def d3:Vec:=capsFixture 0 0 7 3 1
def t3:Vec:=capsFixture 0 0 7 3 2
def s4:Vec:=capsFixture 0 0 7 4 0
def d4:Vec:=capsFixture 0 0 7 4 1
def t4:Vec:=capsFixture 0 0 7 4 2
def s5:Vec:=capsFixture 0 0 7 5 0
def d5:Vec:=capsFixture 0 0 7 5 1
def t5:Vec:=capsFixture 0 0 7 5 2
def s6:Vec:=capsFixture 0 0 7 6 0
def d6:Vec:=capsFixture 0 0 7 6 1
def t6:Vec:=capsFixture 0 0 7 6 2
def s7:Vec:=capsFixture 0 0 7 7 0
def d7:Vec:=capsFixture 0 0 7 7 1
def t7:Vec:=capsFixture 0 0 7 7 2
def s8:Vec:=capsFixture 0 0 7 8 0
def d8:Vec:=capsFixture 0 0 7 8 1
def t8:Vec:=capsFixture 0 0 7 8 2
def s9:Vec:=capsFixture 0 0 7 9 0
def d9:Vec:=capsFixture 0 0 7 9 1
def t9:Vec:=capsFixture 0 0 7 9 2
def s10:Vec:=capsFixture 0 0 7 10 0
def d10:Vec:=capsFixture 0 0 7 10 1
def t10:Vec:=capsFixture 0 0 7 10 2
def s11:Vec:=capsFixture 0 0 7 11 0
def d11:Vec:=capsFixture 0 0 7 11 1
def t11:Vec:=capsFixture 0 0 7 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q7B0.s0 PEnds0J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.startCheck PTrace0Q7B0.s0 PEnds0J11.ends i=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 7 i (Stream.powers 7) PTrace0Q7B0.s0 PTrace0Q7B0.d1 PTrace0Q7B0.t1 PTrace0Q7B0.s1 (Bank0J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.singleCheck 7 i (Stream.powers 7) PTrace0Q7B0.s0 PTrace0Q7B0.d1 PTrace0Q7B0.t1 PTrace0Q7B0.s1 (Bank0J10.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 7 i (Stream.powers 7) PTrace0Q7B0.s1 PTrace0Q7B0.d2 PTrace0Q7B0.t2 PTrace0Q7B0.s2 (Bank0J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.singleCheck 7 i (Stream.powers 7) PTrace0Q7B0.s1 PTrace0Q7B0.d2 PTrace0Q7B0.t2 PTrace0Q7B0.s2 (Bank0J9.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 7 i (Stream.powers 7) PTrace0Q7B0.s2 PTrace0Q7B0.d3 PTrace0Q7B0.t3 PTrace0Q7B0.s3 (Bank0J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.singleCheck 7 i (Stream.powers 7) PTrace0Q7B0.s2 PTrace0Q7B0.d3 PTrace0Q7B0.t3 PTrace0Q7B0.s3 (Bank0J8.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 7 i (Stream.powers 7) PTrace0Q7B0.s3 PTrace0Q7B0.d4 PTrace0Q7B0.t4 PTrace0Q7B0.s4 (Bank0J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.singleCheck 7 i (Stream.powers 7) PTrace0Q7B0.s3 PTrace0Q7B0.d4 PTrace0Q7B0.t4 PTrace0Q7B0.s4 (Bank0J7.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 7 i (Stream.powers 7) PTrace0Q7B0.s4 PTrace0Q7B0.d5 PTrace0Q7B0.t5 PTrace0Q7B0.s5 (Bank0J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.singleCheck 7 i (Stream.powers 7) PTrace0Q7B0.s4 PTrace0Q7B0.d5 PTrace0Q7B0.t5 PTrace0Q7B0.s5 (Bank0J6.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 7 i (Stream.powers 7) PTrace0Q7B0.s5 PTrace0Q7B0.d6 PTrace0Q7B0.t6 PTrace0Q7B0.s6 (Bank0J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.singleCheck 7 i (Stream.powers 7) PTrace0Q7B0.s5 PTrace0Q7B0.d6 PTrace0Q7B0.t6 PTrace0Q7B0.s6 (Bank0J5.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 7 i (Stream.powers 7) PTrace0Q7B0.s6 PTrace0Q7B0.d7 PTrace0Q7B0.t7 PTrace0Q7B0.s7 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.singleCheck 7 i (Stream.powers 7) PTrace0Q7B0.s6 PTrace0Q7B0.d7 PTrace0Q7B0.t7 PTrace0Q7B0.s7 (Bank0J4.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 7 i (Stream.powers 7) PTrace0Q7B0.s7 PTrace0Q7B0.d8 PTrace0Q7B0.t8 PTrace0Q7B0.s8 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.singleCheck 7 i (Stream.powers 7) PTrace0Q7B0.s7 PTrace0Q7B0.d8 PTrace0Q7B0.t8 PTrace0Q7B0.s8 (Bank0J3.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 7 i (Stream.powers 7) PTrace0Q7B0.s8 PTrace0Q7B0.d9 PTrace0Q7B0.t9 PTrace0Q7B0.s9 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.singleCheck 7 i (Stream.powers 7) PTrace0Q7B0.s8 PTrace0Q7B0.d9 PTrace0Q7B0.t9 PTrace0Q7B0.s9 (Bank0J2.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 7 i (Stream.powers 7) PTrace0Q7B0.s9 PTrace0Q7B0.d10 PTrace0Q7B0.t10 PTrace0Q7B0.s10 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.singleCheck 7 i (Stream.powers 7) PTrace0Q7B0.s9 PTrace0Q7B0.d10 PTrace0Q7B0.t10 PTrace0Q7B0.s10 (Bank0J1.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 7 i (Stream.powers 7) PTrace0Q7B0.s10 PTrace0Q7B0.d11 PTrace0Q7B0.t11 PTrace0Q7B0.s11 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.singleCheck 7 i (Stream.powers 7) PTrace0Q7B0.s10 PTrace0Q7B0.d11 PTrace0Q7B0.t11 PTrace0Q7B0.s11 (Bank0J0.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B1
def s0:Vec:=capsFixture 0 1 7 0 0
def s1:Vec:=capsFixture 0 1 7 1 0
def d1:Vec:=capsFixture 0 1 7 1 1
def t1:Vec:=capsFixture 0 1 7 1 2
def s2:Vec:=capsFixture 0 1 7 2 0
def d2:Vec:=capsFixture 0 1 7 2 1
def t2:Vec:=capsFixture 0 1 7 2 2
def s3:Vec:=capsFixture 0 1 7 3 0
def d3:Vec:=capsFixture 0 1 7 3 1
def t3:Vec:=capsFixture 0 1 7 3 2
def s4:Vec:=capsFixture 0 1 7 4 0
def d4:Vec:=capsFixture 0 1 7 4 1
def t4:Vec:=capsFixture 0 1 7 4 2
def s5:Vec:=capsFixture 0 1 7 5 0
def d5:Vec:=capsFixture 0 1 7 5 1
def t5:Vec:=capsFixture 0 1 7 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q7B1.s0 PEnds0J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.startCheck PTrace0Q7B1.s0 PEnds0J5.ends i=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 7 i (Stream.powers 7) PTrace0Q7B1.s0 PTrace0Q7B1.d1 PTrace0Q7B1.t1 PTrace0Q7B1.s1 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.singleCheck 7 i (Stream.powers 7) PTrace0Q7B1.s0 PTrace0Q7B1.d1 PTrace0Q7B1.t1 PTrace0Q7B1.s1 (Bank0J4.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 7 i (Stream.powers 7) PTrace0Q7B1.s1 PTrace0Q7B1.d2 PTrace0Q7B1.t2 PTrace0Q7B1.s2 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.singleCheck 7 i (Stream.powers 7) PTrace0Q7B1.s1 PTrace0Q7B1.d2 PTrace0Q7B1.t2 PTrace0Q7B1.s2 (Bank0J3.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 7 i (Stream.powers 7) PTrace0Q7B1.s2 PTrace0Q7B1.d3 PTrace0Q7B1.t3 PTrace0Q7B1.s3 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.singleCheck 7 i (Stream.powers 7) PTrace0Q7B1.s2 PTrace0Q7B1.d3 PTrace0Q7B1.t3 PTrace0Q7B1.s3 (Bank0J2.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 7 i (Stream.powers 7) PTrace0Q7B1.s3 PTrace0Q7B1.d4 PTrace0Q7B1.t4 PTrace0Q7B1.s4 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.singleCheck 7 i (Stream.powers 7) PTrace0Q7B1.s3 PTrace0Q7B1.d4 PTrace0Q7B1.t4 PTrace0Q7B1.s4 (Bank0J1.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 7 i (Stream.powers 7) PTrace0Q7B1.s4 PTrace0Q7B1.d5 PTrace0Q7B1.t5 PTrace0Q7B1.s5 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.singleCheck 7 i (Stream.powers 7) PTrace0Q7B1.s4 PTrace0Q7B1.d5 PTrace0Q7B1.t5 PTrace0Q7B1.s5 (Bank0J0.cols.getD i #[])=true:=Stream.within block0 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q7B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q7
theorem values:(Stream.cost 8 7 PTrace0Q7B0.s11,Stream.cost 16 7 PTrace0Q7B0.s5,Stream.cost 8 7 PTrace0Q7B1.s5)=(158705165756916484213199325747788,58509849536404751983977371436888258500505967977244,68144758079810715633952051327528487997517068767917):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q7
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B0
def s0:Vec:=capsFixture 0 0 8 0 0
def s1:Vec:=capsFixture 0 0 8 1 0
def d1:Vec:=capsFixture 0 0 8 1 1
def t1:Vec:=capsFixture 0 0 8 1 2
def s2:Vec:=capsFixture 0 0 8 2 0
def d2:Vec:=capsFixture 0 0 8 2 1
def t2:Vec:=capsFixture 0 0 8 2 2
def s3:Vec:=capsFixture 0 0 8 3 0
def d3:Vec:=capsFixture 0 0 8 3 1
def t3:Vec:=capsFixture 0 0 8 3 2
def s4:Vec:=capsFixture 0 0 8 4 0
def d4:Vec:=capsFixture 0 0 8 4 1
def t4:Vec:=capsFixture 0 0 8 4 2
def s5:Vec:=capsFixture 0 0 8 5 0
def d5:Vec:=capsFixture 0 0 8 5 1
def t5:Vec:=capsFixture 0 0 8 5 2
def s6:Vec:=capsFixture 0 0 8 6 0
def d6:Vec:=capsFixture 0 0 8 6 1
def t6:Vec:=capsFixture 0 0 8 6 2
def s7:Vec:=capsFixture 0 0 8 7 0
def d7:Vec:=capsFixture 0 0 8 7 1
def t7:Vec:=capsFixture 0 0 8 7 2
def s8:Vec:=capsFixture 0 0 8 8 0
def d8:Vec:=capsFixture 0 0 8 8 1
def t8:Vec:=capsFixture 0 0 8 8 2
def s9:Vec:=capsFixture 0 0 8 9 0
def d9:Vec:=capsFixture 0 0 8 9 1
def t9:Vec:=capsFixture 0 0 8 9 2
def s10:Vec:=capsFixture 0 0 8 10 0
def d10:Vec:=capsFixture 0 0 8 10 1
def t10:Vec:=capsFixture 0 0 8 10 2
def s11:Vec:=capsFixture 0 0 8 11 0
def d11:Vec:=capsFixture 0 0 8 11 1
def t11:Vec:=capsFixture 0 0 8 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q8B0.s0 PEnds0J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.startCheck PTrace0Q8B0.s0 PEnds0J11.ends i=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 8 i (Stream.powers 8) PTrace0Q8B0.s0 PTrace0Q8B0.d1 PTrace0Q8B0.t1 PTrace0Q8B0.s1 (Bank0J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.singleCheck 8 i (Stream.powers 8) PTrace0Q8B0.s0 PTrace0Q8B0.d1 PTrace0Q8B0.t1 PTrace0Q8B0.s1 (Bank0J10.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 8 i (Stream.powers 8) PTrace0Q8B0.s1 PTrace0Q8B0.d2 PTrace0Q8B0.t2 PTrace0Q8B0.s2 (Bank0J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.singleCheck 8 i (Stream.powers 8) PTrace0Q8B0.s1 PTrace0Q8B0.d2 PTrace0Q8B0.t2 PTrace0Q8B0.s2 (Bank0J9.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 8 i (Stream.powers 8) PTrace0Q8B0.s2 PTrace0Q8B0.d3 PTrace0Q8B0.t3 PTrace0Q8B0.s3 (Bank0J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.singleCheck 8 i (Stream.powers 8) PTrace0Q8B0.s2 PTrace0Q8B0.d3 PTrace0Q8B0.t3 PTrace0Q8B0.s3 (Bank0J8.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 8 i (Stream.powers 8) PTrace0Q8B0.s3 PTrace0Q8B0.d4 PTrace0Q8B0.t4 PTrace0Q8B0.s4 (Bank0J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.singleCheck 8 i (Stream.powers 8) PTrace0Q8B0.s3 PTrace0Q8B0.d4 PTrace0Q8B0.t4 PTrace0Q8B0.s4 (Bank0J7.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 8 i (Stream.powers 8) PTrace0Q8B0.s4 PTrace0Q8B0.d5 PTrace0Q8B0.t5 PTrace0Q8B0.s5 (Bank0J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.singleCheck 8 i (Stream.powers 8) PTrace0Q8B0.s4 PTrace0Q8B0.d5 PTrace0Q8B0.t5 PTrace0Q8B0.s5 (Bank0J6.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 8 i (Stream.powers 8) PTrace0Q8B0.s5 PTrace0Q8B0.d6 PTrace0Q8B0.t6 PTrace0Q8B0.s6 (Bank0J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.singleCheck 8 i (Stream.powers 8) PTrace0Q8B0.s5 PTrace0Q8B0.d6 PTrace0Q8B0.t6 PTrace0Q8B0.s6 (Bank0J5.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 8 i (Stream.powers 8) PTrace0Q8B0.s6 PTrace0Q8B0.d7 PTrace0Q8B0.t7 PTrace0Q8B0.s7 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.singleCheck 8 i (Stream.powers 8) PTrace0Q8B0.s6 PTrace0Q8B0.d7 PTrace0Q8B0.t7 PTrace0Q8B0.s7 (Bank0J4.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 8 i (Stream.powers 8) PTrace0Q8B0.s7 PTrace0Q8B0.d8 PTrace0Q8B0.t8 PTrace0Q8B0.s8 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.singleCheck 8 i (Stream.powers 8) PTrace0Q8B0.s7 PTrace0Q8B0.d8 PTrace0Q8B0.t8 PTrace0Q8B0.s8 (Bank0J3.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 8 i (Stream.powers 8) PTrace0Q8B0.s8 PTrace0Q8B0.d9 PTrace0Q8B0.t9 PTrace0Q8B0.s9 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.singleCheck 8 i (Stream.powers 8) PTrace0Q8B0.s8 PTrace0Q8B0.d9 PTrace0Q8B0.t9 PTrace0Q8B0.s9 (Bank0J2.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 8 i (Stream.powers 8) PTrace0Q8B0.s9 PTrace0Q8B0.d10 PTrace0Q8B0.t10 PTrace0Q8B0.s10 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.singleCheck 8 i (Stream.powers 8) PTrace0Q8B0.s9 PTrace0Q8B0.d10 PTrace0Q8B0.t10 PTrace0Q8B0.s10 (Bank0J1.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 8 i (Stream.powers 8) PTrace0Q8B0.s10 PTrace0Q8B0.d11 PTrace0Q8B0.t11 PTrace0Q8B0.s11 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.singleCheck 8 i (Stream.powers 8) PTrace0Q8B0.s10 PTrace0Q8B0.d11 PTrace0Q8B0.t11 PTrace0Q8B0.s11 (Bank0J0.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B1
def s0:Vec:=capsFixture 0 1 8 0 0
def s1:Vec:=capsFixture 0 1 8 1 0
def d1:Vec:=capsFixture 0 1 8 1 1
def t1:Vec:=capsFixture 0 1 8 1 2
def s2:Vec:=capsFixture 0 1 8 2 0
def d2:Vec:=capsFixture 0 1 8 2 1
def t2:Vec:=capsFixture 0 1 8 2 2
def s3:Vec:=capsFixture 0 1 8 3 0
def d3:Vec:=capsFixture 0 1 8 3 1
def t3:Vec:=capsFixture 0 1 8 3 2
def s4:Vec:=capsFixture 0 1 8 4 0
def d4:Vec:=capsFixture 0 1 8 4 1
def t4:Vec:=capsFixture 0 1 8 4 2
def s5:Vec:=capsFixture 0 1 8 5 0
def d5:Vec:=capsFixture 0 1 8 5 1
def t5:Vec:=capsFixture 0 1 8 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q8B1.s0 PEnds0J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.startCheck PTrace0Q8B1.s0 PEnds0J5.ends i=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 8 i (Stream.powers 8) PTrace0Q8B1.s0 PTrace0Q8B1.d1 PTrace0Q8B1.t1 PTrace0Q8B1.s1 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.singleCheck 8 i (Stream.powers 8) PTrace0Q8B1.s0 PTrace0Q8B1.d1 PTrace0Q8B1.t1 PTrace0Q8B1.s1 (Bank0J4.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 8 i (Stream.powers 8) PTrace0Q8B1.s1 PTrace0Q8B1.d2 PTrace0Q8B1.t2 PTrace0Q8B1.s2 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.singleCheck 8 i (Stream.powers 8) PTrace0Q8B1.s1 PTrace0Q8B1.d2 PTrace0Q8B1.t2 PTrace0Q8B1.s2 (Bank0J3.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 8 i (Stream.powers 8) PTrace0Q8B1.s2 PTrace0Q8B1.d3 PTrace0Q8B1.t3 PTrace0Q8B1.s3 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.singleCheck 8 i (Stream.powers 8) PTrace0Q8B1.s2 PTrace0Q8B1.d3 PTrace0Q8B1.t3 PTrace0Q8B1.s3 (Bank0J2.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 8 i (Stream.powers 8) PTrace0Q8B1.s3 PTrace0Q8B1.d4 PTrace0Q8B1.t4 PTrace0Q8B1.s4 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.singleCheck 8 i (Stream.powers 8) PTrace0Q8B1.s3 PTrace0Q8B1.d4 PTrace0Q8B1.t4 PTrace0Q8B1.s4 (Bank0J1.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 8 i (Stream.powers 8) PTrace0Q8B1.s4 PTrace0Q8B1.d5 PTrace0Q8B1.t5 PTrace0Q8B1.s5 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.singleCheck 8 i (Stream.powers 8) PTrace0Q8B1.s4 PTrace0Q8B1.d5 PTrace0Q8B1.t5 PTrace0Q8B1.s5 (Bank0J0.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q8B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q8
theorem values:(Stream.cost 8 8 PTrace0Q8B0.s11,Stream.cost 16 8 PTrace0Q8B0.s5,Stream.cost 8 8 PTrace0Q8B1.s5)=(503086961323608738966655371570995,112983596145446001246256537588550843748520568546288,134733980425599108439971349241709780235273601081504):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q8
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B0
def s0:Vec:=capsFixture 0 0 9 0 0
def s1:Vec:=capsFixture 0 0 9 1 0
def d1:Vec:=capsFixture 0 0 9 1 1
def t1:Vec:=capsFixture 0 0 9 1 2
def s2:Vec:=capsFixture 0 0 9 2 0
def d2:Vec:=capsFixture 0 0 9 2 1
def t2:Vec:=capsFixture 0 0 9 2 2
def s3:Vec:=capsFixture 0 0 9 3 0
def d3:Vec:=capsFixture 0 0 9 3 1
def t3:Vec:=capsFixture 0 0 9 3 2
def s4:Vec:=capsFixture 0 0 9 4 0
def d4:Vec:=capsFixture 0 0 9 4 1
def t4:Vec:=capsFixture 0 0 9 4 2
def s5:Vec:=capsFixture 0 0 9 5 0
def d5:Vec:=capsFixture 0 0 9 5 1
def t5:Vec:=capsFixture 0 0 9 5 2
def s6:Vec:=capsFixture 0 0 9 6 0
def d6:Vec:=capsFixture 0 0 9 6 1
def t6:Vec:=capsFixture 0 0 9 6 2
def s7:Vec:=capsFixture 0 0 9 7 0
def d7:Vec:=capsFixture 0 0 9 7 1
def t7:Vec:=capsFixture 0 0 9 7 2
def s8:Vec:=capsFixture 0 0 9 8 0
def d8:Vec:=capsFixture 0 0 9 8 1
def t8:Vec:=capsFixture 0 0 9 8 2
def s9:Vec:=capsFixture 0 0 9 9 0
def d9:Vec:=capsFixture 0 0 9 9 1
def t9:Vec:=capsFixture 0 0 9 9 2
def s10:Vec:=capsFixture 0 0 9 10 0
def d10:Vec:=capsFixture 0 0 9 10 1
def t10:Vec:=capsFixture 0 0 9 10 2
def s11:Vec:=capsFixture 0 0 9 11 0
def d11:Vec:=capsFixture 0 0 9 11 1
def t11:Vec:=capsFixture 0 0 9 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q9B0.s0 PEnds0J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.startCheck PTrace0Q9B0.s0 PEnds0J11.ends i=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 9 i (Stream.powers 9) PTrace0Q9B0.s0 PTrace0Q9B0.d1 PTrace0Q9B0.t1 PTrace0Q9B0.s1 (Bank0J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.singleCheck 9 i (Stream.powers 9) PTrace0Q9B0.s0 PTrace0Q9B0.d1 PTrace0Q9B0.t1 PTrace0Q9B0.s1 (Bank0J10.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 9 i (Stream.powers 9) PTrace0Q9B0.s1 PTrace0Q9B0.d2 PTrace0Q9B0.t2 PTrace0Q9B0.s2 (Bank0J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.singleCheck 9 i (Stream.powers 9) PTrace0Q9B0.s1 PTrace0Q9B0.d2 PTrace0Q9B0.t2 PTrace0Q9B0.s2 (Bank0J9.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 9 i (Stream.powers 9) PTrace0Q9B0.s2 PTrace0Q9B0.d3 PTrace0Q9B0.t3 PTrace0Q9B0.s3 (Bank0J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.singleCheck 9 i (Stream.powers 9) PTrace0Q9B0.s2 PTrace0Q9B0.d3 PTrace0Q9B0.t3 PTrace0Q9B0.s3 (Bank0J8.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 9 i (Stream.powers 9) PTrace0Q9B0.s3 PTrace0Q9B0.d4 PTrace0Q9B0.t4 PTrace0Q9B0.s4 (Bank0J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.singleCheck 9 i (Stream.powers 9) PTrace0Q9B0.s3 PTrace0Q9B0.d4 PTrace0Q9B0.t4 PTrace0Q9B0.s4 (Bank0J7.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 9 i (Stream.powers 9) PTrace0Q9B0.s4 PTrace0Q9B0.d5 PTrace0Q9B0.t5 PTrace0Q9B0.s5 (Bank0J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.singleCheck 9 i (Stream.powers 9) PTrace0Q9B0.s4 PTrace0Q9B0.d5 PTrace0Q9B0.t5 PTrace0Q9B0.s5 (Bank0J6.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 9 i (Stream.powers 9) PTrace0Q9B0.s5 PTrace0Q9B0.d6 PTrace0Q9B0.t6 PTrace0Q9B0.s6 (Bank0J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.singleCheck 9 i (Stream.powers 9) PTrace0Q9B0.s5 PTrace0Q9B0.d6 PTrace0Q9B0.t6 PTrace0Q9B0.s6 (Bank0J5.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 9 i (Stream.powers 9) PTrace0Q9B0.s6 PTrace0Q9B0.d7 PTrace0Q9B0.t7 PTrace0Q9B0.s7 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.singleCheck 9 i (Stream.powers 9) PTrace0Q9B0.s6 PTrace0Q9B0.d7 PTrace0Q9B0.t7 PTrace0Q9B0.s7 (Bank0J4.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 9 i (Stream.powers 9) PTrace0Q9B0.s7 PTrace0Q9B0.d8 PTrace0Q9B0.t8 PTrace0Q9B0.s8 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.singleCheck 9 i (Stream.powers 9) PTrace0Q9B0.s7 PTrace0Q9B0.d8 PTrace0Q9B0.t8 PTrace0Q9B0.s8 (Bank0J3.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 9 i (Stream.powers 9) PTrace0Q9B0.s8 PTrace0Q9B0.d9 PTrace0Q9B0.t9 PTrace0Q9B0.s9 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.singleCheck 9 i (Stream.powers 9) PTrace0Q9B0.s8 PTrace0Q9B0.d9 PTrace0Q9B0.t9 PTrace0Q9B0.s9 (Bank0J2.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 9 i (Stream.powers 9) PTrace0Q9B0.s9 PTrace0Q9B0.d10 PTrace0Q9B0.t10 PTrace0Q9B0.s10 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.singleCheck 9 i (Stream.powers 9) PTrace0Q9B0.s9 PTrace0Q9B0.d10 PTrace0Q9B0.t10 PTrace0Q9B0.s10 (Bank0J1.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 9 i (Stream.powers 9) PTrace0Q9B0.s10 PTrace0Q9B0.d11 PTrace0Q9B0.t11 PTrace0Q9B0.s11 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.singleCheck 9 i (Stream.powers 9) PTrace0Q9B0.s10 PTrace0Q9B0.d11 PTrace0Q9B0.t11 PTrace0Q9B0.s11 (Bank0J0.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B1
def s0:Vec:=capsFixture 0 1 9 0 0
def s1:Vec:=capsFixture 0 1 9 1 0
def d1:Vec:=capsFixture 0 1 9 1 1
def t1:Vec:=capsFixture 0 1 9 1 2
def s2:Vec:=capsFixture 0 1 9 2 0
def d2:Vec:=capsFixture 0 1 9 2 1
def t2:Vec:=capsFixture 0 1 9 2 2
def s3:Vec:=capsFixture 0 1 9 3 0
def d3:Vec:=capsFixture 0 1 9 3 1
def t3:Vec:=capsFixture 0 1 9 3 2
def s4:Vec:=capsFixture 0 1 9 4 0
def d4:Vec:=capsFixture 0 1 9 4 1
def t4:Vec:=capsFixture 0 1 9 4 2
def s5:Vec:=capsFixture 0 1 9 5 0
def d5:Vec:=capsFixture 0 1 9 5 1
def t5:Vec:=capsFixture 0 1 9 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q9B1.s0 PEnds0J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.startCheck PTrace0Q9B1.s0 PEnds0J5.ends i=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 9 i (Stream.powers 9) PTrace0Q9B1.s0 PTrace0Q9B1.d1 PTrace0Q9B1.t1 PTrace0Q9B1.s1 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.singleCheck 9 i (Stream.powers 9) PTrace0Q9B1.s0 PTrace0Q9B1.d1 PTrace0Q9B1.t1 PTrace0Q9B1.s1 (Bank0J4.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 9 i (Stream.powers 9) PTrace0Q9B1.s1 PTrace0Q9B1.d2 PTrace0Q9B1.t2 PTrace0Q9B1.s2 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.singleCheck 9 i (Stream.powers 9) PTrace0Q9B1.s1 PTrace0Q9B1.d2 PTrace0Q9B1.t2 PTrace0Q9B1.s2 (Bank0J3.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 9 i (Stream.powers 9) PTrace0Q9B1.s2 PTrace0Q9B1.d3 PTrace0Q9B1.t3 PTrace0Q9B1.s3 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.singleCheck 9 i (Stream.powers 9) PTrace0Q9B1.s2 PTrace0Q9B1.d3 PTrace0Q9B1.t3 PTrace0Q9B1.s3 (Bank0J2.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 9 i (Stream.powers 9) PTrace0Q9B1.s3 PTrace0Q9B1.d4 PTrace0Q9B1.t4 PTrace0Q9B1.s4 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.singleCheck 9 i (Stream.powers 9) PTrace0Q9B1.s3 PTrace0Q9B1.d4 PTrace0Q9B1.t4 PTrace0Q9B1.s4 (Bank0J1.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 9 i (Stream.powers 9) PTrace0Q9B1.s4 PTrace0Q9B1.d5 PTrace0Q9B1.t5 PTrace0Q9B1.s5 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.singleCheck 9 i (Stream.powers 9) PTrace0Q9B1.s4 PTrace0Q9B1.d5 PTrace0Q9B1.t5 PTrace0Q9B1.s5 (Bank0J0.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q9B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q9
theorem values:(Stream.cost 8 9 PTrace0Q9B0.s11,Stream.cost 16 9 PTrace0Q9B0.s5,Stream.cost 8 9 PTrace0Q9B1.s5)=(1449428148197835069042521111444968,205500743770332797466856127825506732979014015494847,249981942127119335670094011892143601250983997616440):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q9
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B0
def s0:Vec:=capsFixture 1 0 10 0 0
def s1:Vec:=capsFixture 1 0 10 1 0
def d1:Vec:=capsFixture 1 0 10 1 1
def t1:Vec:=capsFixture 1 0 10 1 2
def s2:Vec:=capsFixture 1 0 10 2 0
def d2:Vec:=capsFixture 1 0 10 2 1
def t2:Vec:=capsFixture 1 0 10 2 2
def s3:Vec:=capsFixture 1 0 10 3 0
def d3:Vec:=capsFixture 1 0 10 3 1
def t3:Vec:=capsFixture 1 0 10 3 2
def s4:Vec:=capsFixture 1 0 10 4 0
def d4:Vec:=capsFixture 1 0 10 4 1
def t4:Vec:=capsFixture 1 0 10 4 2
def s5:Vec:=capsFixture 1 0 10 5 0
def d5:Vec:=capsFixture 1 0 10 5 1
def t5:Vec:=capsFixture 1 0 10 5 2
def s6:Vec:=capsFixture 1 0 10 6 0
def d6:Vec:=capsFixture 1 0 10 6 1
def t6:Vec:=capsFixture 1 0 10 6 2
def s7:Vec:=capsFixture 1 0 10 7 0
def d7:Vec:=capsFixture 1 0 10 7 1
def t7:Vec:=capsFixture 1 0 10 7 2
def s8:Vec:=capsFixture 1 0 10 8 0
def d8:Vec:=capsFixture 1 0 10 8 1
def t8:Vec:=capsFixture 1 0 10 8 2
def s9:Vec:=capsFixture 1 0 10 9 0
def d9:Vec:=capsFixture 1 0 10 9 1
def t9:Vec:=capsFixture 1 0 10 9 2
def s10:Vec:=capsFixture 1 0 10 10 0
def d10:Vec:=capsFixture 1 0 10 10 1
def t10:Vec:=capsFixture 1 0 10 10 2
def s11:Vec:=capsFixture 1 0 10 11 0
def d11:Vec:=capsFixture 1 0 10 11 1
def t11:Vec:=capsFixture 1 0 10 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q10B0.s0 PEnds1J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.startCheck PTrace1Q10B0.s0 PEnds1J11.ends i=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 10 i (Stream.powers 10) PTrace1Q10B0.s0 PTrace1Q10B0.d1 PTrace1Q10B0.t1 PTrace1Q10B0.s1 (Bank1J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.singleCheck 10 i (Stream.powers 10) PTrace1Q10B0.s0 PTrace1Q10B0.d1 PTrace1Q10B0.t1 PTrace1Q10B0.s1 (Bank1J10.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 10 i (Stream.powers 10) PTrace1Q10B0.s1 PTrace1Q10B0.d2 PTrace1Q10B0.t2 PTrace1Q10B0.s2 (Bank1J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.singleCheck 10 i (Stream.powers 10) PTrace1Q10B0.s1 PTrace1Q10B0.d2 PTrace1Q10B0.t2 PTrace1Q10B0.s2 (Bank1J9.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 10 i (Stream.powers 10) PTrace1Q10B0.s2 PTrace1Q10B0.d3 PTrace1Q10B0.t3 PTrace1Q10B0.s3 (Bank1J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.singleCheck 10 i (Stream.powers 10) PTrace1Q10B0.s2 PTrace1Q10B0.d3 PTrace1Q10B0.t3 PTrace1Q10B0.s3 (Bank1J8.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 10 i (Stream.powers 10) PTrace1Q10B0.s3 PTrace1Q10B0.d4 PTrace1Q10B0.t4 PTrace1Q10B0.s4 (Bank1J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.singleCheck 10 i (Stream.powers 10) PTrace1Q10B0.s3 PTrace1Q10B0.d4 PTrace1Q10B0.t4 PTrace1Q10B0.s4 (Bank1J7.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 10 i (Stream.powers 10) PTrace1Q10B0.s4 PTrace1Q10B0.d5 PTrace1Q10B0.t5 PTrace1Q10B0.s5 (Bank1J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.singleCheck 10 i (Stream.powers 10) PTrace1Q10B0.s4 PTrace1Q10B0.d5 PTrace1Q10B0.t5 PTrace1Q10B0.s5 (Bank1J6.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 10 i (Stream.powers 10) PTrace1Q10B0.s5 PTrace1Q10B0.d6 PTrace1Q10B0.t6 PTrace1Q10B0.s6 (Bank1J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.singleCheck 10 i (Stream.powers 10) PTrace1Q10B0.s5 PTrace1Q10B0.d6 PTrace1Q10B0.t6 PTrace1Q10B0.s6 (Bank1J5.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 10 i (Stream.powers 10) PTrace1Q10B0.s6 PTrace1Q10B0.d7 PTrace1Q10B0.t7 PTrace1Q10B0.s7 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.singleCheck 10 i (Stream.powers 10) PTrace1Q10B0.s6 PTrace1Q10B0.d7 PTrace1Q10B0.t7 PTrace1Q10B0.s7 (Bank1J4.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 10 i (Stream.powers 10) PTrace1Q10B0.s7 PTrace1Q10B0.d8 PTrace1Q10B0.t8 PTrace1Q10B0.s8 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.singleCheck 10 i (Stream.powers 10) PTrace1Q10B0.s7 PTrace1Q10B0.d8 PTrace1Q10B0.t8 PTrace1Q10B0.s8 (Bank1J3.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 10 i (Stream.powers 10) PTrace1Q10B0.s8 PTrace1Q10B0.d9 PTrace1Q10B0.t9 PTrace1Q10B0.s9 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.singleCheck 10 i (Stream.powers 10) PTrace1Q10B0.s8 PTrace1Q10B0.d9 PTrace1Q10B0.t9 PTrace1Q10B0.s9 (Bank1J2.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 10 i (Stream.powers 10) PTrace1Q10B0.s9 PTrace1Q10B0.d10 PTrace1Q10B0.t10 PTrace1Q10B0.s10 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.singleCheck 10 i (Stream.powers 10) PTrace1Q10B0.s9 PTrace1Q10B0.d10 PTrace1Q10B0.t10 PTrace1Q10B0.s10 (Bank1J1.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 10 i (Stream.powers 10) PTrace1Q10B0.s10 PTrace1Q10B0.d11 PTrace1Q10B0.t11 PTrace1Q10B0.s11 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.singleCheck 10 i (Stream.powers 10) PTrace1Q10B0.s10 PTrace1Q10B0.d11 PTrace1Q10B0.t11 PTrace1Q10B0.s11 (Bank1J0.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B1
def s0:Vec:=capsFixture 1 1 10 0 0
def s1:Vec:=capsFixture 1 1 10 1 0
def d1:Vec:=capsFixture 1 1 10 1 1
def t1:Vec:=capsFixture 1 1 10 1 2
def s2:Vec:=capsFixture 1 1 10 2 0
def d2:Vec:=capsFixture 1 1 10 2 1
def t2:Vec:=capsFixture 1 1 10 2 2
def s3:Vec:=capsFixture 1 1 10 3 0
def d3:Vec:=capsFixture 1 1 10 3 1
def t3:Vec:=capsFixture 1 1 10 3 2
def s4:Vec:=capsFixture 1 1 10 4 0
def d4:Vec:=capsFixture 1 1 10 4 1
def t4:Vec:=capsFixture 1 1 10 4 2
def s5:Vec:=capsFixture 1 1 10 5 0
def d5:Vec:=capsFixture 1 1 10 5 1
def t5:Vec:=capsFixture 1 1 10 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q10B1.s0 PEnds1J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.startCheck PTrace1Q10B1.s0 PEnds1J5.ends i=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 10 i (Stream.powers 10) PTrace1Q10B1.s0 PTrace1Q10B1.d1 PTrace1Q10B1.t1 PTrace1Q10B1.s1 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.singleCheck 10 i (Stream.powers 10) PTrace1Q10B1.s0 PTrace1Q10B1.d1 PTrace1Q10B1.t1 PTrace1Q10B1.s1 (Bank1J4.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 10 i (Stream.powers 10) PTrace1Q10B1.s1 PTrace1Q10B1.d2 PTrace1Q10B1.t2 PTrace1Q10B1.s2 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.singleCheck 10 i (Stream.powers 10) PTrace1Q10B1.s1 PTrace1Q10B1.d2 PTrace1Q10B1.t2 PTrace1Q10B1.s2 (Bank1J3.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 10 i (Stream.powers 10) PTrace1Q10B1.s2 PTrace1Q10B1.d3 PTrace1Q10B1.t3 PTrace1Q10B1.s3 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.singleCheck 10 i (Stream.powers 10) PTrace1Q10B1.s2 PTrace1Q10B1.d3 PTrace1Q10B1.t3 PTrace1Q10B1.s3 (Bank1J2.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 10 i (Stream.powers 10) PTrace1Q10B1.s3 PTrace1Q10B1.d4 PTrace1Q10B1.t4 PTrace1Q10B1.s4 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.singleCheck 10 i (Stream.powers 10) PTrace1Q10B1.s3 PTrace1Q10B1.d4 PTrace1Q10B1.t4 PTrace1Q10B1.s4 (Bank1J1.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 10 i (Stream.powers 10) PTrace1Q10B1.s4 PTrace1Q10B1.d5 PTrace1Q10B1.t5 PTrace1Q10B1.s5 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.singleCheck 10 i (Stream.powers 10) PTrace1Q10B1.s4 PTrace1Q10B1.d5 PTrace1Q10B1.t5 PTrace1Q10B1.s5 (Bank1J0.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q10B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q10
theorem values:(Stream.cost 16 10 PTrace1Q10B0.s11,Stream.cost 16 10 PTrace1Q10B0.s5,Stream.cost 16 10 PTrace1Q10B1.s5)=(759140755066516890871422569921837,358160654722001539546767991944390865585171257012577,86850880505780739721183855346780111044687889786718):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q10
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B0
def s0:Vec:=capsFixture 1 0 11 0 0
def s1:Vec:=capsFixture 1 0 11 1 0
def d1:Vec:=capsFixture 1 0 11 1 1
def t1:Vec:=capsFixture 1 0 11 1 2
def s2:Vec:=capsFixture 1 0 11 2 0
def d2:Vec:=capsFixture 1 0 11 2 1
def t2:Vec:=capsFixture 1 0 11 2 2
def s3:Vec:=capsFixture 1 0 11 3 0
def d3:Vec:=capsFixture 1 0 11 3 1
def t3:Vec:=capsFixture 1 0 11 3 2
def s4:Vec:=capsFixture 1 0 11 4 0
def d4:Vec:=capsFixture 1 0 11 4 1
def t4:Vec:=capsFixture 1 0 11 4 2
def s5:Vec:=capsFixture 1 0 11 5 0
def d5:Vec:=capsFixture 1 0 11 5 1
def t5:Vec:=capsFixture 1 0 11 5 2
def s6:Vec:=capsFixture 1 0 11 6 0
def d6:Vec:=capsFixture 1 0 11 6 1
def t6:Vec:=capsFixture 1 0 11 6 2
def s7:Vec:=capsFixture 1 0 11 7 0
def d7:Vec:=capsFixture 1 0 11 7 1
def t7:Vec:=capsFixture 1 0 11 7 2
def s8:Vec:=capsFixture 1 0 11 8 0
def d8:Vec:=capsFixture 1 0 11 8 1
def t8:Vec:=capsFixture 1 0 11 8 2
def s9:Vec:=capsFixture 1 0 11 9 0
def d9:Vec:=capsFixture 1 0 11 9 1
def t9:Vec:=capsFixture 1 0 11 9 2
def s10:Vec:=capsFixture 1 0 11 10 0
def d10:Vec:=capsFixture 1 0 11 10 1
def t10:Vec:=capsFixture 1 0 11 10 2
def s11:Vec:=capsFixture 1 0 11 11 0
def d11:Vec:=capsFixture 1 0 11 11 1
def t11:Vec:=capsFixture 1 0 11 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q11B0.s0 PEnds1J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.startCheck PTrace1Q11B0.s0 PEnds1J11.ends i=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 11 i (Stream.powers 11) PTrace1Q11B0.s0 PTrace1Q11B0.d1 PTrace1Q11B0.t1 PTrace1Q11B0.s1 (Bank1J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.singleCheck 11 i (Stream.powers 11) PTrace1Q11B0.s0 PTrace1Q11B0.d1 PTrace1Q11B0.t1 PTrace1Q11B0.s1 (Bank1J10.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 11 i (Stream.powers 11) PTrace1Q11B0.s1 PTrace1Q11B0.d2 PTrace1Q11B0.t2 PTrace1Q11B0.s2 (Bank1J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.singleCheck 11 i (Stream.powers 11) PTrace1Q11B0.s1 PTrace1Q11B0.d2 PTrace1Q11B0.t2 PTrace1Q11B0.s2 (Bank1J9.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 11 i (Stream.powers 11) PTrace1Q11B0.s2 PTrace1Q11B0.d3 PTrace1Q11B0.t3 PTrace1Q11B0.s3 (Bank1J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.singleCheck 11 i (Stream.powers 11) PTrace1Q11B0.s2 PTrace1Q11B0.d3 PTrace1Q11B0.t3 PTrace1Q11B0.s3 (Bank1J8.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 11 i (Stream.powers 11) PTrace1Q11B0.s3 PTrace1Q11B0.d4 PTrace1Q11B0.t4 PTrace1Q11B0.s4 (Bank1J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.singleCheck 11 i (Stream.powers 11) PTrace1Q11B0.s3 PTrace1Q11B0.d4 PTrace1Q11B0.t4 PTrace1Q11B0.s4 (Bank1J7.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 11 i (Stream.powers 11) PTrace1Q11B0.s4 PTrace1Q11B0.d5 PTrace1Q11B0.t5 PTrace1Q11B0.s5 (Bank1J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.singleCheck 11 i (Stream.powers 11) PTrace1Q11B0.s4 PTrace1Q11B0.d5 PTrace1Q11B0.t5 PTrace1Q11B0.s5 (Bank1J6.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 11 i (Stream.powers 11) PTrace1Q11B0.s5 PTrace1Q11B0.d6 PTrace1Q11B0.t6 PTrace1Q11B0.s6 (Bank1J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.singleCheck 11 i (Stream.powers 11) PTrace1Q11B0.s5 PTrace1Q11B0.d6 PTrace1Q11B0.t6 PTrace1Q11B0.s6 (Bank1J5.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 11 i (Stream.powers 11) PTrace1Q11B0.s6 PTrace1Q11B0.d7 PTrace1Q11B0.t7 PTrace1Q11B0.s7 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.singleCheck 11 i (Stream.powers 11) PTrace1Q11B0.s6 PTrace1Q11B0.d7 PTrace1Q11B0.t7 PTrace1Q11B0.s7 (Bank1J4.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 11 i (Stream.powers 11) PTrace1Q11B0.s7 PTrace1Q11B0.d8 PTrace1Q11B0.t8 PTrace1Q11B0.s8 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.singleCheck 11 i (Stream.powers 11) PTrace1Q11B0.s7 PTrace1Q11B0.d8 PTrace1Q11B0.t8 PTrace1Q11B0.s8 (Bank1J3.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 11 i (Stream.powers 11) PTrace1Q11B0.s8 PTrace1Q11B0.d9 PTrace1Q11B0.t9 PTrace1Q11B0.s9 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.singleCheck 11 i (Stream.powers 11) PTrace1Q11B0.s8 PTrace1Q11B0.d9 PTrace1Q11B0.t9 PTrace1Q11B0.s9 (Bank1J2.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 11 i (Stream.powers 11) PTrace1Q11B0.s9 PTrace1Q11B0.d10 PTrace1Q11B0.t10 PTrace1Q11B0.s10 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.singleCheck 11 i (Stream.powers 11) PTrace1Q11B0.s9 PTrace1Q11B0.d10 PTrace1Q11B0.t10 PTrace1Q11B0.s10 (Bank1J1.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 11 i (Stream.powers 11) PTrace1Q11B0.s10 PTrace1Q11B0.d11 PTrace1Q11B0.t11 PTrace1Q11B0.s11 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.singleCheck 11 i (Stream.powers 11) PTrace1Q11B0.s10 PTrace1Q11B0.d11 PTrace1Q11B0.t11 PTrace1Q11B0.s11 (Bank1J0.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B1
def s0:Vec:=capsFixture 1 1 11 0 0
def s1:Vec:=capsFixture 1 1 11 1 0
def d1:Vec:=capsFixture 1 1 11 1 1
def t1:Vec:=capsFixture 1 1 11 1 2
def s2:Vec:=capsFixture 1 1 11 2 0
def d2:Vec:=capsFixture 1 1 11 2 1
def t2:Vec:=capsFixture 1 1 11 2 2
def s3:Vec:=capsFixture 1 1 11 3 0
def d3:Vec:=capsFixture 1 1 11 3 1
def t3:Vec:=capsFixture 1 1 11 3 2
def s4:Vec:=capsFixture 1 1 11 4 0
def d4:Vec:=capsFixture 1 1 11 4 1
def t4:Vec:=capsFixture 1 1 11 4 2
def s5:Vec:=capsFixture 1 1 11 5 0
def d5:Vec:=capsFixture 1 1 11 5 1
def t5:Vec:=capsFixture 1 1 11 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace1Q11B1.s0 PEnds1J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.startCheck PTrace1Q11B1.s0 PEnds1J5.ends i=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 11 i (Stream.powers 11) PTrace1Q11B1.s0 PTrace1Q11B1.d1 PTrace1Q11B1.t1 PTrace1Q11B1.s1 (Bank1J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.singleCheck 11 i (Stream.powers 11) PTrace1Q11B1.s0 PTrace1Q11B1.d1 PTrace1Q11B1.t1 PTrace1Q11B1.s1 (Bank1J4.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 11 i (Stream.powers 11) PTrace1Q11B1.s1 PTrace1Q11B1.d2 PTrace1Q11B1.t2 PTrace1Q11B1.s2 (Bank1J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.singleCheck 11 i (Stream.powers 11) PTrace1Q11B1.s1 PTrace1Q11B1.d2 PTrace1Q11B1.t2 PTrace1Q11B1.s2 (Bank1J3.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 11 i (Stream.powers 11) PTrace1Q11B1.s2 PTrace1Q11B1.d3 PTrace1Q11B1.t3 PTrace1Q11B1.s3 (Bank1J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.singleCheck 11 i (Stream.powers 11) PTrace1Q11B1.s2 PTrace1Q11B1.d3 PTrace1Q11B1.t3 PTrace1Q11B1.s3 (Bank1J2.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 11 i (Stream.powers 11) PTrace1Q11B1.s3 PTrace1Q11B1.d4 PTrace1Q11B1.t4 PTrace1Q11B1.s4 (Bank1J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.singleCheck 11 i (Stream.powers 11) PTrace1Q11B1.s3 PTrace1Q11B1.d4 PTrace1Q11B1.t4 PTrace1Q11B1.s4 (Bank1J1.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 11 i (Stream.powers 11) PTrace1Q11B1.s4 PTrace1Q11B1.d5 PTrace1Q11B1.t5 PTrace1Q11B1.s5 (Bank1J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.singleCheck 11 i (Stream.powers 11) PTrace1Q11B1.s4 PTrace1Q11B1.d5 PTrace1Q11B1.t5 PTrace1Q11B1.s5 (Bank1J0.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace1Q11B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q11
theorem values:(Stream.cost 16 11 PTrace1Q11B0.s11,Stream.cost 16 11 PTrace1Q11B0.s5,Stream.cost 16 11 PTrace1Q11B1.s5)=(1872558550569977339879030820641034,595319993683997865317614002919681051721755488828417,145221380419701576360937670417800548938900364408172):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost1Q11
end
