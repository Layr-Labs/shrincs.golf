import ShrincsGolfCandidate.Caps2833.Occupancy.StreamKernel
import ShrincsGolfCandidate.Caps2833.Occupancy.WitnessSmall
import ShrincsGolfCandidate.Caps2833.Occupancy.RGK1J7A48
import ShrincsGolfCandidate.Caps2833.Occupancy.CapsFixture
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
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At48
def rows:Vec:=vecWitness% (Stream.oneRow true 9 48)
def cols:Vec:=vecWitness% (Stream.oneColumn true 9 48)
private def checkIt (i:Nat):=Stream.kernelAt true 9 48 i rows cols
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
private theorem block48:Stream.checkRange 48 1 checkIt=true:=by decide +kernel
private theorem through48:Stream.checkRange 0 49 checkIt=true:=Stream.together 0 48 1 checkIt through40 block48
theorem bounded (i:Nat) (hi:i≤48):Stream.kernelAt true 9 48 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At48
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At49
def rows:Vec:=vecWitness% (Stream.oneRow true 9 49)
def cols:Vec:=vecWitness% (Stream.oneColumn true 9 49)
private def checkIt (i:Nat):=Stream.kernelAt true 9 49 i rows cols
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
private theorem block48:Stream.checkRange 48 2 checkIt=true:=by decide +kernel
private theorem through48:Stream.checkRange 0 50 checkIt=true:=Stream.together 0 48 2 checkIt through40 block48
theorem bounded (i:Nat) (hi:i≤49):Stream.kernelAt true 9 49 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At49
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At49.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At50
def rows:Vec:=vecWitness% (Stream.oneRow true 9 50)
def cols:Vec:=vecWitness% (Stream.oneColumn true 9 50)
private def checkIt (i:Nat):=Stream.kernelAt true 9 50 i rows cols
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
private theorem block48:Stream.checkRange 48 3 checkIt=true:=by decide +kernel
private theorem through48:Stream.checkRange 0 51 checkIt=true:=Stream.together 0 48 3 checkIt through40 block48
theorem bounded (i:Nat) (hi:i≤50):Stream.kernelAt true 9 50 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At50
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At51
def rows:Vec:=vecWitness% (Stream.oneRow true 9 51)
def cols:Vec:=vecWitness% (Stream.oneColumn true 9 51)
private def checkIt (i:Nat):=Stream.kernelAt true 9 51 i rows cols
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
private theorem block48:Stream.checkRange 48 4 checkIt=true:=by decide +kernel
private theorem through48:Stream.checkRange 0 52 checkIt=true:=Stream.together 0 48 4 checkIt through40 block48
theorem bounded (i:Nat) (hi:i≤51):Stream.kernelAt true 9 51 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At51
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At51.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At52
def rows:Vec:=vecWitness% (Stream.oneRow true 9 52)
def cols:Vec:=vecWitness% (Stream.oneColumn true 9 52)
private def checkIt (i:Nat):=Stream.kernelAt true 9 52 i rows cols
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
private theorem block48:Stream.checkRange 48 5 checkIt=true:=by decide +kernel
private theorem through48:Stream.checkRange 0 53 checkIt=true:=Stream.together 0 48 5 checkIt through40 block48
theorem bounded (i:Nat) (hi:i≤52):Stream.kernelAt true 9 52 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At52
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At53
def rows:Vec:=vecWitness% (Stream.oneRow true 9 53)
def cols:Vec:=vecWitness% (Stream.oneColumn true 9 53)
private def checkIt (i:Nat):=Stream.kernelAt true 9 53 i rows cols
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
private theorem block48:Stream.checkRange 48 6 checkIt=true:=by decide +kernel
private theorem through48:Stream.checkRange 0 54 checkIt=true:=Stream.together 0 48 6 checkIt through40 block48
theorem bounded (i:Nat) (hi:i≤53):Stream.kernelAt true 9 53 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At53
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At53.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At54
def rows:Vec:=vecWitness% (Stream.oneRow true 9 54)
def cols:Vec:=vecWitness% (Stream.oneColumn true 9 54)
private def checkIt (i:Nat):=Stream.kernelAt true 9 54 i rows cols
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
private theorem block48:Stream.checkRange 48 7 checkIt=true:=by decide +kernel
private theorem through48:Stream.checkRange 0 55 checkIt=true:=Stream.together 0 48 7 checkIt through40 block48
theorem bounded (i:Nat) (hi:i≤54):Stream.kernelAt true 9 54 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At54
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At55
def rows:Vec:=vecWitness% (Stream.oneRow true 9 55)
def cols:Vec:=vecWitness% (Stream.oneColumn true 9 55)
private def checkIt (i:Nat):=Stream.kernelAt true 9 55 i rows cols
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
theorem bounded (i:Nat) (hi:i≤55):Stream.kernelAt true 9 55 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At55
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At55.bounded
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At56
def rows:Vec:=vecWitness% (Stream.oneRow true 9 56)
def cols:Vec:=vecWitness% (Stream.oneColumn true 9 56)
private def checkIt (i:Nat):=Stream.kernelAt true 9 56 i rows cols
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
private theorem block56:Stream.checkRange 56 1 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 57 checkIt=true:=Stream.together 0 56 1 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤56):Stream.kernelAt true 9 56 i rows cols=true:=Stream.within through56 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At56
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At57
def rows:Vec:=vecWitness% (Stream.oneRow true 9 57)
def cols:Vec:=vecWitness% (Stream.oneColumn true 9 57)
private def checkIt (i:Nat):=Stream.kernelAt true 9 57 i rows cols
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
theorem bounded (i:Nat) (hi:i≤57):Stream.kernelAt true 9 57 i rows cols=true:=Stream.within through56 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At57
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At57.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At58
def rows:Vec:=vecWitness% (Stream.oneRow true 9 58)
def cols:Vec:=vecWitness% (Stream.oneColumn true 9 58)
private def checkIt (i:Nat):=Stream.kernelAt true 9 58 i rows cols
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
private theorem block56:Stream.checkRange 56 3 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 59 checkIt=true:=Stream.together 0 56 3 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤58):Stream.kernelAt true 9 58 i rows cols=true:=Stream.within through56 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At58
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At59
def rows:Vec:=vecWitness% (Stream.oneRow true 9 59)
def cols:Vec:=vecWitness% (Stream.oneColumn true 9 59)
private def checkIt (i:Nat):=Stream.kernelAt true 9 59 i rows cols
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
private theorem block56:Stream.checkRange 56 4 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 60 checkIt=true:=Stream.together 0 56 4 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤59):Stream.kernelAt true 9 59 i rows cols=true:=Stream.within through56 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At59
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At59.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At60
def rows:Vec:=vecWitness% (Stream.oneRow true 9 60)
def cols:Vec:=vecWitness% (Stream.oneColumn true 9 60)
private def checkIt (i:Nat):=Stream.kernelAt true 9 60 i rows cols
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
private theorem block56:Stream.checkRange 56 5 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 61 checkIt=true:=Stream.together 0 56 5 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤60):Stream.kernelAt true 9 60 i rows cols=true:=Stream.within through56 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At60
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At61
def rows:Vec:=vecWitness% (Stream.oneRow true 9 61)
def cols:Vec:=vecWitness% (Stream.oneColumn true 9 61)
private def checkIt (i:Nat):=Stream.kernelAt true 9 61 i rows cols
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
private theorem block56:Stream.checkRange 56 6 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 62 checkIt=true:=Stream.together 0 56 6 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤61):Stream.kernelAt true 9 61 i rows cols=true:=Stream.within through56 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At61
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At61.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At62
def rows:Vec:=vecWitness% (Stream.oneRow true 9 62)
def cols:Vec:=vecWitness% (Stream.oneColumn true 9 62)
private def checkIt (i:Nat):=Stream.kernelAt true 9 62 i rows cols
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
private theorem block56:Stream.checkRange 56 7 checkIt=true:=by decide +kernel
private theorem through56:Stream.checkRange 0 63 checkIt=true:=Stream.together 0 56 7 checkIt through48 block56
theorem bounded (i:Nat) (hi:i≤62):Stream.kernelAt true 9 62 i rows cols=true:=Stream.within through56 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At62
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At63
def rows:Vec:=vecWitness% (Stream.oneRow true 9 63)
def cols:Vec:=vecWitness% (Stream.oneColumn true 9 63)
private def checkIt (i:Nat):=Stream.kernelAt true 9 63 i rows cols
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
theorem bounded (i:Nat) (hi:i≤63):Stream.kernelAt true 9 63 i rows cols=true:=Stream.within through56 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At63
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9.At63.bounded
end

section
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
def rows:Mat:=#[At0.rows,At1.rows,At2.rows,At3.rows,At4.rows,At5.rows,At6.rows,At7.rows,At8.rows,At9.rows,At10.rows,At11.rows,At12.rows,At13.rows,At14.rows,At15.rows,At16.rows,At17.rows,At18.rows,At19.rows,At20.rows,At21.rows,At22.rows,At23.rows,At24.rows,At25.rows,At26.rows,At27.rows,At28.rows,At29.rows,At30.rows,At31.rows,At32.rows,At33.rows,At34.rows,At35.rows,At36.rows,At37.rows,At38.rows,At39.rows,At40.rows,At41.rows,At42.rows,At43.rows,At44.rows,At45.rows,At46.rows,At47.rows,At48.rows,At49.rows,At50.rows,At51.rows,At52.rows,At53.rows,At54.rows,At55.rows,At56.rows,At57.rows,At58.rows,At59.rows,At60.rows,At61.rows,At62.rows,At63.rows]
def cols:Mat:=#[At0.cols,At1.cols,At2.cols,At3.cols,At4.cols,At5.cols,At6.cols,At7.cols,At8.cols,At9.cols,At10.cols,At11.cols,At12.cols,At13.cols,At14.cols,At15.cols,At16.cols,At17.cols,At18.cols,At19.cols,At20.cols,At21.cols,At22.cols,At23.cols,At24.cols,At25.cols,At26.cols,At27.cols,At28.cols,At29.cols,At30.cols,At31.cols,At32.cols,At33.cols,At34.cols,At35.cols,At36.cols,At37.cols,At38.cols,At39.cols,At40.cols,At41.cols,At42.cols,At43.cols,At44.cols,At45.cols,At46.cols,At47.cols,At48.cols,At49.cols,At50.cols,At51.cols,At52.cols,At53.cols,At54.cols,At55.cols,At56.cols,At57.cols,At58.cols,At59.cols,At60.cols,At61.cols,At62.cols,At63.cols]
theorem bounded (z:Nat) (hz:z≤63) (i:Nat) (hi:i≤z):Stream.kernelAt true 9 z i (rows.getD z #[]) (cols.getD z #[])=true:=by
  have h (x:Fin 64):∀m,m≤x.val→Stream.kernelAt true 9 x.val m (rows.getD x.val #[]) (cols.getD x.val #[])=true:=Fin.cases At0.bounded (fun b=>Fin.cases At1.bounded (fun b=>Fin.cases At2.bounded (fun b=>Fin.cases At3.bounded (fun b=>Fin.cases At4.bounded (fun b=>Fin.cases At5.bounded (fun b=>Fin.cases At6.bounded (fun b=>Fin.cases At7.bounded (fun b=>Fin.cases At8.bounded (fun b=>Fin.cases At9.bounded (fun b=>Fin.cases At10.bounded (fun b=>Fin.cases At11.bounded (fun b=>Fin.cases At12.bounded (fun b=>Fin.cases At13.bounded (fun b=>Fin.cases At14.bounded (fun b=>Fin.cases At15.bounded (fun b=>Fin.cases At16.bounded (fun b=>Fin.cases At17.bounded (fun b=>Fin.cases At18.bounded (fun b=>Fin.cases At19.bounded (fun b=>Fin.cases At20.bounded (fun b=>Fin.cases At21.bounded (fun b=>Fin.cases At22.bounded (fun b=>Fin.cases At23.bounded (fun b=>Fin.cases At24.bounded (fun b=>Fin.cases At25.bounded (fun b=>Fin.cases At26.bounded (fun b=>Fin.cases At27.bounded (fun b=>Fin.cases At28.bounded (fun b=>Fin.cases At29.bounded (fun b=>Fin.cases At30.bounded (fun b=>Fin.cases At31.bounded (fun b=>Fin.cases At32.bounded (fun b=>Fin.cases At33.bounded (fun b=>Fin.cases At34.bounded (fun b=>Fin.cases At35.bounded (fun b=>Fin.cases At36.bounded (fun b=>Fin.cases At37.bounded (fun b=>Fin.cases At38.bounded (fun b=>Fin.cases At39.bounded (fun b=>Fin.cases At40.bounded (fun b=>Fin.cases At41.bounded (fun b=>Fin.cases At42.bounded (fun b=>Fin.cases At43.bounded (fun b=>Fin.cases At44.bounded (fun b=>Fin.cases At45.bounded (fun b=>Fin.cases At46.bounded (fun b=>Fin.cases At47.bounded (fun b=>Fin.cases At48.bounded (fun b=>Fin.cases At49.bounded (fun b=>Fin.cases At50.bounded (fun b=>Fin.cases At51.bounded (fun b=>Fin.cases At52.bounded (fun b=>Fin.cases At53.bounded (fun b=>Fin.cases At54.bounded (fun b=>Fin.cases At55.bounded (fun b=>Fin.cases At56.bounded (fun b=>Fin.cases At57.bounded (fun b=>Fin.cases At58.bounded (fun b=>Fin.cases At59.bounded (fun b=>Fin.cases At60.bounded (fun b=>Fin.cases At61.bounded (fun b=>Fin.cases At62.bounded (fun b=>Fin.cases At63.bounded (fun b=>Fin.elim0 b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) x
  exact h ⟨z,by omega⟩ i hi
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.Bank1J9
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PEnds0J11
def ends:Nat:=natWitness% (Stream.qenc 58 (Stream.terminalEntry false 11 8))
private def checkIt (i:Nat):Bool:=Stream.terminalCheck false 11 8 ends i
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
theorem bounded (i:Nat) (hi:i≤57):Stream.terminalCheck false 11 8 ends i=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PEnds0J11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PEnds0J5
def ends:Nat:=natWitness% (Stream.qenc 58 (Stream.terminalEntry false 5 16))
private def checkIt (i:Nat):Bool:=Stream.terminalCheck false 5 16 ends i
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
theorem bounded (i:Nat) (hi:i≤57):Stream.terminalCheck false 5 16 ends i=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PEnds0J5
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PEnds1J11
def ends:Nat:=natWitness% (Stream.qenc 64 (Stream.terminalEntry true 11 8))
private def checkIt (i:Nat):Bool:=Stream.terminalCheck true 11 8 ends i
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
theorem bounded (i:Nat) (hi:i≤63):Stream.terminalCheck true 11 8 ends i=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PEnds1J11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PEnds1J5
def ends:Nat:=natWitness% (Stream.qenc 64 (Stream.terminalEntry true 5 16))
private def checkIt (i:Nat):Bool:=Stream.terminalCheck true 5 16 ends i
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
theorem bounded (i:Nat) (hi:i≤63):Stream.terminalCheck true 5 16 ends i=true:=Stream.within through56 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PEnds1J5
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B0
def s0:Vec:=capsFixture 0 0 10 0 0
def s1:Vec:=capsFixture 0 0 10 1 0
def d1:Vec:=capsFixture 0 0 10 1 1
def t1:Vec:=capsFixture 0 0 10 1 2
def s2:Vec:=capsFixture 0 0 10 2 0
def d2:Vec:=capsFixture 0 0 10 2 1
def t2:Vec:=capsFixture 0 0 10 2 2
def s3:Vec:=capsFixture 0 0 10 3 0
def d3:Vec:=capsFixture 0 0 10 3 1
def t3:Vec:=capsFixture 0 0 10 3 2
def s4:Vec:=capsFixture 0 0 10 4 0
def d4:Vec:=capsFixture 0 0 10 4 1
def t4:Vec:=capsFixture 0 0 10 4 2
def s5:Vec:=capsFixture 0 0 10 5 0
def d5:Vec:=capsFixture 0 0 10 5 1
def t5:Vec:=capsFixture 0 0 10 5 2
def s6:Vec:=capsFixture 0 0 10 6 0
def d6:Vec:=capsFixture 0 0 10 6 1
def t6:Vec:=capsFixture 0 0 10 6 2
def s7:Vec:=capsFixture 0 0 10 7 0
def d7:Vec:=capsFixture 0 0 10 7 1
def t7:Vec:=capsFixture 0 0 10 7 2
def s8:Vec:=capsFixture 0 0 10 8 0
def d8:Vec:=capsFixture 0 0 10 8 1
def t8:Vec:=capsFixture 0 0 10 8 2
def s9:Vec:=capsFixture 0 0 10 9 0
def d9:Vec:=capsFixture 0 0 10 9 1
def t9:Vec:=capsFixture 0 0 10 9 2
def s10:Vec:=capsFixture 0 0 10 10 0
def d10:Vec:=capsFixture 0 0 10 10 1
def t10:Vec:=capsFixture 0 0 10 10 2
def s11:Vec:=capsFixture 0 0 10 11 0
def d11:Vec:=capsFixture 0 0 10 11 1
def t11:Vec:=capsFixture 0 0 10 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q10B0.s0 PEnds0J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.startCheck PTrace0Q10B0.s0 PEnds0J11.ends i=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 10 i (Stream.powers 10) PTrace0Q10B0.s0 PTrace0Q10B0.d1 PTrace0Q10B0.t1 PTrace0Q10B0.s1 (Bank0J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.singleCheck 10 i (Stream.powers 10) PTrace0Q10B0.s0 PTrace0Q10B0.d1 PTrace0Q10B0.t1 PTrace0Q10B0.s1 (Bank0J10.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 10 i (Stream.powers 10) PTrace0Q10B0.s1 PTrace0Q10B0.d2 PTrace0Q10B0.t2 PTrace0Q10B0.s2 (Bank0J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.singleCheck 10 i (Stream.powers 10) PTrace0Q10B0.s1 PTrace0Q10B0.d2 PTrace0Q10B0.t2 PTrace0Q10B0.s2 (Bank0J9.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 10 i (Stream.powers 10) PTrace0Q10B0.s2 PTrace0Q10B0.d3 PTrace0Q10B0.t3 PTrace0Q10B0.s3 (Bank0J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.singleCheck 10 i (Stream.powers 10) PTrace0Q10B0.s2 PTrace0Q10B0.d3 PTrace0Q10B0.t3 PTrace0Q10B0.s3 (Bank0J8.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 10 i (Stream.powers 10) PTrace0Q10B0.s3 PTrace0Q10B0.d4 PTrace0Q10B0.t4 PTrace0Q10B0.s4 (Bank0J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.singleCheck 10 i (Stream.powers 10) PTrace0Q10B0.s3 PTrace0Q10B0.d4 PTrace0Q10B0.t4 PTrace0Q10B0.s4 (Bank0J7.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 10 i (Stream.powers 10) PTrace0Q10B0.s4 PTrace0Q10B0.d5 PTrace0Q10B0.t5 PTrace0Q10B0.s5 (Bank0J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.singleCheck 10 i (Stream.powers 10) PTrace0Q10B0.s4 PTrace0Q10B0.d5 PTrace0Q10B0.t5 PTrace0Q10B0.s5 (Bank0J6.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 10 i (Stream.powers 10) PTrace0Q10B0.s5 PTrace0Q10B0.d6 PTrace0Q10B0.t6 PTrace0Q10B0.s6 (Bank0J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.singleCheck 10 i (Stream.powers 10) PTrace0Q10B0.s5 PTrace0Q10B0.d6 PTrace0Q10B0.t6 PTrace0Q10B0.s6 (Bank0J5.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 10 i (Stream.powers 10) PTrace0Q10B0.s6 PTrace0Q10B0.d7 PTrace0Q10B0.t7 PTrace0Q10B0.s7 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.singleCheck 10 i (Stream.powers 10) PTrace0Q10B0.s6 PTrace0Q10B0.d7 PTrace0Q10B0.t7 PTrace0Q10B0.s7 (Bank0J4.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 10 i (Stream.powers 10) PTrace0Q10B0.s7 PTrace0Q10B0.d8 PTrace0Q10B0.t8 PTrace0Q10B0.s8 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.singleCheck 10 i (Stream.powers 10) PTrace0Q10B0.s7 PTrace0Q10B0.d8 PTrace0Q10B0.t8 PTrace0Q10B0.s8 (Bank0J3.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 10 i (Stream.powers 10) PTrace0Q10B0.s8 PTrace0Q10B0.d9 PTrace0Q10B0.t9 PTrace0Q10B0.s9 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.singleCheck 10 i (Stream.powers 10) PTrace0Q10B0.s8 PTrace0Q10B0.d9 PTrace0Q10B0.t9 PTrace0Q10B0.s9 (Bank0J2.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 10 i (Stream.powers 10) PTrace0Q10B0.s9 PTrace0Q10B0.d10 PTrace0Q10B0.t10 PTrace0Q10B0.s10 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.singleCheck 10 i (Stream.powers 10) PTrace0Q10B0.s9 PTrace0Q10B0.d10 PTrace0Q10B0.t10 PTrace0Q10B0.s10 (Bank0J1.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 10 i (Stream.powers 10) PTrace0Q10B0.s10 PTrace0Q10B0.d11 PTrace0Q10B0.t11 PTrace0Q10B0.s11 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.singleCheck 10 i (Stream.powers 10) PTrace0Q10B0.s10 PTrace0Q10B0.d11 PTrace0Q10B0.t11 PTrace0Q10B0.s11 (Bank0J0.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B1
def s0:Vec:=capsFixture 0 1 10 0 0
def s1:Vec:=capsFixture 0 1 10 1 0
def d1:Vec:=capsFixture 0 1 10 1 1
def t1:Vec:=capsFixture 0 1 10 1 2
def s2:Vec:=capsFixture 0 1 10 2 0
def d2:Vec:=capsFixture 0 1 10 2 1
def t2:Vec:=capsFixture 0 1 10 2 2
def s3:Vec:=capsFixture 0 1 10 3 0
def d3:Vec:=capsFixture 0 1 10 3 1
def t3:Vec:=capsFixture 0 1 10 3 2
def s4:Vec:=capsFixture 0 1 10 4 0
def d4:Vec:=capsFixture 0 1 10 4 1
def t4:Vec:=capsFixture 0 1 10 4 2
def s5:Vec:=capsFixture 0 1 10 5 0
def d5:Vec:=capsFixture 0 1 10 5 1
def t5:Vec:=capsFixture 0 1 10 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q10B1.s0 PEnds0J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.startCheck PTrace0Q10B1.s0 PEnds0J5.ends i=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 10 i (Stream.powers 10) PTrace0Q10B1.s0 PTrace0Q10B1.d1 PTrace0Q10B1.t1 PTrace0Q10B1.s1 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.singleCheck 10 i (Stream.powers 10) PTrace0Q10B1.s0 PTrace0Q10B1.d1 PTrace0Q10B1.t1 PTrace0Q10B1.s1 (Bank0J4.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 10 i (Stream.powers 10) PTrace0Q10B1.s1 PTrace0Q10B1.d2 PTrace0Q10B1.t2 PTrace0Q10B1.s2 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.singleCheck 10 i (Stream.powers 10) PTrace0Q10B1.s1 PTrace0Q10B1.d2 PTrace0Q10B1.t2 PTrace0Q10B1.s2 (Bank0J3.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 10 i (Stream.powers 10) PTrace0Q10B1.s2 PTrace0Q10B1.d3 PTrace0Q10B1.t3 PTrace0Q10B1.s3 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.singleCheck 10 i (Stream.powers 10) PTrace0Q10B1.s2 PTrace0Q10B1.d3 PTrace0Q10B1.t3 PTrace0Q10B1.s3 (Bank0J2.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 10 i (Stream.powers 10) PTrace0Q10B1.s3 PTrace0Q10B1.d4 PTrace0Q10B1.t4 PTrace0Q10B1.s4 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.singleCheck 10 i (Stream.powers 10) PTrace0Q10B1.s3 PTrace0Q10B1.d4 PTrace0Q10B1.t4 PTrace0Q10B1.s4 (Bank0J1.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 10 i (Stream.powers 10) PTrace0Q10B1.s4 PTrace0Q10B1.d5 PTrace0Q10B1.t5 PTrace0Q10B1.s5 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.singleCheck 10 i (Stream.powers 10) PTrace0Q10B1.s4 PTrace0Q10B1.d5 PTrace0Q10B1.t5 PTrace0Q10B1.s5 (Bank0J0.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q10B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q10
theorem values:(Stream.cost 8 10 PTrace0Q10B0.s11,Stream.cost 16 10 PTrace0Q10B0.s5,Stream.cost 8 10 PTrace0Q10B1.s5)=(3861631282751259632699515402572236,356155319977909694175671009871232807763378918357627,440582919782300672990180741755699026397788650824822):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q10
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B0
def s0:Vec:=capsFixture 0 0 11 0 0
def s1:Vec:=capsFixture 0 0 11 1 0
def d1:Vec:=capsFixture 0 0 11 1 1
def t1:Vec:=capsFixture 0 0 11 1 2
def s2:Vec:=capsFixture 0 0 11 2 0
def d2:Vec:=capsFixture 0 0 11 2 1
def t2:Vec:=capsFixture 0 0 11 2 2
def s3:Vec:=capsFixture 0 0 11 3 0
def d3:Vec:=capsFixture 0 0 11 3 1
def t3:Vec:=capsFixture 0 0 11 3 2
def s4:Vec:=capsFixture 0 0 11 4 0
def d4:Vec:=capsFixture 0 0 11 4 1
def t4:Vec:=capsFixture 0 0 11 4 2
def s5:Vec:=capsFixture 0 0 11 5 0
def d5:Vec:=capsFixture 0 0 11 5 1
def t5:Vec:=capsFixture 0 0 11 5 2
def s6:Vec:=capsFixture 0 0 11 6 0
def d6:Vec:=capsFixture 0 0 11 6 1
def t6:Vec:=capsFixture 0 0 11 6 2
def s7:Vec:=capsFixture 0 0 11 7 0
def d7:Vec:=capsFixture 0 0 11 7 1
def t7:Vec:=capsFixture 0 0 11 7 2
def s8:Vec:=capsFixture 0 0 11 8 0
def d8:Vec:=capsFixture 0 0 11 8 1
def t8:Vec:=capsFixture 0 0 11 8 2
def s9:Vec:=capsFixture 0 0 11 9 0
def d9:Vec:=capsFixture 0 0 11 9 1
def t9:Vec:=capsFixture 0 0 11 9 2
def s10:Vec:=capsFixture 0 0 11 10 0
def d10:Vec:=capsFixture 0 0 11 10 1
def t10:Vec:=capsFixture 0 0 11 10 2
def s11:Vec:=capsFixture 0 0 11 11 0
def d11:Vec:=capsFixture 0 0 11 11 1
def t11:Vec:=capsFixture 0 0 11 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q11B0.s0 PEnds0J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.startCheck PTrace0Q11B0.s0 PEnds0J11.ends i=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 11 i (Stream.powers 11) PTrace0Q11B0.s0 PTrace0Q11B0.d1 PTrace0Q11B0.t1 PTrace0Q11B0.s1 (Bank0J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.singleCheck 11 i (Stream.powers 11) PTrace0Q11B0.s0 PTrace0Q11B0.d1 PTrace0Q11B0.t1 PTrace0Q11B0.s1 (Bank0J10.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 11 i (Stream.powers 11) PTrace0Q11B0.s1 PTrace0Q11B0.d2 PTrace0Q11B0.t2 PTrace0Q11B0.s2 (Bank0J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.singleCheck 11 i (Stream.powers 11) PTrace0Q11B0.s1 PTrace0Q11B0.d2 PTrace0Q11B0.t2 PTrace0Q11B0.s2 (Bank0J9.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 11 i (Stream.powers 11) PTrace0Q11B0.s2 PTrace0Q11B0.d3 PTrace0Q11B0.t3 PTrace0Q11B0.s3 (Bank0J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.singleCheck 11 i (Stream.powers 11) PTrace0Q11B0.s2 PTrace0Q11B0.d3 PTrace0Q11B0.t3 PTrace0Q11B0.s3 (Bank0J8.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 11 i (Stream.powers 11) PTrace0Q11B0.s3 PTrace0Q11B0.d4 PTrace0Q11B0.t4 PTrace0Q11B0.s4 (Bank0J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.singleCheck 11 i (Stream.powers 11) PTrace0Q11B0.s3 PTrace0Q11B0.d4 PTrace0Q11B0.t4 PTrace0Q11B0.s4 (Bank0J7.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 11 i (Stream.powers 11) PTrace0Q11B0.s4 PTrace0Q11B0.d5 PTrace0Q11B0.t5 PTrace0Q11B0.s5 (Bank0J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.singleCheck 11 i (Stream.powers 11) PTrace0Q11B0.s4 PTrace0Q11B0.d5 PTrace0Q11B0.t5 PTrace0Q11B0.s5 (Bank0J6.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 11 i (Stream.powers 11) PTrace0Q11B0.s5 PTrace0Q11B0.d6 PTrace0Q11B0.t6 PTrace0Q11B0.s6 (Bank0J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.singleCheck 11 i (Stream.powers 11) PTrace0Q11B0.s5 PTrace0Q11B0.d6 PTrace0Q11B0.t6 PTrace0Q11B0.s6 (Bank0J5.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 11 i (Stream.powers 11) PTrace0Q11B0.s6 PTrace0Q11B0.d7 PTrace0Q11B0.t7 PTrace0Q11B0.s7 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.singleCheck 11 i (Stream.powers 11) PTrace0Q11B0.s6 PTrace0Q11B0.d7 PTrace0Q11B0.t7 PTrace0Q11B0.s7 (Bank0J4.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 11 i (Stream.powers 11) PTrace0Q11B0.s7 PTrace0Q11B0.d8 PTrace0Q11B0.t8 PTrace0Q11B0.s8 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.singleCheck 11 i (Stream.powers 11) PTrace0Q11B0.s7 PTrace0Q11B0.d8 PTrace0Q11B0.t8 PTrace0Q11B0.s8 (Bank0J3.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 11 i (Stream.powers 11) PTrace0Q11B0.s8 PTrace0Q11B0.d9 PTrace0Q11B0.t9 PTrace0Q11B0.s9 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.singleCheck 11 i (Stream.powers 11) PTrace0Q11B0.s8 PTrace0Q11B0.d9 PTrace0Q11B0.t9 PTrace0Q11B0.s9 (Bank0J2.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 11 i (Stream.powers 11) PTrace0Q11B0.s9 PTrace0Q11B0.d10 PTrace0Q11B0.t10 PTrace0Q11B0.s10 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.singleCheck 11 i (Stream.powers 11) PTrace0Q11B0.s9 PTrace0Q11B0.d10 PTrace0Q11B0.t10 PTrace0Q11B0.s10 (Bank0J1.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 11 i (Stream.powers 11) PTrace0Q11B0.s10 PTrace0Q11B0.d11 PTrace0Q11B0.t11 PTrace0Q11B0.s11 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.singleCheck 11 i (Stream.powers 11) PTrace0Q11B0.s10 PTrace0Q11B0.d11 PTrace0Q11B0.t11 PTrace0Q11B0.s11 (Bank0J0.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B1
def s0:Vec:=capsFixture 0 1 11 0 0
def s1:Vec:=capsFixture 0 1 11 1 0
def d1:Vec:=capsFixture 0 1 11 1 1
def t1:Vec:=capsFixture 0 1 11 1 2
def s2:Vec:=capsFixture 0 1 11 2 0
def d2:Vec:=capsFixture 0 1 11 2 1
def t2:Vec:=capsFixture 0 1 11 2 2
def s3:Vec:=capsFixture 0 1 11 3 0
def d3:Vec:=capsFixture 0 1 11 3 1
def t3:Vec:=capsFixture 0 1 11 3 2
def s4:Vec:=capsFixture 0 1 11 4 0
def d4:Vec:=capsFixture 0 1 11 4 1
def t4:Vec:=capsFixture 0 1 11 4 2
def s5:Vec:=capsFixture 0 1 11 5 0
def d5:Vec:=capsFixture 0 1 11 5 1
def t5:Vec:=capsFixture 0 1 11 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q11B1.s0 PEnds0J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.startCheck PTrace0Q11B1.s0 PEnds0J5.ends i=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 11 i (Stream.powers 11) PTrace0Q11B1.s0 PTrace0Q11B1.d1 PTrace0Q11B1.t1 PTrace0Q11B1.s1 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.singleCheck 11 i (Stream.powers 11) PTrace0Q11B1.s0 PTrace0Q11B1.d1 PTrace0Q11B1.t1 PTrace0Q11B1.s1 (Bank0J4.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 11 i (Stream.powers 11) PTrace0Q11B1.s1 PTrace0Q11B1.d2 PTrace0Q11B1.t2 PTrace0Q11B1.s2 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.singleCheck 11 i (Stream.powers 11) PTrace0Q11B1.s1 PTrace0Q11B1.d2 PTrace0Q11B1.t2 PTrace0Q11B1.s2 (Bank0J3.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 11 i (Stream.powers 11) PTrace0Q11B1.s2 PTrace0Q11B1.d3 PTrace0Q11B1.t3 PTrace0Q11B1.s3 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.singleCheck 11 i (Stream.powers 11) PTrace0Q11B1.s2 PTrace0Q11B1.d3 PTrace0Q11B1.t3 PTrace0Q11B1.s3 (Bank0J2.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 11 i (Stream.powers 11) PTrace0Q11B1.s3 PTrace0Q11B1.d4 PTrace0Q11B1.t4 PTrace0Q11B1.s4 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.singleCheck 11 i (Stream.powers 11) PTrace0Q11B1.s3 PTrace0Q11B1.d4 PTrace0Q11B1.t4 PTrace0Q11B1.s4 (Bank0J1.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 11 i (Stream.powers 11) PTrace0Q11B1.s4 PTrace0Q11B1.d5 PTrace0Q11B1.t5 PTrace0Q11B1.s5 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.singleCheck 11 i (Stream.powers 11) PTrace0Q11B1.s4 PTrace0Q11B1.d5 PTrace0Q11B1.t5 PTrace0Q11B1.s5 (Bank0J0.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q11B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q11
theorem values:(Stream.cost 8 11 PTrace0Q11B0.s11,Stream.cost 16 11 PTrace0Q11B0.s5,Stream.cost 8 11 PTrace0Q11B1.s5)=(9635758897442655026853537505886518,593076731712427396744134510846238534591186142877980,744169559735717037405323984687053902620005533736458):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B0
def s0:Vec:=capsFixture 0 0 12 0 0
def s1:Vec:=capsFixture 0 0 12 1 0
def d1:Vec:=capsFixture 0 0 12 1 1
def t1:Vec:=capsFixture 0 0 12 1 2
def s2:Vec:=capsFixture 0 0 12 2 0
def d2:Vec:=capsFixture 0 0 12 2 1
def t2:Vec:=capsFixture 0 0 12 2 2
def s3:Vec:=capsFixture 0 0 12 3 0
def d3:Vec:=capsFixture 0 0 12 3 1
def t3:Vec:=capsFixture 0 0 12 3 2
def s4:Vec:=capsFixture 0 0 12 4 0
def d4:Vec:=capsFixture 0 0 12 4 1
def t4:Vec:=capsFixture 0 0 12 4 2
def s5:Vec:=capsFixture 0 0 12 5 0
def d5:Vec:=capsFixture 0 0 12 5 1
def t5:Vec:=capsFixture 0 0 12 5 2
def s6:Vec:=capsFixture 0 0 12 6 0
def d6:Vec:=capsFixture 0 0 12 6 1
def t6:Vec:=capsFixture 0 0 12 6 2
def s7:Vec:=capsFixture 0 0 12 7 0
def d7:Vec:=capsFixture 0 0 12 7 1
def t7:Vec:=capsFixture 0 0 12 7 2
def s8:Vec:=capsFixture 0 0 12 8 0
def d8:Vec:=capsFixture 0 0 12 8 1
def t8:Vec:=capsFixture 0 0 12 8 2
def s9:Vec:=capsFixture 0 0 12 9 0
def d9:Vec:=capsFixture 0 0 12 9 1
def t9:Vec:=capsFixture 0 0 12 9 2
def s10:Vec:=capsFixture 0 0 12 10 0
def d10:Vec:=capsFixture 0 0 12 10 1
def t10:Vec:=capsFixture 0 0 12 10 2
def s11:Vec:=capsFixture 0 0 12 11 0
def d11:Vec:=capsFixture 0 0 12 11 1
def t11:Vec:=capsFixture 0 0 12 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q12B0.s0 PEnds0J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.startCheck PTrace0Q12B0.s0 PEnds0J11.ends i=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 12 i (Stream.powers 12) PTrace0Q12B0.s0 PTrace0Q12B0.d1 PTrace0Q12B0.t1 PTrace0Q12B0.s1 (Bank0J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.singleCheck 12 i (Stream.powers 12) PTrace0Q12B0.s0 PTrace0Q12B0.d1 PTrace0Q12B0.t1 PTrace0Q12B0.s1 (Bank0J10.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 12 i (Stream.powers 12) PTrace0Q12B0.s1 PTrace0Q12B0.d2 PTrace0Q12B0.t2 PTrace0Q12B0.s2 (Bank0J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.singleCheck 12 i (Stream.powers 12) PTrace0Q12B0.s1 PTrace0Q12B0.d2 PTrace0Q12B0.t2 PTrace0Q12B0.s2 (Bank0J9.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 12 i (Stream.powers 12) PTrace0Q12B0.s2 PTrace0Q12B0.d3 PTrace0Q12B0.t3 PTrace0Q12B0.s3 (Bank0J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.singleCheck 12 i (Stream.powers 12) PTrace0Q12B0.s2 PTrace0Q12B0.d3 PTrace0Q12B0.t3 PTrace0Q12B0.s3 (Bank0J8.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 12 i (Stream.powers 12) PTrace0Q12B0.s3 PTrace0Q12B0.d4 PTrace0Q12B0.t4 PTrace0Q12B0.s4 (Bank0J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.singleCheck 12 i (Stream.powers 12) PTrace0Q12B0.s3 PTrace0Q12B0.d4 PTrace0Q12B0.t4 PTrace0Q12B0.s4 (Bank0J7.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 12 i (Stream.powers 12) PTrace0Q12B0.s4 PTrace0Q12B0.d5 PTrace0Q12B0.t5 PTrace0Q12B0.s5 (Bank0J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.singleCheck 12 i (Stream.powers 12) PTrace0Q12B0.s4 PTrace0Q12B0.d5 PTrace0Q12B0.t5 PTrace0Q12B0.s5 (Bank0J6.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 12 i (Stream.powers 12) PTrace0Q12B0.s5 PTrace0Q12B0.d6 PTrace0Q12B0.t6 PTrace0Q12B0.s6 (Bank0J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.singleCheck 12 i (Stream.powers 12) PTrace0Q12B0.s5 PTrace0Q12B0.d6 PTrace0Q12B0.t6 PTrace0Q12B0.s6 (Bank0J5.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 12 i (Stream.powers 12) PTrace0Q12B0.s6 PTrace0Q12B0.d7 PTrace0Q12B0.t7 PTrace0Q12B0.s7 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.singleCheck 12 i (Stream.powers 12) PTrace0Q12B0.s6 PTrace0Q12B0.d7 PTrace0Q12B0.t7 PTrace0Q12B0.s7 (Bank0J4.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 12 i (Stream.powers 12) PTrace0Q12B0.s7 PTrace0Q12B0.d8 PTrace0Q12B0.t8 PTrace0Q12B0.s8 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.singleCheck 12 i (Stream.powers 12) PTrace0Q12B0.s7 PTrace0Q12B0.d8 PTrace0Q12B0.t8 PTrace0Q12B0.s8 (Bank0J3.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 12 i (Stream.powers 12) PTrace0Q12B0.s8 PTrace0Q12B0.d9 PTrace0Q12B0.t9 PTrace0Q12B0.s9 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.singleCheck 12 i (Stream.powers 12) PTrace0Q12B0.s8 PTrace0Q12B0.d9 PTrace0Q12B0.t9 PTrace0Q12B0.s9 (Bank0J2.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 12 i (Stream.powers 12) PTrace0Q12B0.s9 PTrace0Q12B0.d10 PTrace0Q12B0.t10 PTrace0Q12B0.s10 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.singleCheck 12 i (Stream.powers 12) PTrace0Q12B0.s9 PTrace0Q12B0.d10 PTrace0Q12B0.t10 PTrace0Q12B0.s10 (Bank0J1.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 12 i (Stream.powers 12) PTrace0Q12B0.s10 PTrace0Q12B0.d11 PTrace0Q12B0.t11 PTrace0Q12B0.s11 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.singleCheck 12 i (Stream.powers 12) PTrace0Q12B0.s10 PTrace0Q12B0.d11 PTrace0Q12B0.t11 PTrace0Q12B0.s11 (Bank0J0.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B1
def s0:Vec:=capsFixture 0 1 12 0 0
def s1:Vec:=capsFixture 0 1 12 1 0
def d1:Vec:=capsFixture 0 1 12 1 1
def t1:Vec:=capsFixture 0 1 12 1 2
def s2:Vec:=capsFixture 0 1 12 2 0
def d2:Vec:=capsFixture 0 1 12 2 1
def t2:Vec:=capsFixture 0 1 12 2 2
def s3:Vec:=capsFixture 0 1 12 3 0
def d3:Vec:=capsFixture 0 1 12 3 1
def t3:Vec:=capsFixture 0 1 12 3 2
def s4:Vec:=capsFixture 0 1 12 4 0
def d4:Vec:=capsFixture 0 1 12 4 1
def t4:Vec:=capsFixture 0 1 12 4 2
def s5:Vec:=capsFixture 0 1 12 5 0
def d5:Vec:=capsFixture 0 1 12 5 1
def t5:Vec:=capsFixture 0 1 12 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q12B1.s0 PEnds0J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.startCheck PTrace0Q12B1.s0 PEnds0J5.ends i=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 12 i (Stream.powers 12) PTrace0Q12B1.s0 PTrace0Q12B1.d1 PTrace0Q12B1.t1 PTrace0Q12B1.s1 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.singleCheck 12 i (Stream.powers 12) PTrace0Q12B1.s0 PTrace0Q12B1.d1 PTrace0Q12B1.t1 PTrace0Q12B1.s1 (Bank0J4.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 12 i (Stream.powers 12) PTrace0Q12B1.s1 PTrace0Q12B1.d2 PTrace0Q12B1.t2 PTrace0Q12B1.s2 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.singleCheck 12 i (Stream.powers 12) PTrace0Q12B1.s1 PTrace0Q12B1.d2 PTrace0Q12B1.t2 PTrace0Q12B1.s2 (Bank0J3.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 12 i (Stream.powers 12) PTrace0Q12B1.s2 PTrace0Q12B1.d3 PTrace0Q12B1.t3 PTrace0Q12B1.s3 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.singleCheck 12 i (Stream.powers 12) PTrace0Q12B1.s2 PTrace0Q12B1.d3 PTrace0Q12B1.t3 PTrace0Q12B1.s3 (Bank0J2.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 12 i (Stream.powers 12) PTrace0Q12B1.s3 PTrace0Q12B1.d4 PTrace0Q12B1.t4 PTrace0Q12B1.s4 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.singleCheck 12 i (Stream.powers 12) PTrace0Q12B1.s3 PTrace0Q12B1.d4 PTrace0Q12B1.t4 PTrace0Q12B1.s4 (Bank0J1.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 12 i (Stream.powers 12) PTrace0Q12B1.s4 PTrace0Q12B1.d5 PTrace0Q12B1.t5 PTrace0Q12B1.s5 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.singleCheck 12 i (Stream.powers 12) PTrace0Q12B1.s4 PTrace0Q12B1.d5 PTrace0Q12B1.t5 PTrace0Q12B1.s5 (Bank0J0.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q12B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q12
theorem values:(Stream.cost 8 12 PTrace0Q12B0.s11,Stream.cost 16 12 PTrace0Q12B0.s5,Stream.cost 8 12 PTrace0Q12B1.s5)=(22737248875357206767521210582928908,954850426779004265952480714525687676156325992102169,1212615277090232450542054280291137972317690248739035):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q12
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B0
def s0:Vec:=capsFixture 0 0 13 0 0
def s1:Vec:=capsFixture 0 0 13 1 0
def d1:Vec:=capsFixture 0 0 13 1 1
def t1:Vec:=capsFixture 0 0 13 1 2
def s2:Vec:=capsFixture 0 0 13 2 0
def d2:Vec:=capsFixture 0 0 13 2 1
def t2:Vec:=capsFixture 0 0 13 2 2
def s3:Vec:=capsFixture 0 0 13 3 0
def d3:Vec:=capsFixture 0 0 13 3 1
def t3:Vec:=capsFixture 0 0 13 3 2
def s4:Vec:=capsFixture 0 0 13 4 0
def d4:Vec:=capsFixture 0 0 13 4 1
def t4:Vec:=capsFixture 0 0 13 4 2
def s5:Vec:=capsFixture 0 0 13 5 0
def d5:Vec:=capsFixture 0 0 13 5 1
def t5:Vec:=capsFixture 0 0 13 5 2
def s6:Vec:=capsFixture 0 0 13 6 0
def d6:Vec:=capsFixture 0 0 13 6 1
def t6:Vec:=capsFixture 0 0 13 6 2
def s7:Vec:=capsFixture 0 0 13 7 0
def d7:Vec:=capsFixture 0 0 13 7 1
def t7:Vec:=capsFixture 0 0 13 7 2
def s8:Vec:=capsFixture 0 0 13 8 0
def d8:Vec:=capsFixture 0 0 13 8 1
def t8:Vec:=capsFixture 0 0 13 8 2
def s9:Vec:=capsFixture 0 0 13 9 0
def d9:Vec:=capsFixture 0 0 13 9 1
def t9:Vec:=capsFixture 0 0 13 9 2
def s10:Vec:=capsFixture 0 0 13 10 0
def d10:Vec:=capsFixture 0 0 13 10 1
def t10:Vec:=capsFixture 0 0 13 10 2
def s11:Vec:=capsFixture 0 0 13 11 0
def d11:Vec:=capsFixture 0 0 13 11 1
def t11:Vec:=capsFixture 0 0 13 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q13B0.s0 PEnds0J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.startCheck PTrace0Q13B0.s0 PEnds0J11.ends i=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 13 i (Stream.powers 13) PTrace0Q13B0.s0 PTrace0Q13B0.d1 PTrace0Q13B0.t1 PTrace0Q13B0.s1 (Bank0J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.singleCheck 13 i (Stream.powers 13) PTrace0Q13B0.s0 PTrace0Q13B0.d1 PTrace0Q13B0.t1 PTrace0Q13B0.s1 (Bank0J10.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 13 i (Stream.powers 13) PTrace0Q13B0.s1 PTrace0Q13B0.d2 PTrace0Q13B0.t2 PTrace0Q13B0.s2 (Bank0J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.singleCheck 13 i (Stream.powers 13) PTrace0Q13B0.s1 PTrace0Q13B0.d2 PTrace0Q13B0.t2 PTrace0Q13B0.s2 (Bank0J9.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 13 i (Stream.powers 13) PTrace0Q13B0.s2 PTrace0Q13B0.d3 PTrace0Q13B0.t3 PTrace0Q13B0.s3 (Bank0J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.singleCheck 13 i (Stream.powers 13) PTrace0Q13B0.s2 PTrace0Q13B0.d3 PTrace0Q13B0.t3 PTrace0Q13B0.s3 (Bank0J8.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 13 i (Stream.powers 13) PTrace0Q13B0.s3 PTrace0Q13B0.d4 PTrace0Q13B0.t4 PTrace0Q13B0.s4 (Bank0J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.singleCheck 13 i (Stream.powers 13) PTrace0Q13B0.s3 PTrace0Q13B0.d4 PTrace0Q13B0.t4 PTrace0Q13B0.s4 (Bank0J7.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 13 i (Stream.powers 13) PTrace0Q13B0.s4 PTrace0Q13B0.d5 PTrace0Q13B0.t5 PTrace0Q13B0.s5 (Bank0J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.singleCheck 13 i (Stream.powers 13) PTrace0Q13B0.s4 PTrace0Q13B0.d5 PTrace0Q13B0.t5 PTrace0Q13B0.s5 (Bank0J6.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 13 i (Stream.powers 13) PTrace0Q13B0.s5 PTrace0Q13B0.d6 PTrace0Q13B0.t6 PTrace0Q13B0.s6 (Bank0J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.singleCheck 13 i (Stream.powers 13) PTrace0Q13B0.s5 PTrace0Q13B0.d6 PTrace0Q13B0.t6 PTrace0Q13B0.s6 (Bank0J5.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 13 i (Stream.powers 13) PTrace0Q13B0.s6 PTrace0Q13B0.d7 PTrace0Q13B0.t7 PTrace0Q13B0.s7 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.singleCheck 13 i (Stream.powers 13) PTrace0Q13B0.s6 PTrace0Q13B0.d7 PTrace0Q13B0.t7 PTrace0Q13B0.s7 (Bank0J4.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 13 i (Stream.powers 13) PTrace0Q13B0.s7 PTrace0Q13B0.d8 PTrace0Q13B0.t8 PTrace0Q13B0.s8 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.singleCheck 13 i (Stream.powers 13) PTrace0Q13B0.s7 PTrace0Q13B0.d8 PTrace0Q13B0.t8 PTrace0Q13B0.s8 (Bank0J3.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 13 i (Stream.powers 13) PTrace0Q13B0.s8 PTrace0Q13B0.d9 PTrace0Q13B0.t9 PTrace0Q13B0.s9 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.singleCheck 13 i (Stream.powers 13) PTrace0Q13B0.s8 PTrace0Q13B0.d9 PTrace0Q13B0.t9 PTrace0Q13B0.s9 (Bank0J2.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 13 i (Stream.powers 13) PTrace0Q13B0.s9 PTrace0Q13B0.d10 PTrace0Q13B0.t10 PTrace0Q13B0.s10 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.singleCheck 13 i (Stream.powers 13) PTrace0Q13B0.s9 PTrace0Q13B0.d10 PTrace0Q13B0.t10 PTrace0Q13B0.s10 (Bank0J1.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 13 i (Stream.powers 13) PTrace0Q13B0.s10 PTrace0Q13B0.d11 PTrace0Q13B0.t11 PTrace0Q13B0.s11 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.singleCheck 13 i (Stream.powers 13) PTrace0Q13B0.s10 PTrace0Q13B0.d11 PTrace0Q13B0.t11 PTrace0Q13B0.s11 (Bank0J0.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B0I11
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B1
def s0:Vec:=capsFixture 0 1 13 0 0
def s1:Vec:=capsFixture 0 1 13 1 0
def d1:Vec:=capsFixture 0 1 13 1 1
def t1:Vec:=capsFixture 0 1 13 1 2
def s2:Vec:=capsFixture 0 1 13 2 0
def d2:Vec:=capsFixture 0 1 13 2 1
def t2:Vec:=capsFixture 0 1 13 2 2
def s3:Vec:=capsFixture 0 1 13 3 0
def d3:Vec:=capsFixture 0 1 13 3 1
def t3:Vec:=capsFixture 0 1 13 3 2
def s4:Vec:=capsFixture 0 1 13 4 0
def d4:Vec:=capsFixture 0 1 13 4 1
def t4:Vec:=capsFixture 0 1 13 4 2
def s5:Vec:=capsFixture 0 1 13 5 0
def d5:Vec:=capsFixture 0 1 13 5 1
def t5:Vec:=capsFixture 0 1 13 5 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B1Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q13B1.s0 PEnds0J5.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.startCheck PTrace0Q13B1.s0 PEnds0J5.ends i=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B1Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B1I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 13 i (Stream.powers 13) PTrace0Q13B1.s0 PTrace0Q13B1.d1 PTrace0Q13B1.t1 PTrace0Q13B1.s1 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.singleCheck 13 i (Stream.powers 13) PTrace0Q13B1.s0 PTrace0Q13B1.d1 PTrace0Q13B1.t1 PTrace0Q13B1.s1 (Bank0J4.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B1I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B1I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 13 i (Stream.powers 13) PTrace0Q13B1.s1 PTrace0Q13B1.d2 PTrace0Q13B1.t2 PTrace0Q13B1.s2 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.singleCheck 13 i (Stream.powers 13) PTrace0Q13B1.s1 PTrace0Q13B1.d2 PTrace0Q13B1.t2 PTrace0Q13B1.s2 (Bank0J3.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B1I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B1I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 13 i (Stream.powers 13) PTrace0Q13B1.s2 PTrace0Q13B1.d3 PTrace0Q13B1.t3 PTrace0Q13B1.s3 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.singleCheck 13 i (Stream.powers 13) PTrace0Q13B1.s2 PTrace0Q13B1.d3 PTrace0Q13B1.t3 PTrace0Q13B1.s3 (Bank0J2.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B1I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B1I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 13 i (Stream.powers 13) PTrace0Q13B1.s3 PTrace0Q13B1.d4 PTrace0Q13B1.t4 PTrace0Q13B1.s4 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.singleCheck 13 i (Stream.powers 13) PTrace0Q13B1.s3 PTrace0Q13B1.d4 PTrace0Q13B1.t4 PTrace0Q13B1.s4 (Bank0J1.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B1I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B1I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 13 i (Stream.powers 13) PTrace0Q13B1.s4 PTrace0Q13B1.d5 PTrace0Q13B1.t5 PTrace0Q13B1.s5 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.singleCheck 13 i (Stream.powers 13) PTrace0Q13B1.s4 PTrace0Q13B1.d5 PTrace0Q13B1.t5 PTrace0Q13B1.s5 (Bank0J0.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q13B1I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q13
theorem values:(Stream.cost 8 13 PTrace0Q13B0.s11,Stream.cost 16 13 PTrace0Q13B0.s5,Stream.cost 8 13 PTrace0Q13B1.s5)=(51121598215189117483093062437090085,1493482631015599623948202793069059466471219918302313,1916056036763696269170321986287399051039300838134258):=by decide +kernel
#print axioms values
end F5Caps2833.Occupancy.NumericWeights.Light.PCost0Q13
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B0
def s0:Vec:=capsFixture 0 0 14 0 0
def s1:Vec:=capsFixture 0 0 14 1 0
def d1:Vec:=capsFixture 0 0 14 1 1
def t1:Vec:=capsFixture 0 0 14 1 2
def s2:Vec:=capsFixture 0 0 14 2 0
def d2:Vec:=capsFixture 0 0 14 2 1
def t2:Vec:=capsFixture 0 0 14 2 2
def s3:Vec:=capsFixture 0 0 14 3 0
def d3:Vec:=capsFixture 0 0 14 3 1
def t3:Vec:=capsFixture 0 0 14 3 2
def s4:Vec:=capsFixture 0 0 14 4 0
def d4:Vec:=capsFixture 0 0 14 4 1
def t4:Vec:=capsFixture 0 0 14 4 2
def s5:Vec:=capsFixture 0 0 14 5 0
def d5:Vec:=capsFixture 0 0 14 5 1
def t5:Vec:=capsFixture 0 0 14 5 2
def s6:Vec:=capsFixture 0 0 14 6 0
def d6:Vec:=capsFixture 0 0 14 6 1
def t6:Vec:=capsFixture 0 0 14 6 2
def s7:Vec:=capsFixture 0 0 14 7 0
def d7:Vec:=capsFixture 0 0 14 7 1
def t7:Vec:=capsFixture 0 0 14 7 2
def s8:Vec:=capsFixture 0 0 14 8 0
def d8:Vec:=capsFixture 0 0 14 8 1
def t8:Vec:=capsFixture 0 0 14 8 2
def s9:Vec:=capsFixture 0 0 14 9 0
def d9:Vec:=capsFixture 0 0 14 9 1
def t9:Vec:=capsFixture 0 0 14 9 2
def s10:Vec:=capsFixture 0 0 14 10 0
def d10:Vec:=capsFixture 0 0 14 10 1
def t10:Vec:=capsFixture 0 0 14 10 2
def s11:Vec:=capsFixture 0 0 14 11 0
def d11:Vec:=capsFixture 0 0 14 11 1
def t11:Vec:=capsFixture 0 0 14 11 2
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B0
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B0Start
private def checkIt (i:Nat):Bool:=Stream.startCheck PTrace0Q14B0.s0 PEnds0J11.ends i
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.startCheck PTrace0Q14B0.s0 PEnds0J11.ends i=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B0Start
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B0I1
private def checkIt (i:Nat):Bool:=Stream.singleCheck 14 i (Stream.powers 14) PTrace0Q14B0.s0 PTrace0Q14B0.d1 PTrace0Q14B0.t1 PTrace0Q14B0.s1 (Bank0J10.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.singleCheck 14 i (Stream.powers 14) PTrace0Q14B0.s0 PTrace0Q14B0.d1 PTrace0Q14B0.t1 PTrace0Q14B0.s1 (Bank0J10.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B0I1
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B0I2
private def checkIt (i:Nat):Bool:=Stream.singleCheck 14 i (Stream.powers 14) PTrace0Q14B0.s1 PTrace0Q14B0.d2 PTrace0Q14B0.t2 PTrace0Q14B0.s2 (Bank0J9.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.singleCheck 14 i (Stream.powers 14) PTrace0Q14B0.s1 PTrace0Q14B0.d2 PTrace0Q14B0.t2 PTrace0Q14B0.s2 (Bank0J9.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B0I2
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B0I3
private def checkIt (i:Nat):Bool:=Stream.singleCheck 14 i (Stream.powers 14) PTrace0Q14B0.s2 PTrace0Q14B0.d3 PTrace0Q14B0.t3 PTrace0Q14B0.s3 (Bank0J8.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.singleCheck 14 i (Stream.powers 14) PTrace0Q14B0.s2 PTrace0Q14B0.d3 PTrace0Q14B0.t3 PTrace0Q14B0.s3 (Bank0J8.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B0I3
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B0I4
private def checkIt (i:Nat):Bool:=Stream.singleCheck 14 i (Stream.powers 14) PTrace0Q14B0.s3 PTrace0Q14B0.d4 PTrace0Q14B0.t4 PTrace0Q14B0.s4 (Bank0J7.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.singleCheck 14 i (Stream.powers 14) PTrace0Q14B0.s3 PTrace0Q14B0.d4 PTrace0Q14B0.t4 PTrace0Q14B0.s4 (Bank0J7.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B0I4
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B0I5
private def checkIt (i:Nat):Bool:=Stream.singleCheck 14 i (Stream.powers 14) PTrace0Q14B0.s4 PTrace0Q14B0.d5 PTrace0Q14B0.t5 PTrace0Q14B0.s5 (Bank0J6.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.singleCheck 14 i (Stream.powers 14) PTrace0Q14B0.s4 PTrace0Q14B0.d5 PTrace0Q14B0.t5 PTrace0Q14B0.s5 (Bank0J6.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B0I5
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B0I6
private def checkIt (i:Nat):Bool:=Stream.singleCheck 14 i (Stream.powers 14) PTrace0Q14B0.s5 PTrace0Q14B0.d6 PTrace0Q14B0.t6 PTrace0Q14B0.s6 (Bank0J5.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.singleCheck 14 i (Stream.powers 14) PTrace0Q14B0.s5 PTrace0Q14B0.d6 PTrace0Q14B0.t6 PTrace0Q14B0.s6 (Bank0J5.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B0I6
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B0I7
private def checkIt (i:Nat):Bool:=Stream.singleCheck 14 i (Stream.powers 14) PTrace0Q14B0.s6 PTrace0Q14B0.d7 PTrace0Q14B0.t7 PTrace0Q14B0.s7 (Bank0J4.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.singleCheck 14 i (Stream.powers 14) PTrace0Q14B0.s6 PTrace0Q14B0.d7 PTrace0Q14B0.t7 PTrace0Q14B0.s7 (Bank0J4.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B0I7
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B0I8
private def checkIt (i:Nat):Bool:=Stream.singleCheck 14 i (Stream.powers 14) PTrace0Q14B0.s7 PTrace0Q14B0.d8 PTrace0Q14B0.t8 PTrace0Q14B0.s8 (Bank0J3.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.singleCheck 14 i (Stream.powers 14) PTrace0Q14B0.s7 PTrace0Q14B0.d8 PTrace0Q14B0.t8 PTrace0Q14B0.s8 (Bank0J3.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B0I8
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B0I9
private def checkIt (i:Nat):Bool:=Stream.singleCheck 14 i (Stream.powers 14) PTrace0Q14B0.s8 PTrace0Q14B0.d9 PTrace0Q14B0.t9 PTrace0Q14B0.s9 (Bank0J2.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.singleCheck 14 i (Stream.powers 14) PTrace0Q14B0.s8 PTrace0Q14B0.d9 PTrace0Q14B0.t9 PTrace0Q14B0.s9 (Bank0J2.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B0I9
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B0I10
private def checkIt (i:Nat):Bool:=Stream.singleCheck 14 i (Stream.powers 14) PTrace0Q14B0.s9 PTrace0Q14B0.d10 PTrace0Q14B0.t10 PTrace0Q14B0.s10 (Bank0J1.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.singleCheck 14 i (Stream.powers 14) PTrace0Q14B0.s9 PTrace0Q14B0.d10 PTrace0Q14B0.t10 PTrace0Q14B0.s10 (Bank0J1.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B0I10
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B0I11
private def checkIt (i:Nat):Bool:=Stream.singleCheck 14 i (Stream.powers 14) PTrace0Q14B0.s10 PTrace0Q14B0.d11 PTrace0Q14B0.t11 PTrace0Q14B0.s11 (Bank0J0.cols.getD i #[])
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.singleCheck 14 i (Stream.powers 14) PTrace0Q14B0.s10 PTrace0Q14B0.d11 PTrace0Q14B0.t11 PTrace0Q14B0.s11 (Bank0J0.cols.getD i #[])=true:=Stream.within through8 (Nat.zero_le i) (by omega)
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.PTrace0Q14B0I11
end
