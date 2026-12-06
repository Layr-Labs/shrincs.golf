import ShrincsGolfCandidate.Caps2833.Occupancy.StreamKernel
import ShrincsGolfCandidate.Caps2833.Occupancy.WitnessSmall

set_option Elab.async false

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At0
def rows:Vec:=vecWitness% (Stream.oneRow false 6 0)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 0)
private def checkIt (i:Nat):=Stream.kernelAt false 6 0 i rows cols
private theorem block0:Stream.checkRange 0 1 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤0):Stream.kernelAt false 6 0 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At0
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At1
def rows:Vec:=vecWitness% (Stream.oneRow false 6 1)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 1)
private def checkIt (i:Nat):=Stream.kernelAt false 6 1 i rows cols
private theorem block0:Stream.checkRange 0 2 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤1):Stream.kernelAt false 6 1 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At1
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At2
def rows:Vec:=vecWitness% (Stream.oneRow false 6 2)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 2)
private def checkIt (i:Nat):=Stream.kernelAt false 6 2 i rows cols
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.kernelAt false 6 2 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At2
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At3
def rows:Vec:=vecWitness% (Stream.oneRow false 6 3)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 3)
private def checkIt (i:Nat):=Stream.kernelAt false 6 3 i rows cols
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.kernelAt false 6 3 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At3
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At4
def rows:Vec:=vecWitness% (Stream.oneRow false 6 4)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 4)
private def checkIt (i:Nat):=Stream.kernelAt false 6 4 i rows cols
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.kernelAt false 6 4 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At4
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At5
def rows:Vec:=vecWitness% (Stream.oneRow false 6 5)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 5)
private def checkIt (i:Nat):=Stream.kernelAt false 6 5 i rows cols
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.kernelAt false 6 5 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At5
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At6
def rows:Vec:=vecWitness% (Stream.oneRow false 6 6)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 6)
private def checkIt (i:Nat):=Stream.kernelAt false 6 6 i rows cols
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.kernelAt false 6 6 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At6
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At7
def rows:Vec:=vecWitness% (Stream.oneRow false 6 7)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 7)
private def checkIt (i:Nat):=Stream.kernelAt false 6 7 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.kernelAt false 6 7 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At7
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At8
def rows:Vec:=vecWitness% (Stream.oneRow false 6 8)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 8)
private def checkIt (i:Nat):=Stream.kernelAt false 6 8 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.kernelAt false 6 8 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At8
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At9
def rows:Vec:=vecWitness% (Stream.oneRow false 6 9)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 9)
private def checkIt (i:Nat):=Stream.kernelAt false 6 9 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.kernelAt false 6 9 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At9
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At10
def rows:Vec:=vecWitness% (Stream.oneRow false 6 10)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 10)
private def checkIt (i:Nat):=Stream.kernelAt false 6 10 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.kernelAt false 6 10 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At10
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At11
def rows:Vec:=vecWitness% (Stream.oneRow false 6 11)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 11)
private def checkIt (i:Nat):=Stream.kernelAt false 6 11 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.kernelAt false 6 11 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At11
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At12
def rows:Vec:=vecWitness% (Stream.oneRow false 6 12)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 12)
private def checkIt (i:Nat):=Stream.kernelAt false 6 12 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.kernelAt false 6 12 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At12
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At13
def rows:Vec:=vecWitness% (Stream.oneRow false 6 13)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 13)
private def checkIt (i:Nat):=Stream.kernelAt false 6 13 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.kernelAt false 6 13 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At13
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At14
def rows:Vec:=vecWitness% (Stream.oneRow false 6 14)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 14)
private def checkIt (i:Nat):=Stream.kernelAt false 6 14 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.kernelAt false 6 14 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At14
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At15
def rows:Vec:=vecWitness% (Stream.oneRow false 6 15)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 15)
private def checkIt (i:Nat):=Stream.kernelAt false 6 15 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.kernelAt false 6 15 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At15
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At15.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At16
def rows:Vec:=vecWitness% (Stream.oneRow false 6 16)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 16)
private def checkIt (i:Nat):=Stream.kernelAt false 6 16 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.kernelAt false 6 16 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At16
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At17
def rows:Vec:=vecWitness% (Stream.oneRow false 6 17)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 17)
private def checkIt (i:Nat):=Stream.kernelAt false 6 17 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.kernelAt false 6 17 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At17
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At18
def rows:Vec:=vecWitness% (Stream.oneRow false 6 18)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 18)
private def checkIt (i:Nat):=Stream.kernelAt false 6 18 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.kernelAt false 6 18 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At18
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At19
def rows:Vec:=vecWitness% (Stream.oneRow false 6 19)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 19)
private def checkIt (i:Nat):=Stream.kernelAt false 6 19 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.kernelAt false 6 19 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At19
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At20
def rows:Vec:=vecWitness% (Stream.oneRow false 6 20)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 20)
private def checkIt (i:Nat):=Stream.kernelAt false 6 20 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.kernelAt false 6 20 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At20
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At21
def rows:Vec:=vecWitness% (Stream.oneRow false 6 21)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 21)
private def checkIt (i:Nat):=Stream.kernelAt false 6 21 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.kernelAt false 6 21 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At21
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At22
def rows:Vec:=vecWitness% (Stream.oneRow false 6 22)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 22)
private def checkIt (i:Nat):=Stream.kernelAt false 6 22 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.kernelAt false 6 22 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At22
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At23
def rows:Vec:=vecWitness% (Stream.oneRow false 6 23)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 23)
private def checkIt (i:Nat):=Stream.kernelAt false 6 23 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤23):Stream.kernelAt false 6 23 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At23
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At23.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At24
def rows:Vec:=vecWitness% (Stream.oneRow false 6 24)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 24)
private def checkIt (i:Nat):=Stream.kernelAt false 6 24 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.kernelAt false 6 24 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At24
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At25
def rows:Vec:=vecWitness% (Stream.oneRow false 6 25)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 25)
private def checkIt (i:Nat):=Stream.kernelAt false 6 25 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 2 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 26 checkIt=true:=Stream.together 0 24 2 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤25):Stream.kernelAt false 6 25 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At25
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At26
def rows:Vec:=vecWitness% (Stream.oneRow false 6 26)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 26)
private def checkIt (i:Nat):=Stream.kernelAt false 6 26 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 3 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 27 checkIt=true:=Stream.together 0 24 3 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤26):Stream.kernelAt false 6 26 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At26
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At27
def rows:Vec:=vecWitness% (Stream.oneRow false 6 27)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 27)
private def checkIt (i:Nat):=Stream.kernelAt false 6 27 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 4 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 28 checkIt=true:=Stream.together 0 24 4 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤27):Stream.kernelAt false 6 27 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At27
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At28
def rows:Vec:=vecWitness% (Stream.oneRow false 6 28)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 28)
private def checkIt (i:Nat):=Stream.kernelAt false 6 28 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.kernelAt false 6 28 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At28
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At29
def rows:Vec:=vecWitness% (Stream.oneRow false 6 29)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 29)
private def checkIt (i:Nat):=Stream.kernelAt false 6 29 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 6 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 30 checkIt=true:=Stream.together 0 24 6 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤29):Stream.kernelAt false 6 29 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At29
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At30
def rows:Vec:=vecWitness% (Stream.oneRow false 6 30)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 30)
private def checkIt (i:Nat):=Stream.kernelAt false 6 30 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 7 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 31 checkIt=true:=Stream.together 0 24 7 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤30):Stream.kernelAt false 6 30 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At30
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At31
def rows:Vec:=vecWitness% (Stream.oneRow false 6 31)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 31)
private def checkIt (i:Nat):=Stream.kernelAt false 6 31 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤31):Stream.kernelAt false 6 31 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At31
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At31.bounded
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At32
def rows:Vec:=vecWitness% (Stream.oneRow false 6 32)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 32)
private def checkIt (i:Nat):=Stream.kernelAt false 6 32 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 1 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 33 checkIt=true:=Stream.together 0 32 1 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤32):Stream.kernelAt false 6 32 i rows cols=true:=Stream.within through32 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At32
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At33
def rows:Vec:=vecWitness% (Stream.oneRow false 6 33)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 33)
private def checkIt (i:Nat):=Stream.kernelAt false 6 33 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 2 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 34 checkIt=true:=Stream.together 0 32 2 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤33):Stream.kernelAt false 6 33 i rows cols=true:=Stream.within through32 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At33
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At34
def rows:Vec:=vecWitness% (Stream.oneRow false 6 34)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 34)
private def checkIt (i:Nat):=Stream.kernelAt false 6 34 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 3 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 35 checkIt=true:=Stream.together 0 32 3 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤34):Stream.kernelAt false 6 34 i rows cols=true:=Stream.within through32 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At34
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At35
def rows:Vec:=vecWitness% (Stream.oneRow false 6 35)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 35)
private def checkIt (i:Nat):=Stream.kernelAt false 6 35 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 4 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 36 checkIt=true:=Stream.together 0 32 4 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤35):Stream.kernelAt false 6 35 i rows cols=true:=Stream.within through32 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At35
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At35.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At36
def rows:Vec:=vecWitness% (Stream.oneRow false 6 36)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 36)
private def checkIt (i:Nat):=Stream.kernelAt false 6 36 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 5 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 37 checkIt=true:=Stream.together 0 32 5 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤36):Stream.kernelAt false 6 36 i rows cols=true:=Stream.within through32 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At36
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At37
def rows:Vec:=vecWitness% (Stream.oneRow false 6 37)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 37)
private def checkIt (i:Nat):=Stream.kernelAt false 6 37 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 6 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 38 checkIt=true:=Stream.together 0 32 6 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤37):Stream.kernelAt false 6 37 i rows cols=true:=Stream.within through32 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At37
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At38
def rows:Vec:=vecWitness% (Stream.oneRow false 6 38)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 38)
private def checkIt (i:Nat):=Stream.kernelAt false 6 38 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 7 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 39 checkIt=true:=Stream.together 0 32 7 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤38):Stream.kernelAt false 6 38 i rows cols=true:=Stream.within through32 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At38
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At39
def rows:Vec:=vecWitness% (Stream.oneRow false 6 39)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 39)
private def checkIt (i:Nat):=Stream.kernelAt false 6 39 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤39):Stream.kernelAt false 6 39 i rows cols=true:=Stream.within through32 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At39
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At39.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At40
def rows:Vec:=vecWitness% (Stream.oneRow false 6 40)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 40)
private def checkIt (i:Nat):=Stream.kernelAt false 6 40 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 1 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 41 checkIt=true:=Stream.together 0 40 1 checkIt through32 block40
theorem bounded (i:Nat) (hi:i≤40):Stream.kernelAt false 6 40 i rows cols=true:=Stream.within through40 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At40
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At41
def rows:Vec:=vecWitness% (Stream.oneRow false 6 41)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 41)
private def checkIt (i:Nat):=Stream.kernelAt false 6 41 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 2 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 42 checkIt=true:=Stream.together 0 40 2 checkIt through32 block40
theorem bounded (i:Nat) (hi:i≤41):Stream.kernelAt false 6 41 i rows cols=true:=Stream.within through40 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At41
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At42
def rows:Vec:=vecWitness% (Stream.oneRow false 6 42)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 42)
private def checkIt (i:Nat):=Stream.kernelAt false 6 42 i rows cols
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
theorem bounded (i:Nat) (hi:i≤42):Stream.kernelAt false 6 42 i rows cols=true:=Stream.within through40 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At42
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At43
def rows:Vec:=vecWitness% (Stream.oneRow false 6 43)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 43)
private def checkIt (i:Nat):=Stream.kernelAt false 6 43 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 4 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 44 checkIt=true:=Stream.together 0 40 4 checkIt through32 block40
theorem bounded (i:Nat) (hi:i≤43):Stream.kernelAt false 6 43 i rows cols=true:=Stream.within through40 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At43
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At43.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At44
def rows:Vec:=vecWitness% (Stream.oneRow false 6 44)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 44)
private def checkIt (i:Nat):=Stream.kernelAt false 6 44 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 5 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 45 checkIt=true:=Stream.together 0 40 5 checkIt through32 block40
theorem bounded (i:Nat) (hi:i≤44):Stream.kernelAt false 6 44 i rows cols=true:=Stream.within through40 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At44
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At45
def rows:Vec:=vecWitness% (Stream.oneRow false 6 45)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 45)
private def checkIt (i:Nat):=Stream.kernelAt false 6 45 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 6 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 46 checkIt=true:=Stream.together 0 40 6 checkIt through32 block40
theorem bounded (i:Nat) (hi:i≤45):Stream.kernelAt false 6 45 i rows cols=true:=Stream.within through40 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At45
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At46
def rows:Vec:=vecWitness% (Stream.oneRow false 6 46)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 46)
private def checkIt (i:Nat):=Stream.kernelAt false 6 46 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 7 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 47 checkIt=true:=Stream.together 0 40 7 checkIt through32 block40
theorem bounded (i:Nat) (hi:i≤46):Stream.kernelAt false 6 46 i rows cols=true:=Stream.within through40 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At46
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At47
def rows:Vec:=vecWitness% (Stream.oneRow false 6 47)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 47)
private def checkIt (i:Nat):=Stream.kernelAt false 6 47 i rows cols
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
theorem bounded (i:Nat) (hi:i≤47):Stream.kernelAt false 6 47 i rows cols=true:=Stream.within through40 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At47
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At47.bounded
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At48
def rows:Vec:=vecWitness% (Stream.oneRow false 6 48)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 48)
private def checkIt (i:Nat):=Stream.kernelAt false 6 48 i rows cols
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
theorem bounded (i:Nat) (hi:i≤48):Stream.kernelAt false 6 48 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At48
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At49
def rows:Vec:=vecWitness% (Stream.oneRow false 6 49)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 49)
private def checkIt (i:Nat):=Stream.kernelAt false 6 49 i rows cols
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
theorem bounded (i:Nat) (hi:i≤49):Stream.kernelAt false 6 49 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At49
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At49.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At50
def rows:Vec:=vecWitness% (Stream.oneRow false 6 50)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 50)
private def checkIt (i:Nat):=Stream.kernelAt false 6 50 i rows cols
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
theorem bounded (i:Nat) (hi:i≤50):Stream.kernelAt false 6 50 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At50
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At51
def rows:Vec:=vecWitness% (Stream.oneRow false 6 51)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 51)
private def checkIt (i:Nat):=Stream.kernelAt false 6 51 i rows cols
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
theorem bounded (i:Nat) (hi:i≤51):Stream.kernelAt false 6 51 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At51
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At51.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At52
def rows:Vec:=vecWitness% (Stream.oneRow false 6 52)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 52)
private def checkIt (i:Nat):=Stream.kernelAt false 6 52 i rows cols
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
theorem bounded (i:Nat) (hi:i≤52):Stream.kernelAt false 6 52 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At52
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At53
def rows:Vec:=vecWitness% (Stream.oneRow false 6 53)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 53)
private def checkIt (i:Nat):=Stream.kernelAt false 6 53 i rows cols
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
theorem bounded (i:Nat) (hi:i≤53):Stream.kernelAt false 6 53 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At53
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At53.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At54
def rows:Vec:=vecWitness% (Stream.oneRow false 6 54)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 54)
private def checkIt (i:Nat):=Stream.kernelAt false 6 54 i rows cols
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
theorem bounded (i:Nat) (hi:i≤54):Stream.kernelAt false 6 54 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At54
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At55
def rows:Vec:=vecWitness% (Stream.oneRow false 6 55)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 55)
private def checkIt (i:Nat):=Stream.kernelAt false 6 55 i rows cols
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
theorem bounded (i:Nat) (hi:i≤55):Stream.kernelAt false 6 55 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At55
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At55.bounded
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At56
def rows:Vec:=vecWitness% (Stream.oneRow false 6 56)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 56)
private def checkIt (i:Nat):=Stream.kernelAt false 6 56 i rows cols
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
theorem bounded (i:Nat) (hi:i≤56):Stream.kernelAt false 6 56 i rows cols=true:=Stream.within through56 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At56
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At57
def rows:Vec:=vecWitness% (Stream.oneRow false 6 57)
def cols:Vec:=vecWitness% (Stream.oneColumn false 6 57)
private def checkIt (i:Nat):=Stream.kernelAt false 6 57 i rows cols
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
theorem bounded (i:Nat) (hi:i≤57):Stream.kernelAt false 6 57 i rows cols=true:=Stream.within through56 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At57
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6.At57.bounded
end

section
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
def rows:Mat:=#[At0.rows,At1.rows,At2.rows,At3.rows,At4.rows,At5.rows,At6.rows,At7.rows,At8.rows,At9.rows,At10.rows,At11.rows,At12.rows,At13.rows,At14.rows,At15.rows,At16.rows,At17.rows,At18.rows,At19.rows,At20.rows,At21.rows,At22.rows,At23.rows,At24.rows,At25.rows,At26.rows,At27.rows,At28.rows,At29.rows,At30.rows,At31.rows,At32.rows,At33.rows,At34.rows,At35.rows,At36.rows,At37.rows,At38.rows,At39.rows,At40.rows,At41.rows,At42.rows,At43.rows,At44.rows,At45.rows,At46.rows,At47.rows,At48.rows,At49.rows,At50.rows,At51.rows,At52.rows,At53.rows,At54.rows,At55.rows,At56.rows,At57.rows]
def cols:Mat:=#[At0.cols,At1.cols,At2.cols,At3.cols,At4.cols,At5.cols,At6.cols,At7.cols,At8.cols,At9.cols,At10.cols,At11.cols,At12.cols,At13.cols,At14.cols,At15.cols,At16.cols,At17.cols,At18.cols,At19.cols,At20.cols,At21.cols,At22.cols,At23.cols,At24.cols,At25.cols,At26.cols,At27.cols,At28.cols,At29.cols,At30.cols,At31.cols,At32.cols,At33.cols,At34.cols,At35.cols,At36.cols,At37.cols,At38.cols,At39.cols,At40.cols,At41.cols,At42.cols,At43.cols,At44.cols,At45.cols,At46.cols,At47.cols,At48.cols,At49.cols,At50.cols,At51.cols,At52.cols,At53.cols,At54.cols,At55.cols,At56.cols,At57.cols]
theorem bounded (z:Nat) (hz:z≤57) (i:Nat) (hi:i≤z):Stream.kernelAt false 6 z i (rows.getD z #[]) (cols.getD z #[])=true:=by
  have h (x:Fin 58):∀m,m≤x.val→Stream.kernelAt false 6 x.val m (rows.getD x.val #[]) (cols.getD x.val #[])=true:=Fin.cases At0.bounded (fun b=>Fin.cases At1.bounded (fun b=>Fin.cases At2.bounded (fun b=>Fin.cases At3.bounded (fun b=>Fin.cases At4.bounded (fun b=>Fin.cases At5.bounded (fun b=>Fin.cases At6.bounded (fun b=>Fin.cases At7.bounded (fun b=>Fin.cases At8.bounded (fun b=>Fin.cases At9.bounded (fun b=>Fin.cases At10.bounded (fun b=>Fin.cases At11.bounded (fun b=>Fin.cases At12.bounded (fun b=>Fin.cases At13.bounded (fun b=>Fin.cases At14.bounded (fun b=>Fin.cases At15.bounded (fun b=>Fin.cases At16.bounded (fun b=>Fin.cases At17.bounded (fun b=>Fin.cases At18.bounded (fun b=>Fin.cases At19.bounded (fun b=>Fin.cases At20.bounded (fun b=>Fin.cases At21.bounded (fun b=>Fin.cases At22.bounded (fun b=>Fin.cases At23.bounded (fun b=>Fin.cases At24.bounded (fun b=>Fin.cases At25.bounded (fun b=>Fin.cases At26.bounded (fun b=>Fin.cases At27.bounded (fun b=>Fin.cases At28.bounded (fun b=>Fin.cases At29.bounded (fun b=>Fin.cases At30.bounded (fun b=>Fin.cases At31.bounded (fun b=>Fin.cases At32.bounded (fun b=>Fin.cases At33.bounded (fun b=>Fin.cases At34.bounded (fun b=>Fin.cases At35.bounded (fun b=>Fin.cases At36.bounded (fun b=>Fin.cases At37.bounded (fun b=>Fin.cases At38.bounded (fun b=>Fin.cases At39.bounded (fun b=>Fin.cases At40.bounded (fun b=>Fin.cases At41.bounded (fun b=>Fin.cases At42.bounded (fun b=>Fin.cases At43.bounded (fun b=>Fin.cases At44.bounded (fun b=>Fin.cases At45.bounded (fun b=>Fin.cases At46.bounded (fun b=>Fin.cases At47.bounded (fun b=>Fin.cases At48.bounded (fun b=>Fin.cases At49.bounded (fun b=>Fin.cases At50.bounded (fun b=>Fin.cases At51.bounded (fun b=>Fin.cases At52.bounded (fun b=>Fin.cases At53.bounded (fun b=>Fin.cases At54.bounded (fun b=>Fin.cases At55.bounded (fun b=>Fin.cases At56.bounded (fun b=>Fin.cases At57.bounded (fun b=>Fin.elim0 b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) x
  exact h ⟨z,by omega⟩ i hi
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J6
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At0
def rows:Vec:=vecWitness% (Stream.oneRow false 7 0)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 0)
private def checkIt (i:Nat):=Stream.kernelAt false 7 0 i rows cols
private theorem block0:Stream.checkRange 0 1 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤0):Stream.kernelAt false 7 0 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At0
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At1
def rows:Vec:=vecWitness% (Stream.oneRow false 7 1)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 1)
private def checkIt (i:Nat):=Stream.kernelAt false 7 1 i rows cols
private theorem block0:Stream.checkRange 0 2 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤1):Stream.kernelAt false 7 1 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At1
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At2
def rows:Vec:=vecWitness% (Stream.oneRow false 7 2)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 2)
private def checkIt (i:Nat):=Stream.kernelAt false 7 2 i rows cols
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.kernelAt false 7 2 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At2
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At3
def rows:Vec:=vecWitness% (Stream.oneRow false 7 3)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 3)
private def checkIt (i:Nat):=Stream.kernelAt false 7 3 i rows cols
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.kernelAt false 7 3 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At3
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At4
def rows:Vec:=vecWitness% (Stream.oneRow false 7 4)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 4)
private def checkIt (i:Nat):=Stream.kernelAt false 7 4 i rows cols
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.kernelAt false 7 4 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At4
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At5
def rows:Vec:=vecWitness% (Stream.oneRow false 7 5)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 5)
private def checkIt (i:Nat):=Stream.kernelAt false 7 5 i rows cols
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.kernelAt false 7 5 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At5
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At6
def rows:Vec:=vecWitness% (Stream.oneRow false 7 6)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 6)
private def checkIt (i:Nat):=Stream.kernelAt false 7 6 i rows cols
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.kernelAt false 7 6 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At6
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At7
def rows:Vec:=vecWitness% (Stream.oneRow false 7 7)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 7)
private def checkIt (i:Nat):=Stream.kernelAt false 7 7 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.kernelAt false 7 7 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At7
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At8
def rows:Vec:=vecWitness% (Stream.oneRow false 7 8)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 8)
private def checkIt (i:Nat):=Stream.kernelAt false 7 8 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.kernelAt false 7 8 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At8
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At9
def rows:Vec:=vecWitness% (Stream.oneRow false 7 9)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 9)
private def checkIt (i:Nat):=Stream.kernelAt false 7 9 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.kernelAt false 7 9 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At9
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At10
def rows:Vec:=vecWitness% (Stream.oneRow false 7 10)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 10)
private def checkIt (i:Nat):=Stream.kernelAt false 7 10 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.kernelAt false 7 10 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At10
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At11
def rows:Vec:=vecWitness% (Stream.oneRow false 7 11)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 11)
private def checkIt (i:Nat):=Stream.kernelAt false 7 11 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.kernelAt false 7 11 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At11
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At12
def rows:Vec:=vecWitness% (Stream.oneRow false 7 12)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 12)
private def checkIt (i:Nat):=Stream.kernelAt false 7 12 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.kernelAt false 7 12 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At12
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At13
def rows:Vec:=vecWitness% (Stream.oneRow false 7 13)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 13)
private def checkIt (i:Nat):=Stream.kernelAt false 7 13 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.kernelAt false 7 13 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At13
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At14
def rows:Vec:=vecWitness% (Stream.oneRow false 7 14)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 14)
private def checkIt (i:Nat):=Stream.kernelAt false 7 14 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.kernelAt false 7 14 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At14
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At15
def rows:Vec:=vecWitness% (Stream.oneRow false 7 15)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 15)
private def checkIt (i:Nat):=Stream.kernelAt false 7 15 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.kernelAt false 7 15 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At15
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At15.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At16
def rows:Vec:=vecWitness% (Stream.oneRow false 7 16)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 16)
private def checkIt (i:Nat):=Stream.kernelAt false 7 16 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.kernelAt false 7 16 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At16
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At17
def rows:Vec:=vecWitness% (Stream.oneRow false 7 17)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 17)
private def checkIt (i:Nat):=Stream.kernelAt false 7 17 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.kernelAt false 7 17 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At17
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At18
def rows:Vec:=vecWitness% (Stream.oneRow false 7 18)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 18)
private def checkIt (i:Nat):=Stream.kernelAt false 7 18 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.kernelAt false 7 18 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At18
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At19
def rows:Vec:=vecWitness% (Stream.oneRow false 7 19)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 19)
private def checkIt (i:Nat):=Stream.kernelAt false 7 19 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.kernelAt false 7 19 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At19
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At20
def rows:Vec:=vecWitness% (Stream.oneRow false 7 20)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 20)
private def checkIt (i:Nat):=Stream.kernelAt false 7 20 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.kernelAt false 7 20 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At20
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At21
def rows:Vec:=vecWitness% (Stream.oneRow false 7 21)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 21)
private def checkIt (i:Nat):=Stream.kernelAt false 7 21 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.kernelAt false 7 21 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At21
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At22
def rows:Vec:=vecWitness% (Stream.oneRow false 7 22)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 22)
private def checkIt (i:Nat):=Stream.kernelAt false 7 22 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.kernelAt false 7 22 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At22
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At23
def rows:Vec:=vecWitness% (Stream.oneRow false 7 23)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 23)
private def checkIt (i:Nat):=Stream.kernelAt false 7 23 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤23):Stream.kernelAt false 7 23 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At23
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At23.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At24
def rows:Vec:=vecWitness% (Stream.oneRow false 7 24)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 24)
private def checkIt (i:Nat):=Stream.kernelAt false 7 24 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.kernelAt false 7 24 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At24
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At25
def rows:Vec:=vecWitness% (Stream.oneRow false 7 25)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 25)
private def checkIt (i:Nat):=Stream.kernelAt false 7 25 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 2 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 26 checkIt=true:=Stream.together 0 24 2 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤25):Stream.kernelAt false 7 25 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At25
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At26
def rows:Vec:=vecWitness% (Stream.oneRow false 7 26)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 26)
private def checkIt (i:Nat):=Stream.kernelAt false 7 26 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 3 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 27 checkIt=true:=Stream.together 0 24 3 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤26):Stream.kernelAt false 7 26 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At26
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At27
def rows:Vec:=vecWitness% (Stream.oneRow false 7 27)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 27)
private def checkIt (i:Nat):=Stream.kernelAt false 7 27 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 4 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 28 checkIt=true:=Stream.together 0 24 4 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤27):Stream.kernelAt false 7 27 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At27
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At28
def rows:Vec:=vecWitness% (Stream.oneRow false 7 28)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 28)
private def checkIt (i:Nat):=Stream.kernelAt false 7 28 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.kernelAt false 7 28 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At28
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At29
def rows:Vec:=vecWitness% (Stream.oneRow false 7 29)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 29)
private def checkIt (i:Nat):=Stream.kernelAt false 7 29 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 6 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 30 checkIt=true:=Stream.together 0 24 6 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤29):Stream.kernelAt false 7 29 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At29
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At30
def rows:Vec:=vecWitness% (Stream.oneRow false 7 30)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 30)
private def checkIt (i:Nat):=Stream.kernelAt false 7 30 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 7 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 31 checkIt=true:=Stream.together 0 24 7 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤30):Stream.kernelAt false 7 30 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At30
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At31
def rows:Vec:=vecWitness% (Stream.oneRow false 7 31)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 31)
private def checkIt (i:Nat):=Stream.kernelAt false 7 31 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤31):Stream.kernelAt false 7 31 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At31
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At31.bounded
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At32
def rows:Vec:=vecWitness% (Stream.oneRow false 7 32)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 32)
private def checkIt (i:Nat):=Stream.kernelAt false 7 32 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 1 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 33 checkIt=true:=Stream.together 0 32 1 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤32):Stream.kernelAt false 7 32 i rows cols=true:=Stream.within through32 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At32
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At33
def rows:Vec:=vecWitness% (Stream.oneRow false 7 33)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 33)
private def checkIt (i:Nat):=Stream.kernelAt false 7 33 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 2 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 34 checkIt=true:=Stream.together 0 32 2 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤33):Stream.kernelAt false 7 33 i rows cols=true:=Stream.within through32 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At33
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At34
def rows:Vec:=vecWitness% (Stream.oneRow false 7 34)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 34)
private def checkIt (i:Nat):=Stream.kernelAt false 7 34 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 3 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 35 checkIt=true:=Stream.together 0 32 3 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤34):Stream.kernelAt false 7 34 i rows cols=true:=Stream.within through32 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At34
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At35
def rows:Vec:=vecWitness% (Stream.oneRow false 7 35)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 35)
private def checkIt (i:Nat):=Stream.kernelAt false 7 35 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 4 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 36 checkIt=true:=Stream.together 0 32 4 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤35):Stream.kernelAt false 7 35 i rows cols=true:=Stream.within through32 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At35
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At35.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At36
def rows:Vec:=vecWitness% (Stream.oneRow false 7 36)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 36)
private def checkIt (i:Nat):=Stream.kernelAt false 7 36 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 5 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 37 checkIt=true:=Stream.together 0 32 5 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤36):Stream.kernelAt false 7 36 i rows cols=true:=Stream.within through32 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At36
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At37
def rows:Vec:=vecWitness% (Stream.oneRow false 7 37)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 37)
private def checkIt (i:Nat):=Stream.kernelAt false 7 37 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 6 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 38 checkIt=true:=Stream.together 0 32 6 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤37):Stream.kernelAt false 7 37 i rows cols=true:=Stream.within through32 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At37
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At38
def rows:Vec:=vecWitness% (Stream.oneRow false 7 38)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 38)
private def checkIt (i:Nat):=Stream.kernelAt false 7 38 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 7 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 39 checkIt=true:=Stream.together 0 32 7 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤38):Stream.kernelAt false 7 38 i rows cols=true:=Stream.within through32 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At38
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At39
def rows:Vec:=vecWitness% (Stream.oneRow false 7 39)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 39)
private def checkIt (i:Nat):=Stream.kernelAt false 7 39 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤39):Stream.kernelAt false 7 39 i rows cols=true:=Stream.within through32 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At39
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At39.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At40
def rows:Vec:=vecWitness% (Stream.oneRow false 7 40)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 40)
private def checkIt (i:Nat):=Stream.kernelAt false 7 40 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 1 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 41 checkIt=true:=Stream.together 0 40 1 checkIt through32 block40
theorem bounded (i:Nat) (hi:i≤40):Stream.kernelAt false 7 40 i rows cols=true:=Stream.within through40 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At40
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At41
def rows:Vec:=vecWitness% (Stream.oneRow false 7 41)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 41)
private def checkIt (i:Nat):=Stream.kernelAt false 7 41 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 2 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 42 checkIt=true:=Stream.together 0 40 2 checkIt through32 block40
theorem bounded (i:Nat) (hi:i≤41):Stream.kernelAt false 7 41 i rows cols=true:=Stream.within through40 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At41
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At42
def rows:Vec:=vecWitness% (Stream.oneRow false 7 42)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 42)
private def checkIt (i:Nat):=Stream.kernelAt false 7 42 i rows cols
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
theorem bounded (i:Nat) (hi:i≤42):Stream.kernelAt false 7 42 i rows cols=true:=Stream.within through40 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At42
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At43
def rows:Vec:=vecWitness% (Stream.oneRow false 7 43)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 43)
private def checkIt (i:Nat):=Stream.kernelAt false 7 43 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 4 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 44 checkIt=true:=Stream.together 0 40 4 checkIt through32 block40
theorem bounded (i:Nat) (hi:i≤43):Stream.kernelAt false 7 43 i rows cols=true:=Stream.within through40 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At43
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At43.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At44
def rows:Vec:=vecWitness% (Stream.oneRow false 7 44)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 44)
private def checkIt (i:Nat):=Stream.kernelAt false 7 44 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 5 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 45 checkIt=true:=Stream.together 0 40 5 checkIt through32 block40
theorem bounded (i:Nat) (hi:i≤44):Stream.kernelAt false 7 44 i rows cols=true:=Stream.within through40 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At44
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At45
def rows:Vec:=vecWitness% (Stream.oneRow false 7 45)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 45)
private def checkIt (i:Nat):=Stream.kernelAt false 7 45 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 6 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 46 checkIt=true:=Stream.together 0 40 6 checkIt through32 block40
theorem bounded (i:Nat) (hi:i≤45):Stream.kernelAt false 7 45 i rows cols=true:=Stream.within through40 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At45
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At46
def rows:Vec:=vecWitness% (Stream.oneRow false 7 46)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 46)
private def checkIt (i:Nat):=Stream.kernelAt false 7 46 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
private theorem block40:Stream.checkRange 40 7 checkIt=true:=by decide +kernel
private theorem through40:Stream.checkRange 0 47 checkIt=true:=Stream.together 0 40 7 checkIt through32 block40
theorem bounded (i:Nat) (hi:i≤46):Stream.kernelAt false 7 46 i rows cols=true:=Stream.within through40 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At46
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At47
def rows:Vec:=vecWitness% (Stream.oneRow false 7 47)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 47)
private def checkIt (i:Nat):=Stream.kernelAt false 7 47 i rows cols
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
theorem bounded (i:Nat) (hi:i≤47):Stream.kernelAt false 7 47 i rows cols=true:=Stream.within through40 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At47
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At47.bounded
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At48
def rows:Vec:=vecWitness% (Stream.oneRow false 7 48)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 48)
private def checkIt (i:Nat):=Stream.kernelAt false 7 48 i rows cols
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
theorem bounded (i:Nat) (hi:i≤48):Stream.kernelAt false 7 48 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At48
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At49
def rows:Vec:=vecWitness% (Stream.oneRow false 7 49)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 49)
private def checkIt (i:Nat):=Stream.kernelAt false 7 49 i rows cols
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
theorem bounded (i:Nat) (hi:i≤49):Stream.kernelAt false 7 49 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At49
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At49.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At50
def rows:Vec:=vecWitness% (Stream.oneRow false 7 50)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 50)
private def checkIt (i:Nat):=Stream.kernelAt false 7 50 i rows cols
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
theorem bounded (i:Nat) (hi:i≤50):Stream.kernelAt false 7 50 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At50
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At51
def rows:Vec:=vecWitness% (Stream.oneRow false 7 51)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 51)
private def checkIt (i:Nat):=Stream.kernelAt false 7 51 i rows cols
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
theorem bounded (i:Nat) (hi:i≤51):Stream.kernelAt false 7 51 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At51
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At51.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At52
def rows:Vec:=vecWitness% (Stream.oneRow false 7 52)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 52)
private def checkIt (i:Nat):=Stream.kernelAt false 7 52 i rows cols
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
theorem bounded (i:Nat) (hi:i≤52):Stream.kernelAt false 7 52 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At52
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At53
def rows:Vec:=vecWitness% (Stream.oneRow false 7 53)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 53)
private def checkIt (i:Nat):=Stream.kernelAt false 7 53 i rows cols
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
theorem bounded (i:Nat) (hi:i≤53):Stream.kernelAt false 7 53 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At53
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At53.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At54
def rows:Vec:=vecWitness% (Stream.oneRow false 7 54)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 54)
private def checkIt (i:Nat):=Stream.kernelAt false 7 54 i rows cols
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
theorem bounded (i:Nat) (hi:i≤54):Stream.kernelAt false 7 54 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At54
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At55
def rows:Vec:=vecWitness% (Stream.oneRow false 7 55)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 55)
private def checkIt (i:Nat):=Stream.kernelAt false 7 55 i rows cols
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
theorem bounded (i:Nat) (hi:i≤55):Stream.kernelAt false 7 55 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At55
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At55.bounded
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At56
def rows:Vec:=vecWitness% (Stream.oneRow false 7 56)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 56)
private def checkIt (i:Nat):=Stream.kernelAt false 7 56 i rows cols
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
theorem bounded (i:Nat) (hi:i≤56):Stream.kernelAt false 7 56 i rows cols=true:=Stream.within through56 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At56
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At57
def rows:Vec:=vecWitness% (Stream.oneRow false 7 57)
def cols:Vec:=vecWitness% (Stream.oneColumn false 7 57)
private def checkIt (i:Nat):=Stream.kernelAt false 7 57 i rows cols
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
theorem bounded (i:Nat) (hi:i≤57):Stream.kernelAt false 7 57 i rows cols=true:=Stream.within through56 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At57
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7.At57.bounded
end

section
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
def rows:Mat:=#[At0.rows,At1.rows,At2.rows,At3.rows,At4.rows,At5.rows,At6.rows,At7.rows,At8.rows,At9.rows,At10.rows,At11.rows,At12.rows,At13.rows,At14.rows,At15.rows,At16.rows,At17.rows,At18.rows,At19.rows,At20.rows,At21.rows,At22.rows,At23.rows,At24.rows,At25.rows,At26.rows,At27.rows,At28.rows,At29.rows,At30.rows,At31.rows,At32.rows,At33.rows,At34.rows,At35.rows,At36.rows,At37.rows,At38.rows,At39.rows,At40.rows,At41.rows,At42.rows,At43.rows,At44.rows,At45.rows,At46.rows,At47.rows,At48.rows,At49.rows,At50.rows,At51.rows,At52.rows,At53.rows,At54.rows,At55.rows,At56.rows,At57.rows]
def cols:Mat:=#[At0.cols,At1.cols,At2.cols,At3.cols,At4.cols,At5.cols,At6.cols,At7.cols,At8.cols,At9.cols,At10.cols,At11.cols,At12.cols,At13.cols,At14.cols,At15.cols,At16.cols,At17.cols,At18.cols,At19.cols,At20.cols,At21.cols,At22.cols,At23.cols,At24.cols,At25.cols,At26.cols,At27.cols,At28.cols,At29.cols,At30.cols,At31.cols,At32.cols,At33.cols,At34.cols,At35.cols,At36.cols,At37.cols,At38.cols,At39.cols,At40.cols,At41.cols,At42.cols,At43.cols,At44.cols,At45.cols,At46.cols,At47.cols,At48.cols,At49.cols,At50.cols,At51.cols,At52.cols,At53.cols,At54.cols,At55.cols,At56.cols,At57.cols]
theorem bounded (z:Nat) (hz:z≤57) (i:Nat) (hi:i≤z):Stream.kernelAt false 7 z i (rows.getD z #[]) (cols.getD z #[])=true:=by
  have h (x:Fin 58):∀m,m≤x.val→Stream.kernelAt false 7 x.val m (rows.getD x.val #[]) (cols.getD x.val #[])=true:=Fin.cases At0.bounded (fun b=>Fin.cases At1.bounded (fun b=>Fin.cases At2.bounded (fun b=>Fin.cases At3.bounded (fun b=>Fin.cases At4.bounded (fun b=>Fin.cases At5.bounded (fun b=>Fin.cases At6.bounded (fun b=>Fin.cases At7.bounded (fun b=>Fin.cases At8.bounded (fun b=>Fin.cases At9.bounded (fun b=>Fin.cases At10.bounded (fun b=>Fin.cases At11.bounded (fun b=>Fin.cases At12.bounded (fun b=>Fin.cases At13.bounded (fun b=>Fin.cases At14.bounded (fun b=>Fin.cases At15.bounded (fun b=>Fin.cases At16.bounded (fun b=>Fin.cases At17.bounded (fun b=>Fin.cases At18.bounded (fun b=>Fin.cases At19.bounded (fun b=>Fin.cases At20.bounded (fun b=>Fin.cases At21.bounded (fun b=>Fin.cases At22.bounded (fun b=>Fin.cases At23.bounded (fun b=>Fin.cases At24.bounded (fun b=>Fin.cases At25.bounded (fun b=>Fin.cases At26.bounded (fun b=>Fin.cases At27.bounded (fun b=>Fin.cases At28.bounded (fun b=>Fin.cases At29.bounded (fun b=>Fin.cases At30.bounded (fun b=>Fin.cases At31.bounded (fun b=>Fin.cases At32.bounded (fun b=>Fin.cases At33.bounded (fun b=>Fin.cases At34.bounded (fun b=>Fin.cases At35.bounded (fun b=>Fin.cases At36.bounded (fun b=>Fin.cases At37.bounded (fun b=>Fin.cases At38.bounded (fun b=>Fin.cases At39.bounded (fun b=>Fin.cases At40.bounded (fun b=>Fin.cases At41.bounded (fun b=>Fin.cases At42.bounded (fun b=>Fin.cases At43.bounded (fun b=>Fin.cases At44.bounded (fun b=>Fin.cases At45.bounded (fun b=>Fin.cases At46.bounded (fun b=>Fin.cases At47.bounded (fun b=>Fin.cases At48.bounded (fun b=>Fin.cases At49.bounded (fun b=>Fin.cases At50.bounded (fun b=>Fin.cases At51.bounded (fun b=>Fin.cases At52.bounded (fun b=>Fin.cases At53.bounded (fun b=>Fin.cases At54.bounded (fun b=>Fin.cases At55.bounded (fun b=>Fin.cases At56.bounded (fun b=>Fin.cases At57.bounded (fun b=>Fin.elim0 b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) x
  exact h ⟨z,by omega⟩ i hi
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J7
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At0
def rows:Vec:=vecWitness% (Stream.oneRow false 8 0)
def cols:Vec:=vecWitness% (Stream.oneColumn false 8 0)
private def checkIt (i:Nat):=Stream.kernelAt false 8 0 i rows cols
private theorem block0:Stream.checkRange 0 1 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤0):Stream.kernelAt false 8 0 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At0
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At1
def rows:Vec:=vecWitness% (Stream.oneRow false 8 1)
def cols:Vec:=vecWitness% (Stream.oneColumn false 8 1)
private def checkIt (i:Nat):=Stream.kernelAt false 8 1 i rows cols
private theorem block0:Stream.checkRange 0 2 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤1):Stream.kernelAt false 8 1 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At1
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At2
def rows:Vec:=vecWitness% (Stream.oneRow false 8 2)
def cols:Vec:=vecWitness% (Stream.oneColumn false 8 2)
private def checkIt (i:Nat):=Stream.kernelAt false 8 2 i rows cols
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.kernelAt false 8 2 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At2
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At3
def rows:Vec:=vecWitness% (Stream.oneRow false 8 3)
def cols:Vec:=vecWitness% (Stream.oneColumn false 8 3)
private def checkIt (i:Nat):=Stream.kernelAt false 8 3 i rows cols
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.kernelAt false 8 3 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At3
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At4
def rows:Vec:=vecWitness% (Stream.oneRow false 8 4)
def cols:Vec:=vecWitness% (Stream.oneColumn false 8 4)
private def checkIt (i:Nat):=Stream.kernelAt false 8 4 i rows cols
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.kernelAt false 8 4 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At4
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At5
def rows:Vec:=vecWitness% (Stream.oneRow false 8 5)
def cols:Vec:=vecWitness% (Stream.oneColumn false 8 5)
private def checkIt (i:Nat):=Stream.kernelAt false 8 5 i rows cols
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.kernelAt false 8 5 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At5
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At6
def rows:Vec:=vecWitness% (Stream.oneRow false 8 6)
def cols:Vec:=vecWitness% (Stream.oneColumn false 8 6)
private def checkIt (i:Nat):=Stream.kernelAt false 8 6 i rows cols
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.kernelAt false 8 6 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At6
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At7
def rows:Vec:=vecWitness% (Stream.oneRow false 8 7)
def cols:Vec:=vecWitness% (Stream.oneColumn false 8 7)
private def checkIt (i:Nat):=Stream.kernelAt false 8 7 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.kernelAt false 8 7 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At7
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At8
def rows:Vec:=vecWitness% (Stream.oneRow false 8 8)
def cols:Vec:=vecWitness% (Stream.oneColumn false 8 8)
private def checkIt (i:Nat):=Stream.kernelAt false 8 8 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.kernelAt false 8 8 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At8
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At9
def rows:Vec:=vecWitness% (Stream.oneRow false 8 9)
def cols:Vec:=vecWitness% (Stream.oneColumn false 8 9)
private def checkIt (i:Nat):=Stream.kernelAt false 8 9 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.kernelAt false 8 9 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At9
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At10
def rows:Vec:=vecWitness% (Stream.oneRow false 8 10)
def cols:Vec:=vecWitness% (Stream.oneColumn false 8 10)
private def checkIt (i:Nat):=Stream.kernelAt false 8 10 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.kernelAt false 8 10 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At10
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At11
def rows:Vec:=vecWitness% (Stream.oneRow false 8 11)
def cols:Vec:=vecWitness% (Stream.oneColumn false 8 11)
private def checkIt (i:Nat):=Stream.kernelAt false 8 11 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.kernelAt false 8 11 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At11
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At12
def rows:Vec:=vecWitness% (Stream.oneRow false 8 12)
def cols:Vec:=vecWitness% (Stream.oneColumn false 8 12)
private def checkIt (i:Nat):=Stream.kernelAt false 8 12 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.kernelAt false 8 12 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At12
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At13
def rows:Vec:=vecWitness% (Stream.oneRow false 8 13)
def cols:Vec:=vecWitness% (Stream.oneColumn false 8 13)
private def checkIt (i:Nat):=Stream.kernelAt false 8 13 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.kernelAt false 8 13 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At13
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At14
def rows:Vec:=vecWitness% (Stream.oneRow false 8 14)
def cols:Vec:=vecWitness% (Stream.oneColumn false 8 14)
private def checkIt (i:Nat):=Stream.kernelAt false 8 14 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.kernelAt false 8 14 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At14
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At15
def rows:Vec:=vecWitness% (Stream.oneRow false 8 15)
def cols:Vec:=vecWitness% (Stream.oneColumn false 8 15)
private def checkIt (i:Nat):=Stream.kernelAt false 8 15 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.kernelAt false 8 15 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At15
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At15.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At16
def rows:Vec:=vecWitness% (Stream.oneRow false 8 16)
def cols:Vec:=vecWitness% (Stream.oneColumn false 8 16)
private def checkIt (i:Nat):=Stream.kernelAt false 8 16 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.kernelAt false 8 16 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At16
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At17
def rows:Vec:=vecWitness% (Stream.oneRow false 8 17)
def cols:Vec:=vecWitness% (Stream.oneColumn false 8 17)
private def checkIt (i:Nat):=Stream.kernelAt false 8 17 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.kernelAt false 8 17 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At17
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At18
def rows:Vec:=vecWitness% (Stream.oneRow false 8 18)
def cols:Vec:=vecWitness% (Stream.oneColumn false 8 18)
private def checkIt (i:Nat):=Stream.kernelAt false 8 18 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.kernelAt false 8 18 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At18
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At19
def rows:Vec:=vecWitness% (Stream.oneRow false 8 19)
def cols:Vec:=vecWitness% (Stream.oneColumn false 8 19)
private def checkIt (i:Nat):=Stream.kernelAt false 8 19 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.kernelAt false 8 19 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At19
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At20
def rows:Vec:=vecWitness% (Stream.oneRow false 8 20)
def cols:Vec:=vecWitness% (Stream.oneColumn false 8 20)
private def checkIt (i:Nat):=Stream.kernelAt false 8 20 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.kernelAt false 8 20 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At20
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At21
def rows:Vec:=vecWitness% (Stream.oneRow false 8 21)
def cols:Vec:=vecWitness% (Stream.oneColumn false 8 21)
private def checkIt (i:Nat):=Stream.kernelAt false 8 21 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.kernelAt false 8 21 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At21
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At22
def rows:Vec:=vecWitness% (Stream.oneRow false 8 22)
def cols:Vec:=vecWitness% (Stream.oneColumn false 8 22)
private def checkIt (i:Nat):=Stream.kernelAt false 8 22 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.kernelAt false 8 22 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At22
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At23
def rows:Vec:=vecWitness% (Stream.oneRow false 8 23)
def cols:Vec:=vecWitness% (Stream.oneColumn false 8 23)
private def checkIt (i:Nat):=Stream.kernelAt false 8 23 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤23):Stream.kernelAt false 8 23 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At23
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At23.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At24
def rows:Vec:=vecWitness% (Stream.oneRow false 8 24)
def cols:Vec:=vecWitness% (Stream.oneColumn false 8 24)
private def checkIt (i:Nat):=Stream.kernelAt false 8 24 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.kernelAt false 8 24 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At24
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At25
def rows:Vec:=vecWitness% (Stream.oneRow false 8 25)
def cols:Vec:=vecWitness% (Stream.oneColumn false 8 25)
private def checkIt (i:Nat):=Stream.kernelAt false 8 25 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 2 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 26 checkIt=true:=Stream.together 0 24 2 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤25):Stream.kernelAt false 8 25 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At25
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At26
def rows:Vec:=vecWitness% (Stream.oneRow false 8 26)
def cols:Vec:=vecWitness% (Stream.oneColumn false 8 26)
private def checkIt (i:Nat):=Stream.kernelAt false 8 26 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 3 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 27 checkIt=true:=Stream.together 0 24 3 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤26):Stream.kernelAt false 8 26 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At26
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At27
def rows:Vec:=vecWitness% (Stream.oneRow false 8 27)
def cols:Vec:=vecWitness% (Stream.oneColumn false 8 27)
private def checkIt (i:Nat):=Stream.kernelAt false 8 27 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 4 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 28 checkIt=true:=Stream.together 0 24 4 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤27):Stream.kernelAt false 8 27 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At27
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At28
def rows:Vec:=vecWitness% (Stream.oneRow false 8 28)
def cols:Vec:=vecWitness% (Stream.oneColumn false 8 28)
private def checkIt (i:Nat):=Stream.kernelAt false 8 28 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.kernelAt false 8 28 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At28
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At29
def rows:Vec:=vecWitness% (Stream.oneRow false 8 29)
def cols:Vec:=vecWitness% (Stream.oneColumn false 8 29)
private def checkIt (i:Nat):=Stream.kernelAt false 8 29 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 6 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 30 checkIt=true:=Stream.together 0 24 6 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤29):Stream.kernelAt false 8 29 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At29
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At30
def rows:Vec:=vecWitness% (Stream.oneRow false 8 30)
def cols:Vec:=vecWitness% (Stream.oneColumn false 8 30)
private def checkIt (i:Nat):=Stream.kernelAt false 8 30 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 7 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 31 checkIt=true:=Stream.together 0 24 7 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤30):Stream.kernelAt false 8 30 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At30
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At31
def rows:Vec:=vecWitness% (Stream.oneRow false 8 31)
def cols:Vec:=vecWitness% (Stream.oneColumn false 8 31)
private def checkIt (i:Nat):=Stream.kernelAt false 8 31 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤31):Stream.kernelAt false 8 31 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At31
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J8.At31.bounded
end
