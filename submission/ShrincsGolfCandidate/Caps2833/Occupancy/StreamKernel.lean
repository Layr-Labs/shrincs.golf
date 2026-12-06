import ShrincsGolfCandidate.Caps2833.Occupancy.LiteWeights
import ShrincsGolfCandidate.Caps2833.Occupancy.WitnessSmall

set_option Elab.async false

section
namespace F5Caps2833.Occupancy.NumericWeights.Light.Stream
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def dot : Nat → (Nat → Nat) → (Nat → Nat) → Nat
  | 0, _, _ => 0
  | n + 1, w, f => dot n w f + w n * f n
def fastTranspose (z j : Nat) (rows : Vec) (out : Nat) : Bool :=
  decide (qenc (z + 1) (fun m => qword (rows.getD m 0) j) = out &&& quickMask 832 256 (z + 1))
def fastKernelG (loc : Nat → Nat → Nat) (z m wm pm out : Nat) : Bool :=
  let n := z + 1; let mask256 := quickMask 832 256 n
  let x := dot (m + 1) (fun v => qword wm v * loc m v)
    (fun v => (pm <<< (832 * v)) &&& mask256) + (unit * unit - 1) * quickMask 832 1 n
  decide (x = unit * unit * (out &&& mask256) + (x &&& quickMask 832 448 n))
def fastKernelGL (loc : Nat → Nat → Nat → Nat) (mCut : Nat) (z m wm pm out : Nat) : Bool :=
  let n := z + 1; let mask256 := quickMask 832 256 n
  let x :=
    (if m ≤ mCut then
      dot (m + 1) (qword wm) (fun v =>
        qenc n (fun j => if v ≤ j then qword pm (j - v) * loc v (m - v) (z - m - (j - v)) else 0))
    else
      dot (m + 1) (fun v => qword wm v * unit) (fun v => (pm <<< (832 * v)) &&& mask256)) +
    (unit * unit - 1) * quickMask 832 1 n
  decide (x = unit * unit * (out &&& mask256) + (x &&& quickMask 832 448 n))
def kernelAt (r:Bool) (j z m:Nat) (rows cols:Vec):Bool:=
 (if j=5 then fastKernelG (gu r j) z m (b16 m) (b16 (z-m)) (rows.getD m 0)
 else fastKernelGL (gl r j) 10 z m (b16 m) (b16 (z-m)) (rows.getD m 0)) && fastTranspose z m rows (cols.getD m 0)
def checkRange (a n:Nat) (f:Nat→Bool):Bool:=(List.range n).all (fun i=>f (a+i))
end F5Caps2833.Occupancy.NumericWeights.Light.Stream
end

section
namespace F5Caps2833.Occupancy.NumericWeights.Light.Stream
def terminalEntry (r:Bool) (j d m:Nat):Nat:=
 rounded (sum (m+1) fun v=>weight d m v * gu r j m v)
def terminalCheck (r:Bool) (j d endWord m:Nat):Bool:=
 decide (terminalEntry r j d m = qword endWord m)
def startCheck (rows:Vec) (endWord z:Nat):Bool:=
 let mask := quickMask 832 256 (z+1)
 decide ((rows.getD z 0 &&& mask) = (endWord &&& mask))
def cost (d q:Nat) (rows:Vec):Nat:=
 rounded (sum (q+1) fun z=>weight d q z * qword (rows.getD z 0) z)
end F5Caps2833.Occupancy.NumericWeights.Light.Stream
end

section
namespace F5Caps2833.Occupancy.NumericWeights.Light.Stream
set_option autoImplicit false
theorem within {f:Nat→Bool} {a n:Nat} (h:checkRange a n f=true) {i:Nat} (lo:a≤ i) (hi:i<a+n):f i=true:=by
  have t:=List.all_eq_true.mp h (i-a) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le lo] using t
theorem together (a n m:Nat) (f:Nat→Bool) (l:checkRange a n f=true) (r:checkRange (a+n) m f=true):
 checkRange a (n+m) f=true:=by
  apply List.all_eq_true.mpr;intro x hx
  have hi:=List.mem_range.mp hx
  by_cases small:x<n
  · apply within l <;> omega
  · apply within r <;> omega
end F5Caps2833.Occupancy.NumericWeights.Light.Stream
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At0
def rows:Vec:=vecWitness% (Stream.oneRow false 0 0)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 0)
private def checkIt (i:Nat):=Stream.kernelAt false 0 0 i rows cols
private theorem block0:Stream.checkRange 0 1 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤0):Stream.kernelAt false 0 0 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At0
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At1
def rows:Vec:=vecWitness% (Stream.oneRow false 0 1)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 1)
private def checkIt (i:Nat):=Stream.kernelAt false 0 1 i rows cols
private theorem block0:Stream.checkRange 0 2 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤1):Stream.kernelAt false 0 1 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At1
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At2
def rows:Vec:=vecWitness% (Stream.oneRow false 0 2)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 2)
private def checkIt (i:Nat):=Stream.kernelAt false 0 2 i rows cols
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.kernelAt false 0 2 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At2
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At3
def rows:Vec:=vecWitness% (Stream.oneRow false 0 3)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 3)
private def checkIt (i:Nat):=Stream.kernelAt false 0 3 i rows cols
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.kernelAt false 0 3 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At3
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At4
def rows:Vec:=vecWitness% (Stream.oneRow false 0 4)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 4)
private def checkIt (i:Nat):=Stream.kernelAt false 0 4 i rows cols
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.kernelAt false 0 4 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At4
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At5
def rows:Vec:=vecWitness% (Stream.oneRow false 0 5)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 5)
private def checkIt (i:Nat):=Stream.kernelAt false 0 5 i rows cols
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.kernelAt false 0 5 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At5
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At6
def rows:Vec:=vecWitness% (Stream.oneRow false 0 6)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 6)
private def checkIt (i:Nat):=Stream.kernelAt false 0 6 i rows cols
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.kernelAt false 0 6 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At6
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At7
def rows:Vec:=vecWitness% (Stream.oneRow false 0 7)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 7)
private def checkIt (i:Nat):=Stream.kernelAt false 0 7 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.kernelAt false 0 7 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At7
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At8
def rows:Vec:=vecWitness% (Stream.oneRow false 0 8)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 8)
private def checkIt (i:Nat):=Stream.kernelAt false 0 8 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.kernelAt false 0 8 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At8
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At9
def rows:Vec:=vecWitness% (Stream.oneRow false 0 9)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 9)
private def checkIt (i:Nat):=Stream.kernelAt false 0 9 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.kernelAt false 0 9 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At9
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At10
def rows:Vec:=vecWitness% (Stream.oneRow false 0 10)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 10)
private def checkIt (i:Nat):=Stream.kernelAt false 0 10 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.kernelAt false 0 10 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At10
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At11
def rows:Vec:=vecWitness% (Stream.oneRow false 0 11)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 11)
private def checkIt (i:Nat):=Stream.kernelAt false 0 11 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.kernelAt false 0 11 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At11
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At12
def rows:Vec:=vecWitness% (Stream.oneRow false 0 12)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 12)
private def checkIt (i:Nat):=Stream.kernelAt false 0 12 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.kernelAt false 0 12 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At12
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At13
def rows:Vec:=vecWitness% (Stream.oneRow false 0 13)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 13)
private def checkIt (i:Nat):=Stream.kernelAt false 0 13 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.kernelAt false 0 13 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At13
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At14
def rows:Vec:=vecWitness% (Stream.oneRow false 0 14)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 14)
private def checkIt (i:Nat):=Stream.kernelAt false 0 14 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.kernelAt false 0 14 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At14
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At15
def rows:Vec:=vecWitness% (Stream.oneRow false 0 15)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 15)
private def checkIt (i:Nat):=Stream.kernelAt false 0 15 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.kernelAt false 0 15 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At15
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At15.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At16
def rows:Vec:=vecWitness% (Stream.oneRow false 0 16)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 16)
private def checkIt (i:Nat):=Stream.kernelAt false 0 16 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.kernelAt false 0 16 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At16
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At17
def rows:Vec:=vecWitness% (Stream.oneRow false 0 17)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 17)
private def checkIt (i:Nat):=Stream.kernelAt false 0 17 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.kernelAt false 0 17 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At17
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At18
def rows:Vec:=vecWitness% (Stream.oneRow false 0 18)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 18)
private def checkIt (i:Nat):=Stream.kernelAt false 0 18 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.kernelAt false 0 18 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At18
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At19
def rows:Vec:=vecWitness% (Stream.oneRow false 0 19)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 19)
private def checkIt (i:Nat):=Stream.kernelAt false 0 19 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.kernelAt false 0 19 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At19
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At20
def rows:Vec:=vecWitness% (Stream.oneRow false 0 20)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 20)
private def checkIt (i:Nat):=Stream.kernelAt false 0 20 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.kernelAt false 0 20 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At20
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At21
def rows:Vec:=vecWitness% (Stream.oneRow false 0 21)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 21)
private def checkIt (i:Nat):=Stream.kernelAt false 0 21 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.kernelAt false 0 21 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At21
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At22
def rows:Vec:=vecWitness% (Stream.oneRow false 0 22)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 22)
private def checkIt (i:Nat):=Stream.kernelAt false 0 22 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.kernelAt false 0 22 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At22
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At23
def rows:Vec:=vecWitness% (Stream.oneRow false 0 23)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 23)
private def checkIt (i:Nat):=Stream.kernelAt false 0 23 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤23):Stream.kernelAt false 0 23 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At23
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At23.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At24
def rows:Vec:=vecWitness% (Stream.oneRow false 0 24)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 24)
private def checkIt (i:Nat):=Stream.kernelAt false 0 24 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.kernelAt false 0 24 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At24
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At25
def rows:Vec:=vecWitness% (Stream.oneRow false 0 25)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 25)
private def checkIt (i:Nat):=Stream.kernelAt false 0 25 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 2 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 26 checkIt=true:=Stream.together 0 24 2 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤25):Stream.kernelAt false 0 25 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At25
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At26
def rows:Vec:=vecWitness% (Stream.oneRow false 0 26)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 26)
private def checkIt (i:Nat):=Stream.kernelAt false 0 26 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 3 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 27 checkIt=true:=Stream.together 0 24 3 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤26):Stream.kernelAt false 0 26 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At26
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At27
def rows:Vec:=vecWitness% (Stream.oneRow false 0 27)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 27)
private def checkIt (i:Nat):=Stream.kernelAt false 0 27 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 4 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 28 checkIt=true:=Stream.together 0 24 4 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤27):Stream.kernelAt false 0 27 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At27
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At28
def rows:Vec:=vecWitness% (Stream.oneRow false 0 28)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 28)
private def checkIt (i:Nat):=Stream.kernelAt false 0 28 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.kernelAt false 0 28 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At28
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At29
def rows:Vec:=vecWitness% (Stream.oneRow false 0 29)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 29)
private def checkIt (i:Nat):=Stream.kernelAt false 0 29 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 6 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 30 checkIt=true:=Stream.together 0 24 6 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤29):Stream.kernelAt false 0 29 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At29
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At30
def rows:Vec:=vecWitness% (Stream.oneRow false 0 30)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 30)
private def checkIt (i:Nat):=Stream.kernelAt false 0 30 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 7 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 31 checkIt=true:=Stream.together 0 24 7 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤30):Stream.kernelAt false 0 30 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At30
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At31
def rows:Vec:=vecWitness% (Stream.oneRow false 0 31)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 31)
private def checkIt (i:Nat):=Stream.kernelAt false 0 31 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤31):Stream.kernelAt false 0 31 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At31
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At31.bounded
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At32
def rows:Vec:=vecWitness% (Stream.oneRow false 0 32)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 32)
private def checkIt (i:Nat):=Stream.kernelAt false 0 32 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 1 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 33 checkIt=true:=Stream.together 0 32 1 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤32):Stream.kernelAt false 0 32 i rows cols=true:=Stream.within through32 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At32
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At33
def rows:Vec:=vecWitness% (Stream.oneRow false 0 33)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 33)
private def checkIt (i:Nat):=Stream.kernelAt false 0 33 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 2 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 34 checkIt=true:=Stream.together 0 32 2 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤33):Stream.kernelAt false 0 33 i rows cols=true:=Stream.within through32 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At33
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At34
def rows:Vec:=vecWitness% (Stream.oneRow false 0 34)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 34)
private def checkIt (i:Nat):=Stream.kernelAt false 0 34 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 3 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 35 checkIt=true:=Stream.together 0 32 3 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤34):Stream.kernelAt false 0 34 i rows cols=true:=Stream.within through32 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At34
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At35
def rows:Vec:=vecWitness% (Stream.oneRow false 0 35)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 35)
private def checkIt (i:Nat):=Stream.kernelAt false 0 35 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 4 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 36 checkIt=true:=Stream.together 0 32 4 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤35):Stream.kernelAt false 0 35 i rows cols=true:=Stream.within through32 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At35
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At35.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At36
def rows:Vec:=vecWitness% (Stream.oneRow false 0 36)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 36)
private def checkIt (i:Nat):=Stream.kernelAt false 0 36 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 5 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 37 checkIt=true:=Stream.together 0 32 5 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤36):Stream.kernelAt false 0 36 i rows cols=true:=Stream.within through32 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At36
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At37
def rows:Vec:=vecWitness% (Stream.oneRow false 0 37)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 37)
private def checkIt (i:Nat):=Stream.kernelAt false 0 37 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 6 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 38 checkIt=true:=Stream.together 0 32 6 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤37):Stream.kernelAt false 0 37 i rows cols=true:=Stream.within through32 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At37
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At38
def rows:Vec:=vecWitness% (Stream.oneRow false 0 38)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 38)
private def checkIt (i:Nat):=Stream.kernelAt false 0 38 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 7 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 39 checkIt=true:=Stream.together 0 32 7 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤38):Stream.kernelAt false 0 38 i rows cols=true:=Stream.within through32 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At38
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At39
def rows:Vec:=vecWitness% (Stream.oneRow false 0 39)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 39)
private def checkIt (i:Nat):=Stream.kernelAt false 0 39 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤39):Stream.kernelAt false 0 39 i rows cols=true:=Stream.within through32 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At39
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At39.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At40
def rows:Vec:=vecWitness% (Stream.oneRow false 0 40)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 40)
private def checkIt (i:Nat):=Stream.kernelAt false 0 40 i rows cols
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
theorem bounded (i:Nat) (hi:i≤40):Stream.kernelAt false 0 40 i rows cols=true:=Stream.within through40 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At40
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At41
def rows:Vec:=vecWitness% (Stream.oneRow false 0 41)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 41)
private def checkIt (i:Nat):=Stream.kernelAt false 0 41 i rows cols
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
theorem bounded (i:Nat) (hi:i≤41):Stream.kernelAt false 0 41 i rows cols=true:=Stream.within through40 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At41
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At42
def rows:Vec:=vecWitness% (Stream.oneRow false 0 42)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 42)
private def checkIt (i:Nat):=Stream.kernelAt false 0 42 i rows cols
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
theorem bounded (i:Nat) (hi:i≤42):Stream.kernelAt false 0 42 i rows cols=true:=Stream.within through40 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At42
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At43
def rows:Vec:=vecWitness% (Stream.oneRow false 0 43)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 43)
private def checkIt (i:Nat):=Stream.kernelAt false 0 43 i rows cols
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
theorem bounded (i:Nat) (hi:i≤43):Stream.kernelAt false 0 43 i rows cols=true:=Stream.within through40 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At43
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At43.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At44
def rows:Vec:=vecWitness% (Stream.oneRow false 0 44)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 44)
private def checkIt (i:Nat):=Stream.kernelAt false 0 44 i rows cols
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
theorem bounded (i:Nat) (hi:i≤44):Stream.kernelAt false 0 44 i rows cols=true:=Stream.within through40 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At44
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At45
def rows:Vec:=vecWitness% (Stream.oneRow false 0 45)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 45)
private def checkIt (i:Nat):=Stream.kernelAt false 0 45 i rows cols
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
theorem bounded (i:Nat) (hi:i≤45):Stream.kernelAt false 0 45 i rows cols=true:=Stream.within through40 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At45
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At46
def rows:Vec:=vecWitness% (Stream.oneRow false 0 46)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 46)
private def checkIt (i:Nat):=Stream.kernelAt false 0 46 i rows cols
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
theorem bounded (i:Nat) (hi:i≤46):Stream.kernelAt false 0 46 i rows cols=true:=Stream.within through40 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At46
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At47
def rows:Vec:=vecWitness% (Stream.oneRow false 0 47)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 47)
private def checkIt (i:Nat):=Stream.kernelAt false 0 47 i rows cols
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
theorem bounded (i:Nat) (hi:i≤47):Stream.kernelAt false 0 47 i rows cols=true:=Stream.within through40 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At47
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At47.bounded
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At48
def rows:Vec:=vecWitness% (Stream.oneRow false 0 48)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 48)
private def checkIt (i:Nat):=Stream.kernelAt false 0 48 i rows cols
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
theorem bounded (i:Nat) (hi:i≤48):Stream.kernelAt false 0 48 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At48
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At49
def rows:Vec:=vecWitness% (Stream.oneRow false 0 49)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 49)
private def checkIt (i:Nat):=Stream.kernelAt false 0 49 i rows cols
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
theorem bounded (i:Nat) (hi:i≤49):Stream.kernelAt false 0 49 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At49
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At49.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At50
def rows:Vec:=vecWitness% (Stream.oneRow false 0 50)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 50)
private def checkIt (i:Nat):=Stream.kernelAt false 0 50 i rows cols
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
theorem bounded (i:Nat) (hi:i≤50):Stream.kernelAt false 0 50 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At50
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At51
def rows:Vec:=vecWitness% (Stream.oneRow false 0 51)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 51)
private def checkIt (i:Nat):=Stream.kernelAt false 0 51 i rows cols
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
theorem bounded (i:Nat) (hi:i≤51):Stream.kernelAt false 0 51 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At51
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At51.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At52
def rows:Vec:=vecWitness% (Stream.oneRow false 0 52)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 52)
private def checkIt (i:Nat):=Stream.kernelAt false 0 52 i rows cols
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
theorem bounded (i:Nat) (hi:i≤52):Stream.kernelAt false 0 52 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At52
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At53
def rows:Vec:=vecWitness% (Stream.oneRow false 0 53)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 53)
private def checkIt (i:Nat):=Stream.kernelAt false 0 53 i rows cols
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
theorem bounded (i:Nat) (hi:i≤53):Stream.kernelAt false 0 53 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At53
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At53.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At54
def rows:Vec:=vecWitness% (Stream.oneRow false 0 54)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 54)
private def checkIt (i:Nat):=Stream.kernelAt false 0 54 i rows cols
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
theorem bounded (i:Nat) (hi:i≤54):Stream.kernelAt false 0 54 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At54
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At55
def rows:Vec:=vecWitness% (Stream.oneRow false 0 55)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 55)
private def checkIt (i:Nat):=Stream.kernelAt false 0 55 i rows cols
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
theorem bounded (i:Nat) (hi:i≤55):Stream.kernelAt false 0 55 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At55
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At55.bounded
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At56
def rows:Vec:=vecWitness% (Stream.oneRow false 0 56)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 56)
private def checkIt (i:Nat):=Stream.kernelAt false 0 56 i rows cols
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
theorem bounded (i:Nat) (hi:i≤56):Stream.kernelAt false 0 56 i rows cols=true:=Stream.within through56 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At56
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At57
def rows:Vec:=vecWitness% (Stream.oneRow false 0 57)
def cols:Vec:=vecWitness% (Stream.oneColumn false 0 57)
private def checkIt (i:Nat):=Stream.kernelAt false 0 57 i rows cols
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
theorem bounded (i:Nat) (hi:i≤57):Stream.kernelAt false 0 57 i rows cols=true:=Stream.within through56 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At57
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0.At57.bounded
end

section
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
def rows:Mat:=#[At0.rows,At1.rows,At2.rows,At3.rows,At4.rows,At5.rows,At6.rows,At7.rows,At8.rows,At9.rows,At10.rows,At11.rows,At12.rows,At13.rows,At14.rows,At15.rows,At16.rows,At17.rows,At18.rows,At19.rows,At20.rows,At21.rows,At22.rows,At23.rows,At24.rows,At25.rows,At26.rows,At27.rows,At28.rows,At29.rows,At30.rows,At31.rows,At32.rows,At33.rows,At34.rows,At35.rows,At36.rows,At37.rows,At38.rows,At39.rows,At40.rows,At41.rows,At42.rows,At43.rows,At44.rows,At45.rows,At46.rows,At47.rows,At48.rows,At49.rows,At50.rows,At51.rows,At52.rows,At53.rows,At54.rows,At55.rows,At56.rows,At57.rows]
def cols:Mat:=#[At0.cols,At1.cols,At2.cols,At3.cols,At4.cols,At5.cols,At6.cols,At7.cols,At8.cols,At9.cols,At10.cols,At11.cols,At12.cols,At13.cols,At14.cols,At15.cols,At16.cols,At17.cols,At18.cols,At19.cols,At20.cols,At21.cols,At22.cols,At23.cols,At24.cols,At25.cols,At26.cols,At27.cols,At28.cols,At29.cols,At30.cols,At31.cols,At32.cols,At33.cols,At34.cols,At35.cols,At36.cols,At37.cols,At38.cols,At39.cols,At40.cols,At41.cols,At42.cols,At43.cols,At44.cols,At45.cols,At46.cols,At47.cols,At48.cols,At49.cols,At50.cols,At51.cols,At52.cols,At53.cols,At54.cols,At55.cols,At56.cols,At57.cols]
theorem bounded (z:Nat) (hz:z≤57) (i:Nat) (hi:i≤z):Stream.kernelAt false 0 z i (rows.getD z #[]) (cols.getD z #[])=true:=by
  have h (x:Fin 58):∀m,m≤x.val→Stream.kernelAt false 0 x.val m (rows.getD x.val #[]) (cols.getD x.val #[])=true:=Fin.cases At0.bounded (fun b=>Fin.cases At1.bounded (fun b=>Fin.cases At2.bounded (fun b=>Fin.cases At3.bounded (fun b=>Fin.cases At4.bounded (fun b=>Fin.cases At5.bounded (fun b=>Fin.cases At6.bounded (fun b=>Fin.cases At7.bounded (fun b=>Fin.cases At8.bounded (fun b=>Fin.cases At9.bounded (fun b=>Fin.cases At10.bounded (fun b=>Fin.cases At11.bounded (fun b=>Fin.cases At12.bounded (fun b=>Fin.cases At13.bounded (fun b=>Fin.cases At14.bounded (fun b=>Fin.cases At15.bounded (fun b=>Fin.cases At16.bounded (fun b=>Fin.cases At17.bounded (fun b=>Fin.cases At18.bounded (fun b=>Fin.cases At19.bounded (fun b=>Fin.cases At20.bounded (fun b=>Fin.cases At21.bounded (fun b=>Fin.cases At22.bounded (fun b=>Fin.cases At23.bounded (fun b=>Fin.cases At24.bounded (fun b=>Fin.cases At25.bounded (fun b=>Fin.cases At26.bounded (fun b=>Fin.cases At27.bounded (fun b=>Fin.cases At28.bounded (fun b=>Fin.cases At29.bounded (fun b=>Fin.cases At30.bounded (fun b=>Fin.cases At31.bounded (fun b=>Fin.cases At32.bounded (fun b=>Fin.cases At33.bounded (fun b=>Fin.cases At34.bounded (fun b=>Fin.cases At35.bounded (fun b=>Fin.cases At36.bounded (fun b=>Fin.cases At37.bounded (fun b=>Fin.cases At38.bounded (fun b=>Fin.cases At39.bounded (fun b=>Fin.cases At40.bounded (fun b=>Fin.cases At41.bounded (fun b=>Fin.cases At42.bounded (fun b=>Fin.cases At43.bounded (fun b=>Fin.cases At44.bounded (fun b=>Fin.cases At45.bounded (fun b=>Fin.cases At46.bounded (fun b=>Fin.cases At47.bounded (fun b=>Fin.cases At48.bounded (fun b=>Fin.cases At49.bounded (fun b=>Fin.cases At50.bounded (fun b=>Fin.cases At51.bounded (fun b=>Fin.cases At52.bounded (fun b=>Fin.cases At53.bounded (fun b=>Fin.cases At54.bounded (fun b=>Fin.cases At55.bounded (fun b=>Fin.cases At56.bounded (fun b=>Fin.cases At57.bounded (fun b=>Fin.elim0 b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) x
  exact h ⟨z,by omega⟩ i hi
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J0
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At0
def rows:Vec:=vecWitness% (Stream.oneRow false 10 0)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 0)
private def checkIt (i:Nat):=Stream.kernelAt false 10 0 i rows cols
private theorem block0:Stream.checkRange 0 1 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤0):Stream.kernelAt false 10 0 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At0
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At1
def rows:Vec:=vecWitness% (Stream.oneRow false 10 1)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 1)
private def checkIt (i:Nat):=Stream.kernelAt false 10 1 i rows cols
private theorem block0:Stream.checkRange 0 2 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤1):Stream.kernelAt false 10 1 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At1
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At2
def rows:Vec:=vecWitness% (Stream.oneRow false 10 2)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 2)
private def checkIt (i:Nat):=Stream.kernelAt false 10 2 i rows cols
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.kernelAt false 10 2 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At2
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At3
def rows:Vec:=vecWitness% (Stream.oneRow false 10 3)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 3)
private def checkIt (i:Nat):=Stream.kernelAt false 10 3 i rows cols
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.kernelAt false 10 3 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At3
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At4
def rows:Vec:=vecWitness% (Stream.oneRow false 10 4)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 4)
private def checkIt (i:Nat):=Stream.kernelAt false 10 4 i rows cols
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.kernelAt false 10 4 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At4
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At5
def rows:Vec:=vecWitness% (Stream.oneRow false 10 5)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 5)
private def checkIt (i:Nat):=Stream.kernelAt false 10 5 i rows cols
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.kernelAt false 10 5 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At5
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At6
def rows:Vec:=vecWitness% (Stream.oneRow false 10 6)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 6)
private def checkIt (i:Nat):=Stream.kernelAt false 10 6 i rows cols
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.kernelAt false 10 6 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At6
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At7
def rows:Vec:=vecWitness% (Stream.oneRow false 10 7)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 7)
private def checkIt (i:Nat):=Stream.kernelAt false 10 7 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.kernelAt false 10 7 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At7
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At8
def rows:Vec:=vecWitness% (Stream.oneRow false 10 8)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 8)
private def checkIt (i:Nat):=Stream.kernelAt false 10 8 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.kernelAt false 10 8 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At8
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At9
def rows:Vec:=vecWitness% (Stream.oneRow false 10 9)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 9)
private def checkIt (i:Nat):=Stream.kernelAt false 10 9 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.kernelAt false 10 9 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At9
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At10
def rows:Vec:=vecWitness% (Stream.oneRow false 10 10)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 10)
private def checkIt (i:Nat):=Stream.kernelAt false 10 10 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.kernelAt false 10 10 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At10
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At11
def rows:Vec:=vecWitness% (Stream.oneRow false 10 11)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 11)
private def checkIt (i:Nat):=Stream.kernelAt false 10 11 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.kernelAt false 10 11 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At11
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At12
def rows:Vec:=vecWitness% (Stream.oneRow false 10 12)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 12)
private def checkIt (i:Nat):=Stream.kernelAt false 10 12 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.kernelAt false 10 12 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At12
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At13
def rows:Vec:=vecWitness% (Stream.oneRow false 10 13)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 13)
private def checkIt (i:Nat):=Stream.kernelAt false 10 13 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.kernelAt false 10 13 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At13
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At14
def rows:Vec:=vecWitness% (Stream.oneRow false 10 14)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 14)
private def checkIt (i:Nat):=Stream.kernelAt false 10 14 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.kernelAt false 10 14 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At14
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At15
def rows:Vec:=vecWitness% (Stream.oneRow false 10 15)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 15)
private def checkIt (i:Nat):=Stream.kernelAt false 10 15 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.kernelAt false 10 15 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At15
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At15.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At16
def rows:Vec:=vecWitness% (Stream.oneRow false 10 16)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 16)
private def checkIt (i:Nat):=Stream.kernelAt false 10 16 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.kernelAt false 10 16 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At16
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At17
def rows:Vec:=vecWitness% (Stream.oneRow false 10 17)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 17)
private def checkIt (i:Nat):=Stream.kernelAt false 10 17 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.kernelAt false 10 17 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At17
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At18
def rows:Vec:=vecWitness% (Stream.oneRow false 10 18)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 18)
private def checkIt (i:Nat):=Stream.kernelAt false 10 18 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.kernelAt false 10 18 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At18
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At19
def rows:Vec:=vecWitness% (Stream.oneRow false 10 19)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 19)
private def checkIt (i:Nat):=Stream.kernelAt false 10 19 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.kernelAt false 10 19 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At19
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At20
def rows:Vec:=vecWitness% (Stream.oneRow false 10 20)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 20)
private def checkIt (i:Nat):=Stream.kernelAt false 10 20 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.kernelAt false 10 20 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At20
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At21
def rows:Vec:=vecWitness% (Stream.oneRow false 10 21)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 21)
private def checkIt (i:Nat):=Stream.kernelAt false 10 21 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.kernelAt false 10 21 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At21
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At22
def rows:Vec:=vecWitness% (Stream.oneRow false 10 22)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 22)
private def checkIt (i:Nat):=Stream.kernelAt false 10 22 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.kernelAt false 10 22 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At22
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At23
def rows:Vec:=vecWitness% (Stream.oneRow false 10 23)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 23)
private def checkIt (i:Nat):=Stream.kernelAt false 10 23 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤23):Stream.kernelAt false 10 23 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At23
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At23.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At24
def rows:Vec:=vecWitness% (Stream.oneRow false 10 24)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 24)
private def checkIt (i:Nat):=Stream.kernelAt false 10 24 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.kernelAt false 10 24 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At24
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At25
def rows:Vec:=vecWitness% (Stream.oneRow false 10 25)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 25)
private def checkIt (i:Nat):=Stream.kernelAt false 10 25 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 2 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 26 checkIt=true:=Stream.together 0 24 2 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤25):Stream.kernelAt false 10 25 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At25
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At26
def rows:Vec:=vecWitness% (Stream.oneRow false 10 26)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 26)
private def checkIt (i:Nat):=Stream.kernelAt false 10 26 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 3 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 27 checkIt=true:=Stream.together 0 24 3 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤26):Stream.kernelAt false 10 26 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At26
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At27
def rows:Vec:=vecWitness% (Stream.oneRow false 10 27)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 27)
private def checkIt (i:Nat):=Stream.kernelAt false 10 27 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 4 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 28 checkIt=true:=Stream.together 0 24 4 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤27):Stream.kernelAt false 10 27 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At27
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At28
def rows:Vec:=vecWitness% (Stream.oneRow false 10 28)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 28)
private def checkIt (i:Nat):=Stream.kernelAt false 10 28 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.kernelAt false 10 28 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At28
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At29
def rows:Vec:=vecWitness% (Stream.oneRow false 10 29)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 29)
private def checkIt (i:Nat):=Stream.kernelAt false 10 29 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 6 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 30 checkIt=true:=Stream.together 0 24 6 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤29):Stream.kernelAt false 10 29 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At29
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At30
def rows:Vec:=vecWitness% (Stream.oneRow false 10 30)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 30)
private def checkIt (i:Nat):=Stream.kernelAt false 10 30 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 7 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 31 checkIt=true:=Stream.together 0 24 7 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤30):Stream.kernelAt false 10 30 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At30
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At31
def rows:Vec:=vecWitness% (Stream.oneRow false 10 31)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 31)
private def checkIt (i:Nat):=Stream.kernelAt false 10 31 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤31):Stream.kernelAt false 10 31 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At31
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At31.bounded
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At32
def rows:Vec:=vecWitness% (Stream.oneRow false 10 32)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 32)
private def checkIt (i:Nat):=Stream.kernelAt false 10 32 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 1 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 33 checkIt=true:=Stream.together 0 32 1 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤32):Stream.kernelAt false 10 32 i rows cols=true:=Stream.within through32 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At32
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At33
def rows:Vec:=vecWitness% (Stream.oneRow false 10 33)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 33)
private def checkIt (i:Nat):=Stream.kernelAt false 10 33 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 2 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 34 checkIt=true:=Stream.together 0 32 2 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤33):Stream.kernelAt false 10 33 i rows cols=true:=Stream.within through32 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At33
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At34
def rows:Vec:=vecWitness% (Stream.oneRow false 10 34)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 34)
private def checkIt (i:Nat):=Stream.kernelAt false 10 34 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 3 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 35 checkIt=true:=Stream.together 0 32 3 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤34):Stream.kernelAt false 10 34 i rows cols=true:=Stream.within through32 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At34
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At35
def rows:Vec:=vecWitness% (Stream.oneRow false 10 35)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 35)
private def checkIt (i:Nat):=Stream.kernelAt false 10 35 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 4 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 36 checkIt=true:=Stream.together 0 32 4 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤35):Stream.kernelAt false 10 35 i rows cols=true:=Stream.within through32 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At35
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At35.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At36
def rows:Vec:=vecWitness% (Stream.oneRow false 10 36)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 36)
private def checkIt (i:Nat):=Stream.kernelAt false 10 36 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 5 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 37 checkIt=true:=Stream.together 0 32 5 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤36):Stream.kernelAt false 10 36 i rows cols=true:=Stream.within through32 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At36
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At37
def rows:Vec:=vecWitness% (Stream.oneRow false 10 37)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 37)
private def checkIt (i:Nat):=Stream.kernelAt false 10 37 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 6 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 38 checkIt=true:=Stream.together 0 32 6 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤37):Stream.kernelAt false 10 37 i rows cols=true:=Stream.within through32 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At37
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At38
def rows:Vec:=vecWitness% (Stream.oneRow false 10 38)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 38)
private def checkIt (i:Nat):=Stream.kernelAt false 10 38 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 7 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 39 checkIt=true:=Stream.together 0 32 7 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤38):Stream.kernelAt false 10 38 i rows cols=true:=Stream.within through32 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At38
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At39
def rows:Vec:=vecWitness% (Stream.oneRow false 10 39)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 39)
private def checkIt (i:Nat):=Stream.kernelAt false 10 39 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
private theorem block32:Stream.checkRange 32 8 checkIt=true:=by decide +kernel
private theorem through32:Stream.checkRange 0 40 checkIt=true:=Stream.together 0 32 8 checkIt through24 block32
theorem bounded (i:Nat) (hi:i≤39):Stream.kernelAt false 10 39 i rows cols=true:=Stream.within through32 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At39
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At39.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At40
def rows:Vec:=vecWitness% (Stream.oneRow false 10 40)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 40)
private def checkIt (i:Nat):=Stream.kernelAt false 10 40 i rows cols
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
theorem bounded (i:Nat) (hi:i≤40):Stream.kernelAt false 10 40 i rows cols=true:=Stream.within through40 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At40
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At41
def rows:Vec:=vecWitness% (Stream.oneRow false 10 41)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 41)
private def checkIt (i:Nat):=Stream.kernelAt false 10 41 i rows cols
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
theorem bounded (i:Nat) (hi:i≤41):Stream.kernelAt false 10 41 i rows cols=true:=Stream.within through40 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At41
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At42
def rows:Vec:=vecWitness% (Stream.oneRow false 10 42)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 42)
private def checkIt (i:Nat):=Stream.kernelAt false 10 42 i rows cols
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
theorem bounded (i:Nat) (hi:i≤42):Stream.kernelAt false 10 42 i rows cols=true:=Stream.within through40 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At42
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At43
def rows:Vec:=vecWitness% (Stream.oneRow false 10 43)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 43)
private def checkIt (i:Nat):=Stream.kernelAt false 10 43 i rows cols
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
theorem bounded (i:Nat) (hi:i≤43):Stream.kernelAt false 10 43 i rows cols=true:=Stream.within through40 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At43
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At43.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At44
def rows:Vec:=vecWitness% (Stream.oneRow false 10 44)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 44)
private def checkIt (i:Nat):=Stream.kernelAt false 10 44 i rows cols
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
theorem bounded (i:Nat) (hi:i≤44):Stream.kernelAt false 10 44 i rows cols=true:=Stream.within through40 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At44
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At45
def rows:Vec:=vecWitness% (Stream.oneRow false 10 45)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 45)
private def checkIt (i:Nat):=Stream.kernelAt false 10 45 i rows cols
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
theorem bounded (i:Nat) (hi:i≤45):Stream.kernelAt false 10 45 i rows cols=true:=Stream.within through40 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At45
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At46
def rows:Vec:=vecWitness% (Stream.oneRow false 10 46)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 46)
private def checkIt (i:Nat):=Stream.kernelAt false 10 46 i rows cols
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
theorem bounded (i:Nat) (hi:i≤46):Stream.kernelAt false 10 46 i rows cols=true:=Stream.within through40 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At46
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At47
def rows:Vec:=vecWitness% (Stream.oneRow false 10 47)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 47)
private def checkIt (i:Nat):=Stream.kernelAt false 10 47 i rows cols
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
theorem bounded (i:Nat) (hi:i≤47):Stream.kernelAt false 10 47 i rows cols=true:=Stream.within through40 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At47
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At47.bounded
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At48
def rows:Vec:=vecWitness% (Stream.oneRow false 10 48)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 48)
private def checkIt (i:Nat):=Stream.kernelAt false 10 48 i rows cols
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
theorem bounded (i:Nat) (hi:i≤48):Stream.kernelAt false 10 48 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At48
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At49
def rows:Vec:=vecWitness% (Stream.oneRow false 10 49)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 49)
private def checkIt (i:Nat):=Stream.kernelAt false 10 49 i rows cols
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
theorem bounded (i:Nat) (hi:i≤49):Stream.kernelAt false 10 49 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At49
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At49.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At50
def rows:Vec:=vecWitness% (Stream.oneRow false 10 50)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 50)
private def checkIt (i:Nat):=Stream.kernelAt false 10 50 i rows cols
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
theorem bounded (i:Nat) (hi:i≤50):Stream.kernelAt false 10 50 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At50
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At51
def rows:Vec:=vecWitness% (Stream.oneRow false 10 51)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 51)
private def checkIt (i:Nat):=Stream.kernelAt false 10 51 i rows cols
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
theorem bounded (i:Nat) (hi:i≤51):Stream.kernelAt false 10 51 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At51
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At51.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At52
def rows:Vec:=vecWitness% (Stream.oneRow false 10 52)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 52)
private def checkIt (i:Nat):=Stream.kernelAt false 10 52 i rows cols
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
theorem bounded (i:Nat) (hi:i≤52):Stream.kernelAt false 10 52 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At52
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At53
def rows:Vec:=vecWitness% (Stream.oneRow false 10 53)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 53)
private def checkIt (i:Nat):=Stream.kernelAt false 10 53 i rows cols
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
theorem bounded (i:Nat) (hi:i≤53):Stream.kernelAt false 10 53 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At53
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At53.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At54
def rows:Vec:=vecWitness% (Stream.oneRow false 10 54)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 54)
private def checkIt (i:Nat):=Stream.kernelAt false 10 54 i rows cols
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
theorem bounded (i:Nat) (hi:i≤54):Stream.kernelAt false 10 54 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At54
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At55
def rows:Vec:=vecWitness% (Stream.oneRow false 10 55)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 55)
private def checkIt (i:Nat):=Stream.kernelAt false 10 55 i rows cols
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
theorem bounded (i:Nat) (hi:i≤55):Stream.kernelAt false 10 55 i rows cols=true:=Stream.within through48 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At55
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At55.bounded
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At56
def rows:Vec:=vecWitness% (Stream.oneRow false 10 56)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 56)
private def checkIt (i:Nat):=Stream.kernelAt false 10 56 i rows cols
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
theorem bounded (i:Nat) (hi:i≤56):Stream.kernelAt false 10 56 i rows cols=true:=Stream.within through56 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At56
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At57
def rows:Vec:=vecWitness% (Stream.oneRow false 10 57)
def cols:Vec:=vecWitness% (Stream.oneColumn false 10 57)
private def checkIt (i:Nat):=Stream.kernelAt false 10 57 i rows cols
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
theorem bounded (i:Nat) (hi:i≤57):Stream.kernelAt false 10 57 i rows cols=true:=Stream.within through56 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At57
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10.At57.bounded
end

section
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
def rows:Mat:=#[At0.rows,At1.rows,At2.rows,At3.rows,At4.rows,At5.rows,At6.rows,At7.rows,At8.rows,At9.rows,At10.rows,At11.rows,At12.rows,At13.rows,At14.rows,At15.rows,At16.rows,At17.rows,At18.rows,At19.rows,At20.rows,At21.rows,At22.rows,At23.rows,At24.rows,At25.rows,At26.rows,At27.rows,At28.rows,At29.rows,At30.rows,At31.rows,At32.rows,At33.rows,At34.rows,At35.rows,At36.rows,At37.rows,At38.rows,At39.rows,At40.rows,At41.rows,At42.rows,At43.rows,At44.rows,At45.rows,At46.rows,At47.rows,At48.rows,At49.rows,At50.rows,At51.rows,At52.rows,At53.rows,At54.rows,At55.rows,At56.rows,At57.rows]
def cols:Mat:=#[At0.cols,At1.cols,At2.cols,At3.cols,At4.cols,At5.cols,At6.cols,At7.cols,At8.cols,At9.cols,At10.cols,At11.cols,At12.cols,At13.cols,At14.cols,At15.cols,At16.cols,At17.cols,At18.cols,At19.cols,At20.cols,At21.cols,At22.cols,At23.cols,At24.cols,At25.cols,At26.cols,At27.cols,At28.cols,At29.cols,At30.cols,At31.cols,At32.cols,At33.cols,At34.cols,At35.cols,At36.cols,At37.cols,At38.cols,At39.cols,At40.cols,At41.cols,At42.cols,At43.cols,At44.cols,At45.cols,At46.cols,At47.cols,At48.cols,At49.cols,At50.cols,At51.cols,At52.cols,At53.cols,At54.cols,At55.cols,At56.cols,At57.cols]
theorem bounded (z:Nat) (hz:z≤57) (i:Nat) (hi:i≤z):Stream.kernelAt false 10 z i (rows.getD z #[]) (cols.getD z #[])=true:=by
  have h (x:Fin 58):∀m,m≤x.val→Stream.kernelAt false 10 x.val m (rows.getD x.val #[]) (cols.getD x.val #[])=true:=Fin.cases At0.bounded (fun b=>Fin.cases At1.bounded (fun b=>Fin.cases At2.bounded (fun b=>Fin.cases At3.bounded (fun b=>Fin.cases At4.bounded (fun b=>Fin.cases At5.bounded (fun b=>Fin.cases At6.bounded (fun b=>Fin.cases At7.bounded (fun b=>Fin.cases At8.bounded (fun b=>Fin.cases At9.bounded (fun b=>Fin.cases At10.bounded (fun b=>Fin.cases At11.bounded (fun b=>Fin.cases At12.bounded (fun b=>Fin.cases At13.bounded (fun b=>Fin.cases At14.bounded (fun b=>Fin.cases At15.bounded (fun b=>Fin.cases At16.bounded (fun b=>Fin.cases At17.bounded (fun b=>Fin.cases At18.bounded (fun b=>Fin.cases At19.bounded (fun b=>Fin.cases At20.bounded (fun b=>Fin.cases At21.bounded (fun b=>Fin.cases At22.bounded (fun b=>Fin.cases At23.bounded (fun b=>Fin.cases At24.bounded (fun b=>Fin.cases At25.bounded (fun b=>Fin.cases At26.bounded (fun b=>Fin.cases At27.bounded (fun b=>Fin.cases At28.bounded (fun b=>Fin.cases At29.bounded (fun b=>Fin.cases At30.bounded (fun b=>Fin.cases At31.bounded (fun b=>Fin.cases At32.bounded (fun b=>Fin.cases At33.bounded (fun b=>Fin.cases At34.bounded (fun b=>Fin.cases At35.bounded (fun b=>Fin.cases At36.bounded (fun b=>Fin.cases At37.bounded (fun b=>Fin.cases At38.bounded (fun b=>Fin.cases At39.bounded (fun b=>Fin.cases At40.bounded (fun b=>Fin.cases At41.bounded (fun b=>Fin.cases At42.bounded (fun b=>Fin.cases At43.bounded (fun b=>Fin.cases At44.bounded (fun b=>Fin.cases At45.bounded (fun b=>Fin.cases At46.bounded (fun b=>Fin.cases At47.bounded (fun b=>Fin.cases At48.bounded (fun b=>Fin.cases At49.bounded (fun b=>Fin.cases At50.bounded (fun b=>Fin.cases At51.bounded (fun b=>Fin.cases At52.bounded (fun b=>Fin.cases At53.bounded (fun b=>Fin.cases At54.bounded (fun b=>Fin.cases At55.bounded (fun b=>Fin.cases At56.bounded (fun b=>Fin.cases At57.bounded (fun b=>Fin.elim0 b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) x
  exact h ⟨z,by omega⟩ i hi
#print axioms bounded
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J10
end

section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At0
def rows:Vec:=vecWitness% (Stream.oneRow false 1 0)
def cols:Vec:=vecWitness% (Stream.oneColumn false 1 0)
private def checkIt (i:Nat):=Stream.kernelAt false 1 0 i rows cols
private theorem block0:Stream.checkRange 0 1 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤0):Stream.kernelAt false 1 0 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At0
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At1
def rows:Vec:=vecWitness% (Stream.oneRow false 1 1)
def cols:Vec:=vecWitness% (Stream.oneColumn false 1 1)
private def checkIt (i:Nat):=Stream.kernelAt false 1 1 i rows cols
private theorem block0:Stream.checkRange 0 2 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤1):Stream.kernelAt false 1 1 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At1
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At2
def rows:Vec:=vecWitness% (Stream.oneRow false 1 2)
def cols:Vec:=vecWitness% (Stream.oneColumn false 1 2)
private def checkIt (i:Nat):=Stream.kernelAt false 1 2 i rows cols
private theorem block0:Stream.checkRange 0 3 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤2):Stream.kernelAt false 1 2 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At2
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At3
def rows:Vec:=vecWitness% (Stream.oneRow false 1 3)
def cols:Vec:=vecWitness% (Stream.oneColumn false 1 3)
private def checkIt (i:Nat):=Stream.kernelAt false 1 3 i rows cols
private theorem block0:Stream.checkRange 0 4 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤3):Stream.kernelAt false 1 3 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At3
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At4
def rows:Vec:=vecWitness% (Stream.oneRow false 1 4)
def cols:Vec:=vecWitness% (Stream.oneColumn false 1 4)
private def checkIt (i:Nat):=Stream.kernelAt false 1 4 i rows cols
private theorem block0:Stream.checkRange 0 5 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤4):Stream.kernelAt false 1 4 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At4
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At5
def rows:Vec:=vecWitness% (Stream.oneRow false 1 5)
def cols:Vec:=vecWitness% (Stream.oneColumn false 1 5)
private def checkIt (i:Nat):=Stream.kernelAt false 1 5 i rows cols
private theorem block0:Stream.checkRange 0 6 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤5):Stream.kernelAt false 1 5 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At5
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At6
def rows:Vec:=vecWitness% (Stream.oneRow false 1 6)
def cols:Vec:=vecWitness% (Stream.oneColumn false 1 6)
private def checkIt (i:Nat):=Stream.kernelAt false 1 6 i rows cols
private theorem block0:Stream.checkRange 0 7 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤6):Stream.kernelAt false 1 6 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At6
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At7
def rows:Vec:=vecWitness% (Stream.oneRow false 1 7)
def cols:Vec:=vecWitness% (Stream.oneColumn false 1 7)
private def checkIt (i:Nat):=Stream.kernelAt false 1 7 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
theorem bounded (i:Nat) (hi:i≤7):Stream.kernelAt false 1 7 i rows cols=true:=Stream.within block0 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At7
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At8
def rows:Vec:=vecWitness% (Stream.oneRow false 1 8)
def cols:Vec:=vecWitness% (Stream.oneColumn false 1 8)
private def checkIt (i:Nat):=Stream.kernelAt false 1 8 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 1 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 9 checkIt=true:=Stream.together 0 8 1 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤8):Stream.kernelAt false 1 8 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At8
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At9
def rows:Vec:=vecWitness% (Stream.oneRow false 1 9)
def cols:Vec:=vecWitness% (Stream.oneColumn false 1 9)
private def checkIt (i:Nat):=Stream.kernelAt false 1 9 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 2 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 10 checkIt=true:=Stream.together 0 8 2 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤9):Stream.kernelAt false 1 9 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At9
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At10
def rows:Vec:=vecWitness% (Stream.oneRow false 1 10)
def cols:Vec:=vecWitness% (Stream.oneColumn false 1 10)
private def checkIt (i:Nat):=Stream.kernelAt false 1 10 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 3 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 11 checkIt=true:=Stream.together 0 8 3 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤10):Stream.kernelAt false 1 10 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At10
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At11
def rows:Vec:=vecWitness% (Stream.oneRow false 1 11)
def cols:Vec:=vecWitness% (Stream.oneColumn false 1 11)
private def checkIt (i:Nat):=Stream.kernelAt false 1 11 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 4 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 12 checkIt=true:=Stream.together 0 8 4 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤11):Stream.kernelAt false 1 11 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At11
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At12
def rows:Vec:=vecWitness% (Stream.oneRow false 1 12)
def cols:Vec:=vecWitness% (Stream.oneColumn false 1 12)
private def checkIt (i:Nat):=Stream.kernelAt false 1 12 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 5 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 13 checkIt=true:=Stream.together 0 8 5 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤12):Stream.kernelAt false 1 12 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At12
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At13
def rows:Vec:=vecWitness% (Stream.oneRow false 1 13)
def cols:Vec:=vecWitness% (Stream.oneColumn false 1 13)
private def checkIt (i:Nat):=Stream.kernelAt false 1 13 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 6 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 14 checkIt=true:=Stream.together 0 8 6 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤13):Stream.kernelAt false 1 13 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At13
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At14
def rows:Vec:=vecWitness% (Stream.oneRow false 1 14)
def cols:Vec:=vecWitness% (Stream.oneColumn false 1 14)
private def checkIt (i:Nat):=Stream.kernelAt false 1 14 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 7 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 15 checkIt=true:=Stream.together 0 8 7 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤14):Stream.kernelAt false 1 14 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At14
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At15
def rows:Vec:=vecWitness% (Stream.oneRow false 1 15)
def cols:Vec:=vecWitness% (Stream.oneColumn false 1 15)
private def checkIt (i:Nat):=Stream.kernelAt false 1 15 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
theorem bounded (i:Nat) (hi:i≤15):Stream.kernelAt false 1 15 i rows cols=true:=Stream.within through8 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At15
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At15.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At16
def rows:Vec:=vecWitness% (Stream.oneRow false 1 16)
def cols:Vec:=vecWitness% (Stream.oneColumn false 1 16)
private def checkIt (i:Nat):=Stream.kernelAt false 1 16 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 1 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 17 checkIt=true:=Stream.together 0 16 1 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤16):Stream.kernelAt false 1 16 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At16
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At17
def rows:Vec:=vecWitness% (Stream.oneRow false 1 17)
def cols:Vec:=vecWitness% (Stream.oneColumn false 1 17)
private def checkIt (i:Nat):=Stream.kernelAt false 1 17 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 2 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 18 checkIt=true:=Stream.together 0 16 2 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤17):Stream.kernelAt false 1 17 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At17
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At18
def rows:Vec:=vecWitness% (Stream.oneRow false 1 18)
def cols:Vec:=vecWitness% (Stream.oneColumn false 1 18)
private def checkIt (i:Nat):=Stream.kernelAt false 1 18 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 3 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 19 checkIt=true:=Stream.together 0 16 3 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤18):Stream.kernelAt false 1 18 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At18
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At19
def rows:Vec:=vecWitness% (Stream.oneRow false 1 19)
def cols:Vec:=vecWitness% (Stream.oneColumn false 1 19)
private def checkIt (i:Nat):=Stream.kernelAt false 1 19 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 4 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 20 checkIt=true:=Stream.together 0 16 4 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤19):Stream.kernelAt false 1 19 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At19
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At20
def rows:Vec:=vecWitness% (Stream.oneRow false 1 20)
def cols:Vec:=vecWitness% (Stream.oneColumn false 1 20)
private def checkIt (i:Nat):=Stream.kernelAt false 1 20 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 5 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 21 checkIt=true:=Stream.together 0 16 5 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤20):Stream.kernelAt false 1 20 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At20
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At21
def rows:Vec:=vecWitness% (Stream.oneRow false 1 21)
def cols:Vec:=vecWitness% (Stream.oneColumn false 1 21)
private def checkIt (i:Nat):=Stream.kernelAt false 1 21 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 6 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 22 checkIt=true:=Stream.together 0 16 6 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤21):Stream.kernelAt false 1 21 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At21
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At22
def rows:Vec:=vecWitness% (Stream.oneRow false 1 22)
def cols:Vec:=vecWitness% (Stream.oneColumn false 1 22)
private def checkIt (i:Nat):=Stream.kernelAt false 1 22 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 7 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 23 checkIt=true:=Stream.together 0 16 7 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤22):Stream.kernelAt false 1 22 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At22
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At23
def rows:Vec:=vecWitness% (Stream.oneRow false 1 23)
def cols:Vec:=vecWitness% (Stream.oneColumn false 1 23)
private def checkIt (i:Nat):=Stream.kernelAt false 1 23 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
theorem bounded (i:Nat) (hi:i≤23):Stream.kernelAt false 1 23 i rows cols=true:=Stream.within through16 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At23
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At23.bounded
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At24
def rows:Vec:=vecWitness% (Stream.oneRow false 1 24)
def cols:Vec:=vecWitness% (Stream.oneColumn false 1 24)
private def checkIt (i:Nat):=Stream.kernelAt false 1 24 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 1 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 25 checkIt=true:=Stream.together 0 24 1 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤24):Stream.kernelAt false 1 24 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At24
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At25
def rows:Vec:=vecWitness% (Stream.oneRow false 1 25)
def cols:Vec:=vecWitness% (Stream.oneColumn false 1 25)
private def checkIt (i:Nat):=Stream.kernelAt false 1 25 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 2 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 26 checkIt=true:=Stream.together 0 24 2 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤25):Stream.kernelAt false 1 25 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At25
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At26
def rows:Vec:=vecWitness% (Stream.oneRow false 1 26)
def cols:Vec:=vecWitness% (Stream.oneColumn false 1 26)
private def checkIt (i:Nat):=Stream.kernelAt false 1 26 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 3 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 27 checkIt=true:=Stream.together 0 24 3 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤26):Stream.kernelAt false 1 26 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At26
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At27
def rows:Vec:=vecWitness% (Stream.oneRow false 1 27)
def cols:Vec:=vecWitness% (Stream.oneColumn false 1 27)
private def checkIt (i:Nat):=Stream.kernelAt false 1 27 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 4 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 28 checkIt=true:=Stream.together 0 24 4 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤27):Stream.kernelAt false 1 27 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At27
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At28
def rows:Vec:=vecWitness% (Stream.oneRow false 1 28)
def cols:Vec:=vecWitness% (Stream.oneColumn false 1 28)
private def checkIt (i:Nat):=Stream.kernelAt false 1 28 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 5 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 29 checkIt=true:=Stream.together 0 24 5 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤28):Stream.kernelAt false 1 28 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At28
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At29
def rows:Vec:=vecWitness% (Stream.oneRow false 1 29)
def cols:Vec:=vecWitness% (Stream.oneColumn false 1 29)
private def checkIt (i:Nat):=Stream.kernelAt false 1 29 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 6 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 30 checkIt=true:=Stream.together 0 24 6 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤29):Stream.kernelAt false 1 29 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At29
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At30
def rows:Vec:=vecWitness% (Stream.oneRow false 1 30)
def cols:Vec:=vecWitness% (Stream.oneColumn false 1 30)
private def checkIt (i:Nat):=Stream.kernelAt false 1 30 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 7 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 31 checkIt=true:=Stream.together 0 24 7 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤30):Stream.kernelAt false 1 30 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At30
namespace F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At31
def rows:Vec:=vecWitness% (Stream.oneRow false 1 31)
def cols:Vec:=vecWitness% (Stream.oneColumn false 1 31)
private def checkIt (i:Nat):=Stream.kernelAt false 1 31 i rows cols
private theorem block0:Stream.checkRange 0 8 checkIt=true:=by decide +kernel
private theorem block8:Stream.checkRange 8 8 checkIt=true:=by decide +kernel
private theorem through8:Stream.checkRange 0 16 checkIt=true:=Stream.together 0 8 8 checkIt block0 block8
private theorem block16:Stream.checkRange 16 8 checkIt=true:=by decide +kernel
private theorem through16:Stream.checkRange 0 24 checkIt=true:=Stream.together 0 16 8 checkIt through8 block16
private theorem block24:Stream.checkRange 24 8 checkIt=true:=by decide +kernel
private theorem through24:Stream.checkRange 0 32 checkIt=true:=Stream.together 0 24 8 checkIt through16 block24
theorem bounded (i:Nat) (hi:i≤31):Stream.kernelAt false 1 31 i rows cols=true:=Stream.within through24 (Nat.zero_le i) (by omega)
end F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At31
#print axioms F5Caps2833.Occupancy.NumericWeights.Light.Bank0J1.At31.bounded
end
