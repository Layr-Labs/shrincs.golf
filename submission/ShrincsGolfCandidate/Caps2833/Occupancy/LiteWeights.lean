import ShrincsGolfCandidate.Caps2833.Occupancy.WitnessSmall
import ShrincsGolfCandidate.Caps2833.Occupancy.FastLoc

set_option Elab.async false

section
namespace F5Caps2833.Occupancy.NumericWeights.WeightMaker
def choose (n k:Nat):Nat:=((List.range k).foldl (fun c i=>c*(n-i)/(i+1)) 1)
def pack (d n:Nat):Nat:=(List.range (n+1)).foldl (fun t i=>
 let den:=d^n
 let num:=2^224 * choose n i * (d-1)^(n-i)
 t+(((num+den-1)/den) <<< (832*i))) 0
end F5Caps2833.Occupancy.NumericWeights.WeightMaker

namespace F5Caps2833.Occupancy.NumericWeights.Light
set_option autoImplicit false
set_option maxRecDepth 8192
def b1 : Nat→Nat
| 0=>natWitness% (WeightMaker.pack 1 0)
| 1=>natWitness% (WeightMaker.pack 1 1)
| 2=>natWitness% (WeightMaker.pack 1 2)
| 3=>natWitness% (WeightMaker.pack 1 3)
| 4=>natWitness% (WeightMaker.pack 1 4)
| 5=>natWitness% (WeightMaker.pack 1 5)
| 6=>natWitness% (WeightMaker.pack 1 6)
| 7=>natWitness% (WeightMaker.pack 1 7)
| 8=>natWitness% (WeightMaker.pack 1 8)
| 9=>natWitness% (WeightMaker.pack 1 9)
| 10=>natWitness% (WeightMaker.pack 1 10)
| 11=>natWitness% (WeightMaker.pack 1 11)
| 12=>natWitness% (WeightMaker.pack 1 12)
| 13=>natWitness% (WeightMaker.pack 1 13)
| 14=>natWitness% (WeightMaker.pack 1 14)
| 15=>natWitness% (WeightMaker.pack 1 15)
| 16=>natWitness% (WeightMaker.pack 1 16)
| 17=>natWitness% (WeightMaker.pack 1 17)
| 18=>natWitness% (WeightMaker.pack 1 18)
| 19=>natWitness% (WeightMaker.pack 1 19)
| 20=>natWitness% (WeightMaker.pack 1 20)
| 21=>natWitness% (WeightMaker.pack 1 21)
| 22=>natWitness% (WeightMaker.pack 1 22)
| 23=>natWitness% (WeightMaker.pack 1 23)
| 24=>natWitness% (WeightMaker.pack 1 24)
| 25=>natWitness% (WeightMaker.pack 1 25)
| 26=>natWitness% (WeightMaker.pack 1 26)
| 27=>natWitness% (WeightMaker.pack 1 27)
| 28=>natWitness% (WeightMaker.pack 1 28)
| 29=>natWitness% (WeightMaker.pack 1 29)
| 30=>natWitness% (WeightMaker.pack 1 30)
| 31=>natWitness% (WeightMaker.pack 1 31)
| 32=>natWitness% (WeightMaker.pack 1 32)
| 33=>natWitness% (WeightMaker.pack 1 33)
| 34=>natWitness% (WeightMaker.pack 1 34)
| 35=>natWitness% (WeightMaker.pack 1 35)
| 36=>natWitness% (WeightMaker.pack 1 36)
| 37=>natWitness% (WeightMaker.pack 1 37)
| 38=>natWitness% (WeightMaker.pack 1 38)
| 39=>natWitness% (WeightMaker.pack 1 39)
| 40=>natWitness% (WeightMaker.pack 1 40)
| 41=>natWitness% (WeightMaker.pack 1 41)
| 42=>natWitness% (WeightMaker.pack 1 42)
| 43=>natWitness% (WeightMaker.pack 1 43)
| 44=>natWitness% (WeightMaker.pack 1 44)
| 45=>natWitness% (WeightMaker.pack 1 45)
| 46=>natWitness% (WeightMaker.pack 1 46)
| 47=>natWitness% (WeightMaker.pack 1 47)
| 48=>natWitness% (WeightMaker.pack 1 48)
| 49=>natWitness% (WeightMaker.pack 1 49)
| 50=>natWitness% (WeightMaker.pack 1 50)
| 51=>natWitness% (WeightMaker.pack 1 51)
| 52=>natWitness% (WeightMaker.pack 1 52)
| 53=>natWitness% (WeightMaker.pack 1 53)
| 54=>natWitness% (WeightMaker.pack 1 54)
| 55=>natWitness% (WeightMaker.pack 1 55)
| 56=>natWitness% (WeightMaker.pack 1 56)
| 57=>natWitness% (WeightMaker.pack 1 57)
| 58=>natWitness% (WeightMaker.pack 1 58)
| 59=>natWitness% (WeightMaker.pack 1 59)
| 60=>natWitness% (WeightMaker.pack 1 60)
| 61=>natWitness% (WeightMaker.pack 1 61)
| 62=>natWitness% (WeightMaker.pack 1 62)
| 63=>natWitness% (WeightMaker.pack 1 63)
| _=>0
def b8 : Nat→Nat
| 0=>natWitness% (WeightMaker.pack 8 0)
| 1=>natWitness% (WeightMaker.pack 8 1)
| 2=>natWitness% (WeightMaker.pack 8 2)
| 3=>natWitness% (WeightMaker.pack 8 3)
| 4=>natWitness% (WeightMaker.pack 8 4)
| 5=>natWitness% (WeightMaker.pack 8 5)
| 6=>natWitness% (WeightMaker.pack 8 6)
| 7=>natWitness% (WeightMaker.pack 8 7)
| 8=>natWitness% (WeightMaker.pack 8 8)
| 9=>natWitness% (WeightMaker.pack 8 9)
| 10=>natWitness% (WeightMaker.pack 8 10)
| 11=>natWitness% (WeightMaker.pack 8 11)
| 12=>natWitness% (WeightMaker.pack 8 12)
| 13=>natWitness% (WeightMaker.pack 8 13)
| 14=>natWitness% (WeightMaker.pack 8 14)
| 15=>natWitness% (WeightMaker.pack 8 15)
| 16=>natWitness% (WeightMaker.pack 8 16)
| 17=>natWitness% (WeightMaker.pack 8 17)
| 18=>natWitness% (WeightMaker.pack 8 18)
| 19=>natWitness% (WeightMaker.pack 8 19)
| 20=>natWitness% (WeightMaker.pack 8 20)
| 21=>natWitness% (WeightMaker.pack 8 21)
| 22=>natWitness% (WeightMaker.pack 8 22)
| 23=>natWitness% (WeightMaker.pack 8 23)
| 24=>natWitness% (WeightMaker.pack 8 24)
| 25=>natWitness% (WeightMaker.pack 8 25)
| 26=>natWitness% (WeightMaker.pack 8 26)
| 27=>natWitness% (WeightMaker.pack 8 27)
| 28=>natWitness% (WeightMaker.pack 8 28)
| 29=>natWitness% (WeightMaker.pack 8 29)
| 30=>natWitness% (WeightMaker.pack 8 30)
| 31=>natWitness% (WeightMaker.pack 8 31)
| 32=>natWitness% (WeightMaker.pack 8 32)
| 33=>natWitness% (WeightMaker.pack 8 33)
| 34=>natWitness% (WeightMaker.pack 8 34)
| 35=>natWitness% (WeightMaker.pack 8 35)
| 36=>natWitness% (WeightMaker.pack 8 36)
| 37=>natWitness% (WeightMaker.pack 8 37)
| 38=>natWitness% (WeightMaker.pack 8 38)
| 39=>natWitness% (WeightMaker.pack 8 39)
| 40=>natWitness% (WeightMaker.pack 8 40)
| 41=>natWitness% (WeightMaker.pack 8 41)
| 42=>natWitness% (WeightMaker.pack 8 42)
| 43=>natWitness% (WeightMaker.pack 8 43)
| 44=>natWitness% (WeightMaker.pack 8 44)
| 45=>natWitness% (WeightMaker.pack 8 45)
| 46=>natWitness% (WeightMaker.pack 8 46)
| 47=>natWitness% (WeightMaker.pack 8 47)
| 48=>natWitness% (WeightMaker.pack 8 48)
| 49=>natWitness% (WeightMaker.pack 8 49)
| 50=>natWitness% (WeightMaker.pack 8 50)
| 51=>natWitness% (WeightMaker.pack 8 51)
| 52=>natWitness% (WeightMaker.pack 8 52)
| 53=>natWitness% (WeightMaker.pack 8 53)
| 54=>natWitness% (WeightMaker.pack 8 54)
| 55=>natWitness% (WeightMaker.pack 8 55)
| 56=>natWitness% (WeightMaker.pack 8 56)
| 57=>natWitness% (WeightMaker.pack 8 57)
| 58=>natWitness% (WeightMaker.pack 8 58)
| 59=>natWitness% (WeightMaker.pack 8 59)
| 60=>natWitness% (WeightMaker.pack 8 60)
| 61=>natWitness% (WeightMaker.pack 8 61)
| 62=>natWitness% (WeightMaker.pack 8 62)
| 63=>natWitness% (WeightMaker.pack 8 63)
| _=>0
def b16 : Nat→Nat
| 0=>natWitness% (WeightMaker.pack 16 0)
| 1=>natWitness% (WeightMaker.pack 16 1)
| 2=>natWitness% (WeightMaker.pack 16 2)
| 3=>natWitness% (WeightMaker.pack 16 3)
| 4=>natWitness% (WeightMaker.pack 16 4)
| 5=>natWitness% (WeightMaker.pack 16 5)
| 6=>natWitness% (WeightMaker.pack 16 6)
| 7=>natWitness% (WeightMaker.pack 16 7)
| 8=>natWitness% (WeightMaker.pack 16 8)
| 9=>natWitness% (WeightMaker.pack 16 9)
| 10=>natWitness% (WeightMaker.pack 16 10)
| 11=>natWitness% (WeightMaker.pack 16 11)
| 12=>natWitness% (WeightMaker.pack 16 12)
| 13=>natWitness% (WeightMaker.pack 16 13)
| 14=>natWitness% (WeightMaker.pack 16 14)
| 15=>natWitness% (WeightMaker.pack 16 15)
| 16=>natWitness% (WeightMaker.pack 16 16)
| 17=>natWitness% (WeightMaker.pack 16 17)
| 18=>natWitness% (WeightMaker.pack 16 18)
| 19=>natWitness% (WeightMaker.pack 16 19)
| 20=>natWitness% (WeightMaker.pack 16 20)
| 21=>natWitness% (WeightMaker.pack 16 21)
| 22=>natWitness% (WeightMaker.pack 16 22)
| 23=>natWitness% (WeightMaker.pack 16 23)
| 24=>natWitness% (WeightMaker.pack 16 24)
| 25=>natWitness% (WeightMaker.pack 16 25)
| 26=>natWitness% (WeightMaker.pack 16 26)
| 27=>natWitness% (WeightMaker.pack 16 27)
| 28=>natWitness% (WeightMaker.pack 16 28)
| 29=>natWitness% (WeightMaker.pack 16 29)
| 30=>natWitness% (WeightMaker.pack 16 30)
| 31=>natWitness% (WeightMaker.pack 16 31)
| 32=>natWitness% (WeightMaker.pack 16 32)
| 33=>natWitness% (WeightMaker.pack 16 33)
| 34=>natWitness% (WeightMaker.pack 16 34)
| 35=>natWitness% (WeightMaker.pack 16 35)
| 36=>natWitness% (WeightMaker.pack 16 36)
| 37=>natWitness% (WeightMaker.pack 16 37)
| 38=>natWitness% (WeightMaker.pack 16 38)
| 39=>natWitness% (WeightMaker.pack 16 39)
| 40=>natWitness% (WeightMaker.pack 16 40)
| 41=>natWitness% (WeightMaker.pack 16 41)
| 42=>natWitness% (WeightMaker.pack 16 42)
| 43=>natWitness% (WeightMaker.pack 16 43)
| 44=>natWitness% (WeightMaker.pack 16 44)
| 45=>natWitness% (WeightMaker.pack 16 45)
| 46=>natWitness% (WeightMaker.pack 16 46)
| 47=>natWitness% (WeightMaker.pack 16 47)
| 48=>natWitness% (WeightMaker.pack 16 48)
| 49=>natWitness% (WeightMaker.pack 16 49)
| 50=>natWitness% (WeightMaker.pack 16 50)
| 51=>natWitness% (WeightMaker.pack 16 51)
| 52=>natWitness% (WeightMaker.pack 16 52)
| 53=>natWitness% (WeightMaker.pack 16 53)
| 54=>natWitness% (WeightMaker.pack 16 54)
| 55=>natWitness% (WeightMaker.pack 16 55)
| 56=>natWitness% (WeightMaker.pack 16 56)
| 57=>natWitness% (WeightMaker.pack 16 57)
| 58=>natWitness% (WeightMaker.pack 16 58)
| 59=>natWitness% (WeightMaker.pack 16 59)
| 60=>natWitness% (WeightMaker.pack 16 60)
| 61=>natWitness% (WeightMaker.pack 16 61)
| 62=>natWitness% (WeightMaker.pack 16 62)
| 63=>natWitness% (WeightMaker.pack 16 63)
| _=>0
def at16 (n k:Nat):Nat:=(b16 n >>> (832*k))%2^256
end F5Caps2833.Occupancy.NumericWeights.Light
end

section
namespace F5Caps2833.Occupancy.NumericWeights.Light
set_option autoImplicit false
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
def unit:Nat:=2^224
def twice (x:Nat):Nat:=(x+unit*unit-1)/(unit*unit)
def gl (r:Bool) (j v o u:Nat):Nat:=if v+o≤10 ∧ u≤24 then FastLoc.entry r j ((v*(23-v)/2+o)*25+u) else unit
def gu (r:Bool) (j m v:Nat):Nat:=if v=0 then 0 else if m≤12 then FastLoc.entry r j ((m-1)*m/2+v-1) else unit
def tab {α:Type} (n:Nat) (f:Nat→α):Array α:=((List.range n).map f).toArray
def sum (n:Nat) (f:Nat→Nat):Nat:=(List.range n).foldl (fun t i=>t+f i) 0
def regLine (r:Bool) (j z m:Nat):Array Nat:=tab (z+1) fun k=>twice (sum (m+1) fun v=>if v≤k then
 at16 m v*gl r j v (m-v) (z-m-(k-v))*at16 (z-m) (k-v) else 0)
def guardLine (r:Bool) (j z m:Nat):Array Nat:=tab (z+1) fun k=>twice (sum (m+1) fun v=>if v≤k then
 at16 m v*gu r j m v*at16 (z-m) (k-v) else 0)
def regBlock (r:Bool) (j z:Nat):Array (Array Nat):=tab (z+1) (regLine r j z)
def guardBlock (r:Bool) (j z:Nat):Array (Array Nat):=tab (z+1) (guardLine r j z)
end F5Caps2833.Occupancy.NumericWeights.Light
end

section
namespace F5Caps2833.Occupancy.NumericWeights.Light
set_option autoImplicit false
abbrev Vec:=Array Nat
abbrev Mat:=Array Vec
abbrev Tensor:=Array Mat

def rounded (n:Nat):Nat:=(n+unit-1)/unit
def read (a:Mat) (i j:Nat):Nat:=(a.getD i #[]).getD j 0
def weight (d n i:Nat):Nat:=((if d=1 then b1 n else if d=8 then b8 n else b16 n) >>> (832*i))%2^256
def bins (d q:Nat):Mat:=tab (q+1) fun n=>tab (n+1) (weight d n)
def kernel (guard r:Bool) (j q:Nat):Tensor:=tab (q+1) (if guard then guardBlock r j else regBlock r j)
def terminal (r:Bool) (j d q:Nat):Mat:=tab (q+1) fun z=>tab (z+1) fun m=>rounded (sum (m+1) (fun v=>weight d m v*gu r j m v))
def step (q:Nat) (p:Mat) (k:Tensor) (old:Mat):Mat:=tab (q+1) fun z=>
 let tmp:=tab (z+1) fun j=>rounded (sum (q-z+1) (fun b=>read p (q-z) b * read old (j+b) j))
 tab (z+1) fun m=>rounded (sum (z+1) (fun j=>read (k.getD z #[]) m j*tmp.getD j 0))
def reg5 (r:Bool) (q idx:Nat) (seed:Mat):Mat:=(List.range 5).foldl (fun last k=>step q (bins 16 q) (kernel false r (idx+4-k) q) last) seed
def low (r:Bool) (q:Nat):Mat:=reg5 r q 6 (terminal r 11 8 q)
def mid (r:Bool) (q:Nat):Mat:=reg5 r q 0 (step q (bins 16 q) (kernel true r 5 q) (low r q))
def high (r:Bool) (q:Nat):Mat:=reg5 r q 0 (terminal r 5 16 q)
def initial (q:Nat) (p a v:Mat):Nat:=twice (sum (q+1) (fun z=>sum (z+1) (fun m=>read p q z*read a z m*read v z m)))
def initialValue (r:Bool) (q:Nat) (v:Mat):Nat:=initial q (bins (if r then 16 else 8) q) (bins 1 q) v
def invoice3 (r:Bool) (q:Nat):Nat×Nat×Nat:=
 (initialValue r q (mid r q),rounded (sum (q+1) (fun z=>read (bins 16 q) q z*read (low r q) z z)),initialValue r q (high r q))
end F5Caps2833.Occupancy.NumericWeights.Light
end

section
namespace F5Caps2833.Occupancy.NumericWeights.Light.Stream
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def quickMask (s w n : Nat) : Nat :=
  (((1 <<< (s * n)) - 1) / ((1 <<< s) - 1)) * ((1 <<< w) - 1)
def qword (x i : Nat) : Nat := (x >>> (832 * i)) &&& ((1 <<< 256) - 1)
def qenc : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => qenc n f + (f n <<< (832 * n))
def seqDot : Nat → Nat → Nat → Nat → List Nat → Nat
  | 0, _, _, _, _ => 0
  | _ + 1, _, _, _, [] => 0
  | t + 1, i, w, m, x :: xs => qword w i * (x &&& m) + seqDot t (i + 1) w m xs
def listBand (t n w : Nat) (a : Vec) (out : Nat) : Bool :=
  let m := quickMask 832 256 n
  let x := seqDot t 0 w m a.toList + (unit - 1) * quickMask 832 1 n
  decide (x = unit * (out &&& m) + (x &&& quickMask 832 224 n))
def diagonalList : Nat → Nat → List Nat → Nat
  | 0, _, _ => 0
  | _ + 1, _, [] => 0
  | n + 1, i, x :: xs => (qword x i <<< (832 * i)) + diagonalList n (i + 1) xs
def streamDiag (q b : Nat) (rows : Vec) (out : Nat) : Bool :=
  decide (diagonalList (q - b + 1) 0 (rows.toList.drop b) = out &&& quickMask 832 256 (q - b + 1))
def streamI (q : Nat) (pw rows ds tmp output : Vec) (cols : Mat) (z : Nat) : Bool :=
  streamDiag q z rows (ds.getD z 0) &&
  listBand (q - z + 1) (z + 1) (pw.getD (q - z) 0) ds (tmp.getD z 0) &&
  listBand (z + 1) (z + 1) (tmp.getD z 0) (cols.getD z #[]) (output.getD z 0)
def rows (q:Nat) (a:Mat):Vec:=tab (q+1) fun z=>qenc (z+1) (read a z)
def diagonals (q:Nat) (a:Mat):Vec:=tab (q+1) fun b=>qenc (q-b+1) (fun j=>read a (j+b) j)
def temps (q:Nat) (a:Mat):Vec:=tab (q+1) fun z=>qenc (z+1) fun j=>rounded (sum (q-z+1) (fun b=>weight 16 (q-z) b*read a (j+b) j))
def columns (r:Bool) (j q:Nat):Mat:=tab (q+1) fun z=>
 let k:=(if j=5 then guardBlock r j z else regBlock r j z)
 tab (z+1) fun i=>qenc (z+1) (fun m=>read k m i)
def oneColumn (r:Bool) (j z:Nat):Vec:= let k:=(if j=5 then guardBlock r j z else regBlock r j z);tab (z+1) fun i=>qenc (z+1) (fun m=>read k m i)
def oneRow (r:Bool) (j z:Nat):Vec:= let k:=(if j=5 then guardBlock r j z else regBlock r j z);tab (z+1) fun m=>qenc (z+1) (read k m)
def singleCheck (q z:Nat) (pw rows ds tmp output cols:Vec):Bool:=streamDiag q z rows (ds.getD z 0) && listBand (q-z+1) (z+1) (pw.getD (q-z) 0) ds (tmp.getD z 0) && listBand (z+1) (z+1) (tmp.getD z 0) cols (output.getD z 0)
def powers (q:Nat):Vec:=tab (q+1) b16
end F5Caps2833.Occupancy.NumericWeights.Light.Stream
end
