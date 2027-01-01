-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusText.Radix

/-!
Pure bounded expansion of a raw DEFLATE stream (RFC 1951). An expansion
is text, not a declaration or a proof. All declarations still go through
Lean's parser, elaborator and kernel. No input other than the literal in
the importing Lean module is read.
-/
namespace CamusText.Deflate

abbrev Read := Except String

/-- Read up to 16 little-endian bits. Input has three zero guard bytes.
The caller checks the final bit position even when a table reads ahead. -/
@[inline] def bits (src : ByteArray) (p n : Nat) : Nat :=
  let i := p >>> 3
  let w := src[i]!.toNat ||| (src[i+1]!.toNat <<< 8) ||| (src[i+2]!.toNat <<< 16)
  (w >>> (p &&& 7)) &&& ((1 <<< n) - 1)

structure Codebook where
  width : Nat
  entries : Array Nat
  deriving Inhabited

/-- A leaf packs the number of consumed bits in the low nibble. -/
def table (lengths : Array Nat) : Read Codebook := do
  let mut hi := 0
  let mut count := Array.replicate 16 0
  for n in lengths do
    if n > 15 then throw "invalid code length"
    if n != 0 then count := count.modify n (· + 1)
    hi := max hi n
  let mut start := Array.replicate 16 0
  let mut x := 0
  for n in [1:hi+1] do
    x := (x + count[n-1]!) * 2
    if x + count[n]! > 1 <<< n then throw "oversubscribed tree"
    start := start.set! n x
  let mut slots := Array.replicate (1 <<< hi) 0
  for i in [:lengths.size] do
    let n := lengths[i]!
    if n == 0 then continue
    let mut k := start[n]!
    start := start.set! n (k+1)
    let mut j := 0
    for _ in [:n] do
      j := (j <<< 1) ||| (k &&& 1)
      k := k >>> 1
    let leaf := (i <<< 4) ||| n
    for _ in [:(1 <<< (hi-n))] do
      slots := slots.set! j leaf
      j := j + (1 <<< n)
  return ⟨hi, slots⟩

@[inline] def leaf (src : ByteArray) (p : Nat) (t : Codebook) : Nat :=
  t.entries[bits src p t.width]!

def fixed : Read (Codebook × Codebook) := do
  return (← table (Array.replicate 144 8 ++ Array.replicate 112 9 ++
                    Array.replicate 24 7 ++ Array.replicate 8 8),
          ← table (Array.replicate 32 5))

def order : Array Nat := #[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]

def dynamic (s : ByteArray) (atBit : Nat) : Read (Codebook × Codebook × Nat) := do
  let nL := 257 + bits s atBit 5
  let nD := 1 + bits s (atBit+5) 5
  let nC := 4 + bits s (atBit+10) 4
  if nL > 286 then throw "bad literal count"
  let mut p := atBit + 14
  let mut sizes := Array.replicate 19 0
  for i in [:nC] do
    if p+3 > 8*(s.size-3) then throw "short code header"
    sizes := sizes.set! order[i]! (bits s p 3)
    p := p+3
  let alphabet ← table sizes
  let mut lens : Array Nat := #[]
  while lens.size < nL + nD do
    if p >= 8*(s.size-3) then throw "short code alphabet"
    let c := leaf s p alphabet
    if c == 0 then throw "invalid code alphabet"
    let sym := c >>> 4
    p := p + (c &&& 15)
    if sym < 16 then
      lens := lens.push sym
    else
      if sym == 16 && lens.isEmpty then throw "undefined previous length"
      let n := if sym == 16 then 2 else if sym == 17 then 3 else 7
      if p+n > 8*(s.size-3) then throw "short repeat"
      let qty := (if sym == 18 then 11 else 3) + bits s p n
      p := p+n
      let value := if sym == 16 then lens.back! else 0
      for _ in [:qty] do lens := lens.push value
  if lens.size != nL + nD || lens[256]! == 0 then throw "invalid code table"
  return (← table (lens.extract 0 nL), ← table (lens.extract nL lens.size), p)

def baseLength : Array Nat := #[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,
  35,43,51,59,67,83,99,115,131,163,195,227,258]

def expand (buf : ByteArray) (size : Nat) : Read ByteArray := do
  if size > 1048576 || buf.size > 1048576 then throw "math block too large"
  let limit := buf.size * 8
  let s := ((buf.push 0).push 0).push 0
  let mut p := 0
  let mut out := ByteArray.emptyWithCapacity size
  let mut last := false
  while !last do
    if p+3 > limit then throw "short block"
    last := bits s p 1 == 1
    let kind := bits s (p+1) 2
    p := p+3
    if kind == 3 then throw "unknown block"
    if kind == 0 then
      p := ((p+7) >>> 3) <<< 3
      if p+32 > limit then throw "short stored length"
      let n := bits s p 16
      if n + bits s (p+16) 16 != 65535 then throw "stored length mismatch"
      p := p + 32
      if out.size+n > size || p+8*n > limit then throw "invalid stored length"
      for i in [:n] do out := out.push s[(p >>> 3)+i]!
      p := p+8*n
    else
      let (lit,dist,start) ← if kind == 1 then do
          let (l,d) ← fixed
          pure (l,d,p)
        else dynamic s p
      p := start
      repeat
        if p >= limit then throw "missing end of block"
        let word := leaf s p lit
        if word == 0 then throw "invalid literal code"
        p := p + (word &&& 15)
        let sym := word >>> 4
        if sym == 256 then break
        if sym < 256 then
          if out.size >= size then throw "extra literal"
          out := out.push sym.toUInt8
        else
          if sym > 285 then throw "reserved length"
          let n := if sym == 285 then 0 else ((sym-257) >>> 2) - 1
          if p+n >= limit then throw "short length"
          let len := baseLength[sym-257]! + bits s p n
          p := p+n
          let d := leaf s p dist
          if d == 0 || d >>> 4 >= 30 then throw "bad distance code"
          p := p + (d &&& 15)
          let id := d >>> 4
          let m := (id >>> 1) - 1
          if p+m > limit then throw "short distance"
          let offset := if id < 4 then id+1 else
            (((id &&& 1)+2) <<< m) + 1 + bits s p m
          p := p+m
          if offset > out.size || out.size+len > size then throw "invalid copy"
          for _ in [:len] do
            let a := out[out.size-offset]!
            out := out.push a
  if out.size != size || p > limit || limit-p >= 32 then throw "bad final size"
  for i in [((p+7) >>> 3):buf.size] do
    if buf[i]! != 0 then throw "nonzero radix padding"
  return out

def decode (text : String) (size : Nat) : Read String := do
  let raw ← expand (← unpack text.toUTF8) size
  let some result := String.fromUTF8? raw | throw "bad UTF-8"
  return result

end CamusText.Deflate
