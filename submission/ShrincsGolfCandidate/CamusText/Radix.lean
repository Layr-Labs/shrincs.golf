-- SPDX-License-Identifier: Apache-2.0
import Lean
/-!
An alternative notation for long hexadecimal numerals. Each five ASCII
digits represents four bytes, most significant first. The leading digit
in a numeric argument gives the number of omitted high zero *nibbles*.
The result of the macro is a numLit, as for an ordinary 0x numeral.
-/
namespace CamusText
open Lean

def digits : String :=
  "!#$%&()*+,.0123456789:;<=>?@ABCDEFGHIJKLMNOPQRSTUVWXYZ[]^_abcdefghijklmnopqrstuvwxyz|"

def lookup : Array Nat := Id.run do
  let mut map := Array.replicate 256 85
  for i in [:digits.toUTF8.size] do
    map := map.set! (digits.toUTF8[i]!.toNat) i
  return map

@[inline] def digit (src : ByteArray) (i : Nat) : Nat :=
  lookup[src[i]!.toNat]!

/-- The input is padded on the right only by its producer, when needed. -/
def unpack (src : ByteArray) (start : Nat := 0) : Except String ByteArray := do
  if start > src.size || (src.size - start) % 5 != 0 then throw "bad radix length"
  let mut buf := ByteArray.emptyWithCapacity ((src.size - start) / 5 * 4)
  let mut i := start
  while i < src.size do
    let a := digit src i
    let b := digit src (i+1)
    let c := digit src (i+2)
    let d := digit src (i+3)
    let e := digit src (i+4)
    if a >= 85 || b >= 85 || c >= 85 || d >= 85 || e >= 85 then
      throw "bad radix digit"
    let w := (((a * 85 + b) * 85 + c) * 85 + d) * 85 + e
    if w >= 4294967296 then throw "bad radix group"
    buf := buf.push (w >>> 24).toUInt8
    buf := buf.push (w >>> 16).toUInt8
    buf := buf.push (w >>> 8).toUInt8
    buf := buf.push w.toUInt8
    i := i + 5
  return buf

@[inline] def hexdigit (n : Nat) : UInt8 :=
  (if n < 10 then n + 48 else n + 87).toUInt8

def hexLiteral (s : String) : Except String String := do
  let input := s.toUTF8
  if input.size < 6 then throw "short numeral"
  let skip := digit input 0
  if skip > 7 then throw "invalid padding"
  let buf ← unpack input 1
  let mut out := ByteArray.emptyWithCapacity (2 + buf.size * 2)
  out := (out.push 48).push 120
  for i in [:buf.size] do
    let b := buf[i]!.toNat
    if i * 2 >= skip then out := out.push (hexdigit (b >>> 4))
    else if b >= 16 then throw "nonzero padding"
    if i * 2 + 1 >= skip then out := out.push (hexdigit (b &&& 15))
    else if b % 16 != 0 then throw "nonzero padding"
  let some result := String.fromUTF8? out | throw "invalid numeral"
  return result

syntax:max "camusNat% " str : term

macro_rules
  | `(camusNat% $v:str) => do
    match hexLiteral v.getString with
    | .error msg => Macro.throwError msg
    | .ok raw => return Syntax.mkNumLit raw
end CamusText
