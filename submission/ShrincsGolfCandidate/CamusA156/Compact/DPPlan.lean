-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Copy
import ShrincsGolfCandidate.CamusA156.Compact.Rom
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.HTTables

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace DP
open A156.Images A156.VerifyHT.Tables

def orig := chunksToNats verifyImageData
def head := orig.take 81 ++ Root.cells
def tail := (orig.drop 8192).take 58
def book := head ++ (List.replicate 8060 0 ++ orig.drop 8192)

structure Task where
  pair : Bool
  reset : Bool
  a : Nat
  b : Nat
  dst : Nat
  n : Nat

def row (base width stride i : Nat) : List Task :=
  let start := base + i*stride
  let n := min stride ((i+1)*(width-1)+1)
  [⟨false,true,start,132,start+stride,width⟩] ++
    if n > width then [⟨false,false,start+width,start,start+stride+width,n-width⟩] else []

def layer (base width stride rank : Nat) : List Task :=
  [⟨false,true,120,132,base,1⟩] ++
  (List.range 11).flatMap (row base width stride) ++
  [⟨true,true,base+11*stride,base+rank*stride,base+12*stride+2,stride⟩]

def plan := layer 8250 56 431 10 ++ layer 14286 44 393 11 ++ layer 19790 43 400 11

def stride (d : Bool) := if d then 2 else 1
def slice (p n : Nat) := (book.drop p).take n
def fast (p n : Nat) :=
  if 8192 ≤ p ∧ p < 25392 then
    ((chunksToNats (verifyImageData.drop (p/64))).drop (p%64)).take n
  else slice p n

def Task.xs (t : Task) := fast t.a t.n
def Task.ys (t : Task) := fast t.b t.n
def Task.zs (t : Task) := fast t.dst (stride t.pair*t.n)
def Task.stop (t : Task) := t.dst + stride t.pair*t.n
def Task.out (t : Task) := w ((fast (t.stop-stride t.pair) 1).headD 0)

def rise (l x y : Word) := l + x - y
def low (l x y : Word) := l + x*y
def high (l h x y : Word) :=
  h + rv64_mulhu x y + (if (low l x y).ult (x*y) then 1 else 0 : Word)

def scan (d : Bool) (out : Word) (l h : Word) : List Nat → List Nat → List Nat → Bool
  | [],[],[] => l == out
  | x::xs,y::ys,z::zs =>
    if d then
      match zs with
      | u::us => (low l (w x) (w y) == w z) && (high l h (w x) (w y) == w u) &&
        scan d out (w z) (w u) xs ys us
      | [] => false
    else (rise l (w x) (w y) == w z) && scan d out (w z) h xs ys zs
  | _,_,_ => false

def check (t : Task) (l : Word) : Bool :=
  scan t.pair t.out (if t.reset then 0 else l) 0 t.xs (if t.pair then t.ys.reverse else t.ys) t.zs

def dataCheck (l : Word) : List Task → Bool
  | [] => true
  | t :: ts => check t l && dataCheck t.out ts

def skip (n : Nat) := (8-n%8)%8
def unitCost (d : Bool) := if d then 16 else 5
def Task.cycles (t : Task) :=
  11 + (unitCost t.pair*t.n + 4*((skip t.n+t.n)/8) + 1)

end DP
end A156.Compact
