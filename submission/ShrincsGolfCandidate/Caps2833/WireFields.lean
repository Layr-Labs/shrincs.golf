import ShrincsGolfCandidate.Caps2833.WireEntryArithmetic
import ShrincsGolfCandidate.Caps2833.WireEntryArithmetic

set_option Elab.async false

namespace F5Caps2833.Wire
open Radix
set_option autoImplicit false
set_option maxRecDepth 8192
set_option exponentiation.threshold 24000

@[ext] structure Material where
  nodes : Fin 172 → Nat
  quotients : Fin 4 → Nat
  salt : Nat
  counters : Fin 4 → Nat

abbrev Raw := BitVec (8*2833)
abbrev radix : Nat := 36079
abbrev nodeBase : Nat := 2^112
abbrev quotientBase : Nat := 2^96
abbrev saltCap : Nat := radix*(2*nodeBase)
abbrev simplexRadix : Nat := 48277230

def atN {n : Nat} (a : Fin n → Nat) (i : Nat) := if h : i<n then a ⟨i,h⟩ else 0
@[simp] theorem atN_fin {n : Nat} (a : Fin n → Nat) (i : Fin n) : atN a i.val = a i := by
   simp only [atN,dif_pos i.isLt]

def divisor : Bool → Nat → Nat
 | false,0 => 39787 | false,1 => 43322 | false,_ => 53457
 | true,0 => 51370 | true,1 => 46090 | true,2 => 55855 | true,_ => 49111
def bucket : Bool → Nat → Nat
 | false,0 => 27579 | false,1 => 30030 | false,_ => 37054
 | true,0 => 35608 | true,1 => 31948 | true,2 => 38716 | true,_ => 34042
def qCap (r : Bool) (i : Nat) := (radix*nodeBase+divisor r i-1)/divisor r i
def qHigh (r : Bool) (i : Nat) := (qCap r i+quotientBase-1)/quotientBase
def nodeFactor (i : Nat) := if i<136 then 2 else 1

def coarse (r : Bool) (m : Material) : Simplex.Four :=
  (m.counters 0 / bucket r 0, m.counters 1 / bucket r 1,
   m.counters 2 / bucket r 2, m.counters 3 / bucket r 3)
def four (c : Simplex.Four) : Nat → Nat
 | 0 => c.1 | 1 => c.2.1 | 2 => c.2.2.1 | _ => c.2.2.2

def Valid (r : Bool) (m : Material) : Prop :=
  (∀ i, m.nodes i < radix*(nodeFactor i*nodeBase)) ∧
  (∀ i, m.quotients i < qCap r i) ∧ m.salt < saltCap ∧ Simplex.sum4 (coarse r m) ≤ 182
instance (r : Bool) (m : Material) : Decidable (Valid r m) := by unfold Valid; infer_instance

def hi (m : Material) : Nat → Nat
 | 0 => m.salt/(2*nodeBase)
 | i+1 => atN m.nodes i / (nodeFactor i*nodeBase)

def tailRad (r : Bool) (i : Nat) :=
  if i<29 then radix else if i<33 then qHigh r (i-29) else if i<37 then bucket r (i-33) else simplexRadix
def tailValue (r : Bool) (m : Material) (i : Nat) :=
  if i<29 then hi m (144+i) else if i<33 then atN m.quotients (i-29)/quotientBase
  else if i<37 then atN m.counters (i-33)%bucket r (i-33) else Simplex.encode4 (coarse r m)

def block (m : Material) (g : Nat) := pack (fun _=>radix) (fun j=>hi m (36*g+j)) 36
def widths : Nat → Nat
 | 0 => 2^(172*112) | 1 => 2^(4*96) | 2 => nodeBase | 3 => 2^136 | 4 => 2
 | 5 | 6 | 7 | 8 => 2^545 | _ => 2^587
def plane (r : Bool) (m : Material) : Nat → Nat
 | 0 => pack (fun _=>nodeBase) (fun i=>atN m.nodes i % nodeBase) 172
 | 1 => pack (fun _=>quotientBase) (fun i=>atN m.quotients i % quotientBase) 4
 | 2 => m.salt%nodeBase
 | 3 => pack (fun _=>2) (fun i=>(atN m.nodes i / nodeBase)%2) 136
 | 4 => (m.salt/nodeBase)%2
 | 5 => block m 0 | 6 => block m 1 | 7 => block m 2 | 8 => block m 3
 | _ => pack (tailRad r) (tailValue r m) 38
def encode (r : Bool) (m : Material) : Raw := BitVec.ofNat _ (pack widths (plane r m) 10)
def readPlane (raw : Raw) := digit widths raw.toNat

def getHigh (r : Bool) (p : Nat → Nat) (i : Nat) :=
  if i<144 then digit (fun _=>radix) (p (5+i/36)) (i%36) else digit (tailRad r) (p 9) (i-144)

def readSalt (p : Nat → Nat) := p 2 + nodeBase*(p 4+2*digit (fun _=>radix) (p 5) 0)
def saltOf (raw : Raw) : Option Nat := some (readSalt (readPlane raw))

def assemble (r : Bool) (p : Nat → Nat) : Material :=
  let c := Simplex.decode4 (digit (tailRad r) (p 9) 37)
  { nodes := fun i =>
      let h := getHigh r p (i.val+1)
      digit (fun _=>nodeBase) (p 0) i.val + nodeBase*
        (if i.val<136 then digit (fun _=>2) (p 3) i.val + 2*h else h)
    quotients := fun i => digit (fun _=>quotientBase) (p 1) i.val + quotientBase*digit (tailRad r) (p 9) (29+i.val)
    salt := readSalt p
    counters := fun i => digit (tailRad r) (p 9) (33+i.val) + bucket r i.val * four c i.val }

def decode (r : Bool) (raw : Raw) : Option Material :=
  let m := assemble r (readPlane raw)
  if Valid r m ∧ encode r m = raw then some m else none

theorem encode_decode {r : Bool} {raw : Raw} {m : Material} (h : decode r raw = some m) :
    encode r m = raw := by
  simp only [decode] at h
  split at h
  · rename_i ok; cases h; exact ok.2
  · contradiction

theorem valid_decode {r : Bool} {raw : Raw} {m : Material} (h : decode r raw = some m) :
    Valid r m := by
  simp only [decode] at h
  split at h
  · rename_i ok; cases h; exact ok.1
  · contradiction

theorem saltOf_decode {r : Bool} {raw : Raw} {m : Material} (h : decode r raw = some m) :
    saltOf raw=some m.salt := by
  simp only [decode] at h
  split at h
  · cases h; rfl
  · contradiction
end F5Caps2833.Wire
