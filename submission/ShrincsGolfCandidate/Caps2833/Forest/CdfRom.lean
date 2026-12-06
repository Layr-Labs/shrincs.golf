import ShrincsGolfCandidate.Caps2833.Forest.RomParams

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Memory WotsRank.Machine RomParams
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

structure Row where
  bytes : Nat
  groups : Nat
  bits : Nat
  deriving DecidableEq

def rowOff (sg r : Bool) (j : Fin 12) := offsetOf sg 0xffd79c 0xffd7a2+6*(12*r.toNat+j.val)
def groupOff (sg : Bool) (row : Row) (bin : Nat) := offsetOf sg 0xffd82c 0xffd832+20*(row.groups+bin/16)
def lowOff (sg : Bool) (row : Row) (i : Nat) := offsetOf sg 0xffdf0c 0xffdf12+row.bytes+i*row.bits/8

def rowAt (sg r : Bool) (j : Fin 12) : Row :=
  let a:=rowOff sg r j
  ⟨raw sg a 16,raw sg (a+2) 16,raw sg (a+4) 8⟩

def rangeAt (sg : Bool) (row : Row) (bin : Nat) : Nat×Nat :=
  let p:=groupOff sg row bin
  let g:=raw sg p 16
  let a:=p+2+bin%16
  (g+raw sg a 8,g+raw sg (a+1) 8)

def lowAt (sg : Bool) (row : Row) (i : Nat) :=
  let a:=lowOff sg row i
  let w:=raw sg a 8+256*raw sg (a+1) 8
  (w >>> (i*row.bits%8))%2^row.bits

def find (sg : Bool) (row : Row) (k : Nat) : Nat → Nat → Nat → Nat
 | 0,lo,_=>lo
 | f+1,lo,hi=>
   if lo<hi then
     let m:=(lo+hi)/2
     if k≤lowAt sg row m then find sg row k f lo m else find sg row k f (m+1) hi
   else lo

def wordIndex (sg r : Bool) (j : Fin 12) (rank : Nat) :=
  let row:=rowAt sg r j
  let limits:=rangeAt sg row (rank/2^row.bits)
  find sg row (rank%2^row.bits) 12 limits.1 limits.2

def endpoint (r : Bool) (j : Fin 12) (i : Nat) :=
  Rows.cell (Rows.cells r j.val).2 i%65536

def edge (r : Bool) (j : Fin 12) (index threshold : Nat) : Bool :=
  let n:=(Rows.cells r j.val).1
  decide (index≤n ∧ (0 < index → endpoint r j (index-1)<threshold) ∧ (index<n → threshold≤endpoint r j index))

def checkRange (sg r : Bool) (j : Fin 12) (row : Row) (bin : Nat) : Bool :=
  let a:=rangeAt sg row bin
  decide (a.1≤a.2) && edge r j a.1 (bin*2^row.bits) && edge r j a.2 ((bin+1)*2^row.bits)

theorem low_read {s : MachineState} {sg : Bool} (rom : Loaded sg s) (row : Row) (i : Nat)
    (bound : lowOff sg row i+1<sizeFor sg) :
    let a:=lowOff sg row i
    (((s.getByte (locationAt sg a)).toNat+256*(s.getByte (locationAt sg (a+1))).toNat) >>> (i*row.bits%8))%2^row.bits
      =lowAt sg row i := by
  dsimp only
  rw [byte rom _ (by omega),byte rom _ bound];rfl

theorem range_read {s : MachineState} {sg : Bool} (rom : Loaded sg s) (row : Row) (bin : Nat)
    (al : groupOff sg row bin%2=0) (bound : groupOff sg row bin+19<sizeFor sg) :
    let p:=groupOff sg row bin
    let a:=p+2+bin%16
    let h:=(s.getHalfword (locationAt sg p)).toNat
    (h+(s.getByte (locationAt sg a)).toNat,h+(s.getByte (locationAt sg (a+1))).toNat)=rangeAt sg row bin := by
  dsimp only
  rw [half rom _ al (by omega),byte rom _ (by omega),byte rom _ (by omega)];rfl

#print axioms low_read
#print axioms range_read
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine RomParams
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
def descriptor : Bool → Nat → Row
  | false,0 => ⟨0,0,6⟩
  | false,1 => ⟨186,2,5⟩
  | false,2 => ⟨337,4,5⟩
  | false,3 => ⟨488,6,5⟩
  | false,4 => ⟨639,8,5⟩
  | false,5 => ⟨790,10,8⟩
  | false,6 => ⟨1988,26,5⟩
  | false,7 => ⟨2139,28,5⟩
  | false,8 => ⟨2290,30,8⟩
  | false,9 => ⟨2531,32,8⟩
  | false,10 => ⟨2757,34,8⟩
  | false,11 => ⟨2998,36,7⟩
  | true,0 => ⟨3615,44,6⟩
  | true,1 => ⟨3801,46,5⟩
  | true,2 => ⟨3952,48,5⟩
  | true,3 => ⟨4103,50,5⟩
  | true,4 => ⟨4254,52,5⟩
  | true,5 => ⟨4405,54,8⟩
  | true,6 => ⟨5659,70,5⟩
  | true,7 => ⟨5810,72,5⟩
  | true,8 => ⟨5961,74,8⟩
  | true,9 => ⟨6202,76,8⟩
  | true,10 => ⟨6428,78,8⟩
  | true,11 => ⟨6669,80,7⟩
  | _,_ => ⟨0,0,0⟩

theorem literal_row (sg r : Bool) (j : Fin 12) : rowAt sg r j=descriptor r j := by
  have check : ∀ (sg r : Bool) (j : Fin 12), rowAt sg r j=descriptor r j := by decide +kernel
  exact check sg r j

theorem row_load {s : MachineState} {sg : Bool} (rom : Loaded sg s) (r : Bool) (j : Fin 12) :
    let a:=rowOff sg r j
    Row.mk (s.getHalfword (locationAt sg a)).toNat (s.getHalfword (locationAt sg (a+2))).toNat
       (s.getByte (locationAt sg (a+4))).toNat=descriptor r j := by
  dsimp only
  have cert : ∀ (op route : Bool) (row : Fin 12), rowOff op route row%2=0 ∧ rowOff op route row+6≤sizeFor op := by decide +kernel
  obtain ⟨aligned,bound⟩:=cert sg r j
  rw [half rom _ aligned (by omega),half rom _ (by omega) (by omega),byte rom _ (by omega)]
  exact literal_row sg r j

def lowCheck (sg r : Bool) (j : Fin 12) (start len : Nat) : Bool :=
  (List.range len).all fun d=>
    let row:=descriptor r j
    let i:=start+d
    decide (lowAt sg row i=endpoint r j i%2^row.bits)

theorem low_checked {sg r : Bool} {j : Fin 12} {start len : Nat}
    (checked : lowCheck sg r j start len=true) (i : Nat) (lo : start ≤ i) (hi : i < start+len) :
    lowAt sg (descriptor r j) i=endpoint r j i%2^(descriptor r j).bits := by
  have eq:=(List.all_eq_true.mp checked) (i-start) (List.mem_range.mpr (by omega))
  have shift : start+(i-start)=i := by omega
  simpa only [shift,decide_eq_true_eq] using eq
#print axioms row_load
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000
theorem low_first (sg : Bool) (i : Nat) (hi : i<246) :
    lowAt sg (descriptor false 0) i=endpoint false 0 i%2^(descriptor false 0).bits := by
  have check : ∀ (op : Bool),lowCheck op false 0 0 246=true := by decide +kernel
  exact low_checked (check sg) i (Nat.zero_le _) hi
#print axioms low_first
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end
