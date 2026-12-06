import ShrincsGolfCandidate.Caps2833.Forest.RomParams

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine RomParams
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

private def limbs : Array Nat := #[0x36003e00440048004a004a00480044003e0036002d0024001c0015000f000a000600030001, 0x20003000400050006000700080009000a000a000900080007000600050004000300020001, 0x10001000100010001000100010001000100010001, 0x1, 0x0, 0x6000a000f00140019001e00230026002700260023001e00190014000f000a000600030001, 0x1000200030004000500050005000500050004000300020001, 0x10001000100010001, 0x1, 0x0, 0x9900bd00de00f9010b0111010b00f900de00bd009900750054003800230014000a00040001, 0x6000a000f0015001c00220027002a002b002a00270022001c0015000f000a000600030001, 0x100020003000400050006000700070007000600050004000300020001, 0x100010001000100010001000100010001, 0x1, 0x6000a000f00140019001e00230026002700260023001e00190014000f000a000600030001, 0x1000200030004000500050005000500050004000300020001, 0x10001000100010001, 0x1, 0x0, 0x6000610060005d00590054004e0047003f0036002d0024001c0015000f000a000600030001, 0x9000a000b000b000b000b000b000b000b000a000900080007000600050004000300020001, 0x10001000100010001000100010001000100010001000100010001000100010001, 0x1, 0x0, 0xc300e801080120012d012d0120010800e800c3009c00760054003800230014000a00040001, 0xa000f0015001c00230029002d002f002f002d00290023001c0015000f000a000600030001, 0x100020003000400050006000700070007000600050004000300020001, 0x100010001000100010001000100010001, 0x1]
def suffix (shape col weight : Nat) : Nat := (limbs[5*shape+col]!.shiftRight (16*weight))%65536
def off (sg : Bool) (shape col weight : Nat) :=
  offsetOf sg 16776066 16776072+2*(95*shape+19*col+weight)

theorem aligned (sg : Bool) (shape col weight : Nat) : off sg shape col weight%2=0 := by
  have b : offsetOf sg 16776066 16776072%2=0 := by cases sg <;> decide
  unfold off
  omega

theorem in_image (sg : Bool) {shape col weight : Nat} (hs : shape<6) (hc : col<5) (hw : weight<19) :
  off sg shape col weight+2≤sizeFor sg := by
  have h : offsetOf sg 16776066 16776072+1140≤sizeFor sg := by cases sg <;> decide +kernel
  unfold off
  omega

def checkShape (sg : Bool) (shape : Nat) : Bool :=
  (List.range 95).all fun i=>decide (raw sg (off sg shape (i/19) (i%19)) 16=suffix shape (i/19) (i%19))

theorem of_check (sg : Bool) (shape : Nat) (ok : checkShape sg shape=true) (col weight : Nat)
    (hc : col<5) (hw : weight<19) :
  raw sg (off sg shape col weight) 16=suffix shape col weight := by
  have div : (19*col+weight)/19=col := by omega
  have rem : (19*col+weight)%19=weight := by omega
  have e:=(List.all_eq_true.mp ok) (19*col+weight) (List.mem_range.mpr (by omega))
  simpa only [div,rem,decide_eq_true_eq] using e

end ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
open RomParams
set_option autoImplicit false

/-- Return the first digit selected by the C loop and its residual lexical index. -/
def take (lookup : Nat→Nat) (weight : Nat) : Nat→Nat→Nat→Nat×Nat
 | 0,d,index=>(d,index)
 | fuel+1,d,index=>
   let bucket:=lookup (weight-d)
   if index<bucket then (d,index) else take lookup weight fuel (d+1) (index-bucket)

/-- Each digit is one 5-bit little-endian field in the canonical forest words. -/
def wordWith (lookup : Nat→Nat→Nat) : List Nat→Nat→Nat→Nat→Nat
 | [],_,_,_=>0
 | cap::rest,col,weight,index=>
   let p:=take (lookup col) weight (min cap weight) 0 index
   p.1 + 32*wordWith lookup rest (col+1) (weight-p.1) p.2

def packed (r : Bool) (row index : Nat) : Nat :=
  wordWith (suffix (shape r row)) (rowCaps r row) 0 (rowWeight row) index

def rawWord (r : Bool) (row index : Nat) := Rows.cell (Rows.cells r row).2 index/65536

def checkWords (r : Bool) (row start len : Nat) : Bool :=
  (List.range len).all fun off=>decide (packed r row (start+off)=rawWord r row (start+off))

theorem word_checked {r : Bool} {row start len : Nat} (ok : checkWords r row start len=true)
    (i : Nat) (lo : start ≤ i) (hi : i<start+len) : packed r row i=rawWord r row i := by
  have h:=(List.all_eq_true.mp ok) (i-start) (List.mem_range.mpr (by omega))
  simpa only [show start+(i-start)=i by omega,decide_eq_true_eq] using h
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
set_option maxHeartbeats 8500000
set_option maxRecDepth 16384
private theorem block0 : checkWords false 0 0 96=true := by decide +kernel
private theorem block1 : checkWords false 0 96 96=true := by decide +kernel
private theorem block2 : checkWords false 0 192 54=true := by decide +kernel

theorem wordsA (i : Nat) (bound : i<246) : packed false 0 i=rawWord false 0 i := by
  by_cases cut0:i<96
  · exact word_checked block0 i (by omega) cut0
  by_cases cut1:i<192
  · exact word_checked block1 i (by omega) cut1
  exact word_checked block2 i (by omega) bound
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
end
