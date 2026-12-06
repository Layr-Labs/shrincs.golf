import ShrincsGolfCandidate.Caps2833.Cdf.Common
import ShrincsGolfCandidate.Caps2833.Cdf.LaneN
import ShrincsGolfCandidate.Caps2833.Cdf.SegmentRB
import ShrincsGolfCandidate.Caps2833.Forest.Decode
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixPartXD

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 16384

def width (sg r : Bool) (j : Fin 12) (bin : Nat) :=
  let t:=rangeAt sg (descriptor r j) bin
  t.2-t.1

def widthCheck (sg r : Bool) (j : Fin 12) (start len : Nat) : Bool :=
 (List.range len).all fun d=>decide (width sg r j (start+d)≤27)

theorem width_checked {sg r : Bool} {j : Fin 12} {start len : Nat} (ok : widthCheck sg r j start len=true)
  (b : Nat) (lo : start≤b) (hi : b<start+len) : width sg r j b≤27 := by
  have hit := (List.all_eq_true.mp ok) (b-start) (List.mem_range.mpr (by omega))
  simpa only [show start+(b-start)=b by omega,decide_eq_true_eq] using hit
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem blockA0 : ∀sg : Bool,widthCheck sg false 0 0 32=true := by decide +kernel

theorem wA (sg : Bool) (b : Nat) (inside : b<32) : width sg false 0 b≤27 := by
  exact width_checked (sg:=sg) (r:=false) (j:=0) (start:=0) (len:=32) (blockA0 sg) b (by omega) inside
private theorem blockB0 : ∀sg : Bool,widthCheck sg false 1 0 32=true := by decide +kernel

theorem wB (sg : Bool) (b : Nat) (inside : b<32) : width sg false 1 b≤27 := by
  exact width_checked (sg:=sg) (r:=false) (j:=1) (start:=0) (len:=32) (blockB0 sg) b (by omega) inside
private theorem blockC0 : ∀sg : Bool,widthCheck sg false 2 0 32=true := by decide +kernel

theorem wC (sg : Bool) (b : Nat) (inside : b<32) : width sg false 2 b≤27 := by
  exact width_checked (sg:=sg) (r:=false) (j:=2) (start:=0) (len:=32) (blockC0 sg) b (by omega) inside
private theorem blockD0 : ∀sg : Bool,widthCheck sg false 3 0 32=true := by decide +kernel

theorem wD (sg : Bool) (b : Nat) (inside : b<32) : width sg false 3 b≤27 := by
  exact width_checked (sg:=sg) (r:=false) (j:=3) (start:=0) (len:=32) (blockD0 sg) b (by omega) inside
private theorem blockE0 : ∀sg : Bool,widthCheck sg false 4 0 32=true := by decide +kernel

theorem wE (sg : Bool) (b : Nat) (inside : b<32) : width sg false 4 b≤27 := by
  exact width_checked (sg:=sg) (r:=false) (j:=4) (start:=0) (len:=32) (blockE0 sg) b (by omega) inside
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem blockF0 : ∀sg : Bool,widthCheck sg false 5 0 64=true := by decide +kernel
private theorem blockF1 : ∀sg : Bool,widthCheck sg false 5 64 64=true := by decide +kernel
private theorem blockF2 : ∀sg : Bool,widthCheck sg false 5 128 64=true := by decide +kernel
private theorem blockF3 : ∀sg : Bool,widthCheck sg false 5 192 64=true := by decide +kernel

theorem wF (sg : Bool) (b : Nat) (inside : b<256) : width sg false 5 b≤27 := by
  by_cases c0 : b<64
  · exact width_checked (sg:=sg) (r:=false) (j:=5) (start:=0) (len:=64) (blockF0 sg) b (by omega) c0
  by_cases c1 : b<128
  · exact width_checked (sg:=sg) (r:=false) (j:=5) (start:=64) (len:=64) (blockF1 sg) b (by omega) c1
  by_cases c2 : b<192
  · exact width_checked (sg:=sg) (r:=false) (j:=5) (start:=128) (len:=64) (blockF2 sg) b (by omega) c2
  exact width_checked (sg:=sg) (r:=false) (j:=5) (start:=192) (len:=64) (blockF3 sg) b (by omega) inside
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem blockG0 : ∀sg : Bool,widthCheck sg false 6 0 32=true := by decide +kernel

theorem wG (sg : Bool) (b : Nat) (inside : b<32) : width sg false 6 b≤27 := by
  exact width_checked (sg:=sg) (r:=false) (j:=6) (start:=0) (len:=32) (blockG0 sg) b (by omega) inside
private theorem blockH0 : ∀sg : Bool,widthCheck sg false 7 0 32=true := by decide +kernel

theorem wH (sg : Bool) (b : Nat) (inside : b<32) : width sg false 7 b≤27 := by
  exact width_checked (sg:=sg) (r:=false) (j:=7) (start:=0) (len:=32) (blockH0 sg) b (by omega) inside
private theorem blockI0 : ∀sg : Bool,widthCheck sg false 8 0 32=true := by decide +kernel

theorem wI (sg : Bool) (b : Nat) (inside : b<32) : width sg false 8 b≤27 := by
  exact width_checked (sg:=sg) (r:=false) (j:=8) (start:=0) (len:=32) (blockI0 sg) b (by omega) inside
private theorem blockJ0 : ∀sg : Bool,widthCheck sg false 9 0 32=true := by decide +kernel

theorem wJ (sg : Bool) (b : Nat) (inside : b<32) : width sg false 9 b≤27 := by
  exact width_checked (sg:=sg) (r:=false) (j:=9) (start:=0) (len:=32) (blockJ0 sg) b (by omega) inside
private theorem blockK0 : ∀sg : Bool,widthCheck sg false 10 0 32=true := by decide +kernel

theorem wK (sg : Bool) (b : Nat) (inside : b<32) : width sg false 10 b≤27 := by
  exact width_checked (sg:=sg) (r:=false) (j:=10) (start:=0) (len:=32) (blockK0 sg) b (by omega) inside
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem blockL0 : ∀sg : Bool,widthCheck sg false 11 0 64=true := by decide +kernel
private theorem blockL1 : ∀sg : Bool,widthCheck sg false 11 64 64=true := by decide +kernel

theorem wL (sg : Bool) (b : Nat) (inside : b<128) : width sg false 11 b≤27 := by
  by_cases c0 : b<64
  · exact width_checked (sg:=sg) (r:=false) (j:=11) (start:=0) (len:=64) (blockL0 sg) b (by omega) c0
  exact width_checked (sg:=sg) (r:=false) (j:=11) (start:=64) (len:=64) (blockL1 sg) b (by omega) inside
private theorem blockM0 : ∀sg : Bool,widthCheck sg true 0 0 32=true := by decide +kernel

theorem wM (sg : Bool) (b : Nat) (inside : b<32) : width sg true 0 b≤27 := by
  exact width_checked (sg:=sg) (r:=true) (j:=0) (start:=0) (len:=32) (blockM0 sg) b (by omega) inside
private theorem blockN0 : ∀sg : Bool,widthCheck sg true 1 0 32=true := by decide +kernel

theorem wN (sg : Bool) (b : Nat) (inside : b<32) : width sg true 1 b≤27 := by
  exact width_checked (sg:=sg) (r:=true) (j:=1) (start:=0) (len:=32) (blockN0 sg) b (by omega) inside
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem blockO0 : ∀sg : Bool,widthCheck sg true 2 0 32=true := by decide +kernel

theorem wO (sg : Bool) (b : Nat) (inside : b<32) : width sg true 2 b≤27 := by
  exact width_checked (sg:=sg) (r:=true) (j:=2) (start:=0) (len:=32) (blockO0 sg) b (by omega) inside
private theorem blockP0 : ∀sg : Bool,widthCheck sg true 3 0 32=true := by decide +kernel

theorem wP (sg : Bool) (b : Nat) (inside : b<32) : width sg true 3 b≤27 := by
  exact width_checked (sg:=sg) (r:=true) (j:=3) (start:=0) (len:=32) (blockP0 sg) b (by omega) inside
private theorem blockQ0 : ∀sg : Bool,widthCheck sg true 4 0 32=true := by decide +kernel

theorem wQ (sg : Bool) (b : Nat) (inside : b<32) : width sg true 4 b≤27 := by
  exact width_checked (sg:=sg) (r:=true) (j:=4) (start:=0) (len:=32) (blockQ0 sg) b (by omega) inside
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem blockR0 : ∀sg : Bool,widthCheck sg true 5 0 64=true := by decide +kernel
private theorem blockR1 : ∀sg : Bool,widthCheck sg true 5 64 64=true := by decide +kernel
private theorem blockR2 : ∀sg : Bool,widthCheck sg true 5 128 64=true := by decide +kernel
private theorem blockR3 : ∀sg : Bool,widthCheck sg true 5 192 64=true := by decide +kernel

theorem wR (sg : Bool) (b : Nat) (inside : b<256) : width sg true 5 b≤27 := by
  by_cases c0 : b<64
  · exact width_checked (sg:=sg) (r:=true) (j:=5) (start:=0) (len:=64) (blockR0 sg) b (by omega) c0
  by_cases c1 : b<128
  · exact width_checked (sg:=sg) (r:=true) (j:=5) (start:=64) (len:=64) (blockR1 sg) b (by omega) c1
  by_cases c2 : b<192
  · exact width_checked (sg:=sg) (r:=true) (j:=5) (start:=128) (len:=64) (blockR2 sg) b (by omega) c2
  exact width_checked (sg:=sg) (r:=true) (j:=5) (start:=192) (len:=64) (blockR3 sg) b (by omega) inside
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem blockS0 : ∀sg : Bool,widthCheck sg true 6 0 32=true := by decide +kernel

theorem wS (sg : Bool) (b : Nat) (inside : b<32) : width sg true 6 b≤27 := by
  exact width_checked (sg:=sg) (r:=true) (j:=6) (start:=0) (len:=32) (blockS0 sg) b (by omega) inside
private theorem blockT0 : ∀sg : Bool,widthCheck sg true 7 0 32=true := by decide +kernel

theorem wT (sg : Bool) (b : Nat) (inside : b<32) : width sg true 7 b≤27 := by
  exact width_checked (sg:=sg) (r:=true) (j:=7) (start:=0) (len:=32) (blockT0 sg) b (by omega) inside
private theorem blockU0 : ∀sg : Bool,widthCheck sg true 8 0 32=true := by decide +kernel

theorem wU (sg : Bool) (b : Nat) (inside : b<32) : width sg true 8 b≤27 := by
  exact width_checked (sg:=sg) (r:=true) (j:=8) (start:=0) (len:=32) (blockU0 sg) b (by omega) inside
private theorem blockV0 : ∀sg : Bool,widthCheck sg true 9 0 32=true := by decide +kernel

theorem wV (sg : Bool) (b : Nat) (inside : b<32) : width sg true 9 b≤27 := by
  exact width_checked (sg:=sg) (r:=true) (j:=9) (start:=0) (len:=32) (blockV0 sg) b (by omega) inside
private theorem blockW0 : ∀sg : Bool,widthCheck sg true 10 0 32=true := by decide +kernel

theorem wW (sg : Bool) (b : Nat) (inside : b<32) : width sg true 10 b≤27 := by
  exact width_checked (sg:=sg) (r:=true) (j:=10) (start:=0) (len:=32) (blockW0 sg) b (by omega) inside
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem blockX0 : ∀sg : Bool,widthCheck sg true 11 0 64=true := by decide +kernel
private theorem blockX1 : ∀sg : Bool,widthCheck sg true 11 64 64=true := by decide +kernel

theorem wX (sg : Bool) (b : Nat) (inside : b<128) : width sg true 11 b≤27 := by
  by_cases c0 : b<64
  · exact width_checked (sg:=sg) (r:=true) (j:=11) (start:=0) (len:=64) (blockX0 sg) b (by omega) c0
  exact width_checked (sg:=sg) (r:=true) (j:=11) (start:=64) (len:=64) (blockX1 sg) b (by omega) inside
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
theorem width_le (sg r : Bool) (j : Fin 12) (b : Nat) (inside : b<binRange r j) :
  width sg r j b≤27 := by
  cases r <;> fin_cases j
  · exact wA sg b inside
  · exact wB sg b inside
  · exact wC sg b inside
  · exact wD sg b inside
  · exact wE sg b inside
  · exact wF sg b inside
  · exact wG sg b inside
  · exact wH sg b inside
  · exact wI sg b inside
  · exact wJ sg b inside
  · exact wK sg b inside
  · exact wL sg b inside
  · exact wM sg b inside
  · exact wN sg b inside
  · exact wO sg b inside
  · exact wP sg b inside
  · exact wQ sg b inside
  · exact wR sg b inside
  · exact wS sg b inside
  · exact wT sg b inside
  · exact wU sg b inside
  · exact wV sg b inside
  · exact wW sg b inside
  · exact wX sg b inside

theorem width_attained (sg : Bool) : width sg false 0 23=27 ∧ width sg false 0 26=27 := by
  cases sg <;> decide +kernel

def probes (test : Nat→Bool) : Nat → Nat → Nat → Nat
  | 0,_,_=>0
  | fuel+1,lo,hi=>if lo<hi then
    let mid:=(lo+hi)/2
    1+if test mid then probes test fuel lo mid else probes test fuel (mid+1) hi
    else 0

theorem probes_le (test : Nat→Bool) : ∀ k fuel lo hi : Nat, hi-lo<2^k → probes test fuel lo hi≤k
 | 0,fuel,lo,hi,span=>by
   have done_ : ¬lo<hi := by simp only [pow_zero] at span;omega
   cases fuel <;> simp only [probes,if_neg done_,le_refl]
 | k+1,0,lo,hi,_=>Nat.zero_le _
 | k+1,fuel+1,lo,hi,span=>by
   by_cases live:lo<hi
   · rw [pow_succ] at span
     simp only [probes,if_pos live]
     split
     · have bound:=probes_le test k fuel lo ((lo+hi)/2) (by omega);omega
     · have bound:=probes_le test k fuel ((lo+hi)/2+1) hi (by omega);omega
   · simp only [probes,if_neg live,Nat.zero_le]

theorem five_probes (sg r : Bool) (j : Fin 12) (b : Nat) (inside : b<binRange r j) (test : Nat→Bool) (fuel : Nat) :
  let t:=rangeAt sg (descriptor r j) b
  probes test fuel t.1 t.2≤5 := by
  apply probes_le
  have bound:=width_le sg r j b inside
  change (rangeAt sg (descriptor r j) b).2-(rangeAt sg (descriptor r j) b).1≤27 at bound
  omega

#print axioms width_le
#print axioms width_attained
#print axioms five_probes
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
open ShrincsGolf
set_option autoImplicit false

theorem decoded_five_probes (sg : Bool) (x : BitVec 256) (d : Decoded) (hit : decode x=some d)
    (j : Fin 12) (test : Nat→Bool) (fuel : Nat) :
  let row:=descriptor d.route j
  let sides:=rangeAt sg row ((d.ranks j)/2^row.bits)
  probes test fuel sides.1 sides.2≤5 :=
  five_probes sg _ _ _ (insideBin d.route j (rankOfDecoded x d hit j)) test fuel

#print axioms decoded_five_probes
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine RomParams
set_option autoImplicit false

theorem wordIndex_eq (sg r : Bool) (j : Fin 12) (rk : F5Caps2833.Occupancy.Rank j) :
 wordIndex sg r j rk.val=Rows.select (Rows.cells r j.val).2 rk.val 12 0 (Rows.cells r j.val).1 :=
 select_of_checks sg r j rk (laneAll sg r j) (directoryAll sg r j)

theorem low_from_ram {s : MachineState} {sg : Bool} (rom : Loaded sg s) (r : Bool) (j : Fin 12) (i : Nat)
 (inside : i<(Rows.cells r j.val).1) :
 let row:=descriptor r j
 let a:=CdfRom.lowOff sg row i
 (((s.getByte (locationAt sg a)).toNat+256*(s.getByte (locationAt sg (a+1))).toNat) >>> (i*row.bits%8))%2^row.bits
    =endpoint r j i%2^row.bits :=
 low_from_ram_of_lane rom r j i inside (laneAll sg r j i inside)

theorem range_from_ram {s : MachineState} {sg : Bool} (rom : Loaded sg s) (r : Bool) (j : Fin 12) (b : Nat)
 (inside : b < binRange r j) :
 let row:=descriptor r j
 let p:=groupOff sg row b
 let a:=p+2+b%16
 let u:=(s.getHalfword (locationAt sg p)).toNat
 let l:=u+(s.getByte (locationAt sg a)).toNat
 let h:=u+(s.getByte (locationAt sg (a+1))).toNat
 l≤h ∧ edge r j l (b*2^row.bits)=true ∧ edge r j h ((b+1)*2^row.bits)=true :=
 range_from_ram_of_directory rom r j b inside (directoryAll sg r j b inside)

theorem decoded_word_index (sg : Bool) (x : BitVec 256) (d : Decoded) (hit : decode x=some d) (j : Fin 12) :
  wordIndex sg d.route j (d.ranks j)=Rows.select (Rows.cells d.route j.val).2 (d.ranks j) 12 0 (Rows.cells d.route j.val).1 :=
  wordIndex_eq sg d.route j (rankOfDecoded x d hit j)


theorem find_five_eq (sg r : Bool) (j : Fin 12) (rk : F5Caps2833.Occupancy.Rank j) :
  let row:=descriptor r j
  let sides:=rangeAt sg row (rk.val/2^row.bits)
  find sg row (rk.val%2^row.bits) 5 sides.1 sides.2 =
    Rows.select (Rows.cells r j.val).2 rk.val 12 0 (Rows.cells r j.val).1 :=
  find_five_of_index sg r j rk (wordIndex_eq sg r j rk) (width_le sg r j _ (insideBin r j rk))

theorem ram_index_eq {s : MachineState} {sg : Bool} (rom : Loaded sg s)
    (r : Bool) (j : Fin 12) (rk : F5Caps2833.Occupancy.Rank j) :
  ramIndex s sg r j rk.val 5 = Rows.select (Rows.cells r j.val).2 rk.val 12 0 (Rows.cells r j.val).1 :=
  ram_five_of_index rom r j rk (find_five_eq sg r j rk) (directoryAll sg r j _ (insideBin r j rk))

theorem decoded_from_ram {s : MachineState} {sg : Bool} (rom : Loaded sg s)
    (x : BitVec 256) (d : Decoded) (hit : decode x=some d) (j : Fin 12) :
  ramIndex s sg d.route j (d.ranks j) 5 =
    Rows.select (Rows.cells d.route j.val).2 (d.ranks j) 12 0 (Rows.cells d.route j.val).1 :=
  ram_index_eq rom d.route j (rankOfDecoded x d hit j)

#print axioms decoded_from_ram
#print axioms ram_index_eq
#print axioms find_five_eq
#print axioms decoded_five_probes
#print axioms decoded_word_index
#print axioms wordIndex_eq
#print axioms low_from_ram
#print axioms range_from_ram
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine RomParams
set_option autoImplicit false

theorem indexed_digit_from_ram {s : MachineState} {sg : Bool} (rom : Loaded sg s)
     (r : Bool) (j : Fin 12) (i k : Nat) (h : i<(Rows.cells r j.val).1) :
   (wordRam s sg r j i >>> (5*k))%32=((Rows.cell (Rows.cells r j.val).2 i / 65536) >>> (5*k))%32 :=
  digit_of_word rom r j i k (packed_eq r j i h)

theorem decoded_digit_from_ram {s : MachineState} {sg : Bool} (rom : Loaded sg s)
    (x : BitVec 256) (d : Decoded) (hit : decode x=some d) (j : Fin 12) (k : Nat) :
  (wordRam s sg d.route j (CdfRom.ramIndex s sg d.route j (d.ranks j) 5) >>> (5*k))%32=
     Rows.digit d.route j.val (d.ranks j) k :=
  digit_of_selection rom x d hit j _ k (CdfRom.decoded_from_ram rom x d hit j) (packed_eq d.route j)

theorem ram_matches_decoded {s : MachineState} {sg : Bool} (rom : Loaded sg s)
    (x : BitVec 256) (d : Decoded) (hit : decode x=some d) (j : Fin 12) (k : Nat) :
  (wordRam s sg d.route j (CdfRom.ramIndex s sg d.route j (d.ranks j) 5) >>> (5*k))%32=d.digits j k :=
  (decoded_digit_from_ram rom x d hit j k).trans (specification_digit x d hit j k)

theorem emitted_matches_decoded {s : MachineState} {sg : Bool} (rom : Loaded sg s)
    (x : BitVec 256) (d : Decoded) (hit : decode x=some d) (j : Fin 12) (k : Nat) :
    emittedRam s sg d.route j (CdfRom.ramIndex s sg d.route j (d.ranks j) 5) k=d.digits j k :=
  (emitted_loaded rom _ _ _ _).trans (ram_matches_decoded rom x d hit j k)

theorem emitted_lt32 {s : MachineState} {sg : Bool} (rom : Loaded sg s)
    (r : Bool) (j : Fin 12) (i k : Nat) : emittedRam s sg r j i k<32 := by
  rw [emitted_loaded rom]
  exact Nat.mod_lt _ (by decide)

theorem stored_byte_matches_decoded {s : MachineState} {sg : Bool} (rom : Loaded sg s)
    (x : BitVec 256) (d : Decoded) (hit : decode x=some d) (j : Fin 12) (k : Nat) :
    (BitVec.ofNat 8 (emittedRam s sg d.route j (CdfRom.ramIndex s sg d.route j (d.ranks j) 5) k)).toNat =
    d.digits j k := by
  have fit:=emitted_lt32 rom d.route j (CdfRom.ramIndex s sg d.route j (d.ranks j) 5) k
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact emitted_matches_decoded rom x d hit j k

#print axioms stored_byte_matches_decoded
#print axioms emitted_matches_decoded
#print axioms ram_matches_decoded
#print axioms indexed_digit_from_ram
#print axioms decoded_digit_from_ram
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
end
