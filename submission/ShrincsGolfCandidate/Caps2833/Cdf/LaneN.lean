import ShrincsGolfCandidate.Caps2833.Cdf.Common
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit1R9B0
import ShrincsGolfCandidate.Caps2833.Forest.Decode

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

private theorem lowN0 : ∀sg : Bool,lowCheck sg true 1 0 192=true := by decide +kernel
private theorem lowN1 : ∀sg : Bool,lowCheck sg true 1 192 48=true := by decide +kernel

theorem laneN (sg : Bool) (i : Nat) (hi:i<240) : lowAt sg (descriptor true 1) i=endpoint true 1 i%2^(descriptor true 1).bits := by
  by_cases cut0 : i<192
  · exact low_checked (lowN0 sg) i (by omega) cut0
  exact low_checked (lowN1 sg) i (by omega) hi

private theorem rangeN0 : ∀sg : Bool,rangeCheck sg true 1 0 32=true := by decide +kernel

theorem directoryN (sg : Bool) (i : Nat) (hi:i<32) : checkRange sg true 1 (descriptor true 1) i=true := by
  exact range_checked (rangeN0 sg) i (by omega) hi

#print axioms laneN
#print axioms directoryN
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

private theorem lowO0 : ∀sg : Bool,lowCheck sg true 2 0 192=true := by decide +kernel
private theorem lowO1 : ∀sg : Bool,lowCheck sg true 2 192 48=true := by decide +kernel

theorem laneO (sg : Bool) (i : Nat) (hi:i<240) : lowAt sg (descriptor true 2) i=endpoint true 2 i%2^(descriptor true 2).bits := by
  by_cases cut0 : i<192
  · exact low_checked (lowO0 sg) i (by omega) cut0
  exact low_checked (lowO1 sg) i (by omega) hi

private theorem rangeO0 : ∀sg : Bool,rangeCheck sg true 2 0 32=true := by decide +kernel

theorem directoryO (sg : Bool) (i : Nat) (hi:i<32) : checkRange sg true 2 (descriptor true 2) i=true := by
  exact range_checked (rangeO0 sg) i (by omega) hi

#print axioms laneO
#print axioms directoryO
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

private theorem lowP0 : ∀sg : Bool,lowCheck sg true 3 0 192=true := by decide +kernel
private theorem lowP1 : ∀sg : Bool,lowCheck sg true 3 192 48=true := by decide +kernel

theorem laneP (sg : Bool) (i : Nat) (hi:i<240) : lowAt sg (descriptor true 3) i=endpoint true 3 i%2^(descriptor true 3).bits := by
  by_cases cut0 : i<192
  · exact low_checked (lowP0 sg) i (by omega) cut0
  exact low_checked (lowP1 sg) i (by omega) hi

private theorem rangeP0 : ∀sg : Bool,rangeCheck sg true 3 0 32=true := by decide +kernel

theorem directoryP (sg : Bool) (i : Nat) (hi:i<32) : checkRange sg true 3 (descriptor true 3) i=true := by
  exact range_checked (rangeP0 sg) i (by omega) hi

#print axioms laneP
#print axioms directoryP
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

private theorem lowQ0 : ∀sg : Bool,lowCheck sg true 4 0 192=true := by decide +kernel
private theorem lowQ1 : ∀sg : Bool,lowCheck sg true 4 192 48=true := by decide +kernel

theorem laneQ (sg : Bool) (i : Nat) (hi:i<240) : lowAt sg (descriptor true 4) i=endpoint true 4 i%2^(descriptor true 4).bits := by
  by_cases cut0 : i<192
  · exact low_checked (lowQ0 sg) i (by omega) cut0
  exact low_checked (lowQ1 sg) i (by omega) hi

private theorem rangeQ0 : ∀sg : Bool,rangeCheck sg true 4 0 32=true := by decide +kernel

theorem directoryQ (sg : Bool) (i : Nat) (hi:i<32) : checkRange sg true 4 (descriptor true 4) i=true := by
  exact range_checked (rangeQ0 sg) i (by omega) hi

#print axioms laneQ
#print axioms directoryQ
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

private theorem lowS0 : ∀sg : Bool,lowCheck sg true 6 0 192=true := by decide +kernel
private theorem lowS1 : ∀sg : Bool,lowCheck sg true 6 192 48=true := by decide +kernel

theorem laneS (sg : Bool) (i : Nat) (hi:i<240) : lowAt sg (descriptor true 6) i=endpoint true 6 i%2^(descriptor true 6).bits := by
  by_cases cut0 : i<192
  · exact low_checked (lowS0 sg) i (by omega) cut0
  exact low_checked (lowS1 sg) i (by omega) hi

private theorem rangeS0 : ∀sg : Bool,rangeCheck sg true 6 0 32=true := by decide +kernel

theorem directoryS (sg : Bool) (i : Nat) (hi:i<32) : checkRange sg true 6 (descriptor true 6) i=true := by
  exact range_checked (rangeS0 sg) i (by omega) hi

#print axioms laneS
#print axioms directoryS
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

private theorem lowT0 : ∀sg : Bool,lowCheck sg true 7 0 192=true := by decide +kernel
private theorem lowT1 : ∀sg : Bool,lowCheck sg true 7 192 48=true := by decide +kernel

theorem laneT (sg : Bool) (i : Nat) (hi:i<240) : lowAt sg (descriptor true 7) i=endpoint true 7 i%2^(descriptor true 7).bits := by
  by_cases cut0 : i<192
  · exact low_checked (lowT0 sg) i (by omega) cut0
  exact low_checked (lowT1 sg) i (by omega) hi

private theorem rangeT0 : ∀sg : Bool,rangeCheck sg true 7 0 32=true := by decide +kernel

theorem directoryT (sg : Bool) (i : Nat) (hi:i<32) : checkRange sg true 7 (descriptor true 7) i=true := by
  exact range_checked (rangeT0 sg) i (by omega) hi

#print axioms laneT
#print axioms directoryT
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

private theorem lowU0 : ∀sg : Bool,lowCheck sg true 8 0 192=true := by decide +kernel
private theorem lowU1 : ∀sg : Bool,lowCheck sg true 8 192 48=true := by decide +kernel

theorem laneU (sg : Bool) (i : Nat) (hi:i<240) : lowAt sg (descriptor true 8) i=endpoint true 8 i%2^(descriptor true 8).bits := by
  by_cases cut0 : i<192
  · exact low_checked (lowU0 sg) i (by omega) cut0
  exact low_checked (lowU1 sg) i (by omega) hi

private theorem rangeU0 : ∀sg : Bool,rangeCheck sg true 8 0 32=true := by decide +kernel

theorem directoryU (sg : Bool) (i : Nat) (hi:i<32) : checkRange sg true 8 (descriptor true 8) i=true := by
  exact range_checked (rangeU0 sg) i (by omega) hi

#print axioms laneU
#print axioms directoryU
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

private theorem lowV0 : ∀sg : Bool,lowCheck sg true 9 0 192=true := by decide +kernel
private theorem lowV1 : ∀sg : Bool,lowCheck sg true 9 192 33=true := by decide +kernel

theorem laneV (sg : Bool) (i : Nat) (hi:i<225) : lowAt sg (descriptor true 9) i=endpoint true 9 i%2^(descriptor true 9).bits := by
  by_cases cut0 : i<192
  · exact low_checked (lowV0 sg) i (by omega) cut0
  exact low_checked (lowV1 sg) i (by omega) hi

private theorem rangeV0 : ∀sg : Bool,rangeCheck sg true 9 0 32=true := by decide +kernel

theorem directoryV (sg : Bool) (i : Nat) (hi:i<32) : checkRange sg true 9 (descriptor true 9) i=true := by
  exact range_checked (rangeV0 sg) i (by omega) hi

#print axioms laneV
#print axioms directoryV
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

private theorem lowW0 : ∀sg : Bool,lowCheck sg true 10 0 192=true := by decide +kernel
private theorem lowW1 : ∀sg : Bool,lowCheck sg true 10 192 48=true := by decide +kernel

theorem laneW (sg : Bool) (i : Nat) (hi:i<240) : lowAt sg (descriptor true 10) i=endpoint true 10 i%2^(descriptor true 10).bits := by
  by_cases cut0 : i<192
  · exact low_checked (lowW0 sg) i (by omega) cut0
  exact low_checked (lowW1 sg) i (by omega) hi

private theorem rangeW0 : ∀sg : Bool,rangeCheck sg true 10 0 32=true := by decide +kernel

theorem directoryW (sg : Bool) (i : Nat) (hi:i<32) : checkRange sg true 10 (descriptor true 10) i=true := by
  exact range_checked (rangeW0 sg) i (by omega) hi

#print axioms laneW
#print axioms directoryW
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 650000
local notation "OEP" => F5Caps2833.Occupancy.endpoint

theorem residue_iff {q b x y : Nat} (ex : x/q=b) (lo : b*q≤y) (hi : y<(b+1)*q) :
  x%q≤y%q ↔ x≤y := by
  have ey:=Nat.div_eq_of_lt_le lo hi
  have hx:=Nat.mod_add_div x q
  have hy:=Nat.mod_add_div y q
  rw [ex] at hx
  rw [ey] at hy
  omega

theorem find_eq_select (sg : Bool) (row : Row) (cs : Array Nat) (k x : Nat) :
    ∀ fuel lo hi : Nat, (∀ (i : Nat), lo ≤ i → i < hi →  (k≤lowAt sg row i ↔ x≤OEP cs i))  → 
       find sg row k fuel lo hi=Rows.select cs x fuel lo hi
  | 0,_,_,_=>rfl
  | f+1,lo,hi,comparisons=>by
    by_cases run:lo<hi
    · have eq: (k≤lowAt sg row ((lo+hi)/2))=(x≤Rows.cell cs ((lo+hi)/2)%65536) :=
        propext (comparisons _ (by omega) (by omega))
      simp only [find,Rows.select,if_pos run,eq]
      split
      · exact find_eq_select sg row cs k x f lo _ (fun i l u=>comparisons i l (by omega))
      · exact find_eq_select sg row cs k x f _ hi (fun i l u=>comparisons i (by omega) u)
    · simp only [find,Rows.select,if_neg run]

/-- A monotonic table and two adjacent insertion points determine the bin, even when it is empty. -/
theorem restricted (sg : Bool) (row : Row) (cs : Array Nat) (n b q rank cut lo hi : Nat)
  (ord : F5Caps2833.Occupancy.ordered cs n) (size : n<2^12)
  (lower : b*q≤rank) (upper : rank<(b+1)*q) (quot : rank/q=b)
  (bounds : lo≤hi ∧ hi≤n) (beforeL : 0<lo → OEP cs (lo-1)<b*q) (fromL : lo<n → b*q≤OEP cs lo)
  (beforeH : 0<hi → OEP cs (hi-1)<(b+1)*q) (fromH : hi < n → (b+1)*q≤OEP cs hi)
  (inside : cut<n) (beforeC : ∀ (i : Nat), i < cut → OEP cs i<rank) (atC : rank≤OEP cs cut)
  (lows : ∀ (i : Nat), i < n → lowAt sg row i=OEP cs i%q) :
  find sg row (rank%q) 12 lo hi=cut := by
  have cl : lo≤cut := by
    by_contra! h
    have bound:=ord cut (lo-1) (by omega) (by omega)
    have edge:=beforeL (by omega)
    omega
  have cu : cut≤hi := by
    by_contra! h
    have bound:=beforeC hi h
    have edge:=fromH (by omega)
    omega
  rw [find_eq_select sg row cs (rank%q) rank 12 lo hi (fun i low high=>by
    rw [lows i (by omega)]
    apply residue_iff quot
    · exact (fromL (by omega)).trans (ord lo i low (by omega))
    · exact (ord i (hi-1) (by omega) (by omega)).trans_lt (beforeH (by omega)))]
  exact F5Caps2833.Occupancy.select_split cs rank cut 12 lo hi cl cu (by omega) (fun i _ h=>beforeC i h)
    (fun i ci ih=>atC.trans (ord cut i ci (by omega)))

#print axioms restricted
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
open F5Caps2833.Occupancy (Rank rowCells rowSize active active_bound active_iff sorted_row rankCount)
set_option autoImplicit false
set_option maxHeartbeats 850000

private theorem geometry (r : Bool) (j : Fin 12) :
  rankCount j.val=binRange r j*2^(descriptor r j).bits ∧ rowSize r j<2^12 := by
  have all : ∀ (r : Bool) (j : Fin 12),rankCount j.val=binRange r j*2^(descriptor r j).bits ∧ rowSize r j<2^12 := by decide +kernel
  exact all r j

/-- The signer and verifier have different literal arrays; both implement the semantic rank selection. -/
theorem select_of_checks (sg r : Bool) (j : Fin 12) (rk : Rank j)
  (lane : ∀ (i : Nat), i < rowSize r j→lowAt sg (descriptor r j) i=endpoint r j i%2^(descriptor r j).bits)
  (directory : ∀ (b : Nat), b < binRange r j→checkRange sg r j (descriptor r j) b=true) :
  wordIndex sg r j rk.val=Rows.select (rowCells r j) rk.val 12 0 (rowSize r j) := by
  let n:=rowSize r j
  let cs:=rowCells r j
  let row:=descriptor r j
  let q:=2^row.bits
  let b:=rk.val/q
  let dl:=rangeAt sg row b
  let cut:=active r j rk
  have geom:=geometry r j
  have qpos : 0<q := Nat.two_pow_pos _
  have in_bin : b < binRange r j := (Nat.div_lt_iff_lt_mul qpos).mpr (geom.1 ▸ rk.isLt)
  have range:=directory b in_bin
  change (decide (dl.1≤dl.2) && edge r j dl.1 (b*q) && edge r j dl.2 ((b+1)*q))=true at range
  simp only [edge,Bool.and_eq_true,decide_eq_true_eq] at range
  obtain ⟨⟨ordered,_,ll,lr⟩,hiBound,hl,hr⟩:=range
  have bound : cut<n:=active_bound r j rk
  have cert:= (active_iff r j rk ⟨cut,bound⟩).mp rfl
  have before (i : Nat) (lt : i < cut) : F5Caps2833.Occupancy.endpoint cs i<rk.val := by
    have first:=cert.1
    change F5Caps2833.Occupancy.lower cs cut≤rk.val at first
    rw [F5Caps2833.Occupancy.lower,if_neg (by omega : cut≠0)] at first
    have le:=sorted_row r j i (cut-1) (by omega) (by omega)
    exact le.trans_lt (Nat.lt_of_succ_le first)
  have atcut : rk.val≤F5Caps2833.Occupancy.endpoint cs cut := cert.2
  have low : b*q≤rk.val := Nat.div_mul_le_self _ _
  have high : rk.val<(b+1)*q := (Nat.div_lt_iff_lt_mul qpos).mp (Nat.lt_succ_self b)
  rw [wordIndex,literal_row]
  change find sg row (rk.val%q) 12 dl.1 dl.2=cut
  exact restricted sg row cs n b q rk.val cut dl.1 dl.2 (sorted_row r j) geom.2 low high rfl
    ⟨ordered,hiBound⟩ ll lr hl hr bound before atcut lane

#print axioms select_of_checks
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine RomParams
set_option autoImplicit false

theorem low_from_ram_of_lane {s : MachineState} {sg : Bool} (rom : Loaded sg s) (r : Bool) (j : Fin 12) (i : Nat)
 (inside : i<(Rows.cells r j.val).1)
 (lane : lowAt sg (descriptor r j) i=endpoint r j i%2^(descriptor r j).bits) :
 let row:=descriptor r j
 let a:=CdfRom.lowOff sg row i
 (((s.getByte (locationAt sg a)).toNat+256*(s.getByte (locationAt sg (a+1))).toNat) >>> (i*row.bits%8))%2^row.bits
    =endpoint r j i%2^row.bits :=
 (low_read rom _ i (low_bound sg r j i inside)).trans lane

theorem range_from_ram_of_directory {s : MachineState} {sg : Bool} (rom : Loaded sg s) (r : Bool) (j : Fin 12) (b : Nat)
 (inside : b < binRange r j)
 (directory : checkRange sg r j (descriptor r j) b=true) :
 let row:=descriptor r j
 let p:=groupOff sg row b
 let a:=p+2+b%16
 let u:=(s.getHalfword (locationAt sg p)).toNat
 let l:=u+(s.getByte (locationAt sg a)).toNat
 let h:=u+(s.getByte (locationAt sg (a+1))).toNat
 l≤h ∧ edge r j l (b*2^row.bits)=true ∧ edge r j h ((b+1)*2^row.bits)=true := by
  have range:=directory
  have eq:=range_read rom (descriptor r j) b (range_aligned sg _ b) (range_bound sg r j b inside)
  dsimp only at eq ⊢
  simp only [checkRange,Bool.and_eq_true,decide_eq_true_eq] at range
  exact ⟨(congrArg Prod.fst eq).trans_le (range.1.1.trans_eq (congrArg Prod.snd eq).symm),
    (congrArg (fun x=>edge r j x (b*2^(descriptor r j).bits)) (congrArg Prod.fst eq)).trans range.1.2,
    (congrArg (fun x=>edge r j x ((b+1)*2^(descriptor r j).bits)) (congrArg Prod.snd eq)).trans range.2⟩

#print axioms low_from_ram_of_lane
#print axioms range_from_ram_of_directory
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine RomParams
set_option autoImplicit false

def readRow (s : MachineState) (sg r : Bool) (j : Fin 12) : Row :=
  let a:=rowOff sg r j
  ⟨(s.getHalfword (locationAt sg a)).toNat,(s.getHalfword (locationAt sg (a+2))).toNat,
    (s.getByte (locationAt sg (a+4))).toNat⟩

def readSides (s : MachineState) (sg : Bool) (row : Row) (bin : Nat) : Nat×Nat :=
  let a:=groupOff sg row bin
  let base:=(s.getHalfword (locationAt sg a)).toNat
  let atOffset:=a+2+bin%16
  (base+(s.getByte (locationAt sg atOffset)).toNat, base+(s.getByte (locationAt sg (atOffset+1))).toNat)

def readLimb (s : MachineState) (sg : Bool) (row : Row) (i : Nat) : Nat :=
  let a:=lowOff sg row i
  (((s.getByte (locationAt sg a)).toNat+256*(s.getByte (locationAt sg (a+1))).toNat) >>> (i*row.bits%8))%2^row.bits

def findRam (read : Nat→Nat) (res : Nat) : Nat→Nat→Nat→Nat
  | 0,lo,_ => lo
  | k+1,lo,hi => if lo<hi then
    let mid:=(lo+hi)/2
    if res≤read mid then findRam read res k lo mid else findRam read res k (mid+1) hi
    else lo

def ramIndex (s : MachineState) (sg r : Bool) (j : Fin 12) (rank fuel : Nat) : Nat :=
  let row:=readRow s sg r j
  let t:=readSides s sg row (rank/2^row.bits)
  findRam (readLimb s sg row) (rank%2^row.bits) fuel t.1 t.2

private theorem bisect_eq (read : Nat→Nat) (sg : Bool) (row : Row) (res : Nat) :
    ∀ (k lo hi : Nat), (∀ (i : Nat), lo ≤ i → i < hi → read i=lowAt sg row i) →
      findRam read res k lo hi=find sg row res k lo hi
  | 0,_,_,_=>rfl
  | k+1,lo,hi,h=>by
    by_cases run:lo<hi
    · simp only [findRam,find,if_pos run,h ((lo+hi)/2) (by omega) (by omega)]
      split
      · exact bisect_eq read sg row res k _ _ (fun i a b=>h i a (by omega))
      · exact bisect_eq read sg row res k _ _ (fun i a b=>h i (by omega) b)
    · simp only [findRam,find,if_neg run]

theorem ram_index_of_bound {s : MachineState} {sg : Bool} (rom : Loaded sg s)
    (r : Bool) (j : Fin 12) (rank fuel : Nat) (bin : rank/2^(descriptor r j).bits<binRange r j)
    (bound : (rangeAt sg (descriptor r j) (rank/2^(descriptor r j).bits)).2≤(Rows.cells r j.val).1) :
  let row:=descriptor r j
  let t:=rangeAt sg row (rank/2^row.bits)
  ramIndex s sg r j rank fuel=find sg row (rank%2^row.bits) fuel t.1 t.2 := by
  let row:=descriptor r j
  let b:=rank/2^row.bits
  have rr : readRow s sg r j=row := row_load rom r j
  have dr : readSides s sg row b=rangeAt sg row b :=
    range_read rom row b (range_aligned sg row b) (range_bound sg r j b bin)
  change _=find sg row (rank%2^row.bits) fuel _ _
  rw [ramIndex,rr]
  change findRam (readLimb s sg row) (rank%2^row.bits) fuel (readSides s sg row b).1 (readSides s sg row b).2 = _
  rw [dr]
  exact bisect_eq _ sg row _ _ _ _ (fun i _ ih=>low_read rom row i (low_bound sg r j i (ih.trans_le bound)))

#print axioms ram_index_of_bound
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine RomParams
set_option autoImplicit false

theorem insideBin (r : Bool) (j : Fin 12) (rank : F5Caps2833.Occupancy.Rank j) :
  rank.val / 2^(descriptor r j).bits < binRange r j := by
  have geom : ∀ (r : Bool) (j : Fin 12),
    F5Caps2833.Occupancy.rankCount j.val=binRange r j*2^(descriptor r j).bits := by decide +kernel
  exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr ((geom r j) ▸ rank.isLt)

def rankOfDecoded (x : BitVec 256) (d : Decoded) (hit : decode x=some d) (j : Fin 12) :
    F5Caps2833.Occupancy.Rank j := by
  have inside:=(decoded_limits x d hit).2.2 j
  have size : 2^(rankBits j+1)=F5Caps2833.Occupancy.rankCount j.val := by fin_cases j <;> decide +kernel
  exact ⟨d.ranks j, size ▸ inside⟩

theorem find_five_of_index (sg r : Bool) (j : Fin 12) (rk : F5Caps2833.Occupancy.Rank j)
    (idx : wordIndex sg r j rk.val=Rows.select (Rows.cells r j.val).2 rk.val 12 0 (Rows.cells r j.val).1)
    (small : let row:=descriptor r j; let t:=rangeAt sg row (rk.val/2^row.bits); t.2-t.1≤27) :
  let row:=descriptor r j
  let sides:=rangeAt sg row (rk.val/2^row.bits)
  find sg row (rk.val%2^row.bits) 5 sides.1 sides.2 =
    Rows.select (Rows.cells r j.val).2 rk.val 12 0 (Rows.cells r j.val).1 := by
  rw [wordIndex,literal_row] at idx
  dsimp only at small
  exact (find_stable sg _ _ 5 7 _ _ (by omega)).symm.trans idx

theorem ram_five_of_index {s : MachineState} {sg : Bool} (rom : Loaded sg s)
    (r : Bool) (j : Fin 12) (rk : F5Caps2833.Occupancy.Rank j)
    (five : let row:=descriptor r j; let sides:=rangeAt sg row (rk.val/2^row.bits)
            find sg row (rk.val%2^row.bits) 5 sides.1 sides.2 =
            Rows.select (Rows.cells r j.val).2 rk.val 12 0 (Rows.cells r j.val).1)
    (directory : checkRange sg r j (descriptor r j) (rk.val/2^(descriptor r j).bits)=true) :
  ramIndex s sg r j rk.val 5 = Rows.select (Rows.cells r j.val).2 rk.val 12 0 (Rows.cells r j.val).1 := by
  simp only [checkRange,Bool.and_eq_true,edge,decide_eq_true_eq] at directory
  exact (ram_index_of_bound rom r j rk.val 5 (insideBin r j rk) directory.2.1).trans five

#print axioms find_five_of_index
#print axioms ram_five_of_index
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end
