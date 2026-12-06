import ShrincsGolfCandidate.Caps2833.Forest.CdfRom

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

def rankRange (j : Fin 12) := 2^(1+rankBits j.val)
def binRange (r : Bool) (j : Fin 12) := rankRange j / 2^(descriptor r j).bits

def rangeCheck (sg r : Bool) (j : Fin 12) (start len : Nat) : Bool :=
  (List.range len).all fun d=>checkRange sg r j (descriptor r j) (start+d)

theorem range_checked {sg r : Bool} {j : Fin 12} {start len : Nat}
    (ok : rangeCheck sg r j start len=true) (b : Nat) (lo : start≤b) (hi : b<start+len) :
  checkRange sg r j (descriptor r j) b=true := by
  have hit := (List.all_eq_true.mp ok) (b-start) (List.mem_range.mpr (by omega))
  simpa only [show start+(b-start)=b by omega] using hit
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
open WotsRank.Machine RomParams
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem layout_bounds (sg r : Bool) (j : Fin 12) :
  CdfRom.lowOff sg (descriptor r j) ((Rows.cells r j.val).1-1)+1<sizeFor sg ∧
  groupOff sg (descriptor r j) (binRange r j-1)+19<sizeFor sg := by
  have all : ∀ (sg r : Bool) (j : Fin 12),
    CdfRom.lowOff sg (descriptor r j) ((Rows.cells r j.val).1-1)+1<sizeFor sg ∧
    groupOff sg (descriptor r j) (binRange r j-1)+19<sizeFor sg := by decide +kernel
  exact all sg r j

theorem low_bound (sg r : Bool) (j : Fin 12) (i : Nat) (inside : i<(Rows.cells r j.val).1) :
 CdfRom.lowOff sg (descriptor r j) i+1<sizeFor sg := by
  have lim:=(layout_bounds sg r j).1
  have le : i≤(Rows.cells r j.val).1-1 :=by omega
  have slope:= Nat.div_le_div_right (c:=8) (Nat.mul_le_mul_right (descriptor r j).bits le)
  unfold CdfRom.lowOff at *
  omega

theorem range_bound (sg r : Bool) (j : Fin 12) (b : Nat) (inside : b<binRange r j) :
 groupOff sg (descriptor r j) b+19<sizeFor sg := by
  have lim:=(layout_bounds sg r j).2
  have le : b≤binRange r j-1:=by omega
  have slope:= Nat.div_le_div_right (c:=16) le
  unfold groupOff at *
  omega

theorem range_aligned (sg : Bool) (row : Row) (b : Nat) : groupOff sg row b%2=0 := by
  have al : offsetOf sg 0xffd82c 0xffd832%2=0 := by cases sg <;> decide +kernel
  unfold groupOff
  omega

#print axioms low_bound
#print axioms range_bound
#print axioms range_aligned
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false

theorem find_stable (sg : Bool) (row : Row) (res : Nat) :
    ∀ (k extra lo hi : Nat), hi-lo<2^k →
      find sg row res (k+extra) lo hi=find sg row res k lo hi
  | 0,extra,lo,hi,span=>by
    have done_ : ¬lo<hi := by simp only [pow_zero] at span;omega
    cases extra <;> simp only [Nat.zero_add,find,if_neg done_]
  | k+1,extra,lo,hi,span=>by
    rw [Nat.succ_add]
    by_cases run:lo<hi
    · simp only [find,if_pos run]
      rw [pow_succ] at span
      split
      · exact find_stable sg row res k extra lo ((lo+hi)/2) (by omega)
      · exact find_stable sg row res k extra ((lo+hi)/2+1) hi (by omega)
    · simp only [find,if_neg run]

#print axioms find_stable
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

theorem laneA (sg : Bool) (i : Nat) (hi:i<246) : lowAt sg (descriptor false 0) i=endpoint false 0 i%2^(descriptor false 0).bits := low_first sg i hi

private theorem rangeA0 : ∀sg : Bool,rangeCheck sg false 0 0 32=true := by decide +kernel

theorem directoryA (sg : Bool) (i : Nat) (hi:i<32) : checkRange sg false 0 (descriptor false 0) i=true := by
  exact range_checked (rangeA0 sg) i (by omega) hi

#print axioms laneA
#print axioms directoryA
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

private theorem lowB0 : ∀sg : Bool,lowCheck sg false 1 0 192=true := by decide +kernel
private theorem lowB1 : ∀sg : Bool,lowCheck sg false 1 192 48=true := by decide +kernel

theorem laneB (sg : Bool) (i : Nat) (hi:i<240) : lowAt sg (descriptor false 1) i=endpoint false 1 i%2^(descriptor false 1).bits := by
  by_cases cut0 : i<192
  · exact low_checked (lowB0 sg) i (by omega) cut0
  exact low_checked (lowB1 sg) i (by omega) hi

private theorem rangeB0 : ∀sg : Bool,rangeCheck sg false 1 0 32=true := by decide +kernel

theorem directoryB (sg : Bool) (i : Nat) (hi:i<32) : checkRange sg false 1 (descriptor false 1) i=true := by
  exact range_checked (rangeB0 sg) i (by omega) hi

#print axioms laneB
#print axioms directoryB
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

private theorem lowC0 : ∀sg : Bool,lowCheck sg false 2 0 192=true := by decide +kernel
private theorem lowC1 : ∀sg : Bool,lowCheck sg false 2 192 48=true := by decide +kernel

theorem laneC (sg : Bool) (i : Nat) (hi:i<240) : lowAt sg (descriptor false 2) i=endpoint false 2 i%2^(descriptor false 2).bits := by
  by_cases cut0 : i<192
  · exact low_checked (lowC0 sg) i (by omega) cut0
  exact low_checked (lowC1 sg) i (by omega) hi

private theorem rangeC0 : ∀sg : Bool,rangeCheck sg false 2 0 32=true := by decide +kernel

theorem directoryC (sg : Bool) (i : Nat) (hi:i<32) : checkRange sg false 2 (descriptor false 2) i=true := by
  exact range_checked (rangeC0 sg) i (by omega) hi

#print axioms laneC
#print axioms directoryC
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

private theorem lowD0 : ∀sg : Bool,lowCheck sg false 3 0 192=true := by decide +kernel
private theorem lowD1 : ∀sg : Bool,lowCheck sg false 3 192 48=true := by decide +kernel

theorem laneD (sg : Bool) (i : Nat) (hi:i<240) : lowAt sg (descriptor false 3) i=endpoint false 3 i%2^(descriptor false 3).bits := by
  by_cases cut0 : i<192
  · exact low_checked (lowD0 sg) i (by omega) cut0
  exact low_checked (lowD1 sg) i (by omega) hi

private theorem rangeD0 : ∀sg : Bool,rangeCheck sg false 3 0 32=true := by decide +kernel

theorem directoryD (sg : Bool) (i : Nat) (hi:i<32) : checkRange sg false 3 (descriptor false 3) i=true := by
  exact range_checked (rangeD0 sg) i (by omega) hi

#print axioms laneD
#print axioms directoryD
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

private theorem lowE0 : ∀sg : Bool,lowCheck sg false 4 0 192=true := by decide +kernel
private theorem lowE1 : ∀sg : Bool,lowCheck sg false 4 192 48=true := by decide +kernel

theorem laneE (sg : Bool) (i : Nat) (hi:i<240) : lowAt sg (descriptor false 4) i=endpoint false 4 i%2^(descriptor false 4).bits := by
  by_cases cut0 : i<192
  · exact low_checked (lowE0 sg) i (by omega) cut0
  exact low_checked (lowE1 sg) i (by omega) hi

private theorem rangeE0 : ∀sg : Bool,rangeCheck sg false 4 0 32=true := by decide +kernel

theorem directoryE (sg : Bool) (i : Nat) (hi:i<32) : checkRange sg false 4 (descriptor false 4) i=true := by
  exact range_checked (rangeE0 sg) i (by omega) hi

#print axioms laneE
#print axioms directoryE
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

private theorem lowG0 : ∀sg : Bool,lowCheck sg false 6 0 192=true := by decide +kernel
private theorem lowG1 : ∀sg : Bool,lowCheck sg false 6 192 48=true := by decide +kernel

theorem laneG (sg : Bool) (i : Nat) (hi:i<240) : lowAt sg (descriptor false 6) i=endpoint false 6 i%2^(descriptor false 6).bits := by
  by_cases cut0 : i<192
  · exact low_checked (lowG0 sg) i (by omega) cut0
  exact low_checked (lowG1 sg) i (by omega) hi

private theorem rangeG0 : ∀sg : Bool,rangeCheck sg false 6 0 32=true := by decide +kernel

theorem directoryG (sg : Bool) (i : Nat) (hi:i<32) : checkRange sg false 6 (descriptor false 6) i=true := by
  exact range_checked (rangeG0 sg) i (by omega) hi

#print axioms laneG
#print axioms directoryG
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

private theorem lowH0 : ∀sg : Bool,lowCheck sg false 7 0 192=true := by decide +kernel
private theorem lowH1 : ∀sg : Bool,lowCheck sg false 7 192 48=true := by decide +kernel

theorem laneH (sg : Bool) (i : Nat) (hi:i<240) : lowAt sg (descriptor false 7) i=endpoint false 7 i%2^(descriptor false 7).bits := by
  by_cases cut0 : i<192
  · exact low_checked (lowH0 sg) i (by omega) cut0
  exact low_checked (lowH1 sg) i (by omega) hi

private theorem rangeH0 : ∀sg : Bool,rangeCheck sg false 7 0 32=true := by decide +kernel

theorem directoryH (sg : Bool) (i : Nat) (hi:i<32) : checkRange sg false 7 (descriptor false 7) i=true := by
  exact range_checked (rangeH0 sg) i (by omega) hi

#print axioms laneH
#print axioms directoryH
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

private theorem lowI0 : ∀sg : Bool,lowCheck sg false 8 0 192=true := by decide +kernel
private theorem lowI1 : ∀sg : Bool,lowCheck sg false 8 192 48=true := by decide +kernel

theorem laneI (sg : Bool) (i : Nat) (hi:i<240) : lowAt sg (descriptor false 8) i=endpoint false 8 i%2^(descriptor false 8).bits := by
  by_cases cut0 : i<192
  · exact low_checked (lowI0 sg) i (by omega) cut0
  exact low_checked (lowI1 sg) i (by omega) hi

private theorem rangeI0 : ∀sg : Bool,rangeCheck sg false 8 0 32=true := by decide +kernel

theorem directoryI (sg : Bool) (i : Nat) (hi:i<32) : checkRange sg false 8 (descriptor false 8) i=true := by
  exact range_checked (rangeI0 sg) i (by omega) hi

#print axioms laneI
#print axioms directoryI
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

private theorem lowJ0 : ∀sg : Bool,lowCheck sg false 9 0 192=true := by decide +kernel
private theorem lowJ1 : ∀sg : Bool,lowCheck sg false 9 192 33=true := by decide +kernel

theorem laneJ (sg : Bool) (i : Nat) (hi:i<225) : lowAt sg (descriptor false 9) i=endpoint false 9 i%2^(descriptor false 9).bits := by
  by_cases cut0 : i<192
  · exact low_checked (lowJ0 sg) i (by omega) cut0
  exact low_checked (lowJ1 sg) i (by omega) hi

private theorem rangeJ0 : ∀sg : Bool,rangeCheck sg false 9 0 32=true := by decide +kernel

theorem directoryJ (sg : Bool) (i : Nat) (hi:i<32) : checkRange sg false 9 (descriptor false 9) i=true := by
  exact range_checked (rangeJ0 sg) i (by omega) hi

#print axioms laneJ
#print axioms directoryJ
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

private theorem lowK0 : ∀sg : Bool,lowCheck sg false 10 0 192=true := by decide +kernel
private theorem lowK1 : ∀sg : Bool,lowCheck sg false 10 192 48=true := by decide +kernel

theorem laneK (sg : Bool) (i : Nat) (hi:i<240) : lowAt sg (descriptor false 10) i=endpoint false 10 i%2^(descriptor false 10).bits := by
  by_cases cut0 : i<192
  · exact low_checked (lowK0 sg) i (by omega) cut0
  exact low_checked (lowK1 sg) i (by omega) hi

private theorem rangeK0 : ∀sg : Bool,rangeCheck sg false 10 0 32=true := by decide +kernel

theorem directoryK (sg : Bool) (i : Nat) (hi:i<32) : checkRange sg false 10 (descriptor false 10) i=true := by
  exact range_checked (rangeK0 sg) i (by omega) hi

#print axioms laneK
#print axioms directoryK
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

private theorem lowM0 : ∀sg : Bool,lowCheck sg true 0 0 192=true := by decide +kernel
private theorem lowM1 : ∀sg : Bool,lowCheck sg true 0 192 54=true := by decide +kernel

theorem laneM (sg : Bool) (i : Nat) (hi:i<246) : lowAt sg (descriptor true 0) i=endpoint true 0 i%2^(descriptor true 0).bits := by
  by_cases cut0 : i<192
  · exact low_checked (lowM0 sg) i (by omega) cut0
  exact low_checked (lowM1 sg) i (by omega) hi

private theorem rangeM0 : ∀sg : Bool,rangeCheck sg true 0 0 32=true := by decide +kernel

theorem directoryM (sg : Bool) (i : Nat) (hi:i<32) : checkRange sg true 0 (descriptor true 0) i=true := by
  exact range_checked (rangeM0 sg) i (by omega) hi

#print axioms laneM
#print axioms directoryM
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end
