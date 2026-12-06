import ShrincsGolfCandidate.Caps2833.Cdf.Common
import ShrincsGolfCandidate.Caps2833.Cdf.SegmentFA
import ShrincsGolfCandidate.Caps2833.Cdf.LaneN
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixPartXD

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

theorem lowR1 : ∀sg : Bool,lowCheck sg true 5 192 192=true := by decide +kernel

theorem rangeR1 : ∀sg : Bool,rangeCheck sg true 5 64 64=true := by decide +kernel

end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

theorem lowR2 : ∀sg : Bool,lowCheck sg true 5 384 192=true := by decide +kernel

theorem rangeR2 : ∀sg : Bool,rangeCheck sg true 5 128 64=true := by decide +kernel

end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

theorem lowR3 : ∀sg : Bool,lowCheck sg true 5 576 192=true := by decide +kernel

theorem rangeR3 : ∀sg : Bool,rangeCheck sg true 5 192 64=true := by decide +kernel

end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

theorem lowR4 : ∀sg : Bool,lowCheck sg true 5 768 192=true := by decide +kernel

end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

theorem lowR5 : ∀sg : Bool,lowCheck sg true 5 960 192=true := by decide +kernel

end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

theorem lowR6 : ∀sg : Bool,lowCheck sg true 5 1152 101=true := by decide +kernel

end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384


theorem laneR (sg : Bool) (i : Nat) (hi:i<1253) : lowAt sg (descriptor true 5) i=endpoint true 5 i%2^(descriptor true 5).bits := by
  by_cases cut0 : i<192
  · exact low_checked (lowR0 sg) i (by omega) cut0
  by_cases cut1 : i<384
  · exact low_checked (lowR1 sg) i (by omega) cut1
  by_cases cut2 : i<576
  · exact low_checked (lowR2 sg) i (by omega) cut2
  by_cases cut3 : i<768
  · exact low_checked (lowR3 sg) i (by omega) cut3
  by_cases cut4 : i<960
  · exact low_checked (lowR4 sg) i (by omega) cut4
  by_cases cut5 : i<1152
  · exact low_checked (lowR5 sg) i (by omega) cut5
  exact low_checked (lowR6 sg) i (by omega) hi


theorem directoryR (sg : Bool) (i : Nat) (hi:i<256) : checkRange sg true 5 (descriptor true 5) i=true := by
  by_cases cut0 : i<64
  · exact range_checked (rangeR0 sg) i (by omega) cut0
  by_cases cut1 : i<128
  · exact range_checked (rangeR1 sg) i (by omega) cut1
  by_cases cut2 : i<192
  · exact range_checked (rangeR2 sg) i (by omega) cut2
  exact range_checked (rangeR3 sg) i (by omega) hi

#print axioms laneR
#print axioms directoryR
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

theorem lowX0 : ∀sg : Bool,lowCheck sg true 11 0 192=true := by decide +kernel

theorem rangeX0 : ∀sg : Bool,rangeCheck sg true 11 0 64=true := by decide +kernel

end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

theorem lowX1 : ∀sg : Bool,lowCheck sg true 11 192 192=true := by decide +kernel

theorem rangeX1 : ∀sg : Bool,rangeCheck sg true 11 64 64=true := by decide +kernel

end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

theorem lowX2 : ∀sg : Bool,lowCheck sg true 11 384 192=true := by decide +kernel

end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

theorem lowX3 : ∀sg : Bool,lowCheck sg true 11 576 128=true := by decide +kernel

end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384


theorem laneX (sg : Bool) (i : Nat) (hi:i<704) : lowAt sg (descriptor true 11) i=endpoint true 11 i%2^(descriptor true 11).bits := by
  by_cases cut0 : i<192
  · exact low_checked (lowX0 sg) i (by omega) cut0
  by_cases cut1 : i<384
  · exact low_checked (lowX1 sg) i (by omega) cut1
  by_cases cut2 : i<576
  · exact low_checked (lowX2 sg) i (by omega) cut2
  exact low_checked (lowX3 sg) i (by omega) hi


theorem directoryX (sg : Bool) (i : Nat) (hi:i<128) : checkRange sg true 11 (descriptor true 11) i=true := by
  by_cases cut0 : i<64
  · exact range_checked (rangeX0 sg) i (by omega) cut0
  exact range_checked (rangeX1 sg) i (by omega) hi

#print axioms laneX
#print axioms directoryX
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem laneAll (sg r : Bool) (j : Fin 12) (i : Nat) (hi : i<(Rows.cells r j.val).1) : lowAt sg (descriptor r j) i=endpoint r j i%2^(descriptor r j).bits := by
  cases r <;> fin_cases j
  · exact laneA sg i hi
  · exact laneB sg i hi
  · exact laneC sg i hi
  · exact laneD sg i hi
  · exact laneE sg i hi
  · exact laneF sg i hi
  · exact laneG sg i hi
  · exact laneH sg i hi
  · exact laneI sg i hi
  · exact laneJ sg i hi
  · exact laneK sg i hi
  · exact laneL sg i hi
  · exact laneM sg i hi
  · exact laneN sg i hi
  · exact laneO sg i hi
  · exact laneP sg i hi
  · exact laneQ sg i hi
  · exact laneR sg i hi
  · exact laneS sg i hi
  · exact laneT sg i hi
  · exact laneU sg i hi
  · exact laneV sg i hi
  · exact laneW sg i hi
  · exact laneX sg i hi

theorem directoryAll (sg r : Bool) (j : Fin 12) (i : Nat) (hi : i<binRange r j) : checkRange sg r j (descriptor r j) i=true := by
  cases r <;> fin_cases j
  · exact directoryA sg i hi
  · exact directoryB sg i hi
  · exact directoryC sg i hi
  · exact directoryD sg i hi
  · exact directoryE sg i hi
  · exact directoryF sg i hi
  · exact directoryG sg i hi
  · exact directoryH sg i hi
  · exact directoryI sg i hi
  · exact directoryJ sg i hi
  · exact directoryK sg i hi
  · exact directoryL sg i hi
  · exact directoryM sg i hi
  · exact directoryN sg i hi
  · exact directoryO sg i hi
  · exact directoryP sg i hi
  · exact directoryQ sg i hi
  · exact directoryR sg i hi
  · exact directoryS sg i hi
  · exact directoryT sg i hi
  · exact directoryU sg i hi
  · exact directoryV sg i hi
  · exact directoryW sg i hi
  · exact directoryX sg i hi

#print axioms laneAll
#print axioms directoryAll
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine RomParams
set_option autoImplicit false

theorem digit_of_word {s : MachineState} {sg : Bool} (rom : Loaded sg s)
     (r : Bool) (j : Fin 12) (i k : Nat) (words : packed r j.val i=rawWord r j.val i) :
   (wordRam s sg r j i >>> (5*k))%32=((Rows.cell (Rows.cells r j.val).2 i / 65536) >>> (5*k))%32 := by
  rw [word_loaded rom,words,rawWord]

theorem digit_of_selection {s : MachineState} {sg : Bool} (rom : Loaded sg s)
    (x : BitVec 256) (d : Decoded) (hit : decode x=some d) (j : Fin 12) (i k : Nat)
    (index : i=Rows.select (Rows.cells d.route j.val).2 (d.ranks j) 12 0 (Rows.cells d.route j.val).1)
    (words : ∀u,u<(Rows.cells d.route j.val).1 → packed d.route j.val u=rawWord d.route j.val u) :
  (wordRam s sg d.route j i >>> (5*k))%32=Rows.digit d.route j.val (d.ranks j) k := by
  subst i
  have bound:=F5Caps2833.Occupancy.active_bound d.route j (CdfRom.rankOfDecoded x d hit j)
  exact digit_of_word rom d.route j _ k (words _ bound)

theorem specification_digit (x : BitVec 256) (d : Decoded) (hit : decode x=some d) (j : Fin 12) (k : Nat) :
    Rows.digit d.route j.val (d.ranks j) k=d.digits j k := by
  unfold decode at hit
  dsimp only [Id.run] at hit
  split at hit
  · contradiction
  · cases hit; rfl

#print axioms digit_of_selection
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
end
