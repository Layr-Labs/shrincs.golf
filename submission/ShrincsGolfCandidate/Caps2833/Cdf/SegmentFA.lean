import ShrincsGolfCandidate.Caps2833.Cdf.Common

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

theorem lowF0 : ∀sg : Bool,lowCheck sg false 5 0 192=true := by decide +kernel

theorem rangeF0 : ∀sg : Bool,rangeCheck sg false 5 0 64=true := by decide +kernel

end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

theorem lowF1 : ∀sg : Bool,lowCheck sg false 5 192 192=true := by decide +kernel

theorem rangeF1 : ∀sg : Bool,rangeCheck sg false 5 64 64=true := by decide +kernel

end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

theorem lowF2 : ∀sg : Bool,lowCheck sg false 5 384 192=true := by decide +kernel

theorem rangeF2 : ∀sg : Bool,rangeCheck sg false 5 128 64=true := by decide +kernel

end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

theorem lowF3 : ∀sg : Bool,lowCheck sg false 5 576 192=true := by decide +kernel

theorem rangeF3 : ∀sg : Bool,rangeCheck sg false 5 192 64=true := by decide +kernel

end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

theorem lowF4 : ∀sg : Bool,lowCheck sg false 5 768 192=true := by decide +kernel

end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

theorem lowF5 : ∀sg : Bool,lowCheck sg false 5 960 192=true := by decide +kernel

end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

theorem lowF6 : ∀sg : Bool,lowCheck sg false 5 1152 45=true := by decide +kernel

end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384


theorem laneF (sg : Bool) (i : Nat) (hi:i<1197) : lowAt sg (descriptor false 5) i=endpoint false 5 i%2^(descriptor false 5).bits := by
  by_cases cut0 : i<192
  · exact low_checked (lowF0 sg) i (by omega) cut0
  by_cases cut1 : i<384
  · exact low_checked (lowF1 sg) i (by omega) cut1
  by_cases cut2 : i<576
  · exact low_checked (lowF2 sg) i (by omega) cut2
  by_cases cut3 : i<768
  · exact low_checked (lowF3 sg) i (by omega) cut3
  by_cases cut4 : i<960
  · exact low_checked (lowF4 sg) i (by omega) cut4
  by_cases cut5 : i<1152
  · exact low_checked (lowF5 sg) i (by omega) cut5
  exact low_checked (lowF6 sg) i (by omega) hi


theorem directoryF (sg : Bool) (i : Nat) (hi:i<256) : checkRange sg false 5 (descriptor false 5) i=true := by
  by_cases cut0 : i<64
  · exact range_checked (rangeF0 sg) i (by omega) cut0
  by_cases cut1 : i<128
  · exact range_checked (rangeF1 sg) i (by omega) cut1
  by_cases cut2 : i<192
  · exact range_checked (rangeF2 sg) i (by omega) cut2
  exact range_checked (rangeF3 sg) i (by omega) hi

#print axioms laneF
#print axioms directoryF
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

theorem lowL0 : ∀sg : Bool,lowCheck sg false 11 0 192=true := by decide +kernel

theorem rangeL0 : ∀sg : Bool,rangeCheck sg false 11 0 64=true := by decide +kernel

end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

theorem lowL1 : ∀sg : Bool,lowCheck sg false 11 192 192=true := by decide +kernel

theorem rangeL1 : ∀sg : Bool,rangeCheck sg false 11 64 64=true := by decide +kernel

end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

theorem lowL2 : ∀sg : Bool,lowCheck sg false 11 384 192=true := by decide +kernel

end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

theorem lowL3 : ∀sg : Bool,lowCheck sg false 11 576 128=true := by decide +kernel

end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384


theorem laneL (sg : Bool) (i : Nat) (hi:i<704) : lowAt sg (descriptor false 11) i=endpoint false 11 i%2^(descriptor false 11).bits := by
  by_cases cut0 : i<192
  · exact low_checked (lowL0 sg) i (by omega) cut0
  by_cases cut1 : i<384
  · exact low_checked (lowL1 sg) i (by omega) cut1
  by_cases cut2 : i<576
  · exact low_checked (lowL2 sg) i (by omega) cut2
  exact low_checked (lowL3 sg) i (by omega) hi


theorem directoryL (sg : Bool) (i : Nat) (hi:i<128) : checkRange sg false 11 (descriptor false 11) i=true := by
  by_cases cut0 : i<64
  · exact range_checked (rangeL0 sg) i (by omega) cut0
  exact range_checked (rangeL1 sg) i (by omega) hi

#print axioms laneL
#print axioms directoryL
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

theorem lowR0 : ∀sg : Bool,lowCheck sg true 5 0 192=true := by decide +kernel

theorem rangeR0 : ∀sg : Bool,rangeCheck sg true 5 0 64=true := by decide +kernel

end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfRom
end
