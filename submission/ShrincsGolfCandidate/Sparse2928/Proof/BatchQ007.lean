import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobals
import ShrincsGolfCandidate.Sparse2928.Proof.NumericStepCheck

set_option Elab.async false

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q028R10
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 28 0
def d1 : Vec := computedFixture 6 28 1
def t1 : Vec := computedFixture 7 28 1
def s1 : Vec := computedFixture 5 28 1
def f1 : Nat→Bool := checkI 28 Data.p s0 d1 t1 s1 Data.cols
theorem c1_0 : rangeCheck 0 8 f1=true := by decide +kernel
theorem c1_8 : rangeCheck 8 8 f1=true := by decide +kernel
theorem c1_16 : rangeCheck 16 8 f1=true := by decide +kernel
theorem c1_24 : rangeCheck 24 5 f1=true := by decide +kernel
theorem h1 : StepInput 28 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c1_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c1_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c1_16 (by omega) (by omega)
  exact checked_range c1_24 (by omega) (by omega)
def d2 : Vec := computedFixture 6 28 2
def t2 : Vec := computedFixture 7 28 2
def s2 : Vec := computedFixture 5 28 2
def f2 : Nat→Bool := checkI 28 Data.p s1 d2 t2 s2 Data.cols
theorem c2_0 : rangeCheck 0 8 f2=true := by decide +kernel
theorem c2_8 : rangeCheck 8 8 f2=true := by decide +kernel
theorem c2_16 : rangeCheck 16 8 f2=true := by decide +kernel
theorem c2_24 : rangeCheck 24 5 f2=true := by decide +kernel
theorem h2 : StepInput 28 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c2_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c2_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c2_16 (by omega) (by omega)
  exact checked_range c2_24 (by omega) (by omega)
def d3 : Vec := computedFixture 6 28 3
def t3 : Vec := computedFixture 7 28 3
def s3 : Vec := computedFixture 5 28 3
def f3 : Nat→Bool := checkI 28 Data.p s2 d3 t3 s3 Data.cols
theorem c3_0 : rangeCheck 0 8 f3=true := by decide +kernel
theorem c3_8 : rangeCheck 8 8 f3=true := by decide +kernel
theorem c3_16 : rangeCheck 16 8 f3=true := by decide +kernel
theorem c3_24 : rangeCheck 24 5 f3=true := by decide +kernel
theorem h3 : StepInput 28 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c3_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c3_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c3_16 (by omega) (by omega)
  exact checked_range c3_24 (by omega) (by omega)
def d4 : Vec := computedFixture 6 28 4
def t4 : Vec := computedFixture 7 28 4
def s4 : Vec := computedFixture 5 28 4
def f4 : Nat→Bool := checkI 28 Data.p s3 d4 t4 s4 Data.cols
theorem c4_0 : rangeCheck 0 8 f4=true := by decide +kernel
theorem c4_8 : rangeCheck 8 8 f4=true := by decide +kernel
theorem c4_16 : rangeCheck 16 8 f4=true := by decide +kernel
theorem c4_24 : rangeCheck 24 5 f4=true := by decide +kernel
theorem h4 : StepInput 28 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c4_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c4_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c4_16 (by omega) (by omega)
  exact checked_range c4_24 (by omega) (by omega)
def d5 : Vec := computedFixture 6 28 5
def t5 : Vec := computedFixture 7 28 5
def s5 : Vec := computedFixture 5 28 5
def f5 : Nat→Bool := checkI 28 Data.p s4 d5 t5 s5 Data.cols
theorem c5_0 : rangeCheck 0 8 f5=true := by decide +kernel
theorem c5_8 : rangeCheck 8 8 f5=true := by decide +kernel
theorem c5_16 : rangeCheck 16 8 f5=true := by decide +kernel
theorem c5_24 : rangeCheck 24 5 f5=true := by decide +kernel
theorem h5 : StepInput 28 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c5_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c5_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c5_16 (by omega) (by omega)
  exact checked_range c5_24 (by omega) (by omega)
def d6 : Vec := computedFixture 6 28 6
def t6 : Vec := computedFixture 7 28 6
def s6 : Vec := computedFixture 5 28 6
def f6 : Nat→Bool := checkI 28 Data.p s5 d6 t6 s6 Data.cols
theorem c6_0 : rangeCheck 0 8 f6=true := by decide +kernel
theorem c6_8 : rangeCheck 8 8 f6=true := by decide +kernel
theorem c6_16 : rangeCheck 16 8 f6=true := by decide +kernel
theorem c6_24 : rangeCheck 24 5 f6=true := by decide +kernel
theorem h6 : StepInput 28 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c6_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c6_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c6_16 (by omega) (by omega)
  exact checked_range c6_24 (by omega) (by omega)
def d7 : Vec := computedFixture 6 28 7
def t7 : Vec := computedFixture 7 28 7
def s7 : Vec := computedFixture 5 28 7
def f7 : Nat→Bool := checkI 28 Data.p s6 d7 t7 s7 Data.cols
theorem c7_0 : rangeCheck 0 8 f7=true := by decide +kernel
theorem c7_8 : rangeCheck 8 8 f7=true := by decide +kernel
theorem c7_16 : rangeCheck 16 8 f7=true := by decide +kernel
theorem c7_24 : rangeCheck 24 5 f7=true := by decide +kernel
theorem h7 : StepInput 28 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c7_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c7_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c7_16 (by omega) (by omega)
  exact checked_range c7_24 (by omega) (by omega)
def d8 : Vec := computedFixture 6 28 8
def t8 : Vec := computedFixture 7 28 8
def s8 : Vec := computedFixture 5 28 8
def f8 : Nat→Bool := checkI 28 Data.p s7 d8 t8 s8 Data.cols
theorem c8_0 : rangeCheck 0 8 f8=true := by decide +kernel
theorem c8_8 : rangeCheck 8 8 f8=true := by decide +kernel
theorem c8_16 : rangeCheck 16 8 f8=true := by decide +kernel
theorem c8_24 : rangeCheck 24 5 f8=true := by decide +kernel
theorem h8 : StepInput 28 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c8_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c8_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c8_16 (by omega) (by omega)
  exact checked_range c8_24 (by omega) (by omega)
def d9 : Vec := computedFixture 6 28 9
def t9 : Vec := computedFixture 7 28 9
def s9 : Vec := computedFixture 5 28 9
def f9 : Nat→Bool := checkI 28 Data.p s8 d9 t9 s9 Data.cols
theorem c9_0 : rangeCheck 0 8 f9=true := by decide +kernel
theorem c9_8 : rangeCheck 8 8 f9=true := by decide +kernel
theorem c9_16 : rangeCheck 16 8 f9=true := by decide +kernel
theorem c9_24 : rangeCheck 24 5 f9=true := by decide +kernel
theorem h9 : StepInput 28 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c9_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c9_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c9_16 (by omega) (by omega)
  exact checked_range c9_24 (by omega) (by omega)
def d10 : Vec := computedFixture 6 28 10
def t10 : Vec := computedFixture 7 28 10
def s10 : Vec := computedFixture 5 28 10
def f10 : Nat→Bool := checkI 28 Data.p s9 d10 t10 s10 Data.cols
theorem c10_0 : rangeCheck 0 8 f10=true := by decide +kernel
theorem c10_8 : rangeCheck 8 8 f10=true := by decide +kernel
theorem c10_16 : rangeCheck 16 8 f10=true := by decide +kernel
theorem c10_24 : rangeCheck 24 5 f10=true := by decide +kernel
theorem h10 : StepInput 28 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c10_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c10_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c10_16 (by omega) (by omega)
  exact checked_range c10_24 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q028R10
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q028R10.h10

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q029R10
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 29 0
def d1 : Vec := computedFixture 6 29 1
def t1 : Vec := computedFixture 7 29 1
def s1 : Vec := computedFixture 5 29 1
def f1 : Nat→Bool := checkI 29 Data.p s0 d1 t1 s1 Data.cols
theorem c1_0 : rangeCheck 0 8 f1=true := by decide +kernel
theorem c1_8 : rangeCheck 8 8 f1=true := by decide +kernel
theorem c1_16 : rangeCheck 16 8 f1=true := by decide +kernel
theorem c1_24 : rangeCheck 24 6 f1=true := by decide +kernel
theorem h1 : StepInput 29 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c1_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c1_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c1_16 (by omega) (by omega)
  exact checked_range c1_24 (by omega) (by omega)
def d2 : Vec := computedFixture 6 29 2
def t2 : Vec := computedFixture 7 29 2
def s2 : Vec := computedFixture 5 29 2
def f2 : Nat→Bool := checkI 29 Data.p s1 d2 t2 s2 Data.cols
theorem c2_0 : rangeCheck 0 8 f2=true := by decide +kernel
theorem c2_8 : rangeCheck 8 8 f2=true := by decide +kernel
theorem c2_16 : rangeCheck 16 8 f2=true := by decide +kernel
theorem c2_24 : rangeCheck 24 6 f2=true := by decide +kernel
theorem h2 : StepInput 29 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c2_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c2_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c2_16 (by omega) (by omega)
  exact checked_range c2_24 (by omega) (by omega)
def d3 : Vec := computedFixture 6 29 3
def t3 : Vec := computedFixture 7 29 3
def s3 : Vec := computedFixture 5 29 3
def f3 : Nat→Bool := checkI 29 Data.p s2 d3 t3 s3 Data.cols
theorem c3_0 : rangeCheck 0 8 f3=true := by decide +kernel
theorem c3_8 : rangeCheck 8 8 f3=true := by decide +kernel
theorem c3_16 : rangeCheck 16 8 f3=true := by decide +kernel
theorem c3_24 : rangeCheck 24 6 f3=true := by decide +kernel
theorem h3 : StepInput 29 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c3_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c3_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c3_16 (by omega) (by omega)
  exact checked_range c3_24 (by omega) (by omega)
def d4 : Vec := computedFixture 6 29 4
def t4 : Vec := computedFixture 7 29 4
def s4 : Vec := computedFixture 5 29 4
def f4 : Nat→Bool := checkI 29 Data.p s3 d4 t4 s4 Data.cols
theorem c4_0 : rangeCheck 0 8 f4=true := by decide +kernel
theorem c4_8 : rangeCheck 8 8 f4=true := by decide +kernel
theorem c4_16 : rangeCheck 16 8 f4=true := by decide +kernel
theorem c4_24 : rangeCheck 24 6 f4=true := by decide +kernel
theorem h4 : StepInput 29 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c4_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c4_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c4_16 (by omega) (by omega)
  exact checked_range c4_24 (by omega) (by omega)
def d5 : Vec := computedFixture 6 29 5
def t5 : Vec := computedFixture 7 29 5
def s5 : Vec := computedFixture 5 29 5
def f5 : Nat→Bool := checkI 29 Data.p s4 d5 t5 s5 Data.cols
theorem c5_0 : rangeCheck 0 8 f5=true := by decide +kernel
theorem c5_8 : rangeCheck 8 8 f5=true := by decide +kernel
theorem c5_16 : rangeCheck 16 8 f5=true := by decide +kernel
theorem c5_24 : rangeCheck 24 6 f5=true := by decide +kernel
theorem h5 : StepInput 29 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c5_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c5_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c5_16 (by omega) (by omega)
  exact checked_range c5_24 (by omega) (by omega)
def d6 : Vec := computedFixture 6 29 6
def t6 : Vec := computedFixture 7 29 6
def s6 : Vec := computedFixture 5 29 6
def f6 : Nat→Bool := checkI 29 Data.p s5 d6 t6 s6 Data.cols
theorem c6_0 : rangeCheck 0 8 f6=true := by decide +kernel
theorem c6_8 : rangeCheck 8 8 f6=true := by decide +kernel
theorem c6_16 : rangeCheck 16 8 f6=true := by decide +kernel
theorem c6_24 : rangeCheck 24 6 f6=true := by decide +kernel
theorem h6 : StepInput 29 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c6_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c6_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c6_16 (by omega) (by omega)
  exact checked_range c6_24 (by omega) (by omega)
def d7 : Vec := computedFixture 6 29 7
def t7 : Vec := computedFixture 7 29 7
def s7 : Vec := computedFixture 5 29 7
def f7 : Nat→Bool := checkI 29 Data.p s6 d7 t7 s7 Data.cols
theorem c7_0 : rangeCheck 0 8 f7=true := by decide +kernel
theorem c7_8 : rangeCheck 8 8 f7=true := by decide +kernel
theorem c7_16 : rangeCheck 16 8 f7=true := by decide +kernel
theorem c7_24 : rangeCheck 24 6 f7=true := by decide +kernel
theorem h7 : StepInput 29 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c7_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c7_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c7_16 (by omega) (by omega)
  exact checked_range c7_24 (by omega) (by omega)
def d8 : Vec := computedFixture 6 29 8
def t8 : Vec := computedFixture 7 29 8
def s8 : Vec := computedFixture 5 29 8
def f8 : Nat→Bool := checkI 29 Data.p s7 d8 t8 s8 Data.cols
theorem c8_0 : rangeCheck 0 8 f8=true := by decide +kernel
theorem c8_8 : rangeCheck 8 8 f8=true := by decide +kernel
theorem c8_16 : rangeCheck 16 8 f8=true := by decide +kernel
theorem c8_24 : rangeCheck 24 6 f8=true := by decide +kernel
theorem h8 : StepInput 29 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c8_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c8_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c8_16 (by omega) (by omega)
  exact checked_range c8_24 (by omega) (by omega)
def d9 : Vec := computedFixture 6 29 9
def t9 : Vec := computedFixture 7 29 9
def s9 : Vec := computedFixture 5 29 9
def f9 : Nat→Bool := checkI 29 Data.p s8 d9 t9 s9 Data.cols
theorem c9_0 : rangeCheck 0 8 f9=true := by decide +kernel
theorem c9_8 : rangeCheck 8 8 f9=true := by decide +kernel
theorem c9_16 : rangeCheck 16 8 f9=true := by decide +kernel
theorem c9_24 : rangeCheck 24 6 f9=true := by decide +kernel
theorem h9 : StepInput 29 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c9_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c9_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c9_16 (by omega) (by omega)
  exact checked_range c9_24 (by omega) (by omega)
def d10 : Vec := computedFixture 6 29 10
def t10 : Vec := computedFixture 7 29 10
def s10 : Vec := computedFixture 5 29 10
def f10 : Nat→Bool := checkI 29 Data.p s9 d10 t10 s10 Data.cols
theorem c10_0 : rangeCheck 0 8 f10=true := by decide +kernel
theorem c10_8 : rangeCheck 8 8 f10=true := by decide +kernel
theorem c10_16 : rangeCheck 16 8 f10=true := by decide +kernel
theorem c10_24 : rangeCheck 24 6 f10=true := by decide +kernel
theorem h10 : StepInput 29 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c10_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c10_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c10_16 (by omega) (by omega)
  exact checked_range c10_24 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q029R10
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q029R10.h10

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q030R10
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 30 0
def d1 : Vec := computedFixture 6 30 1
def t1 : Vec := computedFixture 7 30 1
def s1 : Vec := computedFixture 5 30 1
def f1 : Nat→Bool := checkI 30 Data.p s0 d1 t1 s1 Data.cols
theorem c1_0 : rangeCheck 0 8 f1=true := by decide +kernel
theorem c1_8 : rangeCheck 8 8 f1=true := by decide +kernel
theorem c1_16 : rangeCheck 16 8 f1=true := by decide +kernel
theorem c1_24 : rangeCheck 24 7 f1=true := by decide +kernel
theorem h1 : StepInput 30 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c1_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c1_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c1_16 (by omega) (by omega)
  exact checked_range c1_24 (by omega) (by omega)
def d2 : Vec := computedFixture 6 30 2
def t2 : Vec := computedFixture 7 30 2
def s2 : Vec := computedFixture 5 30 2
def f2 : Nat→Bool := checkI 30 Data.p s1 d2 t2 s2 Data.cols
theorem c2_0 : rangeCheck 0 8 f2=true := by decide +kernel
theorem c2_8 : rangeCheck 8 8 f2=true := by decide +kernel
theorem c2_16 : rangeCheck 16 8 f2=true := by decide +kernel
theorem c2_24 : rangeCheck 24 7 f2=true := by decide +kernel
theorem h2 : StepInput 30 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c2_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c2_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c2_16 (by omega) (by omega)
  exact checked_range c2_24 (by omega) (by omega)
def d3 : Vec := computedFixture 6 30 3
def t3 : Vec := computedFixture 7 30 3
def s3 : Vec := computedFixture 5 30 3
def f3 : Nat→Bool := checkI 30 Data.p s2 d3 t3 s3 Data.cols
theorem c3_0 : rangeCheck 0 8 f3=true := by decide +kernel
theorem c3_8 : rangeCheck 8 8 f3=true := by decide +kernel
theorem c3_16 : rangeCheck 16 8 f3=true := by decide +kernel
theorem c3_24 : rangeCheck 24 7 f3=true := by decide +kernel
theorem h3 : StepInput 30 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c3_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c3_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c3_16 (by omega) (by omega)
  exact checked_range c3_24 (by omega) (by omega)
def d4 : Vec := computedFixture 6 30 4
def t4 : Vec := computedFixture 7 30 4
def s4 : Vec := computedFixture 5 30 4
def f4 : Nat→Bool := checkI 30 Data.p s3 d4 t4 s4 Data.cols
theorem c4_0 : rangeCheck 0 8 f4=true := by decide +kernel
theorem c4_8 : rangeCheck 8 8 f4=true := by decide +kernel
theorem c4_16 : rangeCheck 16 8 f4=true := by decide +kernel
theorem c4_24 : rangeCheck 24 7 f4=true := by decide +kernel
theorem h4 : StepInput 30 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c4_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c4_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c4_16 (by omega) (by omega)
  exact checked_range c4_24 (by omega) (by omega)
def d5 : Vec := computedFixture 6 30 5
def t5 : Vec := computedFixture 7 30 5
def s5 : Vec := computedFixture 5 30 5
def f5 : Nat→Bool := checkI 30 Data.p s4 d5 t5 s5 Data.cols
theorem c5_0 : rangeCheck 0 8 f5=true := by decide +kernel
theorem c5_8 : rangeCheck 8 8 f5=true := by decide +kernel
theorem c5_16 : rangeCheck 16 8 f5=true := by decide +kernel
theorem c5_24 : rangeCheck 24 7 f5=true := by decide +kernel
theorem h5 : StepInput 30 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c5_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c5_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c5_16 (by omega) (by omega)
  exact checked_range c5_24 (by omega) (by omega)
def d6 : Vec := computedFixture 6 30 6
def t6 : Vec := computedFixture 7 30 6
def s6 : Vec := computedFixture 5 30 6
def f6 : Nat→Bool := checkI 30 Data.p s5 d6 t6 s6 Data.cols
theorem c6_0 : rangeCheck 0 8 f6=true := by decide +kernel
theorem c6_8 : rangeCheck 8 8 f6=true := by decide +kernel
theorem c6_16 : rangeCheck 16 8 f6=true := by decide +kernel
theorem c6_24 : rangeCheck 24 7 f6=true := by decide +kernel
theorem h6 : StepInput 30 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c6_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c6_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c6_16 (by omega) (by omega)
  exact checked_range c6_24 (by omega) (by omega)
def d7 : Vec := computedFixture 6 30 7
def t7 : Vec := computedFixture 7 30 7
def s7 : Vec := computedFixture 5 30 7
def f7 : Nat→Bool := checkI 30 Data.p s6 d7 t7 s7 Data.cols
theorem c7_0 : rangeCheck 0 8 f7=true := by decide +kernel
theorem c7_8 : rangeCheck 8 8 f7=true := by decide +kernel
theorem c7_16 : rangeCheck 16 8 f7=true := by decide +kernel
theorem c7_24 : rangeCheck 24 7 f7=true := by decide +kernel
theorem h7 : StepInput 30 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c7_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c7_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c7_16 (by omega) (by omega)
  exact checked_range c7_24 (by omega) (by omega)
def d8 : Vec := computedFixture 6 30 8
def t8 : Vec := computedFixture 7 30 8
def s8 : Vec := computedFixture 5 30 8
def f8 : Nat→Bool := checkI 30 Data.p s7 d8 t8 s8 Data.cols
theorem c8_0 : rangeCheck 0 8 f8=true := by decide +kernel
theorem c8_8 : rangeCheck 8 8 f8=true := by decide +kernel
theorem c8_16 : rangeCheck 16 8 f8=true := by decide +kernel
theorem c8_24 : rangeCheck 24 7 f8=true := by decide +kernel
theorem h8 : StepInput 30 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c8_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c8_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c8_16 (by omega) (by omega)
  exact checked_range c8_24 (by omega) (by omega)
def d9 : Vec := computedFixture 6 30 9
def t9 : Vec := computedFixture 7 30 9
def s9 : Vec := computedFixture 5 30 9
def f9 : Nat→Bool := checkI 30 Data.p s8 d9 t9 s9 Data.cols
theorem c9_0 : rangeCheck 0 8 f9=true := by decide +kernel
theorem c9_8 : rangeCheck 8 8 f9=true := by decide +kernel
theorem c9_16 : rangeCheck 16 8 f9=true := by decide +kernel
theorem c9_24 : rangeCheck 24 7 f9=true := by decide +kernel
theorem h9 : StepInput 30 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c9_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c9_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c9_16 (by omega) (by omega)
  exact checked_range c9_24 (by omega) (by omega)
def d10 : Vec := computedFixture 6 30 10
def t10 : Vec := computedFixture 7 30 10
def s10 : Vec := computedFixture 5 30 10
def f10 : Nat→Bool := checkI 30 Data.p s9 d10 t10 s10 Data.cols
theorem c10_0 : rangeCheck 0 8 f10=true := by decide +kernel
theorem c10_8 : rangeCheck 8 8 f10=true := by decide +kernel
theorem c10_16 : rangeCheck 16 8 f10=true := by decide +kernel
theorem c10_24 : rangeCheck 24 7 f10=true := by decide +kernel
theorem h10 : StepInput 30 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c10_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c10_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c10_16 (by omega) (by omega)
  exact checked_range c10_24 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q030R10
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q030R10.h10

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q031R10
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 31 0
def d1 : Vec := computedFixture 6 31 1
def t1 : Vec := computedFixture 7 31 1
def s1 : Vec := computedFixture 5 31 1
def f1 : Nat→Bool := checkI 31 Data.p s0 d1 t1 s1 Data.cols
theorem c1_0 : rangeCheck 0 8 f1=true := by decide +kernel
theorem c1_8 : rangeCheck 8 8 f1=true := by decide +kernel
theorem c1_16 : rangeCheck 16 8 f1=true := by decide +kernel
theorem c1_24 : rangeCheck 24 8 f1=true := by decide +kernel
theorem h1 : StepInput 31 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c1_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c1_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c1_16 (by omega) (by omega)
  exact checked_range c1_24 (by omega) (by omega)
def d2 : Vec := computedFixture 6 31 2
def t2 : Vec := computedFixture 7 31 2
def s2 : Vec := computedFixture 5 31 2
def f2 : Nat→Bool := checkI 31 Data.p s1 d2 t2 s2 Data.cols
theorem c2_0 : rangeCheck 0 8 f2=true := by decide +kernel
theorem c2_8 : rangeCheck 8 8 f2=true := by decide +kernel
theorem c2_16 : rangeCheck 16 8 f2=true := by decide +kernel
theorem c2_24 : rangeCheck 24 8 f2=true := by decide +kernel
theorem h2 : StepInput 31 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c2_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c2_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c2_16 (by omega) (by omega)
  exact checked_range c2_24 (by omega) (by omega)
def d3 : Vec := computedFixture 6 31 3
def t3 : Vec := computedFixture 7 31 3
def s3 : Vec := computedFixture 5 31 3
def f3 : Nat→Bool := checkI 31 Data.p s2 d3 t3 s3 Data.cols
theorem c3_0 : rangeCheck 0 8 f3=true := by decide +kernel
theorem c3_8 : rangeCheck 8 8 f3=true := by decide +kernel
theorem c3_16 : rangeCheck 16 8 f3=true := by decide +kernel
theorem c3_24 : rangeCheck 24 8 f3=true := by decide +kernel
theorem h3 : StepInput 31 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c3_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c3_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c3_16 (by omega) (by omega)
  exact checked_range c3_24 (by omega) (by omega)
def d4 : Vec := computedFixture 6 31 4
def t4 : Vec := computedFixture 7 31 4
def s4 : Vec := computedFixture 5 31 4
def f4 : Nat→Bool := checkI 31 Data.p s3 d4 t4 s4 Data.cols
theorem c4_0 : rangeCheck 0 8 f4=true := by decide +kernel
theorem c4_8 : rangeCheck 8 8 f4=true := by decide +kernel
theorem c4_16 : rangeCheck 16 8 f4=true := by decide +kernel
theorem c4_24 : rangeCheck 24 8 f4=true := by decide +kernel
theorem h4 : StepInput 31 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c4_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c4_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c4_16 (by omega) (by omega)
  exact checked_range c4_24 (by omega) (by omega)
def d5 : Vec := computedFixture 6 31 5
def t5 : Vec := computedFixture 7 31 5
def s5 : Vec := computedFixture 5 31 5
def f5 : Nat→Bool := checkI 31 Data.p s4 d5 t5 s5 Data.cols
theorem c5_0 : rangeCheck 0 8 f5=true := by decide +kernel
theorem c5_8 : rangeCheck 8 8 f5=true := by decide +kernel
theorem c5_16 : rangeCheck 16 8 f5=true := by decide +kernel
theorem c5_24 : rangeCheck 24 8 f5=true := by decide +kernel
theorem h5 : StepInput 31 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c5_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c5_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c5_16 (by omega) (by omega)
  exact checked_range c5_24 (by omega) (by omega)
def d6 : Vec := computedFixture 6 31 6
def t6 : Vec := computedFixture 7 31 6
def s6 : Vec := computedFixture 5 31 6
def f6 : Nat→Bool := checkI 31 Data.p s5 d6 t6 s6 Data.cols
theorem c6_0 : rangeCheck 0 8 f6=true := by decide +kernel
theorem c6_8 : rangeCheck 8 8 f6=true := by decide +kernel
theorem c6_16 : rangeCheck 16 8 f6=true := by decide +kernel
theorem c6_24 : rangeCheck 24 8 f6=true := by decide +kernel
theorem h6 : StepInput 31 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c6_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c6_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c6_16 (by omega) (by omega)
  exact checked_range c6_24 (by omega) (by omega)
def d7 : Vec := computedFixture 6 31 7
def t7 : Vec := computedFixture 7 31 7
def s7 : Vec := computedFixture 5 31 7
def f7 : Nat→Bool := checkI 31 Data.p s6 d7 t7 s7 Data.cols
theorem c7_0 : rangeCheck 0 8 f7=true := by decide +kernel
theorem c7_8 : rangeCheck 8 8 f7=true := by decide +kernel
theorem c7_16 : rangeCheck 16 8 f7=true := by decide +kernel
theorem c7_24 : rangeCheck 24 8 f7=true := by decide +kernel
theorem h7 : StepInput 31 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c7_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c7_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c7_16 (by omega) (by omega)
  exact checked_range c7_24 (by omega) (by omega)
def d8 : Vec := computedFixture 6 31 8
def t8 : Vec := computedFixture 7 31 8
def s8 : Vec := computedFixture 5 31 8
def f8 : Nat→Bool := checkI 31 Data.p s7 d8 t8 s8 Data.cols
theorem c8_0 : rangeCheck 0 8 f8=true := by decide +kernel
theorem c8_8 : rangeCheck 8 8 f8=true := by decide +kernel
theorem c8_16 : rangeCheck 16 8 f8=true := by decide +kernel
theorem c8_24 : rangeCheck 24 8 f8=true := by decide +kernel
theorem h8 : StepInput 31 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c8_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c8_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c8_16 (by omega) (by omega)
  exact checked_range c8_24 (by omega) (by omega)
def d9 : Vec := computedFixture 6 31 9
def t9 : Vec := computedFixture 7 31 9
def s9 : Vec := computedFixture 5 31 9
def f9 : Nat→Bool := checkI 31 Data.p s8 d9 t9 s9 Data.cols
theorem c9_0 : rangeCheck 0 8 f9=true := by decide +kernel
theorem c9_8 : rangeCheck 8 8 f9=true := by decide +kernel
theorem c9_16 : rangeCheck 16 8 f9=true := by decide +kernel
theorem c9_24 : rangeCheck 24 8 f9=true := by decide +kernel
theorem h9 : StepInput 31 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c9_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c9_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c9_16 (by omega) (by omega)
  exact checked_range c9_24 (by omega) (by omega)
def d10 : Vec := computedFixture 6 31 10
def t10 : Vec := computedFixture 7 31 10
def s10 : Vec := computedFixture 5 31 10
def f10 : Nat→Bool := checkI 31 Data.p s9 d10 t10 s10 Data.cols
theorem c10_0 : rangeCheck 0 8 f10=true := by decide +kernel
theorem c10_8 : rangeCheck 8 8 f10=true := by decide +kernel
theorem c10_16 : rangeCheck 16 8 f10=true := by decide +kernel
theorem c10_24 : rangeCheck 24 8 f10=true := by decide +kernel
theorem h10 : StepInput 31 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c10_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c10_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c10_16 (by omega) (by omega)
  exact checked_range c10_24 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q031R10
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q031R10.h10
