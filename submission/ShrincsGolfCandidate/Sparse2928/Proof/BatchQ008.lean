import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobals
import ShrincsGolfCandidate.Sparse2928.Proof.NumericStepCheck

set_option Elab.async false

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q032R10
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 32 0
def d1 : Vec := computedFixture 6 32 1
def t1 : Vec := computedFixture 7 32 1
def s1 : Vec := computedFixture 5 32 1
def f1 : Nat→Bool := checkI 32 Data.p s0 d1 t1 s1 Data.cols
theorem c1_0 : rangeCheck 0 8 f1=true := by decide +kernel
theorem c1_8 : rangeCheck 8 8 f1=true := by decide +kernel
theorem c1_16 : rangeCheck 16 8 f1=true := by decide +kernel
theorem c1_24 : rangeCheck 24 8 f1=true := by decide +kernel
theorem c1_32 : rangeCheck 32 1 f1=true := by decide +kernel
theorem h1 : StepInput 32 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c1_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c1_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c1_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c1_24 (by omega) (by omega)
  exact checked_range c1_32 (by omega) (by omega)
def d2 : Vec := computedFixture 6 32 2
def t2 : Vec := computedFixture 7 32 2
def s2 : Vec := computedFixture 5 32 2
def f2 : Nat→Bool := checkI 32 Data.p s1 d2 t2 s2 Data.cols
theorem c2_0 : rangeCheck 0 8 f2=true := by decide +kernel
theorem c2_8 : rangeCheck 8 8 f2=true := by decide +kernel
theorem c2_16 : rangeCheck 16 8 f2=true := by decide +kernel
theorem c2_24 : rangeCheck 24 8 f2=true := by decide +kernel
theorem c2_32 : rangeCheck 32 1 f2=true := by decide +kernel
theorem h2 : StepInput 32 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c2_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c2_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c2_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c2_24 (by omega) (by omega)
  exact checked_range c2_32 (by omega) (by omega)
def d3 : Vec := computedFixture 6 32 3
def t3 : Vec := computedFixture 7 32 3
def s3 : Vec := computedFixture 5 32 3
def f3 : Nat→Bool := checkI 32 Data.p s2 d3 t3 s3 Data.cols
theorem c3_0 : rangeCheck 0 8 f3=true := by decide +kernel
theorem c3_8 : rangeCheck 8 8 f3=true := by decide +kernel
theorem c3_16 : rangeCheck 16 8 f3=true := by decide +kernel
theorem c3_24 : rangeCheck 24 8 f3=true := by decide +kernel
theorem c3_32 : rangeCheck 32 1 f3=true := by decide +kernel
theorem h3 : StepInput 32 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c3_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c3_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c3_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c3_24 (by omega) (by omega)
  exact checked_range c3_32 (by omega) (by omega)
def d4 : Vec := computedFixture 6 32 4
def t4 : Vec := computedFixture 7 32 4
def s4 : Vec := computedFixture 5 32 4
def f4 : Nat→Bool := checkI 32 Data.p s3 d4 t4 s4 Data.cols
theorem c4_0 : rangeCheck 0 8 f4=true := by decide +kernel
theorem c4_8 : rangeCheck 8 8 f4=true := by decide +kernel
theorem c4_16 : rangeCheck 16 8 f4=true := by decide +kernel
theorem c4_24 : rangeCheck 24 8 f4=true := by decide +kernel
theorem c4_32 : rangeCheck 32 1 f4=true := by decide +kernel
theorem h4 : StepInput 32 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c4_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c4_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c4_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c4_24 (by omega) (by omega)
  exact checked_range c4_32 (by omega) (by omega)
def d5 : Vec := computedFixture 6 32 5
def t5 : Vec := computedFixture 7 32 5
def s5 : Vec := computedFixture 5 32 5
def f5 : Nat→Bool := checkI 32 Data.p s4 d5 t5 s5 Data.cols
theorem c5_0 : rangeCheck 0 8 f5=true := by decide +kernel
theorem c5_8 : rangeCheck 8 8 f5=true := by decide +kernel
theorem c5_16 : rangeCheck 16 8 f5=true := by decide +kernel
theorem c5_24 : rangeCheck 24 8 f5=true := by decide +kernel
theorem c5_32 : rangeCheck 32 1 f5=true := by decide +kernel
theorem h5 : StepInput 32 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c5_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c5_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c5_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c5_24 (by omega) (by omega)
  exact checked_range c5_32 (by omega) (by omega)
def d6 : Vec := computedFixture 6 32 6
def t6 : Vec := computedFixture 7 32 6
def s6 : Vec := computedFixture 5 32 6
def f6 : Nat→Bool := checkI 32 Data.p s5 d6 t6 s6 Data.cols
theorem c6_0 : rangeCheck 0 8 f6=true := by decide +kernel
theorem c6_8 : rangeCheck 8 8 f6=true := by decide +kernel
theorem c6_16 : rangeCheck 16 8 f6=true := by decide +kernel
theorem c6_24 : rangeCheck 24 8 f6=true := by decide +kernel
theorem c6_32 : rangeCheck 32 1 f6=true := by decide +kernel
theorem h6 : StepInput 32 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c6_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c6_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c6_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c6_24 (by omega) (by omega)
  exact checked_range c6_32 (by omega) (by omega)
def d7 : Vec := computedFixture 6 32 7
def t7 : Vec := computedFixture 7 32 7
def s7 : Vec := computedFixture 5 32 7
def f7 : Nat→Bool := checkI 32 Data.p s6 d7 t7 s7 Data.cols
theorem c7_0 : rangeCheck 0 8 f7=true := by decide +kernel
theorem c7_8 : rangeCheck 8 8 f7=true := by decide +kernel
theorem c7_16 : rangeCheck 16 8 f7=true := by decide +kernel
theorem c7_24 : rangeCheck 24 8 f7=true := by decide +kernel
theorem c7_32 : rangeCheck 32 1 f7=true := by decide +kernel
theorem h7 : StepInput 32 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c7_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c7_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c7_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c7_24 (by omega) (by omega)
  exact checked_range c7_32 (by omega) (by omega)
def d8 : Vec := computedFixture 6 32 8
def t8 : Vec := computedFixture 7 32 8
def s8 : Vec := computedFixture 5 32 8
def f8 : Nat→Bool := checkI 32 Data.p s7 d8 t8 s8 Data.cols
theorem c8_0 : rangeCheck 0 8 f8=true := by decide +kernel
theorem c8_8 : rangeCheck 8 8 f8=true := by decide +kernel
theorem c8_16 : rangeCheck 16 8 f8=true := by decide +kernel
theorem c8_24 : rangeCheck 24 8 f8=true := by decide +kernel
theorem c8_32 : rangeCheck 32 1 f8=true := by decide +kernel
theorem h8 : StepInput 32 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c8_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c8_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c8_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c8_24 (by omega) (by omega)
  exact checked_range c8_32 (by omega) (by omega)
def d9 : Vec := computedFixture 6 32 9
def t9 : Vec := computedFixture 7 32 9
def s9 : Vec := computedFixture 5 32 9
def f9 : Nat→Bool := checkI 32 Data.p s8 d9 t9 s9 Data.cols
theorem c9_0 : rangeCheck 0 8 f9=true := by decide +kernel
theorem c9_8 : rangeCheck 8 8 f9=true := by decide +kernel
theorem c9_16 : rangeCheck 16 8 f9=true := by decide +kernel
theorem c9_24 : rangeCheck 24 8 f9=true := by decide +kernel
theorem c9_32 : rangeCheck 32 1 f9=true := by decide +kernel
theorem h9 : StepInput 32 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c9_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c9_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c9_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c9_24 (by omega) (by omega)
  exact checked_range c9_32 (by omega) (by omega)
def d10 : Vec := computedFixture 6 32 10
def t10 : Vec := computedFixture 7 32 10
def s10 : Vec := computedFixture 5 32 10
def f10 : Nat→Bool := checkI 32 Data.p s9 d10 t10 s10 Data.cols
theorem c10_0 : rangeCheck 0 8 f10=true := by decide +kernel
theorem c10_8 : rangeCheck 8 8 f10=true := by decide +kernel
theorem c10_16 : rangeCheck 16 8 f10=true := by decide +kernel
theorem c10_24 : rangeCheck 24 8 f10=true := by decide +kernel
theorem c10_32 : rangeCheck 32 1 f10=true := by decide +kernel
theorem h10 : StepInput 32 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c10_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c10_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c10_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c10_24 (by omega) (by omega)
  exact checked_range c10_32 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q032R10
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q032R10.h10

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q033R10
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 33 0
def d1 : Vec := computedFixture 6 33 1
def t1 : Vec := computedFixture 7 33 1
def s1 : Vec := computedFixture 5 33 1
def f1 : Nat→Bool := checkI 33 Data.p s0 d1 t1 s1 Data.cols
theorem c1_0 : rangeCheck 0 8 f1=true := by decide +kernel
theorem c1_8 : rangeCheck 8 8 f1=true := by decide +kernel
theorem c1_16 : rangeCheck 16 8 f1=true := by decide +kernel
theorem c1_24 : rangeCheck 24 8 f1=true := by decide +kernel
theorem c1_32 : rangeCheck 32 2 f1=true := by decide +kernel
theorem h1 : StepInput 33 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c1_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c1_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c1_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c1_24 (by omega) (by omega)
  exact checked_range c1_32 (by omega) (by omega)
def d2 : Vec := computedFixture 6 33 2
def t2 : Vec := computedFixture 7 33 2
def s2 : Vec := computedFixture 5 33 2
def f2 : Nat→Bool := checkI 33 Data.p s1 d2 t2 s2 Data.cols
theorem c2_0 : rangeCheck 0 8 f2=true := by decide +kernel
theorem c2_8 : rangeCheck 8 8 f2=true := by decide +kernel
theorem c2_16 : rangeCheck 16 8 f2=true := by decide +kernel
theorem c2_24 : rangeCheck 24 8 f2=true := by decide +kernel
theorem c2_32 : rangeCheck 32 2 f2=true := by decide +kernel
theorem h2 : StepInput 33 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c2_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c2_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c2_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c2_24 (by omega) (by omega)
  exact checked_range c2_32 (by omega) (by omega)
def d3 : Vec := computedFixture 6 33 3
def t3 : Vec := computedFixture 7 33 3
def s3 : Vec := computedFixture 5 33 3
def f3 : Nat→Bool := checkI 33 Data.p s2 d3 t3 s3 Data.cols
theorem c3_0 : rangeCheck 0 8 f3=true := by decide +kernel
theorem c3_8 : rangeCheck 8 8 f3=true := by decide +kernel
theorem c3_16 : rangeCheck 16 8 f3=true := by decide +kernel
theorem c3_24 : rangeCheck 24 8 f3=true := by decide +kernel
theorem c3_32 : rangeCheck 32 2 f3=true := by decide +kernel
theorem h3 : StepInput 33 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c3_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c3_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c3_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c3_24 (by omega) (by omega)
  exact checked_range c3_32 (by omega) (by omega)
def d4 : Vec := computedFixture 6 33 4
def t4 : Vec := computedFixture 7 33 4
def s4 : Vec := computedFixture 5 33 4
def f4 : Nat→Bool := checkI 33 Data.p s3 d4 t4 s4 Data.cols
theorem c4_0 : rangeCheck 0 8 f4=true := by decide +kernel
theorem c4_8 : rangeCheck 8 8 f4=true := by decide +kernel
theorem c4_16 : rangeCheck 16 8 f4=true := by decide +kernel
theorem c4_24 : rangeCheck 24 8 f4=true := by decide +kernel
theorem c4_32 : rangeCheck 32 2 f4=true := by decide +kernel
theorem h4 : StepInput 33 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c4_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c4_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c4_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c4_24 (by omega) (by omega)
  exact checked_range c4_32 (by omega) (by omega)
def d5 : Vec := computedFixture 6 33 5
def t5 : Vec := computedFixture 7 33 5
def s5 : Vec := computedFixture 5 33 5
def f5 : Nat→Bool := checkI 33 Data.p s4 d5 t5 s5 Data.cols
theorem c5_0 : rangeCheck 0 8 f5=true := by decide +kernel
theorem c5_8 : rangeCheck 8 8 f5=true := by decide +kernel
theorem c5_16 : rangeCheck 16 8 f5=true := by decide +kernel
theorem c5_24 : rangeCheck 24 8 f5=true := by decide +kernel
theorem c5_32 : rangeCheck 32 2 f5=true := by decide +kernel
theorem h5 : StepInput 33 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c5_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c5_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c5_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c5_24 (by omega) (by omega)
  exact checked_range c5_32 (by omega) (by omega)
def d6 : Vec := computedFixture 6 33 6
def t6 : Vec := computedFixture 7 33 6
def s6 : Vec := computedFixture 5 33 6
def f6 : Nat→Bool := checkI 33 Data.p s5 d6 t6 s6 Data.cols
theorem c6_0 : rangeCheck 0 8 f6=true := by decide +kernel
theorem c6_8 : rangeCheck 8 8 f6=true := by decide +kernel
theorem c6_16 : rangeCheck 16 8 f6=true := by decide +kernel
theorem c6_24 : rangeCheck 24 8 f6=true := by decide +kernel
theorem c6_32 : rangeCheck 32 2 f6=true := by decide +kernel
theorem h6 : StepInput 33 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c6_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c6_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c6_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c6_24 (by omega) (by omega)
  exact checked_range c6_32 (by omega) (by omega)
def d7 : Vec := computedFixture 6 33 7
def t7 : Vec := computedFixture 7 33 7
def s7 : Vec := computedFixture 5 33 7
def f7 : Nat→Bool := checkI 33 Data.p s6 d7 t7 s7 Data.cols
theorem c7_0 : rangeCheck 0 8 f7=true := by decide +kernel
theorem c7_8 : rangeCheck 8 8 f7=true := by decide +kernel
theorem c7_16 : rangeCheck 16 8 f7=true := by decide +kernel
theorem c7_24 : rangeCheck 24 8 f7=true := by decide +kernel
theorem c7_32 : rangeCheck 32 2 f7=true := by decide +kernel
theorem h7 : StepInput 33 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c7_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c7_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c7_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c7_24 (by omega) (by omega)
  exact checked_range c7_32 (by omega) (by omega)
def d8 : Vec := computedFixture 6 33 8
def t8 : Vec := computedFixture 7 33 8
def s8 : Vec := computedFixture 5 33 8
def f8 : Nat→Bool := checkI 33 Data.p s7 d8 t8 s8 Data.cols
theorem c8_0 : rangeCheck 0 8 f8=true := by decide +kernel
theorem c8_8 : rangeCheck 8 8 f8=true := by decide +kernel
theorem c8_16 : rangeCheck 16 8 f8=true := by decide +kernel
theorem c8_24 : rangeCheck 24 8 f8=true := by decide +kernel
theorem c8_32 : rangeCheck 32 2 f8=true := by decide +kernel
theorem h8 : StepInput 33 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c8_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c8_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c8_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c8_24 (by omega) (by omega)
  exact checked_range c8_32 (by omega) (by omega)
def d9 : Vec := computedFixture 6 33 9
def t9 : Vec := computedFixture 7 33 9
def s9 : Vec := computedFixture 5 33 9
def f9 : Nat→Bool := checkI 33 Data.p s8 d9 t9 s9 Data.cols
theorem c9_0 : rangeCheck 0 8 f9=true := by decide +kernel
theorem c9_8 : rangeCheck 8 8 f9=true := by decide +kernel
theorem c9_16 : rangeCheck 16 8 f9=true := by decide +kernel
theorem c9_24 : rangeCheck 24 8 f9=true := by decide +kernel
theorem c9_32 : rangeCheck 32 2 f9=true := by decide +kernel
theorem h9 : StepInput 33 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c9_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c9_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c9_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c9_24 (by omega) (by omega)
  exact checked_range c9_32 (by omega) (by omega)
def d10 : Vec := computedFixture 6 33 10
def t10 : Vec := computedFixture 7 33 10
def s10 : Vec := computedFixture 5 33 10
def f10 : Nat→Bool := checkI 33 Data.p s9 d10 t10 s10 Data.cols
theorem c10_0 : rangeCheck 0 8 f10=true := by decide +kernel
theorem c10_8 : rangeCheck 8 8 f10=true := by decide +kernel
theorem c10_16 : rangeCheck 16 8 f10=true := by decide +kernel
theorem c10_24 : rangeCheck 24 8 f10=true := by decide +kernel
theorem c10_32 : rangeCheck 32 2 f10=true := by decide +kernel
theorem h10 : StepInput 33 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c10_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c10_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c10_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c10_24 (by omega) (by omega)
  exact checked_range c10_32 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q033R10
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q033R10.h10

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q034R10
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 34 0
def d1 : Vec := computedFixture 6 34 1
def t1 : Vec := computedFixture 7 34 1
def s1 : Vec := computedFixture 5 34 1
def f1 : Nat→Bool := checkI 34 Data.p s0 d1 t1 s1 Data.cols
theorem c1_0 : rangeCheck 0 8 f1=true := by decide +kernel
theorem c1_8 : rangeCheck 8 8 f1=true := by decide +kernel
theorem c1_16 : rangeCheck 16 8 f1=true := by decide +kernel
theorem c1_24 : rangeCheck 24 8 f1=true := by decide +kernel
theorem c1_32 : rangeCheck 32 3 f1=true := by decide +kernel
theorem h1 : StepInput 34 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c1_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c1_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c1_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c1_24 (by omega) (by omega)
  exact checked_range c1_32 (by omega) (by omega)
def d2 : Vec := computedFixture 6 34 2
def t2 : Vec := computedFixture 7 34 2
def s2 : Vec := computedFixture 5 34 2
def f2 : Nat→Bool := checkI 34 Data.p s1 d2 t2 s2 Data.cols
theorem c2_0 : rangeCheck 0 8 f2=true := by decide +kernel
theorem c2_8 : rangeCheck 8 8 f2=true := by decide +kernel
theorem c2_16 : rangeCheck 16 8 f2=true := by decide +kernel
theorem c2_24 : rangeCheck 24 8 f2=true := by decide +kernel
theorem c2_32 : rangeCheck 32 3 f2=true := by decide +kernel
theorem h2 : StepInput 34 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c2_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c2_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c2_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c2_24 (by omega) (by omega)
  exact checked_range c2_32 (by omega) (by omega)
def d3 : Vec := computedFixture 6 34 3
def t3 : Vec := computedFixture 7 34 3
def s3 : Vec := computedFixture 5 34 3
def f3 : Nat→Bool := checkI 34 Data.p s2 d3 t3 s3 Data.cols
theorem c3_0 : rangeCheck 0 8 f3=true := by decide +kernel
theorem c3_8 : rangeCheck 8 8 f3=true := by decide +kernel
theorem c3_16 : rangeCheck 16 8 f3=true := by decide +kernel
theorem c3_24 : rangeCheck 24 8 f3=true := by decide +kernel
theorem c3_32 : rangeCheck 32 3 f3=true := by decide +kernel
theorem h3 : StepInput 34 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c3_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c3_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c3_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c3_24 (by omega) (by omega)
  exact checked_range c3_32 (by omega) (by omega)
def d4 : Vec := computedFixture 6 34 4
def t4 : Vec := computedFixture 7 34 4
def s4 : Vec := computedFixture 5 34 4
def f4 : Nat→Bool := checkI 34 Data.p s3 d4 t4 s4 Data.cols
theorem c4_0 : rangeCheck 0 8 f4=true := by decide +kernel
theorem c4_8 : rangeCheck 8 8 f4=true := by decide +kernel
theorem c4_16 : rangeCheck 16 8 f4=true := by decide +kernel
theorem c4_24 : rangeCheck 24 8 f4=true := by decide +kernel
theorem c4_32 : rangeCheck 32 3 f4=true := by decide +kernel
theorem h4 : StepInput 34 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c4_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c4_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c4_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c4_24 (by omega) (by omega)
  exact checked_range c4_32 (by omega) (by omega)
def d5 : Vec := computedFixture 6 34 5
def t5 : Vec := computedFixture 7 34 5
def s5 : Vec := computedFixture 5 34 5
def f5 : Nat→Bool := checkI 34 Data.p s4 d5 t5 s5 Data.cols
theorem c5_0 : rangeCheck 0 8 f5=true := by decide +kernel
theorem c5_8 : rangeCheck 8 8 f5=true := by decide +kernel
theorem c5_16 : rangeCheck 16 8 f5=true := by decide +kernel
theorem c5_24 : rangeCheck 24 8 f5=true := by decide +kernel
theorem c5_32 : rangeCheck 32 3 f5=true := by decide +kernel
theorem h5 : StepInput 34 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c5_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c5_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c5_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c5_24 (by omega) (by omega)
  exact checked_range c5_32 (by omega) (by omega)
def d6 : Vec := computedFixture 6 34 6
def t6 : Vec := computedFixture 7 34 6
def s6 : Vec := computedFixture 5 34 6
def f6 : Nat→Bool := checkI 34 Data.p s5 d6 t6 s6 Data.cols
theorem c6_0 : rangeCheck 0 8 f6=true := by decide +kernel
theorem c6_8 : rangeCheck 8 8 f6=true := by decide +kernel
theorem c6_16 : rangeCheck 16 8 f6=true := by decide +kernel
theorem c6_24 : rangeCheck 24 8 f6=true := by decide +kernel
theorem c6_32 : rangeCheck 32 3 f6=true := by decide +kernel
theorem h6 : StepInput 34 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c6_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c6_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c6_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c6_24 (by omega) (by omega)
  exact checked_range c6_32 (by omega) (by omega)
def d7 : Vec := computedFixture 6 34 7
def t7 : Vec := computedFixture 7 34 7
def s7 : Vec := computedFixture 5 34 7
def f7 : Nat→Bool := checkI 34 Data.p s6 d7 t7 s7 Data.cols
theorem c7_0 : rangeCheck 0 8 f7=true := by decide +kernel
theorem c7_8 : rangeCheck 8 8 f7=true := by decide +kernel
theorem c7_16 : rangeCheck 16 8 f7=true := by decide +kernel
theorem c7_24 : rangeCheck 24 8 f7=true := by decide +kernel
theorem c7_32 : rangeCheck 32 3 f7=true := by decide +kernel
theorem h7 : StepInput 34 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c7_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c7_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c7_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c7_24 (by omega) (by omega)
  exact checked_range c7_32 (by omega) (by omega)
def d8 : Vec := computedFixture 6 34 8
def t8 : Vec := computedFixture 7 34 8
def s8 : Vec := computedFixture 5 34 8
def f8 : Nat→Bool := checkI 34 Data.p s7 d8 t8 s8 Data.cols
theorem c8_0 : rangeCheck 0 8 f8=true := by decide +kernel
theorem c8_8 : rangeCheck 8 8 f8=true := by decide +kernel
theorem c8_16 : rangeCheck 16 8 f8=true := by decide +kernel
theorem c8_24 : rangeCheck 24 8 f8=true := by decide +kernel
theorem c8_32 : rangeCheck 32 3 f8=true := by decide +kernel
theorem h8 : StepInput 34 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c8_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c8_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c8_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c8_24 (by omega) (by omega)
  exact checked_range c8_32 (by omega) (by omega)
def d9 : Vec := computedFixture 6 34 9
def t9 : Vec := computedFixture 7 34 9
def s9 : Vec := computedFixture 5 34 9
def f9 : Nat→Bool := checkI 34 Data.p s8 d9 t9 s9 Data.cols
theorem c9_0 : rangeCheck 0 8 f9=true := by decide +kernel
theorem c9_8 : rangeCheck 8 8 f9=true := by decide +kernel
theorem c9_16 : rangeCheck 16 8 f9=true := by decide +kernel
theorem c9_24 : rangeCheck 24 8 f9=true := by decide +kernel
theorem c9_32 : rangeCheck 32 3 f9=true := by decide +kernel
theorem h9 : StepInput 34 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c9_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c9_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c9_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c9_24 (by omega) (by omega)
  exact checked_range c9_32 (by omega) (by omega)
def d10 : Vec := computedFixture 6 34 10
def t10 : Vec := computedFixture 7 34 10
def s10 : Vec := computedFixture 5 34 10
def f10 : Nat→Bool := checkI 34 Data.p s9 d10 t10 s10 Data.cols
theorem c10_0 : rangeCheck 0 8 f10=true := by decide +kernel
theorem c10_8 : rangeCheck 8 8 f10=true := by decide +kernel
theorem c10_16 : rangeCheck 16 8 f10=true := by decide +kernel
theorem c10_24 : rangeCheck 24 8 f10=true := by decide +kernel
theorem c10_32 : rangeCheck 32 3 f10=true := by decide +kernel
theorem h10 : StepInput 34 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c10_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c10_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c10_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c10_24 (by omega) (by omega)
  exact checked_range c10_32 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q034R10
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q034R10.h10

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q035R10
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 35 0
def d1 : Vec := computedFixture 6 35 1
def t1 : Vec := computedFixture 7 35 1
def s1 : Vec := computedFixture 5 35 1
def f1 : Nat→Bool := checkI 35 Data.p s0 d1 t1 s1 Data.cols
theorem c1_0 : rangeCheck 0 8 f1=true := by decide +kernel
theorem c1_8 : rangeCheck 8 8 f1=true := by decide +kernel
theorem c1_16 : rangeCheck 16 8 f1=true := by decide +kernel
theorem c1_24 : rangeCheck 24 8 f1=true := by decide +kernel
theorem c1_32 : rangeCheck 32 4 f1=true := by decide +kernel
theorem h1 : StepInput 35 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c1_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c1_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c1_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c1_24 (by omega) (by omega)
  exact checked_range c1_32 (by omega) (by omega)
def d2 : Vec := computedFixture 6 35 2
def t2 : Vec := computedFixture 7 35 2
def s2 : Vec := computedFixture 5 35 2
def f2 : Nat→Bool := checkI 35 Data.p s1 d2 t2 s2 Data.cols
theorem c2_0 : rangeCheck 0 8 f2=true := by decide +kernel
theorem c2_8 : rangeCheck 8 8 f2=true := by decide +kernel
theorem c2_16 : rangeCheck 16 8 f2=true := by decide +kernel
theorem c2_24 : rangeCheck 24 8 f2=true := by decide +kernel
theorem c2_32 : rangeCheck 32 4 f2=true := by decide +kernel
theorem h2 : StepInput 35 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c2_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c2_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c2_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c2_24 (by omega) (by omega)
  exact checked_range c2_32 (by omega) (by omega)
def d3 : Vec := computedFixture 6 35 3
def t3 : Vec := computedFixture 7 35 3
def s3 : Vec := computedFixture 5 35 3
def f3 : Nat→Bool := checkI 35 Data.p s2 d3 t3 s3 Data.cols
theorem c3_0 : rangeCheck 0 8 f3=true := by decide +kernel
theorem c3_8 : rangeCheck 8 8 f3=true := by decide +kernel
theorem c3_16 : rangeCheck 16 8 f3=true := by decide +kernel
theorem c3_24 : rangeCheck 24 8 f3=true := by decide +kernel
theorem c3_32 : rangeCheck 32 4 f3=true := by decide +kernel
theorem h3 : StepInput 35 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c3_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c3_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c3_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c3_24 (by omega) (by omega)
  exact checked_range c3_32 (by omega) (by omega)
def d4 : Vec := computedFixture 6 35 4
def t4 : Vec := computedFixture 7 35 4
def s4 : Vec := computedFixture 5 35 4
def f4 : Nat→Bool := checkI 35 Data.p s3 d4 t4 s4 Data.cols
theorem c4_0 : rangeCheck 0 8 f4=true := by decide +kernel
theorem c4_8 : rangeCheck 8 8 f4=true := by decide +kernel
theorem c4_16 : rangeCheck 16 8 f4=true := by decide +kernel
theorem c4_24 : rangeCheck 24 8 f4=true := by decide +kernel
theorem c4_32 : rangeCheck 32 4 f4=true := by decide +kernel
theorem h4 : StepInput 35 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c4_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c4_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c4_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c4_24 (by omega) (by omega)
  exact checked_range c4_32 (by omega) (by omega)
def d5 : Vec := computedFixture 6 35 5
def t5 : Vec := computedFixture 7 35 5
def s5 : Vec := computedFixture 5 35 5
def f5 : Nat→Bool := checkI 35 Data.p s4 d5 t5 s5 Data.cols
theorem c5_0 : rangeCheck 0 8 f5=true := by decide +kernel
theorem c5_8 : rangeCheck 8 8 f5=true := by decide +kernel
theorem c5_16 : rangeCheck 16 8 f5=true := by decide +kernel
theorem c5_24 : rangeCheck 24 8 f5=true := by decide +kernel
theorem c5_32 : rangeCheck 32 4 f5=true := by decide +kernel
theorem h5 : StepInput 35 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c5_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c5_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c5_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c5_24 (by omega) (by omega)
  exact checked_range c5_32 (by omega) (by omega)
def d6 : Vec := computedFixture 6 35 6
def t6 : Vec := computedFixture 7 35 6
def s6 : Vec := computedFixture 5 35 6
def f6 : Nat→Bool := checkI 35 Data.p s5 d6 t6 s6 Data.cols
theorem c6_0 : rangeCheck 0 8 f6=true := by decide +kernel
theorem c6_8 : rangeCheck 8 8 f6=true := by decide +kernel
theorem c6_16 : rangeCheck 16 8 f6=true := by decide +kernel
theorem c6_24 : rangeCheck 24 8 f6=true := by decide +kernel
theorem c6_32 : rangeCheck 32 4 f6=true := by decide +kernel
theorem h6 : StepInput 35 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c6_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c6_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c6_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c6_24 (by omega) (by omega)
  exact checked_range c6_32 (by omega) (by omega)
def d7 : Vec := computedFixture 6 35 7
def t7 : Vec := computedFixture 7 35 7
def s7 : Vec := computedFixture 5 35 7
def f7 : Nat→Bool := checkI 35 Data.p s6 d7 t7 s7 Data.cols
theorem c7_0 : rangeCheck 0 8 f7=true := by decide +kernel
theorem c7_8 : rangeCheck 8 8 f7=true := by decide +kernel
theorem c7_16 : rangeCheck 16 8 f7=true := by decide +kernel
theorem c7_24 : rangeCheck 24 8 f7=true := by decide +kernel
theorem c7_32 : rangeCheck 32 4 f7=true := by decide +kernel
theorem h7 : StepInput 35 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c7_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c7_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c7_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c7_24 (by omega) (by omega)
  exact checked_range c7_32 (by omega) (by omega)
def d8 : Vec := computedFixture 6 35 8
def t8 : Vec := computedFixture 7 35 8
def s8 : Vec := computedFixture 5 35 8
def f8 : Nat→Bool := checkI 35 Data.p s7 d8 t8 s8 Data.cols
theorem c8_0 : rangeCheck 0 8 f8=true := by decide +kernel
theorem c8_8 : rangeCheck 8 8 f8=true := by decide +kernel
theorem c8_16 : rangeCheck 16 8 f8=true := by decide +kernel
theorem c8_24 : rangeCheck 24 8 f8=true := by decide +kernel
theorem c8_32 : rangeCheck 32 4 f8=true := by decide +kernel
theorem h8 : StepInput 35 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c8_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c8_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c8_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c8_24 (by omega) (by omega)
  exact checked_range c8_32 (by omega) (by omega)
def d9 : Vec := computedFixture 6 35 9
def t9 : Vec := computedFixture 7 35 9
def s9 : Vec := computedFixture 5 35 9
def f9 : Nat→Bool := checkI 35 Data.p s8 d9 t9 s9 Data.cols
theorem c9_0 : rangeCheck 0 8 f9=true := by decide +kernel
theorem c9_8 : rangeCheck 8 8 f9=true := by decide +kernel
theorem c9_16 : rangeCheck 16 8 f9=true := by decide +kernel
theorem c9_24 : rangeCheck 24 8 f9=true := by decide +kernel
theorem c9_32 : rangeCheck 32 4 f9=true := by decide +kernel
theorem h9 : StepInput 35 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c9_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c9_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c9_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c9_24 (by omega) (by omega)
  exact checked_range c9_32 (by omega) (by omega)
def d10 : Vec := computedFixture 6 35 10
def t10 : Vec := computedFixture 7 35 10
def s10 : Vec := computedFixture 5 35 10
def f10 : Nat→Bool := checkI 35 Data.p s9 d10 t10 s10 Data.cols
theorem c10_0 : rangeCheck 0 8 f10=true := by decide +kernel
theorem c10_8 : rangeCheck 8 8 f10=true := by decide +kernel
theorem c10_16 : rangeCheck 16 8 f10=true := by decide +kernel
theorem c10_24 : rangeCheck 24 8 f10=true := by decide +kernel
theorem c10_32 : rangeCheck 32 4 f10=true := by decide +kernel
theorem h10 : StepInput 35 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c10_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c10_8 (by omega) (by omega)
  by_cases h16 : z<24
  · exact checked_range c10_16 (by omega) (by omega)
  by_cases h24 : z<32
  · exact checked_range c10_24 (by omega) (by omega)
  exact checked_range c10_32 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q035R10
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q035R10.h10
