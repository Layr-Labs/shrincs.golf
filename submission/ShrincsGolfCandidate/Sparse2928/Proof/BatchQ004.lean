import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobals
import ShrincsGolfCandidate.Sparse2928.Proof.NumericStepCheck

set_option Elab.async false

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q016R10
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 16 0
def d1 : Vec := computedFixture 6 16 1
def t1 : Vec := computedFixture 7 16 1
def s1 : Vec := computedFixture 5 16 1
def f1 : Nat→Bool := checkI 16 Data.p s0 d1 t1 s1 Data.cols
theorem c1_0 : rangeCheck 0 8 f1=true := by decide +kernel
theorem c1_8 : rangeCheck 8 8 f1=true := by decide +kernel
theorem c1_16 : rangeCheck 16 1 f1=true := by decide +kernel
theorem h1 : StepInput 16 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c1_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c1_8 (by omega) (by omega)
  exact checked_range c1_16 (by omega) (by omega)
def d2 : Vec := computedFixture 6 16 2
def t2 : Vec := computedFixture 7 16 2
def s2 : Vec := computedFixture 5 16 2
def f2 : Nat→Bool := checkI 16 Data.p s1 d2 t2 s2 Data.cols
theorem c2_0 : rangeCheck 0 8 f2=true := by decide +kernel
theorem c2_8 : rangeCheck 8 8 f2=true := by decide +kernel
theorem c2_16 : rangeCheck 16 1 f2=true := by decide +kernel
theorem h2 : StepInput 16 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c2_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c2_8 (by omega) (by omega)
  exact checked_range c2_16 (by omega) (by omega)
def d3 : Vec := computedFixture 6 16 3
def t3 : Vec := computedFixture 7 16 3
def s3 : Vec := computedFixture 5 16 3
def f3 : Nat→Bool := checkI 16 Data.p s2 d3 t3 s3 Data.cols
theorem c3_0 : rangeCheck 0 8 f3=true := by decide +kernel
theorem c3_8 : rangeCheck 8 8 f3=true := by decide +kernel
theorem c3_16 : rangeCheck 16 1 f3=true := by decide +kernel
theorem h3 : StepInput 16 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c3_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c3_8 (by omega) (by omega)
  exact checked_range c3_16 (by omega) (by omega)
def d4 : Vec := computedFixture 6 16 4
def t4 : Vec := computedFixture 7 16 4
def s4 : Vec := computedFixture 5 16 4
def f4 : Nat→Bool := checkI 16 Data.p s3 d4 t4 s4 Data.cols
theorem c4_0 : rangeCheck 0 8 f4=true := by decide +kernel
theorem c4_8 : rangeCheck 8 8 f4=true := by decide +kernel
theorem c4_16 : rangeCheck 16 1 f4=true := by decide +kernel
theorem h4 : StepInput 16 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c4_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c4_8 (by omega) (by omega)
  exact checked_range c4_16 (by omega) (by omega)
def d5 : Vec := computedFixture 6 16 5
def t5 : Vec := computedFixture 7 16 5
def s5 : Vec := computedFixture 5 16 5
def f5 : Nat→Bool := checkI 16 Data.p s4 d5 t5 s5 Data.cols
theorem c5_0 : rangeCheck 0 8 f5=true := by decide +kernel
theorem c5_8 : rangeCheck 8 8 f5=true := by decide +kernel
theorem c5_16 : rangeCheck 16 1 f5=true := by decide +kernel
theorem h5 : StepInput 16 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c5_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c5_8 (by omega) (by omega)
  exact checked_range c5_16 (by omega) (by omega)
def d6 : Vec := computedFixture 6 16 6
def t6 : Vec := computedFixture 7 16 6
def s6 : Vec := computedFixture 5 16 6
def f6 : Nat→Bool := checkI 16 Data.p s5 d6 t6 s6 Data.cols
theorem c6_0 : rangeCheck 0 8 f6=true := by decide +kernel
theorem c6_8 : rangeCheck 8 8 f6=true := by decide +kernel
theorem c6_16 : rangeCheck 16 1 f6=true := by decide +kernel
theorem h6 : StepInput 16 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c6_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c6_8 (by omega) (by omega)
  exact checked_range c6_16 (by omega) (by omega)
def d7 : Vec := computedFixture 6 16 7
def t7 : Vec := computedFixture 7 16 7
def s7 : Vec := computedFixture 5 16 7
def f7 : Nat→Bool := checkI 16 Data.p s6 d7 t7 s7 Data.cols
theorem c7_0 : rangeCheck 0 8 f7=true := by decide +kernel
theorem c7_8 : rangeCheck 8 8 f7=true := by decide +kernel
theorem c7_16 : rangeCheck 16 1 f7=true := by decide +kernel
theorem h7 : StepInput 16 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c7_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c7_8 (by omega) (by omega)
  exact checked_range c7_16 (by omega) (by omega)
def d8 : Vec := computedFixture 6 16 8
def t8 : Vec := computedFixture 7 16 8
def s8 : Vec := computedFixture 5 16 8
def f8 : Nat→Bool := checkI 16 Data.p s7 d8 t8 s8 Data.cols
theorem c8_0 : rangeCheck 0 8 f8=true := by decide +kernel
theorem c8_8 : rangeCheck 8 8 f8=true := by decide +kernel
theorem c8_16 : rangeCheck 16 1 f8=true := by decide +kernel
theorem h8 : StepInput 16 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c8_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c8_8 (by omega) (by omega)
  exact checked_range c8_16 (by omega) (by omega)
def d9 : Vec := computedFixture 6 16 9
def t9 : Vec := computedFixture 7 16 9
def s9 : Vec := computedFixture 5 16 9
def f9 : Nat→Bool := checkI 16 Data.p s8 d9 t9 s9 Data.cols
theorem c9_0 : rangeCheck 0 8 f9=true := by decide +kernel
theorem c9_8 : rangeCheck 8 8 f9=true := by decide +kernel
theorem c9_16 : rangeCheck 16 1 f9=true := by decide +kernel
theorem h9 : StepInput 16 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c9_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c9_8 (by omega) (by omega)
  exact checked_range c9_16 (by omega) (by omega)
def d10 : Vec := computedFixture 6 16 10
def t10 : Vec := computedFixture 7 16 10
def s10 : Vec := computedFixture 5 16 10
def f10 : Nat→Bool := checkI 16 Data.p s9 d10 t10 s10 Data.cols
theorem c10_0 : rangeCheck 0 8 f10=true := by decide +kernel
theorem c10_8 : rangeCheck 8 8 f10=true := by decide +kernel
theorem c10_16 : rangeCheck 16 1 f10=true := by decide +kernel
theorem h10 : StepInput 16 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c10_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c10_8 (by omega) (by omega)
  exact checked_range c10_16 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q016R10
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q016R10.h10

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q017R10
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 17 0
def d1 : Vec := computedFixture 6 17 1
def t1 : Vec := computedFixture 7 17 1
def s1 : Vec := computedFixture 5 17 1
def f1 : Nat→Bool := checkI 17 Data.p s0 d1 t1 s1 Data.cols
theorem c1_0 : rangeCheck 0 8 f1=true := by decide +kernel
theorem c1_8 : rangeCheck 8 8 f1=true := by decide +kernel
theorem c1_16 : rangeCheck 16 2 f1=true := by decide +kernel
theorem h1 : StepInput 17 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c1_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c1_8 (by omega) (by omega)
  exact checked_range c1_16 (by omega) (by omega)
def d2 : Vec := computedFixture 6 17 2
def t2 : Vec := computedFixture 7 17 2
def s2 : Vec := computedFixture 5 17 2
def f2 : Nat→Bool := checkI 17 Data.p s1 d2 t2 s2 Data.cols
theorem c2_0 : rangeCheck 0 8 f2=true := by decide +kernel
theorem c2_8 : rangeCheck 8 8 f2=true := by decide +kernel
theorem c2_16 : rangeCheck 16 2 f2=true := by decide +kernel
theorem h2 : StepInput 17 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c2_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c2_8 (by omega) (by omega)
  exact checked_range c2_16 (by omega) (by omega)
def d3 : Vec := computedFixture 6 17 3
def t3 : Vec := computedFixture 7 17 3
def s3 : Vec := computedFixture 5 17 3
def f3 : Nat→Bool := checkI 17 Data.p s2 d3 t3 s3 Data.cols
theorem c3_0 : rangeCheck 0 8 f3=true := by decide +kernel
theorem c3_8 : rangeCheck 8 8 f3=true := by decide +kernel
theorem c3_16 : rangeCheck 16 2 f3=true := by decide +kernel
theorem h3 : StepInput 17 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c3_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c3_8 (by omega) (by omega)
  exact checked_range c3_16 (by omega) (by omega)
def d4 : Vec := computedFixture 6 17 4
def t4 : Vec := computedFixture 7 17 4
def s4 : Vec := computedFixture 5 17 4
def f4 : Nat→Bool := checkI 17 Data.p s3 d4 t4 s4 Data.cols
theorem c4_0 : rangeCheck 0 8 f4=true := by decide +kernel
theorem c4_8 : rangeCheck 8 8 f4=true := by decide +kernel
theorem c4_16 : rangeCheck 16 2 f4=true := by decide +kernel
theorem h4 : StepInput 17 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c4_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c4_8 (by omega) (by omega)
  exact checked_range c4_16 (by omega) (by omega)
def d5 : Vec := computedFixture 6 17 5
def t5 : Vec := computedFixture 7 17 5
def s5 : Vec := computedFixture 5 17 5
def f5 : Nat→Bool := checkI 17 Data.p s4 d5 t5 s5 Data.cols
theorem c5_0 : rangeCheck 0 8 f5=true := by decide +kernel
theorem c5_8 : rangeCheck 8 8 f5=true := by decide +kernel
theorem c5_16 : rangeCheck 16 2 f5=true := by decide +kernel
theorem h5 : StepInput 17 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c5_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c5_8 (by omega) (by omega)
  exact checked_range c5_16 (by omega) (by omega)
def d6 : Vec := computedFixture 6 17 6
def t6 : Vec := computedFixture 7 17 6
def s6 : Vec := computedFixture 5 17 6
def f6 : Nat→Bool := checkI 17 Data.p s5 d6 t6 s6 Data.cols
theorem c6_0 : rangeCheck 0 8 f6=true := by decide +kernel
theorem c6_8 : rangeCheck 8 8 f6=true := by decide +kernel
theorem c6_16 : rangeCheck 16 2 f6=true := by decide +kernel
theorem h6 : StepInput 17 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c6_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c6_8 (by omega) (by omega)
  exact checked_range c6_16 (by omega) (by omega)
def d7 : Vec := computedFixture 6 17 7
def t7 : Vec := computedFixture 7 17 7
def s7 : Vec := computedFixture 5 17 7
def f7 : Nat→Bool := checkI 17 Data.p s6 d7 t7 s7 Data.cols
theorem c7_0 : rangeCheck 0 8 f7=true := by decide +kernel
theorem c7_8 : rangeCheck 8 8 f7=true := by decide +kernel
theorem c7_16 : rangeCheck 16 2 f7=true := by decide +kernel
theorem h7 : StepInput 17 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c7_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c7_8 (by omega) (by omega)
  exact checked_range c7_16 (by omega) (by omega)
def d8 : Vec := computedFixture 6 17 8
def t8 : Vec := computedFixture 7 17 8
def s8 : Vec := computedFixture 5 17 8
def f8 : Nat→Bool := checkI 17 Data.p s7 d8 t8 s8 Data.cols
theorem c8_0 : rangeCheck 0 8 f8=true := by decide +kernel
theorem c8_8 : rangeCheck 8 8 f8=true := by decide +kernel
theorem c8_16 : rangeCheck 16 2 f8=true := by decide +kernel
theorem h8 : StepInput 17 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c8_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c8_8 (by omega) (by omega)
  exact checked_range c8_16 (by omega) (by omega)
def d9 : Vec := computedFixture 6 17 9
def t9 : Vec := computedFixture 7 17 9
def s9 : Vec := computedFixture 5 17 9
def f9 : Nat→Bool := checkI 17 Data.p s8 d9 t9 s9 Data.cols
theorem c9_0 : rangeCheck 0 8 f9=true := by decide +kernel
theorem c9_8 : rangeCheck 8 8 f9=true := by decide +kernel
theorem c9_16 : rangeCheck 16 2 f9=true := by decide +kernel
theorem h9 : StepInput 17 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c9_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c9_8 (by omega) (by omega)
  exact checked_range c9_16 (by omega) (by omega)
def d10 : Vec := computedFixture 6 17 10
def t10 : Vec := computedFixture 7 17 10
def s10 : Vec := computedFixture 5 17 10
def f10 : Nat→Bool := checkI 17 Data.p s9 d10 t10 s10 Data.cols
theorem c10_0 : rangeCheck 0 8 f10=true := by decide +kernel
theorem c10_8 : rangeCheck 8 8 f10=true := by decide +kernel
theorem c10_16 : rangeCheck 16 2 f10=true := by decide +kernel
theorem h10 : StepInput 17 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c10_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c10_8 (by omega) (by omega)
  exact checked_range c10_16 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q017R10
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q017R10.h10

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q018R10
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 18 0
def d1 : Vec := computedFixture 6 18 1
def t1 : Vec := computedFixture 7 18 1
def s1 : Vec := computedFixture 5 18 1
def f1 : Nat→Bool := checkI 18 Data.p s0 d1 t1 s1 Data.cols
theorem c1_0 : rangeCheck 0 8 f1=true := by decide +kernel
theorem c1_8 : rangeCheck 8 8 f1=true := by decide +kernel
theorem c1_16 : rangeCheck 16 3 f1=true := by decide +kernel
theorem h1 : StepInput 18 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c1_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c1_8 (by omega) (by omega)
  exact checked_range c1_16 (by omega) (by omega)
def d2 : Vec := computedFixture 6 18 2
def t2 : Vec := computedFixture 7 18 2
def s2 : Vec := computedFixture 5 18 2
def f2 : Nat→Bool := checkI 18 Data.p s1 d2 t2 s2 Data.cols
theorem c2_0 : rangeCheck 0 8 f2=true := by decide +kernel
theorem c2_8 : rangeCheck 8 8 f2=true := by decide +kernel
theorem c2_16 : rangeCheck 16 3 f2=true := by decide +kernel
theorem h2 : StepInput 18 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c2_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c2_8 (by omega) (by omega)
  exact checked_range c2_16 (by omega) (by omega)
def d3 : Vec := computedFixture 6 18 3
def t3 : Vec := computedFixture 7 18 3
def s3 : Vec := computedFixture 5 18 3
def f3 : Nat→Bool := checkI 18 Data.p s2 d3 t3 s3 Data.cols
theorem c3_0 : rangeCheck 0 8 f3=true := by decide +kernel
theorem c3_8 : rangeCheck 8 8 f3=true := by decide +kernel
theorem c3_16 : rangeCheck 16 3 f3=true := by decide +kernel
theorem h3 : StepInput 18 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c3_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c3_8 (by omega) (by omega)
  exact checked_range c3_16 (by omega) (by omega)
def d4 : Vec := computedFixture 6 18 4
def t4 : Vec := computedFixture 7 18 4
def s4 : Vec := computedFixture 5 18 4
def f4 : Nat→Bool := checkI 18 Data.p s3 d4 t4 s4 Data.cols
theorem c4_0 : rangeCheck 0 8 f4=true := by decide +kernel
theorem c4_8 : rangeCheck 8 8 f4=true := by decide +kernel
theorem c4_16 : rangeCheck 16 3 f4=true := by decide +kernel
theorem h4 : StepInput 18 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c4_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c4_8 (by omega) (by omega)
  exact checked_range c4_16 (by omega) (by omega)
def d5 : Vec := computedFixture 6 18 5
def t5 : Vec := computedFixture 7 18 5
def s5 : Vec := computedFixture 5 18 5
def f5 : Nat→Bool := checkI 18 Data.p s4 d5 t5 s5 Data.cols
theorem c5_0 : rangeCheck 0 8 f5=true := by decide +kernel
theorem c5_8 : rangeCheck 8 8 f5=true := by decide +kernel
theorem c5_16 : rangeCheck 16 3 f5=true := by decide +kernel
theorem h5 : StepInput 18 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c5_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c5_8 (by omega) (by omega)
  exact checked_range c5_16 (by omega) (by omega)
def d6 : Vec := computedFixture 6 18 6
def t6 : Vec := computedFixture 7 18 6
def s6 : Vec := computedFixture 5 18 6
def f6 : Nat→Bool := checkI 18 Data.p s5 d6 t6 s6 Data.cols
theorem c6_0 : rangeCheck 0 8 f6=true := by decide +kernel
theorem c6_8 : rangeCheck 8 8 f6=true := by decide +kernel
theorem c6_16 : rangeCheck 16 3 f6=true := by decide +kernel
theorem h6 : StepInput 18 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c6_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c6_8 (by omega) (by omega)
  exact checked_range c6_16 (by omega) (by omega)
def d7 : Vec := computedFixture 6 18 7
def t7 : Vec := computedFixture 7 18 7
def s7 : Vec := computedFixture 5 18 7
def f7 : Nat→Bool := checkI 18 Data.p s6 d7 t7 s7 Data.cols
theorem c7_0 : rangeCheck 0 8 f7=true := by decide +kernel
theorem c7_8 : rangeCheck 8 8 f7=true := by decide +kernel
theorem c7_16 : rangeCheck 16 3 f7=true := by decide +kernel
theorem h7 : StepInput 18 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c7_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c7_8 (by omega) (by omega)
  exact checked_range c7_16 (by omega) (by omega)
def d8 : Vec := computedFixture 6 18 8
def t8 : Vec := computedFixture 7 18 8
def s8 : Vec := computedFixture 5 18 8
def f8 : Nat→Bool := checkI 18 Data.p s7 d8 t8 s8 Data.cols
theorem c8_0 : rangeCheck 0 8 f8=true := by decide +kernel
theorem c8_8 : rangeCheck 8 8 f8=true := by decide +kernel
theorem c8_16 : rangeCheck 16 3 f8=true := by decide +kernel
theorem h8 : StepInput 18 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c8_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c8_8 (by omega) (by omega)
  exact checked_range c8_16 (by omega) (by omega)
def d9 : Vec := computedFixture 6 18 9
def t9 : Vec := computedFixture 7 18 9
def s9 : Vec := computedFixture 5 18 9
def f9 : Nat→Bool := checkI 18 Data.p s8 d9 t9 s9 Data.cols
theorem c9_0 : rangeCheck 0 8 f9=true := by decide +kernel
theorem c9_8 : rangeCheck 8 8 f9=true := by decide +kernel
theorem c9_16 : rangeCheck 16 3 f9=true := by decide +kernel
theorem h9 : StepInput 18 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c9_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c9_8 (by omega) (by omega)
  exact checked_range c9_16 (by omega) (by omega)
def d10 : Vec := computedFixture 6 18 10
def t10 : Vec := computedFixture 7 18 10
def s10 : Vec := computedFixture 5 18 10
def f10 : Nat→Bool := checkI 18 Data.p s9 d10 t10 s10 Data.cols
theorem c10_0 : rangeCheck 0 8 f10=true := by decide +kernel
theorem c10_8 : rangeCheck 8 8 f10=true := by decide +kernel
theorem c10_16 : rangeCheck 16 3 f10=true := by decide +kernel
theorem h10 : StepInput 18 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c10_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c10_8 (by omega) (by omega)
  exact checked_range c10_16 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q018R10
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q018R10.h10

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q019R10
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 19 0
def d1 : Vec := computedFixture 6 19 1
def t1 : Vec := computedFixture 7 19 1
def s1 : Vec := computedFixture 5 19 1
def f1 : Nat→Bool := checkI 19 Data.p s0 d1 t1 s1 Data.cols
theorem c1_0 : rangeCheck 0 8 f1=true := by decide +kernel
theorem c1_8 : rangeCheck 8 8 f1=true := by decide +kernel
theorem c1_16 : rangeCheck 16 4 f1=true := by decide +kernel
theorem h1 : StepInput 19 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c1_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c1_8 (by omega) (by omega)
  exact checked_range c1_16 (by omega) (by omega)
def d2 : Vec := computedFixture 6 19 2
def t2 : Vec := computedFixture 7 19 2
def s2 : Vec := computedFixture 5 19 2
def f2 : Nat→Bool := checkI 19 Data.p s1 d2 t2 s2 Data.cols
theorem c2_0 : rangeCheck 0 8 f2=true := by decide +kernel
theorem c2_8 : rangeCheck 8 8 f2=true := by decide +kernel
theorem c2_16 : rangeCheck 16 4 f2=true := by decide +kernel
theorem h2 : StepInput 19 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c2_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c2_8 (by omega) (by omega)
  exact checked_range c2_16 (by omega) (by omega)
def d3 : Vec := computedFixture 6 19 3
def t3 : Vec := computedFixture 7 19 3
def s3 : Vec := computedFixture 5 19 3
def f3 : Nat→Bool := checkI 19 Data.p s2 d3 t3 s3 Data.cols
theorem c3_0 : rangeCheck 0 8 f3=true := by decide +kernel
theorem c3_8 : rangeCheck 8 8 f3=true := by decide +kernel
theorem c3_16 : rangeCheck 16 4 f3=true := by decide +kernel
theorem h3 : StepInput 19 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c3_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c3_8 (by omega) (by omega)
  exact checked_range c3_16 (by omega) (by omega)
def d4 : Vec := computedFixture 6 19 4
def t4 : Vec := computedFixture 7 19 4
def s4 : Vec := computedFixture 5 19 4
def f4 : Nat→Bool := checkI 19 Data.p s3 d4 t4 s4 Data.cols
theorem c4_0 : rangeCheck 0 8 f4=true := by decide +kernel
theorem c4_8 : rangeCheck 8 8 f4=true := by decide +kernel
theorem c4_16 : rangeCheck 16 4 f4=true := by decide +kernel
theorem h4 : StepInput 19 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c4_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c4_8 (by omega) (by omega)
  exact checked_range c4_16 (by omega) (by omega)
def d5 : Vec := computedFixture 6 19 5
def t5 : Vec := computedFixture 7 19 5
def s5 : Vec := computedFixture 5 19 5
def f5 : Nat→Bool := checkI 19 Data.p s4 d5 t5 s5 Data.cols
theorem c5_0 : rangeCheck 0 8 f5=true := by decide +kernel
theorem c5_8 : rangeCheck 8 8 f5=true := by decide +kernel
theorem c5_16 : rangeCheck 16 4 f5=true := by decide +kernel
theorem h5 : StepInput 19 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c5_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c5_8 (by omega) (by omega)
  exact checked_range c5_16 (by omega) (by omega)
def d6 : Vec := computedFixture 6 19 6
def t6 : Vec := computedFixture 7 19 6
def s6 : Vec := computedFixture 5 19 6
def f6 : Nat→Bool := checkI 19 Data.p s5 d6 t6 s6 Data.cols
theorem c6_0 : rangeCheck 0 8 f6=true := by decide +kernel
theorem c6_8 : rangeCheck 8 8 f6=true := by decide +kernel
theorem c6_16 : rangeCheck 16 4 f6=true := by decide +kernel
theorem h6 : StepInput 19 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c6_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c6_8 (by omega) (by omega)
  exact checked_range c6_16 (by omega) (by omega)
def d7 : Vec := computedFixture 6 19 7
def t7 : Vec := computedFixture 7 19 7
def s7 : Vec := computedFixture 5 19 7
def f7 : Nat→Bool := checkI 19 Data.p s6 d7 t7 s7 Data.cols
theorem c7_0 : rangeCheck 0 8 f7=true := by decide +kernel
theorem c7_8 : rangeCheck 8 8 f7=true := by decide +kernel
theorem c7_16 : rangeCheck 16 4 f7=true := by decide +kernel
theorem h7 : StepInput 19 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c7_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c7_8 (by omega) (by omega)
  exact checked_range c7_16 (by omega) (by omega)
def d8 : Vec := computedFixture 6 19 8
def t8 : Vec := computedFixture 7 19 8
def s8 : Vec := computedFixture 5 19 8
def f8 : Nat→Bool := checkI 19 Data.p s7 d8 t8 s8 Data.cols
theorem c8_0 : rangeCheck 0 8 f8=true := by decide +kernel
theorem c8_8 : rangeCheck 8 8 f8=true := by decide +kernel
theorem c8_16 : rangeCheck 16 4 f8=true := by decide +kernel
theorem h8 : StepInput 19 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c8_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c8_8 (by omega) (by omega)
  exact checked_range c8_16 (by omega) (by omega)
def d9 : Vec := computedFixture 6 19 9
def t9 : Vec := computedFixture 7 19 9
def s9 : Vec := computedFixture 5 19 9
def f9 : Nat→Bool := checkI 19 Data.p s8 d9 t9 s9 Data.cols
theorem c9_0 : rangeCheck 0 8 f9=true := by decide +kernel
theorem c9_8 : rangeCheck 8 8 f9=true := by decide +kernel
theorem c9_16 : rangeCheck 16 4 f9=true := by decide +kernel
theorem h9 : StepInput 19 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c9_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c9_8 (by omega) (by omega)
  exact checked_range c9_16 (by omega) (by omega)
def d10 : Vec := computedFixture 6 19 10
def t10 : Vec := computedFixture 7 19 10
def s10 : Vec := computedFixture 5 19 10
def f10 : Nat→Bool := checkI 19 Data.p s9 d10 t10 s10 Data.cols
theorem c10_0 : rangeCheck 0 8 f10=true := by decide +kernel
theorem c10_8 : rangeCheck 8 8 f10=true := by decide +kernel
theorem c10_16 : rangeCheck 16 4 f10=true := by decide +kernel
theorem h10 : StepInput 19 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c10_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c10_8 (by omega) (by omega)
  exact checked_range c10_16 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q019R10
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q019R10.h10
