import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobals
import ShrincsGolfCandidate.Sparse2928.Proof.NumericStepCheck

set_option Elab.async false

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q020R10
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 20 0
def d1 : Vec := computedFixture 6 20 1
def t1 : Vec := computedFixture 7 20 1
def s1 : Vec := computedFixture 5 20 1
def f1 : Nat→Bool := checkI 20 Data.p s0 d1 t1 s1 Data.cols
theorem c1_0 : rangeCheck 0 8 f1=true := by decide +kernel
theorem c1_8 : rangeCheck 8 8 f1=true := by decide +kernel
theorem c1_16 : rangeCheck 16 5 f1=true := by decide +kernel
theorem h1 : StepInput 20 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c1_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c1_8 (by omega) (by omega)
  exact checked_range c1_16 (by omega) (by omega)
def d2 : Vec := computedFixture 6 20 2
def t2 : Vec := computedFixture 7 20 2
def s2 : Vec := computedFixture 5 20 2
def f2 : Nat→Bool := checkI 20 Data.p s1 d2 t2 s2 Data.cols
theorem c2_0 : rangeCheck 0 8 f2=true := by decide +kernel
theorem c2_8 : rangeCheck 8 8 f2=true := by decide +kernel
theorem c2_16 : rangeCheck 16 5 f2=true := by decide +kernel
theorem h2 : StepInput 20 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c2_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c2_8 (by omega) (by omega)
  exact checked_range c2_16 (by omega) (by omega)
def d3 : Vec := computedFixture 6 20 3
def t3 : Vec := computedFixture 7 20 3
def s3 : Vec := computedFixture 5 20 3
def f3 : Nat→Bool := checkI 20 Data.p s2 d3 t3 s3 Data.cols
theorem c3_0 : rangeCheck 0 8 f3=true := by decide +kernel
theorem c3_8 : rangeCheck 8 8 f3=true := by decide +kernel
theorem c3_16 : rangeCheck 16 5 f3=true := by decide +kernel
theorem h3 : StepInput 20 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c3_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c3_8 (by omega) (by omega)
  exact checked_range c3_16 (by omega) (by omega)
def d4 : Vec := computedFixture 6 20 4
def t4 : Vec := computedFixture 7 20 4
def s4 : Vec := computedFixture 5 20 4
def f4 : Nat→Bool := checkI 20 Data.p s3 d4 t4 s4 Data.cols
theorem c4_0 : rangeCheck 0 8 f4=true := by decide +kernel
theorem c4_8 : rangeCheck 8 8 f4=true := by decide +kernel
theorem c4_16 : rangeCheck 16 5 f4=true := by decide +kernel
theorem h4 : StepInput 20 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c4_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c4_8 (by omega) (by omega)
  exact checked_range c4_16 (by omega) (by omega)
def d5 : Vec := computedFixture 6 20 5
def t5 : Vec := computedFixture 7 20 5
def s5 : Vec := computedFixture 5 20 5
def f5 : Nat→Bool := checkI 20 Data.p s4 d5 t5 s5 Data.cols
theorem c5_0 : rangeCheck 0 8 f5=true := by decide +kernel
theorem c5_8 : rangeCheck 8 8 f5=true := by decide +kernel
theorem c5_16 : rangeCheck 16 5 f5=true := by decide +kernel
theorem h5 : StepInput 20 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c5_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c5_8 (by omega) (by omega)
  exact checked_range c5_16 (by omega) (by omega)
def d6 : Vec := computedFixture 6 20 6
def t6 : Vec := computedFixture 7 20 6
def s6 : Vec := computedFixture 5 20 6
def f6 : Nat→Bool := checkI 20 Data.p s5 d6 t6 s6 Data.cols
theorem c6_0 : rangeCheck 0 8 f6=true := by decide +kernel
theorem c6_8 : rangeCheck 8 8 f6=true := by decide +kernel
theorem c6_16 : rangeCheck 16 5 f6=true := by decide +kernel
theorem h6 : StepInput 20 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c6_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c6_8 (by omega) (by omega)
  exact checked_range c6_16 (by omega) (by omega)
def d7 : Vec := computedFixture 6 20 7
def t7 : Vec := computedFixture 7 20 7
def s7 : Vec := computedFixture 5 20 7
def f7 : Nat→Bool := checkI 20 Data.p s6 d7 t7 s7 Data.cols
theorem c7_0 : rangeCheck 0 8 f7=true := by decide +kernel
theorem c7_8 : rangeCheck 8 8 f7=true := by decide +kernel
theorem c7_16 : rangeCheck 16 5 f7=true := by decide +kernel
theorem h7 : StepInput 20 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c7_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c7_8 (by omega) (by omega)
  exact checked_range c7_16 (by omega) (by omega)
def d8 : Vec := computedFixture 6 20 8
def t8 : Vec := computedFixture 7 20 8
def s8 : Vec := computedFixture 5 20 8
def f8 : Nat→Bool := checkI 20 Data.p s7 d8 t8 s8 Data.cols
theorem c8_0 : rangeCheck 0 8 f8=true := by decide +kernel
theorem c8_8 : rangeCheck 8 8 f8=true := by decide +kernel
theorem c8_16 : rangeCheck 16 5 f8=true := by decide +kernel
theorem h8 : StepInput 20 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c8_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c8_8 (by omega) (by omega)
  exact checked_range c8_16 (by omega) (by omega)
def d9 : Vec := computedFixture 6 20 9
def t9 : Vec := computedFixture 7 20 9
def s9 : Vec := computedFixture 5 20 9
def f9 : Nat→Bool := checkI 20 Data.p s8 d9 t9 s9 Data.cols
theorem c9_0 : rangeCheck 0 8 f9=true := by decide +kernel
theorem c9_8 : rangeCheck 8 8 f9=true := by decide +kernel
theorem c9_16 : rangeCheck 16 5 f9=true := by decide +kernel
theorem h9 : StepInput 20 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c9_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c9_8 (by omega) (by omega)
  exact checked_range c9_16 (by omega) (by omega)
def d10 : Vec := computedFixture 6 20 10
def t10 : Vec := computedFixture 7 20 10
def s10 : Vec := computedFixture 5 20 10
def f10 : Nat→Bool := checkI 20 Data.p s9 d10 t10 s10 Data.cols
theorem c10_0 : rangeCheck 0 8 f10=true := by decide +kernel
theorem c10_8 : rangeCheck 8 8 f10=true := by decide +kernel
theorem c10_16 : rangeCheck 16 5 f10=true := by decide +kernel
theorem h10 : StepInput 20 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c10_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c10_8 (by omega) (by omega)
  exact checked_range c10_16 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q020R10
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q020R10.h10

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q021R10
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 21 0
def d1 : Vec := computedFixture 6 21 1
def t1 : Vec := computedFixture 7 21 1
def s1 : Vec := computedFixture 5 21 1
def f1 : Nat→Bool := checkI 21 Data.p s0 d1 t1 s1 Data.cols
theorem c1_0 : rangeCheck 0 8 f1=true := by decide +kernel
theorem c1_8 : rangeCheck 8 8 f1=true := by decide +kernel
theorem c1_16 : rangeCheck 16 6 f1=true := by decide +kernel
theorem h1 : StepInput 21 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c1_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c1_8 (by omega) (by omega)
  exact checked_range c1_16 (by omega) (by omega)
def d2 : Vec := computedFixture 6 21 2
def t2 : Vec := computedFixture 7 21 2
def s2 : Vec := computedFixture 5 21 2
def f2 : Nat→Bool := checkI 21 Data.p s1 d2 t2 s2 Data.cols
theorem c2_0 : rangeCheck 0 8 f2=true := by decide +kernel
theorem c2_8 : rangeCheck 8 8 f2=true := by decide +kernel
theorem c2_16 : rangeCheck 16 6 f2=true := by decide +kernel
theorem h2 : StepInput 21 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c2_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c2_8 (by omega) (by omega)
  exact checked_range c2_16 (by omega) (by omega)
def d3 : Vec := computedFixture 6 21 3
def t3 : Vec := computedFixture 7 21 3
def s3 : Vec := computedFixture 5 21 3
def f3 : Nat→Bool := checkI 21 Data.p s2 d3 t3 s3 Data.cols
theorem c3_0 : rangeCheck 0 8 f3=true := by decide +kernel
theorem c3_8 : rangeCheck 8 8 f3=true := by decide +kernel
theorem c3_16 : rangeCheck 16 6 f3=true := by decide +kernel
theorem h3 : StepInput 21 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c3_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c3_8 (by omega) (by omega)
  exact checked_range c3_16 (by omega) (by omega)
def d4 : Vec := computedFixture 6 21 4
def t4 : Vec := computedFixture 7 21 4
def s4 : Vec := computedFixture 5 21 4
def f4 : Nat→Bool := checkI 21 Data.p s3 d4 t4 s4 Data.cols
theorem c4_0 : rangeCheck 0 8 f4=true := by decide +kernel
theorem c4_8 : rangeCheck 8 8 f4=true := by decide +kernel
theorem c4_16 : rangeCheck 16 6 f4=true := by decide +kernel
theorem h4 : StepInput 21 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c4_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c4_8 (by omega) (by omega)
  exact checked_range c4_16 (by omega) (by omega)
def d5 : Vec := computedFixture 6 21 5
def t5 : Vec := computedFixture 7 21 5
def s5 : Vec := computedFixture 5 21 5
def f5 : Nat→Bool := checkI 21 Data.p s4 d5 t5 s5 Data.cols
theorem c5_0 : rangeCheck 0 8 f5=true := by decide +kernel
theorem c5_8 : rangeCheck 8 8 f5=true := by decide +kernel
theorem c5_16 : rangeCheck 16 6 f5=true := by decide +kernel
theorem h5 : StepInput 21 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c5_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c5_8 (by omega) (by omega)
  exact checked_range c5_16 (by omega) (by omega)
def d6 : Vec := computedFixture 6 21 6
def t6 : Vec := computedFixture 7 21 6
def s6 : Vec := computedFixture 5 21 6
def f6 : Nat→Bool := checkI 21 Data.p s5 d6 t6 s6 Data.cols
theorem c6_0 : rangeCheck 0 8 f6=true := by decide +kernel
theorem c6_8 : rangeCheck 8 8 f6=true := by decide +kernel
theorem c6_16 : rangeCheck 16 6 f6=true := by decide +kernel
theorem h6 : StepInput 21 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c6_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c6_8 (by omega) (by omega)
  exact checked_range c6_16 (by omega) (by omega)
def d7 : Vec := computedFixture 6 21 7
def t7 : Vec := computedFixture 7 21 7
def s7 : Vec := computedFixture 5 21 7
def f7 : Nat→Bool := checkI 21 Data.p s6 d7 t7 s7 Data.cols
theorem c7_0 : rangeCheck 0 8 f7=true := by decide +kernel
theorem c7_8 : rangeCheck 8 8 f7=true := by decide +kernel
theorem c7_16 : rangeCheck 16 6 f7=true := by decide +kernel
theorem h7 : StepInput 21 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c7_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c7_8 (by omega) (by omega)
  exact checked_range c7_16 (by omega) (by omega)
def d8 : Vec := computedFixture 6 21 8
def t8 : Vec := computedFixture 7 21 8
def s8 : Vec := computedFixture 5 21 8
def f8 : Nat→Bool := checkI 21 Data.p s7 d8 t8 s8 Data.cols
theorem c8_0 : rangeCheck 0 8 f8=true := by decide +kernel
theorem c8_8 : rangeCheck 8 8 f8=true := by decide +kernel
theorem c8_16 : rangeCheck 16 6 f8=true := by decide +kernel
theorem h8 : StepInput 21 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c8_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c8_8 (by omega) (by omega)
  exact checked_range c8_16 (by omega) (by omega)
def d9 : Vec := computedFixture 6 21 9
def t9 : Vec := computedFixture 7 21 9
def s9 : Vec := computedFixture 5 21 9
def f9 : Nat→Bool := checkI 21 Data.p s8 d9 t9 s9 Data.cols
theorem c9_0 : rangeCheck 0 8 f9=true := by decide +kernel
theorem c9_8 : rangeCheck 8 8 f9=true := by decide +kernel
theorem c9_16 : rangeCheck 16 6 f9=true := by decide +kernel
theorem h9 : StepInput 21 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c9_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c9_8 (by omega) (by omega)
  exact checked_range c9_16 (by omega) (by omega)
def d10 : Vec := computedFixture 6 21 10
def t10 : Vec := computedFixture 7 21 10
def s10 : Vec := computedFixture 5 21 10
def f10 : Nat→Bool := checkI 21 Data.p s9 d10 t10 s10 Data.cols
theorem c10_0 : rangeCheck 0 8 f10=true := by decide +kernel
theorem c10_8 : rangeCheck 8 8 f10=true := by decide +kernel
theorem c10_16 : rangeCheck 16 6 f10=true := by decide +kernel
theorem h10 : StepInput 21 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c10_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c10_8 (by omega) (by omega)
  exact checked_range c10_16 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q021R10
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q021R10.h10

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q022R10
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 22 0
def d1 : Vec := computedFixture 6 22 1
def t1 : Vec := computedFixture 7 22 1
def s1 : Vec := computedFixture 5 22 1
def f1 : Nat→Bool := checkI 22 Data.p s0 d1 t1 s1 Data.cols
theorem c1_0 : rangeCheck 0 8 f1=true := by decide +kernel
theorem c1_8 : rangeCheck 8 8 f1=true := by decide +kernel
theorem c1_16 : rangeCheck 16 7 f1=true := by decide +kernel
theorem h1 : StepInput 22 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c1_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c1_8 (by omega) (by omega)
  exact checked_range c1_16 (by omega) (by omega)
def d2 : Vec := computedFixture 6 22 2
def t2 : Vec := computedFixture 7 22 2
def s2 : Vec := computedFixture 5 22 2
def f2 : Nat→Bool := checkI 22 Data.p s1 d2 t2 s2 Data.cols
theorem c2_0 : rangeCheck 0 8 f2=true := by decide +kernel
theorem c2_8 : rangeCheck 8 8 f2=true := by decide +kernel
theorem c2_16 : rangeCheck 16 7 f2=true := by decide +kernel
theorem h2 : StepInput 22 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c2_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c2_8 (by omega) (by omega)
  exact checked_range c2_16 (by omega) (by omega)
def d3 : Vec := computedFixture 6 22 3
def t3 : Vec := computedFixture 7 22 3
def s3 : Vec := computedFixture 5 22 3
def f3 : Nat→Bool := checkI 22 Data.p s2 d3 t3 s3 Data.cols
theorem c3_0 : rangeCheck 0 8 f3=true := by decide +kernel
theorem c3_8 : rangeCheck 8 8 f3=true := by decide +kernel
theorem c3_16 : rangeCheck 16 7 f3=true := by decide +kernel
theorem h3 : StepInput 22 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c3_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c3_8 (by omega) (by omega)
  exact checked_range c3_16 (by omega) (by omega)
def d4 : Vec := computedFixture 6 22 4
def t4 : Vec := computedFixture 7 22 4
def s4 : Vec := computedFixture 5 22 4
def f4 : Nat→Bool := checkI 22 Data.p s3 d4 t4 s4 Data.cols
theorem c4_0 : rangeCheck 0 8 f4=true := by decide +kernel
theorem c4_8 : rangeCheck 8 8 f4=true := by decide +kernel
theorem c4_16 : rangeCheck 16 7 f4=true := by decide +kernel
theorem h4 : StepInput 22 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c4_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c4_8 (by omega) (by omega)
  exact checked_range c4_16 (by omega) (by omega)
def d5 : Vec := computedFixture 6 22 5
def t5 : Vec := computedFixture 7 22 5
def s5 : Vec := computedFixture 5 22 5
def f5 : Nat→Bool := checkI 22 Data.p s4 d5 t5 s5 Data.cols
theorem c5_0 : rangeCheck 0 8 f5=true := by decide +kernel
theorem c5_8 : rangeCheck 8 8 f5=true := by decide +kernel
theorem c5_16 : rangeCheck 16 7 f5=true := by decide +kernel
theorem h5 : StepInput 22 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c5_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c5_8 (by omega) (by omega)
  exact checked_range c5_16 (by omega) (by omega)
def d6 : Vec := computedFixture 6 22 6
def t6 : Vec := computedFixture 7 22 6
def s6 : Vec := computedFixture 5 22 6
def f6 : Nat→Bool := checkI 22 Data.p s5 d6 t6 s6 Data.cols
theorem c6_0 : rangeCheck 0 8 f6=true := by decide +kernel
theorem c6_8 : rangeCheck 8 8 f6=true := by decide +kernel
theorem c6_16 : rangeCheck 16 7 f6=true := by decide +kernel
theorem h6 : StepInput 22 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c6_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c6_8 (by omega) (by omega)
  exact checked_range c6_16 (by omega) (by omega)
def d7 : Vec := computedFixture 6 22 7
def t7 : Vec := computedFixture 7 22 7
def s7 : Vec := computedFixture 5 22 7
def f7 : Nat→Bool := checkI 22 Data.p s6 d7 t7 s7 Data.cols
theorem c7_0 : rangeCheck 0 8 f7=true := by decide +kernel
theorem c7_8 : rangeCheck 8 8 f7=true := by decide +kernel
theorem c7_16 : rangeCheck 16 7 f7=true := by decide +kernel
theorem h7 : StepInput 22 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c7_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c7_8 (by omega) (by omega)
  exact checked_range c7_16 (by omega) (by omega)
def d8 : Vec := computedFixture 6 22 8
def t8 : Vec := computedFixture 7 22 8
def s8 : Vec := computedFixture 5 22 8
def f8 : Nat→Bool := checkI 22 Data.p s7 d8 t8 s8 Data.cols
theorem c8_0 : rangeCheck 0 8 f8=true := by decide +kernel
theorem c8_8 : rangeCheck 8 8 f8=true := by decide +kernel
theorem c8_16 : rangeCheck 16 7 f8=true := by decide +kernel
theorem h8 : StepInput 22 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c8_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c8_8 (by omega) (by omega)
  exact checked_range c8_16 (by omega) (by omega)
def d9 : Vec := computedFixture 6 22 9
def t9 : Vec := computedFixture 7 22 9
def s9 : Vec := computedFixture 5 22 9
def f9 : Nat→Bool := checkI 22 Data.p s8 d9 t9 s9 Data.cols
theorem c9_0 : rangeCheck 0 8 f9=true := by decide +kernel
theorem c9_8 : rangeCheck 8 8 f9=true := by decide +kernel
theorem c9_16 : rangeCheck 16 7 f9=true := by decide +kernel
theorem h9 : StepInput 22 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c9_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c9_8 (by omega) (by omega)
  exact checked_range c9_16 (by omega) (by omega)
def d10 : Vec := computedFixture 6 22 10
def t10 : Vec := computedFixture 7 22 10
def s10 : Vec := computedFixture 5 22 10
def f10 : Nat→Bool := checkI 22 Data.p s9 d10 t10 s10 Data.cols
theorem c10_0 : rangeCheck 0 8 f10=true := by decide +kernel
theorem c10_8 : rangeCheck 8 8 f10=true := by decide +kernel
theorem c10_16 : rangeCheck 16 7 f10=true := by decide +kernel
theorem h10 : StepInput 22 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c10_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c10_8 (by omega) (by omega)
  exact checked_range c10_16 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q022R10
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q022R10.h10

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q023R10
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 23 0
def d1 : Vec := computedFixture 6 23 1
def t1 : Vec := computedFixture 7 23 1
def s1 : Vec := computedFixture 5 23 1
def f1 : Nat→Bool := checkI 23 Data.p s0 d1 t1 s1 Data.cols
theorem c1_0 : rangeCheck 0 8 f1=true := by decide +kernel
theorem c1_8 : rangeCheck 8 8 f1=true := by decide +kernel
theorem c1_16 : rangeCheck 16 8 f1=true := by decide +kernel
theorem h1 : StepInput 23 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c1_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c1_8 (by omega) (by omega)
  exact checked_range c1_16 (by omega) (by omega)
def d2 : Vec := computedFixture 6 23 2
def t2 : Vec := computedFixture 7 23 2
def s2 : Vec := computedFixture 5 23 2
def f2 : Nat→Bool := checkI 23 Data.p s1 d2 t2 s2 Data.cols
theorem c2_0 : rangeCheck 0 8 f2=true := by decide +kernel
theorem c2_8 : rangeCheck 8 8 f2=true := by decide +kernel
theorem c2_16 : rangeCheck 16 8 f2=true := by decide +kernel
theorem h2 : StepInput 23 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c2_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c2_8 (by omega) (by omega)
  exact checked_range c2_16 (by omega) (by omega)
def d3 : Vec := computedFixture 6 23 3
def t3 : Vec := computedFixture 7 23 3
def s3 : Vec := computedFixture 5 23 3
def f3 : Nat→Bool := checkI 23 Data.p s2 d3 t3 s3 Data.cols
theorem c3_0 : rangeCheck 0 8 f3=true := by decide +kernel
theorem c3_8 : rangeCheck 8 8 f3=true := by decide +kernel
theorem c3_16 : rangeCheck 16 8 f3=true := by decide +kernel
theorem h3 : StepInput 23 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c3_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c3_8 (by omega) (by omega)
  exact checked_range c3_16 (by omega) (by omega)
def d4 : Vec := computedFixture 6 23 4
def t4 : Vec := computedFixture 7 23 4
def s4 : Vec := computedFixture 5 23 4
def f4 : Nat→Bool := checkI 23 Data.p s3 d4 t4 s4 Data.cols
theorem c4_0 : rangeCheck 0 8 f4=true := by decide +kernel
theorem c4_8 : rangeCheck 8 8 f4=true := by decide +kernel
theorem c4_16 : rangeCheck 16 8 f4=true := by decide +kernel
theorem h4 : StepInput 23 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c4_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c4_8 (by omega) (by omega)
  exact checked_range c4_16 (by omega) (by omega)
def d5 : Vec := computedFixture 6 23 5
def t5 : Vec := computedFixture 7 23 5
def s5 : Vec := computedFixture 5 23 5
def f5 : Nat→Bool := checkI 23 Data.p s4 d5 t5 s5 Data.cols
theorem c5_0 : rangeCheck 0 8 f5=true := by decide +kernel
theorem c5_8 : rangeCheck 8 8 f5=true := by decide +kernel
theorem c5_16 : rangeCheck 16 8 f5=true := by decide +kernel
theorem h5 : StepInput 23 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c5_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c5_8 (by omega) (by omega)
  exact checked_range c5_16 (by omega) (by omega)
def d6 : Vec := computedFixture 6 23 6
def t6 : Vec := computedFixture 7 23 6
def s6 : Vec := computedFixture 5 23 6
def f6 : Nat→Bool := checkI 23 Data.p s5 d6 t6 s6 Data.cols
theorem c6_0 : rangeCheck 0 8 f6=true := by decide +kernel
theorem c6_8 : rangeCheck 8 8 f6=true := by decide +kernel
theorem c6_16 : rangeCheck 16 8 f6=true := by decide +kernel
theorem h6 : StepInput 23 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c6_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c6_8 (by omega) (by omega)
  exact checked_range c6_16 (by omega) (by omega)
def d7 : Vec := computedFixture 6 23 7
def t7 : Vec := computedFixture 7 23 7
def s7 : Vec := computedFixture 5 23 7
def f7 : Nat→Bool := checkI 23 Data.p s6 d7 t7 s7 Data.cols
theorem c7_0 : rangeCheck 0 8 f7=true := by decide +kernel
theorem c7_8 : rangeCheck 8 8 f7=true := by decide +kernel
theorem c7_16 : rangeCheck 16 8 f7=true := by decide +kernel
theorem h7 : StepInput 23 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c7_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c7_8 (by omega) (by omega)
  exact checked_range c7_16 (by omega) (by omega)
def d8 : Vec := computedFixture 6 23 8
def t8 : Vec := computedFixture 7 23 8
def s8 : Vec := computedFixture 5 23 8
def f8 : Nat→Bool := checkI 23 Data.p s7 d8 t8 s8 Data.cols
theorem c8_0 : rangeCheck 0 8 f8=true := by decide +kernel
theorem c8_8 : rangeCheck 8 8 f8=true := by decide +kernel
theorem c8_16 : rangeCheck 16 8 f8=true := by decide +kernel
theorem h8 : StepInput 23 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c8_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c8_8 (by omega) (by omega)
  exact checked_range c8_16 (by omega) (by omega)
def d9 : Vec := computedFixture 6 23 9
def t9 : Vec := computedFixture 7 23 9
def s9 : Vec := computedFixture 5 23 9
def f9 : Nat→Bool := checkI 23 Data.p s8 d9 t9 s9 Data.cols
theorem c9_0 : rangeCheck 0 8 f9=true := by decide +kernel
theorem c9_8 : rangeCheck 8 8 f9=true := by decide +kernel
theorem c9_16 : rangeCheck 16 8 f9=true := by decide +kernel
theorem h9 : StepInput 23 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c9_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c9_8 (by omega) (by omega)
  exact checked_range c9_16 (by omega) (by omega)
def d10 : Vec := computedFixture 6 23 10
def t10 : Vec := computedFixture 7 23 10
def s10 : Vec := computedFixture 5 23 10
def f10 : Nat→Bool := checkI 23 Data.p s9 d10 t10 s10 Data.cols
theorem c10_0 : rangeCheck 0 8 f10=true := by decide +kernel
theorem c10_8 : rangeCheck 8 8 f10=true := by decide +kernel
theorem c10_16 : rangeCheck 16 8 f10=true := by decide +kernel
theorem h10 : StepInput 23 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c10_0 (by omega) (by omega)
  by_cases h8 : z<16
  · exact checked_range c10_8 (by omega) (by omega)
  exact checked_range c10_16 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q023R10
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q023R10.h10
