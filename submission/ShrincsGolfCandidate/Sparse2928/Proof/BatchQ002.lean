import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobals
import ShrincsGolfCandidate.Sparse2928.Proof.NumericStepCheck

set_option Elab.async false

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q008R10
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 8 0
def d1 : Vec := computedFixture 6 8 1
def t1 : Vec := computedFixture 7 8 1
def s1 : Vec := computedFixture 5 8 1
def f1 : Nat→Bool := checkI 8 Data.p s0 d1 t1 s1 Data.cols
theorem c1_0 : rangeCheck 0 8 f1=true := by decide +kernel
theorem c1_8 : rangeCheck 8 1 f1=true := by decide +kernel
theorem h1 : StepInput 8 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c1_0 (by omega) (by omega)
  exact checked_range c1_8 (by omega) (by omega)
def d2 : Vec := computedFixture 6 8 2
def t2 : Vec := computedFixture 7 8 2
def s2 : Vec := computedFixture 5 8 2
def f2 : Nat→Bool := checkI 8 Data.p s1 d2 t2 s2 Data.cols
theorem c2_0 : rangeCheck 0 8 f2=true := by decide +kernel
theorem c2_8 : rangeCheck 8 1 f2=true := by decide +kernel
theorem h2 : StepInput 8 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c2_0 (by omega) (by omega)
  exact checked_range c2_8 (by omega) (by omega)
def d3 : Vec := computedFixture 6 8 3
def t3 : Vec := computedFixture 7 8 3
def s3 : Vec := computedFixture 5 8 3
def f3 : Nat→Bool := checkI 8 Data.p s2 d3 t3 s3 Data.cols
theorem c3_0 : rangeCheck 0 8 f3=true := by decide +kernel
theorem c3_8 : rangeCheck 8 1 f3=true := by decide +kernel
theorem h3 : StepInput 8 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c3_0 (by omega) (by omega)
  exact checked_range c3_8 (by omega) (by omega)
def d4 : Vec := computedFixture 6 8 4
def t4 : Vec := computedFixture 7 8 4
def s4 : Vec := computedFixture 5 8 4
def f4 : Nat→Bool := checkI 8 Data.p s3 d4 t4 s4 Data.cols
theorem c4_0 : rangeCheck 0 8 f4=true := by decide +kernel
theorem c4_8 : rangeCheck 8 1 f4=true := by decide +kernel
theorem h4 : StepInput 8 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c4_0 (by omega) (by omega)
  exact checked_range c4_8 (by omega) (by omega)
def d5 : Vec := computedFixture 6 8 5
def t5 : Vec := computedFixture 7 8 5
def s5 : Vec := computedFixture 5 8 5
def f5 : Nat→Bool := checkI 8 Data.p s4 d5 t5 s5 Data.cols
theorem c5_0 : rangeCheck 0 8 f5=true := by decide +kernel
theorem c5_8 : rangeCheck 8 1 f5=true := by decide +kernel
theorem h5 : StepInput 8 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c5_0 (by omega) (by omega)
  exact checked_range c5_8 (by omega) (by omega)
def d6 : Vec := computedFixture 6 8 6
def t6 : Vec := computedFixture 7 8 6
def s6 : Vec := computedFixture 5 8 6
def f6 : Nat→Bool := checkI 8 Data.p s5 d6 t6 s6 Data.cols
theorem c6_0 : rangeCheck 0 8 f6=true := by decide +kernel
theorem c6_8 : rangeCheck 8 1 f6=true := by decide +kernel
theorem h6 : StepInput 8 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c6_0 (by omega) (by omega)
  exact checked_range c6_8 (by omega) (by omega)
def d7 : Vec := computedFixture 6 8 7
def t7 : Vec := computedFixture 7 8 7
def s7 : Vec := computedFixture 5 8 7
def f7 : Nat→Bool := checkI 8 Data.p s6 d7 t7 s7 Data.cols
theorem c7_0 : rangeCheck 0 8 f7=true := by decide +kernel
theorem c7_8 : rangeCheck 8 1 f7=true := by decide +kernel
theorem h7 : StepInput 8 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c7_0 (by omega) (by omega)
  exact checked_range c7_8 (by omega) (by omega)
def d8 : Vec := computedFixture 6 8 8
def t8 : Vec := computedFixture 7 8 8
def s8 : Vec := computedFixture 5 8 8
def f8 : Nat→Bool := checkI 8 Data.p s7 d8 t8 s8 Data.cols
theorem c8_0 : rangeCheck 0 8 f8=true := by decide +kernel
theorem c8_8 : rangeCheck 8 1 f8=true := by decide +kernel
theorem h8 : StepInput 8 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c8_0 (by omega) (by omega)
  exact checked_range c8_8 (by omega) (by omega)
def d9 : Vec := computedFixture 6 8 9
def t9 : Vec := computedFixture 7 8 9
def s9 : Vec := computedFixture 5 8 9
def f9 : Nat→Bool := checkI 8 Data.p s8 d9 t9 s9 Data.cols
theorem c9_0 : rangeCheck 0 8 f9=true := by decide +kernel
theorem c9_8 : rangeCheck 8 1 f9=true := by decide +kernel
theorem h9 : StepInput 8 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c9_0 (by omega) (by omega)
  exact checked_range c9_8 (by omega) (by omega)
def d10 : Vec := computedFixture 6 8 10
def t10 : Vec := computedFixture 7 8 10
def s10 : Vec := computedFixture 5 8 10
def f10 : Nat→Bool := checkI 8 Data.p s9 d10 t10 s10 Data.cols
theorem c10_0 : rangeCheck 0 8 f10=true := by decide +kernel
theorem c10_8 : rangeCheck 8 1 f10=true := by decide +kernel
theorem h10 : StepInput 8 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c10_0 (by omega) (by omega)
  exact checked_range c10_8 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q008R10
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q008R10.h10

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q009R10
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 9 0
def d1 : Vec := computedFixture 6 9 1
def t1 : Vec := computedFixture 7 9 1
def s1 : Vec := computedFixture 5 9 1
def f1 : Nat→Bool := checkI 9 Data.p s0 d1 t1 s1 Data.cols
theorem c1_0 : rangeCheck 0 8 f1=true := by decide +kernel
theorem c1_8 : rangeCheck 8 2 f1=true := by decide +kernel
theorem h1 : StepInput 9 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c1_0 (by omega) (by omega)
  exact checked_range c1_8 (by omega) (by omega)
def d2 : Vec := computedFixture 6 9 2
def t2 : Vec := computedFixture 7 9 2
def s2 : Vec := computedFixture 5 9 2
def f2 : Nat→Bool := checkI 9 Data.p s1 d2 t2 s2 Data.cols
theorem c2_0 : rangeCheck 0 8 f2=true := by decide +kernel
theorem c2_8 : rangeCheck 8 2 f2=true := by decide +kernel
theorem h2 : StepInput 9 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c2_0 (by omega) (by omega)
  exact checked_range c2_8 (by omega) (by omega)
def d3 : Vec := computedFixture 6 9 3
def t3 : Vec := computedFixture 7 9 3
def s3 : Vec := computedFixture 5 9 3
def f3 : Nat→Bool := checkI 9 Data.p s2 d3 t3 s3 Data.cols
theorem c3_0 : rangeCheck 0 8 f3=true := by decide +kernel
theorem c3_8 : rangeCheck 8 2 f3=true := by decide +kernel
theorem h3 : StepInput 9 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c3_0 (by omega) (by omega)
  exact checked_range c3_8 (by omega) (by omega)
def d4 : Vec := computedFixture 6 9 4
def t4 : Vec := computedFixture 7 9 4
def s4 : Vec := computedFixture 5 9 4
def f4 : Nat→Bool := checkI 9 Data.p s3 d4 t4 s4 Data.cols
theorem c4_0 : rangeCheck 0 8 f4=true := by decide +kernel
theorem c4_8 : rangeCheck 8 2 f4=true := by decide +kernel
theorem h4 : StepInput 9 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c4_0 (by omega) (by omega)
  exact checked_range c4_8 (by omega) (by omega)
def d5 : Vec := computedFixture 6 9 5
def t5 : Vec := computedFixture 7 9 5
def s5 : Vec := computedFixture 5 9 5
def f5 : Nat→Bool := checkI 9 Data.p s4 d5 t5 s5 Data.cols
theorem c5_0 : rangeCheck 0 8 f5=true := by decide +kernel
theorem c5_8 : rangeCheck 8 2 f5=true := by decide +kernel
theorem h5 : StepInput 9 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c5_0 (by omega) (by omega)
  exact checked_range c5_8 (by omega) (by omega)
def d6 : Vec := computedFixture 6 9 6
def t6 : Vec := computedFixture 7 9 6
def s6 : Vec := computedFixture 5 9 6
def f6 : Nat→Bool := checkI 9 Data.p s5 d6 t6 s6 Data.cols
theorem c6_0 : rangeCheck 0 8 f6=true := by decide +kernel
theorem c6_8 : rangeCheck 8 2 f6=true := by decide +kernel
theorem h6 : StepInput 9 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c6_0 (by omega) (by omega)
  exact checked_range c6_8 (by omega) (by omega)
def d7 : Vec := computedFixture 6 9 7
def t7 : Vec := computedFixture 7 9 7
def s7 : Vec := computedFixture 5 9 7
def f7 : Nat→Bool := checkI 9 Data.p s6 d7 t7 s7 Data.cols
theorem c7_0 : rangeCheck 0 8 f7=true := by decide +kernel
theorem c7_8 : rangeCheck 8 2 f7=true := by decide +kernel
theorem h7 : StepInput 9 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c7_0 (by omega) (by omega)
  exact checked_range c7_8 (by omega) (by omega)
def d8 : Vec := computedFixture 6 9 8
def t8 : Vec := computedFixture 7 9 8
def s8 : Vec := computedFixture 5 9 8
def f8 : Nat→Bool := checkI 9 Data.p s7 d8 t8 s8 Data.cols
theorem c8_0 : rangeCheck 0 8 f8=true := by decide +kernel
theorem c8_8 : rangeCheck 8 2 f8=true := by decide +kernel
theorem h8 : StepInput 9 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c8_0 (by omega) (by omega)
  exact checked_range c8_8 (by omega) (by omega)
def d9 : Vec := computedFixture 6 9 9
def t9 : Vec := computedFixture 7 9 9
def s9 : Vec := computedFixture 5 9 9
def f9 : Nat→Bool := checkI 9 Data.p s8 d9 t9 s9 Data.cols
theorem c9_0 : rangeCheck 0 8 f9=true := by decide +kernel
theorem c9_8 : rangeCheck 8 2 f9=true := by decide +kernel
theorem h9 : StepInput 9 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c9_0 (by omega) (by omega)
  exact checked_range c9_8 (by omega) (by omega)
def d10 : Vec := computedFixture 6 9 10
def t10 : Vec := computedFixture 7 9 10
def s10 : Vec := computedFixture 5 9 10
def f10 : Nat→Bool := checkI 9 Data.p s9 d10 t10 s10 Data.cols
theorem c10_0 : rangeCheck 0 8 f10=true := by decide +kernel
theorem c10_8 : rangeCheck 8 2 f10=true := by decide +kernel
theorem h10 : StepInput 9 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c10_0 (by omega) (by omega)
  exact checked_range c10_8 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q009R10
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q009R10.h10

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q010R10
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 10 0
def d1 : Vec := computedFixture 6 10 1
def t1 : Vec := computedFixture 7 10 1
def s1 : Vec := computedFixture 5 10 1
def f1 : Nat→Bool := checkI 10 Data.p s0 d1 t1 s1 Data.cols
theorem c1_0 : rangeCheck 0 8 f1=true := by decide +kernel
theorem c1_8 : rangeCheck 8 3 f1=true := by decide +kernel
theorem h1 : StepInput 10 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c1_0 (by omega) (by omega)
  exact checked_range c1_8 (by omega) (by omega)
def d2 : Vec := computedFixture 6 10 2
def t2 : Vec := computedFixture 7 10 2
def s2 : Vec := computedFixture 5 10 2
def f2 : Nat→Bool := checkI 10 Data.p s1 d2 t2 s2 Data.cols
theorem c2_0 : rangeCheck 0 8 f2=true := by decide +kernel
theorem c2_8 : rangeCheck 8 3 f2=true := by decide +kernel
theorem h2 : StepInput 10 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c2_0 (by omega) (by omega)
  exact checked_range c2_8 (by omega) (by omega)
def d3 : Vec := computedFixture 6 10 3
def t3 : Vec := computedFixture 7 10 3
def s3 : Vec := computedFixture 5 10 3
def f3 : Nat→Bool := checkI 10 Data.p s2 d3 t3 s3 Data.cols
theorem c3_0 : rangeCheck 0 8 f3=true := by decide +kernel
theorem c3_8 : rangeCheck 8 3 f3=true := by decide +kernel
theorem h3 : StepInput 10 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c3_0 (by omega) (by omega)
  exact checked_range c3_8 (by omega) (by omega)
def d4 : Vec := computedFixture 6 10 4
def t4 : Vec := computedFixture 7 10 4
def s4 : Vec := computedFixture 5 10 4
def f4 : Nat→Bool := checkI 10 Data.p s3 d4 t4 s4 Data.cols
theorem c4_0 : rangeCheck 0 8 f4=true := by decide +kernel
theorem c4_8 : rangeCheck 8 3 f4=true := by decide +kernel
theorem h4 : StepInput 10 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c4_0 (by omega) (by omega)
  exact checked_range c4_8 (by omega) (by omega)
def d5 : Vec := computedFixture 6 10 5
def t5 : Vec := computedFixture 7 10 5
def s5 : Vec := computedFixture 5 10 5
def f5 : Nat→Bool := checkI 10 Data.p s4 d5 t5 s5 Data.cols
theorem c5_0 : rangeCheck 0 8 f5=true := by decide +kernel
theorem c5_8 : rangeCheck 8 3 f5=true := by decide +kernel
theorem h5 : StepInput 10 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c5_0 (by omega) (by omega)
  exact checked_range c5_8 (by omega) (by omega)
def d6 : Vec := computedFixture 6 10 6
def t6 : Vec := computedFixture 7 10 6
def s6 : Vec := computedFixture 5 10 6
def f6 : Nat→Bool := checkI 10 Data.p s5 d6 t6 s6 Data.cols
theorem c6_0 : rangeCheck 0 8 f6=true := by decide +kernel
theorem c6_8 : rangeCheck 8 3 f6=true := by decide +kernel
theorem h6 : StepInput 10 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c6_0 (by omega) (by omega)
  exact checked_range c6_8 (by omega) (by omega)
def d7 : Vec := computedFixture 6 10 7
def t7 : Vec := computedFixture 7 10 7
def s7 : Vec := computedFixture 5 10 7
def f7 : Nat→Bool := checkI 10 Data.p s6 d7 t7 s7 Data.cols
theorem c7_0 : rangeCheck 0 8 f7=true := by decide +kernel
theorem c7_8 : rangeCheck 8 3 f7=true := by decide +kernel
theorem h7 : StepInput 10 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c7_0 (by omega) (by omega)
  exact checked_range c7_8 (by omega) (by omega)
def d8 : Vec := computedFixture 6 10 8
def t8 : Vec := computedFixture 7 10 8
def s8 : Vec := computedFixture 5 10 8
def f8 : Nat→Bool := checkI 10 Data.p s7 d8 t8 s8 Data.cols
theorem c8_0 : rangeCheck 0 8 f8=true := by decide +kernel
theorem c8_8 : rangeCheck 8 3 f8=true := by decide +kernel
theorem h8 : StepInput 10 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c8_0 (by omega) (by omega)
  exact checked_range c8_8 (by omega) (by omega)
def d9 : Vec := computedFixture 6 10 9
def t9 : Vec := computedFixture 7 10 9
def s9 : Vec := computedFixture 5 10 9
def f9 : Nat→Bool := checkI 10 Data.p s8 d9 t9 s9 Data.cols
theorem c9_0 : rangeCheck 0 8 f9=true := by decide +kernel
theorem c9_8 : rangeCheck 8 3 f9=true := by decide +kernel
theorem h9 : StepInput 10 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c9_0 (by omega) (by omega)
  exact checked_range c9_8 (by omega) (by omega)
def d10 : Vec := computedFixture 6 10 10
def t10 : Vec := computedFixture 7 10 10
def s10 : Vec := computedFixture 5 10 10
def f10 : Nat→Bool := checkI 10 Data.p s9 d10 t10 s10 Data.cols
theorem c10_0 : rangeCheck 0 8 f10=true := by decide +kernel
theorem c10_8 : rangeCheck 8 3 f10=true := by decide +kernel
theorem h10 : StepInput 10 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c10_0 (by omega) (by omega)
  exact checked_range c10_8 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q010R10
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q010R10.h10

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q011R10
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 11 0
def d1 : Vec := computedFixture 6 11 1
def t1 : Vec := computedFixture 7 11 1
def s1 : Vec := computedFixture 5 11 1
def f1 : Nat→Bool := checkI 11 Data.p s0 d1 t1 s1 Data.cols
theorem c1_0 : rangeCheck 0 8 f1=true := by decide +kernel
theorem c1_8 : rangeCheck 8 4 f1=true := by decide +kernel
theorem h1 : StepInput 11 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c1_0 (by omega) (by omega)
  exact checked_range c1_8 (by omega) (by omega)
def d2 : Vec := computedFixture 6 11 2
def t2 : Vec := computedFixture 7 11 2
def s2 : Vec := computedFixture 5 11 2
def f2 : Nat→Bool := checkI 11 Data.p s1 d2 t2 s2 Data.cols
theorem c2_0 : rangeCheck 0 8 f2=true := by decide +kernel
theorem c2_8 : rangeCheck 8 4 f2=true := by decide +kernel
theorem h2 : StepInput 11 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c2_0 (by omega) (by omega)
  exact checked_range c2_8 (by omega) (by omega)
def d3 : Vec := computedFixture 6 11 3
def t3 : Vec := computedFixture 7 11 3
def s3 : Vec := computedFixture 5 11 3
def f3 : Nat→Bool := checkI 11 Data.p s2 d3 t3 s3 Data.cols
theorem c3_0 : rangeCheck 0 8 f3=true := by decide +kernel
theorem c3_8 : rangeCheck 8 4 f3=true := by decide +kernel
theorem h3 : StepInput 11 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c3_0 (by omega) (by omega)
  exact checked_range c3_8 (by omega) (by omega)
def d4 : Vec := computedFixture 6 11 4
def t4 : Vec := computedFixture 7 11 4
def s4 : Vec := computedFixture 5 11 4
def f4 : Nat→Bool := checkI 11 Data.p s3 d4 t4 s4 Data.cols
theorem c4_0 : rangeCheck 0 8 f4=true := by decide +kernel
theorem c4_8 : rangeCheck 8 4 f4=true := by decide +kernel
theorem h4 : StepInput 11 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c4_0 (by omega) (by omega)
  exact checked_range c4_8 (by omega) (by omega)
def d5 : Vec := computedFixture 6 11 5
def t5 : Vec := computedFixture 7 11 5
def s5 : Vec := computedFixture 5 11 5
def f5 : Nat→Bool := checkI 11 Data.p s4 d5 t5 s5 Data.cols
theorem c5_0 : rangeCheck 0 8 f5=true := by decide +kernel
theorem c5_8 : rangeCheck 8 4 f5=true := by decide +kernel
theorem h5 : StepInput 11 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c5_0 (by omega) (by omega)
  exact checked_range c5_8 (by omega) (by omega)
def d6 : Vec := computedFixture 6 11 6
def t6 : Vec := computedFixture 7 11 6
def s6 : Vec := computedFixture 5 11 6
def f6 : Nat→Bool := checkI 11 Data.p s5 d6 t6 s6 Data.cols
theorem c6_0 : rangeCheck 0 8 f6=true := by decide +kernel
theorem c6_8 : rangeCheck 8 4 f6=true := by decide +kernel
theorem h6 : StepInput 11 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c6_0 (by omega) (by omega)
  exact checked_range c6_8 (by omega) (by omega)
def d7 : Vec := computedFixture 6 11 7
def t7 : Vec := computedFixture 7 11 7
def s7 : Vec := computedFixture 5 11 7
def f7 : Nat→Bool := checkI 11 Data.p s6 d7 t7 s7 Data.cols
theorem c7_0 : rangeCheck 0 8 f7=true := by decide +kernel
theorem c7_8 : rangeCheck 8 4 f7=true := by decide +kernel
theorem h7 : StepInput 11 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c7_0 (by omega) (by omega)
  exact checked_range c7_8 (by omega) (by omega)
def d8 : Vec := computedFixture 6 11 8
def t8 : Vec := computedFixture 7 11 8
def s8 : Vec := computedFixture 5 11 8
def f8 : Nat→Bool := checkI 11 Data.p s7 d8 t8 s8 Data.cols
theorem c8_0 : rangeCheck 0 8 f8=true := by decide +kernel
theorem c8_8 : rangeCheck 8 4 f8=true := by decide +kernel
theorem h8 : StepInput 11 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c8_0 (by omega) (by omega)
  exact checked_range c8_8 (by omega) (by omega)
def d9 : Vec := computedFixture 6 11 9
def t9 : Vec := computedFixture 7 11 9
def s9 : Vec := computedFixture 5 11 9
def f9 : Nat→Bool := checkI 11 Data.p s8 d9 t9 s9 Data.cols
theorem c9_0 : rangeCheck 0 8 f9=true := by decide +kernel
theorem c9_8 : rangeCheck 8 4 f9=true := by decide +kernel
theorem h9 : StepInput 11 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c9_0 (by omega) (by omega)
  exact checked_range c9_8 (by omega) (by omega)
def d10 : Vec := computedFixture 6 11 10
def t10 : Vec := computedFixture 7 11 10
def s10 : Vec := computedFixture 5 11 10
def f10 : Nat→Bool := checkI 11 Data.p s9 d10 t10 s10 Data.cols
theorem c10_0 : rangeCheck 0 8 f10=true := by decide +kernel
theorem c10_8 : rangeCheck 8 4 f10=true := by decide +kernel
theorem h10 : StepInput 11 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  by_cases h0 : z<8
  · exact checked_range c10_0 (by omega) (by omega)
  exact checked_range c10_8 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q011R10
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q011R10.h10
