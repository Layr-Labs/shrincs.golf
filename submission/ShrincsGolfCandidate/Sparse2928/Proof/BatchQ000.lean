import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobals
import ShrincsGolfCandidate.Sparse2928.Proof.NumericStepCheck

set_option Elab.async false

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q000R10
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 0 0
def d1 : Vec := computedFixture 6 0 1
def t1 : Vec := computedFixture 7 0 1
def s1 : Vec := computedFixture 5 0 1
def f1 : Nat→Bool := checkI 0 Data.p s0 d1 t1 s1 Data.cols
theorem c1_0 : rangeCheck 0 1 f1=true := by decide +kernel
theorem h1 : StepInput 0 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c1_0 (by omega) (by omega)
def d2 : Vec := computedFixture 6 0 2
def t2 : Vec := computedFixture 7 0 2
def s2 : Vec := computedFixture 5 0 2
def f2 : Nat→Bool := checkI 0 Data.p s1 d2 t2 s2 Data.cols
theorem c2_0 : rangeCheck 0 1 f2=true := by decide +kernel
theorem h2 : StepInput 0 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c2_0 (by omega) (by omega)
def d3 : Vec := computedFixture 6 0 3
def t3 : Vec := computedFixture 7 0 3
def s3 : Vec := computedFixture 5 0 3
def f3 : Nat→Bool := checkI 0 Data.p s2 d3 t3 s3 Data.cols
theorem c3_0 : rangeCheck 0 1 f3=true := by decide +kernel
theorem h3 : StepInput 0 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c3_0 (by omega) (by omega)
def d4 : Vec := computedFixture 6 0 4
def t4 : Vec := computedFixture 7 0 4
def s4 : Vec := computedFixture 5 0 4
def f4 : Nat→Bool := checkI 0 Data.p s3 d4 t4 s4 Data.cols
theorem c4_0 : rangeCheck 0 1 f4=true := by decide +kernel
theorem h4 : StepInput 0 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c4_0 (by omega) (by omega)
def d5 : Vec := computedFixture 6 0 5
def t5 : Vec := computedFixture 7 0 5
def s5 : Vec := computedFixture 5 0 5
def f5 : Nat→Bool := checkI 0 Data.p s4 d5 t5 s5 Data.cols
theorem c5_0 : rangeCheck 0 1 f5=true := by decide +kernel
theorem h5 : StepInput 0 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c5_0 (by omega) (by omega)
def d6 : Vec := computedFixture 6 0 6
def t6 : Vec := computedFixture 7 0 6
def s6 : Vec := computedFixture 5 0 6
def f6 : Nat→Bool := checkI 0 Data.p s5 d6 t6 s6 Data.cols
theorem c6_0 : rangeCheck 0 1 f6=true := by decide +kernel
theorem h6 : StepInput 0 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c6_0 (by omega) (by omega)
def d7 : Vec := computedFixture 6 0 7
def t7 : Vec := computedFixture 7 0 7
def s7 : Vec := computedFixture 5 0 7
def f7 : Nat→Bool := checkI 0 Data.p s6 d7 t7 s7 Data.cols
theorem c7_0 : rangeCheck 0 1 f7=true := by decide +kernel
theorem h7 : StepInput 0 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c7_0 (by omega) (by omega)
def d8 : Vec := computedFixture 6 0 8
def t8 : Vec := computedFixture 7 0 8
def s8 : Vec := computedFixture 5 0 8
def f8 : Nat→Bool := checkI 0 Data.p s7 d8 t8 s8 Data.cols
theorem c8_0 : rangeCheck 0 1 f8=true := by decide +kernel
theorem h8 : StepInput 0 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c8_0 (by omega) (by omega)
def d9 : Vec := computedFixture 6 0 9
def t9 : Vec := computedFixture 7 0 9
def s9 : Vec := computedFixture 5 0 9
def f9 : Nat→Bool := checkI 0 Data.p s8 d9 t9 s9 Data.cols
theorem c9_0 : rangeCheck 0 1 f9=true := by decide +kernel
theorem h9 : StepInput 0 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c9_0 (by omega) (by omega)
def d10 : Vec := computedFixture 6 0 10
def t10 : Vec := computedFixture 7 0 10
def s10 : Vec := computedFixture 5 0 10
def f10 : Nat→Bool := checkI 0 Data.p s9 d10 t10 s10 Data.cols
theorem c10_0 : rangeCheck 0 1 f10=true := by decide +kernel
theorem h10 : StepInput 0 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c10_0 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q000R10
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q000R10.h10

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q001R10
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 1 0
def d1 : Vec := computedFixture 6 1 1
def t1 : Vec := computedFixture 7 1 1
def s1 : Vec := computedFixture 5 1 1
def f1 : Nat→Bool := checkI 1 Data.p s0 d1 t1 s1 Data.cols
theorem c1_0 : rangeCheck 0 2 f1=true := by decide +kernel
theorem h1 : StepInput 1 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c1_0 (by omega) (by omega)
def d2 : Vec := computedFixture 6 1 2
def t2 : Vec := computedFixture 7 1 2
def s2 : Vec := computedFixture 5 1 2
def f2 : Nat→Bool := checkI 1 Data.p s1 d2 t2 s2 Data.cols
theorem c2_0 : rangeCheck 0 2 f2=true := by decide +kernel
theorem h2 : StepInput 1 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c2_0 (by omega) (by omega)
def d3 : Vec := computedFixture 6 1 3
def t3 : Vec := computedFixture 7 1 3
def s3 : Vec := computedFixture 5 1 3
def f3 : Nat→Bool := checkI 1 Data.p s2 d3 t3 s3 Data.cols
theorem c3_0 : rangeCheck 0 2 f3=true := by decide +kernel
theorem h3 : StepInput 1 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c3_0 (by omega) (by omega)
def d4 : Vec := computedFixture 6 1 4
def t4 : Vec := computedFixture 7 1 4
def s4 : Vec := computedFixture 5 1 4
def f4 : Nat→Bool := checkI 1 Data.p s3 d4 t4 s4 Data.cols
theorem c4_0 : rangeCheck 0 2 f4=true := by decide +kernel
theorem h4 : StepInput 1 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c4_0 (by omega) (by omega)
def d5 : Vec := computedFixture 6 1 5
def t5 : Vec := computedFixture 7 1 5
def s5 : Vec := computedFixture 5 1 5
def f5 : Nat→Bool := checkI 1 Data.p s4 d5 t5 s5 Data.cols
theorem c5_0 : rangeCheck 0 2 f5=true := by decide +kernel
theorem h5 : StepInput 1 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c5_0 (by omega) (by omega)
def d6 : Vec := computedFixture 6 1 6
def t6 : Vec := computedFixture 7 1 6
def s6 : Vec := computedFixture 5 1 6
def f6 : Nat→Bool := checkI 1 Data.p s5 d6 t6 s6 Data.cols
theorem c6_0 : rangeCheck 0 2 f6=true := by decide +kernel
theorem h6 : StepInput 1 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c6_0 (by omega) (by omega)
def d7 : Vec := computedFixture 6 1 7
def t7 : Vec := computedFixture 7 1 7
def s7 : Vec := computedFixture 5 1 7
def f7 : Nat→Bool := checkI 1 Data.p s6 d7 t7 s7 Data.cols
theorem c7_0 : rangeCheck 0 2 f7=true := by decide +kernel
theorem h7 : StepInput 1 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c7_0 (by omega) (by omega)
def d8 : Vec := computedFixture 6 1 8
def t8 : Vec := computedFixture 7 1 8
def s8 : Vec := computedFixture 5 1 8
def f8 : Nat→Bool := checkI 1 Data.p s7 d8 t8 s8 Data.cols
theorem c8_0 : rangeCheck 0 2 f8=true := by decide +kernel
theorem h8 : StepInput 1 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c8_0 (by omega) (by omega)
def d9 : Vec := computedFixture 6 1 9
def t9 : Vec := computedFixture 7 1 9
def s9 : Vec := computedFixture 5 1 9
def f9 : Nat→Bool := checkI 1 Data.p s8 d9 t9 s9 Data.cols
theorem c9_0 : rangeCheck 0 2 f9=true := by decide +kernel
theorem h9 : StepInput 1 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c9_0 (by omega) (by omega)
def d10 : Vec := computedFixture 6 1 10
def t10 : Vec := computedFixture 7 1 10
def s10 : Vec := computedFixture 5 1 10
def f10 : Nat→Bool := checkI 1 Data.p s9 d10 t10 s10 Data.cols
theorem c10_0 : rangeCheck 0 2 f10=true := by decide +kernel
theorem h10 : StepInput 1 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c10_0 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q001R10
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q001R10.h10

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q002R10
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 2 0
def d1 : Vec := computedFixture 6 2 1
def t1 : Vec := computedFixture 7 2 1
def s1 : Vec := computedFixture 5 2 1
def f1 : Nat→Bool := checkI 2 Data.p s0 d1 t1 s1 Data.cols
theorem c1_0 : rangeCheck 0 3 f1=true := by decide +kernel
theorem h1 : StepInput 2 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c1_0 (by omega) (by omega)
def d2 : Vec := computedFixture 6 2 2
def t2 : Vec := computedFixture 7 2 2
def s2 : Vec := computedFixture 5 2 2
def f2 : Nat→Bool := checkI 2 Data.p s1 d2 t2 s2 Data.cols
theorem c2_0 : rangeCheck 0 3 f2=true := by decide +kernel
theorem h2 : StepInput 2 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c2_0 (by omega) (by omega)
def d3 : Vec := computedFixture 6 2 3
def t3 : Vec := computedFixture 7 2 3
def s3 : Vec := computedFixture 5 2 3
def f3 : Nat→Bool := checkI 2 Data.p s2 d3 t3 s3 Data.cols
theorem c3_0 : rangeCheck 0 3 f3=true := by decide +kernel
theorem h3 : StepInput 2 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c3_0 (by omega) (by omega)
def d4 : Vec := computedFixture 6 2 4
def t4 : Vec := computedFixture 7 2 4
def s4 : Vec := computedFixture 5 2 4
def f4 : Nat→Bool := checkI 2 Data.p s3 d4 t4 s4 Data.cols
theorem c4_0 : rangeCheck 0 3 f4=true := by decide +kernel
theorem h4 : StepInput 2 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c4_0 (by omega) (by omega)
def d5 : Vec := computedFixture 6 2 5
def t5 : Vec := computedFixture 7 2 5
def s5 : Vec := computedFixture 5 2 5
def f5 : Nat→Bool := checkI 2 Data.p s4 d5 t5 s5 Data.cols
theorem c5_0 : rangeCheck 0 3 f5=true := by decide +kernel
theorem h5 : StepInput 2 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c5_0 (by omega) (by omega)
def d6 : Vec := computedFixture 6 2 6
def t6 : Vec := computedFixture 7 2 6
def s6 : Vec := computedFixture 5 2 6
def f6 : Nat→Bool := checkI 2 Data.p s5 d6 t6 s6 Data.cols
theorem c6_0 : rangeCheck 0 3 f6=true := by decide +kernel
theorem h6 : StepInput 2 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c6_0 (by omega) (by omega)
def d7 : Vec := computedFixture 6 2 7
def t7 : Vec := computedFixture 7 2 7
def s7 : Vec := computedFixture 5 2 7
def f7 : Nat→Bool := checkI 2 Data.p s6 d7 t7 s7 Data.cols
theorem c7_0 : rangeCheck 0 3 f7=true := by decide +kernel
theorem h7 : StepInput 2 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c7_0 (by omega) (by omega)
def d8 : Vec := computedFixture 6 2 8
def t8 : Vec := computedFixture 7 2 8
def s8 : Vec := computedFixture 5 2 8
def f8 : Nat→Bool := checkI 2 Data.p s7 d8 t8 s8 Data.cols
theorem c8_0 : rangeCheck 0 3 f8=true := by decide +kernel
theorem h8 : StepInput 2 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c8_0 (by omega) (by omega)
def d9 : Vec := computedFixture 6 2 9
def t9 : Vec := computedFixture 7 2 9
def s9 : Vec := computedFixture 5 2 9
def f9 : Nat→Bool := checkI 2 Data.p s8 d9 t9 s9 Data.cols
theorem c9_0 : rangeCheck 0 3 f9=true := by decide +kernel
theorem h9 : StepInput 2 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c9_0 (by omega) (by omega)
def d10 : Vec := computedFixture 6 2 10
def t10 : Vec := computedFixture 7 2 10
def s10 : Vec := computedFixture 5 2 10
def f10 : Nat→Bool := checkI 2 Data.p s9 d10 t10 s10 Data.cols
theorem c10_0 : rangeCheck 0 3 f10=true := by decide +kernel
theorem h10 : StepInput 2 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c10_0 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q002R10
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q002R10.h10

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q003R10
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 3 0
def d1 : Vec := computedFixture 6 3 1
def t1 : Vec := computedFixture 7 3 1
def s1 : Vec := computedFixture 5 3 1
def f1 : Nat→Bool := checkI 3 Data.p s0 d1 t1 s1 Data.cols
theorem c1_0 : rangeCheck 0 4 f1=true := by decide +kernel
theorem h1 : StepInput 3 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c1_0 (by omega) (by omega)
def d2 : Vec := computedFixture 6 3 2
def t2 : Vec := computedFixture 7 3 2
def s2 : Vec := computedFixture 5 3 2
def f2 : Nat→Bool := checkI 3 Data.p s1 d2 t2 s2 Data.cols
theorem c2_0 : rangeCheck 0 4 f2=true := by decide +kernel
theorem h2 : StepInput 3 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c2_0 (by omega) (by omega)
def d3 : Vec := computedFixture 6 3 3
def t3 : Vec := computedFixture 7 3 3
def s3 : Vec := computedFixture 5 3 3
def f3 : Nat→Bool := checkI 3 Data.p s2 d3 t3 s3 Data.cols
theorem c3_0 : rangeCheck 0 4 f3=true := by decide +kernel
theorem h3 : StepInput 3 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c3_0 (by omega) (by omega)
def d4 : Vec := computedFixture 6 3 4
def t4 : Vec := computedFixture 7 3 4
def s4 : Vec := computedFixture 5 3 4
def f4 : Nat→Bool := checkI 3 Data.p s3 d4 t4 s4 Data.cols
theorem c4_0 : rangeCheck 0 4 f4=true := by decide +kernel
theorem h4 : StepInput 3 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c4_0 (by omega) (by omega)
def d5 : Vec := computedFixture 6 3 5
def t5 : Vec := computedFixture 7 3 5
def s5 : Vec := computedFixture 5 3 5
def f5 : Nat→Bool := checkI 3 Data.p s4 d5 t5 s5 Data.cols
theorem c5_0 : rangeCheck 0 4 f5=true := by decide +kernel
theorem h5 : StepInput 3 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c5_0 (by omega) (by omega)
def d6 : Vec := computedFixture 6 3 6
def t6 : Vec := computedFixture 7 3 6
def s6 : Vec := computedFixture 5 3 6
def f6 : Nat→Bool := checkI 3 Data.p s5 d6 t6 s6 Data.cols
theorem c6_0 : rangeCheck 0 4 f6=true := by decide +kernel
theorem h6 : StepInput 3 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c6_0 (by omega) (by omega)
def d7 : Vec := computedFixture 6 3 7
def t7 : Vec := computedFixture 7 3 7
def s7 : Vec := computedFixture 5 3 7
def f7 : Nat→Bool := checkI 3 Data.p s6 d7 t7 s7 Data.cols
theorem c7_0 : rangeCheck 0 4 f7=true := by decide +kernel
theorem h7 : StepInput 3 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c7_0 (by omega) (by omega)
def d8 : Vec := computedFixture 6 3 8
def t8 : Vec := computedFixture 7 3 8
def s8 : Vec := computedFixture 5 3 8
def f8 : Nat→Bool := checkI 3 Data.p s7 d8 t8 s8 Data.cols
theorem c8_0 : rangeCheck 0 4 f8=true := by decide +kernel
theorem h8 : StepInput 3 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c8_0 (by omega) (by omega)
def d9 : Vec := computedFixture 6 3 9
def t9 : Vec := computedFixture 7 3 9
def s9 : Vec := computedFixture 5 3 9
def f9 : Nat→Bool := checkI 3 Data.p s8 d9 t9 s9 Data.cols
theorem c9_0 : rangeCheck 0 4 f9=true := by decide +kernel
theorem h9 : StepInput 3 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c9_0 (by omega) (by omega)
def d10 : Vec := computedFixture 6 3 10
def t10 : Vec := computedFixture 7 3 10
def s10 : Vec := computedFixture 5 3 10
def f10 : Nat→Bool := checkI 3 Data.p s9 d10 t10 s10 Data.cols
theorem c10_0 : rangeCheck 0 4 f10=true := by decide +kernel
theorem h10 : StepInput 3 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c10_0 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q003R10
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q003R10.h10
