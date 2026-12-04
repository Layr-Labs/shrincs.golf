import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobals
import ShrincsGolfCandidate.Sparse2928.Proof.NumericStepCheck

set_option Elab.async false

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q004R10
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 4 0
def d1 : Vec := computedFixture 6 4 1
def t1 : Vec := computedFixture 7 4 1
def s1 : Vec := computedFixture 5 4 1
def f1 : Nat→Bool := checkI 4 Data.p s0 d1 t1 s1 Data.cols
theorem c1_0 : rangeCheck 0 5 f1=true := by decide +kernel
theorem h1 : StepInput 4 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c1_0 (by omega) (by omega)
def d2 : Vec := computedFixture 6 4 2
def t2 : Vec := computedFixture 7 4 2
def s2 : Vec := computedFixture 5 4 2
def f2 : Nat→Bool := checkI 4 Data.p s1 d2 t2 s2 Data.cols
theorem c2_0 : rangeCheck 0 5 f2=true := by decide +kernel
theorem h2 : StepInput 4 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c2_0 (by omega) (by omega)
def d3 : Vec := computedFixture 6 4 3
def t3 : Vec := computedFixture 7 4 3
def s3 : Vec := computedFixture 5 4 3
def f3 : Nat→Bool := checkI 4 Data.p s2 d3 t3 s3 Data.cols
theorem c3_0 : rangeCheck 0 5 f3=true := by decide +kernel
theorem h3 : StepInput 4 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c3_0 (by omega) (by omega)
def d4 : Vec := computedFixture 6 4 4
def t4 : Vec := computedFixture 7 4 4
def s4 : Vec := computedFixture 5 4 4
def f4 : Nat→Bool := checkI 4 Data.p s3 d4 t4 s4 Data.cols
theorem c4_0 : rangeCheck 0 5 f4=true := by decide +kernel
theorem h4 : StepInput 4 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c4_0 (by omega) (by omega)
def d5 : Vec := computedFixture 6 4 5
def t5 : Vec := computedFixture 7 4 5
def s5 : Vec := computedFixture 5 4 5
def f5 : Nat→Bool := checkI 4 Data.p s4 d5 t5 s5 Data.cols
theorem c5_0 : rangeCheck 0 5 f5=true := by decide +kernel
theorem h5 : StepInput 4 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c5_0 (by omega) (by omega)
def d6 : Vec := computedFixture 6 4 6
def t6 : Vec := computedFixture 7 4 6
def s6 : Vec := computedFixture 5 4 6
def f6 : Nat→Bool := checkI 4 Data.p s5 d6 t6 s6 Data.cols
theorem c6_0 : rangeCheck 0 5 f6=true := by decide +kernel
theorem h6 : StepInput 4 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c6_0 (by omega) (by omega)
def d7 : Vec := computedFixture 6 4 7
def t7 : Vec := computedFixture 7 4 7
def s7 : Vec := computedFixture 5 4 7
def f7 : Nat→Bool := checkI 4 Data.p s6 d7 t7 s7 Data.cols
theorem c7_0 : rangeCheck 0 5 f7=true := by decide +kernel
theorem h7 : StepInput 4 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c7_0 (by omega) (by omega)
def d8 : Vec := computedFixture 6 4 8
def t8 : Vec := computedFixture 7 4 8
def s8 : Vec := computedFixture 5 4 8
def f8 : Nat→Bool := checkI 4 Data.p s7 d8 t8 s8 Data.cols
theorem c8_0 : rangeCheck 0 5 f8=true := by decide +kernel
theorem h8 : StepInput 4 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c8_0 (by omega) (by omega)
def d9 : Vec := computedFixture 6 4 9
def t9 : Vec := computedFixture 7 4 9
def s9 : Vec := computedFixture 5 4 9
def f9 : Nat→Bool := checkI 4 Data.p s8 d9 t9 s9 Data.cols
theorem c9_0 : rangeCheck 0 5 f9=true := by decide +kernel
theorem h9 : StepInput 4 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c9_0 (by omega) (by omega)
def d10 : Vec := computedFixture 6 4 10
def t10 : Vec := computedFixture 7 4 10
def s10 : Vec := computedFixture 5 4 10
def f10 : Nat→Bool := checkI 4 Data.p s9 d10 t10 s10 Data.cols
theorem c10_0 : rangeCheck 0 5 f10=true := by decide +kernel
theorem h10 : StepInput 4 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c10_0 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q004R10
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q004R10.h10

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q005R10
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 5 0
def d1 : Vec := computedFixture 6 5 1
def t1 : Vec := computedFixture 7 5 1
def s1 : Vec := computedFixture 5 5 1
def f1 : Nat→Bool := checkI 5 Data.p s0 d1 t1 s1 Data.cols
theorem c1_0 : rangeCheck 0 6 f1=true := by decide +kernel
theorem h1 : StepInput 5 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c1_0 (by omega) (by omega)
def d2 : Vec := computedFixture 6 5 2
def t2 : Vec := computedFixture 7 5 2
def s2 : Vec := computedFixture 5 5 2
def f2 : Nat→Bool := checkI 5 Data.p s1 d2 t2 s2 Data.cols
theorem c2_0 : rangeCheck 0 6 f2=true := by decide +kernel
theorem h2 : StepInput 5 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c2_0 (by omega) (by omega)
def d3 : Vec := computedFixture 6 5 3
def t3 : Vec := computedFixture 7 5 3
def s3 : Vec := computedFixture 5 5 3
def f3 : Nat→Bool := checkI 5 Data.p s2 d3 t3 s3 Data.cols
theorem c3_0 : rangeCheck 0 6 f3=true := by decide +kernel
theorem h3 : StepInput 5 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c3_0 (by omega) (by omega)
def d4 : Vec := computedFixture 6 5 4
def t4 : Vec := computedFixture 7 5 4
def s4 : Vec := computedFixture 5 5 4
def f4 : Nat→Bool := checkI 5 Data.p s3 d4 t4 s4 Data.cols
theorem c4_0 : rangeCheck 0 6 f4=true := by decide +kernel
theorem h4 : StepInput 5 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c4_0 (by omega) (by omega)
def d5 : Vec := computedFixture 6 5 5
def t5 : Vec := computedFixture 7 5 5
def s5 : Vec := computedFixture 5 5 5
def f5 : Nat→Bool := checkI 5 Data.p s4 d5 t5 s5 Data.cols
theorem c5_0 : rangeCheck 0 6 f5=true := by decide +kernel
theorem h5 : StepInput 5 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c5_0 (by omega) (by omega)
def d6 : Vec := computedFixture 6 5 6
def t6 : Vec := computedFixture 7 5 6
def s6 : Vec := computedFixture 5 5 6
def f6 : Nat→Bool := checkI 5 Data.p s5 d6 t6 s6 Data.cols
theorem c6_0 : rangeCheck 0 6 f6=true := by decide +kernel
theorem h6 : StepInput 5 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c6_0 (by omega) (by omega)
def d7 : Vec := computedFixture 6 5 7
def t7 : Vec := computedFixture 7 5 7
def s7 : Vec := computedFixture 5 5 7
def f7 : Nat→Bool := checkI 5 Data.p s6 d7 t7 s7 Data.cols
theorem c7_0 : rangeCheck 0 6 f7=true := by decide +kernel
theorem h7 : StepInput 5 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c7_0 (by omega) (by omega)
def d8 : Vec := computedFixture 6 5 8
def t8 : Vec := computedFixture 7 5 8
def s8 : Vec := computedFixture 5 5 8
def f8 : Nat→Bool := checkI 5 Data.p s7 d8 t8 s8 Data.cols
theorem c8_0 : rangeCheck 0 6 f8=true := by decide +kernel
theorem h8 : StepInput 5 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c8_0 (by omega) (by omega)
def d9 : Vec := computedFixture 6 5 9
def t9 : Vec := computedFixture 7 5 9
def s9 : Vec := computedFixture 5 5 9
def f9 : Nat→Bool := checkI 5 Data.p s8 d9 t9 s9 Data.cols
theorem c9_0 : rangeCheck 0 6 f9=true := by decide +kernel
theorem h9 : StepInput 5 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c9_0 (by omega) (by omega)
def d10 : Vec := computedFixture 6 5 10
def t10 : Vec := computedFixture 7 5 10
def s10 : Vec := computedFixture 5 5 10
def f10 : Nat→Bool := checkI 5 Data.p s9 d10 t10 s10 Data.cols
theorem c10_0 : rangeCheck 0 6 f10=true := by decide +kernel
theorem h10 : StepInput 5 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c10_0 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q005R10
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q005R10.h10

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q006R10
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 6 0
def d1 : Vec := computedFixture 6 6 1
def t1 : Vec := computedFixture 7 6 1
def s1 : Vec := computedFixture 5 6 1
def f1 : Nat→Bool := checkI 6 Data.p s0 d1 t1 s1 Data.cols
theorem c1_0 : rangeCheck 0 7 f1=true := by decide +kernel
theorem h1 : StepInput 6 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c1_0 (by omega) (by omega)
def d2 : Vec := computedFixture 6 6 2
def t2 : Vec := computedFixture 7 6 2
def s2 : Vec := computedFixture 5 6 2
def f2 : Nat→Bool := checkI 6 Data.p s1 d2 t2 s2 Data.cols
theorem c2_0 : rangeCheck 0 7 f2=true := by decide +kernel
theorem h2 : StepInput 6 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c2_0 (by omega) (by omega)
def d3 : Vec := computedFixture 6 6 3
def t3 : Vec := computedFixture 7 6 3
def s3 : Vec := computedFixture 5 6 3
def f3 : Nat→Bool := checkI 6 Data.p s2 d3 t3 s3 Data.cols
theorem c3_0 : rangeCheck 0 7 f3=true := by decide +kernel
theorem h3 : StepInput 6 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c3_0 (by omega) (by omega)
def d4 : Vec := computedFixture 6 6 4
def t4 : Vec := computedFixture 7 6 4
def s4 : Vec := computedFixture 5 6 4
def f4 : Nat→Bool := checkI 6 Data.p s3 d4 t4 s4 Data.cols
theorem c4_0 : rangeCheck 0 7 f4=true := by decide +kernel
theorem h4 : StepInput 6 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c4_0 (by omega) (by omega)
def d5 : Vec := computedFixture 6 6 5
def t5 : Vec := computedFixture 7 6 5
def s5 : Vec := computedFixture 5 6 5
def f5 : Nat→Bool := checkI 6 Data.p s4 d5 t5 s5 Data.cols
theorem c5_0 : rangeCheck 0 7 f5=true := by decide +kernel
theorem h5 : StepInput 6 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c5_0 (by omega) (by omega)
def d6 : Vec := computedFixture 6 6 6
def t6 : Vec := computedFixture 7 6 6
def s6 : Vec := computedFixture 5 6 6
def f6 : Nat→Bool := checkI 6 Data.p s5 d6 t6 s6 Data.cols
theorem c6_0 : rangeCheck 0 7 f6=true := by decide +kernel
theorem h6 : StepInput 6 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c6_0 (by omega) (by omega)
def d7 : Vec := computedFixture 6 6 7
def t7 : Vec := computedFixture 7 6 7
def s7 : Vec := computedFixture 5 6 7
def f7 : Nat→Bool := checkI 6 Data.p s6 d7 t7 s7 Data.cols
theorem c7_0 : rangeCheck 0 7 f7=true := by decide +kernel
theorem h7 : StepInput 6 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c7_0 (by omega) (by omega)
def d8 : Vec := computedFixture 6 6 8
def t8 : Vec := computedFixture 7 6 8
def s8 : Vec := computedFixture 5 6 8
def f8 : Nat→Bool := checkI 6 Data.p s7 d8 t8 s8 Data.cols
theorem c8_0 : rangeCheck 0 7 f8=true := by decide +kernel
theorem h8 : StepInput 6 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c8_0 (by omega) (by omega)
def d9 : Vec := computedFixture 6 6 9
def t9 : Vec := computedFixture 7 6 9
def s9 : Vec := computedFixture 5 6 9
def f9 : Nat→Bool := checkI 6 Data.p s8 d9 t9 s9 Data.cols
theorem c9_0 : rangeCheck 0 7 f9=true := by decide +kernel
theorem h9 : StepInput 6 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c9_0 (by omega) (by omega)
def d10 : Vec := computedFixture 6 6 10
def t10 : Vec := computedFixture 7 6 10
def s10 : Vec := computedFixture 5 6 10
def f10 : Nat→Bool := checkI 6 Data.p s9 d10 t10 s10 Data.cols
theorem c10_0 : rangeCheck 0 7 f10=true := by decide +kernel
theorem h10 : StepInput 6 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c10_0 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q006R10
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q006R10.h10

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q007R10
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 7 0
def d1 : Vec := computedFixture 6 7 1
def t1 : Vec := computedFixture 7 7 1
def s1 : Vec := computedFixture 5 7 1
def f1 : Nat→Bool := checkI 7 Data.p s0 d1 t1 s1 Data.cols
theorem c1_0 : rangeCheck 0 8 f1=true := by decide +kernel
theorem h1 : StepInput 7 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c1_0 (by omega) (by omega)
def d2 : Vec := computedFixture 6 7 2
def t2 : Vec := computedFixture 7 7 2
def s2 : Vec := computedFixture 5 7 2
def f2 : Nat→Bool := checkI 7 Data.p s1 d2 t2 s2 Data.cols
theorem c2_0 : rangeCheck 0 8 f2=true := by decide +kernel
theorem h2 : StepInput 7 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c2_0 (by omega) (by omega)
def d3 : Vec := computedFixture 6 7 3
def t3 : Vec := computedFixture 7 7 3
def s3 : Vec := computedFixture 5 7 3
def f3 : Nat→Bool := checkI 7 Data.p s2 d3 t3 s3 Data.cols
theorem c3_0 : rangeCheck 0 8 f3=true := by decide +kernel
theorem h3 : StepInput 7 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c3_0 (by omega) (by omega)
def d4 : Vec := computedFixture 6 7 4
def t4 : Vec := computedFixture 7 7 4
def s4 : Vec := computedFixture 5 7 4
def f4 : Nat→Bool := checkI 7 Data.p s3 d4 t4 s4 Data.cols
theorem c4_0 : rangeCheck 0 8 f4=true := by decide +kernel
theorem h4 : StepInput 7 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c4_0 (by omega) (by omega)
def d5 : Vec := computedFixture 6 7 5
def t5 : Vec := computedFixture 7 7 5
def s5 : Vec := computedFixture 5 7 5
def f5 : Nat→Bool := checkI 7 Data.p s4 d5 t5 s5 Data.cols
theorem c5_0 : rangeCheck 0 8 f5=true := by decide +kernel
theorem h5 : StepInput 7 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c5_0 (by omega) (by omega)
def d6 : Vec := computedFixture 6 7 6
def t6 : Vec := computedFixture 7 7 6
def s6 : Vec := computedFixture 5 7 6
def f6 : Nat→Bool := checkI 7 Data.p s5 d6 t6 s6 Data.cols
theorem c6_0 : rangeCheck 0 8 f6=true := by decide +kernel
theorem h6 : StepInput 7 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c6_0 (by omega) (by omega)
def d7 : Vec := computedFixture 6 7 7
def t7 : Vec := computedFixture 7 7 7
def s7 : Vec := computedFixture 5 7 7
def f7 : Nat→Bool := checkI 7 Data.p s6 d7 t7 s7 Data.cols
theorem c7_0 : rangeCheck 0 8 f7=true := by decide +kernel
theorem h7 : StepInput 7 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c7_0 (by omega) (by omega)
def d8 : Vec := computedFixture 6 7 8
def t8 : Vec := computedFixture 7 7 8
def s8 : Vec := computedFixture 5 7 8
def f8 : Nat→Bool := checkI 7 Data.p s7 d8 t8 s8 Data.cols
theorem c8_0 : rangeCheck 0 8 f8=true := by decide +kernel
theorem h8 : StepInput 7 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c8_0 (by omega) (by omega)
def d9 : Vec := computedFixture 6 7 9
def t9 : Vec := computedFixture 7 7 9
def s9 : Vec := computedFixture 5 7 9
def f9 : Nat→Bool := checkI 7 Data.p s8 d9 t9 s9 Data.cols
theorem c9_0 : rangeCheck 0 8 f9=true := by decide +kernel
theorem h9 : StepInput 7 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c9_0 (by omega) (by omega)
def d10 : Vec := computedFixture 6 7 10
def t10 : Vec := computedFixture 7 7 10
def s10 : Vec := computedFixture 5 7 10
def f10 : Nat→Bool := checkI 7 Data.p s9 d10 t10 s10 Data.cols
theorem c10_0 : rangeCheck 0 8 f10=true := by decide +kernel
theorem h10 : StepInput 7 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  exact checked_range c10_0 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q007R10
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q007R10.h10
