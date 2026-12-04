import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobals
import ShrincsGolfCandidate.Sparse2928.Proof.NumericStepCheck
import ShrincsGolfCandidate.Sparse2928.Proof.NumericStreamStep

set_option Elab.async false

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q036R10
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 36 0
def d1 : Vec := computedFixture 6 36 1
def t1 : Vec := computedFixture 7 36 1
def s1 : Vec := computedFixture 5 36 1
def f1 : Nat→Bool := checkI 36 Data.p s0 d1 t1 s1 Data.cols
theorem c1_0 : rangeCheck 0 8 f1=true := by decide +kernel
theorem c1_8 : rangeCheck 8 8 f1=true := by decide +kernel
theorem c1_16 : rangeCheck 16 8 f1=true := by decide +kernel
theorem c1_24 : rangeCheck 24 8 f1=true := by decide +kernel
theorem c1_32 : rangeCheck 32 5 f1=true := by decide +kernel
theorem h1 : StepInput 36 Data.p s0 d1 t1 s1 Data.cols := by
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
def d2 : Vec := computedFixture 6 36 2
def t2 : Vec := computedFixture 7 36 2
def s2 : Vec := computedFixture 5 36 2
def f2 : Nat→Bool := checkI 36 Data.p s1 d2 t2 s2 Data.cols
theorem c2_0 : rangeCheck 0 8 f2=true := by decide +kernel
theorem c2_8 : rangeCheck 8 8 f2=true := by decide +kernel
theorem c2_16 : rangeCheck 16 8 f2=true := by decide +kernel
theorem c2_24 : rangeCheck 24 8 f2=true := by decide +kernel
theorem c2_32 : rangeCheck 32 5 f2=true := by decide +kernel
theorem h2 : StepInput 36 Data.p s1 d2 t2 s2 Data.cols := by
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
def d3 : Vec := computedFixture 6 36 3
def t3 : Vec := computedFixture 7 36 3
def s3 : Vec := computedFixture 5 36 3
def f3 : Nat→Bool := checkI 36 Data.p s2 d3 t3 s3 Data.cols
theorem c3_0 : rangeCheck 0 8 f3=true := by decide +kernel
theorem c3_8 : rangeCheck 8 8 f3=true := by decide +kernel
theorem c3_16 : rangeCheck 16 8 f3=true := by decide +kernel
theorem c3_24 : rangeCheck 24 8 f3=true := by decide +kernel
theorem c3_32 : rangeCheck 32 5 f3=true := by decide +kernel
theorem h3 : StepInput 36 Data.p s2 d3 t3 s3 Data.cols := by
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
def d4 : Vec := computedFixture 6 36 4
def t4 : Vec := computedFixture 7 36 4
def s4 : Vec := computedFixture 5 36 4
def f4 : Nat→Bool := checkI 36 Data.p s3 d4 t4 s4 Data.cols
theorem c4_0 : rangeCheck 0 8 f4=true := by decide +kernel
theorem c4_8 : rangeCheck 8 8 f4=true := by decide +kernel
theorem c4_16 : rangeCheck 16 8 f4=true := by decide +kernel
theorem c4_24 : rangeCheck 24 8 f4=true := by decide +kernel
theorem c4_32 : rangeCheck 32 5 f4=true := by decide +kernel
theorem h4 : StepInput 36 Data.p s3 d4 t4 s4 Data.cols := by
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
def d5 : Vec := computedFixture 6 36 5
def t5 : Vec := computedFixture 7 36 5
def s5 : Vec := computedFixture 5 36 5
def f5 : Nat→Bool := checkI 36 Data.p s4 d5 t5 s5 Data.cols
theorem c5_0 : rangeCheck 0 8 f5=true := by decide +kernel
theorem c5_8 : rangeCheck 8 8 f5=true := by decide +kernel
theorem c5_16 : rangeCheck 16 8 f5=true := by decide +kernel
theorem c5_24 : rangeCheck 24 8 f5=true := by decide +kernel
theorem c5_32 : rangeCheck 32 5 f5=true := by decide +kernel
theorem h5 : StepInput 36 Data.p s4 d5 t5 s5 Data.cols := by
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
def d6 : Vec := computedFixture 6 36 6
def t6 : Vec := computedFixture 7 36 6
def s6 : Vec := computedFixture 5 36 6
def f6 : Nat→Bool := checkI 36 Data.p s5 d6 t6 s6 Data.cols
theorem c6_0 : rangeCheck 0 8 f6=true := by decide +kernel
theorem c6_8 : rangeCheck 8 8 f6=true := by decide +kernel
theorem c6_16 : rangeCheck 16 8 f6=true := by decide +kernel
theorem c6_24 : rangeCheck 24 8 f6=true := by decide +kernel
theorem c6_32 : rangeCheck 32 5 f6=true := by decide +kernel
theorem h6 : StepInput 36 Data.p s5 d6 t6 s6 Data.cols := by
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
def d7 : Vec := computedFixture 6 36 7
def t7 : Vec := computedFixture 7 36 7
def s7 : Vec := computedFixture 5 36 7
def f7 : Nat→Bool := checkI 36 Data.p s6 d7 t7 s7 Data.cols
theorem c7_0 : rangeCheck 0 8 f7=true := by decide +kernel
theorem c7_8 : rangeCheck 8 8 f7=true := by decide +kernel
theorem c7_16 : rangeCheck 16 8 f7=true := by decide +kernel
theorem c7_24 : rangeCheck 24 8 f7=true := by decide +kernel
theorem c7_32 : rangeCheck 32 5 f7=true := by decide +kernel
theorem h7 : StepInput 36 Data.p s6 d7 t7 s7 Data.cols := by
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
def d8 : Vec := computedFixture 6 36 8
def t8 : Vec := computedFixture 7 36 8
def s8 : Vec := computedFixture 5 36 8
def f8 : Nat→Bool := checkI 36 Data.p s7 d8 t8 s8 Data.cols
theorem c8_0 : rangeCheck 0 8 f8=true := by decide +kernel
theorem c8_8 : rangeCheck 8 8 f8=true := by decide +kernel
theorem c8_16 : rangeCheck 16 8 f8=true := by decide +kernel
theorem c8_24 : rangeCheck 24 8 f8=true := by decide +kernel
theorem c8_32 : rangeCheck 32 5 f8=true := by decide +kernel
theorem h8 : StepInput 36 Data.p s7 d8 t8 s8 Data.cols := by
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
def d9 : Vec := computedFixture 6 36 9
def t9 : Vec := computedFixture 7 36 9
def s9 : Vec := computedFixture 5 36 9
def f9 : Nat→Bool := checkI 36 Data.p s8 d9 t9 s9 Data.cols
theorem c9_0 : rangeCheck 0 8 f9=true := by decide +kernel
theorem c9_8 : rangeCheck 8 8 f9=true := by decide +kernel
theorem c9_16 : rangeCheck 16 8 f9=true := by decide +kernel
theorem c9_24 : rangeCheck 24 8 f9=true := by decide +kernel
theorem c9_32 : rangeCheck 32 5 f9=true := by decide +kernel
theorem h9 : StepInput 36 Data.p s8 d9 t9 s9 Data.cols := by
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
def d10 : Vec := computedFixture 6 36 10
def t10 : Vec := computedFixture 7 36 10
def s10 : Vec := computedFixture 5 36 10
def f10 : Nat→Bool := checkI 36 Data.p s9 d10 t10 s10 Data.cols
theorem c10_0 : rangeCheck 0 8 f10=true := by decide +kernel
theorem c10_8 : rangeCheck 8 8 f10=true := by decide +kernel
theorem c10_16 : rangeCheck 16 8 f10=true := by decide +kernel
theorem c10_24 : rangeCheck 24 8 f10=true := by decide +kernel
theorem c10_32 : rangeCheck 32 5 f10=true := by decide +kernel
theorem h10 : StepInput 36 Data.p s9 d10 t10 s10 Data.cols := by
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
end ShrincsGolfCandidate.Sparse2928.Numeric.Q036R10
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q036R10.h10

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q037R10S
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 37 0
def d1 : Vec := computedFixture 6 37 1
def t1 : Vec := computedFixture 7 37 1
def s1 : Vec := computedFixture 5 37 1
def f1 : Nat→Bool := streamI 37 Data.p s0 d1 t1 s1 Data.cols
theorem c1_0 : rangeCheck 0 4 f1=true := by decide +kernel
theorem c1_4 : rangeCheck 4 4 f1=true := by decide +kernel
theorem c1_8 : rangeCheck 8 4 f1=true := by decide +kernel
theorem c1_12 : rangeCheck 12 4 f1=true := by decide +kernel
theorem c1_16 : rangeCheck 16 4 f1=true := by decide +kernel
theorem c1_20 : rangeCheck 20 4 f1=true := by decide +kernel
theorem c1_24 : rangeCheck 24 4 f1=true := by decide +kernel
theorem c1_28 : rangeCheck 28 4 f1=true := by decide +kernel
theorem c1_32 : rangeCheck 32 4 f1=true := by decide +kernel
theorem c1_36 : rangeCheck 36 2 f1=true := by decide +kernel
theorem h1 : StepInput 37 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 6 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c1_0 c1_4) (concatenate 8 4 4 c1_8 c1_12)) (concatenate 16 8 8 (concatenate 16 4 4 c1_16 c1_20) (concatenate 24 4 4 c1_24 c1_28))) (concatenate 32 4 2 c1_32 c1_36)) (by omega) (by omega)
def d2 : Vec := computedFixture 6 37 2
def t2 : Vec := computedFixture 7 37 2
def s2 : Vec := computedFixture 5 37 2
def f2 : Nat→Bool := streamI 37 Data.p s1 d2 t2 s2 Data.cols
theorem c2_0 : rangeCheck 0 4 f2=true := by decide +kernel
theorem c2_4 : rangeCheck 4 4 f2=true := by decide +kernel
theorem c2_8 : rangeCheck 8 4 f2=true := by decide +kernel
theorem c2_12 : rangeCheck 12 4 f2=true := by decide +kernel
theorem c2_16 : rangeCheck 16 4 f2=true := by decide +kernel
theorem c2_20 : rangeCheck 20 4 f2=true := by decide +kernel
theorem c2_24 : rangeCheck 24 4 f2=true := by decide +kernel
theorem c2_28 : rangeCheck 28 4 f2=true := by decide +kernel
theorem c2_32 : rangeCheck 32 4 f2=true := by decide +kernel
theorem c2_36 : rangeCheck 36 2 f2=true := by decide +kernel
theorem h2 : StepInput 37 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 6 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c2_0 c2_4) (concatenate 8 4 4 c2_8 c2_12)) (concatenate 16 8 8 (concatenate 16 4 4 c2_16 c2_20) (concatenate 24 4 4 c2_24 c2_28))) (concatenate 32 4 2 c2_32 c2_36)) (by omega) (by omega)
def d3 : Vec := computedFixture 6 37 3
def t3 : Vec := computedFixture 7 37 3
def s3 : Vec := computedFixture 5 37 3
def f3 : Nat→Bool := streamI 37 Data.p s2 d3 t3 s3 Data.cols
theorem c3_0 : rangeCheck 0 4 f3=true := by decide +kernel
theorem c3_4 : rangeCheck 4 4 f3=true := by decide +kernel
theorem c3_8 : rangeCheck 8 4 f3=true := by decide +kernel
theorem c3_12 : rangeCheck 12 4 f3=true := by decide +kernel
theorem c3_16 : rangeCheck 16 4 f3=true := by decide +kernel
theorem c3_20 : rangeCheck 20 4 f3=true := by decide +kernel
theorem c3_24 : rangeCheck 24 4 f3=true := by decide +kernel
theorem c3_28 : rangeCheck 28 4 f3=true := by decide +kernel
theorem c3_32 : rangeCheck 32 4 f3=true := by decide +kernel
theorem c3_36 : rangeCheck 36 2 f3=true := by decide +kernel
theorem h3 : StepInput 37 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 6 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c3_0 c3_4) (concatenate 8 4 4 c3_8 c3_12)) (concatenate 16 8 8 (concatenate 16 4 4 c3_16 c3_20) (concatenate 24 4 4 c3_24 c3_28))) (concatenate 32 4 2 c3_32 c3_36)) (by omega) (by omega)
def d4 : Vec := computedFixture 6 37 4
def t4 : Vec := computedFixture 7 37 4
def s4 : Vec := computedFixture 5 37 4
def f4 : Nat→Bool := streamI 37 Data.p s3 d4 t4 s4 Data.cols
theorem c4_0 : rangeCheck 0 4 f4=true := by decide +kernel
theorem c4_4 : rangeCheck 4 4 f4=true := by decide +kernel
theorem c4_8 : rangeCheck 8 4 f4=true := by decide +kernel
theorem c4_12 : rangeCheck 12 4 f4=true := by decide +kernel
theorem c4_16 : rangeCheck 16 4 f4=true := by decide +kernel
theorem c4_20 : rangeCheck 20 4 f4=true := by decide +kernel
theorem c4_24 : rangeCheck 24 4 f4=true := by decide +kernel
theorem c4_28 : rangeCheck 28 4 f4=true := by decide +kernel
theorem c4_32 : rangeCheck 32 4 f4=true := by decide +kernel
theorem c4_36 : rangeCheck 36 2 f4=true := by decide +kernel
theorem h4 : StepInput 37 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 6 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c4_0 c4_4) (concatenate 8 4 4 c4_8 c4_12)) (concatenate 16 8 8 (concatenate 16 4 4 c4_16 c4_20) (concatenate 24 4 4 c4_24 c4_28))) (concatenate 32 4 2 c4_32 c4_36)) (by omega) (by omega)
def d5 : Vec := computedFixture 6 37 5
def t5 : Vec := computedFixture 7 37 5
def s5 : Vec := computedFixture 5 37 5
def f5 : Nat→Bool := streamI 37 Data.p s4 d5 t5 s5 Data.cols
theorem c5_0 : rangeCheck 0 4 f5=true := by decide +kernel
theorem c5_4 : rangeCheck 4 4 f5=true := by decide +kernel
theorem c5_8 : rangeCheck 8 4 f5=true := by decide +kernel
theorem c5_12 : rangeCheck 12 4 f5=true := by decide +kernel
theorem c5_16 : rangeCheck 16 4 f5=true := by decide +kernel
theorem c5_20 : rangeCheck 20 4 f5=true := by decide +kernel
theorem c5_24 : rangeCheck 24 4 f5=true := by decide +kernel
theorem c5_28 : rangeCheck 28 4 f5=true := by decide +kernel
theorem c5_32 : rangeCheck 32 4 f5=true := by decide +kernel
theorem c5_36 : rangeCheck 36 2 f5=true := by decide +kernel
theorem h5 : StepInput 37 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 6 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c5_0 c5_4) (concatenate 8 4 4 c5_8 c5_12)) (concatenate 16 8 8 (concatenate 16 4 4 c5_16 c5_20) (concatenate 24 4 4 c5_24 c5_28))) (concatenate 32 4 2 c5_32 c5_36)) (by omega) (by omega)
def d6 : Vec := computedFixture 6 37 6
def t6 : Vec := computedFixture 7 37 6
def s6 : Vec := computedFixture 5 37 6
def f6 : Nat→Bool := streamI 37 Data.p s5 d6 t6 s6 Data.cols
theorem c6_0 : rangeCheck 0 4 f6=true := by decide +kernel
theorem c6_4 : rangeCheck 4 4 f6=true := by decide +kernel
theorem c6_8 : rangeCheck 8 4 f6=true := by decide +kernel
theorem c6_12 : rangeCheck 12 4 f6=true := by decide +kernel
theorem c6_16 : rangeCheck 16 4 f6=true := by decide +kernel
theorem c6_20 : rangeCheck 20 4 f6=true := by decide +kernel
theorem c6_24 : rangeCheck 24 4 f6=true := by decide +kernel
theorem c6_28 : rangeCheck 28 4 f6=true := by decide +kernel
theorem c6_32 : rangeCheck 32 4 f6=true := by decide +kernel
theorem c6_36 : rangeCheck 36 2 f6=true := by decide +kernel
theorem h6 : StepInput 37 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 6 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c6_0 c6_4) (concatenate 8 4 4 c6_8 c6_12)) (concatenate 16 8 8 (concatenate 16 4 4 c6_16 c6_20) (concatenate 24 4 4 c6_24 c6_28))) (concatenate 32 4 2 c6_32 c6_36)) (by omega) (by omega)
def d7 : Vec := computedFixture 6 37 7
def t7 : Vec := computedFixture 7 37 7
def s7 : Vec := computedFixture 5 37 7
def f7 : Nat→Bool := streamI 37 Data.p s6 d7 t7 s7 Data.cols
theorem c7_0 : rangeCheck 0 4 f7=true := by decide +kernel
theorem c7_4 : rangeCheck 4 4 f7=true := by decide +kernel
theorem c7_8 : rangeCheck 8 4 f7=true := by decide +kernel
theorem c7_12 : rangeCheck 12 4 f7=true := by decide +kernel
theorem c7_16 : rangeCheck 16 4 f7=true := by decide +kernel
theorem c7_20 : rangeCheck 20 4 f7=true := by decide +kernel
theorem c7_24 : rangeCheck 24 4 f7=true := by decide +kernel
theorem c7_28 : rangeCheck 28 4 f7=true := by decide +kernel
theorem c7_32 : rangeCheck 32 4 f7=true := by decide +kernel
theorem c7_36 : rangeCheck 36 2 f7=true := by decide +kernel
theorem h7 : StepInput 37 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 6 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c7_0 c7_4) (concatenate 8 4 4 c7_8 c7_12)) (concatenate 16 8 8 (concatenate 16 4 4 c7_16 c7_20) (concatenate 24 4 4 c7_24 c7_28))) (concatenate 32 4 2 c7_32 c7_36)) (by omega) (by omega)
def d8 : Vec := computedFixture 6 37 8
def t8 : Vec := computedFixture 7 37 8
def s8 : Vec := computedFixture 5 37 8
def f8 : Nat→Bool := streamI 37 Data.p s7 d8 t8 s8 Data.cols
theorem c8_0 : rangeCheck 0 4 f8=true := by decide +kernel
theorem c8_4 : rangeCheck 4 4 f8=true := by decide +kernel
theorem c8_8 : rangeCheck 8 4 f8=true := by decide +kernel
theorem c8_12 : rangeCheck 12 4 f8=true := by decide +kernel
theorem c8_16 : rangeCheck 16 4 f8=true := by decide +kernel
theorem c8_20 : rangeCheck 20 4 f8=true := by decide +kernel
theorem c8_24 : rangeCheck 24 4 f8=true := by decide +kernel
theorem c8_28 : rangeCheck 28 4 f8=true := by decide +kernel
theorem c8_32 : rangeCheck 32 4 f8=true := by decide +kernel
theorem c8_36 : rangeCheck 36 2 f8=true := by decide +kernel
theorem h8 : StepInput 37 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 6 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c8_0 c8_4) (concatenate 8 4 4 c8_8 c8_12)) (concatenate 16 8 8 (concatenate 16 4 4 c8_16 c8_20) (concatenate 24 4 4 c8_24 c8_28))) (concatenate 32 4 2 c8_32 c8_36)) (by omega) (by omega)
def d9 : Vec := computedFixture 6 37 9
def t9 : Vec := computedFixture 7 37 9
def s9 : Vec := computedFixture 5 37 9
def f9 : Nat→Bool := streamI 37 Data.p s8 d9 t9 s9 Data.cols
theorem c9_0 : rangeCheck 0 4 f9=true := by decide +kernel
theorem c9_4 : rangeCheck 4 4 f9=true := by decide +kernel
theorem c9_8 : rangeCheck 8 4 f9=true := by decide +kernel
theorem c9_12 : rangeCheck 12 4 f9=true := by decide +kernel
theorem c9_16 : rangeCheck 16 4 f9=true := by decide +kernel
theorem c9_20 : rangeCheck 20 4 f9=true := by decide +kernel
theorem c9_24 : rangeCheck 24 4 f9=true := by decide +kernel
theorem c9_28 : rangeCheck 28 4 f9=true := by decide +kernel
theorem c9_32 : rangeCheck 32 4 f9=true := by decide +kernel
theorem c9_36 : rangeCheck 36 2 f9=true := by decide +kernel
theorem h9 : StepInput 37 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 6 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c9_0 c9_4) (concatenate 8 4 4 c9_8 c9_12)) (concatenate 16 8 8 (concatenate 16 4 4 c9_16 c9_20) (concatenate 24 4 4 c9_24 c9_28))) (concatenate 32 4 2 c9_32 c9_36)) (by omega) (by omega)
def d10 : Vec := computedFixture 6 37 10
def t10 : Vec := computedFixture 7 37 10
def s10 : Vec := computedFixture 5 37 10
def f10 : Nat→Bool := streamI 37 Data.p s9 d10 t10 s10 Data.cols
theorem c10_0 : rangeCheck 0 4 f10=true := by decide +kernel
theorem c10_4 : rangeCheck 4 4 f10=true := by decide +kernel
theorem c10_8 : rangeCheck 8 4 f10=true := by decide +kernel
theorem c10_12 : rangeCheck 12 4 f10=true := by decide +kernel
theorem c10_16 : rangeCheck 16 4 f10=true := by decide +kernel
theorem c10_20 : rangeCheck 20 4 f10=true := by decide +kernel
theorem c10_24 : rangeCheck 24 4 f10=true := by decide +kernel
theorem c10_28 : rangeCheck 28 4 f10=true := by decide +kernel
theorem c10_32 : rangeCheck 32 4 f10=true := by decide +kernel
theorem c10_36 : rangeCheck 36 2 f10=true := by decide +kernel
theorem h10 : StepInput 37 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 6 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c10_0 c10_4) (concatenate 8 4 4 c10_8 c10_12)) (concatenate 16 8 8 (concatenate 16 4 4 c10_16 c10_20) (concatenate 24 4 4 c10_24 c10_28))) (concatenate 32 4 2 c10_32 c10_36)) (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q037R10S
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q037R10S.h10

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q038R10S
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 38 0
def d1 : Vec := computedFixture 6 38 1
def t1 : Vec := computedFixture 7 38 1
def s1 : Vec := computedFixture 5 38 1
def f1 : Nat→Bool := streamI 38 Data.p s0 d1 t1 s1 Data.cols
theorem c1_0 : rangeCheck 0 4 f1=true := by decide +kernel
theorem c1_4 : rangeCheck 4 4 f1=true := by decide +kernel
theorem c1_8 : rangeCheck 8 4 f1=true := by decide +kernel
theorem c1_12 : rangeCheck 12 4 f1=true := by decide +kernel
theorem c1_16 : rangeCheck 16 4 f1=true := by decide +kernel
theorem c1_20 : rangeCheck 20 4 f1=true := by decide +kernel
theorem c1_24 : rangeCheck 24 4 f1=true := by decide +kernel
theorem c1_28 : rangeCheck 28 4 f1=true := by decide +kernel
theorem c1_32 : rangeCheck 32 4 f1=true := by decide +kernel
theorem c1_36 : rangeCheck 36 3 f1=true := by decide +kernel
theorem h1 : StepInput 38 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 7 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c1_0 c1_4) (concatenate 8 4 4 c1_8 c1_12)) (concatenate 16 8 8 (concatenate 16 4 4 c1_16 c1_20) (concatenate 24 4 4 c1_24 c1_28))) (concatenate 32 4 3 c1_32 c1_36)) (by omega) (by omega)
def d2 : Vec := computedFixture 6 38 2
def t2 : Vec := computedFixture 7 38 2
def s2 : Vec := computedFixture 5 38 2
def f2 : Nat→Bool := streamI 38 Data.p s1 d2 t2 s2 Data.cols
theorem c2_0 : rangeCheck 0 4 f2=true := by decide +kernel
theorem c2_4 : rangeCheck 4 4 f2=true := by decide +kernel
theorem c2_8 : rangeCheck 8 4 f2=true := by decide +kernel
theorem c2_12 : rangeCheck 12 4 f2=true := by decide +kernel
theorem c2_16 : rangeCheck 16 4 f2=true := by decide +kernel
theorem c2_20 : rangeCheck 20 4 f2=true := by decide +kernel
theorem c2_24 : rangeCheck 24 4 f2=true := by decide +kernel
theorem c2_28 : rangeCheck 28 4 f2=true := by decide +kernel
theorem c2_32 : rangeCheck 32 4 f2=true := by decide +kernel
theorem c2_36 : rangeCheck 36 3 f2=true := by decide +kernel
theorem h2 : StepInput 38 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 7 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c2_0 c2_4) (concatenate 8 4 4 c2_8 c2_12)) (concatenate 16 8 8 (concatenate 16 4 4 c2_16 c2_20) (concatenate 24 4 4 c2_24 c2_28))) (concatenate 32 4 3 c2_32 c2_36)) (by omega) (by omega)
def d3 : Vec := computedFixture 6 38 3
def t3 : Vec := computedFixture 7 38 3
def s3 : Vec := computedFixture 5 38 3
def f3 : Nat→Bool := streamI 38 Data.p s2 d3 t3 s3 Data.cols
theorem c3_0 : rangeCheck 0 4 f3=true := by decide +kernel
theorem c3_4 : rangeCheck 4 4 f3=true := by decide +kernel
theorem c3_8 : rangeCheck 8 4 f3=true := by decide +kernel
theorem c3_12 : rangeCheck 12 4 f3=true := by decide +kernel
theorem c3_16 : rangeCheck 16 4 f3=true := by decide +kernel
theorem c3_20 : rangeCheck 20 4 f3=true := by decide +kernel
theorem c3_24 : rangeCheck 24 4 f3=true := by decide +kernel
theorem c3_28 : rangeCheck 28 4 f3=true := by decide +kernel
theorem c3_32 : rangeCheck 32 4 f3=true := by decide +kernel
theorem c3_36 : rangeCheck 36 3 f3=true := by decide +kernel
theorem h3 : StepInput 38 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 7 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c3_0 c3_4) (concatenate 8 4 4 c3_8 c3_12)) (concatenate 16 8 8 (concatenate 16 4 4 c3_16 c3_20) (concatenate 24 4 4 c3_24 c3_28))) (concatenate 32 4 3 c3_32 c3_36)) (by omega) (by omega)
def d4 : Vec := computedFixture 6 38 4
def t4 : Vec := computedFixture 7 38 4
def s4 : Vec := computedFixture 5 38 4
def f4 : Nat→Bool := streamI 38 Data.p s3 d4 t4 s4 Data.cols
theorem c4_0 : rangeCheck 0 4 f4=true := by decide +kernel
theorem c4_4 : rangeCheck 4 4 f4=true := by decide +kernel
theorem c4_8 : rangeCheck 8 4 f4=true := by decide +kernel
theorem c4_12 : rangeCheck 12 4 f4=true := by decide +kernel
theorem c4_16 : rangeCheck 16 4 f4=true := by decide +kernel
theorem c4_20 : rangeCheck 20 4 f4=true := by decide +kernel
theorem c4_24 : rangeCheck 24 4 f4=true := by decide +kernel
theorem c4_28 : rangeCheck 28 4 f4=true := by decide +kernel
theorem c4_32 : rangeCheck 32 4 f4=true := by decide +kernel
theorem c4_36 : rangeCheck 36 3 f4=true := by decide +kernel
theorem h4 : StepInput 38 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 7 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c4_0 c4_4) (concatenate 8 4 4 c4_8 c4_12)) (concatenate 16 8 8 (concatenate 16 4 4 c4_16 c4_20) (concatenate 24 4 4 c4_24 c4_28))) (concatenate 32 4 3 c4_32 c4_36)) (by omega) (by omega)
def d5 : Vec := computedFixture 6 38 5
def t5 : Vec := computedFixture 7 38 5
def s5 : Vec := computedFixture 5 38 5
def f5 : Nat→Bool := streamI 38 Data.p s4 d5 t5 s5 Data.cols
theorem c5_0 : rangeCheck 0 4 f5=true := by decide +kernel
theorem c5_4 : rangeCheck 4 4 f5=true := by decide +kernel
theorem c5_8 : rangeCheck 8 4 f5=true := by decide +kernel
theorem c5_12 : rangeCheck 12 4 f5=true := by decide +kernel
theorem c5_16 : rangeCheck 16 4 f5=true := by decide +kernel
theorem c5_20 : rangeCheck 20 4 f5=true := by decide +kernel
theorem c5_24 : rangeCheck 24 4 f5=true := by decide +kernel
theorem c5_28 : rangeCheck 28 4 f5=true := by decide +kernel
theorem c5_32 : rangeCheck 32 4 f5=true := by decide +kernel
theorem c5_36 : rangeCheck 36 3 f5=true := by decide +kernel
theorem h5 : StepInput 38 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 7 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c5_0 c5_4) (concatenate 8 4 4 c5_8 c5_12)) (concatenate 16 8 8 (concatenate 16 4 4 c5_16 c5_20) (concatenate 24 4 4 c5_24 c5_28))) (concatenate 32 4 3 c5_32 c5_36)) (by omega) (by omega)
def d6 : Vec := computedFixture 6 38 6
def t6 : Vec := computedFixture 7 38 6
def s6 : Vec := computedFixture 5 38 6
def f6 : Nat→Bool := streamI 38 Data.p s5 d6 t6 s6 Data.cols
theorem c6_0 : rangeCheck 0 4 f6=true := by decide +kernel
theorem c6_4 : rangeCheck 4 4 f6=true := by decide +kernel
theorem c6_8 : rangeCheck 8 4 f6=true := by decide +kernel
theorem c6_12 : rangeCheck 12 4 f6=true := by decide +kernel
theorem c6_16 : rangeCheck 16 4 f6=true := by decide +kernel
theorem c6_20 : rangeCheck 20 4 f6=true := by decide +kernel
theorem c6_24 : rangeCheck 24 4 f6=true := by decide +kernel
theorem c6_28 : rangeCheck 28 4 f6=true := by decide +kernel
theorem c6_32 : rangeCheck 32 4 f6=true := by decide +kernel
theorem c6_36 : rangeCheck 36 3 f6=true := by decide +kernel
theorem h6 : StepInput 38 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 7 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c6_0 c6_4) (concatenate 8 4 4 c6_8 c6_12)) (concatenate 16 8 8 (concatenate 16 4 4 c6_16 c6_20) (concatenate 24 4 4 c6_24 c6_28))) (concatenate 32 4 3 c6_32 c6_36)) (by omega) (by omega)
def d7 : Vec := computedFixture 6 38 7
def t7 : Vec := computedFixture 7 38 7
def s7 : Vec := computedFixture 5 38 7
def f7 : Nat→Bool := streamI 38 Data.p s6 d7 t7 s7 Data.cols
theorem c7_0 : rangeCheck 0 4 f7=true := by decide +kernel
theorem c7_4 : rangeCheck 4 4 f7=true := by decide +kernel
theorem c7_8 : rangeCheck 8 4 f7=true := by decide +kernel
theorem c7_12 : rangeCheck 12 4 f7=true := by decide +kernel
theorem c7_16 : rangeCheck 16 4 f7=true := by decide +kernel
theorem c7_20 : rangeCheck 20 4 f7=true := by decide +kernel
theorem c7_24 : rangeCheck 24 4 f7=true := by decide +kernel
theorem c7_28 : rangeCheck 28 4 f7=true := by decide +kernel
theorem c7_32 : rangeCheck 32 4 f7=true := by decide +kernel
theorem c7_36 : rangeCheck 36 3 f7=true := by decide +kernel
theorem h7 : StepInput 38 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 7 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c7_0 c7_4) (concatenate 8 4 4 c7_8 c7_12)) (concatenate 16 8 8 (concatenate 16 4 4 c7_16 c7_20) (concatenate 24 4 4 c7_24 c7_28))) (concatenate 32 4 3 c7_32 c7_36)) (by omega) (by omega)
def d8 : Vec := computedFixture 6 38 8
def t8 : Vec := computedFixture 7 38 8
def s8 : Vec := computedFixture 5 38 8
def f8 : Nat→Bool := streamI 38 Data.p s7 d8 t8 s8 Data.cols
theorem c8_0 : rangeCheck 0 4 f8=true := by decide +kernel
theorem c8_4 : rangeCheck 4 4 f8=true := by decide +kernel
theorem c8_8 : rangeCheck 8 4 f8=true := by decide +kernel
theorem c8_12 : rangeCheck 12 4 f8=true := by decide +kernel
theorem c8_16 : rangeCheck 16 4 f8=true := by decide +kernel
theorem c8_20 : rangeCheck 20 4 f8=true := by decide +kernel
theorem c8_24 : rangeCheck 24 4 f8=true := by decide +kernel
theorem c8_28 : rangeCheck 28 4 f8=true := by decide +kernel
theorem c8_32 : rangeCheck 32 4 f8=true := by decide +kernel
theorem c8_36 : rangeCheck 36 3 f8=true := by decide +kernel
theorem h8 : StepInput 38 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 7 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c8_0 c8_4) (concatenate 8 4 4 c8_8 c8_12)) (concatenate 16 8 8 (concatenate 16 4 4 c8_16 c8_20) (concatenate 24 4 4 c8_24 c8_28))) (concatenate 32 4 3 c8_32 c8_36)) (by omega) (by omega)
def d9 : Vec := computedFixture 6 38 9
def t9 : Vec := computedFixture 7 38 9
def s9 : Vec := computedFixture 5 38 9
def f9 : Nat→Bool := streamI 38 Data.p s8 d9 t9 s9 Data.cols
theorem c9_0 : rangeCheck 0 4 f9=true := by decide +kernel
theorem c9_4 : rangeCheck 4 4 f9=true := by decide +kernel
theorem c9_8 : rangeCheck 8 4 f9=true := by decide +kernel
theorem c9_12 : rangeCheck 12 4 f9=true := by decide +kernel
theorem c9_16 : rangeCheck 16 4 f9=true := by decide +kernel
theorem c9_20 : rangeCheck 20 4 f9=true := by decide +kernel
theorem c9_24 : rangeCheck 24 4 f9=true := by decide +kernel
theorem c9_28 : rangeCheck 28 4 f9=true := by decide +kernel
theorem c9_32 : rangeCheck 32 4 f9=true := by decide +kernel
theorem c9_36 : rangeCheck 36 3 f9=true := by decide +kernel
theorem h9 : StepInput 38 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 7 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c9_0 c9_4) (concatenate 8 4 4 c9_8 c9_12)) (concatenate 16 8 8 (concatenate 16 4 4 c9_16 c9_20) (concatenate 24 4 4 c9_24 c9_28))) (concatenate 32 4 3 c9_32 c9_36)) (by omega) (by omega)
def d10 : Vec := computedFixture 6 38 10
def t10 : Vec := computedFixture 7 38 10
def s10 : Vec := computedFixture 5 38 10
def f10 : Nat→Bool := streamI 38 Data.p s9 d10 t10 s10 Data.cols
theorem c10_0 : rangeCheck 0 4 f10=true := by decide +kernel
theorem c10_4 : rangeCheck 4 4 f10=true := by decide +kernel
theorem c10_8 : rangeCheck 8 4 f10=true := by decide +kernel
theorem c10_12 : rangeCheck 12 4 f10=true := by decide +kernel
theorem c10_16 : rangeCheck 16 4 f10=true := by decide +kernel
theorem c10_20 : rangeCheck 20 4 f10=true := by decide +kernel
theorem c10_24 : rangeCheck 24 4 f10=true := by decide +kernel
theorem c10_28 : rangeCheck 28 4 f10=true := by decide +kernel
theorem c10_32 : rangeCheck 32 4 f10=true := by decide +kernel
theorem c10_36 : rangeCheck 36 3 f10=true := by decide +kernel
theorem h10 : StepInput 38 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 7 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c10_0 c10_4) (concatenate 8 4 4 c10_8 c10_12)) (concatenate 16 8 8 (concatenate 16 4 4 c10_16 c10_20) (concatenate 24 4 4 c10_24 c10_28))) (concatenate 32 4 3 c10_32 c10_36)) (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q038R10S
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q038R10S.h10

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q039R10S
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 39 0
def d1 : Vec := computedFixture 6 39 1
def t1 : Vec := computedFixture 7 39 1
def s1 : Vec := computedFixture 5 39 1
def f1 : Nat→Bool := streamI 39 Data.p s0 d1 t1 s1 Data.cols
theorem c1_0 : rangeCheck 0 4 f1=true := by decide +kernel
theorem c1_4 : rangeCheck 4 4 f1=true := by decide +kernel
theorem c1_8 : rangeCheck 8 4 f1=true := by decide +kernel
theorem c1_12 : rangeCheck 12 4 f1=true := by decide +kernel
theorem c1_16 : rangeCheck 16 4 f1=true := by decide +kernel
theorem c1_20 : rangeCheck 20 4 f1=true := by decide +kernel
theorem c1_24 : rangeCheck 24 4 f1=true := by decide +kernel
theorem c1_28 : rangeCheck 28 4 f1=true := by decide +kernel
theorem c1_32 : rangeCheck 32 4 f1=true := by decide +kernel
theorem c1_36 : rangeCheck 36 4 f1=true := by decide +kernel
theorem h1 : StepInput 39 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 8 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c1_0 c1_4) (concatenate 8 4 4 c1_8 c1_12)) (concatenate 16 8 8 (concatenate 16 4 4 c1_16 c1_20) (concatenate 24 4 4 c1_24 c1_28))) (concatenate 32 4 4 c1_32 c1_36)) (by omega) (by omega)
def d2 : Vec := computedFixture 6 39 2
def t2 : Vec := computedFixture 7 39 2
def s2 : Vec := computedFixture 5 39 2
def f2 : Nat→Bool := streamI 39 Data.p s1 d2 t2 s2 Data.cols
theorem c2_0 : rangeCheck 0 4 f2=true := by decide +kernel
theorem c2_4 : rangeCheck 4 4 f2=true := by decide +kernel
theorem c2_8 : rangeCheck 8 4 f2=true := by decide +kernel
theorem c2_12 : rangeCheck 12 4 f2=true := by decide +kernel
theorem c2_16 : rangeCheck 16 4 f2=true := by decide +kernel
theorem c2_20 : rangeCheck 20 4 f2=true := by decide +kernel
theorem c2_24 : rangeCheck 24 4 f2=true := by decide +kernel
theorem c2_28 : rangeCheck 28 4 f2=true := by decide +kernel
theorem c2_32 : rangeCheck 32 4 f2=true := by decide +kernel
theorem c2_36 : rangeCheck 36 4 f2=true := by decide +kernel
theorem h2 : StepInput 39 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 8 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c2_0 c2_4) (concatenate 8 4 4 c2_8 c2_12)) (concatenate 16 8 8 (concatenate 16 4 4 c2_16 c2_20) (concatenate 24 4 4 c2_24 c2_28))) (concatenate 32 4 4 c2_32 c2_36)) (by omega) (by omega)
def d3 : Vec := computedFixture 6 39 3
def t3 : Vec := computedFixture 7 39 3
def s3 : Vec := computedFixture 5 39 3
def f3 : Nat→Bool := streamI 39 Data.p s2 d3 t3 s3 Data.cols
theorem c3_0 : rangeCheck 0 4 f3=true := by decide +kernel
theorem c3_4 : rangeCheck 4 4 f3=true := by decide +kernel
theorem c3_8 : rangeCheck 8 4 f3=true := by decide +kernel
theorem c3_12 : rangeCheck 12 4 f3=true := by decide +kernel
theorem c3_16 : rangeCheck 16 4 f3=true := by decide +kernel
theorem c3_20 : rangeCheck 20 4 f3=true := by decide +kernel
theorem c3_24 : rangeCheck 24 4 f3=true := by decide +kernel
theorem c3_28 : rangeCheck 28 4 f3=true := by decide +kernel
theorem c3_32 : rangeCheck 32 4 f3=true := by decide +kernel
theorem c3_36 : rangeCheck 36 4 f3=true := by decide +kernel
theorem h3 : StepInput 39 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 8 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c3_0 c3_4) (concatenate 8 4 4 c3_8 c3_12)) (concatenate 16 8 8 (concatenate 16 4 4 c3_16 c3_20) (concatenate 24 4 4 c3_24 c3_28))) (concatenate 32 4 4 c3_32 c3_36)) (by omega) (by omega)
def d4 : Vec := computedFixture 6 39 4
def t4 : Vec := computedFixture 7 39 4
def s4 : Vec := computedFixture 5 39 4
def f4 : Nat→Bool := streamI 39 Data.p s3 d4 t4 s4 Data.cols
theorem c4_0 : rangeCheck 0 4 f4=true := by decide +kernel
theorem c4_4 : rangeCheck 4 4 f4=true := by decide +kernel
theorem c4_8 : rangeCheck 8 4 f4=true := by decide +kernel
theorem c4_12 : rangeCheck 12 4 f4=true := by decide +kernel
theorem c4_16 : rangeCheck 16 4 f4=true := by decide +kernel
theorem c4_20 : rangeCheck 20 4 f4=true := by decide +kernel
theorem c4_24 : rangeCheck 24 4 f4=true := by decide +kernel
theorem c4_28 : rangeCheck 28 4 f4=true := by decide +kernel
theorem c4_32 : rangeCheck 32 4 f4=true := by decide +kernel
theorem c4_36 : rangeCheck 36 4 f4=true := by decide +kernel
theorem h4 : StepInput 39 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 8 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c4_0 c4_4) (concatenate 8 4 4 c4_8 c4_12)) (concatenate 16 8 8 (concatenate 16 4 4 c4_16 c4_20) (concatenate 24 4 4 c4_24 c4_28))) (concatenate 32 4 4 c4_32 c4_36)) (by omega) (by omega)
def d5 : Vec := computedFixture 6 39 5
def t5 : Vec := computedFixture 7 39 5
def s5 : Vec := computedFixture 5 39 5
def f5 : Nat→Bool := streamI 39 Data.p s4 d5 t5 s5 Data.cols
theorem c5_0 : rangeCheck 0 4 f5=true := by decide +kernel
theorem c5_4 : rangeCheck 4 4 f5=true := by decide +kernel
theorem c5_8 : rangeCheck 8 4 f5=true := by decide +kernel
theorem c5_12 : rangeCheck 12 4 f5=true := by decide +kernel
theorem c5_16 : rangeCheck 16 4 f5=true := by decide +kernel
theorem c5_20 : rangeCheck 20 4 f5=true := by decide +kernel
theorem c5_24 : rangeCheck 24 4 f5=true := by decide +kernel
theorem c5_28 : rangeCheck 28 4 f5=true := by decide +kernel
theorem c5_32 : rangeCheck 32 4 f5=true := by decide +kernel
theorem c5_36 : rangeCheck 36 4 f5=true := by decide +kernel
theorem h5 : StepInput 39 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 8 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c5_0 c5_4) (concatenate 8 4 4 c5_8 c5_12)) (concatenate 16 8 8 (concatenate 16 4 4 c5_16 c5_20) (concatenate 24 4 4 c5_24 c5_28))) (concatenate 32 4 4 c5_32 c5_36)) (by omega) (by omega)
def d6 : Vec := computedFixture 6 39 6
def t6 : Vec := computedFixture 7 39 6
def s6 : Vec := computedFixture 5 39 6
def f6 : Nat→Bool := streamI 39 Data.p s5 d6 t6 s6 Data.cols
theorem c6_0 : rangeCheck 0 4 f6=true := by decide +kernel
theorem c6_4 : rangeCheck 4 4 f6=true := by decide +kernel
theorem c6_8 : rangeCheck 8 4 f6=true := by decide +kernel
theorem c6_12 : rangeCheck 12 4 f6=true := by decide +kernel
theorem c6_16 : rangeCheck 16 4 f6=true := by decide +kernel
theorem c6_20 : rangeCheck 20 4 f6=true := by decide +kernel
theorem c6_24 : rangeCheck 24 4 f6=true := by decide +kernel
theorem c6_28 : rangeCheck 28 4 f6=true := by decide +kernel
theorem c6_32 : rangeCheck 32 4 f6=true := by decide +kernel
theorem c6_36 : rangeCheck 36 4 f6=true := by decide +kernel
theorem h6 : StepInput 39 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 8 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c6_0 c6_4) (concatenate 8 4 4 c6_8 c6_12)) (concatenate 16 8 8 (concatenate 16 4 4 c6_16 c6_20) (concatenate 24 4 4 c6_24 c6_28))) (concatenate 32 4 4 c6_32 c6_36)) (by omega) (by omega)
def d7 : Vec := computedFixture 6 39 7
def t7 : Vec := computedFixture 7 39 7
def s7 : Vec := computedFixture 5 39 7
def f7 : Nat→Bool := streamI 39 Data.p s6 d7 t7 s7 Data.cols
theorem c7_0 : rangeCheck 0 4 f7=true := by decide +kernel
theorem c7_4 : rangeCheck 4 4 f7=true := by decide +kernel
theorem c7_8 : rangeCheck 8 4 f7=true := by decide +kernel
theorem c7_12 : rangeCheck 12 4 f7=true := by decide +kernel
theorem c7_16 : rangeCheck 16 4 f7=true := by decide +kernel
theorem c7_20 : rangeCheck 20 4 f7=true := by decide +kernel
theorem c7_24 : rangeCheck 24 4 f7=true := by decide +kernel
theorem c7_28 : rangeCheck 28 4 f7=true := by decide +kernel
theorem c7_32 : rangeCheck 32 4 f7=true := by decide +kernel
theorem c7_36 : rangeCheck 36 4 f7=true := by decide +kernel
theorem h7 : StepInput 39 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 8 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c7_0 c7_4) (concatenate 8 4 4 c7_8 c7_12)) (concatenate 16 8 8 (concatenate 16 4 4 c7_16 c7_20) (concatenate 24 4 4 c7_24 c7_28))) (concatenate 32 4 4 c7_32 c7_36)) (by omega) (by omega)
def d8 : Vec := computedFixture 6 39 8
def t8 : Vec := computedFixture 7 39 8
def s8 : Vec := computedFixture 5 39 8
def f8 : Nat→Bool := streamI 39 Data.p s7 d8 t8 s8 Data.cols
theorem c8_0 : rangeCheck 0 4 f8=true := by decide +kernel
theorem c8_4 : rangeCheck 4 4 f8=true := by decide +kernel
theorem c8_8 : rangeCheck 8 4 f8=true := by decide +kernel
theorem c8_12 : rangeCheck 12 4 f8=true := by decide +kernel
theorem c8_16 : rangeCheck 16 4 f8=true := by decide +kernel
theorem c8_20 : rangeCheck 20 4 f8=true := by decide +kernel
theorem c8_24 : rangeCheck 24 4 f8=true := by decide +kernel
theorem c8_28 : rangeCheck 28 4 f8=true := by decide +kernel
theorem c8_32 : rangeCheck 32 4 f8=true := by decide +kernel
theorem c8_36 : rangeCheck 36 4 f8=true := by decide +kernel
theorem h8 : StepInput 39 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 8 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c8_0 c8_4) (concatenate 8 4 4 c8_8 c8_12)) (concatenate 16 8 8 (concatenate 16 4 4 c8_16 c8_20) (concatenate 24 4 4 c8_24 c8_28))) (concatenate 32 4 4 c8_32 c8_36)) (by omega) (by omega)
def d9 : Vec := computedFixture 6 39 9
def t9 : Vec := computedFixture 7 39 9
def s9 : Vec := computedFixture 5 39 9
def f9 : Nat→Bool := streamI 39 Data.p s8 d9 t9 s9 Data.cols
theorem c9_0 : rangeCheck 0 4 f9=true := by decide +kernel
theorem c9_4 : rangeCheck 4 4 f9=true := by decide +kernel
theorem c9_8 : rangeCheck 8 4 f9=true := by decide +kernel
theorem c9_12 : rangeCheck 12 4 f9=true := by decide +kernel
theorem c9_16 : rangeCheck 16 4 f9=true := by decide +kernel
theorem c9_20 : rangeCheck 20 4 f9=true := by decide +kernel
theorem c9_24 : rangeCheck 24 4 f9=true := by decide +kernel
theorem c9_28 : rangeCheck 28 4 f9=true := by decide +kernel
theorem c9_32 : rangeCheck 32 4 f9=true := by decide +kernel
theorem c9_36 : rangeCheck 36 4 f9=true := by decide +kernel
theorem h9 : StepInput 39 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 8 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c9_0 c9_4) (concatenate 8 4 4 c9_8 c9_12)) (concatenate 16 8 8 (concatenate 16 4 4 c9_16 c9_20) (concatenate 24 4 4 c9_24 c9_28))) (concatenate 32 4 4 c9_32 c9_36)) (by omega) (by omega)
def d10 : Vec := computedFixture 6 39 10
def t10 : Vec := computedFixture 7 39 10
def s10 : Vec := computedFixture 5 39 10
def f10 : Nat→Bool := streamI 39 Data.p s9 d10 t10 s10 Data.cols
theorem c10_0 : rangeCheck 0 4 f10=true := by decide +kernel
theorem c10_4 : rangeCheck 4 4 f10=true := by decide +kernel
theorem c10_8 : rangeCheck 8 4 f10=true := by decide +kernel
theorem c10_12 : rangeCheck 12 4 f10=true := by decide +kernel
theorem c10_16 : rangeCheck 16 4 f10=true := by decide +kernel
theorem c10_20 : rangeCheck 20 4 f10=true := by decide +kernel
theorem c10_24 : rangeCheck 24 4 f10=true := by decide +kernel
theorem c10_28 : rangeCheck 28 4 f10=true := by decide +kernel
theorem c10_32 : rangeCheck 32 4 f10=true := by decide +kernel
theorem c10_36 : rangeCheck 36 4 f10=true := by decide +kernel
theorem h10 : StepInput 39 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 8 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c10_0 c10_4) (concatenate 8 4 4 c10_8 c10_12)) (concatenate 16 8 8 (concatenate 16 4 4 c10_16 c10_20) (concatenate 24 4 4 c10_24 c10_28))) (concatenate 32 4 4 c10_32 c10_36)) (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q039R10S
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q039R10S.h10
