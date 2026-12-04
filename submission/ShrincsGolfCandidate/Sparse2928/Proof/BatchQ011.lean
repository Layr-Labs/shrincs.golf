import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobals
import ShrincsGolfCandidate.Sparse2928.Proof.NumericStreamStep

set_option Elab.async false

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q044R10S
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 44 0
def d1 : Vec := computedFixture 6 44 1
def t1 : Vec := computedFixture 7 44 1
def s1 : Vec := computedFixture 5 44 1
def f1 : Nat→Bool := streamI 44 Data.p s0 d1 t1 s1 Data.cols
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
theorem c1_40 : rangeCheck 40 4 f1=true := by decide +kernel
theorem c1_44 : rangeCheck 44 1 f1=true := by decide +kernel
theorem h1 : StepInput 44 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 13 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c1_0 c1_4) (concatenate 8 4 4 c1_8 c1_12)) (concatenate 16 8 8 (concatenate 16 4 4 c1_16 c1_20) (concatenate 24 4 4 c1_24 c1_28))) (concatenate 32 8 5 (concatenate 32 4 4 c1_32 c1_36) (concatenate 40 4 1 c1_40 c1_44))) (by omega) (by omega)
def d2 : Vec := computedFixture 6 44 2
def t2 : Vec := computedFixture 7 44 2
def s2 : Vec := computedFixture 5 44 2
def f2 : Nat→Bool := streamI 44 Data.p s1 d2 t2 s2 Data.cols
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
theorem c2_40 : rangeCheck 40 4 f2=true := by decide +kernel
theorem c2_44 : rangeCheck 44 1 f2=true := by decide +kernel
theorem h2 : StepInput 44 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 13 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c2_0 c2_4) (concatenate 8 4 4 c2_8 c2_12)) (concatenate 16 8 8 (concatenate 16 4 4 c2_16 c2_20) (concatenate 24 4 4 c2_24 c2_28))) (concatenate 32 8 5 (concatenate 32 4 4 c2_32 c2_36) (concatenate 40 4 1 c2_40 c2_44))) (by omega) (by omega)
def d3 : Vec := computedFixture 6 44 3
def t3 : Vec := computedFixture 7 44 3
def s3 : Vec := computedFixture 5 44 3
def f3 : Nat→Bool := streamI 44 Data.p s2 d3 t3 s3 Data.cols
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
theorem c3_40 : rangeCheck 40 4 f3=true := by decide +kernel
theorem c3_44 : rangeCheck 44 1 f3=true := by decide +kernel
theorem h3 : StepInput 44 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 13 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c3_0 c3_4) (concatenate 8 4 4 c3_8 c3_12)) (concatenate 16 8 8 (concatenate 16 4 4 c3_16 c3_20) (concatenate 24 4 4 c3_24 c3_28))) (concatenate 32 8 5 (concatenate 32 4 4 c3_32 c3_36) (concatenate 40 4 1 c3_40 c3_44))) (by omega) (by omega)
def d4 : Vec := computedFixture 6 44 4
def t4 : Vec := computedFixture 7 44 4
def s4 : Vec := computedFixture 5 44 4
def f4 : Nat→Bool := streamI 44 Data.p s3 d4 t4 s4 Data.cols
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
theorem c4_40 : rangeCheck 40 4 f4=true := by decide +kernel
theorem c4_44 : rangeCheck 44 1 f4=true := by decide +kernel
theorem h4 : StepInput 44 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 13 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c4_0 c4_4) (concatenate 8 4 4 c4_8 c4_12)) (concatenate 16 8 8 (concatenate 16 4 4 c4_16 c4_20) (concatenate 24 4 4 c4_24 c4_28))) (concatenate 32 8 5 (concatenate 32 4 4 c4_32 c4_36) (concatenate 40 4 1 c4_40 c4_44))) (by omega) (by omega)
def d5 : Vec := computedFixture 6 44 5
def t5 : Vec := computedFixture 7 44 5
def s5 : Vec := computedFixture 5 44 5
def f5 : Nat→Bool := streamI 44 Data.p s4 d5 t5 s5 Data.cols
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
theorem c5_40 : rangeCheck 40 4 f5=true := by decide +kernel
theorem c5_44 : rangeCheck 44 1 f5=true := by decide +kernel
theorem h5 : StepInput 44 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 13 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c5_0 c5_4) (concatenate 8 4 4 c5_8 c5_12)) (concatenate 16 8 8 (concatenate 16 4 4 c5_16 c5_20) (concatenate 24 4 4 c5_24 c5_28))) (concatenate 32 8 5 (concatenate 32 4 4 c5_32 c5_36) (concatenate 40 4 1 c5_40 c5_44))) (by omega) (by omega)
def d6 : Vec := computedFixture 6 44 6
def t6 : Vec := computedFixture 7 44 6
def s6 : Vec := computedFixture 5 44 6
def f6 : Nat→Bool := streamI 44 Data.p s5 d6 t6 s6 Data.cols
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
theorem c6_40 : rangeCheck 40 4 f6=true := by decide +kernel
theorem c6_44 : rangeCheck 44 1 f6=true := by decide +kernel
theorem h6 : StepInput 44 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 13 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c6_0 c6_4) (concatenate 8 4 4 c6_8 c6_12)) (concatenate 16 8 8 (concatenate 16 4 4 c6_16 c6_20) (concatenate 24 4 4 c6_24 c6_28))) (concatenate 32 8 5 (concatenate 32 4 4 c6_32 c6_36) (concatenate 40 4 1 c6_40 c6_44))) (by omega) (by omega)
def d7 : Vec := computedFixture 6 44 7
def t7 : Vec := computedFixture 7 44 7
def s7 : Vec := computedFixture 5 44 7
def f7 : Nat→Bool := streamI 44 Data.p s6 d7 t7 s7 Data.cols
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
theorem c7_40 : rangeCheck 40 4 f7=true := by decide +kernel
theorem c7_44 : rangeCheck 44 1 f7=true := by decide +kernel
theorem h7 : StepInput 44 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 13 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c7_0 c7_4) (concatenate 8 4 4 c7_8 c7_12)) (concatenate 16 8 8 (concatenate 16 4 4 c7_16 c7_20) (concatenate 24 4 4 c7_24 c7_28))) (concatenate 32 8 5 (concatenate 32 4 4 c7_32 c7_36) (concatenate 40 4 1 c7_40 c7_44))) (by omega) (by omega)
def d8 : Vec := computedFixture 6 44 8
def t8 : Vec := computedFixture 7 44 8
def s8 : Vec := computedFixture 5 44 8
def f8 : Nat→Bool := streamI 44 Data.p s7 d8 t8 s8 Data.cols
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
theorem c8_40 : rangeCheck 40 4 f8=true := by decide +kernel
theorem c8_44 : rangeCheck 44 1 f8=true := by decide +kernel
theorem h8 : StepInput 44 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 13 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c8_0 c8_4) (concatenate 8 4 4 c8_8 c8_12)) (concatenate 16 8 8 (concatenate 16 4 4 c8_16 c8_20) (concatenate 24 4 4 c8_24 c8_28))) (concatenate 32 8 5 (concatenate 32 4 4 c8_32 c8_36) (concatenate 40 4 1 c8_40 c8_44))) (by omega) (by omega)
def d9 : Vec := computedFixture 6 44 9
def t9 : Vec := computedFixture 7 44 9
def s9 : Vec := computedFixture 5 44 9
def f9 : Nat→Bool := streamI 44 Data.p s8 d9 t9 s9 Data.cols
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
theorem c9_40 : rangeCheck 40 4 f9=true := by decide +kernel
theorem c9_44 : rangeCheck 44 1 f9=true := by decide +kernel
theorem h9 : StepInput 44 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 13 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c9_0 c9_4) (concatenate 8 4 4 c9_8 c9_12)) (concatenate 16 8 8 (concatenate 16 4 4 c9_16 c9_20) (concatenate 24 4 4 c9_24 c9_28))) (concatenate 32 8 5 (concatenate 32 4 4 c9_32 c9_36) (concatenate 40 4 1 c9_40 c9_44))) (by omega) (by omega)
def d10 : Vec := computedFixture 6 44 10
def t10 : Vec := computedFixture 7 44 10
def s10 : Vec := computedFixture 5 44 10
def f10 : Nat→Bool := streamI 44 Data.p s9 d10 t10 s10 Data.cols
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
theorem c10_40 : rangeCheck 40 4 f10=true := by decide +kernel
theorem c10_44 : rangeCheck 44 1 f10=true := by decide +kernel
theorem h10 : StepInput 44 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 13 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c10_0 c10_4) (concatenate 8 4 4 c10_8 c10_12)) (concatenate 16 8 8 (concatenate 16 4 4 c10_16 c10_20) (concatenate 24 4 4 c10_24 c10_28))) (concatenate 32 8 5 (concatenate 32 4 4 c10_32 c10_36) (concatenate 40 4 1 c10_40 c10_44))) (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q044R10S
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q044R10S.h10

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q045R10S
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 45 0
def d1 : Vec := computedFixture 6 45 1
def t1 : Vec := computedFixture 7 45 1
def s1 : Vec := computedFixture 5 45 1
def f1 : Nat→Bool := streamI 45 Data.p s0 d1 t1 s1 Data.cols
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
theorem c1_40 : rangeCheck 40 4 f1=true := by decide +kernel
theorem c1_44 : rangeCheck 44 2 f1=true := by decide +kernel
theorem h1 : StepInput 45 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 14 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c1_0 c1_4) (concatenate 8 4 4 c1_8 c1_12)) (concatenate 16 8 8 (concatenate 16 4 4 c1_16 c1_20) (concatenate 24 4 4 c1_24 c1_28))) (concatenate 32 8 6 (concatenate 32 4 4 c1_32 c1_36) (concatenate 40 4 2 c1_40 c1_44))) (by omega) (by omega)
def d2 : Vec := computedFixture 6 45 2
def t2 : Vec := computedFixture 7 45 2
def s2 : Vec := computedFixture 5 45 2
def f2 : Nat→Bool := streamI 45 Data.p s1 d2 t2 s2 Data.cols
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
theorem c2_40 : rangeCheck 40 4 f2=true := by decide +kernel
theorem c2_44 : rangeCheck 44 2 f2=true := by decide +kernel
theorem h2 : StepInput 45 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 14 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c2_0 c2_4) (concatenate 8 4 4 c2_8 c2_12)) (concatenate 16 8 8 (concatenate 16 4 4 c2_16 c2_20) (concatenate 24 4 4 c2_24 c2_28))) (concatenate 32 8 6 (concatenate 32 4 4 c2_32 c2_36) (concatenate 40 4 2 c2_40 c2_44))) (by omega) (by omega)
def d3 : Vec := computedFixture 6 45 3
def t3 : Vec := computedFixture 7 45 3
def s3 : Vec := computedFixture 5 45 3
def f3 : Nat→Bool := streamI 45 Data.p s2 d3 t3 s3 Data.cols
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
theorem c3_40 : rangeCheck 40 4 f3=true := by decide +kernel
theorem c3_44 : rangeCheck 44 2 f3=true := by decide +kernel
theorem h3 : StepInput 45 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 14 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c3_0 c3_4) (concatenate 8 4 4 c3_8 c3_12)) (concatenate 16 8 8 (concatenate 16 4 4 c3_16 c3_20) (concatenate 24 4 4 c3_24 c3_28))) (concatenate 32 8 6 (concatenate 32 4 4 c3_32 c3_36) (concatenate 40 4 2 c3_40 c3_44))) (by omega) (by omega)
def d4 : Vec := computedFixture 6 45 4
def t4 : Vec := computedFixture 7 45 4
def s4 : Vec := computedFixture 5 45 4
def f4 : Nat→Bool := streamI 45 Data.p s3 d4 t4 s4 Data.cols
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
theorem c4_40 : rangeCheck 40 4 f4=true := by decide +kernel
theorem c4_44 : rangeCheck 44 2 f4=true := by decide +kernel
theorem h4 : StepInput 45 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 14 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c4_0 c4_4) (concatenate 8 4 4 c4_8 c4_12)) (concatenate 16 8 8 (concatenate 16 4 4 c4_16 c4_20) (concatenate 24 4 4 c4_24 c4_28))) (concatenate 32 8 6 (concatenate 32 4 4 c4_32 c4_36) (concatenate 40 4 2 c4_40 c4_44))) (by omega) (by omega)
def d5 : Vec := computedFixture 6 45 5
def t5 : Vec := computedFixture 7 45 5
def s5 : Vec := computedFixture 5 45 5
def f5 : Nat→Bool := streamI 45 Data.p s4 d5 t5 s5 Data.cols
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
theorem c5_40 : rangeCheck 40 4 f5=true := by decide +kernel
theorem c5_44 : rangeCheck 44 2 f5=true := by decide +kernel
theorem h5 : StepInput 45 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 14 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c5_0 c5_4) (concatenate 8 4 4 c5_8 c5_12)) (concatenate 16 8 8 (concatenate 16 4 4 c5_16 c5_20) (concatenate 24 4 4 c5_24 c5_28))) (concatenate 32 8 6 (concatenate 32 4 4 c5_32 c5_36) (concatenate 40 4 2 c5_40 c5_44))) (by omega) (by omega)
def d6 : Vec := computedFixture 6 45 6
def t6 : Vec := computedFixture 7 45 6
def s6 : Vec := computedFixture 5 45 6
def f6 : Nat→Bool := streamI 45 Data.p s5 d6 t6 s6 Data.cols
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
theorem c6_40 : rangeCheck 40 4 f6=true := by decide +kernel
theorem c6_44 : rangeCheck 44 2 f6=true := by decide +kernel
theorem h6 : StepInput 45 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 14 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c6_0 c6_4) (concatenate 8 4 4 c6_8 c6_12)) (concatenate 16 8 8 (concatenate 16 4 4 c6_16 c6_20) (concatenate 24 4 4 c6_24 c6_28))) (concatenate 32 8 6 (concatenate 32 4 4 c6_32 c6_36) (concatenate 40 4 2 c6_40 c6_44))) (by omega) (by omega)
def d7 : Vec := computedFixture 6 45 7
def t7 : Vec := computedFixture 7 45 7
def s7 : Vec := computedFixture 5 45 7
def f7 : Nat→Bool := streamI 45 Data.p s6 d7 t7 s7 Data.cols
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
theorem c7_40 : rangeCheck 40 4 f7=true := by decide +kernel
theorem c7_44 : rangeCheck 44 2 f7=true := by decide +kernel
theorem h7 : StepInput 45 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 14 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c7_0 c7_4) (concatenate 8 4 4 c7_8 c7_12)) (concatenate 16 8 8 (concatenate 16 4 4 c7_16 c7_20) (concatenate 24 4 4 c7_24 c7_28))) (concatenate 32 8 6 (concatenate 32 4 4 c7_32 c7_36) (concatenate 40 4 2 c7_40 c7_44))) (by omega) (by omega)
def d8 : Vec := computedFixture 6 45 8
def t8 : Vec := computedFixture 7 45 8
def s8 : Vec := computedFixture 5 45 8
def f8 : Nat→Bool := streamI 45 Data.p s7 d8 t8 s8 Data.cols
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
theorem c8_40 : rangeCheck 40 4 f8=true := by decide +kernel
theorem c8_44 : rangeCheck 44 2 f8=true := by decide +kernel
theorem h8 : StepInput 45 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 14 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c8_0 c8_4) (concatenate 8 4 4 c8_8 c8_12)) (concatenate 16 8 8 (concatenate 16 4 4 c8_16 c8_20) (concatenate 24 4 4 c8_24 c8_28))) (concatenate 32 8 6 (concatenate 32 4 4 c8_32 c8_36) (concatenate 40 4 2 c8_40 c8_44))) (by omega) (by omega)
def d9 : Vec := computedFixture 6 45 9
def t9 : Vec := computedFixture 7 45 9
def s9 : Vec := computedFixture 5 45 9
def f9 : Nat→Bool := streamI 45 Data.p s8 d9 t9 s9 Data.cols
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
theorem c9_40 : rangeCheck 40 4 f9=true := by decide +kernel
theorem c9_44 : rangeCheck 44 2 f9=true := by decide +kernel
theorem h9 : StepInput 45 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 14 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c9_0 c9_4) (concatenate 8 4 4 c9_8 c9_12)) (concatenate 16 8 8 (concatenate 16 4 4 c9_16 c9_20) (concatenate 24 4 4 c9_24 c9_28))) (concatenate 32 8 6 (concatenate 32 4 4 c9_32 c9_36) (concatenate 40 4 2 c9_40 c9_44))) (by omega) (by omega)
def d10 : Vec := computedFixture 6 45 10
def t10 : Vec := computedFixture 7 45 10
def s10 : Vec := computedFixture 5 45 10
def f10 : Nat→Bool := streamI 45 Data.p s9 d10 t10 s10 Data.cols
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
theorem c10_40 : rangeCheck 40 4 f10=true := by decide +kernel
theorem c10_44 : rangeCheck 44 2 f10=true := by decide +kernel
theorem h10 : StepInput 45 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 14 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c10_0 c10_4) (concatenate 8 4 4 c10_8 c10_12)) (concatenate 16 8 8 (concatenate 16 4 4 c10_16 c10_20) (concatenate 24 4 4 c10_24 c10_28))) (concatenate 32 8 6 (concatenate 32 4 4 c10_32 c10_36) (concatenate 40 4 2 c10_40 c10_44))) (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q045R10S
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q045R10S.h10

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q046R10S
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 46 0
def d1 : Vec := computedFixture 6 46 1
def t1 : Vec := computedFixture 7 46 1
def s1 : Vec := computedFixture 5 46 1
def f1 : Nat→Bool := streamI 46 Data.p s0 d1 t1 s1 Data.cols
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
theorem c1_40 : rangeCheck 40 4 f1=true := by decide +kernel
theorem c1_44 : rangeCheck 44 3 f1=true := by decide +kernel
theorem h1 : StepInput 46 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 15 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c1_0 c1_4) (concatenate 8 4 4 c1_8 c1_12)) (concatenate 16 8 8 (concatenate 16 4 4 c1_16 c1_20) (concatenate 24 4 4 c1_24 c1_28))) (concatenate 32 8 7 (concatenate 32 4 4 c1_32 c1_36) (concatenate 40 4 3 c1_40 c1_44))) (by omega) (by omega)
def d2 : Vec := computedFixture 6 46 2
def t2 : Vec := computedFixture 7 46 2
def s2 : Vec := computedFixture 5 46 2
def f2 : Nat→Bool := streamI 46 Data.p s1 d2 t2 s2 Data.cols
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
theorem c2_40 : rangeCheck 40 4 f2=true := by decide +kernel
theorem c2_44 : rangeCheck 44 3 f2=true := by decide +kernel
theorem h2 : StepInput 46 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 15 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c2_0 c2_4) (concatenate 8 4 4 c2_8 c2_12)) (concatenate 16 8 8 (concatenate 16 4 4 c2_16 c2_20) (concatenate 24 4 4 c2_24 c2_28))) (concatenate 32 8 7 (concatenate 32 4 4 c2_32 c2_36) (concatenate 40 4 3 c2_40 c2_44))) (by omega) (by omega)
def d3 : Vec := computedFixture 6 46 3
def t3 : Vec := computedFixture 7 46 3
def s3 : Vec := computedFixture 5 46 3
def f3 : Nat→Bool := streamI 46 Data.p s2 d3 t3 s3 Data.cols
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
theorem c3_40 : rangeCheck 40 4 f3=true := by decide +kernel
theorem c3_44 : rangeCheck 44 3 f3=true := by decide +kernel
theorem h3 : StepInput 46 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 15 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c3_0 c3_4) (concatenate 8 4 4 c3_8 c3_12)) (concatenate 16 8 8 (concatenate 16 4 4 c3_16 c3_20) (concatenate 24 4 4 c3_24 c3_28))) (concatenate 32 8 7 (concatenate 32 4 4 c3_32 c3_36) (concatenate 40 4 3 c3_40 c3_44))) (by omega) (by omega)
def d4 : Vec := computedFixture 6 46 4
def t4 : Vec := computedFixture 7 46 4
def s4 : Vec := computedFixture 5 46 4
def f4 : Nat→Bool := streamI 46 Data.p s3 d4 t4 s4 Data.cols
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
theorem c4_40 : rangeCheck 40 4 f4=true := by decide +kernel
theorem c4_44 : rangeCheck 44 3 f4=true := by decide +kernel
theorem h4 : StepInput 46 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 15 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c4_0 c4_4) (concatenate 8 4 4 c4_8 c4_12)) (concatenate 16 8 8 (concatenate 16 4 4 c4_16 c4_20) (concatenate 24 4 4 c4_24 c4_28))) (concatenate 32 8 7 (concatenate 32 4 4 c4_32 c4_36) (concatenate 40 4 3 c4_40 c4_44))) (by omega) (by omega)
def d5 : Vec := computedFixture 6 46 5
def t5 : Vec := computedFixture 7 46 5
def s5 : Vec := computedFixture 5 46 5
def f5 : Nat→Bool := streamI 46 Data.p s4 d5 t5 s5 Data.cols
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
theorem c5_40 : rangeCheck 40 4 f5=true := by decide +kernel
theorem c5_44 : rangeCheck 44 3 f5=true := by decide +kernel
theorem h5 : StepInput 46 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 15 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c5_0 c5_4) (concatenate 8 4 4 c5_8 c5_12)) (concatenate 16 8 8 (concatenate 16 4 4 c5_16 c5_20) (concatenate 24 4 4 c5_24 c5_28))) (concatenate 32 8 7 (concatenate 32 4 4 c5_32 c5_36) (concatenate 40 4 3 c5_40 c5_44))) (by omega) (by omega)
def d6 : Vec := computedFixture 6 46 6
def t6 : Vec := computedFixture 7 46 6
def s6 : Vec := computedFixture 5 46 6
def f6 : Nat→Bool := streamI 46 Data.p s5 d6 t6 s6 Data.cols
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
theorem c6_40 : rangeCheck 40 4 f6=true := by decide +kernel
theorem c6_44 : rangeCheck 44 3 f6=true := by decide +kernel
theorem h6 : StepInput 46 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 15 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c6_0 c6_4) (concatenate 8 4 4 c6_8 c6_12)) (concatenate 16 8 8 (concatenate 16 4 4 c6_16 c6_20) (concatenate 24 4 4 c6_24 c6_28))) (concatenate 32 8 7 (concatenate 32 4 4 c6_32 c6_36) (concatenate 40 4 3 c6_40 c6_44))) (by omega) (by omega)
def d7 : Vec := computedFixture 6 46 7
def t7 : Vec := computedFixture 7 46 7
def s7 : Vec := computedFixture 5 46 7
def f7 : Nat→Bool := streamI 46 Data.p s6 d7 t7 s7 Data.cols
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
theorem c7_40 : rangeCheck 40 4 f7=true := by decide +kernel
theorem c7_44 : rangeCheck 44 3 f7=true := by decide +kernel
theorem h7 : StepInput 46 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 15 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c7_0 c7_4) (concatenate 8 4 4 c7_8 c7_12)) (concatenate 16 8 8 (concatenate 16 4 4 c7_16 c7_20) (concatenate 24 4 4 c7_24 c7_28))) (concatenate 32 8 7 (concatenate 32 4 4 c7_32 c7_36) (concatenate 40 4 3 c7_40 c7_44))) (by omega) (by omega)
def d8 : Vec := computedFixture 6 46 8
def t8 : Vec := computedFixture 7 46 8
def s8 : Vec := computedFixture 5 46 8
def f8 : Nat→Bool := streamI 46 Data.p s7 d8 t8 s8 Data.cols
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
theorem c8_40 : rangeCheck 40 4 f8=true := by decide +kernel
theorem c8_44 : rangeCheck 44 3 f8=true := by decide +kernel
theorem h8 : StepInput 46 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 15 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c8_0 c8_4) (concatenate 8 4 4 c8_8 c8_12)) (concatenate 16 8 8 (concatenate 16 4 4 c8_16 c8_20) (concatenate 24 4 4 c8_24 c8_28))) (concatenate 32 8 7 (concatenate 32 4 4 c8_32 c8_36) (concatenate 40 4 3 c8_40 c8_44))) (by omega) (by omega)
def d9 : Vec := computedFixture 6 46 9
def t9 : Vec := computedFixture 7 46 9
def s9 : Vec := computedFixture 5 46 9
def f9 : Nat→Bool := streamI 46 Data.p s8 d9 t9 s9 Data.cols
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
theorem c9_40 : rangeCheck 40 4 f9=true := by decide +kernel
theorem c9_44 : rangeCheck 44 3 f9=true := by decide +kernel
theorem h9 : StepInput 46 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 15 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c9_0 c9_4) (concatenate 8 4 4 c9_8 c9_12)) (concatenate 16 8 8 (concatenate 16 4 4 c9_16 c9_20) (concatenate 24 4 4 c9_24 c9_28))) (concatenate 32 8 7 (concatenate 32 4 4 c9_32 c9_36) (concatenate 40 4 3 c9_40 c9_44))) (by omega) (by omega)
def d10 : Vec := computedFixture 6 46 10
def t10 : Vec := computedFixture 7 46 10
def s10 : Vec := computedFixture 5 46 10
def f10 : Nat→Bool := streamI 46 Data.p s9 d10 t10 s10 Data.cols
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
theorem c10_40 : rangeCheck 40 4 f10=true := by decide +kernel
theorem c10_44 : rangeCheck 44 3 f10=true := by decide +kernel
theorem h10 : StepInput 46 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 15 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c10_0 c10_4) (concatenate 8 4 4 c10_8 c10_12)) (concatenate 16 8 8 (concatenate 16 4 4 c10_16 c10_20) (concatenate 24 4 4 c10_24 c10_28))) (concatenate 32 8 7 (concatenate 32 4 4 c10_32 c10_36) (concatenate 40 4 3 c10_40 c10_44))) (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q046R10S
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q046R10S.h10

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Q047R10S
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000
def s0 : Vec := computedFixture 5 47 0
def d1 : Vec := computedFixture 6 47 1
def t1 : Vec := computedFixture 7 47 1
def s1 : Vec := computedFixture 5 47 1
def f1 : Nat→Bool := streamI 47 Data.p s0 d1 t1 s1 Data.cols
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
theorem c1_40 : rangeCheck 40 4 f1=true := by decide +kernel
theorem c1_44 : rangeCheck 44 4 f1=true := by decide +kernel
theorem h1 : StepInput 47 Data.p s0 d1 t1 s1 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 16 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c1_0 c1_4) (concatenate 8 4 4 c1_8 c1_12)) (concatenate 16 8 8 (concatenate 16 4 4 c1_16 c1_20) (concatenate 24 4 4 c1_24 c1_28))) (concatenate 32 8 8 (concatenate 32 4 4 c1_32 c1_36) (concatenate 40 4 4 c1_40 c1_44))) (by omega) (by omega)
def d2 : Vec := computedFixture 6 47 2
def t2 : Vec := computedFixture 7 47 2
def s2 : Vec := computedFixture 5 47 2
def f2 : Nat→Bool := streamI 47 Data.p s1 d2 t2 s2 Data.cols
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
theorem c2_40 : rangeCheck 40 4 f2=true := by decide +kernel
theorem c2_44 : rangeCheck 44 4 f2=true := by decide +kernel
theorem h2 : StepInput 47 Data.p s1 d2 t2 s2 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 16 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c2_0 c2_4) (concatenate 8 4 4 c2_8 c2_12)) (concatenate 16 8 8 (concatenate 16 4 4 c2_16 c2_20) (concatenate 24 4 4 c2_24 c2_28))) (concatenate 32 8 8 (concatenate 32 4 4 c2_32 c2_36) (concatenate 40 4 4 c2_40 c2_44))) (by omega) (by omega)
def d3 : Vec := computedFixture 6 47 3
def t3 : Vec := computedFixture 7 47 3
def s3 : Vec := computedFixture 5 47 3
def f3 : Nat→Bool := streamI 47 Data.p s2 d3 t3 s3 Data.cols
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
theorem c3_40 : rangeCheck 40 4 f3=true := by decide +kernel
theorem c3_44 : rangeCheck 44 4 f3=true := by decide +kernel
theorem h3 : StepInput 47 Data.p s2 d3 t3 s3 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 16 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c3_0 c3_4) (concatenate 8 4 4 c3_8 c3_12)) (concatenate 16 8 8 (concatenate 16 4 4 c3_16 c3_20) (concatenate 24 4 4 c3_24 c3_28))) (concatenate 32 8 8 (concatenate 32 4 4 c3_32 c3_36) (concatenate 40 4 4 c3_40 c3_44))) (by omega) (by omega)
def d4 : Vec := computedFixture 6 47 4
def t4 : Vec := computedFixture 7 47 4
def s4 : Vec := computedFixture 5 47 4
def f4 : Nat→Bool := streamI 47 Data.p s3 d4 t4 s4 Data.cols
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
theorem c4_40 : rangeCheck 40 4 f4=true := by decide +kernel
theorem c4_44 : rangeCheck 44 4 f4=true := by decide +kernel
theorem h4 : StepInput 47 Data.p s3 d4 t4 s4 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 16 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c4_0 c4_4) (concatenate 8 4 4 c4_8 c4_12)) (concatenate 16 8 8 (concatenate 16 4 4 c4_16 c4_20) (concatenate 24 4 4 c4_24 c4_28))) (concatenate 32 8 8 (concatenate 32 4 4 c4_32 c4_36) (concatenate 40 4 4 c4_40 c4_44))) (by omega) (by omega)
def d5 : Vec := computedFixture 6 47 5
def t5 : Vec := computedFixture 7 47 5
def s5 : Vec := computedFixture 5 47 5
def f5 : Nat→Bool := streamI 47 Data.p s4 d5 t5 s5 Data.cols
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
theorem c5_40 : rangeCheck 40 4 f5=true := by decide +kernel
theorem c5_44 : rangeCheck 44 4 f5=true := by decide +kernel
theorem h5 : StepInput 47 Data.p s4 d5 t5 s5 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 16 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c5_0 c5_4) (concatenate 8 4 4 c5_8 c5_12)) (concatenate 16 8 8 (concatenate 16 4 4 c5_16 c5_20) (concatenate 24 4 4 c5_24 c5_28))) (concatenate 32 8 8 (concatenate 32 4 4 c5_32 c5_36) (concatenate 40 4 4 c5_40 c5_44))) (by omega) (by omega)
def d6 : Vec := computedFixture 6 47 6
def t6 : Vec := computedFixture 7 47 6
def s6 : Vec := computedFixture 5 47 6
def f6 : Nat→Bool := streamI 47 Data.p s5 d6 t6 s6 Data.cols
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
theorem c6_40 : rangeCheck 40 4 f6=true := by decide +kernel
theorem c6_44 : rangeCheck 44 4 f6=true := by decide +kernel
theorem h6 : StepInput 47 Data.p s5 d6 t6 s6 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 16 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c6_0 c6_4) (concatenate 8 4 4 c6_8 c6_12)) (concatenate 16 8 8 (concatenate 16 4 4 c6_16 c6_20) (concatenate 24 4 4 c6_24 c6_28))) (concatenate 32 8 8 (concatenate 32 4 4 c6_32 c6_36) (concatenate 40 4 4 c6_40 c6_44))) (by omega) (by omega)
def d7 : Vec := computedFixture 6 47 7
def t7 : Vec := computedFixture 7 47 7
def s7 : Vec := computedFixture 5 47 7
def f7 : Nat→Bool := streamI 47 Data.p s6 d7 t7 s7 Data.cols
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
theorem c7_40 : rangeCheck 40 4 f7=true := by decide +kernel
theorem c7_44 : rangeCheck 44 4 f7=true := by decide +kernel
theorem h7 : StepInput 47 Data.p s6 d7 t7 s7 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 16 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c7_0 c7_4) (concatenate 8 4 4 c7_8 c7_12)) (concatenate 16 8 8 (concatenate 16 4 4 c7_16 c7_20) (concatenate 24 4 4 c7_24 c7_28))) (concatenate 32 8 8 (concatenate 32 4 4 c7_32 c7_36) (concatenate 40 4 4 c7_40 c7_44))) (by omega) (by omega)
def d8 : Vec := computedFixture 6 47 8
def t8 : Vec := computedFixture 7 47 8
def s8 : Vec := computedFixture 5 47 8
def f8 : Nat→Bool := streamI 47 Data.p s7 d8 t8 s8 Data.cols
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
theorem c8_40 : rangeCheck 40 4 f8=true := by decide +kernel
theorem c8_44 : rangeCheck 44 4 f8=true := by decide +kernel
theorem h8 : StepInput 47 Data.p s7 d8 t8 s8 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 16 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c8_0 c8_4) (concatenate 8 4 4 c8_8 c8_12)) (concatenate 16 8 8 (concatenate 16 4 4 c8_16 c8_20) (concatenate 24 4 4 c8_24 c8_28))) (concatenate 32 8 8 (concatenate 32 4 4 c8_32 c8_36) (concatenate 40 4 4 c8_40 c8_44))) (by omega) (by omega)
def d9 : Vec := computedFixture 6 47 9
def t9 : Vec := computedFixture 7 47 9
def s9 : Vec := computedFixture 5 47 9
def f9 : Nat→Bool := streamI 47 Data.p s8 d9 t9 s9 Data.cols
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
theorem c9_40 : rangeCheck 40 4 f9=true := by decide +kernel
theorem c9_44 : rangeCheck 44 4 f9=true := by decide +kernel
theorem h9 : StepInput 47 Data.p s8 d9 t9 s9 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 16 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c9_0 c9_4) (concatenate 8 4 4 c9_8 c9_12)) (concatenate 16 8 8 (concatenate 16 4 4 c9_16 c9_20) (concatenate 24 4 4 c9_24 c9_28))) (concatenate 32 8 8 (concatenate 32 4 4 c9_32 c9_36) (concatenate 40 4 4 c9_40 c9_44))) (by omega) (by omega)
def d10 : Vec := computedFixture 6 47 10
def t10 : Vec := computedFixture 7 47 10
def s10 : Vec := computedFixture 5 47 10
def f10 : Nat→Bool := streamI 47 Data.p s9 d10 t10 s10 Data.cols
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
theorem c10_40 : rangeCheck 40 4 f10=true := by decide +kernel
theorem c10_44 : rangeCheck 44 4 f10=true := by decide +kernel
theorem h10 : StepInput 47 Data.p s9 d10 t10 s10 Data.cols := by
  apply checkI_correct
  intro z hz
  rw [stream_correct]
  exact checked_range (concatenate 0 32 16 (concatenate 0 16 16 (concatenate 0 8 8 (concatenate 0 4 4 c10_0 c10_4) (concatenate 8 4 4 c10_8 c10_12)) (concatenate 16 8 8 (concatenate 16 4 4 c10_16 c10_20) (concatenate 24 4 4 c10_24 c10_28))) (concatenate 32 8 8 (concatenate 32 4 4 c10_32 c10_36) (concatenate 40 4 4 c10_40 c10_44))) (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.Q047R10S
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Q047R10S.h10
