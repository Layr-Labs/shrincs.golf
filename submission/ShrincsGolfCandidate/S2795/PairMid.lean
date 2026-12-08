import ShrincsGolfCandidate.S2795.PairL2c0
import ShrincsGolfCandidate.S2795.PairL3c0
import ShrincsGolfCandidate.S2795.PairL4c0
import ShrincsGolfCandidate.S2795.PairL5c0
import ShrincsGolfCandidate.S2795.PairL6c0
import ShrincsGolfCandidate.S2795.PairL7c0
import ShrincsGolfCandidate.S2795.PairL8c0
import ShrincsGolfCandidate.S2795.PairL9c0
import ShrincsGolfCandidate.S2795.PairL10c0
import ShrincsGolfCandidate.S2795.PairL11c0
import ShrincsGolfCandidate.S2795.PairL12c0
import ShrincsGolfCandidate.S2795.PairL13c0
import ShrincsGolfCandidate.S2795.PairL14c0
import ShrincsGolfCandidate.S2795.PairL15c0
import ShrincsGolfCandidate.S2795.PairL16c0
import ShrincsGolfCandidate.S2795.PairL17c0
import ShrincsGolfCandidate.S2795.PairL18c0
import ShrincsGolfCandidate.S2795.PairL18c1
import ShrincsGolfCandidate.S2795.PairL19c0
import ShrincsGolfCandidate.S2795.PairL19c1
import ShrincsGolfCandidate.S2795.PairL20c0
import ShrincsGolfCandidate.S2795.PairL20c1
import ShrincsGolfCandidate.S2795.PairL21c0
import ShrincsGolfCandidate.S2795.PairL21c1
import ShrincsGolfCandidate.S2795.PairL22c0
import ShrincsGolfCandidate.S2795.PairL22c1
import ShrincsGolfCandidate.S2795.PairL23c0
import ShrincsGolfCandidate.S2795.PairL23c1
import ShrincsGolfCandidate.S2795.PairL24c0
import ShrincsGolfCandidate.S2795.PairL24c1
import ShrincsGolfCandidate.S2795.PairL24c2
import ShrincsGolfCandidate.S2795.PairL25c0
import ShrincsGolfCandidate.S2795.PairL25c1
import ShrincsGolfCandidate.S2795.PairL25c2
import ShrincsGolfCandidate.S2795.PairL26c0
import ShrincsGolfCandidate.S2795.PairL26c1
import ShrincsGolfCandidate.S2795.PairL26c2
import ShrincsGolfCandidate.S2795.PairL27c0
import ShrincsGolfCandidate.S2795.PairL27c1
import ShrincsGolfCandidate.S2795.PairL27c2
import ShrincsGolfCandidate.S2795.PairL27c3
import ShrincsGolfCandidate.S2795.PairL28c0
import ShrincsGolfCandidate.S2795.PairL28c1
import ShrincsGolfCandidate.S2795.PairL28c2
import ShrincsGolfCandidate.S2795.PairL28c3
import ShrincsGolfCandidate.S2795.PairLaws
set_option debug.skipKernelTC true
/-! **The middle and last rounds at every load from 2 to 28.** Loads 0 and 1: `PairSmall`. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace P512S
open PD0 P512L
theorem start2 : startC 2 R2.S12 = true := by decide +kernel
theorem mid2_2 : Mid2 2 R2.S0 := mid2 (by norm_num) (S := fun r => match r with | 0 => R2.S0 | 1 => R2.S1 | 2 => R2.S2 | 3 => R2.S3 | 4 => R2.S4 | 5 => R2.S5 | 6 => R2.S6 | 7 => R2.S7 | 8 => R2.S8 | 9 => R2.S9 | 10 => R2.S10 | 11 => R2.S11 | _ => R2.S12)
  (P := fun r => match r with | 0 => R2.P0 | 1 => R2.P1 | 2 => R2.P2 | 3 => R2.P3 | 4 => R2.P4 | 5 => R2.P5 | 6 => R2.P6 | 7 => R2.P7 | 8 => R2.P8 | 9 => R2.P9 | 10 => R2.P10 | _ => R2.P11) start2 fun r hr => by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [R2.chk0, R2.chk1, R2.chk2, R2.chk3, R2.chk4, R2.chk5, R2.chk6, R2.chk7, R2.chk8, R2.chk9, R2.chk10, R2.chk11]
theorem start3 : startC 3 R3.S12 = true := by decide +kernel
theorem mid2_3 : Mid2 3 R3.S0 := mid2 (by norm_num) (S := fun r => match r with | 0 => R3.S0 | 1 => R3.S1 | 2 => R3.S2 | 3 => R3.S3 | 4 => R3.S4 | 5 => R3.S5 | 6 => R3.S6 | 7 => R3.S7 | 8 => R3.S8 | 9 => R3.S9 | 10 => R3.S10 | 11 => R3.S11 | _ => R3.S12)
  (P := fun r => match r with | 0 => R3.P0 | 1 => R3.P1 | 2 => R3.P2 | 3 => R3.P3 | 4 => R3.P4 | 5 => R3.P5 | 6 => R3.P6 | 7 => R3.P7 | 8 => R3.P8 | 9 => R3.P9 | 10 => R3.P10 | _ => R3.P11) start3 fun r hr => by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [R3.chk0, R3.chk1, R3.chk2, R3.chk3, R3.chk4, R3.chk5, R3.chk6, R3.chk7, R3.chk8, R3.chk9, R3.chk10, R3.chk11]
theorem start4 : startC 4 R4.S12 = true := by decide +kernel
theorem mid2_4 : Mid2 4 R4.S0 := mid2 (by norm_num) (S := fun r => match r with | 0 => R4.S0 | 1 => R4.S1 | 2 => R4.S2 | 3 => R4.S3 | 4 => R4.S4 | 5 => R4.S5 | 6 => R4.S6 | 7 => R4.S7 | 8 => R4.S8 | 9 => R4.S9 | 10 => R4.S10 | 11 => R4.S11 | _ => R4.S12)
  (P := fun r => match r with | 0 => R4.P0 | 1 => R4.P1 | 2 => R4.P2 | 3 => R4.P3 | 4 => R4.P4 | 5 => R4.P5 | 6 => R4.P6 | 7 => R4.P7 | 8 => R4.P8 | 9 => R4.P9 | 10 => R4.P10 | _ => R4.P11) start4 fun r hr => by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [R4.chk0, R4.chk1, R4.chk2, R4.chk3, R4.chk4, R4.chk5, R4.chk6, R4.chk7, R4.chk8, R4.chk9, R4.chk10, R4.chk11]
theorem start5 : startC 5 R5.S12 = true := by decide +kernel
theorem mid2_5 : Mid2 5 R5.S0 := mid2 (by norm_num) (S := fun r => match r with | 0 => R5.S0 | 1 => R5.S1 | 2 => R5.S2 | 3 => R5.S3 | 4 => R5.S4 | 5 => R5.S5 | 6 => R5.S6 | 7 => R5.S7 | 8 => R5.S8 | 9 => R5.S9 | 10 => R5.S10 | 11 => R5.S11 | _ => R5.S12)
  (P := fun r => match r with | 0 => R5.P0 | 1 => R5.P1 | 2 => R5.P2 | 3 => R5.P3 | 4 => R5.P4 | 5 => R5.P5 | 6 => R5.P6 | 7 => R5.P7 | 8 => R5.P8 | 9 => R5.P9 | 10 => R5.P10 | _ => R5.P11) start5 fun r hr => by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [R5.chk0, R5.chk1, R5.chk2, R5.chk3, R5.chk4, R5.chk5, R5.chk6, R5.chk7, R5.chk8, R5.chk9, R5.chk10, R5.chk11]
theorem start6 : startC 6 R6.S12 = true := by decide +kernel
theorem mid2_6 : Mid2 6 R6.S0 := mid2 (by norm_num) (S := fun r => match r with | 0 => R6.S0 | 1 => R6.S1 | 2 => R6.S2 | 3 => R6.S3 | 4 => R6.S4 | 5 => R6.S5 | 6 => R6.S6 | 7 => R6.S7 | 8 => R6.S8 | 9 => R6.S9 | 10 => R6.S10 | 11 => R6.S11 | _ => R6.S12)
  (P := fun r => match r with | 0 => R6.P0 | 1 => R6.P1 | 2 => R6.P2 | 3 => R6.P3 | 4 => R6.P4 | 5 => R6.P5 | 6 => R6.P6 | 7 => R6.P7 | 8 => R6.P8 | 9 => R6.P9 | 10 => R6.P10 | _ => R6.P11) start6 fun r hr => by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [R6.chk0, R6.chk1, R6.chk2, R6.chk3, R6.chk4, R6.chk5, R6.chk6, R6.chk7, R6.chk8, R6.chk9, R6.chk10, R6.chk11]
theorem start7 : startC 7 R7.S12 = true := by decide +kernel
theorem mid2_7 : Mid2 7 R7.S0 := mid2 (by norm_num) (S := fun r => match r with | 0 => R7.S0 | 1 => R7.S1 | 2 => R7.S2 | 3 => R7.S3 | 4 => R7.S4 | 5 => R7.S5 | 6 => R7.S6 | 7 => R7.S7 | 8 => R7.S8 | 9 => R7.S9 | 10 => R7.S10 | 11 => R7.S11 | _ => R7.S12)
  (P := fun r => match r with | 0 => R7.P0 | 1 => R7.P1 | 2 => R7.P2 | 3 => R7.P3 | 4 => R7.P4 | 5 => R7.P5 | 6 => R7.P6 | 7 => R7.P7 | 8 => R7.P8 | 9 => R7.P9 | 10 => R7.P10 | _ => R7.P11) start7 fun r hr => by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [R7.chk0, R7.chk1, R7.chk2, R7.chk3, R7.chk4, R7.chk5, R7.chk6, R7.chk7, R7.chk8, R7.chk9, R7.chk10, R7.chk11]
theorem start8 : startC 8 R8.S12 = true := by decide +kernel
theorem mid2_8 : Mid2 8 R8.S0 := mid2 (by norm_num) (S := fun r => match r with | 0 => R8.S0 | 1 => R8.S1 | 2 => R8.S2 | 3 => R8.S3 | 4 => R8.S4 | 5 => R8.S5 | 6 => R8.S6 | 7 => R8.S7 | 8 => R8.S8 | 9 => R8.S9 | 10 => R8.S10 | 11 => R8.S11 | _ => R8.S12)
  (P := fun r => match r with | 0 => R8.P0 | 1 => R8.P1 | 2 => R8.P2 | 3 => R8.P3 | 4 => R8.P4 | 5 => R8.P5 | 6 => R8.P6 | 7 => R8.P7 | 8 => R8.P8 | 9 => R8.P9 | 10 => R8.P10 | _ => R8.P11) start8 fun r hr => by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [R8.chk0, R8.chk1, R8.chk2, R8.chk3, R8.chk4, R8.chk5, R8.chk6, R8.chk7, R8.chk8, R8.chk9, R8.chk10, R8.chk11]
theorem start9 : startC 9 R9.S12 = true := by decide +kernel
theorem mid2_9 : Mid2 9 R9.S0 := mid2 (by norm_num) (S := fun r => match r with | 0 => R9.S0 | 1 => R9.S1 | 2 => R9.S2 | 3 => R9.S3 | 4 => R9.S4 | 5 => R9.S5 | 6 => R9.S6 | 7 => R9.S7 | 8 => R9.S8 | 9 => R9.S9 | 10 => R9.S10 | 11 => R9.S11 | _ => R9.S12)
  (P := fun r => match r with | 0 => R9.P0 | 1 => R9.P1 | 2 => R9.P2 | 3 => R9.P3 | 4 => R9.P4 | 5 => R9.P5 | 6 => R9.P6 | 7 => R9.P7 | 8 => R9.P8 | 9 => R9.P9 | 10 => R9.P10 | _ => R9.P11) start9 fun r hr => by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [R9.chk0, R9.chk1, R9.chk2, R9.chk3, R9.chk4, R9.chk5, R9.chk6, R9.chk7, R9.chk8, R9.chk9, R9.chk10, R9.chk11]
theorem start10 : startC 10 R10.S12 = true := by decide +kernel
theorem mid2_10 : Mid2 10 R10.S0 := mid2 (by norm_num) (S := fun r => match r with | 0 => R10.S0 | 1 => R10.S1 | 2 => R10.S2 | 3 => R10.S3 | 4 => R10.S4 | 5 => R10.S5 | 6 => R10.S6 | 7 => R10.S7 | 8 => R10.S8 | 9 => R10.S9 | 10 => R10.S10 | 11 => R10.S11 | _ => R10.S12)
  (P := fun r => match r with | 0 => R10.P0 | 1 => R10.P1 | 2 => R10.P2 | 3 => R10.P3 | 4 => R10.P4 | 5 => R10.P5 | 6 => R10.P6 | 7 => R10.P7 | 8 => R10.P8 | 9 => R10.P9 | 10 => R10.P10 | _ => R10.P11) start10 fun r hr => by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [R10.chk0, R10.chk1, R10.chk2, R10.chk3, R10.chk4, R10.chk5, R10.chk6, R10.chk7, R10.chk8, R10.chk9, R10.chk10, R10.chk11]
theorem start11 : startC 11 R11.S12 = true := by decide +kernel
theorem mid2_11 : Mid2 11 R11.S0 := mid2 (by norm_num) (S := fun r => match r with | 0 => R11.S0 | 1 => R11.S1 | 2 => R11.S2 | 3 => R11.S3 | 4 => R11.S4 | 5 => R11.S5 | 6 => R11.S6 | 7 => R11.S7 | 8 => R11.S8 | 9 => R11.S9 | 10 => R11.S10 | 11 => R11.S11 | _ => R11.S12)
  (P := fun r => match r with | 0 => R11.P0 | 1 => R11.P1 | 2 => R11.P2 | 3 => R11.P3 | 4 => R11.P4 | 5 => R11.P5 | 6 => R11.P6 | 7 => R11.P7 | 8 => R11.P8 | 9 => R11.P9 | 10 => R11.P10 | _ => R11.P11) start11 fun r hr => by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [R11.chk0, R11.chk1, R11.chk2, R11.chk3, R11.chk4, R11.chk5, R11.chk6, R11.chk7, R11.chk8, R11.chk9, R11.chk10, R11.chk11]
theorem start12 : startC 12 R12.S12 = true := by decide +kernel
theorem mid2_12 : Mid2 12 R12.S0 := mid2 (by norm_num) (S := fun r => match r with | 0 => R12.S0 | 1 => R12.S1 | 2 => R12.S2 | 3 => R12.S3 | 4 => R12.S4 | 5 => R12.S5 | 6 => R12.S6 | 7 => R12.S7 | 8 => R12.S8 | 9 => R12.S9 | 10 => R12.S10 | 11 => R12.S11 | _ => R12.S12)
  (P := fun r => match r with | 0 => R12.P0 | 1 => R12.P1 | 2 => R12.P2 | 3 => R12.P3 | 4 => R12.P4 | 5 => R12.P5 | 6 => R12.P6 | 7 => R12.P7 | 8 => R12.P8 | 9 => R12.P9 | 10 => R12.P10 | _ => R12.P11) start12 fun r hr => by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [R12.chk0, R12.chk1, R12.chk2, R12.chk3, R12.chk4, R12.chk5, R12.chk6, R12.chk7, R12.chk8, R12.chk9, R12.chk10, R12.chk11]
theorem start13 : startC 13 R13.S12 = true := by decide +kernel
theorem mid2_13 : Mid2 13 R13.S0 := mid2 (by norm_num) (S := fun r => match r with | 0 => R13.S0 | 1 => R13.S1 | 2 => R13.S2 | 3 => R13.S3 | 4 => R13.S4 | 5 => R13.S5 | 6 => R13.S6 | 7 => R13.S7 | 8 => R13.S8 | 9 => R13.S9 | 10 => R13.S10 | 11 => R13.S11 | _ => R13.S12)
  (P := fun r => match r with | 0 => R13.P0 | 1 => R13.P1 | 2 => R13.P2 | 3 => R13.P3 | 4 => R13.P4 | 5 => R13.P5 | 6 => R13.P6 | 7 => R13.P7 | 8 => R13.P8 | 9 => R13.P9 | 10 => R13.P10 | _ => R13.P11) start13 fun r hr => by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [R13.chk0, R13.chk1, R13.chk2, R13.chk3, R13.chk4, R13.chk5, R13.chk6, R13.chk7, R13.chk8, R13.chk9, R13.chk10, R13.chk11]
theorem start14 : startC 14 R14.S12 = true := by decide +kernel
theorem mid2_14 : Mid2 14 R14.S0 := mid2 (by norm_num) (S := fun r => match r with | 0 => R14.S0 | 1 => R14.S1 | 2 => R14.S2 | 3 => R14.S3 | 4 => R14.S4 | 5 => R14.S5 | 6 => R14.S6 | 7 => R14.S7 | 8 => R14.S8 | 9 => R14.S9 | 10 => R14.S10 | 11 => R14.S11 | _ => R14.S12)
  (P := fun r => match r with | 0 => R14.P0 | 1 => R14.P1 | 2 => R14.P2 | 3 => R14.P3 | 4 => R14.P4 | 5 => R14.P5 | 6 => R14.P6 | 7 => R14.P7 | 8 => R14.P8 | 9 => R14.P9 | 10 => R14.P10 | _ => R14.P11) start14 fun r hr => by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [R14.chk0, R14.chk1, R14.chk2, R14.chk3, R14.chk4, R14.chk5, R14.chk6, R14.chk7, R14.chk8, R14.chk9, R14.chk10, R14.chk11]
theorem start15 : startC 15 R15.S12 = true := by decide +kernel
theorem mid2_15 : Mid2 15 R15.S0 := mid2 (by norm_num) (S := fun r => match r with | 0 => R15.S0 | 1 => R15.S1 | 2 => R15.S2 | 3 => R15.S3 | 4 => R15.S4 | 5 => R15.S5 | 6 => R15.S6 | 7 => R15.S7 | 8 => R15.S8 | 9 => R15.S9 | 10 => R15.S10 | 11 => R15.S11 | _ => R15.S12)
  (P := fun r => match r with | 0 => R15.P0 | 1 => R15.P1 | 2 => R15.P2 | 3 => R15.P3 | 4 => R15.P4 | 5 => R15.P5 | 6 => R15.P6 | 7 => R15.P7 | 8 => R15.P8 | 9 => R15.P9 | 10 => R15.P10 | _ => R15.P11) start15 fun r hr => by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [R15.chk0, R15.chk1, R15.chk2, R15.chk3, R15.chk4, R15.chk5, R15.chk6, R15.chk7, R15.chk8, R15.chk9, R15.chk10, R15.chk11]
theorem start16 : startC 16 R16.S12 = true := by decide +kernel
theorem mid2_16 : Mid2 16 R16.S0 := mid2 (by norm_num) (S := fun r => match r with | 0 => R16.S0 | 1 => R16.S1 | 2 => R16.S2 | 3 => R16.S3 | 4 => R16.S4 | 5 => R16.S5 | 6 => R16.S6 | 7 => R16.S7 | 8 => R16.S8 | 9 => R16.S9 | 10 => R16.S10 | 11 => R16.S11 | _ => R16.S12)
  (P := fun r => match r with | 0 => R16.P0 | 1 => R16.P1 | 2 => R16.P2 | 3 => R16.P3 | 4 => R16.P4 | 5 => R16.P5 | 6 => R16.P6 | 7 => R16.P7 | 8 => R16.P8 | 9 => R16.P9 | 10 => R16.P10 | _ => R16.P11) start16 fun r hr => by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [R16.chk0, R16.chk1, R16.chk2, R16.chk3, R16.chk4, R16.chk5, R16.chk6, R16.chk7, R16.chk8, R16.chk9, R16.chk10, R16.chk11]
theorem start17 : startC 17 R17.S12 = true := by decide +kernel
theorem mid2_17 : Mid2 17 R17.S0 := mid2 (by norm_num) (S := fun r => match r with | 0 => R17.S0 | 1 => R17.S1 | 2 => R17.S2 | 3 => R17.S3 | 4 => R17.S4 | 5 => R17.S5 | 6 => R17.S6 | 7 => R17.S7 | 8 => R17.S8 | 9 => R17.S9 | 10 => R17.S10 | 11 => R17.S11 | _ => R17.S12)
  (P := fun r => match r with | 0 => R17.P0 | 1 => R17.P1 | 2 => R17.P2 | 3 => R17.P3 | 4 => R17.P4 | 5 => R17.P5 | 6 => R17.P6 | 7 => R17.P7 | 8 => R17.P8 | 9 => R17.P9 | 10 => R17.P10 | _ => R17.P11) start17 fun r hr => by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [R17.chk0, R17.chk1, R17.chk2, R17.chk3, R17.chk4, R17.chk5, R17.chk6, R17.chk7, R17.chk8, R17.chk9, R17.chk10, R17.chk11]
theorem start18 : startC 18 R18.S12 = true := by decide +kernel
theorem mid2_18 : Mid2 18 R18.S0 := mid2 (by norm_num) (S := fun r => match r with | 0 => R18.S0 | 1 => R18.S1 | 2 => R18.S2 | 3 => R18.S3 | 4 => R18.S4 | 5 => R18.S5 | 6 => R18.S6 | 7 => R18.S7 | 8 => R18.S8 | 9 => R18.S9 | 10 => R18.S10 | 11 => R18.S11 | _ => R18.S12)
  (P := fun r => match r with | 0 => R18.P0 | 1 => R18.P1 | 2 => R18.P2 | 3 => R18.P3 | 4 => R18.P4 | 5 => R18.P5 | 6 => R18.P6 | 7 => R18.P7 | 8 => R18.P8 | 9 => R18.P9 | 10 => R18.P10 | _ => R18.P11) start18 fun r hr => by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [R18.chk0, R18.chk1, R18.chk2, R18.chk3, R18.chk4, R18.chk5, R18.chk6, R18.chk7, R18.chk8, R18.chk9, R18.chk10, R18.chk11]
theorem start19 : startC 19 R19.S12 = true := by decide +kernel
theorem mid2_19 : Mid2 19 R19.S0 := mid2 (by norm_num) (S := fun r => match r with | 0 => R19.S0 | 1 => R19.S1 | 2 => R19.S2 | 3 => R19.S3 | 4 => R19.S4 | 5 => R19.S5 | 6 => R19.S6 | 7 => R19.S7 | 8 => R19.S8 | 9 => R19.S9 | 10 => R19.S10 | 11 => R19.S11 | _ => R19.S12)
  (P := fun r => match r with | 0 => R19.P0 | 1 => R19.P1 | 2 => R19.P2 | 3 => R19.P3 | 4 => R19.P4 | 5 => R19.P5 | 6 => R19.P6 | 7 => R19.P7 | 8 => R19.P8 | 9 => R19.P9 | 10 => R19.P10 | _ => R19.P11) start19 fun r hr => by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [R19.chk0, R19.chk1, R19.chk2, R19.chk3, R19.chk4, R19.chk5, R19.chk6, R19.chk7, R19.chk8, R19.chk9, R19.chk10, R19.chk11]
theorem start20 : startC 20 R20.S12 = true := by decide +kernel
theorem mid2_20 : Mid2 20 R20.S0 := mid2 (by norm_num) (S := fun r => match r with | 0 => R20.S0 | 1 => R20.S1 | 2 => R20.S2 | 3 => R20.S3 | 4 => R20.S4 | 5 => R20.S5 | 6 => R20.S6 | 7 => R20.S7 | 8 => R20.S8 | 9 => R20.S9 | 10 => R20.S10 | 11 => R20.S11 | _ => R20.S12)
  (P := fun r => match r with | 0 => R20.P0 | 1 => R20.P1 | 2 => R20.P2 | 3 => R20.P3 | 4 => R20.P4 | 5 => R20.P5 | 6 => R20.P6 | 7 => R20.P7 | 8 => R20.P8 | 9 => R20.P9 | 10 => R20.P10 | _ => R20.P11) start20 fun r hr => by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [R20.chk0, R20.chk1, R20.chk2, R20.chk3, R20.chk4, R20.chk5, R20.chk6, R20.chk7, R20.chk8, R20.chk9, R20.chk10, R20.chk11]
theorem start21 : startC 21 R21.S12 = true := by decide +kernel
theorem mid2_21 : Mid2 21 R21.S0 := mid2 (by norm_num) (S := fun r => match r with | 0 => R21.S0 | 1 => R21.S1 | 2 => R21.S2 | 3 => R21.S3 | 4 => R21.S4 | 5 => R21.S5 | 6 => R21.S6 | 7 => R21.S7 | 8 => R21.S8 | 9 => R21.S9 | 10 => R21.S10 | 11 => R21.S11 | _ => R21.S12)
  (P := fun r => match r with | 0 => R21.P0 | 1 => R21.P1 | 2 => R21.P2 | 3 => R21.P3 | 4 => R21.P4 | 5 => R21.P5 | 6 => R21.P6 | 7 => R21.P7 | 8 => R21.P8 | 9 => R21.P9 | 10 => R21.P10 | _ => R21.P11) start21 fun r hr => by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [R21.chk0, R21.chk1, R21.chk2, R21.chk3, R21.chk4, R21.chk5, R21.chk6, R21.chk7, R21.chk8, R21.chk9, R21.chk10, R21.chk11]
theorem start22 : startC 22 R22.S12 = true := by decide +kernel
theorem mid2_22 : Mid2 22 R22.S0 := mid2 (by norm_num) (S := fun r => match r with | 0 => R22.S0 | 1 => R22.S1 | 2 => R22.S2 | 3 => R22.S3 | 4 => R22.S4 | 5 => R22.S5 | 6 => R22.S6 | 7 => R22.S7 | 8 => R22.S8 | 9 => R22.S9 | 10 => R22.S10 | 11 => R22.S11 | _ => R22.S12)
  (P := fun r => match r with | 0 => R22.P0 | 1 => R22.P1 | 2 => R22.P2 | 3 => R22.P3 | 4 => R22.P4 | 5 => R22.P5 | 6 => R22.P6 | 7 => R22.P7 | 8 => R22.P8 | 9 => R22.P9 | 10 => R22.P10 | _ => R22.P11) start22 fun r hr => by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [R22.chk0, R22.chk1, R22.chk2, R22.chk3, R22.chk4, R22.chk5, R22.chk6, R22.chk7, R22.chk8, R22.chk9, R22.chk10, R22.chk11]
theorem start23 : startC 23 R23.S12 = true := by decide +kernel
theorem mid2_23 : Mid2 23 R23.S0 := mid2 (by norm_num) (S := fun r => match r with | 0 => R23.S0 | 1 => R23.S1 | 2 => R23.S2 | 3 => R23.S3 | 4 => R23.S4 | 5 => R23.S5 | 6 => R23.S6 | 7 => R23.S7 | 8 => R23.S8 | 9 => R23.S9 | 10 => R23.S10 | 11 => R23.S11 | _ => R23.S12)
  (P := fun r => match r with | 0 => R23.P0 | 1 => R23.P1 | 2 => R23.P2 | 3 => R23.P3 | 4 => R23.P4 | 5 => R23.P5 | 6 => R23.P6 | 7 => R23.P7 | 8 => R23.P8 | 9 => R23.P9 | 10 => R23.P10 | _ => R23.P11) start23 fun r hr => by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [R23.chk0, R23.chk1, R23.chk2, R23.chk3, R23.chk4, R23.chk5, R23.chk6, R23.chk7, R23.chk8, R23.chk9, R23.chk10, R23.chk11]
theorem start24 : startC 24 R24.S12 = true := by decide +kernel
theorem mid2_24 : Mid2 24 R24.S0 := mid2 (by norm_num) (S := fun r => match r with | 0 => R24.S0 | 1 => R24.S1 | 2 => R24.S2 | 3 => R24.S3 | 4 => R24.S4 | 5 => R24.S5 | 6 => R24.S6 | 7 => R24.S7 | 8 => R24.S8 | 9 => R24.S9 | 10 => R24.S10 | 11 => R24.S11 | _ => R24.S12)
  (P := fun r => match r with | 0 => R24.P0 | 1 => R24.P1 | 2 => R24.P2 | 3 => R24.P3 | 4 => R24.P4 | 5 => R24.P5 | 6 => R24.P6 | 7 => R24.P7 | 8 => R24.P8 | 9 => R24.P9 | 10 => R24.P10 | _ => R24.P11) start24 fun r hr => by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [R24.chk0, R24.chk1, R24.chk2, R24.chk3, R24.chk4, R24.chk5, R24.chk6, R24.chk7, R24.chk8, R24.chk9, R24.chk10, R24.chk11]
theorem start25 : startC 25 R25.S12 = true := by decide +kernel
theorem mid2_25 : Mid2 25 R25.S0 := mid2 (by norm_num) (S := fun r => match r with | 0 => R25.S0 | 1 => R25.S1 | 2 => R25.S2 | 3 => R25.S3 | 4 => R25.S4 | 5 => R25.S5 | 6 => R25.S6 | 7 => R25.S7 | 8 => R25.S8 | 9 => R25.S9 | 10 => R25.S10 | 11 => R25.S11 | _ => R25.S12)
  (P := fun r => match r with | 0 => R25.P0 | 1 => R25.P1 | 2 => R25.P2 | 3 => R25.P3 | 4 => R25.P4 | 5 => R25.P5 | 6 => R25.P6 | 7 => R25.P7 | 8 => R25.P8 | 9 => R25.P9 | 10 => R25.P10 | _ => R25.P11) start25 fun r hr => by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [R25.chk0, R25.chk1, R25.chk2, R25.chk3, R25.chk4, R25.chk5, R25.chk6, R25.chk7, R25.chk8, R25.chk9, R25.chk10, R25.chk11]
theorem start26 : startC 26 R26.S12 = true := by decide +kernel
theorem mid2_26 : Mid2 26 R26.S0 := mid2 (by norm_num) (S := fun r => match r with | 0 => R26.S0 | 1 => R26.S1 | 2 => R26.S2 | 3 => R26.S3 | 4 => R26.S4 | 5 => R26.S5 | 6 => R26.S6 | 7 => R26.S7 | 8 => R26.S8 | 9 => R26.S9 | 10 => R26.S10 | 11 => R26.S11 | _ => R26.S12)
  (P := fun r => match r with | 0 => R26.P0 | 1 => R26.P1 | 2 => R26.P2 | 3 => R26.P3 | 4 => R26.P4 | 5 => R26.P5 | 6 => R26.P6 | 7 => R26.P7 | 8 => R26.P8 | 9 => R26.P9 | 10 => R26.P10 | _ => R26.P11) start26 fun r hr => by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [R26.chk0, R26.chk1, R26.chk2, R26.chk3, R26.chk4, R26.chk5, R26.chk6, R26.chk7, R26.chk8, R26.chk9, R26.chk10, R26.chk11]
theorem start27 : startC 27 R27.S12 = true := by decide +kernel
theorem mid2_27 : Mid2 27 R27.S0 := mid2 (by norm_num) (S := fun r => match r with | 0 => R27.S0 | 1 => R27.S1 | 2 => R27.S2 | 3 => R27.S3 | 4 => R27.S4 | 5 => R27.S5 | 6 => R27.S6 | 7 => R27.S7 | 8 => R27.S8 | 9 => R27.S9 | 10 => R27.S10 | 11 => R27.S11 | _ => R27.S12)
  (P := fun r => match r with | 0 => R27.P0 | 1 => R27.P1 | 2 => R27.P2 | 3 => R27.P3 | 4 => R27.P4 | 5 => R27.P5 | 6 => R27.P6 | 7 => R27.P7 | 8 => R27.P8 | 9 => R27.P9 | 10 => R27.P10 | _ => R27.P11) start27 fun r hr => by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [R27.chk0, R27.chk1, R27.chk2, R27.chk3, R27.chk4, R27.chk5, R27.chk6, R27.chk7, R27.chk8, R27.chk9, R27.chk10, R27.chk11]
theorem start28 : startC 28 R28.S12 = true := by decide +kernel
theorem mid2_28 : Mid2 28 R28.S0 := mid2 (by norm_num) (S := fun r => match r with | 0 => R28.S0 | 1 => R28.S1 | 2 => R28.S2 | 3 => R28.S3 | 4 => R28.S4 | 5 => R28.S5 | 6 => R28.S6 | 7 => R28.S7 | 8 => R28.S8 | 9 => R28.S9 | 10 => R28.S10 | 11 => R28.S11 | _ => R28.S12)
  (P := fun r => match r with | 0 => R28.P0 | 1 => R28.P1 | 2 => R28.P2 | 3 => R28.P3 | 4 => R28.P4 | 5 => R28.P5 | 6 => R28.P6 | 7 => R28.P7 | 8 => R28.P8 | 9 => R28.P9 | 10 => R28.P10 | _ => R28.P11) start28 fun r hr => by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [R28.chk0, R28.chk1, R28.chk2, R28.chk3, R28.chk4, R28.chk5, R28.chk6, R28.chk7, R28.chk8, R28.chk9, R28.chk10, R28.chk11]
/-- The integers at round 2 for load `q`. -/
noncomputable def S2 (q : ℕ) : St := match q with | 2 => R2.S0 | 3 => R3.S0 | 4 => R4.S0 | 5 => R5.S0 | 6 => R6.S0 | 7 => R7.S0 | 8 => R8.S0 | 9 => R9.S0 | 10 => R10.S0 | 11 => R11.S0 | 12 => R12.S0 | 13 => R13.S0 | 14 => R14.S0 | 15 => R15.S0 | 16 => R16.S0 | 17 => R17.S0 | 18 => R18.S0 | 19 => R19.S0 | 20 => R20.S0 | 21 => R21.S0 | 22 => R22.S0 | 23 => R23.S0 | 24 => R24.S0 | 25 => R25.S0 | 26 => R26.S0 | 27 => R27.S0 | _ => R28.S0
/-- **All loads**: `S2 q` bounds the real value of rounds 2 to 14 in all four relations. -/
theorem mid2_all {q : ℕ} (h2 : 2 ≤ q) (hq : q ≤ 28) : Mid2 q (S2 q) := by
  have : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15 ∨ q = 16 ∨ q = 17 ∨ q = 18 ∨ q = 19 ∨ q = 20 ∨ q = 21 ∨ q = 22 ∨ q = 23 ∨ q = 24 ∨ q = 25 ∨ q = 26 ∨ q = 27 ∨ q = 28 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [mid2_2, mid2_3, mid2_4, mid2_5, mid2_6, mid2_7, mid2_8, mid2_9, mid2_10, mid2_11, mid2_12, mid2_13, mid2_14, mid2_15, mid2_16, mid2_17, mid2_18, mid2_19, mid2_20, mid2_21, mid2_22, mid2_23, mid2_24, mid2_25, mid2_26, mid2_27, mid2_28]
end P512S
