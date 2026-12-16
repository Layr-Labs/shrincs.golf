-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.R8Fast8
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Stripe.Q5
open Flow Fold Clip Header Column
namespace Fine2
noncomputable def law : Rows := Packed.Fine2law
noncomputable def base : Rows := Packed.Fine2base
run_cmd stages 5 7 79 12 (Packed.expand 0 384 8 Packed.Fine2lawinput) (Packed.expand 0 384 8 Packed.Fine2baseinput)
theorem initOK : same (cells 5 7 fun a b _ => atH base a b 0) v0 = true := by decide +kernel
theorem m1 : same (Stripe.step 5 7 79 law v0) v1 = true := by
  rw [applyRows_eq, law, Fine2Law_eq]
  decide +kernel
theorem m2 : same (Stripe.step 5 7 79 law v1) v2 = true := by
  rw [applyRows_eq, law, Fine2Law_eq]
  decide +kernel
theorem m3 : same (Stripe.step 5 7 79 law v2) v3 = true := by
  rw [applyRows_eq, law, Fine2Law_eq]
  decide +kernel
theorem m4 : same (Stripe.step 5 7 79 law v3) v4 = true := by
  rw [applyRows_eq, law, Fine2Law_eq]
  decide +kernel
theorem m5 : same (Stripe.step 5 7 79 law v4) v5 = true := by
  rw [applyRows_eq, law, Fine2Law_eq]
  decide +kernel
theorem m6 : same (Stripe.step 5 7 79 law v5) v6 = true := by
  rw [applyRows_eq, law, Fine2Law_eq]
  decide +kernel
theorem m7 : same (Stripe.step 5 7 79 law v6) v7 = true := by
  rw [applyRows_eq, law, Fine2Law_eq]
  decide +kernel
theorem m8 : same (Stripe.step 5 7 79 law v7) v8 = true := by
  rw [applyRows_eq, law, Fine2Law_eq]
  decide +kernel
theorem m9 : same (Stripe.step 5 7 79 law v8) v9 = true := by
  rw [applyRows_eq, law, Fine2Law_eq]
  decide +kernel
theorem m10 : same (Stripe.step 5 7 79 law v9) v10 = true := by
  rw [applyRows_eq, law, Fine2Law_eq]
  decide +kernel
theorem m11 : same (Stripe.step 5 7 79 law v10) v11 = true := by
  rw [applyRows_eq, law, Fine2Law_eq]
  decide +kernel
theorem m12 : same (Stripe.step 5 7 79 law v11) v12 = true := by
  rw [applyRows_eq, law, Fine2Law_eq]
  decide +kernel
end Fine2
namespace Fine1
noncomputable def law : Rows := Packed.Fine1law
noncomputable def base : Rows := Packed.Fine1base
run_cmd stages 5 7 79 12 (Packed.expand 0 384 8 Packed.Fine1lawinput) (Packed.expand 0 384 8 Packed.Fine1baseinput)
theorem initOK : same (cells 5 7 fun a b _ => atH base a b 0) v0 = true := by decide +kernel
theorem m1 : same (Stripe.step 5 7 79 law v0) v1 = true := by
  rw [applyRows_eq, law, Fine1Law_eq]
  decide +kernel
theorem m2 : same (Stripe.step 5 7 79 law v1) v2 = true := by
  rw [applyRows_eq, law, Fine1Law_eq]
  decide +kernel
theorem m3 : same (Stripe.step 5 7 79 law v2) v3 = true := by
  rw [applyRows_eq, law, Fine1Law_eq]
  decide +kernel
theorem m4 : same (Stripe.step 5 7 79 law v3) v4 = true := by
  rw [applyRows_eq, law, Fine1Law_eq]
  decide +kernel
theorem m5 : same (Stripe.step 5 7 79 law v4) v5 = true := by
  rw [applyRows_eq, law, Fine1Law_eq]
  decide +kernel
theorem m6 : same (Stripe.step 5 7 79 law v5) v6 = true := by
  rw [applyRows_eq, law, Fine1Law_eq]
  decide +kernel
theorem m7 : same (Stripe.step 5 7 79 law v6) v7 = true := by
  rw [applyRows_eq, law, Fine1Law_eq]
  decide +kernel
theorem m8 : same (Stripe.step 5 7 79 law v7) v8 = true := by
  rw [applyRows_eq, law, Fine1Law_eq]
  decide +kernel
theorem m9 : same (Stripe.step 5 7 79 law v8) v9 = true := by
  rw [applyRows_eq, law, Fine1Law_eq]
  decide +kernel
theorem m10 : same (Stripe.step 5 7 79 law v9) v10 = true := by
  rw [applyRows_eq, law, Fine1Law_eq]
  decide +kernel
theorem m11 : same (Stripe.step 5 7 79 law v10) v11 = true := by
  rw [applyRows_eq, law, Fine1Law_eq]
  decide +kernel
theorem m12 : same (Stripe.step 5 7 79 law v11) v12 = true := by
  rw [applyRows_eq, law, Fine1Law_eq]
  decide +kernel
end Fine1
namespace Fine0
noncomputable def law : Rows := Packed.Fine0law
noncomputable def base : Rows := Packed.Fine0base
run_cmd stages 5 7 79 12 (Packed.expand 0 384 8 Packed.Fine0lawinput) (Packed.expand 0 384 8 Packed.Fine0baseinput)
theorem initOK : same (cells 5 7 fun a b _ => atH base a b 0) v0 = true := by decide +kernel
theorem m1 : same (Stripe.step 5 7 79 law v0) v1 = true := by
  rw [applyRows_eq, law, Fine0Law_eq]
  decide +kernel
theorem m2 : same (Stripe.step 5 7 79 law v1) v2 = true := by
  rw [applyRows_eq, law, Fine0Law_eq]
  decide +kernel
theorem m3 : same (Stripe.step 5 7 79 law v2) v3 = true := by
  rw [applyRows_eq, law, Fine0Law_eq]
  decide +kernel
theorem m4 : same (Stripe.step 5 7 79 law v3) v4 = true := by
  rw [applyRows_eq, law, Fine0Law_eq]
  decide +kernel
theorem m5 : same (Stripe.step 5 7 79 law v4) v5 = true := by
  rw [applyRows_eq, law, Fine0Law_eq]
  decide +kernel
theorem m6 : same (Stripe.step 5 7 79 law v5) v6 = true := by
  rw [applyRows_eq, law, Fine0Law_eq]
  decide +kernel
theorem m7 : same (Stripe.step 5 7 79 law v6) v7 = true := by
  rw [applyRows_eq, law, Fine0Law_eq]
  decide +kernel
theorem m8 : same (Stripe.step 5 7 79 law v7) v8 = true := by
  rw [applyRows_eq, law, Fine0Law_eq]
  decide +kernel
theorem m9 : same (Stripe.step 5 7 79 law v8) v9 = true := by
  rw [applyRows_eq, law, Fine0Law_eq]
  decide +kernel
theorem m10 : same (Stripe.step 5 7 79 law v9) v10 = true := by
  rw [applyRows_eq, law, Fine0Law_eq]
  decide +kernel
theorem m11 : same (Stripe.step 5 7 79 law v10) v11 = true := by
  rw [applyRows_eq, law, Fine0Law_eq]
  decide +kernel
theorem m12 : same (Stripe.step 5 7 79 law v11) v12 = true := by
  rw [applyRows_eq, law, Fine0Law_eq]
  decide +kernel
end Fine0
namespace Fork2
noncomputable def law : Rows := Packed.Fork2law
noncomputable def base : Rows := Packed.Fork2base
run_cmd stages 5 5 28 11 (Packed.expand 0 384 8 Packed.Fork2lawinput) (Packed.expand 0 384 8 Packed.Fork2baseinput)
theorem initOK : same (cells 5 5 fun a b _ => atH base a b 0) v0 = true := by decide +kernel
theorem m1 : same (Stripe.step 5 5 28 law v0) v1 = true := by
  rw [applyRows_eq, law, Fork2Law_eq]
  decide +kernel
theorem m2 : same (Stripe.step 5 5 28 law v1) v2 = true := by
  rw [applyRows_eq, law, Fork2Law_eq]
  decide +kernel
theorem m3 : same (Stripe.step 5 5 28 law v2) v3 = true := by
  rw [applyRows_eq, law, Fork2Law_eq]
  decide +kernel
theorem m4 : same (Stripe.step 5 5 28 law v3) v4 = true := by
  rw [applyRows_eq, law, Fork2Law_eq]
  decide +kernel
theorem m5 : same (Stripe.step 5 5 28 law v4) v5 = true := by
  rw [applyRows_eq, law, Fork2Law_eq]
  decide +kernel
theorem m6 : same (Stripe.step 5 5 28 law v5) v6 = true := by
  rw [applyRows_eq, law, Fork2Law_eq]
  decide +kernel
theorem m7 : same (Stripe.step 5 5 28 law v6) v7 = true := by
  rw [applyRows_eq, law, Fork2Law_eq]
  decide +kernel
theorem m8 : same (Stripe.step 5 5 28 law v7) v8 = true := by
  rw [applyRows_eq, law, Fork2Law_eq]
  decide +kernel
theorem m9 : same (Stripe.step 5 5 28 law v8) v9 = true := by
  rw [applyRows_eq, law, Fork2Law_eq]
  decide +kernel
theorem m10 : same (Stripe.step 5 5 28 law v9) v10 = true := by
  rw [applyRows_eq, law, Fork2Law_eq]
  decide +kernel
theorem m11 : same (Stripe.step 5 5 28 law v10) v11 = true := by
  rw [applyRows_eq, law, Fork2Law_eq]
  decide +kernel
end Fork2
namespace Fork0
noncomputable def law : Rows := Packed.Fork0law
noncomputable def base : Rows := Packed.Fork0base
run_cmd stages 5 5 28 11 (Packed.expand 0 384 8 Packed.Fork0lawinput) (Packed.expand 0 384 8 Packed.Fork0baseinput)
theorem initOK : same (cells 5 5 fun a b _ => atH base a b 0) v0 = true := by decide +kernel
theorem m1 : same (Stripe.step 5 5 28 law v0) v1 = true := by
  rw [applyRows_eq, law, Fork0Law_eq]
  decide +kernel
theorem m2 : same (Stripe.step 5 5 28 law v1) v2 = true := by
  rw [applyRows_eq, law, Fork0Law_eq]
  decide +kernel
theorem m3 : same (Stripe.step 5 5 28 law v2) v3 = true := by
  rw [applyRows_eq, law, Fork0Law_eq]
  decide +kernel
theorem m4 : same (Stripe.step 5 5 28 law v3) v4 = true := by
  rw [applyRows_eq, law, Fork0Law_eq]
  decide +kernel
theorem m5 : same (Stripe.step 5 5 28 law v4) v5 = true := by
  rw [applyRows_eq, law, Fork0Law_eq]
  decide +kernel
theorem m6 : same (Stripe.step 5 5 28 law v5) v6 = true := by
  rw [applyRows_eq, law, Fork0Law_eq]
  decide +kernel
theorem m7 : same (Stripe.step 5 5 28 law v6) v7 = true := by
  rw [applyRows_eq, law, Fork0Law_eq]
  decide +kernel
theorem m8 : same (Stripe.step 5 5 28 law v7) v8 = true := by
  rw [applyRows_eq, law, Fork0Law_eq]
  decide +kernel
theorem m9 : same (Stripe.step 5 5 28 law v8) v9 = true := by
  rw [applyRows_eq, law, Fork0Law_eq]
  decide +kernel
theorem m10 : same (Stripe.step 5 5 28 law v9) v10 = true := by
  rw [applyRows_eq, law, Fork0Law_eq]
  decide +kernel
theorem m11 : same (Stripe.step 5 5 28 law v10) v11 = true := by
  rw [applyRows_eq, law, Fork0Law_eq]
  decide +kernel
end Fork0
namespace Fine2
noncomputable def a0 : Rows := Stripe.Fine2a0
noncomputable def a1 : Rows := Stripe.Fine2a1
noncomputable def a2 : Rows := Stripe.Fine2a2
noncomputable def a3 : Rows := Stripe.Fine2a3
noncomputable def val2 := collapse 5 79 (startFast 5 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 5 79 (startFast 5 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 5 79 (startFast 5 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine2
namespace Fine0
noncomputable def a0 : Rows := Stripe.Fine0a0
noncomputable def a1 : Rows := Stripe.Fine0a1
noncomputable def a2 : Rows := Stripe.Fine0a2
noncomputable def a3 : Rows := Stripe.Fine0a3
noncomputable def val2 := collapse 5 79 (startFast 5 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 5 79 (startFast 5 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 5 79 (startFast 5 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine0
namespace Fine1
noncomputable def a0 : Rows := Stripe.Fine1a0
noncomputable def a1 : Rows := Stripe.Fine1a1
noncomputable def a2 : Rows := Stripe.Fine1a2
noncomputable def a3 : Rows := Stripe.Fine1a3
noncomputable def val2 := collapse 5 79 (startFast 5 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 5 79 (startFast 5 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 5 79 (startFast 5 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine1
namespace Fork2
noncomputable def a0 : Rows := Stripe.Fork2a0
noncomputable def a1 : Rows := Stripe.Fork2a1
noncomputable def a2 : Rows := Stripe.Fork2a2
noncomputable def a3 : Rows := Stripe.Fork2a3
noncomputable def val2 := collapse 5 28 (startFast 5 5 (mask 28) 1 1 30 32 v11 a0 a3 a3)
noncomputable def val1 := collapse 5 28 (startFast 5 5 (mask 28) 2 0 30 32 v11 a0 a3 a3)
noncomputable def val0 := collapse 5 28 (startFast 5 5 (mask 28) 4 0 28 32 v11 a0 a1 a2)
end Fork2
namespace Fork0
noncomputable def a0 : Rows := Stripe.Fork0a0
noncomputable def a1 : Rows := Stripe.Fork0a1
noncomputable def a2 : Rows := Stripe.Fork0a2
noncomputable def a3 : Rows := Stripe.Fork0a3
noncomputable def val2 := collapse 5 28 (startFast 5 5 (mask 28) 1 1 30 32 v11 a0 a3 a3)
noncomputable def val1 := collapse 5 28 (startFast 5 5 (mask 28) 2 0 30 32 v11 a0 a3 a3)
noncomputable def val0 := collapse 5 28 (startFast 5 5 (mask 28) 4 0 28 32 v11 a0 a1 a2)
end Fork0
theorem bothpoint2 : (verifyFine Fine2.val2 2 r2q5bins && verifyFine Fine2.val1 2 r1q5bins) = true := by
  simp only [Fine2.val2, Fine2.val1, Fine2.a3, startRows_eq,
    tableFine2a3_eq]
  decide +kernel
theorem point22 : verifyFine Fine2.val2 2 r2q5bins = true := (Bool.and_eq_true_iff.mp bothpoint2).1
theorem point12 : verifyFine Fine2.val1 2 r1q5bins = true := (Bool.and_eq_true_iff.mp bothpoint2).2

theorem bothpoint0 : (verifyFine Fine0.val2 0 r2q5bins && verifyFine Fine0.val1 0 r1q5bins) = true := by
  simp only [Fine0.val2, Fine0.val1, Fine0.a3, startRows_eq,
    tableFine0a3_eq]
  decide +kernel
theorem point20 : verifyFine Fine0.val2 0 r2q5bins = true := (Bool.and_eq_true_iff.mp bothpoint0).1
theorem point10 : verifyFine Fine0.val1 0 r1q5bins = true := (Bool.and_eq_true_iff.mp bothpoint0).2

theorem bothpoint1 : (verifyFine Fine1.val2 1 r2q5bins && verifyFine Fine1.val1 1 r1q5bins) = true := by
  simp only [Fine1.val2, Fine1.val1, Fine1.a3, startRows_eq,
    tableFine1a3_eq]
  decide +kernel
theorem point21 : verifyFine Fine1.val2 1 r2q5bins = true := (Bool.and_eq_true_iff.mp bothpoint1).1
theorem point11 : verifyFine Fine1.val1 1 r1q5bins = true := (Bool.and_eq_true_iff.mp bothpoint1).2

theorem bothfork : (verifyFork Fork0.val2 Fork2.val2 [0,0,0,0,0,0,0,0,1,2,3,1,4,0,5,6,7,8,9,10,11,12,13,14,15,16,17,18] r2q5loss0 && verifyFork Fork0.val1 Fork2.val1 [0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] r1q5loss0) = true := by
  simp only [Fork0.val2, Fork2.val2, Fork0.val1, Fork2.val1, Fork0.a3, Fork2.a3, startRows_eq,
    tableFork0a3_eq, tableFork2a3_eq]
  decide +kernel
theorem fork2 : verifyFork Fork0.val2 Fork2.val2 [0,0,0,0,0,0,0,0,1,2,3,1,4,0,5,6,7,8,9,10,11,12,13,14,15,16,17,18] r2q5loss0 = true := (Bool.and_eq_true_iff.mp bothfork).1
theorem fork1 : verifyFork Fork0.val1 Fork2.val1 [0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] r1q5loss0 = true := (Bool.and_eq_true_iff.mp bothfork).2





theorem point02 : verifyFine Fine2.val0 2 r0q5bins = true := by
  simp only [Fine2.val0, Fine2.a1, Fine2.a2, startRows_eq,
    tableFine2a1_eq, tableFine2a2_eq]
  decide +kernel
theorem point00 : verifyFine Fine0.val0 0 r0q5bins = true := by
  simp only [Fine0.val0, Fine0.a1, Fine0.a2, startRows_eq,
    tableFine0a1_eq, tableFine0a2_eq]
  decide +kernel
theorem point01 : verifyFine Fine1.val0 1 r0q5bins = true := by
  simp only [Fine1.val0, Fine1.a1, Fine1.a2, startRows_eq,
    tableFine1a1_eq, tableFine1a2_eq]
  decide +kernel
theorem fork0 : verifyFork Fork0.val0 Fork2.val0 [0,0,0,0,0,0,0,1,2,3,1,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] r0q5loss0 = true := by
  simp only [Fork0.val0, Fork2.val0, Fork0.a1, Fork0.a2, Fork2.a1, Fork2.a2, startRows_eq,
    tableFork0a1_eq, tableFork0a2_eq, tableFork2a1_eq, tableFork2a2_eq]
  decide +kernel
open Flow Clip
namespace R2U64K1
open Pair54.Fold.R2U64K1
noncomputable def direct := finish 5 7 (layer 5 7 env gs tags arms)
end R2U64K1
namespace R2U64K0
open Pair54.Fold.R2U64K0
noncomputable def direct := finish 5 7 (layer 5 7 env gs tags arms)
end R2U64K0
def R2U64part : Rows := [[0,0,0,0,26,21,21,20,17,13,12,10,9,10,10,11,12,12,2,13,13,14,15,16,16,17,1,18,18,19,20,21,21,0,22,23,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,36,37,38,39,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56],[35,30,27,25,23,21,18,15,2,11,11,12,2,2,13,14,14,15,16,16,17,1,18,18,19,20,20,21,0,22,22,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60],[30,26,0,1,13,11,3,8,3,3,9,10,10,11,12,12,2,13,14,14,15,16,17,17,1,18,19,19,20,21,0,0,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58],[26,21,16,12,3,6,4,6,7,7,8,3,3,9,10,11,11,12,2,2,13,14,15,15,16,17,1,1,18,19,20,20,21,0,22,22,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57],[0,1,2,3,4,5,5,4,4,6,7,7,8,3,9,9,10,11,12,12,2,13,14,14,15,16,17,17,1,18,19,19,20,21,0,0,22,23,24,24,25,26,27,27,28,29,30,31,31,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
noncomputable def R2U64bill := fuse 5 7 R2U64K1.direct R2U64K0.direct Fine2.v12 Fine0.v12 1146749307995035755805410447651043470398282494584140561868794419693461438044242404035009276555062843277312 16687398718132110018711107079449625895333629080911349765211262561111091607661254297054391304192 30 R2U64part
namespace R3U64K1
open Pair54.Fold.R3U64K1
noncomputable def direct := finish 5 5 (lastStep 5 (layer 5 4 env gs tags arms) last coef)
end R3U64K1
namespace R3U64K0
open Pair54.Fold.R3U64K0
noncomputable def direct := finish 5 5 (lastStep 5 (layer 5 4 env gs tags arms) last coef)
end R3U64K0
def R3U64part : Rows := [[0,0,27,19,13,15,10,7,6,6,7,8,8,9,0,10,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58],[23,18,20,15,12,0,9,0,0,10,11,11,12,13,13,14,15,15,16,17,18,18,19,20,20,21,22,23,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60,61,62,62],[20,15,0,6,6,6,7,8,8,9,0,0,10,11,11,12,13,14,14,15,16,17,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60,61],[14,9,5,4,5,5,1,6,6,7,8,8,9,0,10,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59],[0,1,2,3,3,4,5,5,1,6,6,7,8,9,9,0,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58]]
noncomputable def R3U64bill := fuse 5 5 R3U64K1.direct R3U64K0.direct Fine2.v11 Fine0.v11 19628621555576137759405431714626317433883479049891296729677940435433872466045624075561818931738892904498976522240000000 4392680306442725761692363293895709317316883165269727906410832926310926224378446797802749573044633600000 1 R3U64part
namespace R2U32K1
open Pair54.Fold.R2U32K1
noncomputable def direct := finish 5 7 (layer 5 7 env gs tags arms)
end R2U32K1
namespace R2U32K0
open Pair54.Fold.R2U32K0
noncomputable def direct := finish 5 7 (layer 5 7 env gs tags arms)
end R2U32K0
def R2U32part : Rows := [[0,0,0,0,27,22,22,21,1,15,2,11,11,11,12,12,2,13,13,14,15,16,16,17,1,18,18,19,20,21,21,22,0,23,23,24,25,26,26,27,28,29,29,30,31,32,32,33,34,35,35,36,37,38,38,39,40,41,42,42,43,44,45,45,46,47,48,49,49,50,51,52,52,53,54,55,56,56,57],[36,31,28,26,24,0,19,17,14,2,2,2,13,14,14,15,16,16,17,1,1,18,19,19,20,21,22,22,0,23,24,24,25,26,26,27,28,29,29,30,31,32,32,33,34,35,35,36,37,38,39,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,59,59,60,61],[31,27,22,1,14,11,3,3,3,9,10,10,11,12,2,2,13,14,14,15,16,17,17,1,18,19,19,20,21,22,22,0,23,24,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59],[26,21,17,2,3,6,6,7,7,8,3,3,9,10,10,11,12,2,2,13,14,15,15,16,17,17,1,18,19,19,20,21,22,0,0,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57],[0,1,2,3,4,5,4,4,6,7,7,8,3,3,9,10,11,11,12,2,2,13,14,15,15,16,17,1,1,18,19,20,20,21,22,0,23,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
noncomputable def R2U32bill := fuse 5 7 R2U32K1.direct R2U32K0.direct Fine2.v12 Fine0.v12 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852416 521481209941628438084722096232800809229175908778479680162851955034721612739414196782949728256 15 R2U32part
namespace R3U32K1
open Pair54.Fold.R3U32K1
noncomputable def direct := finish 5 5 (lastStep 5 (layer 5 4 env gs tags arms) last coef)
end R3U32K1
namespace R3U32K0
open Pair54.Fold.R3U32K0
noncomputable def direct := finish 5 5 (lastStep 5 (layer 5 4 env gs tags arms) last coef)
end R3U32K0
def R3U32part : Rows := [[0,0,27,19,13,15,10,7,6,6,7,8,8,9,0,0,10,11,12,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,33,34,35,36,36,37,38,39,40,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58],[23,17,20,15,12,0,9,0,0,10,10,11,12,12,13,14,14,15,16,16,17,18,19,19,20,21,22,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60,61,62],[20,14,9,5,5,6,6,7,8,8,9,0,0,10,11,12,12,13,14,15,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,27,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60,61],[13,8,4,3,4,1,1,5,6,6,7,8,8,9,0,10,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,52,52,53,54,55,56,56,57,58,59],[0,1,2,2,3,3,4,1,1,5,6,6,7,8,9,9,0,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58]]
noncomputable def R3U32bill := fuse 5 5 R3U32K1.direct R3U32K0.direct Fine2.v11 Fine0.v11 613394423611754304981419741082072419808858720309103022802435638607308514563925752361306841616840403265593016320000000 137271259576335180052886352934240916166152598914678997075338528947216444511826462431335924157644800000 1 R3U32part
namespace R2U16K1
open Pair54.Fold.R2U16K1
noncomputable def direct := finish 5 7 (layer 5 7 env gs tags arms)
end R2U16K1
namespace R2U16K0
open Pair54.Fold.R2U16K0
noncomputable def direct := finish 5 7 (layer 5 7 env gs tags arms)
end R2U16K0
def R2U16part : Rows := [[0,0,0,0,27,22,22,21,1,15,2,11,10,11,12,12,2,13,13,14,15,15,16,17,1,1,18,19,20,20,21,22,0,0,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,38,39,40,41,41,42,43,44,44,45,46,47,48,48,49,50,51,51,52,53,54,55,55,56,57],[38,32,29,27,25,0,20,17,14,2,2,13,13,14,15,15,16,17,17,1,18,18,19,20,21,21,22,0,0,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,34,35,36,37,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60,61],[31,28,0,18,15,12,9,3,9,10,10,11,12,12,2,13,14,14,15,16,16,17,1,18,18,19,20,21,21,22,0,23,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60],[26,22,17,2,9,7,6,7,7,8,3,3,9,10,11,11,12,2,2,13,14,15,15,16,17,1,1,18,19,20,20,21,22,0,0,23,24,25,26,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57],[0,1,2,3,4,5,4,4,6,7,7,8,3,3,9,10,11,11,12,2,13,13,14,15,15,16,17,1,1,18,19,20,21,21,22,0,23,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
noncomputable def R2U16bill := fuse 5 7 R2U16K1.direct R2U16K0.direct Fine2.v12 Fine0.v12 1119872371088902105278721140284222139060822748617324767449994550481895935590080472690438746635803557888 16296287810675888690147565507275025288411747149327490005089123594835050398106693649467179008 7 R2U16part
namespace R3U16K1
open Pair54.Fold.R3U16K1
noncomputable def direct := finish 5 5 (lastStep 5 (layer 5 4 env gs tags arms) last coef)
end R3U16K1
namespace R3U16K0
open Pair54.Fold.R3U16K0
noncomputable def direct := finish 5 5 (lastStep 5 (layer 5 4 env gs tags arms) last coef)
end R3U16K0
def R3U16part : Rows := [[0,0,28,20,14,16,11,8,7,8,8,9,0,0,10,11,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,34,35,36,37,37,38,39,40,41,41,42,43,44,44,45,46,47,48,48,49,50,51,51,52,53,54,55,55,56,57,58,59],[24,18,21,16,13,10,0,10,10,11,11,12,13,13,14,15,15,16,17,17,18,19,19,20,21,22,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60,61,62,63],[20,15,0,6,6,6,7,8,8,9,0,0,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60,61],[13,9,1,4,4,1,5,5,6,7,7,8,9,0,0,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59],[0,1,2,2,3,4,4,1,5,5,6,7,7,8,9,0,0,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,31,31,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58]]
noncomputable def R3U16bill := fuse 5 5 R3U16K1.direct R3U16K0.direct Fine2.v11 Fine0.v11 19168575737867322030669366908814763119026835009659469462576113706478391080122679761290838800526262602049781760000000 4289726861760474376652698529195028630192268716083718658604329029600513890994576950979247629926400000 1 R3U16part

-- Keep the expanded suffix rows common to all three routes at each depth.
private theorem losses2 :
    (equalCells R2U64bill r2q5loss1 &&
     equalCells R2U32bill r1q5loss1 &&
     equalCells R2U16bill r0q5loss1) = true := by
  simp only [R2U64bill, R2U32bill, R2U16bill, fuse_eq,
    R2U64K0.direct, R2U64K1.direct, R2U32K0.direct, R2U32K1.direct, R2U16K0.direct, R2U16K1.direct,
    layerR2U64K0, layerR2U64K1, layerR2U32K0,
    layerR2U32K1, layerR2U16K0, layerR2U16K1]
  decide +kernel
theorem R2U64loss : equalCells R2U64bill r2q5loss1 = true := by
  have h := losses2
  simp only [Bool.and_eq_true] at h
  exact h.1.1
theorem R2U32loss : equalCells R2U32bill r1q5loss1 = true := by
  have h := losses2
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem R2U16loss : equalCells R2U16bill r0q5loss1 = true := by
  have h := losses2
  simp only [Bool.and_eq_true] at h
  exact h.2

private theorem losses3 :
    (equalCells R3U64bill r2q5loss2 &&
     equalCells R3U32bill r1q5loss2 &&
     equalCells R3U16bill r0q5loss2) = true := by
  simp only [R3U64bill, R3U32bill, R3U16bill, fuse_eq,
    R3U64K0.direct, R3U64K1.direct, R3U32K0.direct, R3U32K1.direct, R3U16K0.direct, R3U16K1.direct,
    layerR3U64K0, layerR3U64K1, layerR3U32K0,
    layerR3U32K1, layerR3U16K0, layerR3U16K1, finalRows_eq]
  decide +kernel
theorem R3U64loss : equalCells R3U64bill r2q5loss2 = true := by
  have h := losses3
  simp only [Bool.and_eq_true] at h
  exact h.1.1
theorem R3U32loss : equalCells R3U32bill r1q5loss2 = true := by
  have h := losses3
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem R3U16loss : equalCells R3U16bill r0q5loss2 = true := by
  have h := losses3
  simp only [Bool.and_eq_true] at h
  exact h.2
end Pair54.Stripe.Q5
