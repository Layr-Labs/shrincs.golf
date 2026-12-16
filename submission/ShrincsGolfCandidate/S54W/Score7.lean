-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Decoded7
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Stripe.Q2
open Flow Fold Clip Header
namespace Fine2
noncomputable def law : Rows := Packed.Fine2law
noncomputable def base : Rows := Packed.Fine2base
run_cmd stages 2 7 79 12 (Packed.expand 0 384 8 Packed.Fine2lawinput) (Packed.expand 0 384 8 Packed.Fine2baseinput)
theorem initOK : same (cells 2 7 fun a b _ => atH base a b 0) v0 = true := by decide +kernel
theorem m1 : same (Stripe.step 2 7 79 law v0) v1 = true := by decide +kernel
theorem m2 : same (Stripe.step 2 7 79 law v1) v2 = true := by decide +kernel
theorem m3 : same (Stripe.step 2 7 79 law v2) v3 = true := by decide +kernel
theorem m4 : same (Stripe.step 2 7 79 law v3) v4 = true := by decide +kernel
theorem m5 : same (Stripe.step 2 7 79 law v4) v5 = true := by decide +kernel
theorem m6 : same (Stripe.step 2 7 79 law v5) v6 = true := by decide +kernel
theorem m7 : same (Stripe.step 2 7 79 law v6) v7 = true := by decide +kernel
theorem m8 : same (Stripe.step 2 7 79 law v7) v8 = true := by decide +kernel
theorem m9 : same (Stripe.step 2 7 79 law v8) v9 = true := by decide +kernel
theorem m10 : same (Stripe.step 2 7 79 law v9) v10 = true := by decide +kernel
theorem m11 : same (Stripe.step 2 7 79 law v10) v11 = true := by decide +kernel
theorem m12 : same (Stripe.step 2 7 79 law v11) v12 = true := by decide +kernel
end Fine2
namespace Fine1
noncomputable def law : Rows := Packed.Fine1law
noncomputable def base : Rows := Packed.Fine1base
run_cmd stages 2 7 79 12 (Packed.expand 0 384 8 Packed.Fine1lawinput) (Packed.expand 0 384 8 Packed.Fine1baseinput)
theorem initOK : same (cells 2 7 fun a b _ => atH base a b 0) v0 = true := by decide +kernel
theorem m1 : same (Stripe.step 2 7 79 law v0) v1 = true := by decide +kernel
theorem m2 : same (Stripe.step 2 7 79 law v1) v2 = true := by decide +kernel
theorem m3 : same (Stripe.step 2 7 79 law v2) v3 = true := by decide +kernel
theorem m4 : same (Stripe.step 2 7 79 law v3) v4 = true := by decide +kernel
theorem m5 : same (Stripe.step 2 7 79 law v4) v5 = true := by decide +kernel
theorem m6 : same (Stripe.step 2 7 79 law v5) v6 = true := by decide +kernel
theorem m7 : same (Stripe.step 2 7 79 law v6) v7 = true := by decide +kernel
theorem m8 : same (Stripe.step 2 7 79 law v7) v8 = true := by decide +kernel
theorem m9 : same (Stripe.step 2 7 79 law v8) v9 = true := by decide +kernel
theorem m10 : same (Stripe.step 2 7 79 law v9) v10 = true := by decide +kernel
theorem m11 : same (Stripe.step 2 7 79 law v10) v11 = true := by decide +kernel
theorem m12 : same (Stripe.step 2 7 79 law v11) v12 = true := by decide +kernel
end Fine1
namespace Fine0
noncomputable def law : Rows := Packed.Fine0law
noncomputable def base : Rows := Packed.Fine0base
run_cmd stages 2 7 79 12 (Packed.expand 0 384 8 Packed.Fine0lawinput) (Packed.expand 0 384 8 Packed.Fine0baseinput)
theorem initOK : same (cells 2 7 fun a b _ => atH base a b 0) v0 = true := by decide +kernel
theorem m1 : same (Stripe.step 2 7 79 law v0) v1 = true := by decide +kernel
theorem m2 : same (Stripe.step 2 7 79 law v1) v2 = true := by decide +kernel
theorem m3 : same (Stripe.step 2 7 79 law v2) v3 = true := by decide +kernel
theorem m4 : same (Stripe.step 2 7 79 law v3) v4 = true := by decide +kernel
theorem m5 : same (Stripe.step 2 7 79 law v4) v5 = true := by decide +kernel
theorem m6 : same (Stripe.step 2 7 79 law v5) v6 = true := by decide +kernel
theorem m7 : same (Stripe.step 2 7 79 law v6) v7 = true := by decide +kernel
theorem m8 : same (Stripe.step 2 7 79 law v7) v8 = true := by decide +kernel
theorem m9 : same (Stripe.step 2 7 79 law v8) v9 = true := by decide +kernel
theorem m10 : same (Stripe.step 2 7 79 law v9) v10 = true := by decide +kernel
theorem m11 : same (Stripe.step 2 7 79 law v10) v11 = true := by decide +kernel
theorem m12 : same (Stripe.step 2 7 79 law v11) v12 = true := by decide +kernel
end Fine0
namespace Fork2
noncomputable def law : Rows := Packed.Fork2law
noncomputable def base : Rows := Packed.Fork2base
run_cmd stages 2 5 28 11 (Packed.expand 0 384 8 Packed.Fork2lawinput) (Packed.expand 0 384 8 Packed.Fork2baseinput)
theorem initOK : same (cells 2 5 fun a b _ => atH base a b 0) v0 = true := by decide +kernel
theorem m1 : same (Stripe.step 2 5 28 law v0) v1 = true := by decide +kernel
theorem m2 : same (Stripe.step 2 5 28 law v1) v2 = true := by decide +kernel
theorem m3 : same (Stripe.step 2 5 28 law v2) v3 = true := by decide +kernel
theorem m4 : same (Stripe.step 2 5 28 law v3) v4 = true := by decide +kernel
theorem m5 : same (Stripe.step 2 5 28 law v4) v5 = true := by decide +kernel
theorem m6 : same (Stripe.step 2 5 28 law v5) v6 = true := by decide +kernel
theorem m7 : same (Stripe.step 2 5 28 law v6) v7 = true := by decide +kernel
theorem m8 : same (Stripe.step 2 5 28 law v7) v8 = true := by decide +kernel
theorem m9 : same (Stripe.step 2 5 28 law v8) v9 = true := by decide +kernel
theorem m10 : same (Stripe.step 2 5 28 law v9) v10 = true := by decide +kernel
theorem m11 : same (Stripe.step 2 5 28 law v10) v11 = true := by decide +kernel
end Fork2
namespace Fork0
noncomputable def law : Rows := Packed.Fork0law
noncomputable def base : Rows := Packed.Fork0base
run_cmd stages 2 5 28 11 (Packed.expand 0 384 8 Packed.Fork0lawinput) (Packed.expand 0 384 8 Packed.Fork0baseinput)
theorem initOK : same (cells 2 5 fun a b _ => atH base a b 0) v0 = true := by decide +kernel
theorem m1 : same (Stripe.step 2 5 28 law v0) v1 = true := by decide +kernel
theorem m2 : same (Stripe.step 2 5 28 law v1) v2 = true := by decide +kernel
theorem m3 : same (Stripe.step 2 5 28 law v2) v3 = true := by decide +kernel
theorem m4 : same (Stripe.step 2 5 28 law v3) v4 = true := by decide +kernel
theorem m5 : same (Stripe.step 2 5 28 law v4) v5 = true := by decide +kernel
theorem m6 : same (Stripe.step 2 5 28 law v5) v6 = true := by decide +kernel
theorem m7 : same (Stripe.step 2 5 28 law v6) v7 = true := by decide +kernel
theorem m8 : same (Stripe.step 2 5 28 law v7) v8 = true := by decide +kernel
theorem m9 : same (Stripe.step 2 5 28 law v8) v9 = true := by decide +kernel
theorem m10 : same (Stripe.step 2 5 28 law v9) v10 = true := by decide +kernel
theorem m11 : same (Stripe.step 2 5 28 law v10) v11 = true := by decide +kernel
end Fork0
namespace Fine2
noncomputable def a0 : Rows := Stripe.Fine2a0
noncomputable def a1 : Rows := Stripe.Fine2a1
noncomputable def a2 : Rows := Stripe.Fine2a2
noncomputable def a3 : Rows := Stripe.Fine2a3
noncomputable def val2 := collapse 2 79 (startFast 2 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 2 79 (startFast 2 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 2 79 (startFast 2 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine2
namespace Fine0
noncomputable def a0 : Rows := Stripe.Fine0a0
noncomputable def a1 : Rows := Stripe.Fine0a1
noncomputable def a2 : Rows := Stripe.Fine0a2
noncomputable def a3 : Rows := Stripe.Fine0a3
noncomputable def val2 := collapse 2 79 (startFast 2 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 2 79 (startFast 2 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 2 79 (startFast 2 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine0
namespace Fine1
noncomputable def a0 : Rows := Stripe.Fine1a0
noncomputable def a1 : Rows := Stripe.Fine1a1
noncomputable def a2 : Rows := Stripe.Fine1a2
noncomputable def a3 : Rows := Stripe.Fine1a3
noncomputable def val2 := collapse 2 79 (startFast 2 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 2 79 (startFast 2 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 2 79 (startFast 2 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine1
namespace Fork2
noncomputable def a0 : Rows := Stripe.Fork2a0
noncomputable def a1 : Rows := Stripe.Fork2a1
noncomputable def a2 : Rows := Stripe.Fork2a2
noncomputable def a3 : Rows := Stripe.Fork2a3
noncomputable def val2 := collapse 2 28 (startFast 2 5 (mask 28) 1 1 30 32 v11 a0 a3 a3)
noncomputable def val1 := collapse 2 28 (startFast 2 5 (mask 28) 2 0 30 32 v11 a0 a3 a3)
noncomputable def val0 := collapse 2 28 (startFast 2 5 (mask 28) 4 0 28 32 v11 a0 a1 a2)
end Fork2
namespace Fork0
noncomputable def a0 : Rows := Stripe.Fork0a0
noncomputable def a1 : Rows := Stripe.Fork0a1
noncomputable def a2 : Rows := Stripe.Fork0a2
noncomputable def a3 : Rows := Stripe.Fork0a3
noncomputable def val2 := collapse 2 28 (startFast 2 5 (mask 28) 1 1 30 32 v11 a0 a3 a3)
noncomputable def val1 := collapse 2 28 (startFast 2 5 (mask 28) 2 0 30 32 v11 a0 a3 a3)
noncomputable def val0 := collapse 2 28 (startFast 2 5 (mask 28) 4 0 28 32 v11 a0 a1 a2)
end Fork0
theorem bothpoint2 : (verifyFine Fine2.val2 2 r2q2bins && verifyFine Fine2.val1 2 r1q2bins) = true := by decide +kernel
theorem point22 : verifyFine Fine2.val2 2 r2q2bins = true := (Bool.and_eq_true_iff.mp bothpoint2).1
theorem point12 : verifyFine Fine2.val1 2 r1q2bins = true := (Bool.and_eq_true_iff.mp bothpoint2).2

theorem bothpoint0 : (verifyFine Fine0.val2 0 r2q2bins && verifyFine Fine0.val1 0 r1q2bins) = true := by decide +kernel
theorem point20 : verifyFine Fine0.val2 0 r2q2bins = true := (Bool.and_eq_true_iff.mp bothpoint0).1
theorem point10 : verifyFine Fine0.val1 0 r1q2bins = true := (Bool.and_eq_true_iff.mp bothpoint0).2

theorem bothpoint1 : (verifyFine Fine1.val2 1 r2q2bins && verifyFine Fine1.val1 1 r1q2bins) = true := by decide +kernel
theorem point21 : verifyFine Fine1.val2 1 r2q2bins = true := (Bool.and_eq_true_iff.mp bothpoint1).1
theorem point11 : verifyFine Fine1.val1 1 r1q2bins = true := (Bool.and_eq_true_iff.mp bothpoint1).2

theorem bothfork : (verifyFork Fork0.val2 Fork2.val2 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8] r2q2loss0 && verifyFork Fork0.val1 Fork2.val1 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8] r1q2loss0) = true := by decide +kernel
theorem fork2 : verifyFork Fork0.val2 Fork2.val2 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8] r2q2loss0 = true := (Bool.and_eq_true_iff.mp bothfork).1
theorem fork1 : verifyFork Fork0.val1 Fork2.val1 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8] r1q2loss0 = true := (Bool.and_eq_true_iff.mp bothfork).2





theorem point02 : verifyFine Fine2.val0 2 r0q2bins = true := by decide +kernel
theorem point00 : verifyFine Fine0.val0 0 r0q2bins = true := by decide +kernel
theorem point01 : verifyFine Fine1.val0 1 r0q2bins = true := by decide +kernel
theorem fork0 : verifyFork Fork0.val0 Fork2.val0 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8] r0q2loss0 = true := by decide +kernel
open Flow Clip
namespace R2U64K1
open Pair54.Fold.R2U64K1
noncomputable def direct := finish 2 7 (layer 2 7 env gs tags arms)
end R2U64K1
namespace R2U64K0
open Pair54.Fold.R2U64K0
noncomputable def direct := finish 2 7 (layer 2 7 env gs tags arms)
end R2U64K0
def R2U64part : Rows := [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,19,19,20,20,21,22,23,23,24,25,25,26,27,27,28,29,30,30,31,32,33,33],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,2,3,4,5,5,6,7,7,8,9,10,10,11,12,13,13,14,15,16,17,17,18,19,20,20,21,22,23,24,24,25,26,27,28,28,29,30,31,32,32,33,34,35,36,37,37,38,39],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
noncomputable def R2U64bill := fuse 2 7 R2U64K1.direct R2U64K0.direct Fine2.v12 Fine0.v12 260740604970814219042361048116400404614587954389239840081425977517360806369707098391474864128 3794275180128377091639574036764685364535950857523710002444946112771297432041422848 30 R2U64part
theorem R2U64loss : equalCells R2U64bill r2q2loss1 = true := by decide +kernel
namespace R3U64K1
open Pair54.Fold.R3U64K1
noncomputable def direct := finish 2 5 (lastStep 2 (layer 2 4 env gs tags arms) last coef)
end R3U64K1
namespace R3U64K0
open Pair54.Fold.R3U64K0
noncomputable def direct := finish 2 5 (lastStep 2 (layer 2 4 env gs tags arms) last coef)
end R3U64K0
def R3U64part : Rows := [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,19,19,20,21,21,22,23,24,24,25,26,26,27,28,29,29,30,31,32,32,33,34,35],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,2,3,4,4,5,6,6,7,8,9,9,10,11,12,12,13,14,15,15,16,17,18,19,19,20,21,22,23,23,24,25,26,27,27,28,29,30,31,31,32,33,34,35,36,36,37,38,39,40,40,41],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
noncomputable def R3U64bill := fuse 2 5 R3U64K1.direct R3U64K0.direct Fine2.v11 Fine0.v11 8716859037061713948182553808153335521195383539479493930492077973430419242560073944919549285498880000000 1950741926412081000604620625924794071666960333497499349780050137997256520518284083200000 1 R3U64part
theorem R3U64loss : equalCells R3U64bill r2q2loss2 = true := by decide +kernel
namespace R2U32K1
open Pair54.Fold.R2U32K1
noncomputable def direct := finish 2 7 (layer 2 7 env gs tags arms)
end R2U32K1
namespace R2U32K0
open Pair54.Fold.R2U32K0
noncomputable def direct := finish 2 7 (layer 2 7 env gs tags arms)
end R2U32K0
def R2U32part : Rows := [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,19,19,20,20,21,22,23,23,24,25,25,26,27,27,28,29,30,30,31,32,33,33],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,2,3,4,5,5,6,7,7,8,9,10,10,11,12,13,13,14,15,16,17,17,18,19,20,20,21,22,23,24,24,25,26,27,28,28,29,30,31,32,32,33,34,35,36,37,37,38,39],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
noncomputable def R2U32bill := fuse 2 7 R2U32K1.direct R2U32K0.direct Fine2.v12 Fine0.v12 65185151242703554760590262029100101153646988597309960020356494379340201592426774597868716032 948568795032094272909893509191171341133987714380927500611236528192824358010355712 15 R2U32part
theorem R2U32loss : equalCells R2U32bill r1q2loss1 = true := by decide +kernel
namespace R3U32K1
open Pair54.Fold.R3U32K1
noncomputable def direct := finish 2 5 (lastStep 2 (layer 2 4 env gs tags arms) last coef)
end R3U32K1
namespace R3U32K0
open Pair54.Fold.R3U32K0
noncomputable def direct := finish 2 5 (lastStep 2 (layer 2 4 env gs tags arms) last coef)
end R3U32K0
def R3U32part : Rows := [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,18,19,20,20,21,22,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,33,34],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,2,3,4,4,5,6,7,7,8,9,10,10,11,12,13,13,14,15,16,17,17,18,19,20,20,21,22,23,24,24,25,26,27,28,28,29,30,31,32,33,33,34,35,36,37,37,38,39,40,41],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
noncomputable def R3U32bill := fuse 2 5 R3U32K1.direct R3U32K0.direct Fine2.v11 Fine0.v11 2179214759265428487045638452038333880298845884869873482623019493357604810640018486229887321374720000000 487685481603020250151155156481198517916740083374374837445012534499314130129571020800000 1 R3U32part
theorem R3U32loss : equalCells R3U32bill r1q2loss2 = true := by decide +kernel
namespace R2U16K1
open Pair54.Fold.R2U16K1
noncomputable def direct := finish 2 7 (layer 2 7 env gs tags arms)
end R2U16K1
namespace R2U16K0
open Pair54.Fold.R2U16K0
noncomputable def direct := finish 2 7 (layer 2 7 env gs tags arms)
end R2U16K0
def R2U16part : Rows := [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17,18,18,19,20,20,21,22,23,23,24,25,25,26,27,28,28,29,30,31,31,32],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,2,3,4,4,5,6,6,7,8,9,9,10,11,12,12,13,14,15,15,16,17,18,19,19,20,21,22,23,23,24,25,26,26,27,28,29,30,31,31,32,33,34,35,35,36,37,38,39,39],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
noncomputable def R2U16bill := fuse 2 7 R2U16K1.direct R2U16K0.direct Fine2.v12 Fine0.v12 16296287810675888690147565507275025288411747149327490005089123594835050398106693649467179008 237142198758023568227473377297792835283496928595231875152809132048206089502588928 7 R2U16part
theorem R2U16loss : equalCells R2U16bill r0q2loss1 = true := by decide +kernel
namespace R3U16K1
open Pair54.Fold.R3U16K1
noncomputable def direct := finish 2 5 (lastStep 2 (layer 2 4 env gs tags arms) last coef)
end R3U16K1
namespace R3U16K0
open Pair54.Fold.R3U16K0
noncomputable def direct := finish 2 5 (lastStep 2 (layer 2 4 env gs tags arms) last coef)
end R3U16K0
def R3U16part : Rows := [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,19,20,20,21,22,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,33,34,35],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,2,3,4,4,5,6,7,7,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,20,20,21,22,23,24,24,25,26,27,28,28,29,30,31,32,32,33,34,35,36,37,37,38,39,40,41,41],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
noncomputable def R3U16bill := fuse 2 5 R3U16K1.direct R3U16K0.direct Fine2.v11 Fine0.v11 544803689816357121761409613009583470074711471217468370655754873339401202660004621557471830343680000000 121921370400755062537788789120299629479185020843593709361253133624828532532392755200000 1 R3U16part
theorem R3U16loss : equalCells R3U16bill r0q2loss2 = true := by decide +kernel
end Pair54.Stripe.Q2
