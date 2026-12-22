-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Modified 2026-12-20 (Yukon, M1: Stripe checkpoint v11 dropped; v6→v12 checked in one six-step kernel evaluation; proof-only; ours)
-- Modified 2026-12-20 (Yukon, M4: Stripe Fine checkpoint tables of Q8..Q20 emitted in the packed row form; step-6 checkpoint literal dropped, v0→v12 checked in one twelve-step kernel evaluation; proof-only; ours)
import ShrincsGolfCandidate.S54W.R8Fast8
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Stripe.Q12
open Flow Fold Clip Header
namespace Fine2
noncomputable def law : Rows := Packed.Fine2law
noncomputable def base : Rows := Packed.Fine2base
noncomputable def v0 : Rows := cells 12 7 fun a b _ => atH base a b 0
run_cmd checkpointRows 12 7 79 12 (Packed.expand 0 384 8 Packed.Fine2lawinput) (Packed.expand 0 384 8 Packed.Fine2baseinput) true
theorem initOK : same (cells 12 7 fun a b _ => atH base a b 0) v0 = true := identicalRows _
theorem m1 : same (Stripe.step 12 7 79 law v0) v1 = true := identicalRows _
theorem m2 : same (Stripe.step 12 7 79 law v1) v2 = true := identicalRows _
theorem m3 : same (Stripe.step 12 7 79 law v2) v3 = true := identicalRows _
theorem m4 : same (Stripe.step 12 7 79 law v3) v4 = true := identicalRows _
theorem m5 : same (Stripe.step 12 7 79 law v4) v5 = true := identicalRows _
theorem m6 : same (Stripe.step 12 7 79 law v5) v6 = true := identicalRows _
theorem m7 : same (Stripe.step 12 7 79 law v6) v7 = true := identicalRows _
theorem m8 : same (Stripe.step 12 7 79 law v7) v8 = true := identicalRows _
theorem m9 : same (Stripe.step 12 7 79 law v8) v9 = true := identicalRows _
theorem m10 : same (Stripe.step 12 7 79 law v9) v10 = true := identicalRows _
theorem m11 : same (Stripe.step 12 7 79 law v10) v11 = true := identicalRows _
theorem m12 : same (Stripe.step 12 7 79 law v11) v12 = true := by
  change same (Column.six (Stripe.step 12 7 79 law) (Column.six (Stripe.step 12 7 79 law) v0)) v12 = true
  rw [Column.applyRows_eq, law, Column.Fine2Law_eq]
  decide +kernel
theorem v11_ok : same v11 v11lit = true := by
  change same (Column.five (Stripe.step 12 7 79 law) (Column.six (Stripe.step 12 7 79 law) v0)) v11lit = true
  rw [Column.applyRows_eq, law, Column.Fine2Law_eq]
  decide +kernel
theorem v11_eq : v11 = v11lit := eq_of_beq (show (v11 == v11lit) = true from v11_ok)
end Fine2
namespace Fine1
noncomputable def law : Rows := Packed.Fine1law
noncomputable def base : Rows := Packed.Fine1base
noncomputable def v0 : Rows := cells 12 7 fun a b _ => atH base a b 0
run_cmd checkpointRows 12 7 79 12 (Packed.expand 0 384 8 Packed.Fine1lawinput) (Packed.expand 0 384 8 Packed.Fine1baseinput) true
theorem initOK : same (cells 12 7 fun a b _ => atH base a b 0) v0 = true := identicalRows _
theorem m1 : same (Stripe.step 12 7 79 law v0) v1 = true := identicalRows _
theorem m2 : same (Stripe.step 12 7 79 law v1) v2 = true := identicalRows _
theorem m3 : same (Stripe.step 12 7 79 law v2) v3 = true := identicalRows _
theorem m4 : same (Stripe.step 12 7 79 law v3) v4 = true := identicalRows _
theorem m5 : same (Stripe.step 12 7 79 law v4) v5 = true := identicalRows _
theorem m6 : same (Stripe.step 12 7 79 law v5) v6 = true := identicalRows _
theorem m7 : same (Stripe.step 12 7 79 law v6) v7 = true := identicalRows _
theorem m8 : same (Stripe.step 12 7 79 law v7) v8 = true := identicalRows _
theorem m9 : same (Stripe.step 12 7 79 law v8) v9 = true := identicalRows _
theorem m10 : same (Stripe.step 12 7 79 law v9) v10 = true := identicalRows _
theorem m11 : same (Stripe.step 12 7 79 law v10) v11 = true := identicalRows _
theorem m12 : same (Stripe.step 12 7 79 law v11) v12 = true := by
  change same (Column.six (Stripe.step 12 7 79 law) (Column.six (Stripe.step 12 7 79 law) v0)) v12 = true
  rw [Column.applyRows_eq, law, Column.Fine1Law_eq]
  decide +kernel
end Fine1
namespace Fine0
noncomputable def law : Rows := Packed.Fine0law
noncomputable def base : Rows := Packed.Fine0base
noncomputable def v0 : Rows := cells 12 7 fun a b _ => atH base a b 0
run_cmd checkpointRows 12 7 79 12 (Packed.expand 0 384 8 Packed.Fine0lawinput) (Packed.expand 0 384 8 Packed.Fine0baseinput) true
theorem initOK : same (cells 12 7 fun a b _ => atH base a b 0) v0 = true := identicalRows _
theorem m1 : same (Stripe.step 12 7 79 law v0) v1 = true := identicalRows _
theorem m2 : same (Stripe.step 12 7 79 law v1) v2 = true := identicalRows _
theorem m3 : same (Stripe.step 12 7 79 law v2) v3 = true := identicalRows _
theorem m4 : same (Stripe.step 12 7 79 law v3) v4 = true := identicalRows _
theorem m5 : same (Stripe.step 12 7 79 law v4) v5 = true := identicalRows _
theorem m6 : same (Stripe.step 12 7 79 law v5) v6 = true := identicalRows _
theorem m7 : same (Stripe.step 12 7 79 law v6) v7 = true := identicalRows _
theorem m8 : same (Stripe.step 12 7 79 law v7) v8 = true := identicalRows _
theorem m9 : same (Stripe.step 12 7 79 law v8) v9 = true := identicalRows _
theorem m10 : same (Stripe.step 12 7 79 law v9) v10 = true := identicalRows _
theorem m11 : same (Stripe.step 12 7 79 law v10) v11 = true := identicalRows _
theorem m12 : same (Stripe.step 12 7 79 law v11) v12 = true := by
  change same (Column.six (Stripe.step 12 7 79 law) (Column.six (Stripe.step 12 7 79 law) v0)) v12 = true
  rw [Column.applyRows_eq, law, Column.Fine0Law_eq]
  decide +kernel
theorem v11_ok : same v11 v11lit = true := by
  change same (Column.five (Stripe.step 12 7 79 law) (Column.six (Stripe.step 12 7 79 law) v0)) v11lit = true
  rw [Column.applyRows_eq, law, Column.Fine0Law_eq]
  decide +kernel
theorem v11_eq : v11 = v11lit := eq_of_beq (show (v11 == v11lit) = true from v11_ok)
end Fine0
namespace Fork2
noncomputable def law : Rows := Packed.Fork2law
noncomputable def base : Rows := Packed.Fork2base
noncomputable def v0 : Rows := cells 12 5 fun a b _ => atH base a b 0
run_cmd checkpointRows 12 5 28 11 (Packed.expand 0 384 8 Packed.Fork2lawinput) (Packed.expand 0 384 8 Packed.Fork2baseinput)
theorem initOK : same (cells 12 5 fun a b _ => atH base a b 0) v0 = true := identicalRows _
theorem m1 : same (Stripe.step 12 5 28 law v0) v1 = true := identicalRows _
theorem m2 : same (Stripe.step 12 5 28 law v1) v2 = true := identicalRows _
theorem m3 : same (Stripe.step 12 5 28 law v2) v3 = true := identicalRows _
theorem m4 : same (Stripe.step 12 5 28 law v3) v4 = true := identicalRows _
theorem m5 : same (Stripe.step 12 5 28 law v4) v5 = true := identicalRows _
theorem m6 : same (Stripe.step 12 5 28 law v5) v6 = true := by
  change same (Column.six (Stripe.step 12 5 28 law) v0) v6 = true
  rw [Column.applyRows_eq, law, Column.Fork2Law_eq]
  decide +kernel
theorem m7 : same (Stripe.step 12 5 28 law v6) v7 = true := identicalRows _
theorem m8 : same (Stripe.step 12 5 28 law v7) v8 = true := identicalRows _
theorem m9 : same (Stripe.step 12 5 28 law v8) v9 = true := identicalRows _
theorem m10 : same (Stripe.step 12 5 28 law v9) v10 = true := identicalRows _
theorem m11 : same (Stripe.step 12 5 28 law v10) v11 = true := by
  change same (Column.five (Stripe.step 12 5 28 law) v6) v11 = true
  rw [Column.applyRows_eq, law, Column.Fork2Law_eq]
  decide +kernel
end Fork2
namespace Fork0
noncomputable def law : Rows := Packed.Fork0law
noncomputable def base : Rows := Packed.Fork0base
noncomputable def v0 : Rows := cells 12 5 fun a b _ => atH base a b 0
run_cmd checkpointRows 12 5 28 11 (Packed.expand 0 384 8 Packed.Fork0lawinput) (Packed.expand 0 384 8 Packed.Fork0baseinput)
theorem initOK : same (cells 12 5 fun a b _ => atH base a b 0) v0 = true := identicalRows _
theorem m1 : same (Stripe.step 12 5 28 law v0) v1 = true := identicalRows _
theorem m2 : same (Stripe.step 12 5 28 law v1) v2 = true := identicalRows _
theorem m3 : same (Stripe.step 12 5 28 law v2) v3 = true := identicalRows _
theorem m4 : same (Stripe.step 12 5 28 law v3) v4 = true := identicalRows _
theorem m5 : same (Stripe.step 12 5 28 law v4) v5 = true := identicalRows _
theorem m6 : same (Stripe.step 12 5 28 law v5) v6 = true := by
  change same (Column.six (Stripe.step 12 5 28 law) v0) v6 = true
  rw [Column.applyRows_eq, law, Column.Fork0Law_eq]
  decide +kernel
theorem m7 : same (Stripe.step 12 5 28 law v6) v7 = true := identicalRows _
theorem m8 : same (Stripe.step 12 5 28 law v7) v8 = true := identicalRows _
theorem m9 : same (Stripe.step 12 5 28 law v8) v9 = true := identicalRows _
theorem m10 : same (Stripe.step 12 5 28 law v9) v10 = true := identicalRows _
theorem m11 : same (Stripe.step 12 5 28 law v10) v11 = true := by
  change same (Column.five (Stripe.step 12 5 28 law) v6) v11 = true
  rw [Column.applyRows_eq, law, Column.Fork0Law_eq]
  decide +kernel
end Fork0
namespace Fine2
noncomputable def a0 : Rows := Stripe.Fine2a0
noncomputable def a1 : Rows := Stripe.Fine2a1
noncomputable def a2 : Rows := Stripe.Fine2a2
noncomputable def a3 : Rows := Stripe.Fine2a3
noncomputable def val2 := collapse 12 79 (startFast 12 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 12 79 (startFast 12 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 12 79 (startFast 12 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine2
namespace Fine0
noncomputable def a0 : Rows := Stripe.Fine0a0
noncomputable def a1 : Rows := Stripe.Fine0a1
noncomputable def a2 : Rows := Stripe.Fine0a2
noncomputable def a3 : Rows := Stripe.Fine0a3
noncomputable def val2 := collapse 12 79 (startFast 12 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 12 79 (startFast 12 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 12 79 (startFast 12 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine0
namespace Fine1
noncomputable def a0 : Rows := Stripe.Fine1a0
noncomputable def a1 : Rows := Stripe.Fine1a1
noncomputable def a2 : Rows := Stripe.Fine1a2
noncomputable def a3 : Rows := Stripe.Fine1a3
noncomputable def val2 := collapse 12 79 (startFast 12 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 12 79 (startFast 12 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 12 79 (startFast 12 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine1
namespace Fork2
noncomputable def a0 : Rows := Stripe.Fork2a0
noncomputable def a1 : Rows := Stripe.Fork2a1
noncomputable def a2 : Rows := Stripe.Fork2a2
noncomputable def a3 : Rows := Stripe.Fork2a3
noncomputable def val2 := collapse 12 28 (startFast 12 5 (mask 28) 1 1 30 32 v11 a0 a3 a3)
noncomputable def val1 := collapse 12 28 (startFast 12 5 (mask 28) 2 0 30 32 v11 a0 a3 a3)
noncomputable def val0 := collapse 12 28 (startFast 12 5 (mask 28) 4 0 28 32 v11 a0 a1 a2)
end Fork2
namespace Fork0
noncomputable def a0 : Rows := Stripe.Fork0a0
noncomputable def a1 : Rows := Stripe.Fork0a1
noncomputable def a2 : Rows := Stripe.Fork0a2
noncomputable def a3 : Rows := Stripe.Fork0a3
noncomputable def val2 := collapse 12 28 (startFast 12 5 (mask 28) 1 1 30 32 v11 a0 a3 a3)
noncomputable def val1 := collapse 12 28 (startFast 12 5 (mask 28) 2 0 30 32 v11 a0 a3 a3)
noncomputable def val0 := collapse 12 28 (startFast 12 5 (mask 28) 4 0 28 32 v11 a0 a1 a2)
end Fork0
private theorem routesPoint2 :
    ((verifyFine Fine2.val2 2 r2q12bins && verifyFine Fine2.val1 2 r1q12bins) &&
     verifyFine Fine2.val0 2 r0q12bins) = true := by
  simp only [Fine2.val2, Fine2.val1, Fine2.a3, Column.startRows_eq,
    Column.tableFine2a3_eq, Fine2.val0, Fine2.a1, Fine2.a2,
    Column.tableFine2a1_eq, Column.tableFine2a2_eq]
  decide +kernel
theorem bothpoint2 : (verifyFine Fine2.val2 2 r2q12bins && verifyFine Fine2.val1 2 r1q12bins) = true :=
  (Bool.and_eq_true_iff.mp routesPoint2).1
theorem point22 : verifyFine Fine2.val2 2 r2q12bins = true := (Bool.and_eq_true_iff.mp bothpoint2).1
theorem point12 : verifyFine Fine2.val1 2 r1q12bins = true := (Bool.and_eq_true_iff.mp bothpoint2).2

private theorem routesPoint0 :
    ((verifyFine Fine0.val2 0 r2q12bins && verifyFine Fine0.val1 0 r1q12bins) &&
     verifyFine Fine0.val0 0 r0q12bins) = true := by
  simp only [Fine0.val2, Fine0.val1, Fine0.a3, Column.startRows_eq,
    Column.tableFine0a3_eq, Fine0.val0, Fine0.a1, Fine0.a2,
    Column.tableFine0a1_eq, Column.tableFine0a2_eq]
  decide +kernel
theorem bothpoint0 : (verifyFine Fine0.val2 0 r2q12bins && verifyFine Fine0.val1 0 r1q12bins) = true :=
  (Bool.and_eq_true_iff.mp routesPoint0).1
theorem point20 : verifyFine Fine0.val2 0 r2q12bins = true := (Bool.and_eq_true_iff.mp bothpoint0).1
theorem point10 : verifyFine Fine0.val1 0 r1q12bins = true := (Bool.and_eq_true_iff.mp bothpoint0).2

private theorem routesPoint1 :
    ((verifyFine Fine1.val2 1 r2q12bins && verifyFine Fine1.val1 1 r1q12bins) &&
     verifyFine Fine1.val0 1 r0q12bins) = true := by
  simp only [Fine1.val2, Fine1.val1, Fine1.a3, Column.startRows_eq,
    Column.tableFine1a3_eq, Fine1.val0, Fine1.a1, Fine1.a2,
    Column.tableFine1a1_eq, Column.tableFine1a2_eq]
  decide +kernel
theorem bothpoint1 : (verifyFine Fine1.val2 1 r2q12bins && verifyFine Fine1.val1 1 r1q12bins) = true :=
  (Bool.and_eq_true_iff.mp routesPoint1).1
theorem point21 : verifyFine Fine1.val2 1 r2q12bins = true := (Bool.and_eq_true_iff.mp bothpoint1).1
theorem point11 : verifyFine Fine1.val1 1 r1q12bins = true := (Bool.and_eq_true_iff.mp bothpoint1).2

private theorem routesFork :
    ((verifyFork Fork0.val2 Fork2.val2 [0,0,0,1,2,3,4,5,6,1,7,8,0,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] r2q12loss0 && verifyFork Fork0.val1 Fork2.val1 [0,0,0,1,2,2,3,1,4,5,0,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22] r1q12loss0) &&
     verifyFork Fork0.val0 Fork2.val0 [0,0,1,2,3,2,4,5,1,6,7,8,0,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] r0q12loss0) = true := by
  simp only [Fork0.val2, Fork2.val2, Fork0.val1, Fork2.val1,
    Fork0.a3, Fork2.a3, Column.startRows_eq, Column.tableFork0a3_eq,
    Column.tableFork2a3_eq, Fork0.val0, Fork2.val0, Fork0.a1,
    Fork0.a2, Fork2.a1, Fork2.a2, Column.tableFork0a1_eq,
    Column.tableFork0a2_eq, Column.tableFork2a1_eq, Column.tableFork2a2_eq]
  decide +kernel
theorem bothfork : (verifyFork Fork0.val2 Fork2.val2 [0,0,0,1,2,3,4,5,6,1,7,8,0,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] r2q12loss0 && verifyFork Fork0.val1 Fork2.val1 [0,0,0,1,2,2,3,1,4,5,0,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22] r1q12loss0) = true :=
  (Bool.and_eq_true_iff.mp routesFork).1
theorem fork2 : verifyFork Fork0.val2 Fork2.val2 [0,0,0,1,2,3,4,5,6,1,7,8,0,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] r2q12loss0 = true := (Bool.and_eq_true_iff.mp bothfork).1
theorem fork1 : verifyFork Fork0.val1 Fork2.val1 [0,0,0,1,2,2,3,1,4,5,0,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22] r1q12loss0 = true := (Bool.and_eq_true_iff.mp bothfork).2





theorem point02 : verifyFine Fine2.val0 2 r0q12bins = true :=
  (Bool.and_eq_true_iff.mp routesPoint2).2
theorem point00 : verifyFine Fine0.val0 0 r0q12bins = true :=
  (Bool.and_eq_true_iff.mp routesPoint0).2
theorem point01 : verifyFine Fine1.val0 1 r0q12bins = true :=
  (Bool.and_eq_true_iff.mp routesPoint1).2
theorem fork0 : verifyFork Fork0.val0 Fork2.val0 [0,0,1,2,3,2,4,5,1,6,7,8,0,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] r0q12loss0 = true :=
  (Bool.and_eq_true_iff.mp routesFork).2
open Flow Clip
namespace R2U64K1
open Pair54.Fold.R2U64K1
noncomputable def direct := finish 12 7 (layer 12 7 env gs tags arms)
end R2U64K1
namespace R2U64K0
open Pair54.Fold.R2U64K0
noncomputable def direct := finish 12 7 (layer 12 7 env gs tags arms)
end R2U64K0
def R2U64part : Rows := [[23,18,13,13,9,6,5,0,5,6,6,7,8,9,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,36,37,38,39,40,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59],[23,17,14,9,6,6,7,7,8,9,9,10,11,11,12,13,14,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60,61,61],[17,11,6,0,0,5,6,6,7,8,8,9,10,10,11,12,13,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,31,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60,61],[12,6,3,3,4,0,0,5,6,6,7,8,9,9,10,11,12,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60],[8,4,2,2,3,4,0,0,5,6,6,7,8,8,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59],[6,2,1,2,2,3,4,0,0,5,6,6,7,8,9,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58],[0,1,1,1,2,3,3,4,0,5,5,6,7,7,8,9,10,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58]]
noncomputable def R2U64bill := fuse 12 7 R2U64K1.direct R2U64K0.direct Fine2.v12 Fine0.v12 363419362147803445274661903944002267176820680343659030140745099590319644056698961663095525356881782780381260803133088966767300814307328 5288447750321988791615322464262168318627237463714249754277190362195246329890490766601513683517722278780729696200186866434048 30 R2U64part
namespace R3U64K1
open Pair54.Fold.R3U64K1
noncomputable def direct := finish 12 5 (lastStep 12 (layer 12 4 env gs tags arms) last coef)
end R3U64K1
namespace R3U64K0
open Pair54.Fold.R3U64K0
noncomputable def direct := finish 12 5 (lastStep 12 (layer 12 4 env gs tags arms) last coef)
end R3U64K0
def R3U64part : Rows := [[9,4,1,1,2,2,3,4,4,5,6,6,7,8,9,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,52,53,54,55,56,56,57,58],[10,5,4,4,5,6,6,7,8,8,9,10,11,11,12,13,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60,61,61],[4,2,3,3,4,5,6,6,7,8,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60,61],[1,1,2,2,3,4,5,5,6,7,7,8,9,9,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60],[0,0,1,2,3,3,4,5,5,6,7,7,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,57,57,58,59,60]]
noncomputable def R3U64bill := fuse 12 5 R3U64K1.direct R3U64K0.direct Fine2.v11 Fine0.v11 13045456645169533642985900883729332997321258192891121674728931990302210166827330346541056708059369574904611468862307281369365305437966539980663685120000000 2919436819928367221834021325884789046301776930167379861993881485265913241563672606815791481017018707495381179831397151741297417833676800000 1 R3U64part
namespace R2U32K1
open Pair54.Fold.R2U32K1
noncomputable def direct := finish 12 7 (layer 12 7 env gs tags arms)
end R2U32K1
namespace R2U32K0
open Pair54.Fold.R2U32K0
noncomputable def direct := finish 12 7 (layer 12 7 env gs tags arms)
end R2U32K0
def R2U32part : Rows := [[24,18,13,13,10,6,0,0,6,7,7,8,9,9,10,11,12,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59],[24,18,14,10,7,7,7,8,9,9,10,11,12,12,13,14,14,15,16,17,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,34,35,36,37,38,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60,61,61,62],[17,12,7,5,0,0,6,7,8,8,9,10,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60,61,61],[12,7,4,4,5,5,0,6,6,7,8,8,9,10,11,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60],[9,5,2,3,4,4,5,0,0,6,7,8,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59],[6,2,2,2,3,4,4,5,0,0,6,7,7,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59],[0,1,1,2,2,3,4,4,5,0,6,6,7,8,8,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58]]
noncomputable def R2U32bill := fuse 12 7 R2U32K1.direct R2U32K0.direct Fine2.v12 Fine0.v12 88725430211866075506509253892578678509965986412026130405455346579667881849780019937279180995332466499116518750764914298527173050368 1291124939043454294827959586001505937164852896414611756415329678270323811008420597314822676640068915717951585986373746688 15 R2U32part
namespace R3U32K1
open Pair54.Fold.R3U32K1
noncomputable def direct := finish 12 5 (lastStep 12 (layer 12 4 env gs tags arms) last coef)
end R3U32K1
namespace R3U32K0
open Pair54.Fold.R3U32K0
noncomputable def direct := finish 12 5 (lastStep 12 (layer 12 4 env gs tags arms) last coef)
end R3U32K0
def R3U32part : Rows := [[9,4,1,1,2,2,3,4,4,5,6,7,7,8,9,9,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,31,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58],[10,5,4,4,5,6,6,7,8,9,9,10,11,11,12,13,13,14,15,16,16,17,18,19,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,31,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60,61,62],[4,2,3,4,4,5,6,6,7,8,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60,61],[1,1,2,2,3,4,5,5,6,7,7,8,9,9,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,31,31,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60],[0,0,1,2,3,3,4,5,5,6,7,7,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60]]
noncomputable def R3U32bill := fuse 12 5 R3U32K1.direct R3U32K0.direct Fine2.v11 Fine0.v11 3184925938762093174557104707941731688799135300998809002619368161694875529010578697886000172866057025123196159390211738615567701522941049799966720000000 712753129865324028768071612764841075757269758341645474119599971988748349991131007523386592045170582884614545857274695249340189900800000 1 R3U32part
namespace R2U16K1
open Pair54.Fold.R2U16K1
noncomputable def direct := finish 12 7 (layer 12 7 env gs tags arms)
end R2U16K1
namespace R2U16K0
open Pair54.Fold.R2U16K0
noncomputable def direct := finish 12 7 (layer 12 7 env gs tags arms)
end R2U16K0
def R2U16part : Rows := [[23,18,13,13,9,6,5,5,5,6,7,7,8,9,9,10,11,12,12,13,14,15,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,51,52,53,54,55,55,56,57,58,59],[23,18,14,10,7,7,7,8,8,9,10,11,11,12,13,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60,61,62],[17,12,7,0,5,5,6,7,7,8,9,9,10,11,12,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60,61],[12,7,4,4,4,0,5,5,6,7,7,8,9,10,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60],[8,4,2,3,3,4,0,0,5,6,6,7,8,9,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,41,42,43,44,45,45,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59],[6,2,1,2,2,3,4,4,0,5,6,6,7,8,8,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58],[0,1,1,1,2,3,3,4,0,0,5,6,6,7,8,9,9,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58]]
noncomputable def R2U16bill := fuse 12 7 R2U16K1.direct R2U16K0.direct Fine2.v12 Fine0.v12 21661481985318866090456360813617841433097164651373566993519371723551728967231450179999800047688590453885868835635965404913860608 315216049571155833698232320801148910440637914163723573343586347233965774171977684891314130039079325126453023922454528 7 R2U16part
namespace R3U16K1
open Pair54.Fold.R3U16K1
noncomputable def direct := finish 12 5 (lastStep 12 (layer 12 4 env gs tags arms) last coef)
end R3U16K1
namespace R3U16K0
open Pair54.Fold.R3U16K0
noncomputable def direct := finish 12 5 (lastStep 12 (layer 12 4 env gs tags arms) last coef)
end R3U16K0
def R3U16part : Rows := [[10,4,1,2,2,3,3,4,5,5,6,7,8,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58],[10,5,4,5,5,6,7,7,8,9,9,10,11,11,12,13,14,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60,61,62],[4,2,3,4,4,5,6,6,7,8,8,9,10,11,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,36,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60,61],[1,1,2,3,3,4,5,5,6,7,7,8,9,10,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60],[0,0,1,2,3,3,4,5,5,6,7,7,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60]]
noncomputable def R3U16bill := fuse 12 5 R3U16K1.direct R3U16K0.direct Fine2.v11 Fine0.v11 777569809268089153944605641587336838085726391845412354155119180101287970949848314913574260953627203399217812351125912747941333379624279736320000000 174011994596026374210954983585166278261052187095128289579980461911315515134553468633639304698527974337064098109686204894858444800000 1 R3U16part

private theorem losses2 :
    (equalCells R2U64bill r2q12loss1 &&
     equalCells R2U32bill r1q12loss1 &&
     equalCells R2U16bill r0q12loss1) = true := by
  simp only [R2U64bill, R2U32bill, R2U16bill, Column.fuse_eq,
    R2U64K0.direct, R2U64K1.direct, R2U32K0.direct, R2U32K1.direct, R2U16K0.direct, R2U16K1.direct,
    Column.layerR2U64K0, Column.layerR2U64K1, Column.layerR2U32K0,
    Column.layerR2U32K1, Column.layerR2U16K0, Column.layerR2U16K1]
  decide +kernel
theorem R2U64loss : equalCells R2U64bill r2q12loss1 = true := by
  have h := losses2
  simp only [Bool.and_eq_true] at h
  exact h.1.1
theorem R2U32loss : equalCells R2U32bill r1q12loss1 = true := by
  have h := losses2
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem R2U16loss : equalCells R2U16bill r0q12loss1 = true := by
  have h := losses2
  simp only [Bool.and_eq_true] at h
  exact h.2

private theorem losses3 :
    (equalCells R3U64bill r2q12loss2 &&
     equalCells R3U32bill r1q12loss2 &&
     equalCells R3U16bill r0q12loss2) = true := by
  simp only [R3U64bill, R3U32bill, R3U16bill, Fine2.v11_eq, Fine0.v11_eq, Column.fuse_eq,
    R3U64K0.direct, R3U64K1.direct, R3U32K0.direct, R3U32K1.direct, R3U16K0.direct, R3U16K1.direct,
    Column.layerR3U64K0, Column.layerR3U64K1, Column.layerR3U32K0,
    Column.layerR3U32K1, Column.layerR3U16K0, Column.layerR3U16K1, Column.finalRows_eq]
  decide +kernel
theorem R3U64loss : equalCells R3U64bill r2q12loss2 = true := by
  have h := losses3
  simp only [Bool.and_eq_true] at h
  exact h.1.1
theorem R3U32loss : equalCells R3U32bill r1q12loss2 = true := by
  have h := losses3
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem R3U16loss : equalCells R3U16bill r0q12loss2 = true := by
  have h := losses3
  simp only [Bool.and_eq_true] at h
  exact h.2
end Pair54.Stripe.Q12
