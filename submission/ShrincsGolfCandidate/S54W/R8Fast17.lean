-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Modified 2026-12-20 (Yukon, M1: Stripe checkpoint v11 dropped; v6→v12 checked in one six-step kernel evaluation; proof-only; ours)
-- Modified 2026-12-20 (Yukon, M4: Stripe Fine checkpoint tables of Q8..Q20 emitted in the packed row form; step-6 checkpoint literal dropped, v0→v12 checked in one twelve-step kernel evaluation; proof-only; ours)
import ShrincsGolfCandidate.S54W.R8Fast8
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Stripe.Q17
open Flow Fold Clip Header
namespace Fine2
noncomputable def law : Rows := Packed.Fine2law
noncomputable def base : Rows := Packed.Fine2base
noncomputable def v0 : Rows := cells 17 7 fun a b _ => atH base a b 0
run_cmd checkpointRows 17 7 79 12 (Packed.expand 0 384 8 Packed.Fine2lawinput) (Packed.expand 0 384 8 Packed.Fine2baseinput) true
theorem initOK : same (cells 17 7 fun a b _ => atH base a b 0) v0 = true := identicalRows _
theorem m1 : same (Stripe.step 17 7 79 law v0) v1 = true := identicalRows _
theorem m2 : same (Stripe.step 17 7 79 law v1) v2 = true := identicalRows _
theorem m3 : same (Stripe.step 17 7 79 law v2) v3 = true := identicalRows _
theorem m4 : same (Stripe.step 17 7 79 law v3) v4 = true := identicalRows _
theorem m5 : same (Stripe.step 17 7 79 law v4) v5 = true := identicalRows _
theorem m6 : same (Stripe.step 17 7 79 law v5) v6 = true := identicalRows _
theorem m7 : same (Stripe.step 17 7 79 law v6) v7 = true := identicalRows _
theorem m8 : same (Stripe.step 17 7 79 law v7) v8 = true := identicalRows _
theorem m9 : same (Stripe.step 17 7 79 law v8) v9 = true := identicalRows _
theorem m10 : same (Stripe.step 17 7 79 law v9) v10 = true := identicalRows _
theorem m11 : same (Stripe.step 17 7 79 law v10) v11 = true := identicalRows _
theorem m12 : same (Stripe.step 17 7 79 law v11) v12 = true := by
  change same (Column.six (Stripe.step 17 7 79 law) (Column.six (Stripe.step 17 7 79 law) v0)) v12 = true
  rw [Column.applyRows_eq, law, Column.Fine2Law_eq]
  decide +kernel
theorem v11_ok : same v11 v11lit = true := by
  change same (Column.five (Stripe.step 17 7 79 law) (Column.six (Stripe.step 17 7 79 law) v0)) v11lit = true
  rw [Column.applyRows_eq, law, Column.Fine2Law_eq]
  decide +kernel
theorem v11_eq : v11 = v11lit := eq_of_beq (show (v11 == v11lit) = true from v11_ok)
end Fine2
namespace Fine1
noncomputable def law : Rows := Packed.Fine1law
noncomputable def base : Rows := Packed.Fine1base
noncomputable def v0 : Rows := cells 17 7 fun a b _ => atH base a b 0
run_cmd checkpointRows 17 7 79 12 (Packed.expand 0 384 8 Packed.Fine1lawinput) (Packed.expand 0 384 8 Packed.Fine1baseinput) true
theorem initOK : same (cells 17 7 fun a b _ => atH base a b 0) v0 = true := identicalRows _
theorem m1 : same (Stripe.step 17 7 79 law v0) v1 = true := identicalRows _
theorem m2 : same (Stripe.step 17 7 79 law v1) v2 = true := identicalRows _
theorem m3 : same (Stripe.step 17 7 79 law v2) v3 = true := identicalRows _
theorem m4 : same (Stripe.step 17 7 79 law v3) v4 = true := identicalRows _
theorem m5 : same (Stripe.step 17 7 79 law v4) v5 = true := identicalRows _
theorem m6 : same (Stripe.step 17 7 79 law v5) v6 = true := identicalRows _
theorem m7 : same (Stripe.step 17 7 79 law v6) v7 = true := identicalRows _
theorem m8 : same (Stripe.step 17 7 79 law v7) v8 = true := identicalRows _
theorem m9 : same (Stripe.step 17 7 79 law v8) v9 = true := identicalRows _
theorem m10 : same (Stripe.step 17 7 79 law v9) v10 = true := identicalRows _
theorem m11 : same (Stripe.step 17 7 79 law v10) v11 = true := identicalRows _
theorem m12 : same (Stripe.step 17 7 79 law v11) v12 = true := by
  change same (Column.six (Stripe.step 17 7 79 law) (Column.six (Stripe.step 17 7 79 law) v0)) v12 = true
  rw [Column.applyRows_eq, law, Column.Fine1Law_eq]
  decide +kernel
end Fine1
namespace Fine0
noncomputable def law : Rows := Packed.Fine0law
noncomputable def base : Rows := Packed.Fine0base
noncomputable def v0 : Rows := cells 17 7 fun a b _ => atH base a b 0
run_cmd checkpointRows 17 7 79 12 (Packed.expand 0 384 8 Packed.Fine0lawinput) (Packed.expand 0 384 8 Packed.Fine0baseinput) true
theorem initOK : same (cells 17 7 fun a b _ => atH base a b 0) v0 = true := identicalRows _
theorem m1 : same (Stripe.step 17 7 79 law v0) v1 = true := identicalRows _
theorem m2 : same (Stripe.step 17 7 79 law v1) v2 = true := identicalRows _
theorem m3 : same (Stripe.step 17 7 79 law v2) v3 = true := identicalRows _
theorem m4 : same (Stripe.step 17 7 79 law v3) v4 = true := identicalRows _
theorem m5 : same (Stripe.step 17 7 79 law v4) v5 = true := identicalRows _
theorem m6 : same (Stripe.step 17 7 79 law v5) v6 = true := identicalRows _
theorem m7 : same (Stripe.step 17 7 79 law v6) v7 = true := identicalRows _
theorem m8 : same (Stripe.step 17 7 79 law v7) v8 = true := identicalRows _
theorem m9 : same (Stripe.step 17 7 79 law v8) v9 = true := identicalRows _
theorem m10 : same (Stripe.step 17 7 79 law v9) v10 = true := identicalRows _
theorem m11 : same (Stripe.step 17 7 79 law v10) v11 = true := identicalRows _
theorem m12 : same (Stripe.step 17 7 79 law v11) v12 = true := by
  change same (Column.six (Stripe.step 17 7 79 law) (Column.six (Stripe.step 17 7 79 law) v0)) v12 = true
  rw [Column.applyRows_eq, law, Column.Fine0Law_eq]
  decide +kernel
theorem v11_ok : same v11 v11lit = true := by
  change same (Column.five (Stripe.step 17 7 79 law) (Column.six (Stripe.step 17 7 79 law) v0)) v11lit = true
  rw [Column.applyRows_eq, law, Column.Fine0Law_eq]
  decide +kernel
theorem v11_eq : v11 = v11lit := eq_of_beq (show (v11 == v11lit) = true from v11_ok)
end Fine0
namespace Fork2
noncomputable def law : Rows := Packed.Fork2law
noncomputable def base : Rows := Packed.Fork2base
noncomputable def v0 : Rows := cells 17 5 fun a b _ => atH base a b 0
run_cmd checkpointRows 17 5 28 11 (Packed.expand 0 384 8 Packed.Fork2lawinput) (Packed.expand 0 384 8 Packed.Fork2baseinput)
theorem initOK : same (cells 17 5 fun a b _ => atH base a b 0) v0 = true := identicalRows _
theorem m1 : same (Stripe.step 17 5 28 law v0) v1 = true := identicalRows _
theorem m2 : same (Stripe.step 17 5 28 law v1) v2 = true := identicalRows _
theorem m3 : same (Stripe.step 17 5 28 law v2) v3 = true := identicalRows _
theorem m4 : same (Stripe.step 17 5 28 law v3) v4 = true := identicalRows _
theorem m5 : same (Stripe.step 17 5 28 law v4) v5 = true := identicalRows _
theorem m6 : same (Stripe.step 17 5 28 law v5) v6 = true := by
  change same (Column.six (Stripe.step 17 5 28 law) v0) v6 = true
  rw [Column.applyRows_eq, law, Column.Fork2Law_eq]
  decide +kernel
theorem m7 : same (Stripe.step 17 5 28 law v6) v7 = true := identicalRows _
theorem m8 : same (Stripe.step 17 5 28 law v7) v8 = true := identicalRows _
theorem m9 : same (Stripe.step 17 5 28 law v8) v9 = true := identicalRows _
theorem m10 : same (Stripe.step 17 5 28 law v9) v10 = true := identicalRows _
theorem m11 : same (Stripe.step 17 5 28 law v10) v11 = true := by
  change same (Column.five (Stripe.step 17 5 28 law) v6) v11 = true
  rw [Column.applyRows_eq, law, Column.Fork2Law_eq]
  decide +kernel
end Fork2
namespace Fork0
noncomputable def law : Rows := Packed.Fork0law
noncomputable def base : Rows := Packed.Fork0base
noncomputable def v0 : Rows := cells 17 5 fun a b _ => atH base a b 0
run_cmd checkpointRows 17 5 28 11 (Packed.expand 0 384 8 Packed.Fork0lawinput) (Packed.expand 0 384 8 Packed.Fork0baseinput)
theorem initOK : same (cells 17 5 fun a b _ => atH base a b 0) v0 = true := identicalRows _
theorem m1 : same (Stripe.step 17 5 28 law v0) v1 = true := identicalRows _
theorem m2 : same (Stripe.step 17 5 28 law v1) v2 = true := identicalRows _
theorem m3 : same (Stripe.step 17 5 28 law v2) v3 = true := identicalRows _
theorem m4 : same (Stripe.step 17 5 28 law v3) v4 = true := identicalRows _
theorem m5 : same (Stripe.step 17 5 28 law v4) v5 = true := identicalRows _
theorem m6 : same (Stripe.step 17 5 28 law v5) v6 = true := by
  change same (Column.six (Stripe.step 17 5 28 law) v0) v6 = true
  rw [Column.applyRows_eq, law, Column.Fork0Law_eq]
  decide +kernel
theorem m7 : same (Stripe.step 17 5 28 law v6) v7 = true := identicalRows _
theorem m8 : same (Stripe.step 17 5 28 law v7) v8 = true := identicalRows _
theorem m9 : same (Stripe.step 17 5 28 law v8) v9 = true := identicalRows _
theorem m10 : same (Stripe.step 17 5 28 law v9) v10 = true := identicalRows _
theorem m11 : same (Stripe.step 17 5 28 law v10) v11 = true := by
  change same (Column.five (Stripe.step 17 5 28 law) v6) v11 = true
  rw [Column.applyRows_eq, law, Column.Fork0Law_eq]
  decide +kernel
end Fork0
namespace Fine2
noncomputable def a0 : Rows := Stripe.Fine2a0
noncomputable def a1 : Rows := Stripe.Fine2a1
noncomputable def a2 : Rows := Stripe.Fine2a2
noncomputable def a3 : Rows := Stripe.Fine2a3
noncomputable def val2 := collapse 17 79 (startFast 17 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 17 79 (startFast 17 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 17 79 (startFast 17 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine2
namespace Fine0
noncomputable def a0 : Rows := Stripe.Fine0a0
noncomputable def a1 : Rows := Stripe.Fine0a1
noncomputable def a2 : Rows := Stripe.Fine0a2
noncomputable def a3 : Rows := Stripe.Fine0a3
noncomputable def val2 := collapse 17 79 (startFast 17 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 17 79 (startFast 17 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 17 79 (startFast 17 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine0
namespace Fine1
noncomputable def a0 : Rows := Stripe.Fine1a0
noncomputable def a1 : Rows := Stripe.Fine1a1
noncomputable def a2 : Rows := Stripe.Fine1a2
noncomputable def a3 : Rows := Stripe.Fine1a3
noncomputable def val2 := collapse 17 79 (startFast 17 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 17 79 (startFast 17 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 17 79 (startFast 17 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine1
namespace Fork2
noncomputable def a0 : Rows := Stripe.Fork2a0
noncomputable def a1 : Rows := Stripe.Fork2a1
noncomputable def a2 : Rows := Stripe.Fork2a2
noncomputable def a3 : Rows := Stripe.Fork2a3
noncomputable def val2 := collapse 17 28 (startFast 17 5 (mask 28) 1 1 30 32 v11 a0 a3 a3)
noncomputable def val1 := collapse 17 28 (startFast 17 5 (mask 28) 2 0 30 32 v11 a0 a3 a3)
noncomputable def val0 := collapse 17 28 (startFast 17 5 (mask 28) 4 0 28 32 v11 a0 a1 a2)
end Fork2
namespace Fork0
noncomputable def a0 : Rows := Stripe.Fork0a0
noncomputable def a1 : Rows := Stripe.Fork0a1
noncomputable def a2 : Rows := Stripe.Fork0a2
noncomputable def a3 : Rows := Stripe.Fork0a3
noncomputable def val2 := collapse 17 28 (startFast 17 5 (mask 28) 1 1 30 32 v11 a0 a3 a3)
noncomputable def val1 := collapse 17 28 (startFast 17 5 (mask 28) 2 0 30 32 v11 a0 a3 a3)
noncomputable def val0 := collapse 17 28 (startFast 17 5 (mask 28) 4 0 28 32 v11 a0 a1 a2)
end Fork0
private theorem routesPoint2 :
    ((verifyFine Fine2.val2 2 r2q17bins && verifyFine Fine2.val1 2 r1q17bins) &&
     verifyFine Fine2.val0 2 r0q17bins) = true := by
  simp only [Fine2.val2, Fine2.val1, Fine2.a3, Column.startRows_eq,
    Column.tableFine2a3_eq, Fine2.val0, Fine2.a1, Fine2.a2,
    Column.tableFine2a1_eq, Column.tableFine2a2_eq]
  decide +kernel
theorem bothpoint2 : (verifyFine Fine2.val2 2 r2q17bins && verifyFine Fine2.val1 2 r1q17bins) = true :=
  (Bool.and_eq_true_iff.mp routesPoint2).1
theorem point22 : verifyFine Fine2.val2 2 r2q17bins = true := (Bool.and_eq_true_iff.mp bothpoint2).1
theorem point12 : verifyFine Fine2.val1 2 r1q17bins = true := (Bool.and_eq_true_iff.mp bothpoint2).2

private theorem routesPoint0 :
    ((verifyFine Fine0.val2 0 r2q17bins && verifyFine Fine0.val1 0 r1q17bins) &&
     verifyFine Fine0.val0 0 r0q17bins) = true := by
  simp only [Fine0.val2, Fine0.val1, Fine0.a3, Column.startRows_eq,
    Column.tableFine0a3_eq, Fine0.val0, Fine0.a1, Fine0.a2,
    Column.tableFine0a1_eq, Column.tableFine0a2_eq]
  decide +kernel
theorem bothpoint0 : (verifyFine Fine0.val2 0 r2q17bins && verifyFine Fine0.val1 0 r1q17bins) = true :=
  (Bool.and_eq_true_iff.mp routesPoint0).1
theorem point20 : verifyFine Fine0.val2 0 r2q17bins = true := (Bool.and_eq_true_iff.mp bothpoint0).1
theorem point10 : verifyFine Fine0.val1 0 r1q17bins = true := (Bool.and_eq_true_iff.mp bothpoint0).2

private theorem routesPoint1 :
    ((verifyFine Fine1.val2 1 r2q17bins && verifyFine Fine1.val1 1 r1q17bins) &&
     verifyFine Fine1.val0 1 r0q17bins) = true := by
  simp only [Fine1.val2, Fine1.val1, Fine1.a3, Column.startRows_eq,
    Column.tableFine1a3_eq, Fine1.val0, Fine1.a1, Fine1.a2,
    Column.tableFine1a1_eq, Column.tableFine1a2_eq]
  decide +kernel
theorem bothpoint1 : (verifyFine Fine1.val2 1 r2q17bins && verifyFine Fine1.val1 1 r1q17bins) = true :=
  (Bool.and_eq_true_iff.mp routesPoint1).1
theorem point21 : verifyFine Fine1.val2 1 r2q17bins = true := (Bool.and_eq_true_iff.mp bothpoint1).1
theorem point11 : verifyFine Fine1.val1 1 r1q17bins = true := (Bool.and_eq_true_iff.mp bothpoint1).2

private theorem routesFork :
    ((verifyFork Fork0.val2 Fork2.val2 [0,0,1,2,3,4,5,6,7,0,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25] r2q17loss0 && verifyFork Fork0.val1 Fork2.val1 [0,1,2,3,2,4,5,1,6,7,8,9,0,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] r1q17loss0) &&
     verifyFork Fork0.val0 Fork2.val0 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] r0q17loss0) = true := by
  simp only [Fork0.val2, Fork2.val2, Fork0.val1, Fork2.val1,
    Fork0.a3, Fork2.a3, Column.startRows_eq, Column.tableFork0a3_eq,
    Column.tableFork2a3_eq, Fork0.val0, Fork2.val0, Fork0.a1,
    Fork0.a2, Fork2.a1, Fork2.a2, Column.tableFork0a1_eq,
    Column.tableFork0a2_eq, Column.tableFork2a1_eq, Column.tableFork2a2_eq]
  decide +kernel
theorem bothfork : (verifyFork Fork0.val2 Fork2.val2 [0,0,1,2,3,4,5,6,7,0,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25] r2q17loss0 && verifyFork Fork0.val1 Fork2.val1 [0,1,2,3,2,4,5,1,6,7,8,9,0,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] r1q17loss0) = true :=
  (Bool.and_eq_true_iff.mp routesFork).1
theorem fork2 : verifyFork Fork0.val2 Fork2.val2 [0,0,1,2,3,4,5,6,7,0,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25] r2q17loss0 = true := (Bool.and_eq_true_iff.mp bothfork).1
theorem fork1 : verifyFork Fork0.val1 Fork2.val1 [0,1,2,3,2,4,5,1,6,7,8,9,0,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] r1q17loss0 = true := (Bool.and_eq_true_iff.mp bothfork).2





theorem point02 : verifyFine Fine2.val0 2 r0q17bins = true :=
  (Bool.and_eq_true_iff.mp routesPoint2).2
theorem point00 : verifyFine Fine0.val0 0 r0q17bins = true :=
  (Bool.and_eq_true_iff.mp routesPoint0).2
theorem point01 : verifyFine Fine1.val0 1 r0q17bins = true :=
  (Bool.and_eq_true_iff.mp routesPoint1).2
theorem fork0 : verifyFork Fork0.val0 Fork2.val0 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] r0q17loss0 = true :=
  (Bool.and_eq_true_iff.mp routesFork).2
open Flow Clip
namespace R2U64K1
open Pair54.Fold.R2U64K1
noncomputable def direct := finish 17 7 (layer 17 7 env gs tags arms)
end R2U64K1
namespace R2U64K0
open Pair54.Fold.R2U64K0
noncomputable def direct := finish 17 7 (layer 17 7 env gs tags arms)
end R2U64K0
def R2U64part : Rows := [[14,9,4,4,3,4,4,5,6,6,7,8,9,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,36,37,38,39,40,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59],[14,8,5,5,6,6,7,8,8,9,10,10,11,12,13,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60,61,62],[8,4,3,4,5,6,6,7,8,8,9,10,10,11,12,13,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,28,28,29,30,31,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60,61,62],[4,2,3,3,4,5,5,6,7,7,8,9,10,10,11,12,13,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,46,47,48,49,50,50,51,52,53,54,55,55,56,57,58,59,59,60,61],[2,1,2,3,3,4,5,5,6,7,7,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,36,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60],[1,1,1,2,3,3,4,5,6,6,7,8,8,9,10,11,11,12,13,14,14,15,16,16,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60],[0,0,1,2,2,3,4,5,5,6,7,7,8,9,10,10,11,12,13,13,14,15,15,16,17,18,18,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60]]
noncomputable def R2U64bill := fuse 17 7 R2U64K1.direct R2U64K0.direct Fine2.v12 Fine0.v12 429049853758163107186368799942587076079339706258956588087153966199096448962353503257659977541340909686081019461967553627320124249982290238285876768194691072 6243497100631984462763194459586332611497196285329942301718313919250743477639531240240612206126983942319653862242813245790895951358576570612580352 30 R2U64part
namespace R3U64K1
open Pair54.Fold.R3U64K1
noncomputable def direct := finish 17 5 (lastStep 17 (layer 17 4 env gs tags arms) last coef)
end R3U64K1
namespace R3U64K0
open Pair54.Fold.R3U64K0
noncomputable def direct := finish 17 5 (lastStep 17 (layer 17 4 env gs tags arms) last coef)
end R3U64K0
def R3U64part : Rows := [[0,62,0,0,1,2,2,3,4,4,5,6,7,7,8,9,10,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58],[2,2,3,3,4,5,5,6,7,7,8,9,10,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60,61],[1,1,2,3,4,4,5,6,6,7,8,8,9,10,11,11,12,13,14,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60,61],[0,1,2,2,3,4,4,5,6,6,7,8,9,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60],[0,0,1,2,3,3,4,5,5,6,7,8,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60]]
noncomputable def R3U64bill := fuse 17 5 R3U64K1.direct R3U64K0.direct Fine2.v11 Fine0.v11 504671659744278051349777080836101869177342988452298042972930090299731851722139478181466835718567601290428991792833397541911326275338436683347458762821403819983579180265635840000000 112940241611040893063291014845855630122093412831316198580073476458350195523410573587191353930553825562292812306366912951753300725327550075545833161698487933337600000 1 R3U64part
namespace R2U32K1
open Pair54.Fold.R2U32K1
noncomputable def direct := finish 17 7 (layer 17 7 env gs tags arms)
end R2U32K1
namespace R2U32K0
open Pair54.Fold.R2U32K0
noncomputable def direct := finish 17 7 (layer 17 7 env gs tags arms)
end R2U32K0
def R2U32part : Rows := [[15,9,5,5,4,4,5,6,6,7,8,9,9,10,11,11,12,13,14,14,15,16,17,17,18,19,19,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60],[14,9,6,6,6,7,8,8,9,10,10,11,12,13,13,14,15,15,16,17,18,18,19,20,21,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60,61,62,63],[9,4,4,5,5,6,7,7,8,9,10,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60,61,61,62],[5,3,3,4,5,5,6,7,7,8,9,9,10,11,12,12,13,14,15,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60,61,61],[2,2,2,3,4,4,5,6,7,7,8,9,9,10,11,12,12,13,14,15,15,16,17,17,18,19,20,20,21,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60,61],[1,1,2,3,3,4,5,5,6,7,7,8,9,10,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60],[0,1,2,2,3,4,4,5,6,6,7,8,9,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60]]
noncomputable def R2U32bill := fuse 17 7 R2U32K1.direct R2U32K0.direct Fine2.v12 Fine0.v12 3273390607896141870013189696827599152216642046043064789483291368096133796404674554883270092325904157150886684127560071009217256545885393053328527589376 47634102635436893179040485073748265163400240214004076398607741693502376385799646303105256699577209032590132615988260237052123652332890095616 15 R2U32part
namespace R3U32K1
open Pair54.Fold.R3U32K1
noncomputable def direct := finish 17 5 (lastStep 17 (layer 17 4 env gs tags arms) last coef)
end R3U32K1
namespace R3U32K0
open Pair54.Fold.R3U32K0
noncomputable def direct := finish 17 5 (lastStep 17 (layer 17 4 env gs tags arms) last coef)
end R3U32K0
def R3U32part : Rows := [[0,62,0,0,1,2,2,3,4,4,5,6,7,7,8,9,9,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,50,51,52,53,54,54,55,56,57,58],[2,2,3,3,4,5,5,6,7,7,8,9,9,10,11,12,12,13,14,15,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60,61],[1,1,2,3,3,4,5,5,6,7,8,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60],[0,1,1,2,3,3,4,5,6,6,7,8,8,9,10,11,11,12,13,14,14,15,16,16,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60],[0,0,1,2,2,3,4,5,5,6,7,7,8,9,10,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60]]
noncomputable def R3U32bill := fuse 17 5 R3U32K1.direct R3U32K0.direct Fine2.v11 Fine0.v11 3850339200929855738447395941437544778269523532503494590552750322721342862870326829387411771534481821368629392950694256148615465357501500574855489828654509124630578462720000000 861665661705329079157188528792233506180522253656892384186351596514512600123676861474543410725050549028723238421378425230051427652950668911329903882587340800000 1 R3U32part
namespace R2U16K1
open Pair54.Fold.R2U16K1
noncomputable def direct := finish 17 7 (layer 17 7 env gs tags arms)
end R2U16K1
namespace R2U16K0
open Pair54.Fold.R2U16K0
noncomputable def direct := finish 17 7 (layer 17 7 env gs tags arms)
end R2U16K0
def R2U16part : Rows := [[14,9,4,4,3,4,4,5,6,6,7,8,8,9,10,11,11,12,13,14,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,26,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59],[14,9,5,5,6,6,7,8,9,9,10,11,11,12,13,13,14,15,16,16,17,18,19,19,20,21,21,22,23,24,24,25,26,27,28,28,29,30,31,31,32,33,34,34,35,36,37,38,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60,61,61,62],[8,4,4,4,5,6,6,7,8,8,9,10,11,11,12,13,14,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60,61,62],[4,2,3,3,4,5,5,6,7,8,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60,61],[2,1,2,3,3,4,5,5,6,7,7,8,9,10,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60],[0,0,1,2,3,3,4,5,5,6,7,8,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60],[0,0,1,2,2,3,4,4,5,6,6,7,8,9,9,10,11,12,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,24,24,25,26,27,27,28,29,30,31,31,32,33,34,35,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59]]
noncomputable def R2U16bill := fuse 17 7 R2U16K1.direct R2U16K0.direct Fine2.v12 Fine0.v12 24973988402527937851052777838345330445988785141319769206873255677002973910558124960962448824507935769278615448971252983163583805434306282450321408 363419362147803445274661903944002267176820680343659030140745099590319644056698961663095525356881782780381260803133088966767300814307328 7 R2U16part
namespace R3U16K1
open Pair54.Fold.R3U16K1
noncomputable def direct := finish 17 5 (lastStep 17 (layer 17 4 env gs tags arms) last coef)
end R3U16K1
namespace R3U16K0
open Pair54.Fold.R3U16K0
noncomputable def direct := finish 17 5 (lastStep 17 (layer 17 4 env gs tags arms) last coef)
end R3U16K0
def R3U16part : Rows := [[0,62,0,0,1,2,2,3,4,4,5,6,7,7,8,9,10,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,50,51,52,53,54,54,55,56,57,58],[2,2,3,3,4,5,5,6,7,7,8,9,9,10,11,12,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60,61],[1,1,2,3,3,4,5,5,6,7,8,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,43,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60],[0,1,1,2,3,3,4,5,5,6,7,8,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60],[0,0,1,2,2,3,4,4,5,6,7,7,8,9,9,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,28,28,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60]]
noncomputable def R3U16bill := fuse 17 5 R3U16K1.direct R3U16K0.direct Fine2.v11 Fine0.v11 29375756843031736285761992961407049394756496677425343250677111226816885855639090190028471157337050028752360480886034058751033518657695774649471205357776711461109760000000 6573987287180550225503452520692699479526689557318820069781124851337528992642798320576045308876423256139551074381854440536891385291676856318129759846400000 1 R3U16part

private theorem losses2 :
    (equalCells R2U64bill r2q17loss1 &&
     equalCells R2U32bill r1q17loss1 &&
     equalCells R2U16bill r0q17loss1) = true := by
  simp only [R2U64bill, R2U32bill, R2U16bill, Column.fuse_eq,
    R2U64K0.direct, R2U64K1.direct, R2U32K0.direct, R2U32K1.direct, R2U16K0.direct, R2U16K1.direct,
    Column.layerR2U64K0, Column.layerR2U64K1, Column.layerR2U32K0,
    Column.layerR2U32K1, Column.layerR2U16K0, Column.layerR2U16K1]
  decide +kernel
theorem R2U64loss : equalCells R2U64bill r2q17loss1 = true := by
  have h := losses2
  simp only [Bool.and_eq_true] at h
  exact h.1.1
theorem R2U32loss : equalCells R2U32bill r1q17loss1 = true := by
  have h := losses2
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem R2U16loss : equalCells R2U16bill r0q17loss1 = true := by
  have h := losses2
  simp only [Bool.and_eq_true] at h
  exact h.2

private theorem losses3 :
    (equalCells R3U64bill r2q17loss2 &&
     equalCells R3U32bill r1q17loss2 &&
     equalCells R3U16bill r0q17loss2) = true := by
  simp only [R3U64bill, R3U32bill, R3U16bill, Fine2.v11_eq, Fine0.v11_eq, Column.fuse_eq,
    R3U64K0.direct, R3U64K1.direct, R3U32K0.direct, R3U32K1.direct, R3U16K0.direct, R3U16K1.direct,
    Column.layerR3U64K0, Column.layerR3U64K1, Column.layerR3U32K0,
    Column.layerR3U32K1, Column.layerR3U16K0, Column.layerR3U16K1, Column.finalRows_eq]
  decide +kernel
theorem R3U64loss : equalCells R3U64bill r2q17loss2 = true := by
  have h := losses3
  simp only [Bool.and_eq_true] at h
  exact h.1.1
theorem R3U32loss : equalCells R3U32bill r1q17loss2 = true := by
  have h := losses3
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem R3U16loss : equalCells R3U16bill r0q17loss2 = true := by
  have h := losses3
  simp only [Bool.and_eq_true] at h
  exact h.2
end Pair54.Stripe.Q17
