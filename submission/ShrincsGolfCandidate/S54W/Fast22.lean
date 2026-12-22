-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Modified 2026-12-20 (Yukon, M1: Stripe checkpoint v11 dropped; v6→v12 checked in one six-step kernel evaluation; proof-only; ours)
-- Modified 2026-12-20 (Yukon, M4: Stripe Fine checkpoint tables of Q8..Q20 emitted in the packed row form; step-6 checkpoint literal dropped, v0→v12 checked in one twelve-step kernel evaluation; proof-only; ours)
import ShrincsGolfCandidate.S54W.R8Fast28
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Stripe.Q22
open Flow Fold Clip Header Column
namespace Fine2
noncomputable def law : Rows := Packed.Fine2law
noncomputable def base : Rows := Packed.Fine2base
noncomputable def v0 : Rows := cells 22 7 fun a b _ => atH base a b 0
run_cmd Column.proposeRows 22 7 79 12 (Packed.expand 0 384 8 Packed.Fine2lawinput) (Packed.expand 0 384 8 Packed.Fine2baseinput)
theorem initOK : same (cells 22 7 fun a b _ => atH base a b 0) v0 = true := identicalRows _
theorem m1 : same (Stripe.step 22 7 79 law v0) v1 = true := identicalRows _
theorem m2 : same (Stripe.step 22 7 79 law v1) v2 = true := identicalRows _
theorem m3 : same (Stripe.step 22 7 79 law v2) v3 = true := identicalRows _
theorem m4 : same (Stripe.step 22 7 79 law v3) v4 = true := identicalRows _
theorem m5 : same (Stripe.step 22 7 79 law v4) v5 = true := identicalRows _
theorem m6 : same (Stripe.step 22 7 79 law v5) v6 = true := identicalRows _
theorem m7 : same (Stripe.step 22 7 79 law v6) v7 = true := identicalRows _
theorem m8 : same (Stripe.step 22 7 79 law v7) v8 = true := identicalRows _
theorem m9 : same (Stripe.step 22 7 79 law v8) v9 = true := identicalRows _
theorem m10 : same (Stripe.step 22 7 79 law v9) v10 = true := identicalRows _
theorem m11 : same (Stripe.step 22 7 79 law v10) v11 = true := identicalRows _
theorem m12 : same (Stripe.step 22 7 79 law v11) v12 = true := by
  change same (six (Stripe.step 22 7 79 law) (six (Stripe.step 22 7 79 law) v0)) v12 = true
  rw [applyRows_eq, law, Fine2Law_eq]
  decide +kernel
theorem v11_ok : same v11 v11lit = true := by
  change same (five (Stripe.step 22 7 79 law) (six (Stripe.step 22 7 79 law) v0)) v11lit = true
  rw [applyRows_eq, law, Fine2Law_eq]
  decide +kernel
theorem v11_eq : v11 = v11lit := eq_of_beq (show (v11 == v11lit) = true from v11_ok)
end Fine2
namespace Fine1
noncomputable def law : Rows := Packed.Fine1law
noncomputable def base : Rows := Packed.Fine1base
noncomputable def v0 : Rows := cells 22 7 fun a b _ => atH base a b 0
run_cmd Column.proposeRows 22 7 79 12 (Packed.expand 0 384 8 Packed.Fine1lawinput) (Packed.expand 0 384 8 Packed.Fine1baseinput)
theorem initOK : same (cells 22 7 fun a b _ => atH base a b 0) v0 = true := identicalRows _
theorem m1 : same (Stripe.step 22 7 79 law v0) v1 = true := identicalRows _
theorem m2 : same (Stripe.step 22 7 79 law v1) v2 = true := identicalRows _
theorem m3 : same (Stripe.step 22 7 79 law v2) v3 = true := identicalRows _
theorem m4 : same (Stripe.step 22 7 79 law v3) v4 = true := identicalRows _
theorem m5 : same (Stripe.step 22 7 79 law v4) v5 = true := identicalRows _
theorem m6 : same (Stripe.step 22 7 79 law v5) v6 = true := identicalRows _
theorem m7 : same (Stripe.step 22 7 79 law v6) v7 = true := identicalRows _
theorem m8 : same (Stripe.step 22 7 79 law v7) v8 = true := identicalRows _
theorem m9 : same (Stripe.step 22 7 79 law v8) v9 = true := identicalRows _
theorem m10 : same (Stripe.step 22 7 79 law v9) v10 = true := identicalRows _
theorem m11 : same (Stripe.step 22 7 79 law v10) v11 = true := identicalRows _
theorem m12 : same (Stripe.step 22 7 79 law v11) v12 = true := by
  change same (six (Stripe.step 22 7 79 law) (six (Stripe.step 22 7 79 law) v0)) v12 = true
  rw [applyRows_eq, law, Fine1Law_eq]
  decide +kernel
end Fine1
namespace Fine0
noncomputable def law : Rows := Packed.Fine0law
noncomputable def base : Rows := Packed.Fine0base
noncomputable def v0 : Rows := cells 22 7 fun a b _ => atH base a b 0
run_cmd Column.proposeRows 22 7 79 12 (Packed.expand 0 384 8 Packed.Fine0lawinput) (Packed.expand 0 384 8 Packed.Fine0baseinput)
theorem initOK : same (cells 22 7 fun a b _ => atH base a b 0) v0 = true := identicalRows _
theorem m1 : same (Stripe.step 22 7 79 law v0) v1 = true := identicalRows _
theorem m2 : same (Stripe.step 22 7 79 law v1) v2 = true := identicalRows _
theorem m3 : same (Stripe.step 22 7 79 law v2) v3 = true := identicalRows _
theorem m4 : same (Stripe.step 22 7 79 law v3) v4 = true := identicalRows _
theorem m5 : same (Stripe.step 22 7 79 law v4) v5 = true := identicalRows _
theorem m6 : same (Stripe.step 22 7 79 law v5) v6 = true := identicalRows _
theorem m7 : same (Stripe.step 22 7 79 law v6) v7 = true := identicalRows _
theorem m8 : same (Stripe.step 22 7 79 law v7) v8 = true := identicalRows _
theorem m9 : same (Stripe.step 22 7 79 law v8) v9 = true := identicalRows _
theorem m10 : same (Stripe.step 22 7 79 law v9) v10 = true := identicalRows _
theorem m11 : same (Stripe.step 22 7 79 law v10) v11 = true := identicalRows _
theorem m12 : same (Stripe.step 22 7 79 law v11) v12 = true := by
  change same (six (Stripe.step 22 7 79 law) (six (Stripe.step 22 7 79 law) v0)) v12 = true
  rw [applyRows_eq, law, Fine0Law_eq]
  decide +kernel
theorem v11_ok : same v11 v11lit = true := by
  change same (five (Stripe.step 22 7 79 law) (six (Stripe.step 22 7 79 law) v0)) v11lit = true
  rw [applyRows_eq, law, Fine0Law_eq]
  decide +kernel
theorem v11_eq : v11 = v11lit := eq_of_beq (show (v11 == v11lit) = true from v11_ok)
end Fine0
namespace Fork2
noncomputable def law : Rows := Packed.Fork2law
noncomputable def base : Rows := Packed.Fork2base
noncomputable def v0 : Rows := cells 22 5 fun a b _ => atH base a b 0
run_cmd Column.proposeRows 22 5 28 11 (Packed.expand 0 384 8 Packed.Fork2lawinput) (Packed.expand 0 384 8 Packed.Fork2baseinput)
theorem initOK : same (cells 22 5 fun a b _ => atH base a b 0) v0 = true := identicalRows _
theorem m1 : same (Stripe.step 22 5 28 law v0) v1 = true := identicalRows _
theorem m2 : same (Stripe.step 22 5 28 law v1) v2 = true := identicalRows _
theorem m3 : same (Stripe.step 22 5 28 law v2) v3 = true := identicalRows _
theorem m4 : same (Stripe.step 22 5 28 law v3) v4 = true := identicalRows _
theorem m5 : same (Stripe.step 22 5 28 law v4) v5 = true := identicalRows _
theorem m6 : same (Stripe.step 22 5 28 law v5) v6 = true := by
  change same (six (Stripe.step 22 5 28 law) v0) v6 = true
  rw [applyRows_eq, law, Fork2Law_eq]
  decide +kernel
theorem m7 : same (Stripe.step 22 5 28 law v6) v7 = true := identicalRows _
theorem m8 : same (Stripe.step 22 5 28 law v7) v8 = true := identicalRows _
theorem m9 : same (Stripe.step 22 5 28 law v8) v9 = true := identicalRows _
theorem m10 : same (Stripe.step 22 5 28 law v9) v10 = true := identicalRows _
theorem m11 : same (Stripe.step 22 5 28 law v10) v11 = true := by
  change same (five (Stripe.step 22 5 28 law) v6) v11 = true
  rw [applyRows_eq, law, Fork2Law_eq]
  decide +kernel
end Fork2
namespace Fork0
noncomputable def law : Rows := Packed.Fork0law
noncomputable def base : Rows := Packed.Fork0base
noncomputable def v0 : Rows := cells 22 5 fun a b _ => atH base a b 0
run_cmd Column.proposeRows 22 5 28 11 (Packed.expand 0 384 8 Packed.Fork0lawinput) (Packed.expand 0 384 8 Packed.Fork0baseinput)
theorem initOK : same (cells 22 5 fun a b _ => atH base a b 0) v0 = true := identicalRows _
theorem m1 : same (Stripe.step 22 5 28 law v0) v1 = true := identicalRows _
theorem m2 : same (Stripe.step 22 5 28 law v1) v2 = true := identicalRows _
theorem m3 : same (Stripe.step 22 5 28 law v2) v3 = true := identicalRows _
theorem m4 : same (Stripe.step 22 5 28 law v3) v4 = true := identicalRows _
theorem m5 : same (Stripe.step 22 5 28 law v4) v5 = true := identicalRows _
theorem m6 : same (Stripe.step 22 5 28 law v5) v6 = true := by
  change same (six (Stripe.step 22 5 28 law) v0) v6 = true
  rw [applyRows_eq, law, Fork0Law_eq]
  decide +kernel
theorem m7 : same (Stripe.step 22 5 28 law v6) v7 = true := identicalRows _
theorem m8 : same (Stripe.step 22 5 28 law v7) v8 = true := identicalRows _
theorem m9 : same (Stripe.step 22 5 28 law v8) v9 = true := identicalRows _
theorem m10 : same (Stripe.step 22 5 28 law v9) v10 = true := identicalRows _
theorem m11 : same (Stripe.step 22 5 28 law v10) v11 = true := by
  change same (five (Stripe.step 22 5 28 law) v6) v11 = true
  rw [applyRows_eq, law, Fork0Law_eq]
  decide +kernel
end Fork0
namespace Fine2
noncomputable def a0 : Rows := Stripe.Fine2a0
noncomputable def a1 : Rows := Stripe.Fine2a1
noncomputable def a2 : Rows := Stripe.Fine2a2
noncomputable def a3 : Rows := Stripe.Fine2a3
noncomputable def val2 := collapse 22 79 (startFast 22 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 22 79 (startFast 22 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 22 79 (startFast 22 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine2
namespace Fine0
noncomputable def a0 : Rows := Stripe.Fine0a0
noncomputable def a1 : Rows := Stripe.Fine0a1
noncomputable def a2 : Rows := Stripe.Fine0a2
noncomputable def a3 : Rows := Stripe.Fine0a3
noncomputable def val2 := collapse 22 79 (startFast 22 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 22 79 (startFast 22 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 22 79 (startFast 22 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine0
namespace Fine1
noncomputable def a0 : Rows := Stripe.Fine1a0
noncomputable def a1 : Rows := Stripe.Fine1a1
noncomputable def a2 : Rows := Stripe.Fine1a2
noncomputable def a3 : Rows := Stripe.Fine1a3
noncomputable def val2 := collapse 22 79 (startFast 22 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 22 79 (startFast 22 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 22 79 (startFast 22 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine1
namespace Fork2
noncomputable def a0 : Rows := Stripe.Fork2a0
noncomputable def a1 : Rows := Stripe.Fork2a1
noncomputable def a2 : Rows := Stripe.Fork2a2
noncomputable def a3 : Rows := Stripe.Fork2a3
noncomputable def val2 := collapse 22 28 (startFast 22 5 (mask 28) 1 1 30 32 v11 a0 a3 a3)
noncomputable def val1 := collapse 22 28 (startFast 22 5 (mask 28) 2 0 30 32 v11 a0 a3 a3)
noncomputable def val0 := collapse 22 28 (startFast 22 5 (mask 28) 4 0 28 32 v11 a0 a1 a2)
end Fork2
namespace Fork0
noncomputable def a0 : Rows := Stripe.Fork0a0
noncomputable def a1 : Rows := Stripe.Fork0a1
noncomputable def a2 : Rows := Stripe.Fork0a2
noncomputable def a3 : Rows := Stripe.Fork0a3
noncomputable def val2 := collapse 22 28 (startFast 22 5 (mask 28) 1 1 30 32 v11 a0 a3 a3)
noncomputable def val1 := collapse 22 28 (startFast 22 5 (mask 28) 2 0 30 32 v11 a0 a3 a3)
noncomputable def val0 := collapse 22 28 (startFast 22 5 (mask 28) 4 0 28 32 v11 a0 a1 a2)
end Fork0
private theorem routesPoint2 :
    ((verifyFine Fine2.val2 2 r2q22bins && verifyFine Fine2.val1 2 r1q22bins) &&
     verifyFine Fine2.val0 2 r0q22bins) = true := by
  simp only [Fine2.val2, Fine2.val1, Fine2.a3, startRows_eq,
    tableFine2a3_eq, Fine2.val0, Fine2.a1, Fine2.a2,
    tableFine2a1_eq, tableFine2a2_eq]
  decide +kernel
theorem bothpoint2 : (verifyFine Fine2.val2 2 r2q22bins && verifyFine Fine2.val1 2 r1q22bins) = true :=
  (Bool.and_eq_true_iff.mp routesPoint2).1
theorem point22 : verifyFine Fine2.val2 2 r2q22bins = true := (Bool.and_eq_true_iff.mp bothpoint2).1
theorem point12 : verifyFine Fine2.val1 2 r1q22bins = true := (Bool.and_eq_true_iff.mp bothpoint2).2

private theorem routesPoint0 :
    ((verifyFine Fine0.val2 0 r2q22bins && verifyFine Fine0.val1 0 r1q22bins) &&
     verifyFine Fine0.val0 0 r0q22bins) = true := by
  simp only [Fine0.val2, Fine0.val1, Fine0.a3, startRows_eq,
    tableFine0a3_eq, Fine0.val0, Fine0.a1, Fine0.a2,
    tableFine0a1_eq, tableFine0a2_eq]
  decide +kernel
theorem bothpoint0 : (verifyFine Fine0.val2 0 r2q22bins && verifyFine Fine0.val1 0 r1q22bins) = true :=
  (Bool.and_eq_true_iff.mp routesPoint0).1
theorem point20 : verifyFine Fine0.val2 0 r2q22bins = true := (Bool.and_eq_true_iff.mp bothpoint0).1
theorem point10 : verifyFine Fine0.val1 0 r1q22bins = true := (Bool.and_eq_true_iff.mp bothpoint0).2

private theorem routesPoint1 :
    ((verifyFine Fine1.val2 1 r2q22bins && verifyFine Fine1.val1 1 r1q22bins) &&
     verifyFine Fine1.val0 1 r0q22bins) = true := by
  simp only [Fine1.val2, Fine1.val1, Fine1.a3, startRows_eq,
    tableFine1a3_eq, Fine1.val0, Fine1.a1, Fine1.a2,
    tableFine1a1_eq, tableFine1a2_eq]
  decide +kernel
theorem bothpoint1 : (verifyFine Fine1.val2 1 r2q22bins && verifyFine Fine1.val1 1 r1q22bins) = true :=
  (Bool.and_eq_true_iff.mp routesPoint1).1
theorem point21 : verifyFine Fine1.val2 1 r2q22bins = true := (Bool.and_eq_true_iff.mp bothpoint1).1
theorem point11 : verifyFine Fine1.val1 1 r1q22bins = true := (Bool.and_eq_true_iff.mp bothpoint1).2

private theorem routesFork :
    ((verifyFork Fork0.val2 Fork2.val2 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] r2q22loss0 && verifyFork Fork0.val1 Fork2.val1 [0,1,2,3,4,5,6,0,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] r1q22loss0) &&
     verifyFork Fork0.val0 Fork2.val0 [0,1,2,3,4,0,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] r0q22loss0) = true := by
  simp only [Fork0.val2, Fork2.val2, Fork0.val1, Fork2.val1,
    Fork0.a3, Fork2.a3, startRows_eq, tableFork0a3_eq,
    tableFork2a3_eq, Fork0.val0, Fork2.val0, Fork0.a1,
    Fork0.a2, Fork2.a1, Fork2.a2, tableFork0a1_eq,
    tableFork0a2_eq, tableFork2a1_eq, tableFork2a2_eq]
  decide +kernel
theorem bothfork : (verifyFork Fork0.val2 Fork2.val2 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] r2q22loss0 && verifyFork Fork0.val1 Fork2.val1 [0,1,2,3,4,5,6,0,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] r1q22loss0) = true :=
  (Bool.and_eq_true_iff.mp routesFork).1
theorem fork2 : verifyFork Fork0.val2 Fork2.val2 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] r2q22loss0 = true := (Bool.and_eq_true_iff.mp bothfork).1
theorem fork1 : verifyFork Fork0.val1 Fork2.val1 [0,1,2,3,4,5,6,0,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] r1q22loss0 = true := (Bool.and_eq_true_iff.mp bothfork).2





theorem point02 : verifyFine Fine2.val0 2 r0q22bins = true :=
  (Bool.and_eq_true_iff.mp routesPoint2).2
theorem point00 : verifyFine Fine0.val0 0 r0q22bins = true :=
  (Bool.and_eq_true_iff.mp routesPoint0).2
theorem point01 : verifyFine Fine1.val0 1 r0q22bins = true :=
  (Bool.and_eq_true_iff.mp routesPoint1).2
theorem fork0 : verifyFork Fork0.val0 Fork2.val0 [0,1,2,3,4,0,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] r0q22loss0 = true :=
  (Bool.and_eq_true_iff.mp routesFork).2
open Flow Clip
namespace R2U64K1
open Pair54.Fold.R2U64K1
noncomputable def direct := finish 22 7 (layer 22 7 env gs tags arms)
end R2U64K1
namespace R2U64K0
open Pair54.Fold.R2U64K0
noncomputable def direct := finish 22 7 (layer 22 7 env gs tags arms)
end R2U64K0
def R2U64part : Rows := [[7,2,1,2,3,3,4,5,6,6,7,8,8,9,10,11,11,12,13,14,14,15,16,17,17,18,19,19,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59],[6,3,4,5,5,6,7,7,8,9,9,10,11,12,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60,61,62],[3,3,3,4,5,5,6,7,8,8,9,10,10,11,12,13,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60,61,62],[1,2,3,3,4,5,6,6,7,8,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60,61],[1,1,2,3,4,4,5,6,6,7,8,8,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,34,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60,61],[0,1,2,2,3,4,5,5,6,7,7,8,9,10,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60],[0,1,2,2,3,4,4,5,6,7,7,8,9,9,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60]]
noncomputable def R2U64bill := fuse 22 7 R2U64K1.direct R2U64K0.direct Fine2.v12 Fine0.v12 506532662216918085755909163048237445191949002959281848144001138878253517018177263964807989373425756138696031080481053366991595590260226478013534525648677207893210669360535830528 7371020360979572953596786290992712677572111758625860211672277930167234692172165726730716260112614780354430419981960634569864423105321860610471551272329484460252725248 30 R2U64part
namespace R3U64K1
open Pair54.Fold.R3U64K1
noncomputable def direct := finish 22 5 (lastStep 22 (layer 22 4 env gs tags arms) last coef)
end R3U64K1
namespace R3U64K0
open Pair54.Fold.R3U64K0
noncomputable def direct := finish 22 5 (lastStep 22 (layer 22 4 env gs tags arms) last coef)
end R3U64K0
def R3U64part : Rows := [[61,62,62,0,1,1,2,3,4,4,5,6,6,7,8,9,9,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58],[1,1,2,3,3,4,5,6,6,7,8,8,9,10,11,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60],[0,1,2,3,3,4,5,5,6,7,7,8,9,10,10,11,12,13,13,14,15,15,16,17,18,18,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60],[0,1,1,2,3,4,4,5,6,6,7,8,9,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,24,24,25,26,27,27,28,29,30,31,31,32,33,34,35,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,59,59,60],[0,1,1,2,3,4,4,5,6,6,7,8,8,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,24,24,25,26,27,27,28,29,30,31,31,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60]]
noncomputable def R3U64bill := fuse 22 5 R3U64K1.direct R3U64K0.direct Fine2.v11 Fine0.v11 19523539196564051184575199898759424845793757748078189059470513632412986652118256287543517763251434956392632038054025382209910108860295848384256092779620363567837868983843266385239738500072378078330880000000 4369163973027259474609302092847951240873773698130649060890696927143881953770734551548778292509288856040459723406169415967266759585500694897336643277727519786783354809799922110560416563200000 1 R3U64part
namespace R2U32K1
open Pair54.Fold.R2U32K1
noncomputable def direct := finish 22 7 (layer 22 7 env gs tags arms)
end R2U32K1
namespace R2U32K0
open Pair54.Fold.R2U32K0
noncomputable def direct := finish 22 7 (layer 22 7 env gs tags arms)
end R2U32K0
def R2U32part : Rows := [[6,2,1,2,2,3,4,5,5,6,7,7,8,9,10,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,39,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59],[6,3,4,4,5,6,6,7,8,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60,61,62],[2,2,3,4,4,5,6,6,7,8,9,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,37,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60,61],[1,2,2,3,4,4,5,6,6,7,8,9,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60,61],[0,1,2,2,3,4,4,5,6,7,7,8,9,9,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60],[0,1,1,2,3,3,4,5,5,6,7,8,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60],[0,0,1,2,2,3,4,5,5,6,7,7,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60]]
noncomputable def R2U32bill := fuse 22 7 R2U32K1.direct R2U32K0.direct Fine2.v12 Fine0.v12 120766797594289323271729746591624604509341479053326093708038601607859973196548763266756055205685080561326988000984443036792658708157593364241965896045846273396780650463232 1757388200993436087035366604564836663620975436836686184804982645551499054949799949343375268009332366074187855716219099657503228927927460816018951242525454630912 15 R2U32part
namespace R3U32K1
open Pair54.Fold.R3U32K1
noncomputable def direct := finish 22 5 (lastStep 22 (layer 22 4 env gs tags arms) last coef)
end R3U32K1
namespace R3U32K0
open Pair54.Fold.R3U32K0
noncomputable def direct := finish 22 5 (lastStep 22 (layer 22 4 env gs tags arms) last coef)
end R3U32K0
def R3U32part : Rows := [[61,61,62,0,1,1,2,3,3,4,5,6,6,7,8,8,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,27,27,28,29,30,31,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,53,54,55,56,57,57],[1,1,2,3,3,4,5,5,6,7,7,8,9,10,10,11,12,13,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60],[0,1,2,2,3,4,4,5,6,7,7,8,9,9,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,31,31,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60],[0,0,1,2,3,3,4,5,5,6,7,8,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60],[0,0,1,2,3,3,4,5,5,6,7,7,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60]]
noncomputable def R3U32bill := fuse 22 5 R3U32K1.direct R3U32K0.direct Fine2.v11 Fine0.v11 4654774474278462215560722326936584674309195935267970337741497428992506659535945960889701309979304064844282159341341348221280600752901041122497580714135256664237468000374619098958906769769758720000000 1041689866310896748211217425548541841715281891377126946661638480936022270624812734496302197577783788690676623202841142646614732643485234951337967700416450449653471662950497176780800000 1 R3U32part
namespace R2U16K1
open Pair54.Fold.R2U16K1
noncomputable def direct := finish 22 7 (layer 22 7 env gs tags arms)
end R2U16K1
namespace R2U16K0
open Pair54.Fold.R2U16K0
noncomputable def direct := finish 22 7 (layer 22 7 env gs tags arms)
end R2U16K0
def R2U16part : Rows := [[7,2,1,2,3,3,4,5,5,6,7,8,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59],[6,3,4,5,5,6,7,7,8,9,10,10,11,12,12,13,14,15,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60,61,62],[3,3,3,4,5,6,6,7,8,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60,61,62],[1,2,3,3,4,5,5,6,7,8,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60,61],[1,1,2,3,3,4,5,6,6,7,8,8,9,10,11,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60,61],[0,1,2,2,3,4,4,5,6,6,7,8,9,9,10,11,12,12,13,14,14,15,16,17,17,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,31,31,32,33,34,35,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60],[0,1,1,2,3,3,4,5,6,6,7,8,8,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,34,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60]]
noncomputable def R2U16bill := fuse 22 7 R2U16K1.direct R2U16K0.direct Fine2.v12 Fine0.v12 28793048285076456849987446449190283896766061557132266451844835664715760516297522370041860391064901485759493828054533728788532902755163518009654497157537048672862208 418993997810706159361688281193932691483730181893512293053861295116305125939798343025058571817715732115313495568327689089179808837873330310826051531440128 7 R2U16part
namespace R3U16K1
open Pair54.Fold.R3U16K1
noncomputable def direct := finish 22 5 (lastStep 22 (layer 22 4 env gs tags arms) last coef)
end R3U16K1
namespace R3U16K0
open Pair54.Fold.R3U16K0
noncomputable def direct := finish 22 5 (lastStep 22 (layer 22 4 env gs tags arms) last coef)
end R3U16K0
def R3U16part : Rows := [[61,61,62,0,0,1,2,3,3,4,5,5,6,7,8,8,9,10,11,11,12,13,13,14,15,16,16,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,34,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57],[0,1,2,2,3,4,4,5,6,7,7,8,9,9,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,31,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60],[0,1,1,2,3,4,4,5,6,6,7,8,8,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60],[0,0,1,2,2,3,4,5,5,6,7,7,8,9,10,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60],[0,0,1,2,2,3,4,4,5,6,7,7,8,9,9,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60]]
noncomputable def R3U16bill := fuse 22 5 R3U16K1.direct R3U16K0.direct Fine2.v11 Fine0.v11 1109784716195693544283085424169679802491473182503693184314131123779417672046648493025231673712564483843870677790961587004966879070496807366012950113805593648967139244168905997028090183680000000 248358217790340601971439701449523411206074211925775276818666095956807677894786056160045194048353144810361057091436658536580737267371472108683101582626450169003837505090355200000 1 R3U16part

private theorem losses2 :
    (equalCells R2U64bill r2q22loss1 &&
     equalCells R2U32bill r1q22loss1 &&
     equalCells R2U16bill r0q22loss1) = true := by
  simp only [R2U64bill, R2U32bill, R2U16bill, fuse_eq, fuseK, productK, Header.get,
    fetch_eq, stored, fold_indices,
    R2U64K0.direct, R2U64K1.direct, R2U32K0.direct, R2U32K1.direct, R2U16K0.direct, R2U16K1.direct,
    layerR2U64K0, layerR2U64K1, layerR2U32K0,
    layerR2U32K1, layerR2U16K0, layerR2U16K1]
  decide +kernel
theorem R2U64loss : equalCells R2U64bill r2q22loss1 = true := by
  have h := losses2
  simp only [Bool.and_eq_true] at h
  exact h.1.1
theorem R2U32loss : equalCells R2U32bill r1q22loss1 = true := by
  have h := losses2
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem R2U16loss : equalCells R2U16bill r0q22loss1 = true := by
  have h := losses2
  simp only [Bool.and_eq_true] at h
  exact h.2

private theorem losses3 :
    (equalCells R3U64bill r2q22loss2 &&
     equalCells R3U32bill r1q22loss2 &&
     equalCells R3U16bill r0q22loss2) = true := by
  simp only [R3U64bill, R3U32bill, R3U16bill, Fine2.v11_eq, Fine0.v11_eq, fuse_eq, fuseK, productK, Header.get,
    fetch_eq, stored, fold_indices,
    R3U64K0.direct, R3U64K1.direct, R3U32K0.direct, R3U32K1.direct, R3U16K0.direct, R3U16K1.direct,
    layerR3U64K0, layerR3U64K1, layerR3U32K0,
    layerR3U32K1, layerR3U16K0, layerR3U16K1, finalRows_eq]
  decide +kernel
theorem R3U64loss : equalCells R3U64bill r2q22loss2 = true := by
  have h := losses3
  simp only [Bool.and_eq_true] at h
  exact h.1.1
theorem R3U32loss : equalCells R3U32bill r1q22loss2 = true := by
  have h := losses3
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem R3U16loss : equalCells R3U16bill r0q22loss2 = true := by
  have h := losses3
  simp only [Bool.and_eq_true] at h
  exact h.2
end Pair54.Stripe.Q22
