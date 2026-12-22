-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Modified 2026-12-20 (Yukon, M1: Stripe checkpoint v11 dropped; v6→v12 checked in one six-step kernel evaluation; proof-only; ours)
-- Modified 2026-12-20 (Yukon, M4: Stripe Fine checkpoint tables of Q8..Q20 emitted in the packed row form; step-6 checkpoint literal dropped, v0→v12 checked in one twelve-step kernel evaluation; proof-only; ours)
import ShrincsGolfCandidate.S54W.R8Fast8
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Stripe.Q20
open Flow Fold Clip Header Column
namespace Fine2
noncomputable def law : Rows := Packed.Fine2law
noncomputable def base : Rows := Packed.Fine2base
noncomputable def v0 : Rows := cells 20 7 fun a b _ => atH base a b 0
run_cmd checkpointRows 20 7 79 12 (Packed.expand 0 384 8 Packed.Fine2lawinput) (Packed.expand 0 384 8 Packed.Fine2baseinput) true
theorem initOK : same (cells 20 7 fun a b _ => atH base a b 0) v0 = true := identicalRows _
theorem m1 : same (Stripe.step 20 7 79 law v0) v1 = true := identicalRows _
theorem m2 : same (Stripe.step 20 7 79 law v1) v2 = true := identicalRows _
theorem m3 : same (Stripe.step 20 7 79 law v2) v3 = true := identicalRows _
theorem m4 : same (Stripe.step 20 7 79 law v3) v4 = true := identicalRows _
theorem m5 : same (Stripe.step 20 7 79 law v4) v5 = true := identicalRows _
theorem m6 : same (Stripe.step 20 7 79 law v5) v6 = true := identicalRows _
theorem m7 : same (Stripe.step 20 7 79 law v6) v7 = true := identicalRows _
theorem m8 : same (Stripe.step 20 7 79 law v7) v8 = true := identicalRows _
theorem m9 : same (Stripe.step 20 7 79 law v8) v9 = true := identicalRows _
theorem m10 : same (Stripe.step 20 7 79 law v9) v10 = true := identicalRows _
theorem m11 : same (Stripe.step 20 7 79 law v10) v11 = true := identicalRows _
theorem m12 : same (Stripe.step 20 7 79 law v11) v12 = true := by
  change same (six (Stripe.step 20 7 79 law) (six (Stripe.step 20 7 79 law) v0)) v12 = true
  rw [applyRows_eq, law, Fine2Law_eq]
  decide +kernel
theorem v11_ok : same v11 v11lit = true := by
  change same (five (Stripe.step 20 7 79 law) (six (Stripe.step 20 7 79 law) v0)) v11lit = true
  rw [applyRows_eq, law, Fine2Law_eq]
  decide +kernel
theorem v11_eq : v11 = v11lit := eq_of_beq (show (v11 == v11lit) = true from v11_ok)
end Fine2
namespace Fine1
noncomputable def law : Rows := Packed.Fine1law
noncomputable def base : Rows := Packed.Fine1base
noncomputable def v0 : Rows := cells 20 7 fun a b _ => atH base a b 0
run_cmd checkpointRows 20 7 79 12 (Packed.expand 0 384 8 Packed.Fine1lawinput) (Packed.expand 0 384 8 Packed.Fine1baseinput) true
theorem initOK : same (cells 20 7 fun a b _ => atH base a b 0) v0 = true := identicalRows _
theorem m1 : same (Stripe.step 20 7 79 law v0) v1 = true := identicalRows _
theorem m2 : same (Stripe.step 20 7 79 law v1) v2 = true := identicalRows _
theorem m3 : same (Stripe.step 20 7 79 law v2) v3 = true := identicalRows _
theorem m4 : same (Stripe.step 20 7 79 law v3) v4 = true := identicalRows _
theorem m5 : same (Stripe.step 20 7 79 law v4) v5 = true := identicalRows _
theorem m6 : same (Stripe.step 20 7 79 law v5) v6 = true := identicalRows _
theorem m7 : same (Stripe.step 20 7 79 law v6) v7 = true := identicalRows _
theorem m8 : same (Stripe.step 20 7 79 law v7) v8 = true := identicalRows _
theorem m9 : same (Stripe.step 20 7 79 law v8) v9 = true := identicalRows _
theorem m10 : same (Stripe.step 20 7 79 law v9) v10 = true := identicalRows _
theorem m11 : same (Stripe.step 20 7 79 law v10) v11 = true := identicalRows _
theorem m12 : same (Stripe.step 20 7 79 law v11) v12 = true := by
  change same (six (Stripe.step 20 7 79 law) (six (Stripe.step 20 7 79 law) v0)) v12 = true
  rw [applyRows_eq, law, Fine1Law_eq]
  decide +kernel
end Fine1
namespace Fine0
noncomputable def law : Rows := Packed.Fine0law
noncomputable def base : Rows := Packed.Fine0base
noncomputable def v0 : Rows := cells 20 7 fun a b _ => atH base a b 0
run_cmd checkpointRows 20 7 79 12 (Packed.expand 0 384 8 Packed.Fine0lawinput) (Packed.expand 0 384 8 Packed.Fine0baseinput) true
theorem initOK : same (cells 20 7 fun a b _ => atH base a b 0) v0 = true := identicalRows _
theorem m1 : same (Stripe.step 20 7 79 law v0) v1 = true := identicalRows _
theorem m2 : same (Stripe.step 20 7 79 law v1) v2 = true := identicalRows _
theorem m3 : same (Stripe.step 20 7 79 law v2) v3 = true := identicalRows _
theorem m4 : same (Stripe.step 20 7 79 law v3) v4 = true := identicalRows _
theorem m5 : same (Stripe.step 20 7 79 law v4) v5 = true := identicalRows _
theorem m6 : same (Stripe.step 20 7 79 law v5) v6 = true := identicalRows _
theorem m7 : same (Stripe.step 20 7 79 law v6) v7 = true := identicalRows _
theorem m8 : same (Stripe.step 20 7 79 law v7) v8 = true := identicalRows _
theorem m9 : same (Stripe.step 20 7 79 law v8) v9 = true := identicalRows _
theorem m10 : same (Stripe.step 20 7 79 law v9) v10 = true := identicalRows _
theorem m11 : same (Stripe.step 20 7 79 law v10) v11 = true := identicalRows _
theorem m12 : same (Stripe.step 20 7 79 law v11) v12 = true := by
  change same (six (Stripe.step 20 7 79 law) (six (Stripe.step 20 7 79 law) v0)) v12 = true
  rw [applyRows_eq, law, Fine0Law_eq]
  decide +kernel
theorem v11_ok : same v11 v11lit = true := by
  change same (five (Stripe.step 20 7 79 law) (six (Stripe.step 20 7 79 law) v0)) v11lit = true
  rw [applyRows_eq, law, Fine0Law_eq]
  decide +kernel
theorem v11_eq : v11 = v11lit := eq_of_beq (show (v11 == v11lit) = true from v11_ok)
end Fine0
namespace Fork2
noncomputable def law : Rows := Packed.Fork2law
noncomputable def base : Rows := Packed.Fork2base
noncomputable def v0 : Rows := cells 20 5 fun a b _ => atH base a b 0
run_cmd checkpointRows 20 5 28 11 (Packed.expand 0 384 8 Packed.Fork2lawinput) (Packed.expand 0 384 8 Packed.Fork2baseinput)
theorem initOK : same (cells 20 5 fun a b _ => atH base a b 0) v0 = true := identicalRows _
theorem m1 : same (Stripe.step 20 5 28 law v0) v1 = true := identicalRows _
theorem m2 : same (Stripe.step 20 5 28 law v1) v2 = true := identicalRows _
theorem m3 : same (Stripe.step 20 5 28 law v2) v3 = true := identicalRows _
theorem m4 : same (Stripe.step 20 5 28 law v3) v4 = true := identicalRows _
theorem m5 : same (Stripe.step 20 5 28 law v4) v5 = true := identicalRows _
theorem m6 : same (Stripe.step 20 5 28 law v5) v6 = true := by
  change same (six (Stripe.step 20 5 28 law) v0) v6 = true
  rw [applyRows_eq, law, Fork2Law_eq]
  decide +kernel
theorem m7 : same (Stripe.step 20 5 28 law v6) v7 = true := identicalRows _
theorem m8 : same (Stripe.step 20 5 28 law v7) v8 = true := identicalRows _
theorem m9 : same (Stripe.step 20 5 28 law v8) v9 = true := identicalRows _
theorem m10 : same (Stripe.step 20 5 28 law v9) v10 = true := identicalRows _
theorem m11 : same (Stripe.step 20 5 28 law v10) v11 = true := by
  change same (five (Stripe.step 20 5 28 law) v6) v11 = true
  rw [applyRows_eq, law, Fork2Law_eq]
  decide +kernel
end Fork2
namespace Fork0
noncomputable def law : Rows := Packed.Fork0law
noncomputable def base : Rows := Packed.Fork0base
noncomputable def v0 : Rows := cells 20 5 fun a b _ => atH base a b 0
run_cmd checkpointRows 20 5 28 11 (Packed.expand 0 384 8 Packed.Fork0lawinput) (Packed.expand 0 384 8 Packed.Fork0baseinput)
theorem initOK : same (cells 20 5 fun a b _ => atH base a b 0) v0 = true := identicalRows _
theorem m1 : same (Stripe.step 20 5 28 law v0) v1 = true := identicalRows _
theorem m2 : same (Stripe.step 20 5 28 law v1) v2 = true := identicalRows _
theorem m3 : same (Stripe.step 20 5 28 law v2) v3 = true := identicalRows _
theorem m4 : same (Stripe.step 20 5 28 law v3) v4 = true := identicalRows _
theorem m5 : same (Stripe.step 20 5 28 law v4) v5 = true := identicalRows _
theorem m6 : same (Stripe.step 20 5 28 law v5) v6 = true := by
  change same (six (Stripe.step 20 5 28 law) v0) v6 = true
  rw [applyRows_eq, law, Fork0Law_eq]
  decide +kernel
theorem m7 : same (Stripe.step 20 5 28 law v6) v7 = true := identicalRows _
theorem m8 : same (Stripe.step 20 5 28 law v7) v8 = true := identicalRows _
theorem m9 : same (Stripe.step 20 5 28 law v8) v9 = true := identicalRows _
theorem m10 : same (Stripe.step 20 5 28 law v9) v10 = true := identicalRows _
theorem m11 : same (Stripe.step 20 5 28 law v10) v11 = true := by
  change same (five (Stripe.step 20 5 28 law) v6) v11 = true
  rw [applyRows_eq, law, Fork0Law_eq]
  decide +kernel
end Fork0
namespace Fine2
noncomputable def a0 : Rows := Stripe.Fine2a0
noncomputable def a1 : Rows := Stripe.Fine2a1
noncomputable def a2 : Rows := Stripe.Fine2a2
noncomputable def a3 : Rows := Stripe.Fine2a3
noncomputable def val2 := collapse 20 79 (startFast 20 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 20 79 (startFast 20 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 20 79 (startFast 20 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine2
namespace Fine0
noncomputable def a0 : Rows := Stripe.Fine0a0
noncomputable def a1 : Rows := Stripe.Fine0a1
noncomputable def a2 : Rows := Stripe.Fine0a2
noncomputable def a3 : Rows := Stripe.Fine0a3
noncomputable def val2 := collapse 20 79 (startFast 20 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 20 79 (startFast 20 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 20 79 (startFast 20 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine0
namespace Fine1
noncomputable def a0 : Rows := Stripe.Fine1a0
noncomputable def a1 : Rows := Stripe.Fine1a1
noncomputable def a2 : Rows := Stripe.Fine1a2
noncomputable def a3 : Rows := Stripe.Fine1a3
noncomputable def val2 := collapse 20 79 (startFast 20 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 20 79 (startFast 20 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 20 79 (startFast 20 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine1
namespace Fork2
noncomputable def a0 : Rows := Stripe.Fork2a0
noncomputable def a1 : Rows := Stripe.Fork2a1
noncomputable def a2 : Rows := Stripe.Fork2a2
noncomputable def a3 : Rows := Stripe.Fork2a3
noncomputable def val2 := collapse 20 28 (startFast 20 5 (mask 28) 1 1 30 32 v11 a0 a3 a3)
noncomputable def val1 := collapse 20 28 (startFast 20 5 (mask 28) 2 0 30 32 v11 a0 a3 a3)
noncomputable def val0 := collapse 20 28 (startFast 20 5 (mask 28) 4 0 28 32 v11 a0 a1 a2)
end Fork2
namespace Fork0
noncomputable def a0 : Rows := Stripe.Fork0a0
noncomputable def a1 : Rows := Stripe.Fork0a1
noncomputable def a2 : Rows := Stripe.Fork0a2
noncomputable def a3 : Rows := Stripe.Fork0a3
noncomputable def val2 := collapse 20 28 (startFast 20 5 (mask 28) 1 1 30 32 v11 a0 a3 a3)
noncomputable def val1 := collapse 20 28 (startFast 20 5 (mask 28) 2 0 30 32 v11 a0 a3 a3)
noncomputable def val0 := collapse 20 28 (startFast 20 5 (mask 28) 4 0 28 32 v11 a0 a1 a2)
end Fork0
private theorem routesPoint2 :
    ((verifyFine Fine2.val2 2 r2q20bins && verifyFine Fine2.val1 2 r1q20bins) &&
     verifyFine Fine2.val0 2 r0q20bins) = true := by
  simp only [Fine2.val2, Fine2.val1, Fine2.a3, startRows_eq,
    tableFine2a3_eq, Fine2.val0, Fine2.a1, Fine2.a2,
    tableFine2a1_eq, tableFine2a2_eq]
  decide +kernel
theorem bothpoint2 : (verifyFine Fine2.val2 2 r2q20bins && verifyFine Fine2.val1 2 r1q20bins) = true :=
  (Bool.and_eq_true_iff.mp routesPoint2).1
theorem point22 : verifyFine Fine2.val2 2 r2q20bins = true := (Bool.and_eq_true_iff.mp bothpoint2).1
theorem point12 : verifyFine Fine2.val1 2 r1q20bins = true := (Bool.and_eq_true_iff.mp bothpoint2).2

private theorem routesPoint0 :
    ((verifyFine Fine0.val2 0 r2q20bins && verifyFine Fine0.val1 0 r1q20bins) &&
     verifyFine Fine0.val0 0 r0q20bins) = true := by
  simp only [Fine0.val2, Fine0.val1, Fine0.a3, startRows_eq,
    tableFine0a3_eq, Fine0.val0, Fine0.a1, Fine0.a2,
    tableFine0a1_eq, tableFine0a2_eq]
  decide +kernel
theorem bothpoint0 : (verifyFine Fine0.val2 0 r2q20bins && verifyFine Fine0.val1 0 r1q20bins) = true :=
  (Bool.and_eq_true_iff.mp routesPoint0).1
theorem point20 : verifyFine Fine0.val2 0 r2q20bins = true := (Bool.and_eq_true_iff.mp bothpoint0).1
theorem point10 : verifyFine Fine0.val1 0 r1q20bins = true := (Bool.and_eq_true_iff.mp bothpoint0).2

private theorem routesPoint1 :
    ((verifyFine Fine1.val2 1 r2q20bins && verifyFine Fine1.val1 1 r1q20bins) &&
     verifyFine Fine1.val0 1 r0q20bins) = true := by
  simp only [Fine1.val2, Fine1.val1, Fine1.a3, startRows_eq,
    tableFine1a3_eq, Fine1.val0, Fine1.a1, Fine1.a2,
    tableFine1a1_eq, tableFine1a2_eq]
  decide +kernel
theorem bothpoint1 : (verifyFine Fine1.val2 1 r2q20bins && verifyFine Fine1.val1 1 r1q20bins) = true :=
  (Bool.and_eq_true_iff.mp routesPoint1).1
theorem point21 : verifyFine Fine1.val2 1 r2q20bins = true := (Bool.and_eq_true_iff.mp bothpoint1).1
theorem point11 : verifyFine Fine1.val1 1 r1q20bins = true := (Bool.and_eq_true_iff.mp bothpoint1).2

private theorem routesFork :
    ((verifyFork Fork0.val2 Fork2.val2 [0,1,2,2,3,4,1,5,6,7,0,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] r2q20loss0 && verifyFork Fork0.val1 Fork2.val1 [0,1,2,3,1,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] r1q20loss0) &&
     verifyFork Fork0.val0 Fork2.val0 [0,1,2,3,4,5,6,0,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] r0q20loss0) = true := by
  simp only [Fork0.val2, Fork2.val2, Fork0.val1, Fork2.val1,
    Fork0.a3, Fork2.a3, startRows_eq, tableFork0a3_eq,
    tableFork2a3_eq, Fork0.val0, Fork2.val0, Fork0.a1,
    Fork0.a2, Fork2.a1, Fork2.a2, tableFork0a1_eq,
    tableFork0a2_eq, tableFork2a1_eq, tableFork2a2_eq]
  decide +kernel
theorem bothfork : (verifyFork Fork0.val2 Fork2.val2 [0,1,2,2,3,4,1,5,6,7,0,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] r2q20loss0 && verifyFork Fork0.val1 Fork2.val1 [0,1,2,3,1,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] r1q20loss0) = true :=
  (Bool.and_eq_true_iff.mp routesFork).1
theorem fork2 : verifyFork Fork0.val2 Fork2.val2 [0,1,2,2,3,4,1,5,6,7,0,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] r2q20loss0 = true := (Bool.and_eq_true_iff.mp bothfork).1
theorem fork1 : verifyFork Fork0.val1 Fork2.val1 [0,1,2,3,1,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] r1q20loss0 = true := (Bool.and_eq_true_iff.mp bothfork).2





theorem point02 : verifyFine Fine2.val0 2 r0q20bins = true :=
  (Bool.and_eq_true_iff.mp routesPoint2).2
theorem point00 : verifyFine Fine0.val0 0 r0q20bins = true :=
  (Bool.and_eq_true_iff.mp routesPoint0).2
theorem point01 : verifyFine Fine1.val0 1 r0q20bins = true :=
  (Bool.and_eq_true_iff.mp routesPoint1).2
theorem fork0 : verifyFork Fork0.val0 Fork2.val0 [0,1,2,3,4,5,6,0,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] r0q20loss0 = true :=
  (Bool.and_eq_true_iff.mp routesFork).2
open Flow Clip
namespace R2U64K1
open Pair54.Fold.R2U64K1
noncomputable def direct := finish 20 7 (layer 20 7 env gs tags arms)
end R2U64K1
namespace R2U64K0
open Pair54.Fold.R2U64K0
noncomputable def direct := finish 20 7 (layer 20 7 env gs tags arms)
end R2U64K0
def R2U64part : Rows := [[10,5,2,3,3,4,5,5,6,7,7,8,9,10,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,31,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60],[9,5,4,5,6,6,7,8,8,9,10,11,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60,61,62,62],[4,3,4,4,5,6,7,7,8,9,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60,61,62],[2,2,3,4,4,5,6,7,7,8,9,9,10,11,12,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60,61,61],[1,2,2,3,4,5,5,6,7,7,8,9,9,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,31,31,32,33,34,35,35,36,37,38,39,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60,61],[1,1,2,3,3,4,5,5,6,7,8,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,57,57,58,59,60,61],[0,1,2,3,3,4,5,5,6,7,7,8,9,10,10,11,12,13,13,14,15,15,16,17,18,18,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60]]
noncomputable def R2U64bill := fuse 20 7 R2U64K1.direct R2U64K0.direct Fine2.v12 Fine0.v12 1886981212410770676120777290494134445458460610208220214188103150122812081196074426043063362588829383770734187515381922449885292314962396316280717125716348021824697663488 27459190640522438859927603196325572869077741200573221637577853836742172733590624208490238562645818219909185245565923432148487951998866575250296113164460228608 30 R2U64part
namespace R3U64K1
open Pair54.Fold.R3U64K1
noncomputable def direct := finish 20 5 (lastStep 20 (layer 20 4 env gs tags arms) last coef)
end R3U64K1
namespace R3U64K0
open Pair54.Fold.R3U64K0
noncomputable def direct := finish 20 5 (lastStep 20 (layer 20 4 env gs tags arms) last coef)
end R3U64K0
def R3U64part : Rows := [[62,62,0,1,1,2,3,3,4,5,5,6,7,8,8,9,10,11,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58],[1,2,3,3,4,5,5,6,7,8,8,9,10,10,11,12,13,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,39,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60,61],[1,2,2,3,4,4,5,6,7,7,8,9,9,10,11,12,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60,61],[1,1,2,3,3,4,5,5,6,7,7,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60],[0,1,2,2,3,4,5,5,6,7,7,8,9,10,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60]]
noncomputable def R3U64bill := fuse 20 5 R3U64K1.direct R3U64K0.direct Fine2.v11 Fine0.v11 1136419549384390189345879474349752117751268538883781820737670270750123696175768056857837233881666031456123574057944665093086084168188730742797260916536927896542350586028959740956764348088320000000 254318815017308776418754254284311973075019993011993883462314082259771062164260921507886278705513620285809722461631138341458674961788387439291496020609484973059929605212523724800000 1 R3U64part
namespace R2U32K1
open Pair54.Fold.R2U32K1
noncomputable def direct := finish 20 7 (layer 20 7 env gs tags arms)
end R2U32K1
namespace R2U32K0
open Pair54.Fold.R2U32K0
noncomputable def direct := finish 20 7 (layer 20 7 env gs tags arms)
end R2U32K0
def R2U32part : Rows := [[10,4,2,2,3,4,4,5,6,6,7,8,9,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60],[9,4,4,5,5,6,7,7,8,9,10,10,11,12,12,13,14,15,15,16,17,18,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60,61,62],[4,3,3,4,5,5,6,7,8,8,9,10,10,11,12,13,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,28,28,29,30,31,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60,61,62],[2,2,3,3,4,5,5,6,7,7,8,9,10,10,11,12,13,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60,61],[1,1,2,3,3,4,5,5,6,7,8,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60],[0,1,1,2,3,4,4,5,6,6,7,8,9,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60],[0,0,1,2,3,3,4,5,5,6,7,8,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60]]
noncomputable def R2U32bill := fuse 20 7 R2U32K1.direct R2U32K0.direct Fine2.v12 Fine0.v12 1799565517817278553124215403074392743547878847320766653240302229044735032268595148127616274441556342859968364253408358049283306422197719875603406072346065542053888 26187124863169134960105517574620793217733136368344518315866330944769070371237396439066160738607233257207093473020480568073738052367083144426628220715008 15 R2U32part
namespace R3U32K1
open Pair54.Fold.R3U32K1
noncomputable def direct := finish 20 5 (lastStep 20 (layer 20 4 env gs tags arms) last coef)
end R3U32K1
namespace R3U32K0
open Pair54.Fold.R3U32K0
noncomputable def direct := finish 20 5 (lastStep 20 (layer 20 4 env gs tags arms) last coef)
end R3U32K0
def R3U32part : Rows := [[62,62,0,0,1,2,2,3,4,5,5,6,7,7,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58],[1,2,2,3,4,5,5,6,7,7,8,9,9,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60,61],[1,1,2,3,4,4,5,6,6,7,8,8,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60,61],[0,1,2,2,3,4,4,5,6,7,7,8,9,9,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60],[0,1,2,2,3,4,4,5,6,6,7,8,9,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,24,24,25,26,27,27,28,29,30,31,31,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60]]
noncomputable def R3U32bill := fuse 20 5 R3U32K1.direct R3U32K0.direct Fine2.v11 Fine0.v11 1083774136909856976838950609540702932120579279788762875306768675565837570358055168969952806359926253753779958780235924809537967842282038443372021595513275047819471918133697262722744320000000 242537322060879494112734083446800206255931847583764918768228609332819997944127007968794134812844867978868219815856111852129626237667453231135841389283642743167810063564800000 1 R3U32part
namespace R2U16K1
open Pair54.Fold.R2U16K1
noncomputable def direct := finish 20 7 (layer 20 7 env gs tags arms)
end R2U16K1
namespace R2U16K0
open Pair54.Fold.R2U16K0
noncomputable def direct := finish 20 7 (layer 20 7 env gs tags arms)
end R2U16K0
def R2U16part : Rows := [[10,5,2,3,3,4,4,5,6,7,7,8,9,9,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60],[10,5,5,5,6,7,7,8,9,9,10,11,11,12,13,14,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60,61,62,62],[5,3,4,5,5,6,7,7,8,9,9,10,11,12,12,13,14,15,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60,61,61,62],[2,2,3,4,4,5,6,7,7,8,9,9,10,11,12,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60,61,61],[1,2,2,3,4,4,5,6,7,7,8,9,9,10,11,12,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60,61],[0,1,2,2,3,4,5,5,6,7,7,8,9,10,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,36,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60],[0,1,2,2,3,4,4,5,6,6,7,8,9,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,24,24,25,26,27,27,28,29,30,31,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60]]
noncomputable def R2U16bill := fuse 20 7 R2U16K1.direct R2U16K0.direct Fine2.v12 Fine0.v12 1716199415032652428745475199770348304317358825035826352348615864796385795849414013030639910165363638744324077847870214509280496999929160953143507072778764288 24973988402527937851052777838345330445988785141319769206873255677002973910558124960962448824507935769278615448971252983163583805434306282450321408 7 R2U16part
namespace R3U16K1
open Pair54.Fold.R3U16K1
noncomputable def direct := finish 20 5 (lastStep 20 (layer 20 4 env gs tags arms) last coef)
end R3U16K1
namespace R3U16K0
open Pair54.Fold.R3U16K0
noncomputable def direct := finish 20 5 (lastStep 20 (layer 20 4 env gs tags arms) last coef)
end R3U16K0
def R3U16part : Rows := [[62,63,0,0,1,2,2,3,4,5,5,6,7,7,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58],[1,2,2,3,4,4,5,6,7,7,8,9,9,10,11,12,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60,61],[1,1,2,3,3,4,5,5,6,7,8,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60],[0,1,1,2,3,4,4,5,6,6,7,8,9,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,24,24,25,26,27,27,28,29,30,31,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60],[0,1,1,2,3,3,4,5,5,6,7,8,8,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60]]
noncomputable def R3U16bill := fuse 20 5 R3U16K1.direct R3U16K0.direct Fine2.v11 Fine0.v11 1033567559156281449164343461552336628075198440350306392008560824933850832326941651315644079551626447442798575191722798165834396211893118327495595546258235023326370161184022200320000000 231301614819411748993619998404312330490047309478535574691990479786701200431944854706567892849774234751575679603439437725190759885470822554717866315158503287475404800000 1 R3U16part

private theorem losses2 :
    (equalCells R2U64bill r2q20loss1 &&
     equalCells R2U32bill r1q20loss1 &&
     equalCells R2U16bill r0q20loss1) = true := by
  simp only [R2U64bill, R2U32bill, R2U16bill, fuse_eq,
    R2U64K0.direct, R2U64K1.direct, R2U32K0.direct, R2U32K1.direct, R2U16K0.direct, R2U16K1.direct,
    layerR2U64K0, layerR2U64K1, layerR2U32K0,
    layerR2U32K1, layerR2U16K0, layerR2U16K1]
  decide +kernel
theorem R2U64loss : equalCells R2U64bill r2q20loss1 = true := by
  have h := losses2
  simp only [Bool.and_eq_true] at h
  exact h.1.1
theorem R2U32loss : equalCells R2U32bill r1q20loss1 = true := by
  have h := losses2
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem R2U16loss : equalCells R2U16bill r0q20loss1 = true := by
  have h := losses2
  simp only [Bool.and_eq_true] at h
  exact h.2

private theorem losses3 :
    (equalCells R3U64bill r2q20loss2 &&
     equalCells R3U32bill r1q20loss2 &&
     equalCells R3U16bill r0q20loss2) = true := by
  simp only [R3U64bill, R3U32bill, R3U16bill, Fine2.v11_eq, Fine0.v11_eq, fuse_eq,
    R3U64K0.direct, R3U64K1.direct, R3U32K0.direct, R3U32K1.direct, R3U16K0.direct, R3U16K1.direct,
    layerR3U64K0, layerR3U64K1, layerR3U32K0,
    layerR3U32K1, layerR3U16K0, layerR3U16K1, finalRows_eq]
  decide +kernel
theorem R3U64loss : equalCells R3U64bill r2q20loss2 = true := by
  have h := losses3
  simp only [Bool.and_eq_true] at h
  exact h.1.1
theorem R3U32loss : equalCells R3U32bill r1q20loss2 = true := by
  have h := losses3
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem R3U16loss : equalCells R3U16bill r0q20loss2 = true := by
  have h := losses3
  simp only [Bool.and_eq_true] at h
  exact h.2
end Pair54.Stripe.Q20
