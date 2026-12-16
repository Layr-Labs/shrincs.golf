-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.R8Fast8
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Stripe.Q4
open Flow Fold Clip Header
namespace Fine2
noncomputable def law : Rows := Packed.Fine2law
noncomputable def base : Rows := Packed.Fine2base
run_cmd stages 4 7 79 12 (Packed.expand 0 384 8 Packed.Fine2lawinput) (Packed.expand 0 384 8 Packed.Fine2baseinput)
theorem initOK : same (cells 4 7 fun a b _ => atH base a b 0) v0 = true := by decide +kernel
theorem m1 : same (Stripe.step 4 7 79 law v0) v1 = true := by
  rw [Column.applyRows_eq, law, Column.Fine2Law_eq]
  decide +kernel
theorem m2 : same (Stripe.step 4 7 79 law v1) v2 = true := by
  rw [Column.applyRows_eq, law, Column.Fine2Law_eq]
  decide +kernel
theorem m3 : same (Stripe.step 4 7 79 law v2) v3 = true := by
  rw [Column.applyRows_eq, law, Column.Fine2Law_eq]
  decide +kernel
theorem m4 : same (Stripe.step 4 7 79 law v3) v4 = true := by
  rw [Column.applyRows_eq, law, Column.Fine2Law_eq]
  decide +kernel
theorem m5 : same (Stripe.step 4 7 79 law v4) v5 = true := by
  rw [Column.applyRows_eq, law, Column.Fine2Law_eq]
  decide +kernel
theorem m6 : same (Stripe.step 4 7 79 law v5) v6 = true := by
  rw [Column.applyRows_eq, law, Column.Fine2Law_eq]
  decide +kernel
theorem m7 : same (Stripe.step 4 7 79 law v6) v7 = true := by
  rw [Column.applyRows_eq, law, Column.Fine2Law_eq]
  decide +kernel
theorem m8 : same (Stripe.step 4 7 79 law v7) v8 = true := by
  rw [Column.applyRows_eq, law, Column.Fine2Law_eq]
  decide +kernel
theorem m9 : same (Stripe.step 4 7 79 law v8) v9 = true := by
  rw [Column.applyRows_eq, law, Column.Fine2Law_eq]
  decide +kernel
theorem m10 : same (Stripe.step 4 7 79 law v9) v10 = true := by
  rw [Column.applyRows_eq, law, Column.Fine2Law_eq]
  decide +kernel
theorem m11 : same (Stripe.step 4 7 79 law v10) v11 = true := by
  rw [Column.applyRows_eq, law, Column.Fine2Law_eq]
  decide +kernel
theorem m12 : same (Stripe.step 4 7 79 law v11) v12 = true := by
  rw [Column.applyRows_eq, law, Column.Fine2Law_eq]
  decide +kernel
end Fine2
namespace Fine1
noncomputable def law : Rows := Packed.Fine1law
noncomputable def base : Rows := Packed.Fine1base
run_cmd stages 4 7 79 12 (Packed.expand 0 384 8 Packed.Fine1lawinput) (Packed.expand 0 384 8 Packed.Fine1baseinput)
theorem initOK : same (cells 4 7 fun a b _ => atH base a b 0) v0 = true := by decide +kernel
theorem m1 : same (Stripe.step 4 7 79 law v0) v1 = true := by
  rw [Column.applyRows_eq, law, Column.Fine1Law_eq]
  decide +kernel
theorem m2 : same (Stripe.step 4 7 79 law v1) v2 = true := by
  rw [Column.applyRows_eq, law, Column.Fine1Law_eq]
  decide +kernel
theorem m3 : same (Stripe.step 4 7 79 law v2) v3 = true := by
  rw [Column.applyRows_eq, law, Column.Fine1Law_eq]
  decide +kernel
theorem m4 : same (Stripe.step 4 7 79 law v3) v4 = true := by
  rw [Column.applyRows_eq, law, Column.Fine1Law_eq]
  decide +kernel
theorem m5 : same (Stripe.step 4 7 79 law v4) v5 = true := by
  rw [Column.applyRows_eq, law, Column.Fine1Law_eq]
  decide +kernel
theorem m6 : same (Stripe.step 4 7 79 law v5) v6 = true := by
  rw [Column.applyRows_eq, law, Column.Fine1Law_eq]
  decide +kernel
theorem m7 : same (Stripe.step 4 7 79 law v6) v7 = true := by
  rw [Column.applyRows_eq, law, Column.Fine1Law_eq]
  decide +kernel
theorem m8 : same (Stripe.step 4 7 79 law v7) v8 = true := by
  rw [Column.applyRows_eq, law, Column.Fine1Law_eq]
  decide +kernel
theorem m9 : same (Stripe.step 4 7 79 law v8) v9 = true := by
  rw [Column.applyRows_eq, law, Column.Fine1Law_eq]
  decide +kernel
theorem m10 : same (Stripe.step 4 7 79 law v9) v10 = true := by
  rw [Column.applyRows_eq, law, Column.Fine1Law_eq]
  decide +kernel
theorem m11 : same (Stripe.step 4 7 79 law v10) v11 = true := by
  rw [Column.applyRows_eq, law, Column.Fine1Law_eq]
  decide +kernel
theorem m12 : same (Stripe.step 4 7 79 law v11) v12 = true := by
  rw [Column.applyRows_eq, law, Column.Fine1Law_eq]
  decide +kernel
end Fine1
namespace Fine0
noncomputable def law : Rows := Packed.Fine0law
noncomputable def base : Rows := Packed.Fine0base
run_cmd stages 4 7 79 12 (Packed.expand 0 384 8 Packed.Fine0lawinput) (Packed.expand 0 384 8 Packed.Fine0baseinput)
theorem initOK : same (cells 4 7 fun a b _ => atH base a b 0) v0 = true := by decide +kernel
theorem m1 : same (Stripe.step 4 7 79 law v0) v1 = true := by
  rw [Column.applyRows_eq, law, Column.Fine0Law_eq]
  decide +kernel
theorem m2 : same (Stripe.step 4 7 79 law v1) v2 = true := by
  rw [Column.applyRows_eq, law, Column.Fine0Law_eq]
  decide +kernel
theorem m3 : same (Stripe.step 4 7 79 law v2) v3 = true := by
  rw [Column.applyRows_eq, law, Column.Fine0Law_eq]
  decide +kernel
theorem m4 : same (Stripe.step 4 7 79 law v3) v4 = true := by
  rw [Column.applyRows_eq, law, Column.Fine0Law_eq]
  decide +kernel
theorem m5 : same (Stripe.step 4 7 79 law v4) v5 = true := by
  rw [Column.applyRows_eq, law, Column.Fine0Law_eq]
  decide +kernel
theorem m6 : same (Stripe.step 4 7 79 law v5) v6 = true := by
  rw [Column.applyRows_eq, law, Column.Fine0Law_eq]
  decide +kernel
theorem m7 : same (Stripe.step 4 7 79 law v6) v7 = true := by
  rw [Column.applyRows_eq, law, Column.Fine0Law_eq]
  decide +kernel
theorem m8 : same (Stripe.step 4 7 79 law v7) v8 = true := by
  rw [Column.applyRows_eq, law, Column.Fine0Law_eq]
  decide +kernel
theorem m9 : same (Stripe.step 4 7 79 law v8) v9 = true := by
  rw [Column.applyRows_eq, law, Column.Fine0Law_eq]
  decide +kernel
theorem m10 : same (Stripe.step 4 7 79 law v9) v10 = true := by
  rw [Column.applyRows_eq, law, Column.Fine0Law_eq]
  decide +kernel
theorem m11 : same (Stripe.step 4 7 79 law v10) v11 = true := by
  rw [Column.applyRows_eq, law, Column.Fine0Law_eq]
  decide +kernel
theorem m12 : same (Stripe.step 4 7 79 law v11) v12 = true := by
  rw [Column.applyRows_eq, law, Column.Fine0Law_eq]
  decide +kernel
end Fine0
namespace Fork2
noncomputable def law : Rows := Packed.Fork2law
noncomputable def base : Rows := Packed.Fork2base
run_cmd stages 4 5 28 11 (Packed.expand 0 384 8 Packed.Fork2lawinput) (Packed.expand 0 384 8 Packed.Fork2baseinput)
theorem initOK : same (cells 4 5 fun a b _ => atH base a b 0) v0 = true := by decide +kernel
theorem m1 : same (Stripe.step 4 5 28 law v0) v1 = true := by
  rw [Column.applyRows_eq, law, Column.Fork2Law_eq]
  decide +kernel
theorem m2 : same (Stripe.step 4 5 28 law v1) v2 = true := by
  rw [Column.applyRows_eq, law, Column.Fork2Law_eq]
  decide +kernel
theorem m3 : same (Stripe.step 4 5 28 law v2) v3 = true := by
  rw [Column.applyRows_eq, law, Column.Fork2Law_eq]
  decide +kernel
theorem m4 : same (Stripe.step 4 5 28 law v3) v4 = true := by
  rw [Column.applyRows_eq, law, Column.Fork2Law_eq]
  decide +kernel
theorem m5 : same (Stripe.step 4 5 28 law v4) v5 = true := by
  rw [Column.applyRows_eq, law, Column.Fork2Law_eq]
  decide +kernel
theorem m6 : same (Stripe.step 4 5 28 law v5) v6 = true := by
  rw [Column.applyRows_eq, law, Column.Fork2Law_eq]
  decide +kernel
theorem m7 : same (Stripe.step 4 5 28 law v6) v7 = true := by
  rw [Column.applyRows_eq, law, Column.Fork2Law_eq]
  decide +kernel
theorem m8 : same (Stripe.step 4 5 28 law v7) v8 = true := by
  rw [Column.applyRows_eq, law, Column.Fork2Law_eq]
  decide +kernel
theorem m9 : same (Stripe.step 4 5 28 law v8) v9 = true := by
  rw [Column.applyRows_eq, law, Column.Fork2Law_eq]
  decide +kernel
theorem m10 : same (Stripe.step 4 5 28 law v9) v10 = true := by
  rw [Column.applyRows_eq, law, Column.Fork2Law_eq]
  decide +kernel
theorem m11 : same (Stripe.step 4 5 28 law v10) v11 = true := by
  rw [Column.applyRows_eq, law, Column.Fork2Law_eq]
  decide +kernel
end Fork2
namespace Fork0
noncomputable def law : Rows := Packed.Fork0law
noncomputable def base : Rows := Packed.Fork0base
run_cmd stages 4 5 28 11 (Packed.expand 0 384 8 Packed.Fork0lawinput) (Packed.expand 0 384 8 Packed.Fork0baseinput)
theorem initOK : same (cells 4 5 fun a b _ => atH base a b 0) v0 = true := by decide +kernel
theorem m1 : same (Stripe.step 4 5 28 law v0) v1 = true := by
  rw [Column.applyRows_eq, law, Column.Fork0Law_eq]
  decide +kernel
theorem m2 : same (Stripe.step 4 5 28 law v1) v2 = true := by
  rw [Column.applyRows_eq, law, Column.Fork0Law_eq]
  decide +kernel
theorem m3 : same (Stripe.step 4 5 28 law v2) v3 = true := by
  rw [Column.applyRows_eq, law, Column.Fork0Law_eq]
  decide +kernel
theorem m4 : same (Stripe.step 4 5 28 law v3) v4 = true := by
  rw [Column.applyRows_eq, law, Column.Fork0Law_eq]
  decide +kernel
theorem m5 : same (Stripe.step 4 5 28 law v4) v5 = true := by
  rw [Column.applyRows_eq, law, Column.Fork0Law_eq]
  decide +kernel
theorem m6 : same (Stripe.step 4 5 28 law v5) v6 = true := by
  rw [Column.applyRows_eq, law, Column.Fork0Law_eq]
  decide +kernel
theorem m7 : same (Stripe.step 4 5 28 law v6) v7 = true := by
  rw [Column.applyRows_eq, law, Column.Fork0Law_eq]
  decide +kernel
theorem m8 : same (Stripe.step 4 5 28 law v7) v8 = true := by
  rw [Column.applyRows_eq, law, Column.Fork0Law_eq]
  decide +kernel
theorem m9 : same (Stripe.step 4 5 28 law v8) v9 = true := by
  rw [Column.applyRows_eq, law, Column.Fork0Law_eq]
  decide +kernel
theorem m10 : same (Stripe.step 4 5 28 law v9) v10 = true := by
  rw [Column.applyRows_eq, law, Column.Fork0Law_eq]
  decide +kernel
theorem m11 : same (Stripe.step 4 5 28 law v10) v11 = true := by
  rw [Column.applyRows_eq, law, Column.Fork0Law_eq]
  decide +kernel
end Fork0
namespace Fine2
noncomputable def a0 : Rows := Stripe.Fine2a0
noncomputable def a1 : Rows := Stripe.Fine2a1
noncomputable def a2 : Rows := Stripe.Fine2a2
noncomputable def a3 : Rows := Stripe.Fine2a3
noncomputable def val2 := collapse 4 79 (startFast 4 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 4 79 (startFast 4 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 4 79 (startFast 4 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine2
namespace Fine0
noncomputable def a0 : Rows := Stripe.Fine0a0
noncomputable def a1 : Rows := Stripe.Fine0a1
noncomputable def a2 : Rows := Stripe.Fine0a2
noncomputable def a3 : Rows := Stripe.Fine0a3
noncomputable def val2 := collapse 4 79 (startFast 4 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 4 79 (startFast 4 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 4 79 (startFast 4 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine0
namespace Fine1
noncomputable def a0 : Rows := Stripe.Fine1a0
noncomputable def a1 : Rows := Stripe.Fine1a1
noncomputable def a2 : Rows := Stripe.Fine1a2
noncomputable def a3 : Rows := Stripe.Fine1a3
noncomputable def val2 := collapse 4 79 (startFast 4 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 4 79 (startFast 4 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 4 79 (startFast 4 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine1
namespace Fork2
noncomputable def a0 : Rows := Stripe.Fork2a0
noncomputable def a1 : Rows := Stripe.Fork2a1
noncomputable def a2 : Rows := Stripe.Fork2a2
noncomputable def a3 : Rows := Stripe.Fork2a3
noncomputable def val2 := collapse 4 28 (startFast 4 5 (mask 28) 1 1 30 32 v11 a0 a3 a3)
noncomputable def val1 := collapse 4 28 (startFast 4 5 (mask 28) 2 0 30 32 v11 a0 a3 a3)
noncomputable def val0 := collapse 4 28 (startFast 4 5 (mask 28) 4 0 28 32 v11 a0 a1 a2)
end Fork2
namespace Fork0
noncomputable def a0 : Rows := Stripe.Fork0a0
noncomputable def a1 : Rows := Stripe.Fork0a1
noncomputable def a2 : Rows := Stripe.Fork0a2
noncomputable def a3 : Rows := Stripe.Fork0a3
noncomputable def val2 := collapse 4 28 (startFast 4 5 (mask 28) 1 1 30 32 v11 a0 a3 a3)
noncomputable def val1 := collapse 4 28 (startFast 4 5 (mask 28) 2 0 30 32 v11 a0 a3 a3)
noncomputable def val0 := collapse 4 28 (startFast 4 5 (mask 28) 4 0 28 32 v11 a0 a1 a2)
end Fork0
private theorem routesPoint2 :
    ((verifyFine Fine2.val2 2 r2q4bins && verifyFine Fine2.val1 2 r1q4bins) &&
     verifyFine Fine2.val0 2 r0q4bins) = true := by
  simp only [Fine2.val2, Fine2.val1, Column.startFast_eq, Fine2.val0]
  decide +kernel
theorem bothpoint2 : (verifyFine Fine2.val2 2 r2q4bins && verifyFine Fine2.val1 2 r1q4bins) = true :=
  (Bool.and_eq_true_iff.mp routesPoint2).1
theorem point22 : verifyFine Fine2.val2 2 r2q4bins = true := (Bool.and_eq_true_iff.mp bothpoint2).1
theorem point12 : verifyFine Fine2.val1 2 r1q4bins = true := (Bool.and_eq_true_iff.mp bothpoint2).2

private theorem routesPoint0 :
    ((verifyFine Fine0.val2 0 r2q4bins && verifyFine Fine0.val1 0 r1q4bins) &&
     verifyFine Fine0.val0 0 r0q4bins) = true := by
  simp only [Fine0.val2, Fine0.val1, Column.startFast_eq, Fine0.val0]
  decide +kernel
theorem bothpoint0 : (verifyFine Fine0.val2 0 r2q4bins && verifyFine Fine0.val1 0 r1q4bins) = true :=
  (Bool.and_eq_true_iff.mp routesPoint0).1
theorem point20 : verifyFine Fine0.val2 0 r2q4bins = true := (Bool.and_eq_true_iff.mp bothpoint0).1
theorem point10 : verifyFine Fine0.val1 0 r1q4bins = true := (Bool.and_eq_true_iff.mp bothpoint0).2

private theorem routesPoint1 :
    ((verifyFine Fine1.val2 1 r2q4bins && verifyFine Fine1.val1 1 r1q4bins) &&
     verifyFine Fine1.val0 1 r0q4bins) = true := by
  simp only [Fine1.val2, Fine1.val1, Column.startFast_eq, Fine1.val0]
  decide +kernel
theorem bothpoint1 : (verifyFine Fine1.val2 1 r2q4bins && verifyFine Fine1.val1 1 r1q4bins) = true :=
  (Bool.and_eq_true_iff.mp routesPoint1).1
theorem point21 : verifyFine Fine1.val2 1 r2q4bins = true := (Bool.and_eq_true_iff.mp bothpoint1).1
theorem point11 : verifyFine Fine1.val1 1 r1q4bins = true := (Bool.and_eq_true_iff.mp bothpoint1).2

private theorem routesFork :
    ((verifyFork Fork0.val2 Fork2.val2 [0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] r2q4loss0 && verifyFork Fork0.val1 Fork2.val1 [0,0,0,0,0,0,0,0,0,1,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] r1q4loss0) &&
     verifyFork Fork0.val0 Fork2.val0 [0,0,0,0,0,0,0,0,1,2,3,4,5,0,6,7,8,9,10,11,12,13,14,15,16,17,18,19] r0q4loss0) = true := by
  simp only [Fork0.val2, Fork2.val2, Fork0.val1, Fork2.val1,
    Column.startFast_eq, Fork0.val0, Fork2.val0]
  decide +kernel
theorem bothfork : (verifyFork Fork0.val2 Fork2.val2 [0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] r2q4loss0 && verifyFork Fork0.val1 Fork2.val1 [0,0,0,0,0,0,0,0,0,1,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] r1q4loss0) = true :=
  (Bool.and_eq_true_iff.mp routesFork).1
theorem fork2 : verifyFork Fork0.val2 Fork2.val2 [0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] r2q4loss0 = true := (Bool.and_eq_true_iff.mp bothfork).1
theorem fork1 : verifyFork Fork0.val1 Fork2.val1 [0,0,0,0,0,0,0,0,0,1,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] r1q4loss0 = true := (Bool.and_eq_true_iff.mp bothfork).2





theorem point02 : verifyFine Fine2.val0 2 r0q4bins = true :=
  (Bool.and_eq_true_iff.mp routesPoint2).2
theorem point00 : verifyFine Fine0.val0 0 r0q4bins = true :=
  (Bool.and_eq_true_iff.mp routesPoint0).2
theorem point01 : verifyFine Fine1.val0 1 r0q4bins = true :=
  (Bool.and_eq_true_iff.mp routesPoint1).2
theorem fork0 : verifyFork Fork0.val0 Fork2.val0 [0,0,0,0,0,0,0,0,1,2,3,4,5,0,6,7,8,9,10,11,12,13,14,15,16,17,18,19] r0q4loss0 = true :=
  (Bool.and_eq_true_iff.mp routesFork).2
open Flow Clip
namespace R2U64K1
open Pair54.Fold.R2U64K1
noncomputable def direct := finish 4 7 (layer 4 7 env gs tags arms)
end R2U64K1
namespace R2U64K0
open Pair54.Fold.R2U64K0
noncomputable def direct := finish 4 7 (layer 4 7 env gs tags arms)
end R2U64K0
def R2U64part : Rows := [[0,0,0,0,0,0,0,0,0,1,18,15,12,4,4,4,11,12,13,13,3,14,14,15,16,17,17,2,18,19,19,20,21,22,22,1,23,24,24,25,26,27,27,28,0,29,30,30,31,32,33,33,34,35,36,36,37,38,39,39,40,41,42,43,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54],[0,32,26,28,24,1,22,18,16,3,12,12,13,13,3,14,14,15,16,16,17,2,2,18,19,20,20,21,22,22,1,23,24,24,25,26,27,27,28,0,29,29,30,31,32,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,46,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59],[0,29,23,19,15,13,10,8,8,9,9,10,4,11,11,12,13,13,3,14,15,15,16,17,2,2,18,19,20,20,21,22,1,1,23,24,25,25,26,27,28,28,0,29,30,31,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57],[0,1,2,3,4,5,6,6,7,5,5,8,9,9,10,4,11,11,12,13,3,3,14,15,16,16,17,2,18,18,19,20,21,21,22,1,23,23,24,25,26,26,27,28,0,0,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
noncomputable def R2U64bill := fuse 4 7 R2U64K1.direct R2U64K0.direct Fine2.v12 Fine0.v12 69992023193056381579920071267763883691301421788582797965624659405118495974380029543152421664737722368 1018517988167243043134222844204689080525734196832968125318070224677190649881668353091698688 30 R2U64part
namespace R3U64K1
open Pair54.Fold.R3U64K1
noncomputable def direct := finish 4 5 (lastStep 4 (layer 4 4 env gs tags arms) last coef)
end R3U64K1
namespace R3U64K0
open Pair54.Fold.R3U64K0
noncomputable def direct := finish 4 5 (lastStep 4 (layer 4 4 env gs tags arms) last coef)
end R3U64K0
def R3U64part : Rows := [[0,0,0,0,0,0,0,20,0,1,6,7,7,8,9,9,1,10,10,11,12,12,13,14,0,0,15,16,17,17,18,19,20,20,21,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,55],[24,18,20,15,15,12,1,9,1,1,10,10,11,12,12,13,14,14,0,15,16,16,17,18,18,19,20,21,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,56,56,57,58,59,60,60],[21,15,10,6,2,5,6,6,7,8,8,9,1,1,10,11,11,12,13,14,14,0,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59],[0,1,2,3,3,4,4,2,5,5,6,7,7,8,9,1,1,10,11,12,12,13,14,0,0,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
noncomputable def R3U64bill := fuse 4 5 R3U64K1.direct R3U64K0.direct Fine2.v11 Fine0.v11 149754497952088453364604428975115336867397148512964605176375888331862430313458435635084678129111426578513920000000 33513491107503706067599207259336161173377099344404052020346320543754014773395132429525372108800000 1 R3U64part
namespace R2U32K1
open Pair54.Fold.R2U32K1
noncomputable def direct := finish 4 7 (layer 4 7 env gs tags arms)
end R2U32K1
namespace R2U32K0
open Pair54.Fold.R2U32K0
noncomputable def direct := finish 4 7 (layer 4 7 env gs tags arms)
end R2U32K0
def R2U32part : Rows := [[0,0,0,0,0,0,0,0,29,23,19,16,13,11,10,11,12,12,13,3,14,14,15,16,17,17,2,18,19,19,20,21,22,22,1,23,24,24,25,26,27,27,28,0,29,29,30,31,32,32,33,34,35,35,36,37,38,38,39,40,41,42,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55],[0,32,27,0,25,23,22,18,16,3,12,12,13,3,3,14,15,15,16,17,17,2,18,18,19,20,21,21,22,1,23,23,24,25,25,26,27,28,28,0,29,30,30,31,32,33,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59],[0,29,23,19,15,13,4,8,8,9,9,4,10,11,11,12,13,13,3,14,15,15,16,17,2,2,18,19,20,20,21,22,1,1,23,24,25,25,26,27,28,28,0,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,41,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57],[0,1,2,3,4,5,6,6,5,5,7,8,8,9,4,4,10,11,12,12,13,3,14,14,15,16,17,17,2,18,19,19,20,21,22,22,1,23,24,24,25,26,27,27,28,0,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
noncomputable def R2U32bill := fuse 4 7 R2U32K1.direct R2U32K0.direct Fine2.v12 Fine0.v12 4374501449566023848745004454235242730706338861786424872851541212819905998398751846447026354046107648 63657374260452690195888927762793067532858387302060507832379389042324415617604272068231168 15 R2U32part
namespace R3U32K1
open Pair54.Fold.R3U32K1
noncomputable def direct := finish 4 5 (lastStep 4 (layer 4 4 env gs tags arms) last coef)
end R3U32K1
namespace R3U32K0
open Pair54.Fold.R3U32K0
noncomputable def direct := finish 4 5 (lastStep 4 (layer 4 4 env gs tags arms) last coef)
end R3U32K0
def R3U32part : Rows := [[0,0,0,0,0,0,0,21,0,1,7,8,8,9,10,10,1,11,11,12,13,14,14,15,0,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,52,53,54,55,56,56],[25,19,21,16,16,13,1,10,1,1,11,11,12,13,13,14,15,15,0,16,16,17,18,19,19,20,21,21,22,23,24,24,25,26,27,27,28,29,29,30,31,32,33,33,34,35,36,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60,61],[22,16,11,7,2,6,6,7,8,8,9,10,10,1,11,11,12,13,14,14,15,0,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59],[0,1,2,3,3,4,5,5,2,6,6,7,8,9,9,10,1,1,11,12,13,13,14,15,0,0,16,17,18,18,19,20,21,21,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
noncomputable def R3U32bill := fuse 4 5 R3U32K1.direct R3U32K0.direct Fine2.v11 Fine0.v11 9359656122005528335287776810944708554212321782060287823523493020741401894591152227192792383069464161157120000000 2094593194218981629224950453708510073336068709025253251271645033984625923337195776845335756800000 1 R3U32part
namespace R2U16K1
open Pair54.Fold.R2U16K1
noncomputable def direct := finish 4 7 (layer 4 7 env gs tags arms)
end R2U16K1
namespace R2U16K0
open Pair54.Fold.R2U16K0
noncomputable def direct := finish 4 7 (layer 4 7 env gs tags arms)
end R2U16K0
def R2U16part : Rows := [[0,0,0,0,0,0,0,0,29,23,19,16,13,11,11,11,12,13,13,3,14,14,15,16,17,17,2,18,19,19,20,21,22,22,1,23,24,24,25,26,27,27,28,0,29,29,30,31,32,32,33,34,35,35,36,37,38,38,39,40,41,42,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55],[0,34,0,30,26,24,1,20,17,14,3,3,3,14,14,15,16,16,17,2,2,18,19,19,20,21,21,22,1,23,23,24,25,25,26,27,28,28,0,29,30,30,31,32,33,33,34,35,36,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59],[0,30,24,20,16,13,10,9,9,4,4,10,11,11,12,13,13,3,14,15,15,16,17,2,2,18,19,20,20,21,22,1,1,23,24,25,25,26,27,28,28,0,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,41,42,43,44,45,45,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58],[0,1,2,3,4,5,6,6,7,5,5,8,9,9,4,10,10,11,12,13,13,3,14,15,15,16,17,2,2,18,19,20,20,21,22,1,1,23,24,25,25,26,27,28,0,0,29,30,31,31,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,52,52,53,54,55],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
noncomputable def R2U16bill := fuse 4 7 R2U16K1.direct R2U16K0.direct Fine2.v12 Fine0.v12 273406340597876490546562778389702670669146178861651554553221325801244124899921990402939147127881728 3978585891278293137243057985174566720803649206378781739523711815145275976100267004264448 7 R2U16part
namespace R3U16K1
open Pair54.Fold.R3U16K1
noncomputable def direct := finish 4 5 (lastStep 4 (layer 4 4 env gs tags arms) last coef)
end R3U16K1
namespace R3U16K0
open Pair54.Fold.R3U16K0
noncomputable def direct := finish 4 5 (lastStep 4 (layer 4 4 env gs tags arms) last coef)
end R3U16K0
def R3U16part : Rows := [[0,0,0,0,0,0,0,21,15,10,8,8,9,9,1,10,10,11,12,13,13,14,0,0,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,27,27,28,29,30,30,31,32,33,33,34,35,36,36,37,38,39,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,53,54,55,56,57],[26,20,21,16,16,13,10,1,10,10,11,12,12,13,13,14,0,0,15,16,16,17,18,19,19,20,21,21,22,23,24,24,25,26,27,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,56,56,57,58,59,60,60,61],[22,16,11,7,5,5,6,7,7,8,9,9,1,10,10,11,12,13,13,14,0,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,31,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59],[0,1,2,3,3,4,4,2,5,5,6,7,7,8,9,9,1,10,11,11,12,13,14,14,0,15,16,16,17,18,19,19,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,54,54,55,56,57],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
noncomputable def R3U16bill := fuse 4 5 R3U16K1.direct R3U16K0.direct Fine2.v11 Fine0.v11 584978507625345520955486050684044284638270111378767988970218313796337618411947014199549523941841510072320000000 130912074638686351826559403356781879583504294314078328204477814624039120208574736052833484800000 1 R3U16part

-- Keep the expanded suffix rows common to all three routes at each depth.
private theorem losses2 :
    (equalCells R2U64bill r2q4loss1 &&
     equalCells R2U32bill r1q4loss1 &&
     equalCells R2U16bill r0q4loss1) = true := by
  simp only [R2U64bill, R2U32bill, R2U16bill, Column.fuse_eq, Column.fuseK, Column.productK, Header.get,
    Column.fetch_eq, Column.stored, Column.fold_indices,
    R2U64K0.direct, R2U64K1.direct, R2U32K0.direct, R2U32K1.direct, R2U16K0.direct, R2U16K1.direct,
    Column.layerR2U64K0, Column.layerR2U64K1, Column.layerR2U32K0,
    Column.layerR2U32K1, Column.layerR2U16K0, Column.layerR2U16K1]
  decide +kernel
theorem R2U64loss : equalCells R2U64bill r2q4loss1 = true := by
  have h := losses2
  simp only [Bool.and_eq_true] at h
  exact h.1.1
theorem R2U32loss : equalCells R2U32bill r1q4loss1 = true := by
  have h := losses2
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem R2U16loss : equalCells R2U16bill r0q4loss1 = true := by
  have h := losses2
  simp only [Bool.and_eq_true] at h
  exact h.2

private theorem losses3 :
    (equalCells R3U64bill r2q4loss2 &&
     equalCells R3U32bill r1q4loss2 &&
     equalCells R3U16bill r0q4loss2) = true := by
  simp only [R3U64bill, R3U32bill, R3U16bill, Column.fuse_eq, Column.fuseK, Column.productK, Header.get,
    Column.fetch_eq, Column.stored, Column.fold_indices,
    R3U64K0.direct, R3U64K1.direct, R3U32K0.direct, R3U32K1.direct, R3U16K0.direct, R3U16K1.direct,
    Column.layerR3U64K0, Column.layerR3U64K1, Column.layerR3U32K0,
    Column.layerR3U32K1, Column.layerR3U16K0, Column.layerR3U16K1, Column.finalRows_eq]
  decide +kernel
theorem R3U64loss : equalCells R3U64bill r2q4loss2 = true := by
  have h := losses3
  simp only [Bool.and_eq_true] at h
  exact h.1.1
theorem R3U32loss : equalCells R3U32bill r1q4loss2 = true := by
  have h := losses3
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem R3U16loss : equalCells R3U16bill r0q4loss2 = true := by
  have h := losses3
  simp only [Bool.and_eq_true] at h
  exact h.2
end Pair54.Stripe.Q4
