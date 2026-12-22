-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Modified 2026-12-20 (Yukon, M1: Stripe checkpoint v11 dropped; v6→v12 checked in one six-step kernel evaluation; proof-only; ours)
-- Modified 2026-12-20 (Yukon, M4: Stripe Fine checkpoint tables of Q8..Q20 emitted in the packed row form; step-6 checkpoint literal dropped, v0→v12 checked in one twelve-step kernel evaluation; proof-only; ours)
import ShrincsGolfCandidate.S54W.R8Fast28
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Stripe.Q26
open Flow Fold Clip Header Column
namespace Fine2
noncomputable def law : Rows := Packed.Fine2law
noncomputable def base : Rows := Packed.Fine2base
noncomputable def v0 : Rows := cells 26 7 fun a b _ => atH base a b 0
run_cmd Column.proposeRows 26 7 79 12 (Packed.expand 0 384 8 Packed.Fine2lawinput) (Packed.expand 0 384 8 Packed.Fine2baseinput)
theorem initOK : same (cells 26 7 fun a b _ => atH base a b 0) v0 = true := identicalRows _
theorem m1 : same (Stripe.step 26 7 79 law v0) v1 = true := identicalRows _
theorem m2 : same (Stripe.step 26 7 79 law v1) v2 = true := identicalRows _
theorem m3 : same (Stripe.step 26 7 79 law v2) v3 = true := identicalRows _
theorem m4 : same (Stripe.step 26 7 79 law v3) v4 = true := identicalRows _
theorem m5 : same (Stripe.step 26 7 79 law v4) v5 = true := identicalRows _
theorem m6 : same (Stripe.step 26 7 79 law v5) v6 = true := identicalRows _
theorem m7 : same (Stripe.step 26 7 79 law v6) v7 = true := identicalRows _
theorem m8 : same (Stripe.step 26 7 79 law v7) v8 = true := identicalRows _
theorem m9 : same (Stripe.step 26 7 79 law v8) v9 = true := identicalRows _
theorem m10 : same (Stripe.step 26 7 79 law v9) v10 = true := identicalRows _
theorem m11 : same (Stripe.step 26 7 79 law v10) v11 = true := identicalRows _
theorem m12 : same (Stripe.step 26 7 79 law v11) v12 = true := by
  change same (six (Stripe.step 26 7 79 law) (six (Stripe.step 26 7 79 law) v0)) v12 = true
  rw [applyRows_eq, law, Fine2Law_eq]
  decide +kernel
theorem v11_ok : same v11 v11lit = true := by
  change same (five (Stripe.step 26 7 79 law) (six (Stripe.step 26 7 79 law) v0)) v11lit = true
  rw [applyRows_eq, law, Fine2Law_eq]
  decide +kernel
theorem v11_eq : v11 = v11lit := eq_of_beq (show (v11 == v11lit) = true from v11_ok)
end Fine2
namespace Fine1
noncomputable def law : Rows := Packed.Fine1law
noncomputable def base : Rows := Packed.Fine1base
noncomputable def v0 : Rows := cells 26 7 fun a b _ => atH base a b 0
run_cmd Column.proposeRows 26 7 79 12 (Packed.expand 0 384 8 Packed.Fine1lawinput) (Packed.expand 0 384 8 Packed.Fine1baseinput)
theorem initOK : same (cells 26 7 fun a b _ => atH base a b 0) v0 = true := identicalRows _
theorem m1 : same (Stripe.step 26 7 79 law v0) v1 = true := identicalRows _
theorem m2 : same (Stripe.step 26 7 79 law v1) v2 = true := identicalRows _
theorem m3 : same (Stripe.step 26 7 79 law v2) v3 = true := identicalRows _
theorem m4 : same (Stripe.step 26 7 79 law v3) v4 = true := identicalRows _
theorem m5 : same (Stripe.step 26 7 79 law v4) v5 = true := identicalRows _
theorem m6 : same (Stripe.step 26 7 79 law v5) v6 = true := identicalRows _
theorem m7 : same (Stripe.step 26 7 79 law v6) v7 = true := identicalRows _
theorem m8 : same (Stripe.step 26 7 79 law v7) v8 = true := identicalRows _
theorem m9 : same (Stripe.step 26 7 79 law v8) v9 = true := identicalRows _
theorem m10 : same (Stripe.step 26 7 79 law v9) v10 = true := identicalRows _
theorem m11 : same (Stripe.step 26 7 79 law v10) v11 = true := identicalRows _
theorem m12 : same (Stripe.step 26 7 79 law v11) v12 = true := by
  change same (six (Stripe.step 26 7 79 law) (six (Stripe.step 26 7 79 law) v0)) v12 = true
  rw [applyRows_eq, law, Fine1Law_eq]
  decide +kernel
end Fine1
namespace Fine0
noncomputable def law : Rows := Packed.Fine0law
noncomputable def base : Rows := Packed.Fine0base
noncomputable def v0 : Rows := cells 26 7 fun a b _ => atH base a b 0
run_cmd Column.proposeRows 26 7 79 12 (Packed.expand 0 384 8 Packed.Fine0lawinput) (Packed.expand 0 384 8 Packed.Fine0baseinput)
theorem initOK : same (cells 26 7 fun a b _ => atH base a b 0) v0 = true := identicalRows _
theorem m1 : same (Stripe.step 26 7 79 law v0) v1 = true := identicalRows _
theorem m2 : same (Stripe.step 26 7 79 law v1) v2 = true := identicalRows _
theorem m3 : same (Stripe.step 26 7 79 law v2) v3 = true := identicalRows _
theorem m4 : same (Stripe.step 26 7 79 law v3) v4 = true := identicalRows _
theorem m5 : same (Stripe.step 26 7 79 law v4) v5 = true := identicalRows _
theorem m6 : same (Stripe.step 26 7 79 law v5) v6 = true := identicalRows _
theorem m7 : same (Stripe.step 26 7 79 law v6) v7 = true := identicalRows _
theorem m8 : same (Stripe.step 26 7 79 law v7) v8 = true := identicalRows _
theorem m9 : same (Stripe.step 26 7 79 law v8) v9 = true := identicalRows _
theorem m10 : same (Stripe.step 26 7 79 law v9) v10 = true := identicalRows _
theorem m11 : same (Stripe.step 26 7 79 law v10) v11 = true := identicalRows _
theorem m12 : same (Stripe.step 26 7 79 law v11) v12 = true := by
  change same (six (Stripe.step 26 7 79 law) (six (Stripe.step 26 7 79 law) v0)) v12 = true
  rw [applyRows_eq, law, Fine0Law_eq]
  decide +kernel
theorem v11_ok : same v11 v11lit = true := by
  change same (five (Stripe.step 26 7 79 law) (six (Stripe.step 26 7 79 law) v0)) v11lit = true
  rw [applyRows_eq, law, Fine0Law_eq]
  decide +kernel
theorem v11_eq : v11 = v11lit := eq_of_beq (show (v11 == v11lit) = true from v11_ok)
end Fine0
namespace Fork2
noncomputable def law : Rows := Packed.Fork2law
noncomputable def base : Rows := Packed.Fork2base
noncomputable def v0 : Rows := cells 26 5 fun a b _ => atH base a b 0
run_cmd Column.proposeRows 26 5 28 11 (Packed.expand 0 384 8 Packed.Fork2lawinput) (Packed.expand 0 384 8 Packed.Fork2baseinput)
theorem initOK : same (cells 26 5 fun a b _ => atH base a b 0) v0 = true := identicalRows _
theorem m1 : same (Stripe.step 26 5 28 law v0) v1 = true := identicalRows _
theorem m2 : same (Stripe.step 26 5 28 law v1) v2 = true := identicalRows _
theorem m3 : same (Stripe.step 26 5 28 law v2) v3 = true := identicalRows _
theorem m4 : same (Stripe.step 26 5 28 law v3) v4 = true := identicalRows _
theorem m5 : same (Stripe.step 26 5 28 law v4) v5 = true := identicalRows _
theorem m6 : same (Stripe.step 26 5 28 law v5) v6 = true := by
  change same (six (Stripe.step 26 5 28 law) v0) v6 = true
  rw [applyRows_eq, law, Fork2Law_eq]
  decide +kernel
theorem m7 : same (Stripe.step 26 5 28 law v6) v7 = true := identicalRows _
theorem m8 : same (Stripe.step 26 5 28 law v7) v8 = true := identicalRows _
theorem m9 : same (Stripe.step 26 5 28 law v8) v9 = true := identicalRows _
theorem m10 : same (Stripe.step 26 5 28 law v9) v10 = true := identicalRows _
theorem m11 : same (Stripe.step 26 5 28 law v10) v11 = true := by
  change same (five (Stripe.step 26 5 28 law) v6) v11 = true
  rw [applyRows_eq, law, Fork2Law_eq]
  decide +kernel
end Fork2
namespace Fork0
noncomputable def law : Rows := Packed.Fork0law
noncomputable def base : Rows := Packed.Fork0base
noncomputable def v0 : Rows := cells 26 5 fun a b _ => atH base a b 0
run_cmd Column.proposeRows 26 5 28 11 (Packed.expand 0 384 8 Packed.Fork0lawinput) (Packed.expand 0 384 8 Packed.Fork0baseinput)
theorem initOK : same (cells 26 5 fun a b _ => atH base a b 0) v0 = true := identicalRows _
theorem m1 : same (Stripe.step 26 5 28 law v0) v1 = true := identicalRows _
theorem m2 : same (Stripe.step 26 5 28 law v1) v2 = true := identicalRows _
theorem m3 : same (Stripe.step 26 5 28 law v2) v3 = true := identicalRows _
theorem m4 : same (Stripe.step 26 5 28 law v3) v4 = true := identicalRows _
theorem m5 : same (Stripe.step 26 5 28 law v4) v5 = true := identicalRows _
theorem m6 : same (Stripe.step 26 5 28 law v5) v6 = true := by
  change same (six (Stripe.step 26 5 28 law) v0) v6 = true
  rw [applyRows_eq, law, Fork0Law_eq]
  decide +kernel
theorem m7 : same (Stripe.step 26 5 28 law v6) v7 = true := identicalRows _
theorem m8 : same (Stripe.step 26 5 28 law v7) v8 = true := identicalRows _
theorem m9 : same (Stripe.step 26 5 28 law v8) v9 = true := identicalRows _
theorem m10 : same (Stripe.step 26 5 28 law v9) v10 = true := identicalRows _
theorem m11 : same (Stripe.step 26 5 28 law v10) v11 = true := by
  change same (five (Stripe.step 26 5 28 law) v6) v11 = true
  rw [applyRows_eq, law, Fork0Law_eq]
  decide +kernel
end Fork0
namespace Fine2
noncomputable def a0 : Rows := Stripe.Fine2a0
noncomputable def a1 : Rows := Stripe.Fine2a1
noncomputable def a2 : Rows := Stripe.Fine2a2
noncomputable def a3 : Rows := Stripe.Fine2a3
noncomputable def val2 := collapse 26 79 (startFast 26 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 26 79 (startFast 26 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 26 79 (startFast 26 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine2
namespace Fine0
noncomputable def a0 : Rows := Stripe.Fine0a0
noncomputable def a1 : Rows := Stripe.Fine0a1
noncomputable def a2 : Rows := Stripe.Fine0a2
noncomputable def a3 : Rows := Stripe.Fine0a3
noncomputable def val2 := collapse 26 79 (startFast 26 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 26 79 (startFast 26 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 26 79 (startFast 26 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine0
namespace Fine1
noncomputable def a0 : Rows := Stripe.Fine1a0
noncomputable def a1 : Rows := Stripe.Fine1a1
noncomputable def a2 : Rows := Stripe.Fine1a2
noncomputable def a3 : Rows := Stripe.Fine1a3
noncomputable def val2 := collapse 26 79 (startFast 26 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 26 79 (startFast 26 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 26 79 (startFast 26 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine1
namespace Fork2
noncomputable def a0 : Rows := Stripe.Fork2a0
noncomputable def a1 : Rows := Stripe.Fork2a1
noncomputable def a2 : Rows := Stripe.Fork2a2
noncomputable def a3 : Rows := Stripe.Fork2a3
noncomputable def val2 := collapse 26 28 (startFast 26 5 (mask 28) 1 1 30 32 v11 a0 a3 a3)
noncomputable def val1 := collapse 26 28 (startFast 26 5 (mask 28) 2 0 30 32 v11 a0 a3 a3)
noncomputable def val0 := collapse 26 28 (startFast 26 5 (mask 28) 4 0 28 32 v11 a0 a1 a2)
end Fork2
namespace Fork0
noncomputable def a0 : Rows := Stripe.Fork0a0
noncomputable def a1 : Rows := Stripe.Fork0a1
noncomputable def a2 : Rows := Stripe.Fork0a2
noncomputable def a3 : Rows := Stripe.Fork0a3
noncomputable def val2 := collapse 26 28 (startFast 26 5 (mask 28) 1 1 30 32 v11 a0 a3 a3)
noncomputable def val1 := collapse 26 28 (startFast 26 5 (mask 28) 2 0 30 32 v11 a0 a3 a3)
noncomputable def val0 := collapse 26 28 (startFast 26 5 (mask 28) 4 0 28 32 v11 a0 a1 a2)
end Fork0
private theorem routesPoint2 :
    ((verifyFine Fine2.val2 2 r2q26bins && verifyFine Fine2.val1 2 r1q26bins) &&
     verifyFine Fine2.val0 2 r0q26bins) = true := by
  simp only [Fine2.val2, Fine2.val1, Fine2.a3, startRows_eq,
    tableFine2a3_eq, Fine2.val0, Fine2.a1, Fine2.a2,
    tableFine2a1_eq, tableFine2a2_eq]
  decide +kernel
theorem bothpoint2 : (verifyFine Fine2.val2 2 r2q26bins && verifyFine Fine2.val1 2 r1q26bins) = true :=
  (Bool.and_eq_true_iff.mp routesPoint2).1
theorem point22 : verifyFine Fine2.val2 2 r2q26bins = true := (Bool.and_eq_true_iff.mp bothpoint2).1
theorem point12 : verifyFine Fine2.val1 2 r1q26bins = true := (Bool.and_eq_true_iff.mp bothpoint2).2

private theorem routesPoint0 :
    ((verifyFine Fine0.val2 0 r2q26bins && verifyFine Fine0.val1 0 r1q26bins) &&
     verifyFine Fine0.val0 0 r0q26bins) = true := by
  simp only [Fine0.val2, Fine0.val1, Fine0.a3, startRows_eq,
    tableFine0a3_eq, Fine0.val0, Fine0.a1, Fine0.a2,
    tableFine0a1_eq, tableFine0a2_eq]
  decide +kernel
theorem bothpoint0 : (verifyFine Fine0.val2 0 r2q26bins && verifyFine Fine0.val1 0 r1q26bins) = true :=
  (Bool.and_eq_true_iff.mp routesPoint0).1
theorem point20 : verifyFine Fine0.val2 0 r2q26bins = true := (Bool.and_eq_true_iff.mp bothpoint0).1
theorem point10 : verifyFine Fine0.val1 0 r1q26bins = true := (Bool.and_eq_true_iff.mp bothpoint0).2

private theorem routesPoint1 :
    ((verifyFine Fine1.val2 1 r2q26bins && verifyFine Fine1.val1 1 r1q26bins) &&
     verifyFine Fine1.val0 1 r0q26bins) = true := by
  simp only [Fine1.val2, Fine1.val1, Fine1.a3, startRows_eq,
    tableFine1a3_eq, Fine1.val0, Fine1.a1, Fine1.a2,
    tableFine1a1_eq, tableFine1a2_eq]
  decide +kernel
theorem bothpoint1 : (verifyFine Fine1.val2 1 r2q26bins && verifyFine Fine1.val1 1 r1q26bins) = true :=
  (Bool.and_eq_true_iff.mp routesPoint1).1
theorem point21 : verifyFine Fine1.val2 1 r2q26bins = true := (Bool.and_eq_true_iff.mp bothpoint1).1
theorem point11 : verifyFine Fine1.val1 1 r1q26bins = true := (Bool.and_eq_true_iff.mp bothpoint1).2

private theorem routesFork :
    ((verifyFork Fork0.val2 Fork2.val2 [0,1,2,3,4,0,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] r2q26loss0 && verifyFork Fork0.val1 Fork2.val1 [0,1,2,3,0,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] r1q26loss0) &&
     verifyFork Fork0.val0 Fork2.val0 [0,1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] r0q26loss0) = true := by
  simp only [Fork0.val2, Fork2.val2, Fork0.val1, Fork2.val1,
    Fork0.a3, Fork2.a3, startRows_eq, tableFork0a3_eq,
    tableFork2a3_eq, Fork0.val0, Fork2.val0, Fork0.a1,
    Fork0.a2, Fork2.a1, Fork2.a2, tableFork0a1_eq,
    tableFork0a2_eq, tableFork2a1_eq, tableFork2a2_eq]
  decide +kernel
theorem bothfork : (verifyFork Fork0.val2 Fork2.val2 [0,1,2,3,4,0,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] r2q26loss0 && verifyFork Fork0.val1 Fork2.val1 [0,1,2,3,0,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] r1q26loss0) = true :=
  (Bool.and_eq_true_iff.mp routesFork).1
theorem fork2 : verifyFork Fork0.val2 Fork2.val2 [0,1,2,3,4,0,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] r2q26loss0 = true := (Bool.and_eq_true_iff.mp bothfork).1
theorem fork1 : verifyFork Fork0.val1 Fork2.val1 [0,1,2,3,0,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] r1q26loss0 = true := (Bool.and_eq_true_iff.mp bothfork).2





theorem point02 : verifyFine Fine2.val0 2 r0q26bins = true :=
  (Bool.and_eq_true_iff.mp routesPoint2).2
theorem point00 : verifyFine Fine0.val0 0 r0q26bins = true :=
  (Bool.and_eq_true_iff.mp routesPoint0).2
theorem point01 : verifyFine Fine1.val0 1 r0q26bins = true :=
  (Bool.and_eq_true_iff.mp routesPoint1).2
theorem fork0 : verifyFork Fork0.val0 Fork2.val0 [0,1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] r0q26loss0 = true :=
  (Bool.and_eq_true_iff.mp routesFork).2
open Flow Clip
namespace R2U64K1
open Pair54.Fold.R2U64K1
noncomputable def direct := finish 26 7 (layer 26 7 env gs tags arms)
end R2U64K1
namespace R2U64K0
open Pair54.Fold.R2U64K0
noncomputable def direct := finish 26 7 (layer 26 7 env gs tags arms)
end R2U64K0
def R2U64part : Rows := [[1,0,1,1,2,3,3,4,5,6,6,7,8,8,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59],[2,2,3,4,4,5,6,6,7,8,9,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60,61],[1,2,3,3,4,5,5,6,7,8,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60,61],[1,1,2,3,4,4,5,6,6,7,8,8,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60,61],[0,1,2,2,3,4,4,5,6,7,7,8,9,9,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,28,28,29,30,31,32,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60],[0,1,1,2,3,3,4,5,6,6,7,8,8,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60],[0,1,1,2,3,3,4,5,5,6,7,8,8,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60]]
noncomputable def R2U64bill := fuse 26 7 R2U64K1.direct R2U64K0.direct Fine2.v12 Fine0.v12 36499524940977561749129372845602330599145828057988479444633540143194201337669419092047302490538971198229138476588755258485509637771003503986021290557777713506015957394882119600662993537972830208 531137992816767098689588206552468627329593117727031923199444138200403559860852242739162502265229285668889329486246501015346579337652707239409519978766587351943831270835393219031728128 30 R2U64part
namespace R3U64K1
open Pair54.Fold.R3U64K1
noncomputable def direct := finish 26 5 (lastStep 26 (layer 26 4 env gs tags arms) last coef)
end R3U64K1
namespace R3U64K0
open Pair54.Fold.R3U64K0
noncomputable def direct := finish 26 5 (lastStep 26 (layer 26 4 env gs tags arms) last coef)
end R3U64K0
def R3U64part : Rows := [[62,63,0,0,1,2,2,3,4,4,5,6,7,7,8,9,10,10,11,12,12,13,14,15,15,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,33,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58],[1,1,2,3,3,4,5,6,6,7,8,8,9,10,11,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,37,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60],[1,1,2,3,3,4,5,5,6,7,8,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60,61],[0,1,2,2,3,4,5,5,6,7,7,8,9,10,10,11,12,12,13,14,15,15,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60],[0,1,2,3,3,4,5,5,6,7,7,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60,61]]
noncomputable def R3U64bill := fuse 26 5 R3U64K1.direct R3U64K0.direct Fine2.v11 Fine0.v11 5762331695552864831054280990732042683019563616229162764579560668935692564246707547611764937612116619037128953543524556258669218363736105522645464695291838982795902463019651080261816774634326166201744997685070247787233280000000 1289549594024094047013003355906716504182299618438176529970486045790633498447250132711200014916724087086159796060036393660060963085809619403228825217642617405913010760721869765696590757053486466426427618099200000 1 R3U64part
namespace R2U32K1
open Pair54.Fold.R2U32K1
noncomputable def direct := finish 26 7 (layer 26 7 env gs tags arms)
end R2U32K1
namespace R2U32K0
open Pair54.Fold.R2U32K0
noncomputable def direct := finish 26 7 (layer 26 7 env gs tags arms)
end R2U32K0
def R2U32part : Rows := [[2,1,1,2,3,3,4,5,6,6,7,8,8,9,10,11,11,12,13,14,14,15,16,16,17,18,19,19,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,37,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60],[3,3,4,4,5,6,6,7,8,9,9,10,11,11,12,13,14,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60,61,62],[2,3,3,4,5,5,6,7,7,8,9,10,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,31,31,32,33,34,35,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60,61,62],[1,2,3,3,4,5,5,6,7,8,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60,61],[1,1,2,3,4,4,5,6,6,7,8,9,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60,61],[1,1,2,3,3,4,5,5,6,7,7,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,37,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60],[0,1,2,2,3,4,5,5,6,7,7,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60]]
noncomputable def R2U32bill := fuse 26 7 R2U32K1.direct R2U32K0.direct Fine2.v12 Fine0.v12 543885304644369509058138323509727874385503352552480689356230797517213245297512696564902402319594788524942673393916417039714897241756372213155348458256985448390483221335442656288489603072 7914572847139345089936080672628710081124203171238778877250017794972711203409019749450124833959777439667125485632516458859243681097816038718961476963260581373331416708758372352 15 R2U32part
namespace R3U32K1
open Pair54.Fold.R3U32K1
noncomputable def direct := finish 26 5 (lastStep 26 (layer 26 4 env gs tags arms) last coef)
end R3U32K1
namespace R3U32K0
open Pair54.Fold.R3U32K0
noncomputable def direct := finish 26 5 (lastStep 26 (layer 26 4 env gs tags arms) last coef)
end R3U32K0
def R3U32part : Rows := [[61,62,62,0,1,1,2,3,3,4,5,6,6,7,8,9,9,10,11,11,12,13,14,14,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,50,51,52,53,54,54,55,56,57,58],[0,1,2,2,3,4,5,5,6,7,7,8,9,10,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60],[0,1,2,2,3,4,4,5,6,7,7,8,9,9,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,28,28,29,30,31,32,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60],[0,1,1,2,3,4,4,5,6,6,7,8,9,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,24,24,25,26,27,27,28,29,30,31,31,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60],[0,1,2,2,3,4,4,5,6,6,7,8,9,9,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,28,28,29,30,31,32,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60]]
noncomputable def R3U32bill := fuse 26 5 R3U32K1.direct R3U32K0.direct Fine2.v11 Fine0.v11 85865433447850716576789036255062262460880929473477047154002795650596805874209218436654879713239023373084201716535159293691355263646484993735633264411864265543161369309122131470766913512860628458883538807706091520000000 19215786368013829693391969142954297426079207933517940789021343675116203702200206111538410409044088230820891202390736247003986881461882880378198999429384133307829659591941084946641188219986654317772800000 1 R3U32part
namespace R2U16K1
open Pair54.Fold.R2U16K1
noncomputable def direct := finish 26 7 (layer 26 7 env gs tags arms)
end R2U16K1
namespace R2U16K0
open Pair54.Fold.R2U16K0
noncomputable def direct := finish 26 7 (layer 26 7 env gs tags arms)
end R2U16K0
def R2U16part : Rows := [[1,0,1,1,2,3,3,4,5,5,6,7,8,8,9,10,11,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,37,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59],[2,2,3,4,4,5,6,6,7,8,9,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,37,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60,61],[1,2,3,3,4,5,5,6,7,8,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60,61],[1,1,2,3,3,4,5,6,6,7,8,8,9,10,11,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60,61],[0,1,2,2,3,4,4,5,6,6,7,8,9,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,24,24,25,26,27,27,28,29,30,31,31,32,33,34,35,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60],[0,0,1,2,3,3,4,5,5,6,7,7,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60],[0,0,1,2,2,3,4,4,5,6,7,7,8,9,10,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60]]
noncomputable def R2U16bill := fuse 26 7 R2U16K1.direct R2U16K0.direct Fine2.v12 Fine0.v12 8104522595470689372094546608771799123071184047348509570304018222052056272290836223436927829974812098219136497287696853871865529444163623648216552410378835326291370709768573288448 117936325775673167257548580655883402841153788138013763386756446882675755074754651627691460161801836485670886719711370153117830769685149769767544820357271751364043603968 7 R2U16part
namespace R3U16K1
open Pair54.Fold.R3U16K1
noncomputable def direct := finish 26 5 (lastStep 26 (layer 26 4 env gs tags arms) last coef)
end R3U16K1
namespace R3U16K0
open Pair54.Fold.R3U16K0
noncomputable def direct := finish 26 5 (lastStep 26 (layer 26 4 env gs tags arms) last coef)
end R3U16K0
def R3U16part : Rows := [[61,61,62,0,0,1,2,3,3,4,5,5,6,7,8,8,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57],[0,1,2,2,3,4,4,5,6,6,7,8,9,9,10,11,12,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60],[0,1,1,2,3,4,4,5,6,6,7,8,9,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60],[0,0,1,2,3,3,4,5,5,6,7,8,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,34,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60],[0,1,1,2,3,3,4,5,5,6,7,8,8,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60]]
noncomputable def R3U16bill := fuse 26 5 R3U16K1.direct R3U16K0.direct Fine2.v11 Fine0.v11 1279494664786021658432320300565097666693939707778052198201459581413817493233222044060451980132446041302147533245908607448508668894268348719710607296405200146781822581725152305823071502340743369741492551680000000 286337530136314476927995221956883332521903633080690216854532713817301447722318859570300734177888754469467568433146718844830794356195373540791854253849150736746633940815047695437687459885875200000 1 R3U16part

private theorem losses2 :
    (equalCells R2U64bill r2q26loss1 &&
     equalCells R2U32bill r1q26loss1 &&
     equalCells R2U16bill r0q26loss1) = true := by
  simp only [R2U64bill, R2U32bill, R2U16bill, fuse_eq, fuseK, productK, Header.get,
    fetch_eq, stored, fold_indices,
    R2U64K0.direct, R2U64K1.direct, R2U32K0.direct, R2U32K1.direct, R2U16K0.direct, R2U16K1.direct,
    layerR2U64K0, layerR2U64K1, layerR2U32K0,
    layerR2U32K1, layerR2U16K0, layerR2U16K1]
  decide +kernel
theorem R2U64loss : equalCells R2U64bill r2q26loss1 = true := by
  have h := losses2
  simp only [Bool.and_eq_true] at h
  exact h.1.1
theorem R2U32loss : equalCells R2U32bill r1q26loss1 = true := by
  have h := losses2
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem R2U16loss : equalCells R2U16bill r0q26loss1 = true := by
  have h := losses2
  simp only [Bool.and_eq_true] at h
  exact h.2

private theorem losses3 :
    (equalCells R3U64bill r2q26loss2 &&
     equalCells R3U32bill r1q26loss2 &&
     equalCells R3U16bill r0q26loss2) = true := by
  simp only [R3U64bill, R3U32bill, R3U16bill, Fine2.v11_eq, Fine0.v11_eq, fuse_eq, fuseK, productK, Header.get,
    fetch_eq, stored, fold_indices,
    R3U64K0.direct, R3U64K1.direct, R3U32K0.direct, R3U32K1.direct, R3U16K0.direct, R3U16K1.direct,
    layerR3U64K0, layerR3U64K1, layerR3U32K0,
    layerR3U32K1, layerR3U16K0, layerR3U16K1, finalRows_eq]
  decide +kernel
theorem R3U64loss : equalCells R3U64bill r2q26loss2 = true := by
  have h := losses3
  simp only [Bool.and_eq_true] at h
  exact h.1.1
theorem R3U32loss : equalCells R3U32bill r1q26loss2 = true := by
  have h := losses3
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem R3U16loss : equalCells R3U16bill r0q26loss2 = true := by
  have h := losses3
  simp only [Bool.and_eq_true] at h
  exact h.2
end Pair54.Stripe.Q26
