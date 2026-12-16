-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.R8Fast8
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Stripe.Q7
open Flow Fold Clip Header
namespace Fine2
noncomputable def law : Rows := Packed.Fine2law
noncomputable def base : Rows := Packed.Fine2base
run_cmd stages 7 7 79 12 (Packed.expand 0 384 8 Packed.Fine2lawinput) (Packed.expand 0 384 8 Packed.Fine2baseinput)
theorem initOK : same (cells 7 7 fun a b _ => atH base a b 0) v0 = true := by decide +kernel
private theorem through6 :
    (same (Stripe.step 7 7 79 law v0) v1 &&
     same (Stripe.step 7 7 79 law v1) v2 &&
     same (Stripe.step 7 7 79 law v2) v3 &&
     same (Stripe.step 7 7 79 law v3) v4 &&
     same (Stripe.step 7 7 79 law v4) v5 &&
     same (Stripe.step 7 7 79 law v5) v6) = true := by
  simp only [Column.applyRows_eq, law, Column.Fine2Law_eq]
  decide +kernel
theorem m1 : same (Stripe.step 7 7 79 law v0) v1 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1
theorem m2 : same (Stripe.step 7 7 79 law v1) v2 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.2
theorem m3 : same (Stripe.step 7 7 79 law v2) v3 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.2
theorem m4 : same (Stripe.step 7 7 79 law v3) v4 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2
theorem m5 : same (Stripe.step 7 7 79 law v4) v5 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem m6 : same (Stripe.step 7 7 79 law v5) v6 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.2
private theorem through12 :
    (same (Stripe.step 7 7 79 law v6) v7 &&
     same (Stripe.step 7 7 79 law v7) v8 &&
     same (Stripe.step 7 7 79 law v8) v9 &&
     same (Stripe.step 7 7 79 law v9) v10 &&
     same (Stripe.step 7 7 79 law v10) v11 &&
     same (Stripe.step 7 7 79 law v11) v12) = true := by
  simp only [Column.applyRows_eq, law, Column.Fine2Law_eq]
  decide +kernel
theorem m7 : same (Stripe.step 7 7 79 law v6) v7 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1
theorem m8 : same (Stripe.step 7 7 79 law v7) v8 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.2
theorem m9 : same (Stripe.step 7 7 79 law v8) v9 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.2
theorem m10 : same (Stripe.step 7 7 79 law v9) v10 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2
theorem m11 : same (Stripe.step 7 7 79 law v10) v11 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem m12 : same (Stripe.step 7 7 79 law v11) v12 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.2
end Fine2
namespace Fine1
noncomputable def law : Rows := Packed.Fine1law
noncomputable def base : Rows := Packed.Fine1base
run_cmd stages 7 7 79 12 (Packed.expand 0 384 8 Packed.Fine1lawinput) (Packed.expand 0 384 8 Packed.Fine1baseinput)
theorem initOK : same (cells 7 7 fun a b _ => atH base a b 0) v0 = true := by decide +kernel
private theorem through6 :
    (same (Stripe.step 7 7 79 law v0) v1 &&
     same (Stripe.step 7 7 79 law v1) v2 &&
     same (Stripe.step 7 7 79 law v2) v3 &&
     same (Stripe.step 7 7 79 law v3) v4 &&
     same (Stripe.step 7 7 79 law v4) v5 &&
     same (Stripe.step 7 7 79 law v5) v6) = true := by
  simp only [Column.applyRows_eq, law, Column.Fine1Law_eq]
  decide +kernel
theorem m1 : same (Stripe.step 7 7 79 law v0) v1 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1
theorem m2 : same (Stripe.step 7 7 79 law v1) v2 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.2
theorem m3 : same (Stripe.step 7 7 79 law v2) v3 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.2
theorem m4 : same (Stripe.step 7 7 79 law v3) v4 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2
theorem m5 : same (Stripe.step 7 7 79 law v4) v5 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem m6 : same (Stripe.step 7 7 79 law v5) v6 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.2
private theorem through12 :
    (same (Stripe.step 7 7 79 law v6) v7 &&
     same (Stripe.step 7 7 79 law v7) v8 &&
     same (Stripe.step 7 7 79 law v8) v9 &&
     same (Stripe.step 7 7 79 law v9) v10 &&
     same (Stripe.step 7 7 79 law v10) v11 &&
     same (Stripe.step 7 7 79 law v11) v12) = true := by
  simp only [Column.applyRows_eq, law, Column.Fine1Law_eq]
  decide +kernel
theorem m7 : same (Stripe.step 7 7 79 law v6) v7 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1
theorem m8 : same (Stripe.step 7 7 79 law v7) v8 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.2
theorem m9 : same (Stripe.step 7 7 79 law v8) v9 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.2
theorem m10 : same (Stripe.step 7 7 79 law v9) v10 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2
theorem m11 : same (Stripe.step 7 7 79 law v10) v11 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem m12 : same (Stripe.step 7 7 79 law v11) v12 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.2
end Fine1
namespace Fine0
noncomputable def law : Rows := Packed.Fine0law
noncomputable def base : Rows := Packed.Fine0base
run_cmd stages 7 7 79 12 (Packed.expand 0 384 8 Packed.Fine0lawinput) (Packed.expand 0 384 8 Packed.Fine0baseinput)
theorem initOK : same (cells 7 7 fun a b _ => atH base a b 0) v0 = true := by decide +kernel
private theorem through6 :
    (same (Stripe.step 7 7 79 law v0) v1 &&
     same (Stripe.step 7 7 79 law v1) v2 &&
     same (Stripe.step 7 7 79 law v2) v3 &&
     same (Stripe.step 7 7 79 law v3) v4 &&
     same (Stripe.step 7 7 79 law v4) v5 &&
     same (Stripe.step 7 7 79 law v5) v6) = true := by
  simp only [Column.applyRows_eq, law, Column.Fine0Law_eq]
  decide +kernel
theorem m1 : same (Stripe.step 7 7 79 law v0) v1 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1
theorem m2 : same (Stripe.step 7 7 79 law v1) v2 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.2
theorem m3 : same (Stripe.step 7 7 79 law v2) v3 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.2
theorem m4 : same (Stripe.step 7 7 79 law v3) v4 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2
theorem m5 : same (Stripe.step 7 7 79 law v4) v5 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem m6 : same (Stripe.step 7 7 79 law v5) v6 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.2
private theorem through12 :
    (same (Stripe.step 7 7 79 law v6) v7 &&
     same (Stripe.step 7 7 79 law v7) v8 &&
     same (Stripe.step 7 7 79 law v8) v9 &&
     same (Stripe.step 7 7 79 law v9) v10 &&
     same (Stripe.step 7 7 79 law v10) v11 &&
     same (Stripe.step 7 7 79 law v11) v12) = true := by
  simp only [Column.applyRows_eq, law, Column.Fine0Law_eq]
  decide +kernel
theorem m7 : same (Stripe.step 7 7 79 law v6) v7 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1
theorem m8 : same (Stripe.step 7 7 79 law v7) v8 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.2
theorem m9 : same (Stripe.step 7 7 79 law v8) v9 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.2
theorem m10 : same (Stripe.step 7 7 79 law v9) v10 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2
theorem m11 : same (Stripe.step 7 7 79 law v10) v11 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem m12 : same (Stripe.step 7 7 79 law v11) v12 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.2
end Fine0
namespace Fork2
noncomputable def law : Rows := Packed.Fork2law
noncomputable def base : Rows := Packed.Fork2base
run_cmd stages 7 5 28 11 (Packed.expand 0 384 8 Packed.Fork2lawinput) (Packed.expand 0 384 8 Packed.Fork2baseinput)
theorem initOK : same (cells 7 5 fun a b _ => atH base a b 0) v0 = true := by decide +kernel
private theorem through6 :
    (same (Stripe.step 7 5 28 law v0) v1 &&
     same (Stripe.step 7 5 28 law v1) v2 &&
     same (Stripe.step 7 5 28 law v2) v3 &&
     same (Stripe.step 7 5 28 law v3) v4 &&
     same (Stripe.step 7 5 28 law v4) v5 &&
     same (Stripe.step 7 5 28 law v5) v6) = true := by
  simp only [Column.applyRows_eq, law, Column.Fork2Law_eq]
  decide +kernel
theorem m1 : same (Stripe.step 7 5 28 law v0) v1 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1
theorem m2 : same (Stripe.step 7 5 28 law v1) v2 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.2
theorem m3 : same (Stripe.step 7 5 28 law v2) v3 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.2
theorem m4 : same (Stripe.step 7 5 28 law v3) v4 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2
theorem m5 : same (Stripe.step 7 5 28 law v4) v5 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem m6 : same (Stripe.step 7 5 28 law v5) v6 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.2
private theorem through11 :
    (same (Stripe.step 7 5 28 law v6) v7 &&
     same (Stripe.step 7 5 28 law v7) v8 &&
     same (Stripe.step 7 5 28 law v8) v9 &&
     same (Stripe.step 7 5 28 law v9) v10 &&
     same (Stripe.step 7 5 28 law v10) v11) = true := by
  simp only [Column.applyRows_eq, law, Column.Fork2Law_eq]
  decide +kernel
theorem m7 : same (Stripe.step 7 5 28 law v6) v7 = true := by
  have h := through11
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1
theorem m8 : same (Stripe.step 7 5 28 law v7) v8 = true := by
  have h := through11
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.2
theorem m9 : same (Stripe.step 7 5 28 law v8) v9 = true := by
  have h := through11
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2
theorem m10 : same (Stripe.step 7 5 28 law v9) v10 = true := by
  have h := through11
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem m11 : same (Stripe.step 7 5 28 law v10) v11 = true := by
  have h := through11
  simp only [Bool.and_eq_true] at h
  exact h.2
end Fork2
namespace Fork0
noncomputable def law : Rows := Packed.Fork0law
noncomputable def base : Rows := Packed.Fork0base
run_cmd stages 7 5 28 11 (Packed.expand 0 384 8 Packed.Fork0lawinput) (Packed.expand 0 384 8 Packed.Fork0baseinput)
theorem initOK : same (cells 7 5 fun a b _ => atH base a b 0) v0 = true := by decide +kernel
private theorem through6 :
    (same (Stripe.step 7 5 28 law v0) v1 &&
     same (Stripe.step 7 5 28 law v1) v2 &&
     same (Stripe.step 7 5 28 law v2) v3 &&
     same (Stripe.step 7 5 28 law v3) v4 &&
     same (Stripe.step 7 5 28 law v4) v5 &&
     same (Stripe.step 7 5 28 law v5) v6) = true := by
  simp only [Column.applyRows_eq, law, Column.Fork0Law_eq]
  decide +kernel
theorem m1 : same (Stripe.step 7 5 28 law v0) v1 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1
theorem m2 : same (Stripe.step 7 5 28 law v1) v2 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.2
theorem m3 : same (Stripe.step 7 5 28 law v2) v3 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.2
theorem m4 : same (Stripe.step 7 5 28 law v3) v4 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2
theorem m5 : same (Stripe.step 7 5 28 law v4) v5 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem m6 : same (Stripe.step 7 5 28 law v5) v6 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.2
private theorem through11 :
    (same (Stripe.step 7 5 28 law v6) v7 &&
     same (Stripe.step 7 5 28 law v7) v8 &&
     same (Stripe.step 7 5 28 law v8) v9 &&
     same (Stripe.step 7 5 28 law v9) v10 &&
     same (Stripe.step 7 5 28 law v10) v11) = true := by
  simp only [Column.applyRows_eq, law, Column.Fork0Law_eq]
  decide +kernel
theorem m7 : same (Stripe.step 7 5 28 law v6) v7 = true := by
  have h := through11
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1
theorem m8 : same (Stripe.step 7 5 28 law v7) v8 = true := by
  have h := through11
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.2
theorem m9 : same (Stripe.step 7 5 28 law v8) v9 = true := by
  have h := through11
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2
theorem m10 : same (Stripe.step 7 5 28 law v9) v10 = true := by
  have h := through11
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem m11 : same (Stripe.step 7 5 28 law v10) v11 = true := by
  have h := through11
  simp only [Bool.and_eq_true] at h
  exact h.2
end Fork0
namespace Fine2
noncomputable def a0 : Rows := Stripe.Fine2a0
noncomputable def a1 : Rows := Stripe.Fine2a1
noncomputable def a2 : Rows := Stripe.Fine2a2
noncomputable def a3 : Rows := Stripe.Fine2a3
noncomputable def val2 := collapse 7 79 (startFast 7 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 7 79 (startFast 7 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 7 79 (startFast 7 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine2
namespace Fine0
noncomputable def a0 : Rows := Stripe.Fine0a0
noncomputable def a1 : Rows := Stripe.Fine0a1
noncomputable def a2 : Rows := Stripe.Fine0a2
noncomputable def a3 : Rows := Stripe.Fine0a3
noncomputable def val2 := collapse 7 79 (startFast 7 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 7 79 (startFast 7 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 7 79 (startFast 7 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine0
namespace Fine1
noncomputable def a0 : Rows := Stripe.Fine1a0
noncomputable def a1 : Rows := Stripe.Fine1a1
noncomputable def a2 : Rows := Stripe.Fine1a2
noncomputable def a3 : Rows := Stripe.Fine1a3
noncomputable def val2 := collapse 7 79 (startFast 7 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 7 79 (startFast 7 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 7 79 (startFast 7 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine1
namespace Fork2
noncomputable def a0 : Rows := Stripe.Fork2a0
noncomputable def a1 : Rows := Stripe.Fork2a1
noncomputable def a2 : Rows := Stripe.Fork2a2
noncomputable def a3 : Rows := Stripe.Fork2a3
noncomputable def val2 := collapse 7 28 (startFast 7 5 (mask 28) 1 1 30 32 v11 a0 a3 a3)
noncomputable def val1 := collapse 7 28 (startFast 7 5 (mask 28) 2 0 30 32 v11 a0 a3 a3)
noncomputable def val0 := collapse 7 28 (startFast 7 5 (mask 28) 4 0 28 32 v11 a0 a1 a2)
end Fork2
namespace Fork0
noncomputable def a0 : Rows := Stripe.Fork0a0
noncomputable def a1 : Rows := Stripe.Fork0a1
noncomputable def a2 : Rows := Stripe.Fork0a2
noncomputable def a3 : Rows := Stripe.Fork0a3
noncomputable def val2 := collapse 7 28 (startFast 7 5 (mask 28) 1 1 30 32 v11 a0 a3 a3)
noncomputable def val1 := collapse 7 28 (startFast 7 5 (mask 28) 2 0 30 32 v11 a0 a3 a3)
noncomputable def val0 := collapse 7 28 (startFast 7 5 (mask 28) 4 0 28 32 v11 a0 a1 a2)
end Fork0
private theorem routesPoint2 :
    ((verifyFine Fine2.val2 2 r2q7bins && verifyFine Fine2.val1 2 r1q7bins) &&
     verifyFine Fine2.val0 2 r0q7bins) = true := by
  simp only [Fine2.val2, Fine2.val1, Column.startFast_eq, Fine2.val0]
  decide +kernel
theorem bothpoint2 : (verifyFine Fine2.val2 2 r2q7bins && verifyFine Fine2.val1 2 r1q7bins) = true :=
  (Bool.and_eq_true_iff.mp routesPoint2).1
theorem point22 : verifyFine Fine2.val2 2 r2q7bins = true := (Bool.and_eq_true_iff.mp bothpoint2).1
theorem point12 : verifyFine Fine2.val1 2 r1q7bins = true := (Bool.and_eq_true_iff.mp bothpoint2).2

private theorem routesPoint0 :
    ((verifyFine Fine0.val2 0 r2q7bins && verifyFine Fine0.val1 0 r1q7bins) &&
     verifyFine Fine0.val0 0 r0q7bins) = true := by
  simp only [Fine0.val2, Fine0.val1, Column.startFast_eq, Fine0.val0]
  decide +kernel
theorem bothpoint0 : (verifyFine Fine0.val2 0 r2q7bins && verifyFine Fine0.val1 0 r1q7bins) = true :=
  (Bool.and_eq_true_iff.mp routesPoint0).1
theorem point20 : verifyFine Fine0.val2 0 r2q7bins = true := (Bool.and_eq_true_iff.mp bothpoint0).1
theorem point10 : verifyFine Fine0.val1 0 r1q7bins = true := (Bool.and_eq_true_iff.mp bothpoint0).2

private theorem routesPoint1 :
    ((verifyFine Fine1.val2 1 r2q7bins && verifyFine Fine1.val1 1 r1q7bins) &&
     verifyFine Fine1.val0 1 r0q7bins) = true := by
  simp only [Fine1.val2, Fine1.val1, Column.startFast_eq, Fine1.val0]
  decide +kernel
theorem bothpoint1 : (verifyFine Fine1.val2 1 r2q7bins && verifyFine Fine1.val1 1 r1q7bins) = true :=
  (Bool.and_eq_true_iff.mp routesPoint1).1
theorem point21 : verifyFine Fine1.val2 1 r2q7bins = true := (Bool.and_eq_true_iff.mp bothpoint1).1
theorem point11 : verifyFine Fine1.val1 1 r1q7bins = true := (Bool.and_eq_true_iff.mp bothpoint1).2

private theorem routesFork :
    ((verifyFork Fork0.val2 Fork2.val2 [0,0,0,0,0,0,1,2,2,3,4,5,6,0,7,8,9,10,11,12,13,14,15,16,17,18,19,20] r2q7loss0 && verifyFork Fork0.val1 Fork2.val1 [0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] r1q7loss0) &&
     verifyFork Fork0.val0 Fork2.val0 [0,0,0,0,0,1,2,2,3,1,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] r0q7loss0) = true := by
  simp only [Fork0.val2, Fork2.val2, Fork0.val1, Fork2.val1,
    Column.startFast_eq, Fork0.val0, Fork2.val0]
  decide +kernel
theorem bothfork : (verifyFork Fork0.val2 Fork2.val2 [0,0,0,0,0,0,1,2,2,3,4,5,6,0,7,8,9,10,11,12,13,14,15,16,17,18,19,20] r2q7loss0 && verifyFork Fork0.val1 Fork2.val1 [0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] r1q7loss0) = true :=
  (Bool.and_eq_true_iff.mp routesFork).1
theorem fork2 : verifyFork Fork0.val2 Fork2.val2 [0,0,0,0,0,0,1,2,2,3,4,5,6,0,7,8,9,10,11,12,13,14,15,16,17,18,19,20] r2q7loss0 = true := (Bool.and_eq_true_iff.mp bothfork).1
theorem fork1 : verifyFork Fork0.val1 Fork2.val1 [0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] r1q7loss0 = true := (Bool.and_eq_true_iff.mp bothfork).2





theorem point02 : verifyFine Fine2.val0 2 r0q7bins = true :=
  (Bool.and_eq_true_iff.mp routesPoint2).2
theorem point00 : verifyFine Fine0.val0 0 r0q7bins = true :=
  (Bool.and_eq_true_iff.mp routesPoint0).2
theorem point01 : verifyFine Fine1.val0 1 r0q7bins = true :=
  (Bool.and_eq_true_iff.mp routesPoint1).2
theorem fork0 : verifyFork Fork0.val0 Fork2.val0 [0,0,0,0,0,1,2,2,3,1,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] r0q7loss0 = true :=
  (Bool.and_eq_true_iff.mp routesFork).2
open Flow Clip
namespace R2U64K1
open Pair54.Fold.R2U64K1
noncomputable def direct := finish 7 7 (layer 7 7 env gs tags arms)
end R2U64K1
namespace R2U64K0
open Pair54.Fold.R2U64K0
noncomputable def direct := finish 7 7 (layer 7 7 env gs tags arms)
end R2U64K0
def R2U64part : Rows := [[29,27,24,21,19,17,0,13,10,10,9,9,1,10,10,11,12,12,13,14,14,0,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,56,57,58],[32,28,25,22,19,15,13,10,10,10,11,12,12,13,14,14,0,15,15,16,17,18,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,32,33,34,35,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60,61,62],[28,23,17,14,1,8,7,8,9,9,1,10,10,11,12,13,13,14,0,0,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60],[22,17,12,9,2,2,6,6,7,8,8,9,1,10,10,11,12,12,13,14,0,0,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59],[18,14,9,2,4,5,2,2,6,7,7,8,9,9,1,10,11,11,12,13,14,14,0,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,36,36,37,38,39,39,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58],[16,11,7,4,3,4,5,5,2,6,7,7,8,9,9,1,10,11,11,12,13,13,14,0,15,15,16,17,18,18,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,36,36,37,38,39,39,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57],[0,1,2,3,3,3,4,5,5,2,6,7,7,8,9,9,1,10,11,11,12,13,14,14,0,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57]]
noncomputable def R2U64bill := fuse 7 7 R2U64K1.direct R2U64K0.direct Fine2.v12 Fine0.v12 307828173409331868845930000782371982852185463050511302093346042220669701339821957901673955116288403443801781174272 4479489484355608421114884561136888556243290994469299069799978201927583742360321890761754986543214231552 30 R2U64part
namespace R3U64K1
open Pair54.Fold.R3U64K1
noncomputable def direct := finish 7 5 (lastStep 7 (layer 7 4 env gs tags arms) last coef)
end R3U64K1
namespace R3U64K0
open Pair54.Fold.R3U64K0
noncomputable def direct := finish 7 5 (lastStep 7 (layer 7 4 env gs tags arms) last coef)
end R3U64K0
def R3U64part : Rows := [[20,15,9,11,7,0,5,5,0,0,6,7,7,8,9,9,10,11,12,12,13,14,15,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,27,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58],[21,17,14,9,7,7,7,8,9,9,10,11,11,12,13,13,14,15,16,16,17,18,18,19,20,21,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,36,37,38,39,40,40,41,42,43,43,44,45,46,47,47,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60,61,62],[15,9,5,5,5,0,6,6,7,8,8,9,10,11,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60,61],[9,4,3,3,4,4,5,0,6,6,7,8,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60],[0,1,2,1,3,3,4,5,0,0,6,7,7,8,9,10,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,35,36,37,38,39,39,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59]]
noncomputable def R3U64bill := fuse 7 5 R3U64K1.direct R3U64K0.direct Fine2.v11 Fine0.v11 337217150587040632458548182476324952957776739175937087235994027131297927249203303393792980552368805744278221713970466652160000000 75465673031819060974261559840931631810393998653945777507412304634501624244696747695354936300418657841210982400000 1 R3U64part
namespace R2U32K1
open Pair54.Fold.R2U32K1
noncomputable def direct := finish 7 7 (layer 7 7 env gs tags arms)
end R2U32K1
namespace R2U32K0
open Pair54.Fold.R2U32K0
noncomputable def direct := finish 7 7 (layer 7 7 env gs tags arms)
end R2U32K0
def R2U32part : Rows := [[30,28,25,22,20,19,15,14,11,11,1,1,10,11,11,12,13,14,14,0,15,15,16,17,18,18,19,20,21,21,22,23,23,24,25,26,27,27,28,29,30,30,31,32,33,33,34,35,36,36,37,38,39,40,40,41,42,43,43,44,45,46,47,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59],[33,29,26,23,20,16,14,11,11,11,12,13,13,14,0,0,15,16,16,17,18,18,19,20,21,21,22,23,24,24,25,26,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,39,40,41,42,43,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60,61,62,63],[29,23,18,14,10,8,8,9,9,1,10,10,11,12,13,13,14,0,0,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60,61],[23,17,13,9,6,6,6,7,8,8,9,1,1,10,11,12,12,13,14,14,0,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,56,56,57,58,59,60],[19,14,1,2,5,5,2,6,6,7,8,8,9,1,10,10,11,12,13,13,14,0,15,15,16,17,17,18,19,20,20,21,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58],[16,11,7,4,4,4,5,2,2,6,7,8,8,9,1,1,10,11,12,12,13,14,0,0,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,34,34,35,36,37,37,38,39,40,41,41,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58],[0,1,2,3,3,4,4,5,2,2,6,7,8,8,9,1,1,10,11,12,12,13,14,0,0,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57]]
noncomputable def R2U32bill := fuse 7 7 R2U32K1.direct R2U32K0.direct Fine2.v12 Fine0.v12 2404907604760405225358828131112281116032698930082119547604265954848982041717359046106827774346003151904701415424 34996011596528190789960035633881941845650710894291398982812329702559247987190014771576210832368861184 15 R2U32part
namespace R3U32K1
open Pair54.Fold.R3U32K1
noncomputable def direct := finish 7 5 (lastStep 7 (layer 7 4 env gs tags arms) last coef)
end R3U32K1
namespace R3U32K0
open Pair54.Fold.R3U32K0
noncomputable def direct := finish 7 5 (lastStep 7 (layer 7 4 env gs tags arms) last coef)
end R3U32K0
def R3U32part : Rows := [[20,14,9,10,6,0,0,0,0,5,6,6,7,8,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,38,39,40,41,42,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57],[21,16,13,9,6,6,7,7,8,9,9,10,11,11,12,13,14,14,15,16,16,17,18,19,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,53,53,54,55,56,57,57,58,59,60,61,61],[14,8,0,4,0,0,5,6,6,7,8,8,9,10,11,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,56,56,57,58,59,60,60],[8,4,2,2,3,4,4,0,5,5,6,7,8,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59],[0,1,1,1,2,3,3,4,0,0,5,6,6,7,8,9,9,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,56,56,57,58]]
noncomputable def R3U32bill := fuse 7 5 R3U32K1.direct R3U32K0.direct Fine2.v11 Fine0.v11 2634508988961254941082407675596288694982630774812008494031203336963265056634400807764007660565381294877173607140394270720000000 589575570561086413861418436257278373518703114483951386776658629957043939411693341369960439847020764384460800000 1 R3U32part
namespace R2U16K1
open Pair54.Fold.R2U16K1
noncomputable def direct := finish 7 7 (layer 7 7 env gs tags arms)
end R2U16K1
namespace R2U16K0
open Pair54.Fold.R2U16K0
noncomputable def direct := finish 7 7 (layer 7 7 env gs tags arms)
end R2U16K0
def R2U16part : Rows := [[30,28,24,21,20,18,15,14,11,10,1,1,10,10,11,12,12,13,14,0,0,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,34,35,36,37,38,38,39,40,41,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59],[33,29,26,23,20,16,14,11,11,11,12,13,13,14,0,0,15,16,16,17,18,19,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,33,34,35,36,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60,61,62,63],[29,24,18,0,10,9,8,9,1,1,10,11,11,12,13,14,14,0,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60,61],[23,17,13,9,6,6,6,7,8,8,9,1,1,10,11,12,12,13,14,14,0,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,39,40,41,42,43,43,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60],[19,14,1,2,5,5,2,6,6,7,8,8,9,1,10,10,11,12,12,13,14,0,0,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58],[16,11,7,4,4,4,5,2,2,6,7,7,8,9,1,1,10,11,11,12,13,14,14,0,15,16,16,17,18,19,19,20,21,22,22,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57],[0,1,2,3,3,3,4,5,5,2,6,7,7,8,9,9,1,10,11,11,12,13,14,14,0,15,16,16,17,18,19,19,20,21,22,22,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57]]
noncomputable def R2U16bill := fuse 7 7 R2U16K1.direct R2U16K0.direct Fine2.v12 Fine0.v12 18788340662190665823115844774314696219005460391266558965658327772257672200916867547709591987078149624255479808 273406340597876490546562778389702670669146178861651554553221325801244124899921990402939147127881728 7 R2U16part
namespace R3U16K1
open Pair54.Fold.R3U16K1
noncomputable def direct := finish 7 5 (lastStep 7 (layer 7 4 env gs tags arms) last coef)
end R3U16K1
namespace R3U16K0
open Pair54.Fold.R3U16K0
noncomputable def direct := finish 7 5 (lastStep 7 (layer 7 4 env gs tags arms) last coef)
end R3U16K0
def R3U16part : Rows := [[21,15,10,11,7,5,5,0,5,6,6,7,8,8,9,10,10,11,12,13,13,14,15,16,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,28,28,29,30,31,31,32,33,34,34,35,36,37,38,38,39,40,41,41,42,43,44,45,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58],[21,17,14,9,7,7,7,8,9,9,10,11,11,12,13,13,14,15,15,16,17,18,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60,61,62],[14,9,0,4,0,5,5,6,7,7,8,9,10,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,58,58,59,60,61],[8,4,2,3,3,4,0,0,5,6,6,7,8,9,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,34,34,35,36,37,37,38,39,40,41,41,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59],[0,1,1,1,2,3,4,4,0,5,5,6,7,7,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58]]
noncomputable def R3U16bill := fuse 7 5 R3U16K1.direct R3U16K0.direct Fine2.v11 Fine0.v11 20582101476259804227206309965596005429551802928218816359618776070025508254956256310656309848167041366227918805784330240000000 4606059145008487608292331533259987293114868081905870209192645546539405776653854229452815936304849721753600000 1 R3U16part

-- Keep the expanded suffix rows common to all three routes at each depth.
private theorem losses2 :
    (equalCells R2U64bill r2q7loss1 &&
     equalCells R2U32bill r1q7loss1 &&
     equalCells R2U16bill r0q7loss1) = true := by
  simp only [R2U64bill, R2U32bill, R2U16bill, Column.fuse_eq,
    R2U64K0.direct, R2U64K1.direct, R2U32K0.direct, R2U32K1.direct, R2U16K0.direct, R2U16K1.direct,
    Column.layerR2U64K0, Column.layerR2U64K1, Column.layerR2U32K0,
    Column.layerR2U32K1, Column.layerR2U16K0, Column.layerR2U16K1]
  decide +kernel
theorem R2U64loss : equalCells R2U64bill r2q7loss1 = true := by
  have h := losses2
  simp only [Bool.and_eq_true] at h
  exact h.1.1
theorem R2U32loss : equalCells R2U32bill r1q7loss1 = true := by
  have h := losses2
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem R2U16loss : equalCells R2U16bill r0q7loss1 = true := by
  have h := losses2
  simp only [Bool.and_eq_true] at h
  exact h.2

private theorem losses3 :
    (equalCells R3U64bill r2q7loss2 &&
     equalCells R3U32bill r1q7loss2 &&
     equalCells R3U16bill r0q7loss2) = true := by
  simp only [R3U64bill, R3U32bill, R3U16bill, Column.fuse_eq,
    R3U64K0.direct, R3U64K1.direct, R3U32K0.direct, R3U32K1.direct, R3U16K0.direct, R3U16K1.direct,
    Column.layerR3U64K0, Column.layerR3U64K1, Column.layerR3U32K0,
    Column.layerR3U32K1, Column.layerR3U16K0, Column.layerR3U16K1, Column.finalRows_eq]
  decide +kernel
theorem R3U64loss : equalCells R3U64bill r2q7loss2 = true := by
  have h := losses3
  simp only [Bool.and_eq_true] at h
  exact h.1.1
theorem R3U32loss : equalCells R3U32bill r1q7loss2 = true := by
  have h := losses3
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem R3U16loss : equalCells R3U16bill r0q7loss2 = true := by
  have h := losses3
  simp only [Bool.and_eq_true] at h
  exact h.2
end Pair54.Stripe.Q7
