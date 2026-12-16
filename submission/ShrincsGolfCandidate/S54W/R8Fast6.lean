-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.R8Fast8
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Stripe.Q6
open Flow Fold Clip Header
namespace Fine2
noncomputable def law : Rows := Packed.Fine2law
noncomputable def base : Rows := Packed.Fine2base
run_cmd stages 6 7 79 12 (Packed.expand 0 384 8 Packed.Fine2lawinput) (Packed.expand 0 384 8 Packed.Fine2baseinput)
theorem initOK : same (cells 6 7 fun a b _ => atH base a b 0) v0 = true := by decide +kernel
private theorem through6 :
    (same (Stripe.step 6 7 79 law v0) v1 &&
     same (Stripe.step 6 7 79 law v1) v2 &&
     same (Stripe.step 6 7 79 law v2) v3 &&
     same (Stripe.step 6 7 79 law v3) v4 &&
     same (Stripe.step 6 7 79 law v4) v5 &&
     same (Stripe.step 6 7 79 law v5) v6) = true := by
  simp only [Column.applyRows_eq, law, Column.Fine2Law_eq]
  decide +kernel
theorem m1 : same (Stripe.step 6 7 79 law v0) v1 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1
theorem m2 : same (Stripe.step 6 7 79 law v1) v2 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.2
theorem m3 : same (Stripe.step 6 7 79 law v2) v3 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.2
theorem m4 : same (Stripe.step 6 7 79 law v3) v4 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2
theorem m5 : same (Stripe.step 6 7 79 law v4) v5 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem m6 : same (Stripe.step 6 7 79 law v5) v6 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.2
private theorem through12 :
    (same (Stripe.step 6 7 79 law v6) v7 &&
     same (Stripe.step 6 7 79 law v7) v8 &&
     same (Stripe.step 6 7 79 law v8) v9 &&
     same (Stripe.step 6 7 79 law v9) v10 &&
     same (Stripe.step 6 7 79 law v10) v11 &&
     same (Stripe.step 6 7 79 law v11) v12) = true := by
  simp only [Column.applyRows_eq, law, Column.Fine2Law_eq]
  decide +kernel
theorem m7 : same (Stripe.step 6 7 79 law v6) v7 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1
theorem m8 : same (Stripe.step 6 7 79 law v7) v8 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.2
theorem m9 : same (Stripe.step 6 7 79 law v8) v9 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.2
theorem m10 : same (Stripe.step 6 7 79 law v9) v10 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2
theorem m11 : same (Stripe.step 6 7 79 law v10) v11 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem m12 : same (Stripe.step 6 7 79 law v11) v12 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.2
end Fine2
namespace Fine1
noncomputable def law : Rows := Packed.Fine1law
noncomputable def base : Rows := Packed.Fine1base
run_cmd stages 6 7 79 12 (Packed.expand 0 384 8 Packed.Fine1lawinput) (Packed.expand 0 384 8 Packed.Fine1baseinput)
theorem initOK : same (cells 6 7 fun a b _ => atH base a b 0) v0 = true := by decide +kernel
private theorem through6 :
    (same (Stripe.step 6 7 79 law v0) v1 &&
     same (Stripe.step 6 7 79 law v1) v2 &&
     same (Stripe.step 6 7 79 law v2) v3 &&
     same (Stripe.step 6 7 79 law v3) v4 &&
     same (Stripe.step 6 7 79 law v4) v5 &&
     same (Stripe.step 6 7 79 law v5) v6) = true := by
  simp only [Column.applyRows_eq, law, Column.Fine1Law_eq]
  decide +kernel
theorem m1 : same (Stripe.step 6 7 79 law v0) v1 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1
theorem m2 : same (Stripe.step 6 7 79 law v1) v2 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.2
theorem m3 : same (Stripe.step 6 7 79 law v2) v3 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.2
theorem m4 : same (Stripe.step 6 7 79 law v3) v4 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2
theorem m5 : same (Stripe.step 6 7 79 law v4) v5 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem m6 : same (Stripe.step 6 7 79 law v5) v6 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.2
private theorem through12 :
    (same (Stripe.step 6 7 79 law v6) v7 &&
     same (Stripe.step 6 7 79 law v7) v8 &&
     same (Stripe.step 6 7 79 law v8) v9 &&
     same (Stripe.step 6 7 79 law v9) v10 &&
     same (Stripe.step 6 7 79 law v10) v11 &&
     same (Stripe.step 6 7 79 law v11) v12) = true := by
  simp only [Column.applyRows_eq, law, Column.Fine1Law_eq]
  decide +kernel
theorem m7 : same (Stripe.step 6 7 79 law v6) v7 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1
theorem m8 : same (Stripe.step 6 7 79 law v7) v8 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.2
theorem m9 : same (Stripe.step 6 7 79 law v8) v9 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.2
theorem m10 : same (Stripe.step 6 7 79 law v9) v10 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2
theorem m11 : same (Stripe.step 6 7 79 law v10) v11 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem m12 : same (Stripe.step 6 7 79 law v11) v12 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.2
end Fine1
namespace Fine0
noncomputable def law : Rows := Packed.Fine0law
noncomputable def base : Rows := Packed.Fine0base
run_cmd stages 6 7 79 12 (Packed.expand 0 384 8 Packed.Fine0lawinput) (Packed.expand 0 384 8 Packed.Fine0baseinput)
theorem initOK : same (cells 6 7 fun a b _ => atH base a b 0) v0 = true := by decide +kernel
private theorem through6 :
    (same (Stripe.step 6 7 79 law v0) v1 &&
     same (Stripe.step 6 7 79 law v1) v2 &&
     same (Stripe.step 6 7 79 law v2) v3 &&
     same (Stripe.step 6 7 79 law v3) v4 &&
     same (Stripe.step 6 7 79 law v4) v5 &&
     same (Stripe.step 6 7 79 law v5) v6) = true := by
  simp only [Column.applyRows_eq, law, Column.Fine0Law_eq]
  decide +kernel
theorem m1 : same (Stripe.step 6 7 79 law v0) v1 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1
theorem m2 : same (Stripe.step 6 7 79 law v1) v2 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.2
theorem m3 : same (Stripe.step 6 7 79 law v2) v3 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.2
theorem m4 : same (Stripe.step 6 7 79 law v3) v4 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2
theorem m5 : same (Stripe.step 6 7 79 law v4) v5 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem m6 : same (Stripe.step 6 7 79 law v5) v6 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.2
private theorem through12 :
    (same (Stripe.step 6 7 79 law v6) v7 &&
     same (Stripe.step 6 7 79 law v7) v8 &&
     same (Stripe.step 6 7 79 law v8) v9 &&
     same (Stripe.step 6 7 79 law v9) v10 &&
     same (Stripe.step 6 7 79 law v10) v11 &&
     same (Stripe.step 6 7 79 law v11) v12) = true := by
  simp only [Column.applyRows_eq, law, Column.Fine0Law_eq]
  decide +kernel
theorem m7 : same (Stripe.step 6 7 79 law v6) v7 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1
theorem m8 : same (Stripe.step 6 7 79 law v7) v8 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.2
theorem m9 : same (Stripe.step 6 7 79 law v8) v9 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.2
theorem m10 : same (Stripe.step 6 7 79 law v9) v10 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2
theorem m11 : same (Stripe.step 6 7 79 law v10) v11 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem m12 : same (Stripe.step 6 7 79 law v11) v12 = true := by
  have h := through12
  simp only [Bool.and_eq_true] at h
  exact h.2
end Fine0
namespace Fork2
noncomputable def law : Rows := Packed.Fork2law
noncomputable def base : Rows := Packed.Fork2base
run_cmd stages 6 5 28 11 (Packed.expand 0 384 8 Packed.Fork2lawinput) (Packed.expand 0 384 8 Packed.Fork2baseinput)
theorem initOK : same (cells 6 5 fun a b _ => atH base a b 0) v0 = true := by decide +kernel
private theorem through6 :
    (same (Stripe.step 6 5 28 law v0) v1 &&
     same (Stripe.step 6 5 28 law v1) v2 &&
     same (Stripe.step 6 5 28 law v2) v3 &&
     same (Stripe.step 6 5 28 law v3) v4 &&
     same (Stripe.step 6 5 28 law v4) v5 &&
     same (Stripe.step 6 5 28 law v5) v6) = true := by
  simp only [Column.applyRows_eq, law, Column.Fork2Law_eq]
  decide +kernel
theorem m1 : same (Stripe.step 6 5 28 law v0) v1 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1
theorem m2 : same (Stripe.step 6 5 28 law v1) v2 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.2
theorem m3 : same (Stripe.step 6 5 28 law v2) v3 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.2
theorem m4 : same (Stripe.step 6 5 28 law v3) v4 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2
theorem m5 : same (Stripe.step 6 5 28 law v4) v5 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem m6 : same (Stripe.step 6 5 28 law v5) v6 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.2
private theorem through11 :
    (same (Stripe.step 6 5 28 law v6) v7 &&
     same (Stripe.step 6 5 28 law v7) v8 &&
     same (Stripe.step 6 5 28 law v8) v9 &&
     same (Stripe.step 6 5 28 law v9) v10 &&
     same (Stripe.step 6 5 28 law v10) v11) = true := by
  simp only [Column.applyRows_eq, law, Column.Fork2Law_eq]
  decide +kernel
theorem m7 : same (Stripe.step 6 5 28 law v6) v7 = true := by
  have h := through11
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1
theorem m8 : same (Stripe.step 6 5 28 law v7) v8 = true := by
  have h := through11
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.2
theorem m9 : same (Stripe.step 6 5 28 law v8) v9 = true := by
  have h := through11
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2
theorem m10 : same (Stripe.step 6 5 28 law v9) v10 = true := by
  have h := through11
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem m11 : same (Stripe.step 6 5 28 law v10) v11 = true := by
  have h := through11
  simp only [Bool.and_eq_true] at h
  exact h.2
end Fork2
namespace Fork0
noncomputable def law : Rows := Packed.Fork0law
noncomputable def base : Rows := Packed.Fork0base
run_cmd stages 6 5 28 11 (Packed.expand 0 384 8 Packed.Fork0lawinput) (Packed.expand 0 384 8 Packed.Fork0baseinput)
theorem initOK : same (cells 6 5 fun a b _ => atH base a b 0) v0 = true := by decide +kernel
private theorem through6 :
    (same (Stripe.step 6 5 28 law v0) v1 &&
     same (Stripe.step 6 5 28 law v1) v2 &&
     same (Stripe.step 6 5 28 law v2) v3 &&
     same (Stripe.step 6 5 28 law v3) v4 &&
     same (Stripe.step 6 5 28 law v4) v5 &&
     same (Stripe.step 6 5 28 law v5) v6) = true := by
  simp only [Column.applyRows_eq, law, Column.Fork0Law_eq]
  decide +kernel
theorem m1 : same (Stripe.step 6 5 28 law v0) v1 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1
theorem m2 : same (Stripe.step 6 5 28 law v1) v2 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.2
theorem m3 : same (Stripe.step 6 5 28 law v2) v3 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.2
theorem m4 : same (Stripe.step 6 5 28 law v3) v4 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2
theorem m5 : same (Stripe.step 6 5 28 law v4) v5 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem m6 : same (Stripe.step 6 5 28 law v5) v6 = true := by
  have h := through6
  simp only [Bool.and_eq_true] at h
  exact h.2
private theorem through11 :
    (same (Stripe.step 6 5 28 law v6) v7 &&
     same (Stripe.step 6 5 28 law v7) v8 &&
     same (Stripe.step 6 5 28 law v8) v9 &&
     same (Stripe.step 6 5 28 law v9) v10 &&
     same (Stripe.step 6 5 28 law v10) v11) = true := by
  simp only [Column.applyRows_eq, law, Column.Fork0Law_eq]
  decide +kernel
theorem m7 : same (Stripe.step 6 5 28 law v6) v7 = true := by
  have h := through11
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1
theorem m8 : same (Stripe.step 6 5 28 law v7) v8 = true := by
  have h := through11
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.2
theorem m9 : same (Stripe.step 6 5 28 law v8) v9 = true := by
  have h := through11
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2
theorem m10 : same (Stripe.step 6 5 28 law v9) v10 = true := by
  have h := through11
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem m11 : same (Stripe.step 6 5 28 law v10) v11 = true := by
  have h := through11
  simp only [Bool.and_eq_true] at h
  exact h.2
end Fork0
namespace Fine2
noncomputable def a0 : Rows := Stripe.Fine2a0
noncomputable def a1 : Rows := Stripe.Fine2a1
noncomputable def a2 : Rows := Stripe.Fine2a2
noncomputable def a3 : Rows := Stripe.Fine2a3
noncomputable def val2 := collapse 6 79 (startFast 6 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 6 79 (startFast 6 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 6 79 (startFast 6 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine2
namespace Fine0
noncomputable def a0 : Rows := Stripe.Fine0a0
noncomputable def a1 : Rows := Stripe.Fine0a1
noncomputable def a2 : Rows := Stripe.Fine0a2
noncomputable def a3 : Rows := Stripe.Fine0a3
noncomputable def val2 := collapse 6 79 (startFast 6 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 6 79 (startFast 6 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 6 79 (startFast 6 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine0
namespace Fine1
noncomputable def a0 : Rows := Stripe.Fine1a0
noncomputable def a1 : Rows := Stripe.Fine1a1
noncomputable def a2 : Rows := Stripe.Fine1a2
noncomputable def a3 : Rows := Stripe.Fine1a3
noncomputable def val2 := collapse 6 79 (startFast 6 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 6 79 (startFast 6 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 6 79 (startFast 6 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine1
namespace Fork2
noncomputable def a0 : Rows := Stripe.Fork2a0
noncomputable def a1 : Rows := Stripe.Fork2a1
noncomputable def a2 : Rows := Stripe.Fork2a2
noncomputable def a3 : Rows := Stripe.Fork2a3
noncomputable def val2 := collapse 6 28 (startFast 6 5 (mask 28) 1 1 30 32 v11 a0 a3 a3)
noncomputable def val1 := collapse 6 28 (startFast 6 5 (mask 28) 2 0 30 32 v11 a0 a3 a3)
noncomputable def val0 := collapse 6 28 (startFast 6 5 (mask 28) 4 0 28 32 v11 a0 a1 a2)
end Fork2
namespace Fork0
noncomputable def a0 : Rows := Stripe.Fork0a0
noncomputable def a1 : Rows := Stripe.Fork0a1
noncomputable def a2 : Rows := Stripe.Fork0a2
noncomputable def a3 : Rows := Stripe.Fork0a3
noncomputable def val2 := collapse 6 28 (startFast 6 5 (mask 28) 1 1 30 32 v11 a0 a3 a3)
noncomputable def val1 := collapse 6 28 (startFast 6 5 (mask 28) 2 0 30 32 v11 a0 a3 a3)
noncomputable def val0 := collapse 6 28 (startFast 6 5 (mask 28) 4 0 28 32 v11 a0 a1 a2)
end Fork0
private theorem routesPoint2 :
    ((verifyFine Fine2.val2 2 r2q6bins && verifyFine Fine2.val1 2 r1q6bins) &&
     verifyFine Fine2.val0 2 r0q6bins) = true := by
  simp only [Fine2.val2, Fine2.val1, Column.startFast_eq, Fine2.val0]
  decide +kernel
theorem bothpoint2 : (verifyFine Fine2.val2 2 r2q6bins && verifyFine Fine2.val1 2 r1q6bins) = true :=
  (Bool.and_eq_true_iff.mp routesPoint2).1
theorem point22 : verifyFine Fine2.val2 2 r2q6bins = true := (Bool.and_eq_true_iff.mp bothpoint2).1
theorem point12 : verifyFine Fine2.val1 2 r1q6bins = true := (Bool.and_eq_true_iff.mp bothpoint2).2

private theorem routesPoint0 :
    ((verifyFine Fine0.val2 0 r2q6bins && verifyFine Fine0.val1 0 r1q6bins) &&
     verifyFine Fine0.val0 0 r0q6bins) = true := by
  simp only [Fine0.val2, Fine0.val1, Column.startFast_eq, Fine0.val0]
  decide +kernel
theorem bothpoint0 : (verifyFine Fine0.val2 0 r2q6bins && verifyFine Fine0.val1 0 r1q6bins) = true :=
  (Bool.and_eq_true_iff.mp routesPoint0).1
theorem point20 : verifyFine Fine0.val2 0 r2q6bins = true := (Bool.and_eq_true_iff.mp bothpoint0).1
theorem point10 : verifyFine Fine0.val1 0 r1q6bins = true := (Bool.and_eq_true_iff.mp bothpoint0).2

private theorem routesPoint1 :
    ((verifyFine Fine1.val2 1 r2q6bins && verifyFine Fine1.val1 1 r1q6bins) &&
     verifyFine Fine1.val0 1 r0q6bins) = true := by
  simp only [Fine1.val2, Fine1.val1, Column.startFast_eq, Fine1.val0]
  decide +kernel
theorem bothpoint1 : (verifyFine Fine1.val2 1 r2q6bins && verifyFine Fine1.val1 1 r1q6bins) = true :=
  (Bool.and_eq_true_iff.mp routesPoint1).1
theorem point21 : verifyFine Fine1.val2 1 r2q6bins = true := (Bool.and_eq_true_iff.mp bothpoint1).1
theorem point11 : verifyFine Fine1.val1 1 r1q6bins = true := (Bool.and_eq_true_iff.mp bothpoint1).2

private theorem routesFork :
    ((verifyFork Fork0.val2 Fork2.val2 [0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] r2q6loss0 && verifyFork Fork0.val1 Fork2.val1 [0,0,0,0,0,0,1,2,3,4,5,1,6,0,7,8,9,10,11,12,13,14,15,16,17,18,19,20] r1q6loss0) &&
     verifyFork Fork0.val0 Fork2.val0 [0,0,0,0,0,0,1,2,3,1,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] r0q6loss0) = true := by
  simp only [Fork0.val2, Fork2.val2, Fork0.val1, Fork2.val1,
    Column.startFast_eq, Fork0.val0, Fork2.val0]
  decide +kernel
theorem bothfork : (verifyFork Fork0.val2 Fork2.val2 [0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] r2q6loss0 && verifyFork Fork0.val1 Fork2.val1 [0,0,0,0,0,0,1,2,3,4,5,1,6,0,7,8,9,10,11,12,13,14,15,16,17,18,19,20] r1q6loss0) = true :=
  (Bool.and_eq_true_iff.mp routesFork).1
theorem fork2 : verifyFork Fork0.val2 Fork2.val2 [0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] r2q6loss0 = true := (Bool.and_eq_true_iff.mp bothfork).1
theorem fork1 : verifyFork Fork0.val1 Fork2.val1 [0,0,0,0,0,0,1,2,3,4,5,1,6,0,7,8,9,10,11,12,13,14,15,16,17,18,19,20] r1q6loss0 = true := (Bool.and_eq_true_iff.mp bothfork).2





theorem point02 : verifyFine Fine2.val0 2 r0q6bins = true :=
  (Bool.and_eq_true_iff.mp routesPoint2).2
theorem point00 : verifyFine Fine0.val0 0 r0q6bins = true :=
  (Bool.and_eq_true_iff.mp routesPoint0).2
theorem point01 : verifyFine Fine1.val0 1 r0q6bins = true :=
  (Bool.and_eq_true_iff.mp routesPoint1).2
theorem fork0 : verifyFork Fork0.val0 Fork2.val0 [0,0,0,0,0,0,1,2,3,1,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] r0q6loss0 = true :=
  (Bool.and_eq_true_iff.mp routesFork).2
open Flow Clip
namespace R2U64K1
open Pair54.Fold.R2U64K1
noncomputable def direct := finish 6 7 (layer 6 7 env gs tags arms)
end R2U64K1
namespace R2U64K0
open Pair54.Fold.R2U64K0
noncomputable def direct := finish 6 7 (layer 6 7 env gs tags arms)
end R2U64K0
def R2U64part : Rows := [[30,25,24,22,19,19,0,15,1,11,9,9,9,10,11,11,12,13,1,1,14,15,15,16,17,0,0,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,53,54,55,56,57,57],[33,31,27,25,21,18,15,13,11,11,12,12,13,1,1,14,15,15,16,17,17,0,18,19,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,47,48,49,50,51,51,52,53,54,55,56,56,57,58,59,60,60,61],[31,25,19,16,12,9,8,8,2,9,9,10,11,12,12,13,1,1,14,15,16,16,17,0,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60],[24,19,14,10,7,6,6,7,7,8,2,2,9,10,11,11,12,13,13,1,14,15,15,16,17,0,0,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58],[20,16,11,7,5,5,3,6,6,7,8,8,2,9,9,10,11,12,12,13,1,14,14,15,16,17,17,0,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,36,36,37,38,39,39,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57],[0,1,2,3,4,4,5,3,3,6,7,7,8,2,9,9,10,11,11,12,13,1,1,14,15,16,16,17,0,18,18,19,20,21,21,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
noncomputable def R2U64bill := fuse 6 7 R2U64K1.direct R2U64K0.direct Fine2.v12 Fine0.v12 18788340662190665823115844774314696219005460391266558965658327772257672200916867547709591987078149624255479808 273406340597876490546562778389702670669146178861651554553221325801244124899921990402939147127881728 30 R2U64part
namespace R3U64K1
open Pair54.Fold.R3U64K1
noncomputable def direct := finish 6 5 (lastStep 6 (layer 6 4 env gs tags arms) last coef)
end R3U64K1
namespace R3U64K0
open Pair54.Fold.R3U64K0
noncomputable def direct := finish 6 5 (lastStep 6 (layer 6 4 env gs tags arms) last coef)
end R3U64K0
def R3U64part : Rows := [[20,15,12,12,8,0,6,5,5,6,7,7,0,8,8,9,10,10,11,12,13,13,14,15,16,16,17,18,18,19,20,21,21,22,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,38,39,40,41,42,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57],[22,17,17,12,8,0,0,8,9,9,10,10,11,12,12,13,14,15,15,16,17,17,18,19,20,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60,61,62],[17,11,7,4,5,6,6,7,0,0,8,9,9,10,11,12,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60,61],[11,6,1,3,3,4,5,5,6,7,7,0,8,8,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59],[0,1,2,2,1,3,3,4,5,5,6,7,0,0,8,9,9,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58]]
noncomputable def R3U64bill := fuse 6 5 R3U64K1.direct R3U64K0.direct Fine2.v11 Fine0.v11 2572762684532475528400788745699500678693975366027352044952347008753188531869532038832038731020880170778489850723041280000000 575757393126060951036541441657498411639358510238233776149080693317425722081731778681601992038106215219200000 1 R3U64part
namespace R2U32K1
open Pair54.Fold.R2U32K1
noncomputable def direct := finish 6 7 (layer 6 7 env gs tags arms)
end R2U32K1
namespace R2U32K0
open Pair54.Fold.R2U32K0
noncomputable def direct := finish 6 7 (layer 6 7 env gs tags arms)
end R2U32K0
def R2U32part : Rows := [[32,26,25,24,21,20,19,16,15,13,10,11,11,11,12,13,13,1,14,15,15,16,17,17,18,0,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,34,35,36,37,38,38,39,40,41,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59],[34,32,28,26,22,19,17,1,12,12,13,13,1,14,14,15,16,16,17,18,18,0,19,20,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,48,49,50,51,52,53,53,54,55,56,57,57,58,59,60,61,61,62],[32,26,20,16,13,10,9,9,2,10,10,11,12,12,13,1,1,14,15,16,16,17,18,0,0,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,44,45,46,47,48,48,49,50,51,52,53,53,54,55,56,57,57,58,59,60,61],[25,19,15,11,8,6,7,7,8,9,9,2,10,10,11,12,13,13,1,14,14,15,16,17,17,18,0,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59],[21,16,11,8,3,3,3,6,7,7,8,9,9,2,10,11,11,12,13,13,1,14,15,15,16,17,18,18,0,19,20,20,21,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58],[0,1,2,3,4,5,5,3,6,6,7,8,8,9,2,10,10,11,12,13,13,1,14,15,15,16,17,18,18,0,19,20,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,50,50,51,52,53,54,54,55,56,57],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
noncomputable def R2U32bill := fuse 6 7 R2U32K1.direct R2U32K0.direct Fine2.v12 Fine0.v12 293567822846729153486185074598667128421960318613539983838411371441526128139326055432962374798096087878991872 4271974071841820164790043412339104229205409044713305539894083215644439451561281100045924173873152 15 R2U32part
namespace R3U32K1
open Pair54.Fold.R3U32K1
noncomputable def direct := finish 6 5 (lastStep 6 (layer 6 4 env gs tags arms) last coef)
end R3U32K1
namespace R3U32K0
open Pair54.Fold.R3U32K0
noncomputable def direct := finish 6 5 (lastStep 6 (layer 6 4 env gs tags arms) last coef)
end R3U32K0
def R3U32part : Rows := [[21,16,13,13,9,0,6,5,6,7,7,0,8,8,9,10,10,11,12,13,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,31,31,32,33,34,34,35,36,37,38,38,39,40,41,41,42,43,44,45,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58],[23,18,18,13,9,0,8,8,9,10,10,11,12,12,13,14,14,15,16,16,17,18,19,19,20,21,22,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,57,57,58,59,60,61,61,62],[17,12,7,5,5,6,7,7,0,8,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,55,55,56,57,58,59,59,60,61],[11,6,3,3,3,4,5,5,6,7,0,0,8,9,9,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59],[0,1,2,1,1,3,4,4,5,6,6,7,0,0,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58]]
noncomputable def R3U32bill := fuse 6 5 R3U32K1.direct R3U32K0.direct Fine2.v11 Fine0.v11 40199416945819930131262324151554698104593365094177375702380422011768570810461438106750605172201252668413903917547520000000 8996209267594702359945960025898412681864976722472402752329385833084776907527059041900031125595409612800000 1 R3U32part
namespace R2U16K1
open Pair54.Fold.R2U16K1
noncomputable def direct := finish 6 7 (layer 6 7 env gs tags arms)
end R2U16K1
namespace R2U16K0
open Pair54.Fold.R2U16K0
noncomputable def direct := finish 6 7 (layer 6 7 env gs tags arms)
end R2U16K0
def R2U16part : Rows := [[32,26,25,23,20,20,19,16,14,12,10,10,10,11,12,12,13,1,1,14,15,16,16,17,18,0,0,19,20,21,21,22,23,23,24,25,26,27,27,28,29,30,30,31,32,33,33,34,35,36,36,37,38,39,40,40,41,42,43,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58],[35,32,28,26,22,20,17,14,13,12,13,1,1,14,15,15,16,17,17,18,0,0,19,20,21,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,32,33,34,35,35,36,37,38,38,39,40,41,42,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,58,58,59,60,61,62,62],[32,26,20,17,13,10,2,9,9,10,11,11,12,13,13,1,14,15,15,16,17,17,18,0,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60,61],[25,19,15,11,8,6,7,7,8,2,2,9,10,10,11,12,13,13,1,14,15,15,16,17,18,18,0,19,20,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59],[21,16,11,8,3,3,3,6,7,7,8,2,2,9,10,11,11,12,13,13,1,14,15,15,16,17,18,18,0,19,20,20,21,22,23,23,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58],[0,1,2,3,4,5,5,3,6,6,7,8,8,2,9,10,10,11,12,12,13,1,14,14,15,16,17,17,18,0,19,19,20,21,22,22,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
noncomputable def R2U16bill := fuse 6 7 R2U16K1.direct R2U16K0.direct Fine2.v12 Fine0.v12 4586997231980143023221641790604173881593129978336562247475177678773845752176969616140037106220251373109248 66749594872528440074844428317798503581334516323645399060845050244444366430645017188217565216768 7 R2U16part
namespace R3U16K1
open Pair54.Fold.R3U16K1
noncomputable def direct := finish 6 5 (lastStep 6 (layer 6 4 env gs tags arms) last coef)
end R3U16K1
namespace R3U16K0
open Pair54.Fold.R3U16K0
noncomputable def direct := finish 6 5 (lastStep 6 (layer 6 4 env gs tags arms) last coef)
end R3U16K0
def R3U16part : Rows := [[22,17,14,14,10,8,0,7,7,0,0,8,9,9,10,11,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,38,39,40,41,41,42,43,44,45,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59],[24,18,18,14,10,8,9,9,10,10,11,12,12,13,14,14,15,16,16,17,18,19,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,33,34,35,36,36,37,38,39,40,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,56,56,57,58,59,60,60,61,62,63],[18,12,0,5,6,6,7,0,0,8,9,10,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60,61,61],[11,7,1,1,4,4,5,6,6,7,0,8,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60],[0,1,2,3,1,1,4,5,5,6,7,7,0,8,9,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58]]
noncomputable def R3U16bill := fuse 6 5 R3U16K1.direct R3U16K0.direct Fine2.v11 Fine0.v11 628115889778436408300973814868042157884271329596521495349694093933883918913459970417978205815644572943967248711680000000 140565769806167224374155625404662698154140261288631293005146653641949639180110297529687986337428275200000 1 R3U16part

-- Keep the expanded suffix rows common to all three routes at each depth.
private theorem losses2 :
    (equalCells R2U64bill r2q6loss1 &&
     equalCells R2U32bill r1q6loss1 &&
     equalCells R2U16bill r0q6loss1) = true := by
  simp only [R2U64bill, R2U32bill, R2U16bill, Column.fuse_eq,
    R2U64K0.direct, R2U64K1.direct, R2U32K0.direct, R2U32K1.direct, R2U16K0.direct, R2U16K1.direct,
    Column.layerR2U64K0, Column.layerR2U64K1, Column.layerR2U32K0,
    Column.layerR2U32K1, Column.layerR2U16K0, Column.layerR2U16K1]
  decide +kernel
theorem R2U64loss : equalCells R2U64bill r2q6loss1 = true := by
  have h := losses2
  simp only [Bool.and_eq_true] at h
  exact h.1.1
theorem R2U32loss : equalCells R2U32bill r1q6loss1 = true := by
  have h := losses2
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem R2U16loss : equalCells R2U16bill r0q6loss1 = true := by
  have h := losses2
  simp only [Bool.and_eq_true] at h
  exact h.2

private theorem losses3 :
    (equalCells R3U64bill r2q6loss2 &&
     equalCells R3U32bill r1q6loss2 &&
     equalCells R3U16bill r0q6loss2) = true := by
  simp only [R3U64bill, R3U32bill, R3U16bill, Column.fuse_eq,
    R3U64K0.direct, R3U64K1.direct, R3U32K0.direct, R3U32K1.direct, R3U16K0.direct, R3U16K1.direct,
    Column.layerR3U64K0, Column.layerR3U64K1, Column.layerR3U32K0,
    Column.layerR3U32K1, Column.layerR3U16K0, Column.layerR3U16K1, Column.finalRows_eq]
  decide +kernel
theorem R3U64loss : equalCells R3U64bill r2q6loss2 = true := by
  have h := losses3
  simp only [Bool.and_eq_true] at h
  exact h.1.1
theorem R3U32loss : equalCells R3U32bill r1q6loss2 = true := by
  have h := losses3
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem R3U16loss : equalCells R3U16bill r0q6loss2 = true := by
  have h := losses3
  simp only [Bool.and_eq_true] at h
  exact h.2
end Pair54.Stripe.Q6
