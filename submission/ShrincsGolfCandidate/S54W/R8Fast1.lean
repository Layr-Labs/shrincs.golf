-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Modified 2026-12-21 (Yukon, M4: Stripe Fine checkpoints v0..v11 of this level no longer stored as literals; v0→v12 checked in one twelve-step kernel evaluation; proof-only; ours)
import ShrincsGolfCandidate.S54W.Decoded7
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Stripe.Q1
open Flow Fold Clip Header
namespace Fine2
noncomputable def law : Rows := Packed.Fine2law
noncomputable def base : Rows := Packed.Fine2base
noncomputable def v0 : Rows := cells 1 7 fun a b _ => atH base a b 0
run_cmd checkpointRows 1 7 79 12 (Packed.expand 0 384 8 Packed.Fine2lawinput) (Packed.expand 0 384 8 Packed.Fine2baseinput)
theorem initOK : same (cells 1 7 fun a b _ => atH base a b 0) v0 = true := identicalRows _
theorem m1 : same (Stripe.step 1 7 79 law v0) v1 = true := identicalRows _
theorem m2 : same (Stripe.step 1 7 79 law v1) v2 = true := identicalRows _
theorem m3 : same (Stripe.step 1 7 79 law v2) v3 = true := identicalRows _
theorem m4 : same (Stripe.step 1 7 79 law v3) v4 = true := identicalRows _
theorem m5 : same (Stripe.step 1 7 79 law v4) v5 = true := identicalRows _
theorem m6 : same (Stripe.step 1 7 79 law v5) v6 = true := identicalRows _
theorem m7 : same (Stripe.step 1 7 79 law v6) v7 = true := identicalRows _
theorem m8 : same (Stripe.step 1 7 79 law v7) v8 = true := identicalRows _
theorem m9 : same (Stripe.step 1 7 79 law v8) v9 = true := identicalRows _
theorem m10 : same (Stripe.step 1 7 79 law v9) v10 = true := identicalRows _
theorem m11 : same (Stripe.step 1 7 79 law v10) v11 = true := identicalRows _
theorem m12 : same (Stripe.step 1 7 79 law v11) v12 = true := by decide +kernel
end Fine2
namespace Fine1
noncomputable def law : Rows := Packed.Fine1law
noncomputable def base : Rows := Packed.Fine1base
noncomputable def v0 : Rows := cells 1 7 fun a b _ => atH base a b 0
run_cmd checkpointRows 1 7 79 12 (Packed.expand 0 384 8 Packed.Fine1lawinput) (Packed.expand 0 384 8 Packed.Fine1baseinput)
theorem initOK : same (cells 1 7 fun a b _ => atH base a b 0) v0 = true := identicalRows _
theorem m1 : same (Stripe.step 1 7 79 law v0) v1 = true := identicalRows _
theorem m2 : same (Stripe.step 1 7 79 law v1) v2 = true := identicalRows _
theorem m3 : same (Stripe.step 1 7 79 law v2) v3 = true := identicalRows _
theorem m4 : same (Stripe.step 1 7 79 law v3) v4 = true := identicalRows _
theorem m5 : same (Stripe.step 1 7 79 law v4) v5 = true := identicalRows _
theorem m6 : same (Stripe.step 1 7 79 law v5) v6 = true := identicalRows _
theorem m7 : same (Stripe.step 1 7 79 law v6) v7 = true := identicalRows _
theorem m8 : same (Stripe.step 1 7 79 law v7) v8 = true := identicalRows _
theorem m9 : same (Stripe.step 1 7 79 law v8) v9 = true := identicalRows _
theorem m10 : same (Stripe.step 1 7 79 law v9) v10 = true := identicalRows _
theorem m11 : same (Stripe.step 1 7 79 law v10) v11 = true := identicalRows _
theorem m12 : same (Stripe.step 1 7 79 law v11) v12 = true := by decide +kernel
end Fine1
namespace Fine0
noncomputable def law : Rows := Packed.Fine0law
noncomputable def base : Rows := Packed.Fine0base
noncomputable def v0 : Rows := cells 1 7 fun a b _ => atH base a b 0
run_cmd checkpointRows 1 7 79 12 (Packed.expand 0 384 8 Packed.Fine0lawinput) (Packed.expand 0 384 8 Packed.Fine0baseinput)
theorem initOK : same (cells 1 7 fun a b _ => atH base a b 0) v0 = true := identicalRows _
theorem m1 : same (Stripe.step 1 7 79 law v0) v1 = true := identicalRows _
theorem m2 : same (Stripe.step 1 7 79 law v1) v2 = true := identicalRows _
theorem m3 : same (Stripe.step 1 7 79 law v2) v3 = true := identicalRows _
theorem m4 : same (Stripe.step 1 7 79 law v3) v4 = true := identicalRows _
theorem m5 : same (Stripe.step 1 7 79 law v4) v5 = true := identicalRows _
theorem m6 : same (Stripe.step 1 7 79 law v5) v6 = true := identicalRows _
theorem m7 : same (Stripe.step 1 7 79 law v6) v7 = true := identicalRows _
theorem m8 : same (Stripe.step 1 7 79 law v7) v8 = true := identicalRows _
theorem m9 : same (Stripe.step 1 7 79 law v8) v9 = true := identicalRows _
theorem m10 : same (Stripe.step 1 7 79 law v9) v10 = true := identicalRows _
theorem m11 : same (Stripe.step 1 7 79 law v10) v11 = true := identicalRows _
theorem m12 : same (Stripe.step 1 7 79 law v11) v12 = true := by decide +kernel
end Fine0
namespace Fine2
noncomputable def a0 : Rows := Stripe.Fine2a0
noncomputable def a1 : Rows := Stripe.Fine2a1
noncomputable def a2 : Rows := Stripe.Fine2a2
noncomputable def a3 : Rows := Stripe.Fine2a3
noncomputable def val2 := collapse 1 79 (startFast 1 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 1 79 (startFast 1 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 1 79 (startFast 1 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine2
namespace Fine1
noncomputable def a0 : Rows := Stripe.Fine1a0
noncomputable def a1 : Rows := Stripe.Fine1a1
noncomputable def a2 : Rows := Stripe.Fine1a2
noncomputable def a3 : Rows := Stripe.Fine1a3
noncomputable def val2 := collapse 1 79 (startFast 1 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 1 79 (startFast 1 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 1 79 (startFast 1 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine1
namespace Fine0
noncomputable def a0 : Rows := Stripe.Fine0a0
noncomputable def a1 : Rows := Stripe.Fine0a1
noncomputable def a2 : Rows := Stripe.Fine0a2
noncomputable def a3 : Rows := Stripe.Fine0a3
noncomputable def val2 := collapse 1 79 (startFast 1 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 1 79 (startFast 1 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 1 79 (startFast 1 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine0
theorem bothpoint2 : (verifyFine Fine2.val2 2 r2q1bins && verifyFine Fine2.val1 2 r1q1bins) = true := by decide +kernel
theorem point22 : verifyFine Fine2.val2 2 r2q1bins = true := (Bool.and_eq_true_iff.mp bothpoint2).1
theorem point12 : verifyFine Fine2.val1 2 r1q1bins = true := (Bool.and_eq_true_iff.mp bothpoint2).2
theorem bothpoint0 : (verifyFine Fine0.val2 0 r2q1bins && verifyFine Fine0.val1 0 r1q1bins) = true := by decide +kernel
theorem point20 : verifyFine Fine0.val2 0 r2q1bins = true := (Bool.and_eq_true_iff.mp bothpoint0).1
theorem point10 : verifyFine Fine0.val1 0 r1q1bins = true := (Bool.and_eq_true_iff.mp bothpoint0).2
theorem bothpoint1 : (verifyFine Fine1.val2 1 r2q1bins && verifyFine Fine1.val1 1 r1q1bins) = true := by decide +kernel
theorem point21 : verifyFine Fine1.val2 1 r2q1bins = true := (Bool.and_eq_true_iff.mp bothpoint1).1
theorem point11 : verifyFine Fine1.val1 1 r1q1bins = true := (Bool.and_eq_true_iff.mp bothpoint1).2
theorem point02 : verifyFine Fine2.val0 2 r0q1bins = true := by decide +kernel
theorem point00 : verifyFine Fine0.val0 0 r0q1bins = true := by decide +kernel
theorem point01 : verifyFine Fine1.val0 1 r0q1bins = true := by decide +kernel
end Pair54.Stripe.Q1
