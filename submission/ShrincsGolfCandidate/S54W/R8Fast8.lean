-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Modified 2026-12-20 (Yukon, M1: Stripe checkpoint v11 dropped; v6→v12 checked in one six-step kernel evaluation; proof-only; ours)
-- Modified 2026-12-20 (Yukon, M4: Stripe Fine checkpoint tables of Q8..Q20 emitted in the packed row form; step-6 checkpoint literal dropped, v0→v12 checked in one twelve-step kernel evaluation; proof-only; ours)
import ShrincsGolfCandidate.S54W.R8Fast3
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Stripe.Column
open Flow

abbrev Dot := (Nat → Nat) → Nat
noncomputable def weightedRow (offset : Nat) (xs : List Nat) (v : Nat → Nat) := dotAt xs v offset

open Lean Elab Command in
private def emitDots (label : Name) (offset : Nat) (xs : Rows) : CommandElabM Unit := do
  let row ← liftCoreM do mkArrow (mkConst ``Nat) (mkConst ``Nat)
  let ty := mkConst ``Dot
  let expr := fun (l : List Nat) =>
    mkLambda `v BinderInfo.default row (l.zipIdx.foldr (fun a z =>
      let cell := mkApp (mkBVar 0) (mkRawNatLit (a.2 + offset))
      mkApp2 (mkConst ``Nat.add) (mkApp2 (mkConst ``Nat.mul) (mkRawNatLit a.1) cell) z) (mkRawNatLit 0))
  let value := ShareCommon.shareCommon' (mkListLit ty (xs.map expr))
  let name := (← getCurrNamespace) ++ label
  liftCoreM <| addDecl <| .defnDecl {name, levelParams := [], type := mkApp (mkConst ``List [.zero]) ty, value, hints := .abbrev, safety := .safe}

run_cmd emitDots `coefficients 0 ((List.range 29).map outs)
theorem coeff_eq : List.map (fun o => weightedRow 0 (outs o)) (List.range 29) = coefficients := by rfl

run_cmd emitDots `Fine2Law 1 (Packed.expand 0 384 8 Packed.Fine2lawinput)
theorem Fine2Law_eq : List.map (weightedRow 1) Packed.Fine2law = Fine2Law := by rfl

run_cmd emitDots `Fine1Law 1 (Packed.expand 0 384 8 Packed.Fine1lawinput)
theorem Fine1Law_eq : List.map (weightedRow 1) Packed.Fine1law = Fine1Law := by rfl

run_cmd emitDots `Fine0Law 1 (Packed.expand 0 384 8 Packed.Fine0lawinput)
theorem Fine0Law_eq : List.map (weightedRow 1) Packed.Fine0law = Fine0Law := by rfl

run_cmd emitDots `Fork2Law 1 (Packed.expand 0 384 8 Packed.Fork2lawinput)
theorem Fork2Law_eq : List.map (weightedRow 1) Packed.Fork2law = Fork2Law := by rfl

run_cmd emitDots `Fork0Law 1 (Packed.expand 0 384 8 Packed.Fork0lawinput)
theorem Fork0Law_eq : List.map (weightedRow 1) Packed.Fork0law = Fork0Law := by rfl

theorem fetch_map {α β : Type} (f : α → β) (xs : List α) (i : Nat) (d : α) :
    fetch (xs.map f) i (f d) = f (fetch xs i d) := by
  simp only [← fetch_eq, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases xs[i]? <;> rfl

noncomputable def useCoeffs (o : Nat) : Dot :=
  cond (Nat.ble o 28) (fetch coefficients o (weightedRow 0 (outs 0))) (weightedRow 0 (outs o))

theorem useCoeffs_eq (o : Nat) : useCoeffs o = weightedRow 0 (outs o) := by
  unfold useCoeffs
  by_cases h : o < 29
  · have ho : Nat.ble o 28 = true := Nat.ble_eq.mpr (by omega)
    rw [ho, ← coeff_eq]
    change fetch _ o ((fun i => weightedRow 0 (outs i)) 0) = _
    rw [fetch_map, ← fetch_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa)]
    simp
  · have ho : Nat.ble o 28 = false := Bool.eq_false_iff.mpr fun h' => h (Nat.lt_succ_of_le (Nat.ble_eq.mp h'))
    rw [ho]
    rfl

noncomputable def sweepRow (n l : Nat) (v : Rows) (h o i : Nat) :=
  down (mask n) (useCoeffs o (fun e => Nat.land (turn n l v i e h) (mask n))) (3*o)
theorem sweepRow_eq : sweepRow = scan := by
  unfold sweepRow scan
  simp only [useCoeffs_eq, weightedRow]

noncomputable def applyRows (q l n : Nat) (law : List Dot) (v : Rows) : Rows :=
  cells q l fun a b h =>
    force h fun h => force (q-a-b-h) fun o =>
    down (mask n) (fetch law (ix a b) (weightedRow 1 []) (sweepRow n l v h o)) 176
theorem applyRows_eq (q l n : Nat) (law : Rows) :
    step q l n law = applyRows q l n (law.map (weightedRow 1)) := by
  rw [Column.step_eq]
  unfold nextRow applyRows
  simp only [sweepRow_eq, fetch_map, weightedRow]

end Pair54.Stripe.Column

namespace Pair54.Stripe.Q8
open Flow Fold Clip Header
namespace Fine2
noncomputable def law : Rows := Packed.Fine2law
noncomputable def base : Rows := Packed.Fine2base
noncomputable def v0 : Rows := cells 8 7 fun a b _ => atH base a b 0
run_cmd checkpointRows 8 7 79 12 (Packed.expand 0 384 8 Packed.Fine2lawinput) (Packed.expand 0 384 8 Packed.Fine2baseinput) true
theorem initOK : same (cells 8 7 fun a b _ => atH base a b 0) v0 = true := identicalRows _
theorem m1 : same (Stripe.step 8 7 79 law v0) v1 = true := identicalRows _
theorem m2 : same (Stripe.step 8 7 79 law v1) v2 = true := identicalRows _
theorem m3 : same (Stripe.step 8 7 79 law v2) v3 = true := identicalRows _
theorem m4 : same (Stripe.step 8 7 79 law v3) v4 = true := identicalRows _
theorem m5 : same (Stripe.step 8 7 79 law v4) v5 = true := identicalRows _
theorem m6 : same (Stripe.step 8 7 79 law v5) v6 = true := identicalRows _
theorem m7 : same (Stripe.step 8 7 79 law v6) v7 = true := identicalRows _
theorem m8 : same (Stripe.step 8 7 79 law v7) v8 = true := identicalRows _
theorem m9 : same (Stripe.step 8 7 79 law v8) v9 = true := identicalRows _
theorem m10 : same (Stripe.step 8 7 79 law v9) v10 = true := identicalRows _
theorem m11 : same (Stripe.step 8 7 79 law v10) v11 = true := identicalRows _
theorem m12 : same (Stripe.step 8 7 79 law v11) v12 = true := by
  change same (Column.six (Stripe.step 8 7 79 law) (Column.six (Stripe.step 8 7 79 law) v0)) v12 = true
  rw [Column.applyRows_eq, law, Column.Fine2Law_eq]
  decide +kernel
theorem v11_ok : same v11 v11lit = true := by
  change same (Column.five (Stripe.step 8 7 79 law) (Column.six (Stripe.step 8 7 79 law) v0)) v11lit = true
  rw [Column.applyRows_eq, law, Column.Fine2Law_eq]
  decide +kernel
theorem v11_eq : v11 = v11lit := eq_of_beq (show (v11 == v11lit) = true from v11_ok)
end Fine2
namespace Fine1
noncomputable def law : Rows := Packed.Fine1law
noncomputable def base : Rows := Packed.Fine1base
noncomputable def v0 : Rows := cells 8 7 fun a b _ => atH base a b 0
run_cmd checkpointRows 8 7 79 12 (Packed.expand 0 384 8 Packed.Fine1lawinput) (Packed.expand 0 384 8 Packed.Fine1baseinput) true
theorem initOK : same (cells 8 7 fun a b _ => atH base a b 0) v0 = true := identicalRows _
theorem m1 : same (Stripe.step 8 7 79 law v0) v1 = true := identicalRows _
theorem m2 : same (Stripe.step 8 7 79 law v1) v2 = true := identicalRows _
theorem m3 : same (Stripe.step 8 7 79 law v2) v3 = true := identicalRows _
theorem m4 : same (Stripe.step 8 7 79 law v3) v4 = true := identicalRows _
theorem m5 : same (Stripe.step 8 7 79 law v4) v5 = true := identicalRows _
theorem m6 : same (Stripe.step 8 7 79 law v5) v6 = true := identicalRows _
theorem m7 : same (Stripe.step 8 7 79 law v6) v7 = true := identicalRows _
theorem m8 : same (Stripe.step 8 7 79 law v7) v8 = true := identicalRows _
theorem m9 : same (Stripe.step 8 7 79 law v8) v9 = true := identicalRows _
theorem m10 : same (Stripe.step 8 7 79 law v9) v10 = true := identicalRows _
theorem m11 : same (Stripe.step 8 7 79 law v10) v11 = true := identicalRows _
theorem m12 : same (Stripe.step 8 7 79 law v11) v12 = true := by
  change same (Column.six (Stripe.step 8 7 79 law) (Column.six (Stripe.step 8 7 79 law) v0)) v12 = true
  rw [Column.applyRows_eq, law, Column.Fine1Law_eq]
  decide +kernel
end Fine1
namespace Fine0
noncomputable def law : Rows := Packed.Fine0law
noncomputable def base : Rows := Packed.Fine0base
noncomputable def v0 : Rows := cells 8 7 fun a b _ => atH base a b 0
run_cmd checkpointRows 8 7 79 12 (Packed.expand 0 384 8 Packed.Fine0lawinput) (Packed.expand 0 384 8 Packed.Fine0baseinput) true
theorem initOK : same (cells 8 7 fun a b _ => atH base a b 0) v0 = true := identicalRows _
theorem m1 : same (Stripe.step 8 7 79 law v0) v1 = true := identicalRows _
theorem m2 : same (Stripe.step 8 7 79 law v1) v2 = true := identicalRows _
theorem m3 : same (Stripe.step 8 7 79 law v2) v3 = true := identicalRows _
theorem m4 : same (Stripe.step 8 7 79 law v3) v4 = true := identicalRows _
theorem m5 : same (Stripe.step 8 7 79 law v4) v5 = true := identicalRows _
theorem m6 : same (Stripe.step 8 7 79 law v5) v6 = true := identicalRows _
theorem m7 : same (Stripe.step 8 7 79 law v6) v7 = true := identicalRows _
theorem m8 : same (Stripe.step 8 7 79 law v7) v8 = true := identicalRows _
theorem m9 : same (Stripe.step 8 7 79 law v8) v9 = true := identicalRows _
theorem m10 : same (Stripe.step 8 7 79 law v9) v10 = true := identicalRows _
theorem m11 : same (Stripe.step 8 7 79 law v10) v11 = true := identicalRows _
theorem m12 : same (Stripe.step 8 7 79 law v11) v12 = true := by
  change same (Column.six (Stripe.step 8 7 79 law) (Column.six (Stripe.step 8 7 79 law) v0)) v12 = true
  rw [Column.applyRows_eq, law, Column.Fine0Law_eq]
  decide +kernel
theorem v11_ok : same v11 v11lit = true := by
  change same (Column.five (Stripe.step 8 7 79 law) (Column.six (Stripe.step 8 7 79 law) v0)) v11lit = true
  rw [Column.applyRows_eq, law, Column.Fine0Law_eq]
  decide +kernel
theorem v11_eq : v11 = v11lit := eq_of_beq (show (v11 == v11lit) = true from v11_ok)
end Fine0
namespace Fork2
noncomputable def law : Rows := Packed.Fork2law
noncomputable def base : Rows := Packed.Fork2base
noncomputable def v0 : Rows := cells 8 5 fun a b _ => atH base a b 0
run_cmd checkpointRows 8 5 28 11 (Packed.expand 0 384 8 Packed.Fork2lawinput) (Packed.expand 0 384 8 Packed.Fork2baseinput)
theorem initOK : same (cells 8 5 fun a b _ => atH base a b 0) v0 = true := identicalRows _
theorem m1 : same (Stripe.step 8 5 28 law v0) v1 = true := identicalRows _
theorem m2 : same (Stripe.step 8 5 28 law v1) v2 = true := identicalRows _
theorem m3 : same (Stripe.step 8 5 28 law v2) v3 = true := identicalRows _
theorem m4 : same (Stripe.step 8 5 28 law v3) v4 = true := identicalRows _
theorem m5 : same (Stripe.step 8 5 28 law v4) v5 = true := identicalRows _
theorem m6 : same (Stripe.step 8 5 28 law v5) v6 = true := by
  change same (Column.six (Stripe.step 8 5 28 law) v0) v6 = true
  rw [Column.applyRows_eq, law, Column.Fork2Law_eq]
  decide +kernel
theorem m7 : same (Stripe.step 8 5 28 law v6) v7 = true := identicalRows _
theorem m8 : same (Stripe.step 8 5 28 law v7) v8 = true := identicalRows _
theorem m9 : same (Stripe.step 8 5 28 law v8) v9 = true := identicalRows _
theorem m10 : same (Stripe.step 8 5 28 law v9) v10 = true := identicalRows _
theorem m11 : same (Stripe.step 8 5 28 law v10) v11 = true := by
  change same (Column.five (Stripe.step 8 5 28 law) v6) v11 = true
  rw [Column.applyRows_eq, law, Column.Fork2Law_eq]
  decide +kernel
end Fork2
namespace Fork0
noncomputable def law : Rows := Packed.Fork0law
noncomputable def base : Rows := Packed.Fork0base
noncomputable def v0 : Rows := cells 8 5 fun a b _ => atH base a b 0
run_cmd checkpointRows 8 5 28 11 (Packed.expand 0 384 8 Packed.Fork0lawinput) (Packed.expand 0 384 8 Packed.Fork0baseinput)
theorem initOK : same (cells 8 5 fun a b _ => atH base a b 0) v0 = true := identicalRows _
theorem m1 : same (Stripe.step 8 5 28 law v0) v1 = true := identicalRows _
theorem m2 : same (Stripe.step 8 5 28 law v1) v2 = true := identicalRows _
theorem m3 : same (Stripe.step 8 5 28 law v2) v3 = true := identicalRows _
theorem m4 : same (Stripe.step 8 5 28 law v3) v4 = true := identicalRows _
theorem m5 : same (Stripe.step 8 5 28 law v4) v5 = true := identicalRows _
theorem m6 : same (Stripe.step 8 5 28 law v5) v6 = true := by
  change same (Column.six (Stripe.step 8 5 28 law) v0) v6 = true
  rw [Column.applyRows_eq, law, Column.Fork0Law_eq]
  decide +kernel
theorem m7 : same (Stripe.step 8 5 28 law v6) v7 = true := identicalRows _
theorem m8 : same (Stripe.step 8 5 28 law v7) v8 = true := identicalRows _
theorem m9 : same (Stripe.step 8 5 28 law v8) v9 = true := identicalRows _
theorem m10 : same (Stripe.step 8 5 28 law v9) v10 = true := identicalRows _
theorem m11 : same (Stripe.step 8 5 28 law v10) v11 = true := by
  change same (Column.five (Stripe.step 8 5 28 law) v6) v11 = true
  rw [Column.applyRows_eq, law, Column.Fork0Law_eq]
  decide +kernel
end Fork0
namespace Fine2
noncomputable def a0 : Rows := Stripe.Fine2a0
noncomputable def a1 : Rows := Stripe.Fine2a1
noncomputable def a2 : Rows := Stripe.Fine2a2
noncomputable def a3 : Rows := Stripe.Fine2a3
noncomputable def val2 := collapse 8 79 (startFast 8 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 8 79 (startFast 8 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 8 79 (startFast 8 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine2
namespace Fine0
noncomputable def a0 : Rows := Stripe.Fine0a0
noncomputable def a1 : Rows := Stripe.Fine0a1
noncomputable def a2 : Rows := Stripe.Fine0a2
noncomputable def a3 : Rows := Stripe.Fine0a3
noncomputable def val2 := collapse 8 79 (startFast 8 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 8 79 (startFast 8 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 8 79 (startFast 8 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine0
namespace Fine1
noncomputable def a0 : Rows := Stripe.Fine1a0
noncomputable def a1 : Rows := Stripe.Fine1a1
noncomputable def a2 : Rows := Stripe.Fine1a2
noncomputable def a3 : Rows := Stripe.Fine1a3
noncomputable def val2 := collapse 8 79 (startFast 8 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 8 79 (startFast 8 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 8 79 (startFast 8 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine1
namespace Fork2
noncomputable def a0 : Rows := Stripe.Fork2a0
noncomputable def a1 : Rows := Stripe.Fork2a1
noncomputable def a2 : Rows := Stripe.Fork2a2
noncomputable def a3 : Rows := Stripe.Fork2a3
noncomputable def val2 := collapse 8 28 (startFast 8 5 (mask 28) 1 1 30 32 v11 a0 a3 a3)
noncomputable def val1 := collapse 8 28 (startFast 8 5 (mask 28) 2 0 30 32 v11 a0 a3 a3)
noncomputable def val0 := collapse 8 28 (startFast 8 5 (mask 28) 4 0 28 32 v11 a0 a1 a2)
end Fork2
namespace Fork0
noncomputable def a0 : Rows := Stripe.Fork0a0
noncomputable def a1 : Rows := Stripe.Fork0a1
noncomputable def a2 : Rows := Stripe.Fork0a2
noncomputable def a3 : Rows := Stripe.Fork0a3
noncomputable def val2 := collapse 8 28 (startFast 8 5 (mask 28) 1 1 30 32 v11 a0 a3 a3)
noncomputable def val1 := collapse 8 28 (startFast 8 5 (mask 28) 2 0 30 32 v11 a0 a3 a3)
noncomputable def val0 := collapse 8 28 (startFast 8 5 (mask 28) 4 0 28 32 v11 a0 a1 a2)
end Fork0
theorem bothpoint2 : (verifyFine Fine2.val2 2 r2q8bins && verifyFine Fine2.val1 2 r1q8bins) = true := by
  simp only [Fine2.val2, Fine2.val1, Fine2.a3, Column.startRows_eq,
    Column.tableFine2a3_eq]
  decide +kernel
theorem point22 : verifyFine Fine2.val2 2 r2q8bins = true := (Bool.and_eq_true_iff.mp bothpoint2).1
theorem point12 : verifyFine Fine2.val1 2 r1q8bins = true := (Bool.and_eq_true_iff.mp bothpoint2).2

theorem bothpoint0 : (verifyFine Fine0.val2 0 r2q8bins && verifyFine Fine0.val1 0 r1q8bins) = true := by
  simp only [Fine0.val2, Fine0.val1, Fine0.a3, Column.startRows_eq,
    Column.tableFine0a3_eq]
  decide +kernel
theorem point20 : verifyFine Fine0.val2 0 r2q8bins = true := (Bool.and_eq_true_iff.mp bothpoint0).1
theorem point10 : verifyFine Fine0.val1 0 r1q8bins = true := (Bool.and_eq_true_iff.mp bothpoint0).2

theorem bothpoint1 : (verifyFine Fine1.val2 1 r2q8bins && verifyFine Fine1.val1 1 r1q8bins) = true := by
  simp only [Fine1.val2, Fine1.val1, Fine1.a3, Column.startRows_eq,
    Column.tableFine1a3_eq]
  decide +kernel
theorem point21 : verifyFine Fine1.val2 1 r2q8bins = true := (Bool.and_eq_true_iff.mp bothpoint1).1
theorem point11 : verifyFine Fine1.val1 1 r1q8bins = true := (Bool.and_eq_true_iff.mp bothpoint1).2

theorem bothfork : (verifyFork Fork0.val2 Fork2.val2 [0,0,0,0,0,1,2,3,2,4,5,6,7,0,8,9,10,11,12,13,14,15,16,17,18,19,20,21] r2q8loss0 && verifyFork Fork0.val1 Fork2.val1 [0,0,0,0,0,1,2,2,3,4,5,0,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] r1q8loss0) = true := by
  simp only [Fork0.val2, Fork2.val2, Fork0.val1, Fork2.val1, Fork0.a3, Fork2.a3, Column.startRows_eq,
    Column.tableFork0a3_eq, Column.tableFork2a3_eq]
  decide +kernel
theorem fork2 : verifyFork Fork0.val2 Fork2.val2 [0,0,0,0,0,1,2,3,2,4,5,6,7,0,8,9,10,11,12,13,14,15,16,17,18,19,20,21] r2q8loss0 = true := (Bool.and_eq_true_iff.mp bothfork).1
theorem fork1 : verifyFork Fork0.val1 Fork2.val1 [0,0,0,0,0,1,2,2,3,4,5,0,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] r1q8loss0 = true := (Bool.and_eq_true_iff.mp bothfork).2





theorem point02 : verifyFine Fine2.val0 2 r0q8bins = true := by
  simp only [Fine2.val0, Fine2.a1, Fine2.a2, Column.startRows_eq,
    Column.tableFine2a1_eq, Column.tableFine2a2_eq]
  decide +kernel
theorem point00 : verifyFine Fine0.val0 0 r0q8bins = true := by
  simp only [Fine0.val0, Fine0.a1, Fine0.a2, Column.startRows_eq,
    Column.tableFine0a1_eq, Column.tableFine0a2_eq]
  decide +kernel
theorem point01 : verifyFine Fine1.val0 1 r0q8bins = true := by
  simp only [Fine1.val0, Fine1.a1, Fine1.a2, Column.startRows_eq,
    Column.tableFine1a1_eq, Column.tableFine1a2_eq]
  decide +kernel
theorem fork0 : verifyFork Fork0.val0 Fork2.val0 [0,0,0,0,1,2,3,2,4,5,6,7,0,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22] r0q8loss0 = true := by
  simp only [Fork0.val0, Fork2.val0, Fork0.a1, Fork0.a2, Fork2.a1, Fork2.a2, Column.startRows_eq,
    Column.tableFork0a1_eq, Column.tableFork0a2_eq, Column.tableFork2a1_eq, Column.tableFork2a2_eq]
  decide +kernel
open Flow Clip
namespace R2U64K1
open Pair54.Fold.R2U64K1
noncomputable def direct := finish 8 7 (layer 8 7 env gs tags arms)
end R2U64K1
namespace R2U64K0
open Pair54.Fold.R2U64K0
noncomputable def direct := finish 8 7 (layer 8 7 env gs tags arms)
end R2U64K0
def R2U64part : Rows := [[30,25,21,21,17,15,13,11,10,8,8,9,9,10,11,11,12,0,13,13,14,15,16,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,31,31,32,33,34,34,35,36,37,37,38,39,40,41,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59],[31,27,24,20,16,13,11,10,10,11,11,12,0,0,13,14,14,15,16,17,17,18,19,19,20,21,22,22,23,24,25,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,37,38,39,40,41,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60,61,62],[26,21,15,12,8,7,1,8,8,9,10,10,11,12,12,0,13,14,14,15,16,17,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60,61],[21,15,11,7,5,6,6,7,1,1,8,9,10,10,11,12,12,0,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,37,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,53,53,54,55,56,57,57,58,59,60],[17,12,1,2,2,5,5,6,7,7,1,8,9,9,10,11,11,12,0,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59],[14,9,5,4,4,2,5,5,6,7,7,1,8,8,9,10,11,11,12,0,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58],[0,1,2,3,4,4,2,5,5,6,7,7,1,8,9,9,10,11,11,12,0,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57]]
noncomputable def R2U64bill := fuse 8 7 R2U64K1.direct R2U64K0.direct Fine2.v12 Fine0.v12 5043456793138493339171717132818382567050206626619577173497381555743452386751642958261026080625269202023248382759272448 73391955711682288371546268649666782105490079653384995959602842860381532034831513858240593699524021969747968 30 R2U64part
namespace R3U64K1
open Pair54.Fold.R3U64K1
noncomputable def direct := finish 8 5 (lastStep 8 (layer 8 4 env gs tags arms) last coef)
end R3U64K1
namespace R3U64K0
open Pair54.Fold.R3U64K0
noncomputable def direct := finish 8 5 (lastStep 8 (layer 8 4 env gs tags arms) last coef)
end R3U64K0
def R3U64part : Rows := [[17,13,7,9,5,0,0,0,4,5,5,6,7,8,8,9,10,10,11,12,13,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58],[19,13,10,6,5,6,7,7,8,9,9,10,11,11,12,13,13,14,15,16,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,44,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60,61,61],[12,6,0,0,4,5,5,6,7,7,8,9,9,10,11,12,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,37,37,38,39,40,40,41,42,43,44,44,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60,61],[6,2,2,3,3,0,4,4,5,6,7,7,8,9,9,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,31,31,32,33,34,35,35,36,37,38,38,39,40,41,42,42,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59],[0,1,1,2,3,3,0,4,4,5,6,6,7,8,9,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,24,24,25,26,27,27,28,29,30,31,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59]]
noncomputable def R3U64bill := fuse 8 5 R3U64K1.direct R3U64K0.direct Fine2.v11 Fine0.v11 44199726361744589777606827373536864234081712757268425898196209124153481920407575382431233546960084106514035076493537005031915520000000 9891436695626587960018411171470590844651962191569980949451545593053396893000892113925562210768474320563205885132800000 1 R3U64part
namespace R2U32K1
open Pair54.Fold.R2U32K1
noncomputable def direct := finish 8 7 (layer 8 7 env gs tags arms)
end R2U32K1
namespace R2U32K0
open Pair54.Fold.R2U32K0
noncomputable def direct := finish 8 7 (layer 8 7 env gs tags arms)
end R2U32K0
def R2U32part : Rows := [[31,26,22,22,18,16,14,12,11,9,9,10,10,11,12,0,0,13,14,14,15,16,17,17,18,19,20,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,35,36,37,38,39,39,40,41,42,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60],[32,28,25,21,17,14,12,10,11,12,12,0,13,13,14,15,15,16,17,17,18,19,20,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59,60,61,61,62,63],[27,21,16,12,9,8,1,1,9,10,10,11,12,12,0,13,14,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60,61,62],[21,15,11,8,6,6,7,8,8,1,9,9,10,11,12,12,0,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60],[17,0,8,5,5,5,6,6,7,8,1,1,9,10,10,11,12,0,0,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59],[14,10,6,4,2,2,5,6,6,7,8,8,1,9,10,10,11,12,12,0,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58],[0,1,2,3,4,2,2,5,6,6,7,8,8,1,9,10,10,11,12,0,0,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,31,31,32,33,34,35,35,36,37,38,38,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58]]
noncomputable def R2U32bill := fuse 8 7 R2U32K1.direct R2U32K0.direct Fine2.v12 Fine0.v12 19701003098197239606139520050071806902539869635232723333974146702122860885748605305707133127442457820403313995153408 286687326998758938951352611912760867599570623646035140467198604923365359511060601008752319138765710819328 15 R2U32part
namespace R3U32K1
open Pair54.Fold.R3U32K1
noncomputable def direct := finish 8 5 (lastStep 8 (layer 8 4 env gs tags arms) last coef)
end R3U32K1
namespace R3U32K0
open Pair54.Fold.R3U32K0
noncomputable def direct := finish 8 5 (lastStep 8 (layer 8 4 env gs tags arms) last coef)
end R3U32K0
def R3U32part : Rows := [[17,13,8,9,5,0,0,4,5,5,6,7,7,8,9,9,10,11,12,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58],[19,14,11,7,6,6,7,8,8,9,10,10,11,12,12,13,14,14,15,16,17,17,18,19,20,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60,61,62],[12,6,0,0,4,5,5,6,7,7,8,9,10,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60,61],[6,3,2,3,0,0,4,5,5,6,7,7,8,9,10,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59],[0,1,1,2,3,3,0,4,4,5,6,6,7,8,9,9,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,31,31,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59]]
noncomputable def R3U32bill := fuse 8 5 R3U32K1.direct R3U32K0.direct Fine2.v11 Fine0.v11 172655181100564803818776669427878375914381690458079788664828941891224538751592091337622006042812828541070449517552878925905920000000 38638424592291359218821918638556995486921727310820238083795099972864831613284734820021727385814352814700022988800000 1 R3U32part
namespace R2U16K1
open Pair54.Fold.R2U16K1
noncomputable def direct := finish 8 7 (layer 8 7 env gs tags arms)
end R2U16K1
namespace R2U16K0
open Pair54.Fold.R2U16K0
noncomputable def direct := finish 8 7 (layer 8 7 env gs tags arms)
end R2U16K0
def R2U16part : Rows := [[31,26,22,21,18,15,13,11,10,9,9,9,10,11,11,12,0,0,13,14,15,15,16,17,18,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,33,34,35,36,36,37,38,39,40,40,41,42,43,43,44,45,46,47,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59],[32,28,25,21,17,14,12,11,11,12,12,0,13,13,14,15,15,16,17,17,18,19,20,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,34,35,36,37,37,38,39,40,41,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60,61,62,63],[27,21,16,0,9,1,8,8,9,10,10,11,12,0,0,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60,61,62],[21,15,11,1,6,6,7,1,1,8,9,9,10,11,12,12,0,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60],[17,12,1,5,2,5,6,6,7,1,1,8,9,10,10,11,12,12,0,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57,58,59],[14,10,5,4,4,2,5,5,6,7,7,1,8,9,9,10,11,11,12,0,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,53,53,54,55,56,57,57,58],[0,1,2,3,4,4,2,5,5,6,7,7,1,8,9,9,10,11,11,12,0,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,57]]
noncomputable def R2U16bill := fuse 8 7 R2U16K1.direct R2U16K0.direct Fine2.v12 Fine0.v12 76957043352332967211482500195592995713046365762627825523336510555167425334955489475418488779072100860950445293568 1119872371088902105278721140284222139060822748617324767449994550481895935590080472690438746635803557888 7 R2U16part
namespace R3U16K1
open Pair54.Fold.R3U16K1
noncomputable def direct := finish 8 5 (lastStep 8 (layer 8 4 env gs tags arms) last coef)
end R3U16K1
namespace R3U16K0
open Pair54.Fold.R3U16K0
noncomputable def direct := finish 8 5 (lastStep 8 (layer 8 4 env gs tags arms) last coef)
end R3U16K0
def R3U16part : Rows := [[18,14,9,10,6,4,4,5,5,6,7,7,8,9,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,39,40,41,42,43,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58],[20,14,11,7,6,7,7,8,9,9,10,11,11,12,13,14,14,15,16,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60,61,62],[12,7,0,4,4,5,6,6,7,8,9,9,10,11,11,12,13,14,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52,53,54,55,55,56,57,58,59,59,60,61],[7,3,2,3,0,0,4,5,6,6,7,8,8,9,10,11,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,53,53,54,55,56,57,57,58,59,60],[0,1,1,2,3,3,0,4,5,5,6,7,7,8,9,10,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59]]
noncomputable def R3U16bill := fuse 8 5 R3U16K1.direct R3U16K0.direct Fine2.v11 Fine0.v11 674434301174081264917096364952649905915553478351874174471988054262595854498406606787585961104737611488556443427940933304320000000 150931346063638121948523119681863263620787997307891555014824609269003248489393495390709872600837315682421964800000 1 R3U16part

private theorem losses2 :
    (equalCells R2U64bill r2q8loss1 &&
     equalCells R2U32bill r1q8loss1 &&
     equalCells R2U16bill r0q8loss1) = true := by
  simp only [R2U64bill, R2U32bill, R2U16bill, Column.fuse_eq,
    R2U64K0.direct, R2U64K1.direct, R2U32K0.direct, R2U32K1.direct, R2U16K0.direct, R2U16K1.direct,
    Column.layerR2U64K0, Column.layerR2U64K1, Column.layerR2U32K0,
    Column.layerR2U32K1, Column.layerR2U16K0, Column.layerR2U16K1]
  decide +kernel
theorem R2U64loss : equalCells R2U64bill r2q8loss1 = true := by
  have h := losses2
  simp only [Bool.and_eq_true] at h
  exact h.1.1
theorem R2U32loss : equalCells R2U32bill r1q8loss1 = true := by
  have h := losses2
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem R2U16loss : equalCells R2U16bill r0q8loss1 = true := by
  have h := losses2
  simp only [Bool.and_eq_true] at h
  exact h.2

private theorem losses3 :
    (equalCells R3U64bill r2q8loss2 &&
     equalCells R3U32bill r1q8loss2 &&
     equalCells R3U16bill r0q8loss2) = true := by
  simp only [R3U64bill, R3U32bill, R3U16bill, Fine2.v11_eq, Fine0.v11_eq, Column.fuse_eq,
    R3U64K0.direct, R3U64K1.direct, R3U32K0.direct, R3U32K1.direct, R3U16K0.direct, R3U16K1.direct,
    Column.layerR3U64K0, Column.layerR3U64K1, Column.layerR3U32K0,
    Column.layerR3U32K1, Column.layerR3U16K0, Column.layerR3U16K1, Column.finalRows_eq]
  decide +kernel
theorem R3U64loss : equalCells R3U64bill r2q8loss2 = true := by
  have h := losses3
  simp only [Bool.and_eq_true] at h
  exact h.1.1
theorem R3U32loss : equalCells R3U32bill r1q8loss2 = true := by
  have h := losses3
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem R3U16loss : equalCells R3U16bill r0q8loss2 = true := by
  have h := losses3
  simp only [Bool.and_eq_true] at h
  exact h.2
end Pair54.Stripe.Q8
