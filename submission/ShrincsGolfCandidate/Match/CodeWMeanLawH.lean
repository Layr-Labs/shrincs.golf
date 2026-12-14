-- Modified from Yukon 51500e80 for the memory-limited Lean build.
import ShrincsGolfCandidate.Match.CodeWMeanDef
/-! Weighted middle code: kernel checks of the law tables, part H. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false

namespace ShrincsGolfCandidate.CodeW.Mean

/-- Check disjoint consecutive rows in separate kernel reductions. -/
private theorem joinBatches {m n : Nat} {p : Nat → Bool}
    (lo : all m p = true) (hi : all n (fun i => p (m + i)) = true) :
    all (m + n) p = true := by
  apply all_eq.mpr
  intro i hi'
  by_cases h : i < m
  · exact all_eq.mp lo i h
  · have g : p (m + (i - m)) = true := all_eq.mp hi (i - m) (by omega)
    rw [Nat.add_sub_of_le (by omega : m ≤ i)] at g
    exact g

theorem kL : okL 160 wL l14 = true := by decide +kernel

private noncomputable def checkH (L mr N : Nat) (wl : List (List Nat)) (tr : Nat → Nat → Nat → Nat) (m : Nat) : Bool :=
  all N fun i => cond (Nat.beq (tr m i 0) (nh L wl m i 0))
    (cond (Nat.beq (tr m i 1) (ns L mr wl true m i)) (Nat.beq (tr m i 2) (ns L mr wl false m i)) false) false

private theorem hhM_block0 : all 2 (checkH 3 8 255 wM (l3 hM)) = true := by decide +kernel
private theorem hhM_block2 : all 2 (fun i => checkH 3 8 255 wM (l3 hM) (2 + i)) = true := by decide +kernel
private theorem hhM_block4 : all 2 (fun i => checkH 3 8 255 wM (l3 hM) (4 + i)) = true := by decide +kernel
private theorem hhM_block6 : all 2 (fun i => checkH 3 8 255 wM (l3 hM) (6 + i)) = true := by decide +kernel

theorem hhM : okH 3 8 255 wM (l3 hM) = true :=
  (joinBatches (m := 6) (n := 2) (p := checkH 3 8 255 wM (l3 hM))
    (joinBatches (m := 4) (n := 2) (p := checkH 3 8 255 wM (l3 hM))
    (joinBatches (m := 2) (n := 2) (p := checkH 3 8 255 wM (l3 hM))
    hhM_block0 hhM_block2) hhM_block4) hhM_block6)

private theorem hh1_block0 : all 2 (checkH 4 8 255 w1 (l3 h1)) = true := by decide +kernel
private theorem hh1_block2 : all 2 (fun i => checkH 4 8 255 w1 (l3 h1) (2 + i)) = true := by decide +kernel
private theorem hh1_block4 : all 2 (fun i => checkH 4 8 255 w1 (l3 h1) (4 + i)) = true := by decide +kernel
private theorem hh1_block6 : all 2 (fun i => checkH 4 8 255 w1 (l3 h1) (6 + i)) = true := by decide +kernel
private theorem hh1_block8 : all 2 (fun i => checkH 4 8 255 w1 (l3 h1) (8 + i)) = true := by decide +kernel
private theorem hh1_block10 : all 2 (fun i => checkH 4 8 255 w1 (l3 h1) (10 + i)) = true := by decide +kernel
private theorem hh1_block12 : all 2 (fun i => checkH 4 8 255 w1 (l3 h1) (12 + i)) = true := by decide +kernel
private theorem hh1_block14 : all 2 (fun i => checkH 4 8 255 w1 (l3 h1) (14 + i)) = true := by decide +kernel

theorem hh1 : okH 4 8 255 w1 (l3 h1) = true :=
  (joinBatches (m := 14) (n := 2) (p := checkH 4 8 255 w1 (l3 h1))
    (joinBatches (m := 12) (n := 2) (p := checkH 4 8 255 w1 (l3 h1))
    (joinBatches (m := 10) (n := 2) (p := checkH 4 8 255 w1 (l3 h1))
    (joinBatches (m := 8) (n := 2) (p := checkH 4 8 255 w1 (l3 h1))
    (joinBatches (m := 6) (n := 2) (p := checkH 4 8 255 w1 (l3 h1))
    (joinBatches (m := 4) (n := 2) (p := checkH 4 8 255 w1 (l3 h1))
    (joinBatches (m := 2) (n := 2) (p := checkH 4 8 255 w1 (l3 h1))
    hh1_block0 hh1_block2) hh1_block4) hh1_block6) hh1_block8) hh1_block10) hh1_block12) hh1_block14)

private theorem hh0_block0 : all 2 (checkH 4 4 255 w0 (l3 h0)) = true := by decide +kernel
private theorem hh0_block2 : all 2 (fun i => checkH 4 4 255 w0 (l3 h0) (2 + i)) = true := by decide +kernel
private theorem hh0_block4 : all 2 (fun i => checkH 4 4 255 w0 (l3 h0) (4 + i)) = true := by decide +kernel
private theorem hh0_block6 : all 2 (fun i => checkH 4 4 255 w0 (l3 h0) (6 + i)) = true := by decide +kernel
private theorem hh0_block8 : all 2 (fun i => checkH 4 4 255 w0 (l3 h0) (8 + i)) = true := by decide +kernel
private theorem hh0_block10 : all 2 (fun i => checkH 4 4 255 w0 (l3 h0) (10 + i)) = true := by decide +kernel
private theorem hh0_block12 : all 2 (fun i => checkH 4 4 255 w0 (l3 h0) (12 + i)) = true := by decide +kernel
private theorem hh0_block14 : all 2 (fun i => checkH 4 4 255 w0 (l3 h0) (14 + i)) = true := by decide +kernel

theorem hh0 : okH 4 4 255 w0 (l3 h0) = true :=
  (joinBatches (m := 14) (n := 2) (p := checkH 4 4 255 w0 (l3 h0))
    (joinBatches (m := 12) (n := 2) (p := checkH 4 4 255 w0 (l3 h0))
    (joinBatches (m := 10) (n := 2) (p := checkH 4 4 255 w0 (l3 h0))
    (joinBatches (m := 8) (n := 2) (p := checkH 4 4 255 w0 (l3 h0))
    (joinBatches (m := 6) (n := 2) (p := checkH 4 4 255 w0 (l3 h0))
    (joinBatches (m := 4) (n := 2) (p := checkH 4 4 255 w0 (l3 h0))
    (joinBatches (m := 2) (n := 2) (p := checkH 4 4 255 w0 (l3 h0))
    hh0_block0 hh0_block2) hh0_block4) hh0_block6) hh0_block8) hh0_block10) hh0_block12) hh0_block14)
end ShrincsGolfCandidate.CodeW.Mean
