-- Modified from Yukon 51500e80 for the memory-limited Lean build.
import ShrincsGolfCandidate.Match.CodeWMeanDef
/-! Weighted middle code: kernel checks of the law tables, part O. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false

namespace ShrincsGolfCandidate.CodeW.Mean

/-- Check disjoint consecutive rows in separate kernel reductions. -/
private theorem joinRows {m n : Nat} {p : Nat → Bool}
    (lo : all m p = true) (hi : all n (fun i => p (m + i)) = true) :
    all (m + n) p = true := by
  apply all_eq.mpr
  intro i hi'
  by_cases h : i < m
  · exact all_eq.mp lo i h
  · have g : p (m + (i - m)) = true := all_eq.mp hi (i - m) (by omega)
    rw [Nat.add_sub_of_le (by omega : m ≤ i)] at g
    exact g

private noncomputable def row_k1 (s : Nat) : Bool :=
  all (cond (Nat.ble 8 s) 8 (Nat.succ s)) fun a => okT 50 s (Nat.mul 255 (Nat.pow 4080 s)) (fa 4 8 255 (l3 h1) a) (lt t1 s a)

private theorem k1_rows0 : all 4 row_k1 = true := by decide +kernel
private theorem k1_rows4 : all 4 (fun i => row_k1 (4 + i)) = true := by decide +kernel
private theorem k1_rows8 : all 4 (fun i => row_k1 (8 + i)) = true := by decide +kernel
private theorem k1_rows12 : all 4 (fun i => row_k1 (12 + i)) = true := by decide +kernel
private theorem k1_rows16 : all 4 (fun i => row_k1 (16 + i)) = true := by decide +kernel

theorem k1 : all 20 (fun s => all (cond (Nat.ble 8 s) 8 (Nat.succ s)) fun a => okT 50 s (Nat.mul 255 (Nat.pow 4080 s)) (fa 4 8 255 (l3 h1) a) (lt t1 s a)) = true :=
  (joinRows (m := 16) (n := 4) (p := row_k1)
    (joinRows (m := 12) (n := 4) (p := row_k1)
    (joinRows (m := 8) (n := 4) (p := row_k1)
    (joinRows (m := 4) (n := 4) (p := row_k1)
    k1_rows0 k1_rows4) k1_rows8) k1_rows12) k1_rows16)

private noncomputable def row_k0a (s : Nat) : Bool :=
  okT 50 s (Nat.mul 255 (Nat.pow 4080 s)) (fa 4 4 255 (l3 h0) s) (lt t0 s 0)

private theorem k0a_rows0 : all 6 row_k0a = true := by decide +kernel
private theorem k0a_rows6 : all 6 (fun i => row_k0a (6 + i)) = true := by decide +kernel
private theorem k0a_rows12 : all 6 (fun i => row_k0a (12 + i)) = true := by decide +kernel
private theorem k0a_rows18 : all 6 (fun i => row_k0a (18 + i)) = true := by decide +kernel

theorem k0a : all 24 (fun s => okT 50 s (Nat.mul 255 (Nat.pow 4080 s)) (fa 4 4 255 (l3 h0) s) (lt t0 s 0)) = true :=
  (joinRows (m := 18) (n := 6) (p := row_k0a)
    (joinRows (m := 12) (n := 6) (p := row_k0a)
    (joinRows (m := 6) (n := 6) (p := row_k0a)
    k0a_rows0 k0a_rows6) k0a_rows12) k0a_rows18)

private noncomputable def row_k0b (s : Nat) : Bool :=
  okT 50 s (Nat.mul 255 (Nat.pow 8160 s)) (fb 4 4 255 (l3 h0)) (lt t0 s 1)

private theorem k0b_rows0 : all 3 row_k0b = true := by decide +kernel
private theorem k0b_rows3 : all 3 (fun i => row_k0b (3 + i)) = true := by decide +kernel
private theorem k0b_rows6 : all 3 (fun i => row_k0b (6 + i)) = true := by decide +kernel
private theorem k0b_rows9 : all 3 (fun i => row_k0b (9 + i)) = true := by decide +kernel
private theorem k0b_rows12 : all 3 (fun i => row_k0b (12 + i)) = true := by decide +kernel
private theorem k0b_rows15 : all 3 (fun i => row_k0b (15 + i)) = true := by decide +kernel
private theorem k0b_rows18 : all 3 (fun i => row_k0b (18 + i)) = true := by decide +kernel
private theorem k0b_rows21 : all 3 (fun i => row_k0b (21 + i)) = true := by decide +kernel

theorem k0b : all 24 (fun s => okT 50 s (Nat.mul 255 (Nat.pow 8160 s)) (fb 4 4 255 (l3 h0)) (lt t0 s 1)) = true :=
  (joinRows (m := 21) (n := 3) (p := row_k0b)
    (joinRows (m := 18) (n := 3) (p := row_k0b)
    (joinRows (m := 15) (n := 3) (p := row_k0b)
    (joinRows (m := 12) (n := 3) (p := row_k0b)
    (joinRows (m := 9) (n := 3) (p := row_k0b)
    (joinRows (m := 6) (n := 3) (p := row_k0b)
    (joinRows (m := 3) (n := 3) (p := row_k0b)
    k0b_rows0 k0b_rows3) k0b_rows6) k0b_rows9) k0b_rows12) k0b_rows15) k0b_rows18) k0b_rows21)

end ShrincsGolfCandidate.CodeW.Mean
