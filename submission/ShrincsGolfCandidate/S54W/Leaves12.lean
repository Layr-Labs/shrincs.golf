-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Project
import ShrincsGolfCandidate.S54W.Head0
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Local11
open P512G Pair54.Head0
-- Add n, n*p, ... in one pass over the accumulator.
private def powers (p : ℕ) (A : ℕ) : List ℕ → ℕ → List ℕ :=
  Nat.rec (motive := fun _ => List ℕ → ℕ → List ℕ) (fun _ _ => [])
    (fun _ ih acc n => Nat.add (get 0 acc 0) n :: ih acc.tail (Nat.mul n p)) A

private theorem powers_eq (A : ℕ) (acc : List ℕ) (n p : ℕ) :
    powers p A acc n = tab A (fun a => Nat.add (get 0 acc a) (Nat.mul n (Nat.pow p a))) := by
  induction A generalizing acc n with
  | zero => rfl
  | succ A ih =>
    change Nat.add (get 0 acc 0) n :: powers p A acc.tail (Nat.mul n p) = _
    rw [ih]
    simp only [tab, mp_eq, List.range_succ_eq_map, List.map_cons, List.map_map,
      Function.comp_def, Nat.pow_eq, Nat.mul_eq, pow_zero, mul_one, tail_get,
      pow_succ', mul_assoc]

private def accum (A : ℕ) (φ : List ℕ → ℕ) (g : List (List ℕ)) : List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun acc => acc)
    (fun r _ ih acc => fN (get 0 r 0) fun n => cond (Nat.beq n 0) (ih acc)
      (fN (φ r) fun p => fL (powers p A acc n) ih)) g z12

private theorem accum_eq (A : ℕ) (φ : List ℕ → ℕ) (g : List (List ℕ)) :
    accum A φ g = xT A φ g := by
  simp only [accum, xT, xG, powers_eq]
private theorem tab_len {α : Type} (n : ℕ) (f : ℕ → α) : (tab n f).length = n := by
  rw [tab, mp_eq, List.length_map, List.length_range]

-- At length ten the direct convolution agrees with both branches of bcP.
private theorem directConv {n : ℕ} (hn : n ≤ 30) (g h : List ℕ) : bcO n g h = bcP n g h := by
  have lg : Hd n g (fun i => ((get 0 g i : ℕ) : ℤ)) := fun _ _ => rfl
  have lh : Hd n h (fun i => ((get 0 h i : ℕ) : ℤ)) := fun _ _ => rfl
  have l : (bcP n g h).length = n := by
    unfold bcP
    rw [fL_eq, fL_eq, cond_ble, fN_eq]
    split <;> simp only [upk, bcO, tab_len]
  apply List.ext_getElem (by rw [l, bcO, tab_len])
  intro i hi hj
  have hi8 : i < n := by rwa [l] at hj
  have eq := (Hd_bcO hn lg lh i hi8).trans
    (Hd_bc hn lg lh i hi8).symm
  simpa only [get_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, Option.getD_some, Int.natCast_inj] using eq


private theorem atTen (g h : List ℕ) : bcO 10 g h = bcP 10 g h := directConv (by decide) g h

-- The row beyond the owner cutoff depends only on the sum of the modified weights.
private theorem transferTail {W V : List ℕ} {e d f k : ℕ}
    {G H : List T4} {C D : List (List T4)} {T U : List (List ℕ)}
    (ref : chT 10 1 28 512 wide P64 Q40 V f k H D U = true)
    (weights : sm (mk W e (Nat.pow wide 29) wide) = sm (mk V f (Nat.pow wide 29) wide))
    (last : get [] T 10 = get [] U 10)
    (ok : ok0 10 512 28 wide e W = true)
    (rows : (fN (Nat.pow wide 29) fun R => fN (Nat.pow P64 29) fun S => fL (mk W e R wide) fun W' =>
      fL3 (kyU 10 1 W' (mk W e 0 0) e d G C) fun K => fL (msW W' e) fun ms =>
      al (fun a => fL (rowT (cc 1 28 a) a ms K) fun l => al (fun b =>
        fN (Nat.mul (Nat.pow 512 (Nat.add a 2)) (Nat.pow 16384 (Nat.add a b))) fun den =>
        fN (get 0 l b) fun N => ck2 wide P64 den R S (Nat.add a b) Q40 N (get 0 (get [] T a) b))
          (cols 1 28 a)) (List.range 10)) = true) :
    chT 10 1 28 512 wide P64 Q40 W e d G C T = true := by
  unfold chT at ref ⊢
  rw [fN_eq, fN_eq, fL_eq] at ref rows ⊢
  rw [ok, cond_true, rows, cond_true, weights, last]
  exact (cnd (cnd ref).2).2

-- Reuse each generated grid locally. Only the shared lists are needed by the kernel.
run_cmd do
  let B01 := gTB ranks [4,6,8,8] 1
  Pair54.Split.proofTable `B01 (B01)
  let C01 := gTC ranks [4,6,8,8] 1
  Pair54.Split.proofTable `C01 (C01)
  let WtFS0_4 := wL 4 1024 1233 1058
  addLit `WtFS0_4 (WtFS0_4)
  addLit `tFS0_4 (gnT 10 1 28 512 wide P64 Q40 WtFS0_4 4 1 B01 C01)
  let WtFS1_4 := wL 4 1024 1256 1102
  addLit `WtFS1_4 (WtFS1_4)
  addLit `tFS1_4 (gnT 10 1 28 512 wide P64 Q40 WtFS1_4 4 1 B01 C01)
  let WtFS2_4 := wL 4 1024 1353 1073
  addLit `WtFS2_4 (WtFS2_4)
  addLit `tFS2_4 (gnT 10 1 28 512 wide P64 Q40 WtFS2_4 4 1 B01 C01)
  let WtPS_4 := wL 4 1024 1476 1024
  addLit `WtPS_4 (WtPS_4)
  addLit `tPS_4 (gnT 10 1 28 512 wide P64 Q40 WtPS_4 4 1 B01 C01)
  let WtFS3_5 := wL 5 1024 1179 1102
  addLit `WtFS3_5 (WtFS3_5)
  addLit `tFS3_5 (gnT 10 1 28 512 wide P64 Q40 WtFS3_5 5 1 B01 C01)
  let WtFS4_5 := wL 5 1024 1213 1073
  addLit `WtFS4_5 (WtFS4_5)
  addLit `tFS4_5 (gnT 10 1 28 512 wide P64 Q40 WtFS4_5 5 1 B01 C01)
  let WtPS_5 := wL 5 1024 1229 1024
  addLit `WtPS_5 (WtPS_5)
  addLit `tPS_5 (gnT 10 1 28 512 wide P64 Q40 WtPS_5 5 1 B01 C01)
  let WtFS3_6 := wL 6 1024 1179 1102
  addLit `WtFS3_6 (WtFS3_6)
  addLit `tFS3_6 (gnT 10 1 28 512 wide P64 Q40 WtFS3_6 6 1 B01 C01)
  let WtFS4_6 := wL 6 1024 1213 1073
  addLit `WtFS4_6 (WtFS4_6)
  addLit `tFS4_6 (gnT 10 1 28 512 wide P64 Q40 WtFS4_6 6 1 B01 C01)
  let WtPS_6 := wL 6 1024 1229 1024
  addLit `WtPS_6 (WtPS_6)
  addLit `tPS_6 (gnT 10 1 28 512 wide P64 Q40 WtPS_6 6 1 B01 C01)
theorem B01_eq : gTB ranks [4,6,8,8] 1 = B01 := e5_eq _ _ (by decide +kernel)
theorem C01_eq : gTC ranks [4,6,8,8] 1 = C01 := e6_eq _ _ (by decide +kernel)
theorem tFS0_4_k : chT 10 1 28 512 wide P64 Q40 WtFS0_4 4 1 B01 C01 tFS0_4 = true := by
  simp only [chT, kyU, kyBU, P512G.p0, oT, cT, ← accum_eq, ← atTen]
  decide +kernel
theorem tFS0_4_ok : chT 10 1 28 512 wide P64 Q40 (wL 4 1024 1233 1058) 4 1 B01 C01 tFS0_4 = true := (by decide +kernel : WtFS0_4 = wL 4 1024 1233 1058) ▸ tFS0_4_k
theorem tFS1_4_k : chT 10 1 28 512 wide P64 Q40 WtFS1_4 4 1 B01 C01 tFS1_4 = true := by
  simp only [chT, kyU, kyBU, P512G.p0, oT, cT, ← accum_eq, ← atTen]
  decide +kernel
theorem tFS1_4_ok : chT 10 1 28 512 wide P64 Q40 (wL 4 1024 1256 1102) 4 1 B01 C01 tFS1_4 = true := (by decide +kernel : WtFS1_4 = wL 4 1024 1256 1102) ▸ tFS1_4_k
theorem tFS2_4_k : chT 10 1 28 512 wide P64 Q40 WtFS2_4 4 1 B01 C01 tFS2_4 = true := by
  simp only [chT, kyU, kyBU, P512G.p0, oT, cT, ← accum_eq, ← atTen]
  decide +kernel
theorem tFS2_4_ok : chT 10 1 28 512 wide P64 Q40 (wL 4 1024 1353 1073) 4 1 B01 C01 tFS2_4 = true := (by decide +kernel : WtFS2_4 = wL 4 1024 1353 1073) ▸ tFS2_4_k
theorem tPS_4_k : chT 10 1 28 512 wide P64 Q40 WtPS_4 4 1 B01 C01 tPS_4 = true := by
  simp only [chT, kyU, kyBU, P512G.p0, oT, cT, ← accum_eq, ← atTen]
  decide +kernel
theorem tPS_4_ok : chT 10 1 28 512 wide P64 Q40 (wL 4 1024 1476 1024) 4 1 B01 C01 tPS_4 = true := (by decide +kernel : WtPS_4 = wL 4 1024 1476 1024) ▸ tPS_4_k
theorem tFS3_5_k : chT 10 1 28 512 wide P64 Q40 WtFS3_5 5 1 B01 C01 tFS3_5 = true := by
  simp only [chT, kyU, kyBU, P512G.p0, oT, cT, ← accum_eq, ← atTen]
  decide +kernel
theorem tFS3_5_ok : chT 10 1 28 512 wide P64 Q40 (wL 5 1024 1179 1102) 5 1 B01 C01 tFS3_5 = true := (by decide +kernel : WtFS3_5 = wL 5 1024 1179 1102) ▸ tFS3_5_k
theorem tFS4_5_k : chT 10 1 28 512 wide P64 Q40 WtFS4_5 5 1 B01 C01 tFS4_5 = true := by
  simp only [chT, kyU, kyBU, P512G.p0, oT, cT, ← accum_eq, ← atTen]
  decide +kernel
theorem tFS4_5_ok : chT 10 1 28 512 wide P64 Q40 (wL 5 1024 1213 1073) 5 1 B01 C01 tFS4_5 = true := (by decide +kernel : WtFS4_5 = wL 5 1024 1213 1073) ▸ tFS4_5_k
theorem tPS_5_k : chT 10 1 28 512 wide P64 Q40 WtPS_5 5 1 B01 C01 tPS_5 = true := by
  simp only [chT, kyU, kyBU, P512G.p0, oT, cT, ← accum_eq, ← atTen]
  decide +kernel
theorem tPS_5_ok : chT 10 1 28 512 wide P64 Q40 (wL 5 1024 1229 1024) 5 1 B01 C01 tPS_5 = true := (by decide +kernel : WtPS_5 = wL 5 1024 1229 1024) ▸ tPS_5_k
theorem tFS3_6_k : chT 10 1 28 512 wide P64 Q40 WtFS3_6 6 1 B01 C01 tFS3_6 = true := by
  apply transferTail tFS3_5_k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  simp only [kyU, kyBU, P512G.p0, oT, cT, ← accum_eq, ← atTen]
  decide +kernel
theorem tFS3_6_ok : chT 10 1 28 512 wide P64 Q40 (wL 6 1024 1179 1102) 6 1 B01 C01 tFS3_6 = true := (by decide +kernel : WtFS3_6 = wL 6 1024 1179 1102) ▸ tFS3_6_k
theorem tFS4_6_k : chT 10 1 28 512 wide P64 Q40 WtFS4_6 6 1 B01 C01 tFS4_6 = true := by
  apply transferTail tFS4_5_k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  simp only [kyU, kyBU, P512G.p0, oT, cT, ← accum_eq, ← atTen]
  decide +kernel
theorem tFS4_6_ok : chT 10 1 28 512 wide P64 Q40 (wL 6 1024 1213 1073) 6 1 B01 C01 tFS4_6 = true := (by decide +kernel : WtFS4_6 = wL 6 1024 1213 1073) ▸ tFS4_6_k
theorem tPS_6_k : chT 10 1 28 512 wide P64 Q40 WtPS_6 6 1 B01 C01 tPS_6 = true := by
  apply transferTail tPS_5_k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  simp only [kyU, kyBU, P512G.p0, oT, cT, ← accum_eq, ← atTen]
  decide +kernel
theorem tPS_6_ok : chT 10 1 28 512 wide P64 Q40 (wL 6 1024 1229 1024) 6 1 B01 C01 tPS_6 = true := (by decide +kernel : WtPS_6 = wL 6 1024 1229 1024) ▸ tPS_6_k
run_cmd do
  let B02 := gTB ranks [4,6,8,8] 2
  Pair54.Split.proofTable `B02 (B02)
  let C02 := gTC ranks [4,6,8,8] 2
  Pair54.Split.proofTable `C02 (C02)
  let WtFS3_2 := wL 2 1024 1179 1102
  addLit `WtFS3_2 (WtFS3_2)
  addLit `tFS3_2 (gnT 10 1 28 512 wide P64 Q40 WtFS3_2 2 2 B02 C02)
  let WtFS4_2 := wL 2 1024 1213 1073
  addLit `WtFS4_2 (WtFS4_2)
  addLit `tFS4_2 (gnT 10 1 28 512 wide P64 Q40 WtFS4_2 2 2 B02 C02)
  let WtPS_2 := wL 2 1024 1229 1024
  addLit `WtPS_2 (WtPS_2)
  addLit `tPS_2 (gnT 10 1 28 512 wide P64 Q40 WtPS_2 2 2 B02 C02)
theorem B02_eq : gTB ranks [4,6,8,8] 2 = B02 := e5_eq _ _ (by decide +kernel)
theorem C02_eq : gTC ranks [4,6,8,8] 2 = C02 := e6_eq _ _ (by decide +kernel)
theorem tFS3_2_k : chT 10 1 28 512 wide P64 Q40 WtFS3_2 2 2 B02 C02 tFS3_2 = true := by
  apply transferTail tFS3_5_k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  simp only [kyU, kyBU, P512G.p0, oT, cT, ← accum_eq, ← atTen]
  decide +kernel
theorem tFS3_2_ok : chT 10 1 28 512 wide P64 Q40 (wL 2 1024 1179 1102) 2 2 B02 C02 tFS3_2 = true := (by decide +kernel : WtFS3_2 = wL 2 1024 1179 1102) ▸ tFS3_2_k
theorem tFS4_2_k : chT 10 1 28 512 wide P64 Q40 WtFS4_2 2 2 B02 C02 tFS4_2 = true := by
  apply transferTail tFS4_5_k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  simp only [kyU, kyBU, P512G.p0, oT, cT, ← accum_eq, ← atTen]
  decide +kernel
theorem tFS4_2_ok : chT 10 1 28 512 wide P64 Q40 (wL 2 1024 1213 1073) 2 2 B02 C02 tFS4_2 = true := (by decide +kernel : WtFS4_2 = wL 2 1024 1213 1073) ▸ tFS4_2_k
theorem tPS_2_k : chT 10 1 28 512 wide P64 Q40 WtPS_2 2 2 B02 C02 tPS_2 = true := by
  apply transferTail tPS_5_k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  simp only [kyU, kyBU, P512G.p0, oT, cT, ← accum_eq, ← atTen]
  decide +kernel
theorem tPS_2_ok : chT 10 1 28 512 wide P64 Q40 (wL 2 1024 1229 1024) 2 2 B02 C02 tPS_2 = true := (by decide +kernel : WtPS_2 = wL 2 1024 1229 1024) ▸ tPS_2_k
run_cmd do
  let B03 := gTB ranks [4,6,8,8] 3
  Pair54.Split.proofTable `B03 (B03)
  let C03 := gTC ranks [4,6,8,8] 3
  Pair54.Split.proofTable `C03 (C03)
  let WtFS3_1 := wL 1 1024 1179 1102
  addLit `WtFS3_1 (WtFS3_1)
  addLit `tFS3_1 (gnT 10 1 28 512 wide P64 Q40 WtFS3_1 1 3 B03 C03)
  let WtFS4_1 := wL 1 1024 1213 1073
  addLit `WtFS4_1 (WtFS4_1)
  addLit `tFS4_1 (gnT 10 1 28 512 wide P64 Q40 WtFS4_1 1 3 B03 C03)
  let WtPS_1 := wL 1 1024 1229 1024
  addLit `WtPS_1 (WtPS_1)
  addLit `tPS_1 (gnT 10 1 28 512 wide P64 Q40 WtPS_1 1 3 B03 C03)
-- Partition by the avoided set above the divergence.
theorem b03Parts (i : Nat) (hi : i < 8) :
    e4 (gAs ranks [4,6,8,8] 3 (get [] (sbs (List.range 3)) i)) (get [] B03 i) = true := by
  interval_cases i <;> decide +kernel

theorem B03_eq : gTB ranks [4,6,8,8] 3 = B03 := by
  unfold gTB
  apply List.ext_getElem (by rw [mp_eq, List.length_map]; decide +kernel)
  intro i hi hj
  have h : i < (sbs (List.range 3)).length := by rwa [mp_eq,List.length_map] at hi
  have e : get [] (mp (gAs ranks [4,6,8,8] 3) (sbs (List.range 3))) i = get [] B03 i := by
    rw [get_mp [] [] _ _ h]
    exact eqL_eq e3_eq _ _ (b03Parts i h)
  simpa only [get_eq,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj,Option.getD_some] using e

theorem C03_eq : gTC ranks [4,6,8,8] 3 = C03 := e6_eq _ _ (by decide +kernel)
theorem tFS3_1_k : chT 10 1 28 512 wide P64 Q40 WtFS3_1 1 3 B03 C03 tFS3_1 = true := by
  apply transferTail tFS3_5_k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  simp only [kyU, kyBU, P512G.p0, oT, cT, ← accum_eq, ← atTen]
  decide +kernel
theorem tFS3_1_ok : chT 10 1 28 512 wide P64 Q40 (wL 1 1024 1179 1102) 1 3 B03 C03 tFS3_1 = true := (by decide +kernel : WtFS3_1 = wL 1 1024 1179 1102) ▸ tFS3_1_k
theorem tFS4_1_k : chT 10 1 28 512 wide P64 Q40 WtFS4_1 1 3 B03 C03 tFS4_1 = true := by
  apply transferTail tFS4_5_k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  simp only [kyU, kyBU, P512G.p0, oT, cT, ← accum_eq, ← atTen]
  decide +kernel
theorem tFS4_1_ok : chT 10 1 28 512 wide P64 Q40 (wL 1 1024 1213 1073) 1 3 B03 C03 tFS4_1 = true := (by decide +kernel : WtFS4_1 = wL 1 1024 1213 1073) ▸ tFS4_1_k
theorem tPS_1_k : chT 10 1 28 512 wide P64 Q40 WtPS_1 1 3 B03 C03 tPS_1 = true := by
  apply transferTail tPS_5_k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  simp only [kyU, kyBU, P512G.p0, oT, cT, ← accum_eq, ← atTen]
  decide +kernel
theorem tPS_1_ok : chT 10 1 28 512 wide P64 Q40 (wL 1 1024 1229 1024) 1 3 B03 C03 tPS_1 = true := (by decide +kernel : WtPS_1 = wL 1 1024 1229 1024) ▸ tPS_1_k
end Pair54.Local11
