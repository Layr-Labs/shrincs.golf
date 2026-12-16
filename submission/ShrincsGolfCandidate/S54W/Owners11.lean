-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Head0
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Local11
open P512G Pair54.Head0
-- The general evaluator starts with twelve zeros. With a nonzero first
-- multiplicity it writes exactly A entries, as does the running-power loop.
private theorem countLength (A : ℕ) (s : List ℕ) (g : List (List ℕ))
    (nz : Nat.beq (get 0 (get [] g 0) 0) 0 = false) :
    (owG A s g).length = A := by
  have keep : ∀ (rows : List (List ℕ)) (acc : List ℕ), acc.length = A →
      (xG A (fun r => get 0 r 0) (P512G.dot s) rows acc).length = A := by
    intro rows
    induction rows with
    | nil => exact fun _ h => h
    | cons r rs ih =>
      intro acc h
      unfold xG at ih ⊢
      simp only [fN_eq, fL_eq] at ih ⊢
      cases Nat.beq (get 0 r 0) 0
      · exact ih _ (by rw [tab, mp_eq, List.length_map, List.length_range])
      · exact ih _ h
  cases g with
  | nil => contradiction
  | cons r rs =>
    change Nat.beq (get 0 r 0) 0 = false at nz
    unfold xG at keep
    simp only [fN_eq, fL_eq] at keep
    unfold owG xG
    simp only [fN_eq, fL_eq, nz, cond_false]
    apply keep
    rw [tab, mp_eq, List.length_map, List.length_range]

private theorem runningLength (A : ℕ) (s : List ℕ) (g : List (List ℕ)) :
    (owF A s g).length = A := by
  unfold owF
  generalize he : tab A (fun _ => 0) = acc
  have h : acc.length = A := by rw [← he, tab, mp_eq, List.length_map, List.length_range]
  clear he
  induction g generalizing acc with
  | nil => exact h
  | cons c g ih =>
    simp only [fN_eq, fL_eq] at ih ⊢
    apply ih
    exact (adP_ok _ _ _).1.trans h

private def counts (A : ℕ) (s : List ℕ) (g : List (List ℕ)) :=
  cond (Nat.beq s.length 5)
    (cond (Nat.beq (get 0 (get [] g 0) 0) 0) (owG A s g) (owF A s g))
    (owG A s g)

private theorem counts_eq (A : ℕ) (s : List ℕ) (g : List (List ℕ)) :
    counts A s g = owG A s g := by
  unfold counts
  cases hs : Nat.beq s.length 5
  · rfl
  cases nz : Nat.beq (get 0 (get [] g 0) 0) 0
  · change owF A s g = owG A s g
    apply List.ext_getElem (by rw [runningLength, countLength _ _ _ nz])
    intro i hi hj
    have e := owF_eq (A := A) (Nat.eq_of_beq_eq_true hs) g (a := i)
      (by rwa [runningLength] at hi)
    simpa only [get_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj, Option.getD_some] using e
  · rfl

clit WtFQ0_0 := wL 0 1233 1233 1058
clit tFQ0_0 := gnO 10 29 28 512 1 wide P64 Q40 WtFQ0_0 local1
theorem tFQ0_0_k : chO 10 29 28 512 1 wide P64 Q40 WtFQ0_0 local1 tFQ0_0 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tFQ0_0_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 0 1233 1233 1058) local1 tFQ0_0 = true := (by decide +kernel : WtFQ0_0 = wL 0 1233 1233 1058) ▸ tFQ0_0_k
clit WtFP0_4 := wL 4 3431 1233 1058
clit tFP0_4 := gnO 10 29 28 512 1 wide P64 Q40 WtFP0_4 local1
theorem tFP0_4_k : chO 10 29 28 512 1 wide P64 Q40 WtFP0_4 local1 tFP0_4 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tFP0_4_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 4 3431 1233 1058) local1 tFP0_4 = true := (by decide +kernel : WtFP0_4 = wL 4 3431 1233 1058) ▸ tFP0_4_k
clit WtFP0_8 := wL 8 3431 1233 1058
clit tFP0_8 := gnO 10 29 28 512 1 wide P64 Q40 WtFP0_8 local1
theorem tFP0_8_k : chO 10 29 28 512 1 wide P64 Q40 WtFP0_8 local1 tFP0_8 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tFP0_8_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 8 3431 1233 1058) local1 tFP0_8 = true := (by decide +kernel : WtFP0_8 = wL 8 3431 1233 1058) ▸ tFP0_8_k
clit WtFQ1_0 := wL 0 1256 1256 1102
clit tFQ1_0 := gnO 10 29 28 512 1 wide P64 Q40 WtFQ1_0 local1
theorem tFQ1_0_k : chO 10 29 28 512 1 wide P64 Q40 WtFQ1_0 local1 tFQ1_0 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tFQ1_0_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 0 1256 1256 1102) local1 tFQ1_0 = true := (by decide +kernel : WtFQ1_0 = wL 0 1256 1256 1102) ▸ tFQ1_0_k
clit WtFP1_4 := wL 4 4096 1256 1102
clit tFP1_4 := gnO 10 29 28 512 1 wide P64 Q40 WtFP1_4 local1
theorem tFP1_4_k : chO 10 29 28 512 1 wide P64 Q40 WtFP1_4 local1 tFP1_4 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tFP1_4_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 4 4096 1256 1102) local1 tFP1_4 = true := (by decide +kernel : WtFP1_4 = wL 4 4096 1256 1102) ▸ tFP1_4_k
clit WtFP1_8 := wL 8 4096 1256 1102
clit tFP1_8 := gnO 10 29 28 512 1 wide P64 Q40 WtFP1_8 local1
theorem tFP1_8_k : chO 10 29 28 512 1 wide P64 Q40 WtFP1_8 local1 tFP1_8 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tFP1_8_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 8 4096 1256 1102) local1 tFP1_8 = true := (by decide +kernel : WtFP1_8 = wL 8 4096 1256 1102) ▸ tFP1_8_k
clit WtFQ2_0 := wL 0 1353 1353 1073
clit tFQ2_0 := gnO 10 29 28 512 1 wide P64 Q40 WtFQ2_0 local1
theorem tFQ2_0_k : chO 10 29 28 512 1 wide P64 Q40 WtFQ2_0 local1 tFQ2_0 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tFQ2_0_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 0 1353 1353 1073) local1 tFQ2_0 = true := (by decide +kernel : WtFQ2_0 = wL 0 1353 1353 1073) ▸ tFQ2_0_k
clit WtFP2_4 := wL 4 4096 1353 1073
clit tFP2_4 := gnO 10 29 28 512 1 wide P64 Q40 WtFP2_4 local1
theorem tFP2_4_k : chO 10 29 28 512 1 wide P64 Q40 WtFP2_4 local1 tFP2_4 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tFP2_4_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 4 4096 1353 1073) local1 tFP2_4 = true := (by decide +kernel : WtFP2_4 = wL 4 4096 1353 1073) ▸ tFP2_4_k
clit WtFP2_8 := wL 8 4096 1353 1073
clit tFP2_8 := gnO 10 29 28 512 1 wide P64 Q40 WtFP2_8 local1
theorem tFP2_8_k : chO 10 29 28 512 1 wide P64 Q40 WtFP2_8 local1 tFP2_8 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tFP2_8_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 8 4096 1353 1073) local1 tFP2_8 = true := (by decide +kernel : WtFP2_8 = wL 8 4096 1353 1073) ▸ tFP2_8_k
clit WtFQ3_1 := wL 1 1179 1179 1102
clit tFQ3_1 := gnO 10 29 28 512 1 wide P64 Q40 WtFQ3_1 local1
theorem tFQ3_1_k : chO 10 29 28 512 1 wide P64 Q40 WtFQ3_1 local1 tFQ3_1 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tFQ3_1_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 1 1179 1179 1102) local1 tFQ3_1 = true := (by decide +kernel : WtFQ3_1 = wL 1 1179 1179 1102) ▸ tFQ3_1_k
clit WtFP3_1 := wL 1 4096 1179 1102
clit tFP3_1 := gnO 10 29 28 512 1 wide P64 Q40 WtFP3_1 local1
theorem tFP3_1_k : chO 10 29 28 512 1 wide P64 Q40 WtFP3_1 local1 tFP3_1 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tFP3_1_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 1 4096 1179 1102) local1 tFP3_1 = true := (by decide +kernel : WtFP3_1 = wL 1 4096 1179 1102) ▸ tFP3_1_k
clit WtFQ3_2 := wL 2 1179 1179 1102
clit tFQ3_2 := gnO 10 29 28 512 1 wide P64 Q40 WtFQ3_2 local1
theorem tFQ3_2_k : chO 10 29 28 512 1 wide P64 Q40 WtFQ3_2 local1 tFQ3_2 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tFQ3_2_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 2 1179 1179 1102) local1 tFQ3_2 = true := (by decide +kernel : WtFQ3_2 = wL 2 1179 1179 1102) ▸ tFQ3_2_k
clit WtFP3_2 := wL 2 4096 1179 1102
clit tFP3_2 := gnO 10 29 28 512 1 wide P64 Q40 WtFP3_2 local1
theorem tFP3_2_k : chO 10 29 28 512 1 wide P64 Q40 WtFP3_2 local1 tFP3_2 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tFP3_2_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 2 4096 1179 1102) local1 tFP3_2 = true := (by decide +kernel : WtFP3_2 = wL 2 4096 1179 1102) ▸ tFP3_2_k
-- In the Q rows the two distinguished weights coincide. Only the
-- residue modulo four affects wL. Reuse its table and check the original
-- weight vector at every offset in the corresponding _ok proof.
def WtFQ3_5 := WtFQ3_1
def tFQ3_5 := tFQ3_1
theorem tFQ3_5_k : chO 10 29 28 512 1 wide P64 Q40 WtFQ3_5 local1 tFQ3_5 = true := tFQ3_1_k
theorem tFQ3_5_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 5 1179 1179 1102) local1 tFQ3_5 = true := (by decide +kernel : WtFQ3_5 = wL 5 1179 1179 1102) ▸ tFQ3_5_k
clit WtFP3_5 := wL 5 4096 1179 1102
clit tFP3_5 := gnO 10 29 28 512 1 wide P64 Q40 WtFP3_5 local1
theorem tFP3_5_k : chO 10 29 28 512 1 wide P64 Q40 WtFP3_5 local1 tFP3_5 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tFP3_5_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 5 4096 1179 1102) local1 tFP3_5 = true := (by decide +kernel : WtFP3_5 = wL 5 4096 1179 1102) ▸ tFP3_5_k
def WtFQ3_6 := WtFQ3_2
def tFQ3_6 := tFQ3_2
theorem tFQ3_6_k : chO 10 29 28 512 1 wide P64 Q40 WtFQ3_6 local1 tFQ3_6 = true := tFQ3_2_k
theorem tFQ3_6_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 6 1179 1179 1102) local1 tFQ3_6 = true := (by decide +kernel : WtFQ3_6 = wL 6 1179 1179 1102) ▸ tFQ3_6_k
clit WtFP3_6 := wL 6 4096 1179 1102
clit tFP3_6 := gnO 10 29 28 512 1 wide P64 Q40 WtFP3_6 local1
theorem tFP3_6_k : chO 10 29 28 512 1 wide P64 Q40 WtFP3_6 local1 tFP3_6 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tFP3_6_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 6 4096 1179 1102) local1 tFP3_6 = true := (by decide +kernel : WtFP3_6 = wL 6 4096 1179 1102) ▸ tFP3_6_k
def WtFQ3_9 := WtFQ3_1
def tFQ3_9 := tFQ3_1
theorem tFQ3_9_k : chO 10 29 28 512 1 wide P64 Q40 WtFQ3_9 local1 tFQ3_9 = true := tFQ3_1_k
theorem tFQ3_9_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 9 1179 1179 1102) local1 tFQ3_9 = true := (by decide +kernel : WtFQ3_9 = wL 9 1179 1179 1102) ▸ tFQ3_9_k
clit WtFP3_9 := wL 9 4096 1179 1102
clit tFP3_9 := gnO 10 29 28 512 1 wide P64 Q40 WtFP3_9 local1
theorem tFP3_9_k : chO 10 29 28 512 1 wide P64 Q40 WtFP3_9 local1 tFP3_9 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tFP3_9_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 9 4096 1179 1102) local1 tFP3_9 = true := (by decide +kernel : WtFP3_9 = wL 9 4096 1179 1102) ▸ tFP3_9_k
def WtFQ3_10 := WtFQ3_2
def tFQ3_10 := tFQ3_2
theorem tFQ3_10_k : chO 10 29 28 512 1 wide P64 Q40 WtFQ3_10 local1 tFQ3_10 = true := tFQ3_2_k
theorem tFQ3_10_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 10 1179 1179 1102) local1 tFQ3_10 = true := (by decide +kernel : WtFQ3_10 = wL 10 1179 1179 1102) ▸ tFQ3_10_k
clit WtFP3_10 := wL 10 4096 1179 1102
clit tFP3_10 := gnO 10 29 28 512 1 wide P64 Q40 WtFP3_10 local1
theorem tFP3_10_k : chO 10 29 28 512 1 wide P64 Q40 WtFP3_10 local1 tFP3_10 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tFP3_10_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 10 4096 1179 1102) local1 tFP3_10 = true := (by decide +kernel : WtFP3_10 = wL 10 4096 1179 1102) ▸ tFP3_10_k
clit WtFQ4_1 := wL 1 1213 1213 1073
clit tFQ4_1 := gnO 10 29 28 512 1 wide P64 Q40 WtFQ4_1 local1
theorem tFQ4_1_k : chO 10 29 28 512 1 wide P64 Q40 WtFQ4_1 local1 tFQ4_1 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tFQ4_1_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 1 1213 1213 1073) local1 tFQ4_1 = true := (by decide +kernel : WtFQ4_1 = wL 1 1213 1213 1073) ▸ tFQ4_1_k
clit WtFP4_1 := wL 1 4096 1213 1073
clit tFP4_1 := gnO 10 29 28 512 1 wide P64 Q40 WtFP4_1 local1
theorem tFP4_1_k : chO 10 29 28 512 1 wide P64 Q40 WtFP4_1 local1 tFP4_1 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tFP4_1_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 1 4096 1213 1073) local1 tFP4_1 = true := (by decide +kernel : WtFP4_1 = wL 1 4096 1213 1073) ▸ tFP4_1_k
clit WtFQ4_2 := wL 2 1213 1213 1073
clit tFQ4_2 := gnO 10 29 28 512 1 wide P64 Q40 WtFQ4_2 local1
theorem tFQ4_2_k : chO 10 29 28 512 1 wide P64 Q40 WtFQ4_2 local1 tFQ4_2 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tFQ4_2_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 2 1213 1213 1073) local1 tFQ4_2 = true := (by decide +kernel : WtFQ4_2 = wL 2 1213 1213 1073) ▸ tFQ4_2_k
clit WtFP4_2 := wL 2 4096 1213 1073
clit tFP4_2 := gnO 10 29 28 512 1 wide P64 Q40 WtFP4_2 local1
theorem tFP4_2_k : chO 10 29 28 512 1 wide P64 Q40 WtFP4_2 local1 tFP4_2 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tFP4_2_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 2 4096 1213 1073) local1 tFP4_2 = true := (by decide +kernel : WtFP4_2 = wL 2 4096 1213 1073) ▸ tFP4_2_k
def WtFQ4_5 := WtFQ4_1
def tFQ4_5 := tFQ4_1
theorem tFQ4_5_k : chO 10 29 28 512 1 wide P64 Q40 WtFQ4_5 local1 tFQ4_5 = true := tFQ4_1_k
theorem tFQ4_5_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 5 1213 1213 1073) local1 tFQ4_5 = true := (by decide +kernel : WtFQ4_5 = wL 5 1213 1213 1073) ▸ tFQ4_5_k
clit WtFP4_5 := wL 5 4096 1213 1073
clit tFP4_5 := gnO 10 29 28 512 1 wide P64 Q40 WtFP4_5 local1
theorem tFP4_5_k : chO 10 29 28 512 1 wide P64 Q40 WtFP4_5 local1 tFP4_5 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tFP4_5_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 5 4096 1213 1073) local1 tFP4_5 = true := (by decide +kernel : WtFP4_5 = wL 5 4096 1213 1073) ▸ tFP4_5_k
def WtFQ4_6 := WtFQ4_2
def tFQ4_6 := tFQ4_2
theorem tFQ4_6_k : chO 10 29 28 512 1 wide P64 Q40 WtFQ4_6 local1 tFQ4_6 = true := tFQ4_2_k
theorem tFQ4_6_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 6 1213 1213 1073) local1 tFQ4_6 = true := (by decide +kernel : WtFQ4_6 = wL 6 1213 1213 1073) ▸ tFQ4_6_k
clit WtFP4_6 := wL 6 4096 1213 1073
clit tFP4_6 := gnO 10 29 28 512 1 wide P64 Q40 WtFP4_6 local1
theorem tFP4_6_k : chO 10 29 28 512 1 wide P64 Q40 WtFP4_6 local1 tFP4_6 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tFP4_6_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 6 4096 1213 1073) local1 tFP4_6 = true := (by decide +kernel : WtFP4_6 = wL 6 4096 1213 1073) ▸ tFP4_6_k
def WtFQ4_9 := WtFQ4_1
def tFQ4_9 := tFQ4_1
theorem tFQ4_9_k : chO 10 29 28 512 1 wide P64 Q40 WtFQ4_9 local1 tFQ4_9 = true := tFQ4_1_k
theorem tFQ4_9_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 9 1213 1213 1073) local1 tFQ4_9 = true := (by decide +kernel : WtFQ4_9 = wL 9 1213 1213 1073) ▸ tFQ4_9_k
clit WtFP4_9 := wL 9 4096 1213 1073
clit tFP4_9 := gnO 10 29 28 512 1 wide P64 Q40 WtFP4_9 local1
theorem tFP4_9_k : chO 10 29 28 512 1 wide P64 Q40 WtFP4_9 local1 tFP4_9 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tFP4_9_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 9 4096 1213 1073) local1 tFP4_9 = true := (by decide +kernel : WtFP4_9 = wL 9 4096 1213 1073) ▸ tFP4_9_k
def WtFQ4_10 := WtFQ4_2
def tFQ4_10 := tFQ4_2
theorem tFQ4_10_k : chO 10 29 28 512 1 wide P64 Q40 WtFQ4_10 local1 tFQ4_10 = true := tFQ4_2_k
theorem tFQ4_10_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 10 1213 1213 1073) local1 tFQ4_10 = true := (by decide +kernel : WtFQ4_10 = wL 10 1213 1213 1073) ▸ tFQ4_10_k
clit WtFP4_10 := wL 10 4096 1213 1073
clit tFP4_10 := gnO 10 29 28 512 1 wide P64 Q40 WtFP4_10 local1
theorem tFP4_10_k : chO 10 29 28 512 1 wide P64 Q40 WtFP4_10 local1 tFP4_10 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tFP4_10_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 10 4096 1213 1073) local1 tFP4_10 = true := (by decide +kernel : WtFP4_10 = wL 10 4096 1213 1073) ▸ tFP4_10_k
clit WtPQ_0 := wL 0 1476 1476 1024
clit tPQ_0 := gnO 10 29 28 512 1 wide P64 Q40 WtPQ_0 local1
theorem tPQ_0_k : chO 10 29 28 512 1 wide P64 Q40 WtPQ_0 local1 tPQ_0 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tPQ_0_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 0 1476 1476 1024) local1 tPQ_0 = true := (by decide +kernel : WtPQ_0 = wL 0 1476 1476 1024) ▸ tPQ_0_k
clit WtPP_4 := wL 4 4096 1476 1024
clit tPP_4 := gnO 10 29 28 512 1 wide P64 Q40 WtPP_4 local1
theorem tPP_4_k : chO 10 29 28 512 1 wide P64 Q40 WtPP_4 local1 tPP_4 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tPP_4_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 4 4096 1476 1024) local1 tPP_4 = true := (by decide +kernel : WtPP_4 = wL 4 4096 1476 1024) ▸ tPP_4_k
clit WtPP_8 := wL 8 4096 1476 1024
clit tPP_8 := gnO 10 29 28 512 1 wide P64 Q40 WtPP_8 local1
theorem tPP_8_k : chO 10 29 28 512 1 wide P64 Q40 WtPP_8 local1 tPP_8 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tPP_8_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 8 4096 1476 1024) local1 tPP_8 = true := (by decide +kernel : WtPP_8 = wL 8 4096 1476 1024) ▸ tPP_8_k
clit WtPQ_1 := wL 1 1229 1229 1024
clit tPQ_1 := gnO 10 29 28 512 1 wide P64 Q40 WtPQ_1 local1
theorem tPQ_1_k : chO 10 29 28 512 1 wide P64 Q40 WtPQ_1 local1 tPQ_1 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tPQ_1_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 1 1229 1229 1024) local1 tPQ_1 = true := (by decide +kernel : WtPQ_1 = wL 1 1229 1229 1024) ▸ tPQ_1_k
clit WtPP_1 := wL 1 4096 1229 1024
clit tPP_1 := gnO 10 29 28 512 1 wide P64 Q40 WtPP_1 local1
theorem tPP_1_k : chO 10 29 28 512 1 wide P64 Q40 WtPP_1 local1 tPP_1 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tPP_1_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 1 4096 1229 1024) local1 tPP_1 = true := (by decide +kernel : WtPP_1 = wL 1 4096 1229 1024) ▸ tPP_1_k
clit WtPQ_2 := wL 2 1229 1229 1024
clit tPQ_2 := gnO 10 29 28 512 1 wide P64 Q40 WtPQ_2 local1
theorem tPQ_2_k : chO 10 29 28 512 1 wide P64 Q40 WtPQ_2 local1 tPQ_2 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tPQ_2_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 2 1229 1229 1024) local1 tPQ_2 = true := (by decide +kernel : WtPQ_2 = wL 2 1229 1229 1024) ▸ tPQ_2_k
clit WtPP_2 := wL 2 4096 1229 1024
clit tPP_2 := gnO 10 29 28 512 1 wide P64 Q40 WtPP_2 local1
theorem tPP_2_k : chO 10 29 28 512 1 wide P64 Q40 WtPP_2 local1 tPP_2 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tPP_2_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 2 4096 1229 1024) local1 tPP_2 = true := (by decide +kernel : WtPP_2 = wL 2 4096 1229 1024) ▸ tPP_2_k
def WtPQ_5 := WtPQ_1
def tPQ_5 := tPQ_1
theorem tPQ_5_k : chO 10 29 28 512 1 wide P64 Q40 WtPQ_5 local1 tPQ_5 = true := tPQ_1_k
theorem tPQ_5_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 5 1229 1229 1024) local1 tPQ_5 = true := (by decide +kernel : WtPQ_5 = wL 5 1229 1229 1024) ▸ tPQ_5_k
clit WtPP_5 := wL 5 4096 1229 1024
clit tPP_5 := gnO 10 29 28 512 1 wide P64 Q40 WtPP_5 local1
theorem tPP_5_k : chO 10 29 28 512 1 wide P64 Q40 WtPP_5 local1 tPP_5 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tPP_5_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 5 4096 1229 1024) local1 tPP_5 = true := (by decide +kernel : WtPP_5 = wL 5 4096 1229 1024) ▸ tPP_5_k
def WtPQ_6 := WtPQ_2
def tPQ_6 := tPQ_2
theorem tPQ_6_k : chO 10 29 28 512 1 wide P64 Q40 WtPQ_6 local1 tPQ_6 = true := tPQ_2_k
theorem tPQ_6_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 6 1229 1229 1024) local1 tPQ_6 = true := (by decide +kernel : WtPQ_6 = wL 6 1229 1229 1024) ▸ tPQ_6_k
clit WtPP_6 := wL 6 4096 1229 1024
clit tPP_6 := gnO 10 29 28 512 1 wide P64 Q40 WtPP_6 local1
theorem tPP_6_k : chO 10 29 28 512 1 wide P64 Q40 WtPP_6 local1 tPP_6 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tPP_6_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 6 4096 1229 1024) local1 tPP_6 = true := (by decide +kernel : WtPP_6 = wL 6 4096 1229 1024) ▸ tPP_6_k
def WtPQ_9 := WtPQ_1
def tPQ_9 := tPQ_1
theorem tPQ_9_k : chO 10 29 28 512 1 wide P64 Q40 WtPQ_9 local1 tPQ_9 = true := tPQ_1_k
theorem tPQ_9_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 9 1229 1229 1024) local1 tPQ_9 = true := (by decide +kernel : WtPQ_9 = wL 9 1229 1229 1024) ▸ tPQ_9_k
clit WtPP_9 := wL 9 4096 1229 1024
clit tPP_9 := gnO 10 29 28 512 1 wide P64 Q40 WtPP_9 local1
theorem tPP_9_k : chO 10 29 28 512 1 wide P64 Q40 WtPP_9 local1 tPP_9 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tPP_9_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 9 4096 1229 1024) local1 tPP_9 = true := (by decide +kernel : WtPP_9 = wL 9 4096 1229 1024) ▸ tPP_9_k
def WtPQ_10 := WtPQ_2
def tPQ_10 := tPQ_2
theorem tPQ_10_k : chO 10 29 28 512 1 wide P64 Q40 WtPQ_10 local1 tPQ_10 = true := tPQ_2_k
theorem tPQ_10_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 10 1229 1229 1024) local1 tPQ_10 = true := (by decide +kernel : WtPQ_10 = wL 10 1229 1229 1024) ▸ tPQ_10_k
clit WtPP_10 := wL 10 4096 1229 1024
clit tPP_10 := gnO 10 29 28 512 1 wide P64 Q40 WtPP_10 local1
theorem tPP_10_k : chO 10 29 28 512 1 wide P64 Q40 WtPP_10 local1 tPP_10 = true := by
  simp only [chO, kyOU, ← counts_eq]
  decide +kernel
theorem tPP_10_ok : chO 10 29 28 512 1 wide P64 Q40 (wL 10 4096 1229 1024) local1 tPP_10 = true := (by decide +kernel : WtPP_10 = wL 10 4096 1229 1024) ▸ tPP_10_k
end Pair54.Local11
