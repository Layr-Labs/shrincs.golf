import ShrincsGolfCandidate.W2.Prob.Geometric
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Exact Concrete Acceptance Probabilities for Wave 2 Grinding Predicates

Proves against uniform `BitVec 256`:
* **`powGood` (`H_msg` PoW):**
  `goodProb powGood = 110 / 2^24`, `badProb powGood = 1 - 110 / 2^24`.
* **`wotsDigestGood` (WOTS+C `w = 64, ℓ = 20, b₀ = 8, S_t = 660`):**
  Exact count `|A(20, 64, 660)| = 5,975,499,113,246,168,898,441,896,884,886,260` via the 11-term
  inclusion-exclusion identity (zero DP tables, zero kernel recursion), giving
  `7 / 400,000 ≤ goodProb wotsDigestGood` and `badProb wotsDigestGood ≤ 1 - 7 / 400,000`.
-/

namespace ShrincsGolfCandidate.W2.Prob
open OracleComp ShrincsGolf OracleComp.EvalDist ShrincsGolfCandidate.W2.Spec Finset
open scoped ENNReal NNReal

/-! ### Helper: `badProb` upper bound from `goodProb` lower bound -/

theorem badProb_le_of_goodProb_ge {good : BitVec 256 → Bool} {p : ℝ≥0} (hp1 : p ≤ 1)
    (hgood : (p : ℝ≥0∞) ≤ goodProb good) :
    badProb good ≤ ((1 - p : ℝ≥0) : ℝ≥0∞) := by
  have hsum := goodProb_add_badProb good
  have h1 : (p : ℝ≥0∞) + badProb good ≤ 1 := by
    calc (p : ℝ≥0∞) + badProb good ≤ goodProb good + badProb good := by gcongr
      _ = 1 := hsum
  have hsub : (1 : ℝ≥0∞) = (p : ℝ≥0∞) + ((1 - p : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le hp1, ENNReal.coe_one]
  rw [hsub] at h1
  exact (ENNReal.add_le_add_iff_left ENNReal.coe_ne_top).mp h1

theorem badProb_le_ofReal_of_nnreal {good : BitVec 256 → Bool} {p : ℝ≥0} (hp1 : p ≤ 1)
    (h : badProb good ≤ ((1 - p : ℝ≥0) : ℝ≥0∞)) :
    badProb good ≤ ENNReal.ofReal (1 - (p : ℝ)) := by
  have hnn : (0 : ℝ) ≤ 1 - (p : ℝ) := by
    have : (p : ℝ) ≤ 1 := by exact_mod_cast hp1
    linarith
  have heq : ENNReal.ofReal (1 - (p : ℝ)) = ((1 - p : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal hnn]
    congr 1
    ext
    simp [NNReal.coe_sub hp1]
  rwa [heq]

/-! ### 1. Exact `H_msg` PoW + PORS+FP acceptance probability (`≥ 799 / 10^8`) -/

/-- Pack `(powVal, pos, idxs, pad)` back into a 256-bit `H_msg` digest. -/
def hmsgPack (pv : BitVec 8) (pos : BitVec 44) (idxs : Fin 9 → BitVec 17)
    (pad : BitVec 51) : BitVec 256 :=
  let w0 : BitVec 64 := leCat (leCat pos (pad.extractLsb' 0 12)) pv
  let w1 : BitVec 64 := leCat (leCatVec (fun j : Fin 3 => idxs ⟨j.val, by omega⟩)) (pad.extractLsb' 12 13)
  let w2 : BitVec 64 := leCat (leCatVec (fun j : Fin 3 => idxs ⟨3 + j.val, by omega⟩)) (pad.extractLsb' 25 13)
  let w3 : BitVec 64 := leCat (leCatVec (fun j : Fin 3 => idxs ⟨6 + j.val, by omega⟩)) (pad.extractLsb' 38 13)
  leCat (leCat w0 w1) (leCat w2 w3)

/-- Unused 51 bits of an `H_msg` digest (12 bits in `w0` + 13 bits in each of `w1, w2, w3`). -/
def hmsgPad (d : BitVec 256) : BitVec 51 :=
  leCat (d.extractLsb' 44 12)
    (leCat (d.extractLsb' 115 13) (leCat (d.extractLsb' 179 13) (d.extractLsb' 243 13)))

/-- Exact bijection splitting `BitVec 256` into `(powVal, pos, porsIdxs, unusedPad)`. -/
def equivHmsg : BitVec 256 ≃ BitVec 8 × BitVec 44 × (Fin 9 → BitVec 17) × BitVec 51 where
  toFun d := (powVal d, hmsgPos d, hmsgForsIdx d, hmsgPad d)
  invFun p := hmsgPack p.1 p.2.1 p.2.2.1 p.2.2.2
  left_inv d := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [hmsgPack, getLsbD_leCat]
    by_cases h128 : i < 128
    · rw [if_pos h128]
      by_cases h64 : i < 64
      · rw [if_pos h64]
        by_cases h56 : i < 56
        · rw [if_pos h56]
          by_cases h44 : i < 44
          · simp [h44, hmsgPos, BitVec.getLsbD_extractLsb']
          · simp [h44, hmsgPad, BitVec.getLsbD_extractLsb', getLsbD_leCat,
              show i - 44 < 12 by omega, show 44 + (i - 44) = i by omega]
        · simp [h56, powVal, BitVec.getLsbD_extractLsb', show i - 56 < 8 by omega,
            show 56 + (i - 56) = i by omega]
      · rw [if_neg h64]
        by_cases h51 : i - 64 < 51
        · rw [if_pos h51, getLsbD_leCatVec]
          have hlt : i - 64 < 3 * 17 := by omega
          rw [dif_pos hlt]
          simp only [hmsgForsIdx, show (i - 64) / 17 < 3 by omega, ↓reduceIte,
            BitVec.getLsbD_extractLsb', show (i - 64) % 17 < 17 by omega, decide_true,
            Bool.true_and, show 64 + 17 * ((i - 64) / 17) + (i - 64) % 17 = i by omega]
        · rw [if_neg h51]
          simp only [hmsgPad, BitVec.getLsbD_extractLsb', getLsbD_leCat,
            show i - 64 - 51 < 13 by omega, decide_true, Bool.true_and,
            show ¬ (12 + (i - 64 - 51) < 12) by omega, ↓reduceIte,
            show 12 + (i - 64 - 51) - 12 < 13 by omega,
            show 115 + (12 + (i - 64 - 51) - 12) = i by omega]
    · rw [if_neg h128]
      by_cases h192 : i - 128 < 64
      · rw [if_pos h192]
        by_cases h51 : i - 128 < 51
        · rw [if_pos h51, getLsbD_leCatVec]
          have hlt : i - 128 < 3 * 17 := by omega
          rw [dif_pos hlt]
          simp only [hmsgForsIdx, show ¬ (3 + (i - 128) / 17 < 3) by omega,
            show 3 + (i - 128) / 17 < 6 by omega, ↓reduceIte,
            BitVec.getLsbD_extractLsb', show (i - 128) % 17 < 17 by omega, decide_true,
            Bool.true_and, show 3 + (i - 128) / 17 - 3 = (i - 128) / 17 by omega,
            show 128 + 17 * ((i - 128) / 17) + (i - 128) % 17 = i by omega]
        · rw [if_neg h51]
          simp only [hmsgPad, BitVec.getLsbD_extractLsb', getLsbD_leCat,
            show i - 128 - 51 < 13 by omega, decide_true, Bool.true_and,
            show ¬ (25 + (i - 128 - 51) < 12) by omega, ↓reduceIte,
            show ¬ (25 + (i - 128 - 51) - 12 < 13) by omega,
            show 25 + (i - 128 - 51) - 12 - 13 < 13 by omega,
            show 179 + (25 + (i - 128 - 51) - 12 - 13) = i by omega]
      · rw [if_neg h192]
        by_cases h51 : i - 128 - 64 < 51
        · rw [if_pos h51, getLsbD_leCatVec]
          have hlt : i - 128 - 64 < 3 * 17 := by omega
          rw [dif_pos hlt]
          simp only [hmsgForsIdx, show ¬ (6 + (i - 128 - 64) / 17 < 3) by omega,
            show ¬ (6 + (i - 128 - 64) / 17 < 6) by omega, ↓reduceIte,
            BitVec.getLsbD_extractLsb', show (i - 128 - 64) % 17 < 17 by omega, decide_true,
            Bool.true_and, show 6 + (i - 128 - 64) / 17 - 6 = (i - 128 - 64) / 17 by omega,
            show 192 + 17 * ((i - 128 - 64) / 17) + (i - 128 - 64) % 17 = i by omega]
        · rw [if_neg h51]
          simp only [hmsgPad, BitVec.getLsbD_extractLsb', getLsbD_leCat,
            show i - 128 - 64 - 51 < 13 by omega, decide_true, Bool.true_and,
            show ¬ (38 + (i - 128 - 64 - 51) < 12) by omega, ↓reduceIte,
            show ¬ (38 + (i - 128 - 64 - 51) - 12 < 13) by omega,
            show ¬ (38 + (i - 128 - 64 - 51) - 12 - 13 < 13) by omega,
            show 38 + (i - 128 - 64 - 51) - 12 - 13 - 13 < 13 by omega,
            show 243 + (38 + (i - 128 - 64 - 51) - 12 - 13 - 13) = i by omega]
  right_inv p := by
    rcases p with ⟨pv, pos, idxs, pad⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [powVal, hmsgPack, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
        getLsbD_leCat, show 56 + k < 128 by omega, show 56 + k < 64 by omega,
        show ¬ (56 + k < 56) by omega, ↓reduceIte, show 56 + k - 56 = k by omega]
    · apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [hmsgPos, hmsgPack, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
        getLsbD_leCat, show k < 128 by omega, show k < 64 by omega, show k < 56 by omega,
        show k < 44 by omega, ↓reduceIte, Nat.zero_add]
    · funext t
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [hmsgForsIdx, hmsgPack]
      by_cases ht3 : t.val < 3
      · simp only [ht3, ↓reduceIte, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
          getLsbD_leCat, show 64 + 17 * t.val + k < 128 by omega,
          show ¬ (64 + 17 * t.val + k < 64) by omega,
          show 64 + 17 * t.val + k - 64 < 51 by omega, getLsbD_leCatVec, dite_true]
        have hdiv : (64 + 17 * t.val + k - 64) / 17 = t.val := by omega
        have hmod : (64 + 17 * t.val + k - 64) % 17 = k := by omega
        simp [hdiv, hmod]
      · by_cases ht6 : t.val < 6
        · simp only [ht3, ht6, ↓reduceIte, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
            getLsbD_leCat, show ¬ (128 + 17 * (t.val - 3) + k < 128) by omega,
            show 128 + 17 * (t.val - 3) + k - 128 < 64 by omega,
            show 128 + 17 * (t.val - 3) + k - 128 < 51 by omega, getLsbD_leCatVec, dite_true]
          have hdiv : 3 + (128 + 17 * (t.val - 3) + k - 128) / 17 = t.val := by omega
          have hmod : (128 + 17 * (t.val - 3) + k - 128) % 17 = k := by omega
          simp [hdiv, hmod]
        · simp only [ht3, ht6, ↓reduceIte, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
            getLsbD_leCat, show ¬ (192 + 17 * (t.val - 6) + k < 128) by omega,
            show ¬ (192 + 17 * (t.val - 6) + k - 128 < 64) by omega,
            show 192 + 17 * (t.val - 6) + k - 128 - 64 < 51 by omega, getLsbD_leCatVec, dite_true]
          have hdiv : 6 + (192 + 17 * (t.val - 6) + k - 128 - 64) / 17 = t.val := by omega
          have hmod : (192 + 17 * (t.val - 6) + k - 128 - 64) % 17 = k := by omega
          simp [hdiv, hmod]
    · apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [hmsgPad, hmsgPack, getLsbD_leCat]
      by_cases h12 : k < 12
      · simp only [h12, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and,
          getLsbD_leCat, show 44 + k < 128 by omega, show 44 + k < 64 by omega,
          show 44 + k < 56 by omega, show ¬ (44 + k < 44) by omega,
          show 44 + k - 44 < 12 by omega, show 44 + k - 44 = k by omega, Nat.zero_add]
      · by_cases h25 : k - 12 < 13
        · simp only [h12, h25, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and,
            getLsbD_leCat, show 115 + (k - 12) < 128 by omega,
            show ¬ (115 + (k - 12) < 64) by omega,
            show ¬ (115 + (k - 12) - 64 < 51) by omega,
            show 115 + (k - 12) - 64 - 51 < 13 by omega,
            show 12 + (115 + (k - 12) - 64 - 51) = k by omega]
        · by_cases h38 : k - 12 - 13 < 13
          · simp only [h12, h25, h38, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and,
              getLsbD_leCat, show ¬ (179 + (k - 12 - 13) < 128) by omega,
              show 179 + (k - 12 - 13) - 128 < 64 by omega,
              show ¬ (179 + (k - 12 - 13) - 128 < 51) by omega,
              show 179 + (k - 12 - 13) - 128 - 51 < 13 by omega,
              show 25 + (179 + (k - 12 - 13) - 128 - 51) = k by omega]
          · simp only [h12, h25, h38, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and,
              getLsbD_leCat, show k - 12 - 13 - 13 < 13 by omega,
              show ¬ (243 + (k - 12 - 13 - 13) < 128) by omega,
              show ¬ (243 + (k - 12 - 13 - 13) - 128 < 64) by omega,
              show ¬ (243 + (k - 12 - 13 - 13) - 128 - 64 < 51) by omega,
              show 243 + (k - 12 - 13 - 13) - 128 - 64 - 51 < 13 by omega,
              show 38 + (243 + (k - 12 - 13 - 13) - 128 - 64 - 51) = k by omega]

/-! #### Exact structural `List Nat` DP for PORS+FP Octopus subset counts -/

private def OCT_CAP : Nat := 95

private def polyGet (p : List Nat) (m : Nat) : Nat := p.getD m 0

private def addP : List Nat → List Nat → List Nat
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (x + y) :: addP xs ys

private def scaleP (c : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => (c * x) :: scaleP c xs

private def truncP : Nat → List Nat → List Nat
  | 0, _ => []
  | _, [] => []
  | k + 1, x :: xs => x :: truncP k xs

private def shift1P : List Nat → List Nat
  | [] => []
  | xs => 0 :: xs

private def mulP (cap : Nat) : List Nat → List Nat → List Nat
  | [], _ => []
  | x :: xs, b =>
      match cap with
      | 0 => []
      | c + 1 => addP (truncP (c + 1) (scaleP x b)) (0 :: mulP c xs b)

private def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

private theorem polyGet_nil (m : Nat) : polyGet [] m = 0 := rfl

private theorem polyGet_cons_zero (x : Nat) (xs : List Nat) : polyGet (x :: xs) 0 = x := rfl

private theorem polyGet_cons_succ (x : Nat) (xs : List Nat) (m : Nat) :
    polyGet (x :: xs) (m + 1) = polyGet xs m := rfl

private theorem polyGet_addP : ∀ (a b : List Nat) (m : Nat),
    polyGet (addP a b) m = polyGet a m + polyGet b m
  | [], b, m => by simp [addP, polyGet]
  | x :: xs, [], m => by simp [addP, polyGet]
  | x :: xs, y :: ys, 0 => rfl
  | x :: xs, y :: ys, m + 1 => polyGet_addP xs ys m

private theorem polyGet_scaleP (c : Nat) : ∀ (a : List Nat) (m : Nat),
    polyGet (scaleP c a) m = c * polyGet a m
  | [], _ => by simp [scaleP, polyGet]
  | _ :: _, 0 => rfl
  | _ :: xs, m + 1 => polyGet_scaleP c xs m

private theorem polyGet_truncP : ∀ (cap : Nat) (a : List Nat) (m : Nat),
    m < cap → polyGet (truncP cap a) m = polyGet a m
  | 0, _, _, hm => by omega
  | _ + 1, [], _, _ => rfl
  | _ + 1, _ :: _, 0, _ => rfl
  | cap + 1, _ :: xs, m + 1, hm => polyGet_truncP cap xs m (by omega)

private theorem polyGet_shift1P_zero : ∀ (a : List Nat), polyGet (shift1P a) 0 = 0
  | [] => rfl
  | _ :: _ => rfl

private theorem polyGet_shift1P_succ : ∀ (a : List Nat) (m : Nat),
    polyGet (shift1P a) (m + 1) = polyGet a m
  | [], _ => rfl
  | _ :: _, _ => rfl

private theorem polyGet_mulP : ∀ (a b : List Nat) (cap m : Nat), m < cap →
    polyGet (mulP cap a b) m = ∑ r ∈ Finset.range (m + 1), polyGet a r * polyGet b (m - r)
  | [], _, _, m, _ => by simp [mulP, polyGet]
  | x :: xs, b, 0, _, hm => by omega
  | x :: xs, b, c + 1, 0, _ => by
      simp [mulP, polyGet_addP, polyGet_truncP (c + 1) _ 0 (by omega), polyGet_scaleP,
        polyGet_cons_zero]
  | x :: xs, b, c + 1, m + 1, hm => by
      simp only [mulP, polyGet_addP, polyGet_truncP (c + 1) _ (m + 1) hm, polyGet_scaleP,
        polyGet_cons_succ, polyGet_mulP xs b c m (by omega)]
      rw [Finset.sum_range_succ' (fun r => polyGet (x :: xs) r * polyGet b (m + 1 - r)) (m + 1),
        Nat.add_comm]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [polyGet_cons_succ, show m + 1 - (r + 1) = m - r by omega]

private theorem length_addP_le : ∀ (a b : List Nat) (k : Nat),
    a.length ≤ k → b.length ≤ k → (addP a b).length ≤ k
  | [], _, _, _, hb => hb
  | _ :: _, [], _, ha, _ => ha
  | _ :: xs, _ :: ys, 0, ha, _ => by simp at ha
  | _ :: xs, _ :: ys, k + 1, ha, hb => by
      simp only [addP, List.length_cons] at ha hb ⊢
      exact Nat.succ_le_succ (length_addP_le xs ys k (by omega) (by omega))

private theorem length_scaleP (c : Nat) : ∀ (a : List Nat), (scaleP c a).length = a.length
  | [] => rfl
  | _ :: xs => by simp [scaleP, length_scaleP c xs]

private theorem length_truncP_le : ∀ (cap : Nat) (a : List Nat), (truncP cap a).length ≤ cap
  | 0, _ => by simp [truncP]
  | _ + 1, [] => by simp [truncP]
  | cap + 1, _ :: xs => by
      simp only [truncP, List.length_cons]
      exact Nat.succ_le_succ (length_truncP_le cap xs)

private theorem length_mulP_le : ∀ (a b : List Nat) (cap : Nat), (mulP cap a b).length ≤ cap
  | [], _, _ => by simp [mulP]
  | _ :: _, _, 0 => by simp [mulP]
  | x :: xs, b, c + 1 => by
      simp only [mulP]
      refine length_addP_le _ _ (c + 1) (length_truncP_le (c + 1) _) ?_
      simp only [List.length_cons]
      exact Nat.succ_le_succ (length_mulP_le xs b c)

private theorem sumList_eq_sum_range : ∀ (a : List Nat) (cap : Nat),
    a.length ≤ cap → sumList a = ∑ m ∈ Finset.range cap, polyGet a m
  | [], cap, _ => by simp [sumList, polyGet]
  | x :: xs, 0, hlen => by simp at hlen
  | x :: xs, cap + 1, hlen => by
      simp only [sumList, Finset.sum_range_succ', polyGet_cons_zero, polyGet_cons_succ]
      rw [sumList_eq_sum_range xs cap (by simp at hlen; omega), Nat.add_comm]

private structure OctRow where
  p1 : List Nat
  p2 : List Nat
  p3 : List Nat
  p4 : List Nat
  p5 : List Nat
  p6 : List Nat
  p7 : List Nat
  p8 : List Nat
  p9 : List Nat

private def OctRow.get (r : OctRow) : Nat → List Nat
  | 1 => r.p1
  | 2 => r.p2
  | 3 => r.p3
  | 4 => r.p4
  | 5 => r.p5
  | 6 => r.p6
  | 7 => r.p7
  | 8 => r.p8
  | 9 => r.p9
  | _ => []

private def initOctRow : OctRow := ⟨[1], [], [], [], [], [], [], [], []⟩

private def stepOctRow (r : OctRow) : OctRow :=
  let s (p : List Nat) := truncP OCT_CAP (scaleP 2 (shift1P p))
  let m := mulP OCT_CAP
  { p1 := s r.p1
    p2 := addP (s r.p2) (m r.p1 r.p1)
    p3 := addP (s r.p3) (scaleP 2 (m r.p1 r.p2))
    p4 := addP (s r.p4) (addP (scaleP 2 (m r.p1 r.p3)) (m r.p2 r.p2))
    p5 := addP (s r.p5) (addP (scaleP 2 (m r.p1 r.p4)) (scaleP 2 (m r.p2 r.p3)))
    p6 := addP (s r.p6) (addP (scaleP 2 (m r.p1 r.p5)) (addP (scaleP 2 (m r.p2 r.p4)) (m r.p3 r.p3)))
    p7 := addP (s r.p7) (addP (scaleP 2 (m r.p1 r.p6)) (addP (scaleP 2 (m r.p2 r.p5)) (scaleP 2 (m r.p3 r.p4))))
    p8 := addP (s r.p8) (addP (scaleP 2 (m r.p1 r.p7)) (addP (scaleP 2 (m r.p2 r.p6)) (addP (scaleP 2 (m r.p3 r.p5)) (m r.p4 r.p4))))
    p9 := addP (s r.p9) (addP (scaleP 2 (m r.p1 r.p8)) (addP (scaleP 2 (m r.p2 r.p7)) (addP (scaleP 2 (m r.p3 r.p6)) (scaleP 2 (m r.p4 r.p5))))) }

private def runOctRow : Nat → OctRow
  | 0 => initOctRow
  | h + 1 => stepOctRow (runOctRow h)

private theorem runOctRow_len_le (h : Nat) :
    ∀ j, 1 ≤ j → j ≤ 9 → ((runOctRow h).get j).length ≤ OCT_CAP := by
  cases h with
  | zero =>
      intro j hj1 hj9
      interval_cases j <;> decide
  | succ h =>
      intro j hj1 hj9
      interval_cases j <;>
        simp only [runOctRow, stepOctRow, OctRow.get] <;>
        repeat first
          | exact length_truncP_le _ _
          | exact length_mulP_le _ _ _
          | (rw [length_scaleP]; exact length_mulP_le _ _ _)
          | apply length_addP_le

private def convP (a b : List Nat) (m : Nat) : Nat :=
  ∑ r ∈ Finset.range (m + 1), polyGet a r * polyGet b (m - r)

private theorem conv_comm (a b : List Nat) (m : Nat) :
    convP a b m = convP b a m := by
  unfold convP
  have href := Finset.sum_range_reflect (fun r => polyGet a r * polyGet b (m - r)) (m + 1)
  rw [← href]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrm : r ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  have h1 : m + 1 - 1 - r = m - r := by omega
  have h2 : m - (m - r) = r := by omega
  rw [h1, h2, mul_comm]

private theorem polyGet_stepOctRow (r : OctRow) (j m : Nat)
    (hj1 : 1 ≤ j) (hj9 : j ≤ 9) (hm : m < OCT_CAP) :
    polyGet ((stepOctRow r).get j) m =
      (if m = 0 then 0 else 2 * polyGet (r.get j) (m - 1)) +
        ∑ a ∈ Finset.Ico 1 j, convP (r.get a) (r.get (j - a)) m := by
  have hsh : ∀ p : List Nat,
      polyGet (truncP OCT_CAP (scaleP 2 (shift1P p))) m =
        if m = 0 then 0 else 2 * polyGet p (m - 1) := fun p => by
    rw [polyGet_truncP OCT_CAP _ m hm, polyGet_scaleP]
    cases m with
    | zero => simp [polyGet_shift1P_zero]
    | succ m' => simp [polyGet_shift1P_succ]
  have hmul : ∀ a b : List Nat, polyGet (mulP OCT_CAP a b) m = convP a b m :=
    fun a b => polyGet_mulP a b OCT_CAP m hm
  have hico : ∀ (k : Nat) (f : Nat → Nat),
      ∑ a ∈ Finset.Ico 1 (k + 1), f a = ∑ i ∈ Finset.range k, f (i + 1) := fun k f => by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_Ico_succ_top (by omega), ih, Finset.sum_range_succ]
  interval_cases j <;>
    simp only [stepOctRow, OctRow.get, polyGet_addP, polyGet_scaleP, hsh, hmul]
  · simp
  · rw [hico 1]; simp [Finset.sum_range_succ, OctRow.get]
  · rw [hico 2]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, OctRow.get]
    rw [conv_comm r.p2 r.p1 m]; ring
  · rw [hico 3]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, OctRow.get]
    rw [conv_comm r.p3 r.p1 m]; ring
  · rw [hico 4]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, OctRow.get]
    rw [conv_comm r.p4 r.p1 m, conv_comm r.p3 r.p2 m]; ring
  · rw [hico 5]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, OctRow.get]
    rw [conv_comm r.p5 r.p1 m, conv_comm r.p4 r.p2 m]; ring
  · rw [hico 6]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, OctRow.get]
    rw [conv_comm r.p6 r.p1 m, conv_comm r.p5 r.p2 m, conv_comm r.p4 r.p3 m]; ring
  · rw [hico 7]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, OctRow.get]
    rw [conv_comm r.p7 r.p1 m, conv_comm r.p6 r.p2 m, conv_comm r.p5 r.p3 m]; ring
  · rw [hico 8]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, OctRow.get]
    rw [conv_comm r.p8 r.p1 m, conv_comm r.p7 r.p2 m, conv_comm r.p6 r.p3 m, conv_comm r.p5 r.p4 m]; ring

/-- Kernel-checked exact count of 9-element subsets of `[0, 2^17)` with Octopus size `≤ 94`. -/
private theorem oct_dp_val_17 :
    sumList (runOctRow 17).p9 = 825186947580058613363427049542385664 := by
  decide +kernel

/-! #### Equivalence between `runOctRow` and `Finset` Octopus subset counts -/

private def octSizeFinset (h : Nat) (S : Finset (Fin (2 ^ h))) : Nat :=
  octSizeTree h ((S.image Fin.val).sort (· ≤ ·))

private def dpCount (h j m : Nat) : Nat :=
  (((Finset.univ : Finset (Fin (2 ^ h))).powersetCard j).filter fun S => octSizeFinset h S = m).card

private theorem list_eq_of_pairwise_lt_mem_iff :
    ∀ {l₁ l₂ : List Nat}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, hmem => by have := (hmem y).mpr List.mem_cons_self; simp at this
  | x :: _, [], _, _, hmem => by have := (hmem x).mp List.mem_cons_self; simp at this
  | x :: xs, y :: ys, h1, h2, hmem => by
      rw [List.pairwise_cons] at h1 h2
      have hxy : x = y := by
        have hx : x ∈ y :: ys := (hmem x).mp List.mem_cons_self
        have hy : y ∈ x :: xs := (hmem y).mpr List.mem_cons_self
        rcases List.mem_cons.mp hx with rfl | hxs
        · rfl
        · rcases List.mem_cons.mp hy with rfl | hys
          · rfl
          · have := h1.1 y hys; have := h2.1 x hxs; omega
      subst hxy
      congr 1
      refine list_eq_of_pairwise_lt_mem_iff h1.2 h2.2 fun z => ?_
      have hzx : z ≠ x → (z ∈ xs ↔ z ∈ ys) := fun hne => by
        have hz := hmem z
        simp only [List.mem_cons, hne, false_or] at hz
        exact hz
      by_cases hz : z = x
      · subst hz
        have h1' : z ∉ xs := fun hm => Nat.lt_irrefl z (h1.1 z hm)
        have h2' : z ∉ ys := fun hm => Nat.lt_irrefl z (h2.1 z hm)
        simp [h1', h2']
      · exact hzx hz

private theorem finset_sort_pairwise_lt (s : Finset Nat) :
    (s.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (s.sort (· ≤ ·)).Pairwise (· ≤ ·) := s.pairwise_sort (· ≤ ·)
  have hnd : (s.sort (· ≤ ·)).Pairwise (· ≠ ·) := s.sort_nodup (· ≤ ·)
  exact (hle.and hnd).imp fun ⟨h1, h2⟩ => Nat.lt_of_le_of_ne h1 h2

private def splitFinsetL (h : Nat) (S : Finset (Fin (2 ^ (h + 1)))) : Finset (Fin (2 ^ h)) :=
  Finset.univ.filter fun x => ⟨x.val, by have := x.isLt; rw [pow_succ]; omega⟩ ∈ S

private def splitFinsetR (h : Nat) (S : Finset (Fin (2 ^ (h + 1)))) : Finset (Fin (2 ^ h)) :=
  Finset.univ.filter fun x => ⟨x.val + 2 ^ h, by have := x.isLt; rw [pow_succ]; omega⟩ ∈ S

private def mergeFinset (h : Nat) (L R : Finset (Fin (2 ^ h))) : Finset (Fin (2 ^ (h + 1))) :=
  L.map ⟨fun x => ⟨x.val, by have := x.isLt; rw [pow_succ]; omega⟩,
      fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩ ∪
  R.map ⟨fun x => ⟨x.val + 2 ^ h, by have := x.isLt; rw [pow_succ]; omega⟩,
      fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

private def splitFinsetEquiv (h : Nat) :
    Finset (Fin (2 ^ (h + 1))) ≃ Finset (Fin (2 ^ h)) × Finset (Fin (2 ^ h)) where
  toFun S := (splitFinsetL h S, splitFinsetR h S)
  invFun p := mergeFinset h p.1 p.2
  left_inv S := by
    ext ⟨i, hi⟩
    simp only [mergeFinset, splitFinsetL, splitFinsetR, Finset.mem_union, Finset.mem_map,
      Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro (⟨x, hx, heq⟩ | ⟨x, hx, heq⟩)
      · have : x.val = i := congrArg Fin.val heq
        convert hx using 1; exact Fin.ext this.symm
      · have : x.val + 2 ^ h = i := congrArg Fin.val heq
        convert hx using 1; exact Fin.ext this.symm
    · intro hmem
      by_cases hlt : i < 2 ^ h
      · exact Or.inl ⟨⟨i, hlt⟩, hmem, Fin.ext rfl⟩
      · have hge : i - 2 ^ h < 2 ^ h := by
          have : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [pow_succ]; omega
          omega
        refine Or.inr ⟨⟨i - 2 ^ h, hge⟩, ?_, Fin.ext (by change (i - 2 ^ h) + 2 ^ h = i; omega)⟩
        convert hmem using 1; exact Fin.ext (by change (i - 2 ^ h) + 2 ^ h = i; omega)
  right_inv p := by
    rcases p with ⟨L, R⟩
    refine Prod.ext ?_ ?_
    · ext ⟨i, hi⟩
      simp only [splitFinsetL, mergeFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro (⟨x, hx, heq⟩ | ⟨x, _, heq⟩)
        · have : x.val = i := congrArg Fin.val heq
          convert hx using 1; exact Fin.ext this.symm
        · have : x.val + 2 ^ h = i := congrArg Fin.val heq; omega
      · intro hx; exact Or.inl ⟨⟨i, hi⟩, hx, Fin.ext rfl⟩
    · ext ⟨i, hi⟩
      simp only [splitFinsetR, mergeFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro (⟨x, _, heq⟩ | ⟨x, hx, heq⟩)
        · have : x.val = i + 2 ^ h := congrArg Fin.val heq
          have := x.isLt; omega
        · have : x.val + 2 ^ h = i + 2 ^ h := congrArg Fin.val heq
          have : x.val = i := by omega
          convert hx using 1; exact Fin.ext this.symm
      · intro hx; exact Or.inr ⟨⟨i, hi⟩, hx, Fin.ext rfl⟩

private theorem card_mergeFinset (h : Nat) (L R : Finset (Fin (2 ^ h))) :
    (mergeFinset h L R).card = L.card + R.card := by
  unfold mergeFinset
  rw [Finset.card_union_of_disjoint]
  · simp [Finset.card_map]
  · rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_map] at ha hb
    obtain ⟨x, _, rfl⟩ := ha
    obtain ⟨y, _, heq⟩ := hb
    have hval : y.val + 2 ^ h = x.val := congrArg Fin.val heq
    have hx := x.isLt
    omega

private theorem octSizeFinset_merge (h : Nat) (L R : Finset (Fin (2 ^ h))) :
    octSizeFinset (h + 1) (mergeFinset h L R) =
      if L = ∅ ∧ R = ∅ then 0
      else if L = ∅ then 1 + octSizeFinset h R
      else if R = ∅ then 1 + octSizeFinset h L
      else octSizeFinset h L + octSizeFinset h R := by
  set xs := ((mergeFinset h L R).image Fin.val).sort (· ≤ ·)
  set ls0 := (L.image Fin.val).sort (· ≤ ·)
  set rs0 := (R.image Fin.val).sort (· ≤ ·)
  have hls : xs.filter (fun x => decide (x < 2 ^ h)) = ls0 := by
    refine list_eq_of_pairwise_lt_mem_iff ((finset_sort_pairwise_lt _).filter _)
      (finset_sort_pairwise_lt _) fun x => ?_
    simp only [xs, ls0, List.mem_filter, Finset.mem_sort, Finset.mem_image, decide_eq_true_eq,
      mergeFinset, Finset.mem_union, Finset.mem_map]
    constructor
    · rintro ⟨⟨a, (⟨y, hy, rfl⟩ | ⟨y, _, rfl⟩), rfl⟩, hlt⟩
      · exact ⟨y, hy, rfl⟩
      · change y.val + 2 ^ h < 2 ^ h at hlt; omega
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨⟨y.val, by have := y.isLt; rw [pow_succ]; omega⟩, Or.inl ⟨y, hy, rfl⟩, rfl⟩, y.isLt⟩
  have hrs : (xs.filter (fun x => decide (2 ^ h ≤ x))).map (· - 2 ^ h) = rs0 := by
    have hpw : ((xs.filter (fun x => decide (2 ^ h ≤ x))).map (· - 2 ^ h)).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      refine ((finset_sort_pairwise_lt _).filter _).imp_of_mem fun {a b} ha hb hab => ?_
      have ha' : 2 ^ h ≤ a := of_decide_eq_true (List.mem_filter.mp ha).2
      have hb' : 2 ^ h ≤ b := of_decide_eq_true (List.mem_filter.mp hb).2
      omega
    refine list_eq_of_pairwise_lt_mem_iff hpw (finset_sort_pairwise_lt _) fun x => ?_
    simp only [xs, rs0, List.mem_map, List.mem_filter, Finset.mem_sort, Finset.mem_image,
      decide_eq_true_eq, mergeFinset, Finset.mem_union, Finset.mem_map]
    constructor
    · rintro ⟨z, ⟨⟨a, (⟨y, _, rfl⟩ | ⟨y, hy, rfl⟩), rfl⟩, hge⟩, rfl⟩
      · have := y.isLt; change 2 ^ h ≤ y.val at hge; omega
      · exact ⟨y, hy, by change y.val = y.val + 2 ^ h - 2 ^ h; omega⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.val + 2 ^ h, ⟨⟨⟨y.val + 2 ^ h, by have := y.isLt; rw [pow_succ]; omega⟩,
        Or.inr ⟨y, hy, rfl⟩, rfl⟩, by omega⟩, by omega⟩
  have hle : ls0.isEmpty = true ↔ L = ∅ := by
    rw [List.isEmpty_iff]
    constructor
    · intro hnil
      ext x; simp only [Finset.notMem_empty, iff_false]
      intro hx
      have hmem : x.val ∈ ls0 := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      simp [hnil] at hmem
    · intro hL; subst hL; simp [ls0]
  have hre : rs0.isEmpty = true ↔ R = ∅ := by
    rw [List.isEmpty_iff]
    constructor
    · intro hnil
      ext x; simp only [Finset.notMem_empty, iff_false]
      intro hx
      have hmem : x.val ∈ rs0 := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      simp [hnil] at hmem
    · intro hR; subst hR; simp [rs0]
  change octSizeTree (h + 1) xs = _
  rw [octSizeTree]
  rw [hls, hrs]
  by_cases hL : L = ∅ <;> by_cases hR : R = ∅
  · simp only [hL, hR, and_self, hle.mpr hL, hre.mpr hR, Bool.and_self, ↓reduceIte]
  · have hre' : rs0.isEmpty = false := by
      cases h : rs0.isEmpty
      · rfl
      · exact absurd (hre.mp h) hR
    simp only [hL, hR, and_false, hle.mpr hL, hre', Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rfl
  · have hle' : ls0.isEmpty = false := by
      cases h : ls0.isEmpty
      · rfl
      · exact absurd (hle.mp h) hL
    simp only [hL, hR, false_and, hle', hre.mpr hR, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rfl
  · have hle' : ls0.isEmpty = false := by
      cases h : ls0.isEmpty
      · rfl
      · exact absurd (hle.mp h) hL
    have hre' : rs0.isEmpty = false := by
      cases h : rs0.isEmpty
      · rfl
      · exact absurd (hre.mp h) hR
    simp only [hL, hR, and_self, hle', hre', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rfl

private theorem dpCount_zero (j m : Nat) (hj1 : 1 ≤ j) :
    dpCount 0 j m = if j = 1 ∧ m = 0 then 1 else 0 := by
  unfold dpCount
  by_cases hj : j = 1
  · subst hj
    by_cases hm : m = 0
    · subst hm
      have heq : ((Finset.univ : Finset (Fin (2 ^ 0))).powersetCard 1).filter
          (fun S => octSizeFinset 0 S = 0) = {Finset.univ} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_singleton, octSizeFinset, octSizeTree]
        constructor
        · intro ⟨hc, _⟩
          exact Finset.eq_univ_of_card S (by simpa using hc)
        · intro rfl; simp
      rw [heq]; simp
    · simp only [hm, and_false, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S _
      simp [octSizeFinset, octSizeTree, Ne.symm hm]
  · simp only [hj, false_and, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS
    have hc := (Finset.mem_powersetCard.mp hS).2
    have hle : S.card ≤ 1 := by simpa using Finset.card_le_univ S
    omega

private theorem dpCount_succ (h j m : Nat) (hj1 : 1 ≤ j) :
    dpCount (h + 1) j m =
      (if m = 0 then 0 else 2 * dpCount h j (m - 1)) +
        ∑ a ∈ Finset.Ico 1 j, ∑ t ∈ Finset.range (m + 1), dpCount h a t * dpCount h (j - a) (m - t) := by
  -- Transport via `splitFinsetEquiv h` to pairs `(L, R)` of subsets of `Fin (2^h)`.
  set goodPairs : Finset (Finset (Fin (2 ^ h)) × Finset (Fin (2 ^ h))) :=
    Finset.univ.filter fun p =>
      p.1.card + p.2.card = j ∧ octSizeFinset (h + 1) (mergeFinset h p.1 p.2) = m
  have hbij : dpCount (h + 1) j m = goodPairs.card := by
    unfold dpCount
    refine Finset.card_bij (fun S _ => splitFinsetEquiv h S) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
      simp only [goodPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      have hm : mergeFinset h (splitFinsetEquiv h S).1 (splitFinsetEquiv h S).2 = S :=
        (splitFinsetEquiv h).left_inv S
      rw [← card_mergeFinset h, hm]
      exact hS
    · intro S₁ _ S₂ _ heq; exact (splitFinsetEquiv h).injective heq
    · intro p hp
      simp only [goodPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨mergeFinset h p.1 p.2, ?_, (splitFinsetEquiv h).right_inv p⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        card_mergeFinset]
      exact hp
  rw [hbij]
  -- Partition `goodPairs` into 3 disjoint sets: `L = ∅`, `R = ∅`, and `L ≠ ∅ ∧ R ≠ ∅`.
  set sL := goodPairs.filter fun p => p.1 = ∅
  set sR := goodPairs.filter fun p => p.2 = ∅
  set sB := goodPairs.filter fun p => p.1 ≠ ∅ ∧ p.2 ≠ ∅
  have hpart : goodPairs = (sL ∪ sR) ∪ sB := by
    ext ⟨L, R⟩
    simp only [sL, sR, sB, Finset.mem_union, Finset.mem_filter]
    by_cases hL : L = ∅ <;> by_cases hR : R = ∅ <;> simp [hL, hR]
  have hdLR : Disjoint sL sR := by
    rw [Finset.disjoint_left]
    intro ⟨L, R⟩ h1 h2
    simp only [sL, sR, goodPairs, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1.2, h2.2] at h1
    simp at h1; omega
  have hdB : Disjoint (sL ∪ sR) sB := by
    rw [Finset.disjoint_left]
    intro ⟨L, R⟩ h1 h2
    simp only [sL, sR, sB, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with h1 | h1
    · exact h2.2.1 h1.2
    · exact h2.2.2 h1.2
  rw [hpart, Finset.card_union_of_disjoint hdB, Finset.card_union_of_disjoint hdLR]
  have hcL : sL.card = if m = 0 then 0 else dpCount h j (m - 1) := by
    by_cases hm : m = 0
    · subst hm; rw [if_pos rfl, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro ⟨L, R⟩ hp
      simp only [sL, goodPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨⟨hcard, hoct⟩, rfl⟩
      have hRne : R ≠ ∅ := by intro hR; subst hR; simp at hcard; omega
      rw [octSizeFinset_merge] at hoct
      simp [hRne] at hoct
    · rw [if_neg hm]
      unfold dpCount
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro ⟨L, R⟩ hp
        simp only [sL, goodPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨⟨hcard, hoct⟩, rfl⟩
        have hRne : R ≠ ∅ := by intro hR; subst hR; simp at hcard; omega
        rw [octSizeFinset_merge] at hoct
        simp only [true_and, hRne, ↓reduceIte] at hoct
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact ⟨by simpa using hcard, by omega⟩
      · intro ⟨L₁, R₁⟩ h1 ⟨L₂, R₂⟩ h2 heq
        simp only [sL, Finset.mem_filter] at h1 h2
        exact Prod.ext (h1.2.trans h2.2.symm) heq
      · intro R hR
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hR
        have hRne : R ≠ ∅ := by intro h; subst h; simp at hR; omega
        refine ⟨(∅, R), ?_, rfl⟩
        simp only [sL, goodPairs, Finset.mem_filter, Finset.mem_univ, true_and, octSizeFinset_merge,
          hRne, ↓reduceIte]
        exact ⟨⟨by simpa using hR.1, by omega⟩, trivial⟩
  have hcR : sR.card = if m = 0 then 0 else dpCount h j (m - 1) := by
    by_cases hm : m = 0
    · subst hm; rw [if_pos rfl, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro ⟨L, R⟩ hp
      simp only [sR, goodPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨⟨hcard, hoct⟩, rfl⟩
      have hLne : L ≠ ∅ := by intro hL; subst hL; simp at hcard; omega
      rw [octSizeFinset_merge] at hoct
      simp [hLne] at hoct
    · rw [if_neg hm]
      unfold dpCount
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro ⟨L, R⟩ hp
        simp only [sR, goodPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨⟨hcard, hoct⟩, rfl⟩
        have hLne : L ≠ ∅ := by intro hL; subst hL; simp at hcard; omega
        rw [octSizeFinset_merge] at hoct
        simp only [hLne, false_and, ↓reduceIte] at hoct
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact ⟨by simpa using hcard, by omega⟩
      · intro ⟨L₁, R₁⟩ h1 ⟨L₂, R₂⟩ h2 heq
        simp only [sR, Finset.mem_filter] at h1 h2
        exact Prod.ext heq (h1.2.trans h2.2.symm)
      · intro L hL
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hL
        have hLne : L ≠ ∅ := by intro h; subst h; simp at hL; omega
        refine ⟨(L, ∅), ?_, rfl⟩
        simp only [sR, goodPairs, Finset.mem_filter, Finset.mem_univ, true_and, octSizeFinset_merge,
          hLne, false_and, ↓reduceIte]
        exact ⟨⟨by simpa using hL.1, by omega⟩, trivial⟩
  have hcB : sB.card =
      ∑ a ∈ Finset.Ico 1 j, ∑ t ∈ Finset.range (m + 1), dpCount h a t * dpCount h (j - a) (m - t) := by
    have hEq : sB =
        (Finset.Ico 1 j).biUnion fun a =>
          (Finset.range (m + 1)).biUnion fun t =>
            (((Finset.univ : Finset (Fin (2 ^ h))).powersetCard a).filter fun L => octSizeFinset h L = t) ×ˢ
            (((Finset.univ : Finset (Fin (2 ^ h))).powersetCard (j - a)).filter fun R => octSizeFinset h R = m - t) := by
      ext ⟨L, R⟩
      simp only [sB, goodPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_Ico, Finset.mem_range, Finset.mem_product, Finset.mem_powersetCard,
        Finset.subset_univ]
      constructor
      · rintro ⟨⟨hcard, hoct⟩, hLne, hRne⟩
        rw [octSizeFinset_merge] at hoct
        simp only [hLne, hRne, and_self, ↓reduceIte] at hoct
        have hLpos : 1 ≤ L.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hLne)
        have hRpos : 1 ≤ R.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hRne)
        refine ⟨L.card, ⟨hLpos, by omega⟩, octSizeFinset h L, by omega,
          ⟨rfl, rfl⟩, ⟨by omega, by omega⟩⟩
      · rintro ⟨a, ⟨ha1, haj⟩, t, ht, ⟨hLa, hLt⟩, ⟨hRja, hRmt⟩⟩
        have hLne : L ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
        have hRne : R ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
        rw [octSizeFinset_merge]
        simp only [hLne, hRne, and_self, ↓reduceIte]
        exact ⟨⟨by omega, by omega⟩, hLne, hRne⟩
    rw [hEq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.card_product]
        rfl
      · intro t₁ _ t₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro ⟨L, R⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
        exact hne (h1.1.2.symm.trans h2.1.2)
    · intro a₁ _ a₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨L, R⟩ h1 h2
      simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter,
        Finset.mem_powersetCard] at h1 h2
      obtain ⟨_, _, ⟨⟨_, hc1⟩, _⟩, _⟩ := h1
      obtain ⟨_, _, ⟨⟨_, hc2⟩, _⟩, _⟩ := h2
      exact hne (hc1.symm.trans hc2)
  rw [hcL, hcR, hcB]
  split_ifs <;> omega

private theorem polyGet_runOctRow :
    ∀ (h j m : Nat), 1 ≤ j → j ≤ 9 → m < OCT_CAP →
      polyGet ((runOctRow h).get j) m = dpCount h j m
  | 0, j, m, hj1, hj9, _ => by
      rw [dpCount_zero j m hj1]
      interval_cases j
      · cases m <;> rfl
      all_goals simp [runOctRow, initOctRow, OctRow.get, polyGet]
  | h + 1, j, m, hj1, hj9, hm => by
      rw [runOctRow, polyGet_stepOctRow (runOctRow h) j m hj1 hj9 hm, dpCount_succ h j m hj1]
      congr 1
      · split_ifs with hm0
        · rfl
        · rw [polyGet_runOctRow h j (m - 1) hj1 hj9 (by omega)]
      · refine Finset.sum_congr rfl fun a ha => ?_
        have ha' := Finset.mem_Ico.mp ha
        unfold convP
        refine Finset.sum_congr rfl fun t ht => ?_
        have ht' := Finset.mem_range.mp ht
        rw [polyGet_runOctRow h a t ha'.1 (by omega) (by omega),
          polyGet_runOctRow h (j - a) (m - t) (by omega) (by omega) (by omega)]

private theorem card_pors_good_subsets :
    (((Finset.univ : Finset (Fin (2 ^ 17))).powersetCard 9).filter
      fun S => octSizeFinset 17 S ≤ 94).card = 825186947580058613363427049542385664 := by
  have hpart :
      ((Finset.univ : Finset (Fin (2 ^ 17))).powersetCard 9).filter (fun S => octSizeFinset 17 S ≤ 94) =
      (Finset.range OCT_CAP).biUnion fun m =>
        ((Finset.univ : Finset (Fin (2 ^ 17))).powersetCard 9).filter (fun S => octSizeFinset 17 S = m) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, OCT_CAP]
    constructor
    · intro ⟨hS, hle⟩; exact ⟨octSizeFinset 17 S, by omega, hS, rfl⟩
    · rintro ⟨m, hm, hS, heq⟩; exact ⟨hS, by omega⟩
  rw [hpart, Finset.card_biUnion]
  · have hsum :
        ∑ m ∈ Finset.range OCT_CAP,
          (((Finset.univ : Finset (Fin (2 ^ 17))).powersetCard 9).filter fun S => octSizeFinset 17 S = m).card =
        ∑ m ∈ Finset.range OCT_CAP, polyGet ((runOctRow 17).get 9) m := by
      refine Finset.sum_congr rfl fun m hm => ?_
      exact (polyGet_runOctRow 17 9 m (by omega) (by omega) (Finset.mem_range.mp hm)).symm
    rw [hsum, ← sumList_eq_sum_range _ OCT_CAP (runOctRow_len_le 17 9 (by omega) (by omega))]
    exact oct_dp_val_17
  · intro m₁ _ m₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro S h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

private theorem porsSorted_eq_finset_sort (idxs : Fin 9 → BitVec 17)
    (hinj : Function.Injective idxs) :
    porsSorted idxs =
      ((Finset.univ.image fun t : Fin 9 => (⟨(idxs t).toNat, (idxs t).isLt⟩ : Fin (2 ^ 17))).image Fin.val).sort (· ≤ ·) := by
  have hp1 : (porsSorted idxs).Pairwise (· < ·) :=
    (strictSorted_iff_pairwise_lt _).mp ((strictSorted_porsSorted_iff_inj idxs).mpr hinj)
  refine list_eq_of_pairwise_lt_mem_iff hp1 (finset_sort_pairwise_lt _) fun x => ?_
  rw [porsSorted_mem_iff, Finset.mem_sort]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨⟨(idxs t).toNat, (idxs t).isLt⟩, ⟨t, rfl⟩, rfl⟩
  · rintro ⟨a, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, rfl⟩

/-- Symbolic-size bijection counting injective `k`-tuples into `Fin N` whose image set satisfies `P`. -/
private theorem card_inj_with_prop {N k : Nat} (P : Finset (Fin N) → Prop) [DecidablePred P] :
    (Finset.univ.filter fun f : Fin k → Fin N => Function.Injective f ∧ P (Finset.univ.image f)).card =
      k.factorial * (((Finset.univ : Finset (Fin N)).powersetCard k).filter P).card := by
  classical
  rw [← Fintype.card_subtype]
  let GoodSub := {S : Finset (Fin N) // S.card = k ∧ P S}
  let e : Equiv.Perm (Fin k) × GoodSub ≃
      {f : Fin k → Fin N // Function.Injective f ∧ P (Finset.univ.image f)} := {
    toFun := fun ⟨σ, ⟨S, hSc, hSP⟩⟩ =>
      ⟨fun t => S.orderEmbOfFin hSc (σ t), by
        have hinj : Function.Injective (fun t : Fin k => S.orderEmbOfFin hSc (σ t)) :=
          (S.orderEmbOfFin hSc).injective.comp σ.injective
        have himg : Finset.univ.image (fun t : Fin k => S.orderEmbOfFin hSc (σ t)) = S := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨t, rfl⟩; exact S.orderEmbOfFin_mem hSc (σ t)
          · intro hx
            obtain ⟨i, hi⟩ : x ∈ Set.range (S.orderEmbOfFin hSc) := by
              rw [Finset.range_orderEmbOfFin]; exact hx
            exact ⟨σ.symm i, by rw [Equiv.apply_symm_apply, hi]⟩
        exact ⟨hinj, by rw [himg]; exact hSP⟩⟩
    invFun := fun ⟨f, hfinj, hfP⟩ =>
      let S : Finset (Fin N) := Finset.univ.image f
      have hSc : S.card = k := by
        rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
      let σFun : Fin k → Fin k := fun t =>
        (S.orderIsoOfFin hSc).symm ⟨f t, Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩⟩
      have hσInj : Function.Injective σFun := fun a b hab =>
        hfinj (congrArg Subtype.val ((S.orderIsoOfFin hSc).symm.injective hab))
      (Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσInj), ⟨S, hSc, hfP⟩)
    left_inv := fun ⟨σ, ⟨S, hSc, hSP⟩⟩ => by
      have himg : Finset.univ.image (fun t : Fin k => S.orderEmbOfFin hSc (σ t)) = S := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨t, rfl⟩; exact S.orderEmbOfFin_mem hSc (σ t)
        · intro hx
          obtain ⟨i, hi⟩ : x ∈ Set.range (S.orderEmbOfFin hSc) := by
            rw [Finset.range_orderEmbOfFin]; exact hx
          exact ⟨σ.symm i, by rw [Equiv.apply_symm_apply, hi]⟩
      refine Prod.ext ?_ (Subtype.ext himg)
      apply Equiv.ext
      intro t
      rw [Equiv.ofBijective_apply]
      have hEqS : ∀ (S' : Finset (Fin N)) (hS' : S'.card = k) (heq : S' = S) (y : S'),
          (S'.orderIsoOfFin hS').symm y =
            (S.orderIsoOfFin hSc).symm ⟨y.val, heq ▸ y.property⟩ := by
        rintro _ _ rfl y; rfl
      rw [hEqS _ _ himg]
      exact (S.orderIsoOfFin hSc).symm_apply_apply (σ t)
    right_inv := fun ⟨f, hfinj, hfP⟩ => by
      apply Subtype.ext; funext t
      dsimp only [Equiv.ofBijective_apply]
      set S := Finset.univ.image f
      have hSc : S.card = k := by
        rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
      change ((S.orderIsoOfFin hSc) ((S.orderIsoOfFin hSc).symm _)).val = f t
      rw [OrderIso.apply_symm_apply]
  }
  rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
  congr 1
  rw [Fintype.card_subtype]
  congr 1; ext S; simp [Finset.mem_powersetCard]

set_option linter.constructorNameAsVariable false in
private theorem card_porsIdxGood :
    (Finset.univ.filter (fun idxs : Fin 9 → BitVec 17 => porsIdxGood idxs = true)).card =
      362880 * 825186947580058613363427049542385664 := by
  have hbij :
      (Finset.univ.filter (fun idxs : Fin 9 → BitVec 17 => porsIdxGood idxs = true)).card =
      (Finset.univ.filter fun f : Fin 9 → Fin (2 ^ 17) =>
        Function.Injective f ∧ octSizeFinset 17 (Finset.univ.image f) ≤ 94).card := by
    refine Finset.card_bij (fun idxs _ => fun t => ⟨(idxs t).toNat, (idxs t).isLt⟩) ?_ ?_ ?_
    · intro idxs hidxs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidxs ⊢
      have ⟨hinj, hoct⟩ := (porsIdxGood_iff idxs).mp hidxs
      have hfinj : Function.Injective (fun t : Fin 9 => (⟨(idxs t).toNat, (idxs t).isLt⟩ : Fin (2 ^ 17))) :=
        fun a b hab => hinj (BitVec.eq_of_toNat_eq (congrArg Fin.val hab))
      have hps := porsSorted_eq_finset_sort idxs hinj
      have hpw := (strictSorted_iff_pairwise_lt _).mp ((strictSorted_porsSorted_iff_inj idxs).mpr hinj)
      have hlt : ∀ x ∈ porsSorted idxs, x < 2 ^ PORS_A := fun _ hx => porsSorted_lt idxs hx
      rw [octAuthCount_eq_octSizeTree PORS_A _ hpw hlt, hps] at hoct
      exact ⟨hfinj, hoct⟩
    · intro a _ b _ hab
      funext t
      exact BitVec.eq_of_toNat_eq (congrArg Fin.val (congrFun hab t))
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      let idxs : Fin 9 → BitVec 17 := fun t => BitVec.ofNat 17 (f t).val
      have hback : (fun t : Fin 9 => (⟨(idxs t).toNat, (idxs t).isLt⟩ : Fin (2 ^ 17))) = f := by
        funext t; apply Fin.ext
        change (BitVec.ofNat 17 (f t).val).toNat = (f t).val
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (f t).isLt]
      refine ⟨idxs, ?_, hback⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, porsIdxGood_iff]
      have hinj : Function.Injective idxs := fun a b hab => by
        apply hf.1
        have hv := congrArg BitVec.toNat hab
        simp only [idxs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (f _).isLt] at hv
        exact Fin.ext hv
      refine ⟨hinj, ?_⟩
      have hps := porsSorted_eq_finset_sort idxs hinj
      rw [hback] at hps
      have hpw := (strictSorted_iff_pairwise_lt _).mp ((strictSorted_porsSorted_iff_inj idxs).mpr hinj)
      have hlt : ∀ x ∈ porsSorted idxs, x < 2 ^ PORS_A := fun _ hx => porsSorted_lt idxs hx
      rw [octAuthCount_eq_octSizeTree PORS_A _ hpw hlt, hps]
      exact hf.2
  rw [hbij, card_inj_with_prop (fun S : Finset (Fin (2 ^ 17)) => octSizeFinset 17 S ≤ 94),
    card_pors_good_subsets]
  rfl

theorem card_powGood :
    (Finset.univ.filter (fun d : BitVec 256 => powGood d = true)).card =
      POW_THRESH * 2 ^ 44 * (362880 * 825186947580058613363427049542385664) * 2 ^ 51 := by
  rw [← Fintype.card_subtype]
  let e : {d : BitVec 256 // powGood d = true} ≃
      Fin POW_THRESH × BitVec 44 × {idxs : Fin 9 → BitVec 17 // porsIdxGood idxs = true} × BitVec 51 := {
    toFun := fun ⟨d, hd⟩ =>
      have h := (powGood_iff d).mp hd
      (⟨(powVal d).toNat, h.1⟩, hmsgPos d, ⟨hmsgForsIdx d, h.2⟩, hmsgPad d)
    invFun := fun ⟨k, pos, ⟨idxs, hi⟩, pad⟩ =>
      ⟨equivHmsg.symm (BitVec.ofNat 8 k.val, pos, idxs, pad), by
        let d := equivHmsg.symm (BitVec.ofNat 8 k.val, pos, idxs, pad)
        have he : equivHmsg d = (BitVec.ofNat 8 k.val, pos, idxs, pad) := equivHmsg.apply_symm_apply _
        have hpv : powVal d = BitVec.ofNat 8 k.val := congrArg Prod.fst he
        have hidx : hmsgForsIdx d = idxs := congrArg (fun x => x.2.2.1) he
        have hlt8 : k.val < 2 ^ 8 := Nat.lt_trans k.isLt (by unfold POW_THRESH; decide)
        rw [powGood_iff, hpv, hidx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt8]
        exact ⟨k.isLt, hi⟩⟩
    left_inv := fun ⟨d, _⟩ => by
      apply Subtype.ext
      dsimp only
      have hof : BitVec.ofNat 8 (powVal d).toNat = powVal d :=
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (powVal d).isLt])
      rw [hof]
      exact equivHmsg.symm_apply_apply d
    right_inv := fun ⟨k, pos, ⟨idxs, hi⟩, pad⟩ => by
      let d := equivHmsg.symm (BitVec.ofNat 8 k.val, pos, idxs, pad)
      have he : equivHmsg d = (BitVec.ofNat 8 k.val, pos, idxs, pad) := equivHmsg.apply_symm_apply _
      have hpv : powVal d = BitVec.ofNat 8 k.val := congrArg Prod.fst he
      have hpos : hmsgPos d = pos := congrArg (fun x => x.2.1) he
      have hidx : hmsgForsIdx d = idxs := congrArg (fun x => x.2.2.1) he
      have hpad : hmsgPad d = pad := congrArg (fun x => x.2.2.2) he
      have hlt8 : k.val < 2 ^ 8 := Nat.lt_trans k.isLt (by unfold POW_THRESH; decide)
      refine Prod.ext (Fin.ext ?_) (Prod.ext hpos (Prod.ext (Subtype.ext hidx) hpad))
      dsimp only
      change (powVal d).toNat = k.val
      rw [hpv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt8]
  }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_subtype, card_porsIdxGood]
  have h44 : Fintype.card (BitVec 44) = 2 ^ 44 := by simp
  have h51 : Fintype.card (BitVec 51) = 2 ^ 51 := by simp
  rw [h44, h51]
  ring

private theorem pow_rate_le_one : ((799 : ℝ≥0) / 10 ^ 8 : ℝ≥0) ≤ 1 := by
  rw [← NNReal.coe_le_coe]; push_cast; norm_num

theorem goodProb_powGood_ge :
    (((799 : ℝ≥0) / 10 ^ 8 : ℝ≥0) : ℝ≥0∞) ≤ goodProb powGood := by
  unfold goodProb
  rw [probEvent_uniformSample]
  have hcard : Fintype.card (BitVec 256) = 2 ^ 256 := by simp
  rw [card_powGood, hcard]
  have hnum : 799 * 2 ^ 161 ≤
      78 * (362880 * 825186947580058613363427049542385664) * 10 ^ 8 := by norm_num
  have hnum' : (799 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ (161 : ℕ) ≤
      (78 : ℝ≥0∞) * ((362880 : ℝ≥0∞) * 825186947580058613363427049542385664) * 10 ^ 8 := by
    have h := Nat.cast_le (α := ℝ≥0∞).mpr hnum
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  have h256 : (2 : ℝ≥0∞) ^ (256 : ℕ) = 2 ^ (161 : ℕ) * (2 ^ (44 : ℕ) * 2 ^ (51 : ℕ)) := by
    rw [← pow_add, ← pow_add]
  unfold POW_THRESH
  rw [ENNReal.coe_div (by norm_num)]
  simp only [ENNReal.coe_ofNat, ENNReal.coe_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (78 : ℝ≥0∞) * 2 ^ (44 : ℕ) * ((362880 : ℝ≥0∞) * 825186947580058613363427049542385664) *
        2 ^ (51 : ℕ) =
      ((78 : ℝ≥0∞) * ((362880 : ℝ≥0∞) * 825186947580058613363427049542385664)) *
        (2 ^ (44 : ℕ) * 2 ^ (51 : ℕ)) by ring]
  rw [h256, ENNReal.mul_div_mul_right _ _ (by positivity) (by finiteness)]
  rw [ENNReal.div_le_iff (by norm_num) (by norm_num),
    mul_comm, ← mul_div_assoc,
    ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  simpa [mul_comm, mul_assoc] using hnum'

theorem badProb_powGood_le_nnreal :
    badProb powGood ≤ ((1 - (799 : ℝ≥0) / 10 ^ 8 : ℝ≥0) : ℝ≥0∞) :=
  badProb_le_of_goodProb_ge pow_rate_le_one goodProb_powGood_ge

theorem badProb_powGood_le_ofReal :
    badProb powGood ≤ ENNReal.ofReal (1 - 799 / 10 ^ 8) := by
  have h := badProb_le_ofReal_of_nnreal pow_rate_le_one badProb_powGood_le_nnreal
  simpa using h

/-! ### 2. Exact WOTS+C bounded-composition count by 11-term inclusion-exclusion -/

/-- Unbounded `n`-part weak compositions of `s` (represented in `Fin n → Fin (s + 1)`). -/
private def unbComp (n s : ℕ) : Finset (Fin n → Fin (s + 1)) :=
  Finset.univ.filter fun f => ∑ i : Fin n, (f i).val = s

private theorem card_unbComp :
    ∀ (n : ℕ) (s : ℕ), (unbComp (n + 1) s).card = (s + n).choose n
  | 0, s => by
      simp only [Nat.add_zero, Nat.choose_zero_right]
      have hunique : unbComp 1 s = {fun _ => ⟨s, Nat.lt_succ_self s⟩} := by
        ext f
        simp only [unbComp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.sum_univ_one]
        constructor
        · intro h; funext i; fin_cases i; exact Fin.ext h
        · intro h; subst h; rfl
      rw [hunique, Finset.card_singleton]
  | n + 1, s => by
      have hpart :
          (unbComp (n + 2) s).card =
            ∑ k ∈ Finset.range (s + 1), (unbComp (n + 1) (s - k)).card := by
        have hEq : unbComp (n + 2) s =
            (Finset.range (s + 1)).biUnion (fun k =>
              (unbComp (n + 1) (s - k)).image
                (fun g => Fin.cons ⟨min k s, by omega⟩
                  (fun i => ⟨(g i).val, by have := (g i).isLt; omega⟩))) := by
          ext f
          simp only [unbComp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_range, Finset.mem_image]
          constructor
          · intro hsum
            rw [Fin.sum_univ_succ] at hsum
            have hf0 : (f 0).val < s + 1 := by omega
            refine ⟨(f 0).val, hf0, fun i => ⟨(f i.succ).val, ?_⟩, ?_, ?_⟩
            · have hle : (f i.succ).val ≤ ∑ j : Fin (n + 1), (f j.succ).val :=
                Finset.single_le_sum (f := fun j : Fin (n + 1) => (f j.succ).val)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              omega
            · dsimp only; omega
            · funext j
              refine Fin.cases ?_ ?_ j
              · apply Fin.ext; simp [Nat.min_eq_left (show (f 0).val ≤ s by omega)]
              · intro i; simp
          · rintro ⟨k, hk, g, hg, rfl⟩
            rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            have hmin : min k s = k := Nat.min_eq_left (by omega)
            omega
        rw [hEq, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun k hk => ?_
          refine Finset.card_image_of_injective _ fun g₁ g₂ heq => ?_
          funext i
          have := congrFun heq i.succ
          simp only [Fin.cons_succ, Fin.mk.injEq] at this
          exact Fin.ext this
        · intro k₁ hk₁ k₂ hk₂ hne
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          intro f hf₁ hf₂
          simp only [Finset.mem_image] at hf₁ hf₂
          obtain ⟨g₁, _, rfl⟩ := hf₁
          obtain ⟨g₂, _, heq⟩ := hf₂
          have h0 := congrFun heq 0
          simp only [Fin.cons_zero, Fin.mk.injEq] at h0
          have hk₁' : k₁ ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp hk₁)
          have hk₂' : k₂ ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp hk₂)
          rw [Nat.min_eq_left hk₁', Nat.min_eq_left hk₂'] at h0
          exact hne h0.symm
      rw [hpart]
      have hsum_eq :
          ∑ k ∈ Finset.range (s + 1), (unbComp (n + 1) (s - k)).card =
            ∑ j ∈ Finset.range (s + 1), (j + n).choose n := by
        have h1 : ∀ k ∈ Finset.range (s + 1), (unbComp (n + 1) (s - k)).card = (s - k + n).choose n :=
          fun k _ => card_unbComp n (s - k)
        rw [Finset.sum_congr rfl h1]
        have hrev := Finset.sum_range_reflect (fun j => (j + n).choose n) (s + 1)
        simpa [Nat.succ_sub_succ] using hrev
      rw [hsum_eq]
      clear hpart hsum_eq
      induction s with
      | zero => simp
      | succ s ih =>
          rw [Finset.sum_range_succ, ih,
            show s + 1 + (n + 1) = (s + n + 1) + 1 by omega,
            show s + (n + 1) = s + n + 1 by omega,
            show s + 1 + n = s + n + 1 by omega,
            add_comm, ← Nat.choose_succ_succ]

/-- Cardinality of compositions of `s` into `n + 1` parts with all parts in `S` at least `w`. -/
private theorem card_unbComp_ge_on (n w s : ℕ) (S : Finset (Fin (n + 1))) :
    ((unbComp (n + 1) s).filter (fun f => ∀ i ∈ S, w ≤ (f i).val)).card =
      if w * S.card ≤ s then (s - w * S.card + n).choose n else 0 := by
  split_ifs with hle
  · rw [← card_unbComp n (s - w * S.card)]
    refine Finset.card_bij
      (fun f hf => fun i : Fin (n + 1) =>
        ⟨if i ∈ S then (f i).val - w else (f i).val, by
          simp only [unbComp, Finset.mem_filter, Finset.mem_univ, true_and] at hf
          have hsum_S : w * S.card ≤ ∑ j ∈ S, (f j).val := by
            calc w * S.card = ∑ _ ∈ S, w := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ j ∈ S, (f j).val := Finset.sum_le_sum fun j hj => hf.2 j hj
          have hsum_split := (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)
            (fun j : Fin (n + 1) => (f j).val)).symm
          have hfilt : Finset.univ.filter (· ∈ S) = S := by ext x; simp
          rw [hfilt, hf.1] at hsum_split
          split_ifs with hi
          · have h2 : ∑ j ∈ S, ((f j).val - w) = (∑ j ∈ S, (f j).val) - w * S.card := by
              have := Finset.sum_add_distrib (s := S) (f := fun j => (f j).val - w) (g := fun _ => w)
              have hEq : ∑ j ∈ S, ((f j).val - w + w) = ∑ j ∈ S, (f j).val :=
                Finset.sum_congr rfl fun j hj => Nat.sub_add_cancel (hf.2 j hj)
              rw [hEq, Finset.sum_const, smul_eq_mul, mul_comm] at this
              omega
            have h3 : (f i).val - w ≤ ∑ j ∈ S, ((f j).val - w) :=
              Finset.single_le_sum (f := fun j => (f j).val - w) (fun _ _ => Nat.zero_le _) hi
            omega
          · have h1 : (f i).val ≤ ∑ j ∈ Finset.univ.filter (fun x => x ∉ S), (f j).val :=
              Finset.single_le_sum (f := fun j => (f j).val) (fun _ _ => Nat.zero_le _)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
            omega⟩)
      ?_ ?_ ?_
    · intro f hf
      simp only [unbComp, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      have h1 : ∑ i : Fin (n + 1), (if i ∈ S then (f i).val - w else (f i).val) +
          ∑ i : Fin (n + 1), (if i ∈ S then w else 0) =
          ∑ i : Fin (n + 1), (f i).val := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with hi
        · exact Nat.sub_add_cancel (hf.2 i hi)
        · omega
      have h2 : ∑ i : Fin (n + 1), (if i ∈ S then w else 0) = w * S.card := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [h2, hf.1] at h1
      omega
    · intro f₁ hf₁ f₂ hf₂ heq
      simp only [unbComp, Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
      funext i
      have hi := congrArg (fun x : Fin (s - w * S.card + 1) => x.val) (congrFun heq i)
      dsimp only at hi
      by_cases hS : i ∈ S
      · simp only [hS, ite_true] at hi
        have h1 := hf₁.2 i hS
        have h2 := hf₂.2 i hS
        exact Fin.ext (by omega)
      · simp only [hS, ite_false] at hi
        exact Fin.ext hi
    · intro g hg
      simp only [unbComp, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨fun i => ⟨if i ∈ S then (g i).val + w else (g i).val, ?_⟩, ?_, ?_⟩
      · have hgi : (g i).val ≤ s - w * S.card := by
          have := Finset.single_le_sum (f := fun j : Fin (n + 1) => (g j).val)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        split_ifs with hi
        · have hcard : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, hi⟩
          have hwle : w ≤ w * S.card := Nat.le_mul_of_pos_right w hcard
          omega
        · omega
      · simp only [unbComp, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, fun i hi => by simp [hi]⟩
        have h1 : ∑ i : Fin (n + 1), (if i ∈ S then (g i).val + w else (g i).val) =
            ∑ i : Fin (n + 1), (g i).val + ∑ i : Fin (n + 1), (if i ∈ S then w else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> omega
        have h2 : ∑ i : Fin (n + 1), (if i ∈ S then w else 0) = w * S.card := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]
        rw [h1, hg, h2]
        omega
      · funext i
        apply Fin.ext
        dsimp only
        split_ifs <;> omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f hf hge
    simp only [unbComp, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have h1 : w * S.card ≤ ∑ i ∈ S, (f i).val := by
      calc w * S.card = ∑ _ ∈ S, w := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ S, (f i).val := Finset.sum_le_sum fun i hi => hge i hi
    have h2 : ∑ i ∈ S, (f i).val ≤ ∑ i : Fin (n + 1), (f i).val :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    omega

/-- **Exact inclusion-exclusion formula** for bounded weak compositions
`|{f : Fin (n + 1) → Fin w | ∑ i, f i = s}|`. -/
theorem card_bounded_comp_ie (n w s : ℕ) :
    ((Finset.univ.filter (fun f : Fin (n + 1) → Fin w => ∑ i, (f i).val = s)).card : ℤ) =
      ∑ j ∈ Finset.range (n + 2),
        (-1 : ℤ) ^ j * ((n + 1).choose j : ℤ) *
          (if w * j ≤ s then ((s - w * j + n).choose n : ℤ) else 0) := by
  have hbij :
      (Finset.univ.filter (fun f : Fin (n + 1) → Fin w => ∑ i, (f i).val = s)).card =
      ((unbComp (n + 1) s).filter (fun f => ∀ i : Fin (n + 1), (f i).val < w)).card := by
    refine Finset.card_bij
      (fun f hf => fun i => ⟨(f i).val, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        have hle := Finset.single_le_sum (f := fun j : Fin (n + 1) => (f j).val)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega⟩)
      ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      simp only [unbComp, Finset.mem_filter, Finset.mem_univ, true_and, hf, true_and]
      intro i; exact (f i).isLt
    · intro f₁ _ f₂ _ heq
      funext i
      exact Fin.ext (congrArg (fun x : Fin (s + 1) => x.val) (congrFun heq i))
    · intro g hg
      simp only [unbComp, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨fun i => ⟨(g i).val, hg.2 i⟩, ?_, ?_⟩
      · simp [hg.1]
      · funext i; exact Fin.ext rfl
  rw [hbij]
  -- Express indicator `∀ i, f i < w` as `∏ i, (-1_{f i ≥ w} + 1)`, then expand over subsets `S`.
  have hind : ∀ f ∈ unbComp (n + 1) s,
      (if ∀ i : Fin (n + 1), (f i).val < w then (1 : ℤ) else 0) =
        ∏ i : Fin (n + 1), (-(if w ≤ (f i).val then (1 : ℤ) else 0) + 1) := by
    intro f _
    by_cases h : ∀ i : Fin (n + 1), (f i).val < w
    · rw [if_pos h]
      refine (Finset.prod_eq_one fun i _ => ?_).symm
      have hge : ¬ (w ≤ (f i).val) := by have := h i; omega
      simp [hge]
    · rw [if_neg h]
      push Not at h
      obtain ⟨i₀, hi₀⟩ := h
      refine (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_).symm
      simp [hi₀]
  have h1 : (((unbComp (n + 1) s).filter (fun f => ∀ i : Fin (n + 1), (f i).val < w)).card : ℤ) =
      ∑ f ∈ unbComp (n + 1) s,
        ∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powerset,
          (-1 : ℤ) ^ S.card * ∏ i ∈ S, (if w ≤ (f i).val then (1 : ℤ) else 0) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun f hf => ?_
    have hc : ((if ∀ i : Fin (n + 1), (f i).val < w then 1 else 0 : ℕ) : ℤ) =
        if ∀ i : Fin (n + 1), (f i).val < w then (1 : ℤ) else 0 := by split_ifs <;> rfl
    rw [hc, hind f hf, Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Finset.prod_const_one, Finset.prod_neg]
    ring
  rw [h1, Finset.sum_comm]
  have h2 :
      ∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powerset,
        ∑ f ∈ unbComp (n + 1) s,
          (-1 : ℤ) ^ S.card * ∏ i ∈ S, (if w ≤ (f i).val then (1 : ℤ) else 0) =
      ∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powerset,
        (-1 : ℤ) ^ S.card *
          (if w * S.card ≤ s then ((s - w * S.card + n).choose n : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    have hprod : ∀ f ∈ unbComp (n + 1) s,
        (∏ i ∈ S, (if w ≤ (f i).val then (1 : ℤ) else 0)) =
          if ∀ i ∈ S, w ≤ (f i).val then (1 : ℤ) else 0 := by
      intro f _
      by_cases h : ∀ i ∈ S, w ≤ (f i).val
      · rw [if_pos h]; exact Finset.prod_eq_one fun i hi => by simp [h i hi]
      · rw [if_neg h]; push Not at h; obtain ⟨i, hi, hlt⟩ := h
        exact Finset.prod_eq_zero hi (by simp [show ¬ w ≤ (f i).val by omega])
    rw [Finset.sum_congr rfl hprod, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hc := card_unbComp_ge_on n w s S
    rw [hc]
    split_ifs <;> simp
  rw [h2]
  have hpart : (Finset.univ : Finset (Fin (n + 1))).powerset =
      (Finset.range (n + 2)).biUnion (fun j => (Finset.univ : Finset (Fin (n + 1))).powersetCard j) := by
    ext S
    simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, true_and, true_iff]
    exact ⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S), rfl⟩
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hconst : ∀ S ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard j,
        (-1 : ℤ) ^ S.card * (if w * S.card ≤ s then ((s - w * S.card + n).choose n : ℤ) else 0) =
        (-1 : ℤ) ^ j * (if w * j ≤ s then ((s - w * j + n).choose n : ℤ) else 0) := by
      intro S hS; rw [(Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · intro j₁ _ j₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro S h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)

private theorem sum_range_11 (f : ℕ → ℤ) :
    ∑ j ∈ Finset.range 11, f j =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  simp [Finset.sum_range_succ]

/-- Exact Wave 2 WOTS+C digit-tuple count `|A(20, 64, 660)|`. -/
theorem card_wots_tuples_exact :
    (Finset.univ.filter (fun f : Fin 20 → Fin 64 => ∑ i, (f i).val = 660)).card =
      5975499113246168898441896884886260 := by
  have h := card_bounded_comp_ie 19 64 660
  have htrunc :
      (∑ j ∈ Finset.range 21,
        (-1 : ℤ) ^ j * ((20 : ℕ).choose j : ℤ) *
          (if 64 * j ≤ 660 then ((660 - 64 * j + 19).choose 19 : ℤ) else 0)) =
      ∑ j ∈ Finset.range 11,
        (-1 : ℤ) ^ j * (((20 : ℕ).descFactorial j / j.factorial : ℕ) : ℤ) *
          (((660 - 64 * j + 19).descFactorial 19 / (19 : ℕ).factorial : ℕ) : ℤ) := by
    rw [show (21 : ℕ) = 11 + 10 by rfl, Finset.sum_range_add]
    have hzero :
        ∑ x ∈ Finset.range 10,
          (-1 : ℤ) ^ (11 + x) * ((20 : ℕ).choose (11 + x) : ℤ) *
            (if 64 * (11 + x) ≤ 660 then ((660 - 64 * (11 + x) + 19).choose 19 : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hgt : ¬ (64 * (11 + x) ≤ 660) := by omega
      simp [hgt]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hle : 64 * j ≤ 660 := by have := Finset.mem_range.mp hj; omega
    simp only [hle, ite_true, Nat.choose_eq_descFactorial_div_factorial]
  rw [htrunc, sum_range_11] at h
  have hval :
      ((-1 : ℤ) ^ 0 * (((20 : ℕ).descFactorial 0 / (0 : ℕ).factorial : ℕ) : ℤ) *
          (((660 - 64 * 0 + 19).descFactorial 19 / (19 : ℕ).factorial : ℕ) : ℤ) +
        (-1 : ℤ) ^ 1 * (((20 : ℕ).descFactorial 1 / (1 : ℕ).factorial : ℕ) : ℤ) *
          (((660 - 64 * 1 + 19).descFactorial 19 / (19 : ℕ).factorial : ℕ) : ℤ) +
        (-1 : ℤ) ^ 2 * (((20 : ℕ).descFactorial 2 / (2 : ℕ).factorial : ℕ) : ℤ) *
          (((660 - 64 * 2 + 19).descFactorial 19 / (19 : ℕ).factorial : ℕ) : ℤ) +
        (-1 : ℤ) ^ 3 * (((20 : ℕ).descFactorial 3 / (3 : ℕ).factorial : ℕ) : ℤ) *
          (((660 - 64 * 3 + 19).descFactorial 19 / (19 : ℕ).factorial : ℕ) : ℤ) +
        (-1 : ℤ) ^ 4 * (((20 : ℕ).descFactorial 4 / (4 : ℕ).factorial : ℕ) : ℤ) *
          (((660 - 64 * 4 + 19).descFactorial 19 / (19 : ℕ).factorial : ℕ) : ℤ) +
        (-1 : ℤ) ^ 5 * (((20 : ℕ).descFactorial 5 / (5 : ℕ).factorial : ℕ) : ℤ) *
          (((660 - 64 * 5 + 19).descFactorial 19 / (19 : ℕ).factorial : ℕ) : ℤ) +
        (-1 : ℤ) ^ 6 * (((20 : ℕ).descFactorial 6 / (6 : ℕ).factorial : ℕ) : ℤ) *
          (((660 - 64 * 6 + 19).descFactorial 19 / (19 : ℕ).factorial : ℕ) : ℤ) +
        (-1 : ℤ) ^ 7 * (((20 : ℕ).descFactorial 7 / (7 : ℕ).factorial : ℕ) : ℤ) *
          (((660 - 64 * 7 + 19).descFactorial 19 / (19 : ℕ).factorial : ℕ) : ℤ) +
        (-1 : ℤ) ^ 8 * (((20 : ℕ).descFactorial 8 / (8 : ℕ).factorial : ℕ) : ℤ) *
          (((660 - 64 * 8 + 19).descFactorial 19 / (19 : ℕ).factorial : ℕ) : ℤ) +
        (-1 : ℤ) ^ 9 * (((20 : ℕ).descFactorial 9 / (9 : ℕ).factorial : ℕ) : ℤ) *
          (((660 - 64 * 9 + 19).descFactorial 19 / (19 : ℕ).factorial : ℕ) : ℤ) +
        (-1 : ℤ) ^ 10 * (((20 : ℕ).descFactorial 10 / (10 : ℕ).factorial : ℕ) : ℤ) *
          (((660 - 64 * 10 + 19).descFactorial 19 / (19 : ℕ).factorial : ℕ) : ℤ)) =
      (5975499113246168898441896884886260 : ℤ) := by decide
  rw [hval] at h
  exact_mod_cast h

/-! ### 3. Bijection from `BitVec 256` to WOTS+C `(digits, b0Lo, b0Hi, upper128)` -/

private def wotsPack (digs : Fin 20 → BitVec 6) (b0 b1 : BitVec 4) (hi : BitVec 128) : BitVec 256 :=
  let w0 : BitVec 64 := leCat (leCatVec (fun i : Fin 10 => digs ⟨i.val, by omega⟩)) b0
  let w1 : BitVec 64 := leCat (leCatVec (fun i : Fin 10 => digs ⟨10 + i.val, by omega⟩)) b1
  leCat (leCat w0 w1) hi

private def equivWots : BitVec 256 ≃ (Fin 20 → BitVec 6) × BitVec 4 × BitVec 4 × BitVec 128 where
  toFun d := (wotsDigit d, wotsB0Lo d, wotsB0Hi d, d.extractLsb' 128 128)
  invFun p := wotsPack p.1 p.2.1 p.2.2.1 p.2.2.2
  left_inv d := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [wotsPack, getLsbD_leCat]
    by_cases h128 : i < 128
    · rw [if_pos h128]
      by_cases h64 : i < 64
      · rw [if_pos h64]
        by_cases h60 : i < 60
        · rw [if_pos h60, getLsbD_leCatVec]
          have hlt : i < 10 * 6 := by omega
          rw [dif_pos hlt]
          simp only [wotsDigit, show i / 6 < 10 by omega, ite_true, BitVec.getLsbD_extractLsb',
            show i % 6 < 6 by omega, decide_true, Bool.true_and,
            show 6 * (i / 6) + i % 6 = i by omega]
        · rw [if_neg h60]
          simp only [wotsB0Lo, BitVec.getLsbD_extractLsb', show i - 60 < 4 by omega, decide_true,
            Bool.true_and, show 60 + (i - 60) = i by omega]
      · rw [if_neg h64]
        by_cases h60 : i - 64 < 60
        · rw [if_pos h60, getLsbD_leCatVec]
          have hlt : i - 64 < 10 * 6 := by omega
          rw [dif_pos hlt]
          simp only [wotsDigit, show ¬ (10 + (i - 64) / 6 < 10) by omega, ite_false,
            BitVec.getLsbD_extractLsb', show (i - 64) % 6 < 6 by omega, decide_true, Bool.true_and,
            show 10 + (i - 64) / 6 - 10 = (i - 64) / 6 by omega,
            show 64 + 6 * ((i - 64) / 6) + (i - 64) % 6 = i by omega]
        · rw [if_neg h60]
          simp only [wotsB0Hi, BitVec.getLsbD_extractLsb', show i - 64 - 60 < 4 by omega,
            decide_true, Bool.true_and, show 124 + (i - 64 - 60) = i by omega]
    · rw [if_neg h128]
      simp only [BitVec.getLsbD_extractLsb', show i - 128 < 128 by omega, decide_true,
        Bool.true_and, show 128 + (i - 128) = i by omega]
  right_inv p := by
    rcases p with ⟨digs, b0, b1, hi⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext j
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp only [wotsDigit, wotsPack]
      split_ifs with hj
      · simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, getLsbD_leCat,
          show 6 * j.val + k < 128 by omega, show 6 * j.val + k < 64 by omega,
          show 6 * j.val + k < 60 by omega, ite_true, getLsbD_leCatVec, dite_true]
        have hdiv : (6 * j.val + k) / 6 = j.val := by omega
        have hmod : (6 * j.val + k) % 6 = k := by omega
        simp only [hdiv, hmod]
      · simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, getLsbD_leCat,
          show 64 + 6 * (j.val - 10) + k < 128 by omega,
          show ¬ (64 + 6 * (j.val - 10) + k < 64) by omega,
          show 64 + 6 * (j.val - 10) + k - 64 < 60 by omega, ite_true, ite_false,
          getLsbD_leCatVec, dite_true]
        have hdiv : 10 + (64 + 6 * (j.val - 10) + k - 64) / 6 = j.val := by omega
        have hmod : (64 + 6 * (j.val - 10) + k - 64) % 6 = k := by omega
        simp only [hdiv, hmod]
    · apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp only [wotsB0Lo, wotsPack, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
        getLsbD_leCat, show 60 + k < 128 by omega, show 60 + k < 64 by omega,
        show ¬ (60 + k < 60) by omega, ite_true, ite_false, show 60 + k - 60 = k by omega]
    · apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp only [wotsB0Hi, wotsPack, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
        getLsbD_leCat, show 124 + k < 128 by omega,
        show ¬ (124 + k < 64) by omega, show ¬ (124 + k - 64 < 60) by omega, ite_true, ite_false,
        show 124 + k - 64 - 60 = k by omega]
    · apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp only [wotsPack, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
        getLsbD_leCat, show ¬ (128 + k < 128) by omega, ite_false,
        show 128 + k - 128 = k by omega]

private theorem foldl_finRange_eq_sum {n : ℕ} (f : Fin n → ℕ) :
    (List.finRange n).foldl (fun acc i => acc + f i) 0 = ∑ i : Fin n, f i := by
  have h1 : ∀ (l : List (Fin n)) (init : ℕ),
      l.foldl (fun acc i => acc + f i) init = init + (l.map f).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a t ih => intro init; simp [ih, Nat.add_assoc]
  rw [h1, Nat.zero_add]
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  have hto : (List.finRange n).toFinset = Finset.univ := by
    ext x; simp
  rw [← hto, List.sum_toFinset _ hnd]

theorem card_wotsDigestGood :
    (Finset.univ.filter (fun d : BitVec 256 => wotsDigestGood d = true)).card =
      5975499113246168898441896884886260 * 2 ^ 128 := by
  rw [← Fintype.card_subtype]
  let e : {d : BitVec 256 // wotsDigestGood d = true} ≃
      {f : Fin 20 → Fin 64 // ∑ i, (f i).val = 660} × BitVec 128 := {
    toFun := fun ⟨d, hd⟩ =>
      (⟨fun i => ⟨(wotsDigit d i).toNat, (wotsDigit d i).isLt⟩, by
        unfold wotsDigestGood wotsB0Zero wotsDigitSum WOTS_TARGET_SUM at hd
        simp only [Bool.and_eq_true, beq_iff_eq] at hd
        dsimp only
        rw [← foldl_finRange_eq_sum]
        exact hd.2⟩,
       d.extractLsb' 128 128)
    invFun := fun ⟨⟨f, hf⟩, hi⟩ =>
      ⟨equivWots.symm (fun i => BitVec.ofNat 6 (f i).val, 0#4, 0#4, hi), by
        let digs : Fin 20 → BitVec 6 := fun i => BitVec.ofNat 6 (f i).val
        let d := equivWots.symm (digs, 0#4, 0#4, hi)
        have he : equivWots d = (digs, 0#4, 0#4, hi) := equivWots.apply_symm_apply _
        have hd_digs : wotsDigit d = digs := congrArg Prod.fst he
        have hd_b0 : wotsB0Lo d = 0#4 := congrArg (fun x => x.2.1) he
        have hd_b1 : wotsB0Hi d = 0#4 := congrArg (fun x => x.2.2.1) he
        change wotsDigestGood d = true
        unfold wotsDigestGood wotsB0Zero wotsDigitSum WOTS_TARGET_SUM
        rw [hd_b0, hd_b1, foldl_finRange_eq_sum, hd_digs]
        have hdig : ∀ i : Fin 20, (digs i).toNat = (f i).val := fun i => by
          change (BitVec.ofNat 6 (f i).val).toNat = (f i).val
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (f i).isLt]
        simp_rw [hdig]
        rw [hf]
        rfl⟩
    left_inv := fun ⟨d, hd⟩ => by
      apply Subtype.ext
      unfold wotsDigestGood wotsB0Zero at hd
      simp only [Bool.and_eq_true, beq_iff_eq] at hd
      have hdigs : (fun i : Fin 20 => BitVec.ofNat 6 (wotsDigit d i).toNat) = wotsDigit d := by
        funext i
        exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wotsDigit d i).isLt])
      dsimp only
      have htuple : (fun i : Fin 20 => BitVec.ofNat 6 (wotsDigit d i).toNat, 0#4, 0#4,
          d.extractLsb' 128 128) = equivWots d := by
        simp only [equivWots, Equiv.coe_fn_mk, hdigs, hd.1.1, hd.1.2]
      rw [htuple]
      exact equivWots.symm_apply_apply d
    right_inv := fun ⟨⟨f, hf⟩, hi⟩ => by
      let digs : Fin 20 → BitVec 6 := fun i => BitVec.ofNat 6 (f i).val
      let d := equivWots.symm (digs, 0#4, 0#4, hi)
      have he : equivWots d = (digs, 0#4, 0#4, hi) := equivWots.apply_symm_apply _
      have hd_digs : wotsDigit d = digs := congrArg Prod.fst he
      have hd_hi : d.extractLsb' 128 128 = hi := congrArg (fun x => x.2.2.2) he
      refine Prod.ext (Subtype.ext ?_) hd_hi
      funext i
      apply Fin.ext
      dsimp only
      change (wotsDigit d i).toNat = (f i).val
      rw [hd_digs]
      change (BitVec.ofNat 6 (f i).val).toNat = (f i).val
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (f i).isLt]
  }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_subtype, card_wots_tuples_exact]; simp

private theorem wots_rate_le_one : ((7 : ℝ≥0) / 400000 : ℝ≥0) ≤ 1 := by
  rw [← NNReal.coe_le_coe]; push_cast; norm_num

theorem goodProb_wotsDigestGood_ge :
    (((7 : ℝ≥0) / 400000 : ℝ≥0) : ℝ≥0∞) ≤ goodProb wotsDigestGood := by
  unfold goodProb
  rw [probEvent_uniformSample]
  have hcard : Fintype.card (BitVec 256) = 2 ^ 256 := by simp
  rw [card_wotsDigestGood, hcard]
  have hnum : 7 * 2 ^ 128 ≤ 5975499113246168898441896884886260 * 400000 := by norm_num
  have hnum' : ((7 : ℝ≥0∞) * 2 ^ (128 : ℕ)) ≤
      (5975499113246168898441896884886260 : ℝ≥0∞) * 400000 := by
    exact_mod_cast hnum
  have h256 : (2 : ℝ≥0∞) ^ (256 : ℕ) = 2 ^ (128 : ℕ) * 2 ^ (128 : ℕ) := by rw [← pow_add]
  rw [ENNReal.coe_div (by norm_num)]
  simp only [ENNReal.coe_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [h256, ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num)]
  rw [ENNReal.div_le_iff (by norm_num) (by norm_num),
    mul_comm, ← mul_div_assoc,
    ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  simpa [mul_comm] using hnum'

theorem badProb_wotsDigestGood_le_nnreal :
    badProb wotsDigestGood ≤ ((1 - (7 : ℝ≥0) / 400000 : ℝ≥0) : ℝ≥0∞) :=
  badProb_le_of_goodProb_ge wots_rate_le_one goodProb_wotsDigestGood_ge

theorem badProb_wotsDigestGood_le_ofReal :
    badProb wotsDigestGood ≤ ENNReal.ofReal (1 - 7 / 400000) := by
  have h := badProb_le_ofReal_of_nnreal wots_rate_le_one badProb_wotsDigestGood_le_nnreal
  simpa using h

private theorem wots_rate_tight_le_one : ((1756 : ℝ≥0) / 10 ^ 8 : ℝ≥0) ≤ 1 := by
  rw [← NNReal.coe_le_coe]; push_cast; norm_num

theorem goodProb_wotsDigestGood_ge_tight :
    (((1756 : ℝ≥0) / 10 ^ 8 : ℝ≥0) : ℝ≥0∞) ≤ goodProb wotsDigestGood := by
  unfold goodProb
  rw [probEvent_uniformSample]
  have hcard : Fintype.card (BitVec 256) = 2 ^ 256 := by simp
  rw [card_wotsDigestGood, hcard]
  have hnum : 1756 * 2 ^ 128 ≤ 5975499113246168898441896884886260 * 10 ^ 8 := by norm_num
  have hnum' : ((1756 : ℝ≥0∞) * 2 ^ (128 : ℕ)) ≤
      (5975499113246168898441896884886260 : ℝ≥0∞) * 10 ^ 8 := by
    exact_mod_cast hnum
  have h256 : (2 : ℝ≥0∞) ^ (256 : ℕ) = 2 ^ (128 : ℕ) * 2 ^ (128 : ℕ) := by rw [← pow_add]
  rw [ENNReal.coe_div (by norm_num)]
  simp only [ENNReal.coe_ofNat, ENNReal.coe_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [h256, ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num)]
  rw [ENNReal.div_le_iff (by norm_num) (by norm_num),
    mul_comm, ← mul_div_assoc,
    ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  simpa [mul_comm] using hnum'

theorem badProb_wotsDigestGood_le_nnreal_tight :
    badProb wotsDigestGood ≤ ((1 - (1756 : ℝ≥0) / 10 ^ 8 : ℝ≥0) : ℝ≥0∞) :=
  badProb_le_of_goodProb_ge wots_rate_tight_le_one goodProb_wotsDigestGood_ge_tight

end ShrincsGolfCandidate.W2.Prob
