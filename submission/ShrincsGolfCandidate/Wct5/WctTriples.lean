import ShrincsGolfCandidate.Wct5.Codebook
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum

/-!
# Exact Dominated-Triple Counts for WCT5-H43 (`M2-3424`) 2-Shape WCT-Forest

Proves both Shape A and Shape B dominated-triple bounds with zero `sorry` and zero `native_decide`:
- Shape A (`L_c = 4, w_c = 32, V_c = 43, M_A = 13,724`): `WCT_TRIPLES_A = 193,846,263,252`
- Shape B (`L_c = 5, w_c = 24, V_c = 35, M_B = 75,426`): `WCT_TRIPLES_B = 16,058,301,810,096`

Uses a unified `(L, w, V)` inclusion-exclusion engine plus a 12-entry boundary convolution
(`B = V - (w - 1) = 12` for both shapes) with inner-coordinate summation collapsed analytically.
-/

namespace ShrincsGolfCandidate.Wct5.WctTriples

attribute [-instance] FinEnum.instFintype

open ShrincsGolfCandidate.Wct5
open ShrincsGolfCandidate.Wct5.Codebook
open scoped BigOperators

def WCT_TRIPLES_A : Nat := 193846263252
def WCT_TRIPLES_B : Nat := 16058301810096

/-! ### 1. Fast Structural Helpers (`sumRangeFrom`, `dotList`, `dotMinGo`, `dotLinGo`) -/

def sumRangeFrom (f : Nat → Nat) (lo : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => f lo + sumRangeFrom f (lo + 1) n

theorem sumRangeFrom_eq_sum (f : Nat → Nat) :
    ∀ n lo, sumRangeFrom f lo n = ∑ i ∈ Finset.range n, f (lo + i) := by
  intro n
  induction n with
  | zero => intro lo; simp [sumRangeFrom]
  | succ n ih =>
    intro lo
    simp only [sumRangeFrom, ih (lo + 1), Finset.sum_range_succ', Nat.add_zero]
    have hsh : (∑ k ∈ Finset.range n, f (lo + 1 + k)) = ∑ k ∈ Finset.range n, f (lo + (k + 1)) := by
      apply Finset.sum_congr rfl; intro k _; rw [show lo + 1 + k = lo + (k + 1) by omega]
    rw [hsh]; omega

def dotList : List Nat → List Nat → Nat
  | x :: xs, y :: ys => x * y + dotList xs ys
  | _, _ => 0

theorem dotList_eq_sum : ∀ (a b : List Nat), a.length = b.length →
    dotList a b = ∑ i ∈ Finset.range a.length, a.getD i 0 * b.getD i 0 := by
  intro a
  induction a with
  | nil => intro b hb; cases b <;> simp [dotList] at hb ⊢
  | cons x xs ih =>
    intro b hb
    cases b with
    | nil => simp at hb
    | cons y ys =>
      simp only [List.length_cons] at hb ⊢
      simp only [dotList, ih ys (by omega), Finset.sum_range_succ']
      have h0 : (x :: xs).getD 0 0 = x := rfl
      have h1 : (y :: ys).getD 0 0 = y := rfl
      have hsucc : ∀ k, (x :: xs).getD (k + 1) 0 = xs.getD k 0 := fun _ => rfl
      have hsucc' : ∀ k, (y :: ys).getD (k + 1) 0 = ys.getD k 0 := fun _ => rfl
      simp only [h0, h1, hsucc, hsucc']
      omega

def dotMinGo (c : Nat) : Nat → List Nat → Nat
  | 0, _ => 0
  | _ + 1, [] => 0
  | rem + 1, x :: xs => x * min c (rem + 1) + dotMinGo c rem xs

theorem dotMinGo_eq_sum (c : Nat) : ∀ (B : Nat) (l : List Nat), l.length = B →
    dotMinGo c B l = ∑ u ∈ Finset.range B, l.getD u 0 * min c (B - u) := by
  intro B
  induction B with
  | zero => intro l _; simp [dotMinGo]
  | succ B ih =>
    intro l hl
    cases l with
    | nil => simp at hl
    | cons x xs =>
      simp only [List.length_cons] at hl
      simp only [dotMinGo, ih xs (by omega), Finset.sum_range_succ', Nat.sub_zero]
      have h0 : (x :: xs).getD 0 0 = x := rfl
      have hsucc : ∀ k, (x :: xs).getD (k + 1) 0 = xs.getD k 0 := fun _ => rfl
      have hsub : ∀ k, B + 1 - (k + 1) = B - k := fun k => by omega
      simp only [h0, hsucc, hsub]
      omega

def dotLinGo : Nat → List Nat → Nat
  | 0, _ => 0
  | _ + 1, [] => 0
  | rem + 1, x :: xs => 2 * (rem + 1) * x + dotLinGo rem xs

theorem dotLinGo_eq_sum : ∀ (B : Nat) (l : List Nat), l.length = B →
    dotLinGo B l = ∑ u ∈ Finset.range B, 2 * (B - u) * l.getD u 0 := by
  intro B
  induction B with
  | zero => intro l _; simp [dotLinGo]
  | succ B ih =>
    intro l hl
    cases l with
    | nil => simp at hl
    | cons x xs =>
      simp only [List.length_cons] at hl
      simp only [dotLinGo, ih xs (by omega), Finset.sum_range_succ', Nat.sub_zero]
      have h0 : (x :: xs).getD 0 0 = x := rfl
      have hsucc : ∀ k, (x :: xs).getD (k + 1) 0 = xs.getD k 0 := fun _ => rfl
      have hsub : ∀ k, B + 1 - (k + 1) = B - k := fun k => by omega
      simp only [h0, hsucc, hsub]
      omega

theorem getD_reverse_eq (l : List Nat) (i : Nat) (hi : i < l.length) :
    l.reverse.getD i 0 = l.getD (l.length - 1 - i) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_reverse hi]

theorem dpBounded_eq_zero_of_gt (w : Nat) : ∀ m s, s > (w - 1) * m → dpBounded w m s = 0 := by
  intro m
  induction m with
  | zero => intro s hs; simp [dpBounded, show s ≠ 0 by omega]
  | succ m ih =>
    intro s hs
    simp only [dpBounded, convSpec]
    apply Finset.sum_eq_zero
    intro d hd
    have hdw : d < w := Finset.mem_range.mp hd
    by_cases hds : d ≤ s
    · simp only [hds, ↓reduceIte]
      have hmul : (w - 1) * (m + 1) = (w - 1) * m + (w - 1) := by ring
      exact ih (s - d) (by omega)
    · simp [hds]

theorem sum_convSpec_eq_dotMin (c B : Nat) (f : Nat → Nat) :
    (∑ a ∈ Finset.range B, convSpec c f a) = ∑ u ∈ Finset.range B, f u * min c (B - u) := by
  unfold convSpec
  rw [Finset.sum_comm]
  have hinner : ∀ d ∈ Finset.range c,
      (∑ a ∈ Finset.range B, if d ≤ a then f (a - d) else 0) =
        ∑ u ∈ Finset.range B, if d < B - u then f u else 0 := by
    intro d _
    by_cases hd : d < B
    · have h1 : (∑ a ∈ Finset.range B, if d ≤ a then f (a - d) else 0) =
          ∑ u ∈ Finset.range (B - d), f u := by
        conv_lhs => rw [show B = d + (B - d) by omega, Finset.sum_range_add]
        have hlo : (∑ a ∈ Finset.range d, if d ≤ a then f (a - d) else 0) = 0 :=
          Finset.sum_eq_zero fun a ha => by simp [show ¬ (d ≤ a) by have := Finset.mem_range.mp ha; omega]
        rw [hlo, Nat.zero_add]
        apply Finset.sum_congr rfl; intro u _; simp
      have h2 : (∑ u ∈ Finset.range B, if d < B - u then f u else 0) =
          ∑ u ∈ Finset.range (B - d), f u := by
        conv_lhs => rw [show B = (B - d) + d by omega, Finset.sum_range_add]
        have hhi : (∑ j ∈ Finset.range d, if d < (B - d) + d - ((B - d) + j) then f ((B - d) + j) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [show ¬ (d < (B - d) + d - ((B - d) + j)) by omega]
        rw [hhi, Nat.add_zero]
        apply Finset.sum_congr rfl; intro u hu
        have huLt := Finset.mem_range.mp hu
        simp [show d < (B - d) + d - u by omega]
      exact h1.trans h2.symm
    · have h1 : (∑ a ∈ Finset.range B, if d ≤ a then f (a - d) else 0) = 0 :=
        Finset.sum_eq_zero fun a ha => by simp [show ¬ (d ≤ a) by have := Finset.mem_range.mp ha; omega]
      have h2 : (∑ u ∈ Finset.range B, if d < B - u then f u else 0) = 0 :=
        Finset.sum_eq_zero fun u _ => by simp [show ¬ (d < B - u) by omega]
      exact h1.trans h2.symm
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro u _
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  congr 1
  have hfilt : (Finset.range c).filter (fun d => d < B - u) = Finset.range (min c (B - u)) := by
    ext d; simp [Finset.mem_filter, Finset.mem_range]
  rw [hfilt, Finset.card_range]

/-! ### 2. Evaluators & Kernel-Checked Exact Values for Shapes A and B -/

def sumEFast (w V : Nat) (sufRow sufRowRev : List Nat) (remCoords : Nat) : Nat → Nat → List Nat → Nat
  | 0, remSum, dist =>
      let wVal := dotList dist sufRowRev
      sufRow.getD remSum 0 * wVal * wVal
  | k + 1, remSum, dist =>
      if remSum > (w - 1) * (k + 1 + remCoords) then 0
      else
        let hi := min (w - 1) remSum
        sumRangeFrom (fun c =>
          sumEFast w V sufRow sufRowRev remCoords k (remSum - c) (convWin c V dist)) 1 hi

def sumDistB (w B : Nat) (baseFn : Nat → Nat → List Nat → Nat) :
    Nat → Nat → Nat → List Nat → Nat
  | 0, remSum, prod, distB => baseFn remSum prod distB
  | k + 1, remSum, prod, distB =>
      sumRangeFrom (fun c =>
        sumDistB w B baseFn k (remSum - c) (prod * c) (convWin c (B - 1) distB)) 1 (min (w - 1) remSum)

def baseLast (w B remSum prod : Nat) (distB : List Nat) : Nat :=
  let lo := if remSum ≥ w then remSum - (w - 1) else 1
  let hi := min (w - 1) remSum
  if lo ≤ hi then
    sumRangeFrom (fun c =>
      let wc := prod * c - dotMinGo c B distB
      wc * wc) lo (hi - lo + 1)
  else 0

def baseE3B (remSum prod : Nat) (distB : List Nat) : Nat :=
  let corr := dotLinGo 12 distB
  let wc := (prod * (40 + remSum) - 2 * corr) / 2
  let s2 := if remSum < 24 then remSum + 1 else 47 - remSum
  s2 * wc * wc

-- Shape A (`L = 4, w = 32, V = 43, B = 12`)
def EAVal (k : Nat) : Nat :=
  let r := 4 - k
  let suf := wctCntAFast r
  sumEFast WCT_WC_A WCT_VC_A suf suf.reverse r k WCT_VC_A (1 :: List.replicate WCT_VC_A 0)

def E3AFast : Nat :=
  sumDistB WCT_WC_A 12 (baseLast WCT_WC_A 12) 2 WCT_VC_A 1 (1 :: List.replicate 11 0)

-- Shape B (`L = 5, w = 24, V = 35, B = 12`)
def EBVal (k : Nat) : Nat :=
  let r := 5 - k
  let suf := wctCntBFast r
  sumEFast WCT_WC_B WCT_VC_B suf suf.reverse r k WCT_VC_B (1 :: List.replicate WCT_VC_B 0)

def E3BFast : Nat :=
  sumDistB WCT_WC_B 12 baseE3B 3 WCT_VC_B 1 (1 :: List.replicate 11 0)

def E3BFastSlice (c0 : Nat) : Nat :=
  sumDistB WCT_WC_B 12 baseE3B 2 (WCT_VC_B - c0) c0 (convWin c0 11 (1 :: List.replicate 11 0))

def E4BFast : Nat :=
  sumDistB WCT_WC_B 12 (baseLast WCT_WC_B 12) 3 WCT_VC_B 1 (1 :: List.replicate 11 0)

def E4BFastSlice (c0 : Nat) : Nat :=
  sumDistB WCT_WC_B 12 (baseLast WCT_WC_B 12) 2 (WCT_VC_B - c0) c0 (convWin c0 11 (1 :: List.replicate 11 0))

-- Shape A kernel reductions
set_option maxRecDepth 20000 in private theorem eval_EA0 : EAVal 0 = 2584890367424 := rfl
set_option maxRecDepth 20000 in private theorem eval_EA1 : EAVal 1 = 821186789803 := rfl
set_option maxRecDepth 50000 in private theorem eval_EA2 : EAVal 2 = 154117336406 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E3AFast : E3AFast = 7750240849 := rfl

-- Shape B kernel reductions
set_option maxRecDepth 20000 in private theorem eval_EB0 : EBVal 0 = 429104659408776 := rfl
set_option maxRecDepth 20000 in private theorem eval_EB1 : EBVal 1 = 133541171051561 := rfl
set_option maxRecDepth 50000 in private theorem eval_EB2 : EBVal 2 = 28375639389253 := rfl

set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E3B_1 : E3BFastSlice 1 = 16754460888 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E3B_2 : E3BFastSlice 2 = 56542820576 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E3B_3 : E3BFastSlice 3 = 106203724792 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E3B_4 : E3BFastSlice 4 = 155897916032 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E3B_5 : E3BFastSlice 5 = 198872917632 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E3B_6 : E3BFastSlice 6 = 231098373504 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E3B_7 : E3BFastSlice 7 = 250812700319 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E3B_8 : E3BFastSlice 8 = 258021724656 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E3B_9 : E3BFastSlice 9 = 253988508038 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E3B_10 : E3BFastSlice 10 = 240750681608 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E3B_11 : E3BFastSlice 11 = 220697424736 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E3B_12 : E3BFastSlice 12 = 196232864880 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E3B_13 : E3BFastSlice 13 = 169546317850 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E3B_14 : E3BFastSlice 14 = 142502628056 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E3B_15 : E3BFastSlice 15 = 116594276591 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E3B_16 : E3BFastSlice 16 = 92874511312 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E3B_17 : E3BFastSlice 17 = 71994410772 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E3B_18 : E3BFastSlice 18 = 54260872352 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E3B_19 : E3BFastSlice 19 = 39705015780 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E3B_20 : E3BFastSlice 20 = 28152975392 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E3B_21 : E3BFastSlice 21 = 19293205412 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E3B_22 : E3BFastSlice 22 = 12736264528 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E3B_23 : E3BFastSlice 23 = 8064600791 := rfl

private theorem sumDistB_step (w B : Nat) (baseFn : Nat → Nat → List Nat → Nat)
    (k remSum prod : Nat) (distB : List Nat) :
    sumDistB w B baseFn (k + 1) remSum prod distB =
      sumRangeFrom (fun c => sumDistB w B baseFn k (remSum - c) (prod * c) (convWin c (B - 1) distB))
        1 (min (w - 1) remSum) := rfl

private theorem sumRangeFrom_23 (f : Nat → Nat) :
    sumRangeFrom f 1 23 =
      f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 +
      (f 13 + (f 14 + (f 15 + (f 16 + (f 17 + (f 18 + (f 19 + (f 20 + (f 21 + (f 22 + (f 23 + 0)))))))))))))))))))))) := by
  simp only [sumRangeFrom]

private theorem eval_E3BFast : E3BFast = 2941599196497 := by
  have hunfold : E3BFast =
      E3BFastSlice 1 + (E3BFastSlice 2 + (E3BFastSlice 3 + (E3BFastSlice 4 + (E3BFastSlice 5 + (E3BFastSlice 6 + (E3BFastSlice 7 + (E3BFastSlice 8 + (E3BFastSlice 9 + (E3BFastSlice 10 + (E3BFastSlice 11 + (E3BFastSlice 12 + (E3BFastSlice 13 + (E3BFastSlice 14 + (E3BFastSlice 15 + (E3BFastSlice 16 + (E3BFastSlice 17 + (E3BFastSlice 18 + (E3BFastSlice 19 + (E3BFastSlice 20 + (E3BFastSlice 21 + (E3BFastSlice 22 + (E3BFastSlice 23 + 0)))))))))))))))))))))) := by
    unfold E3BFast
    rw [sumDistB_step, show min (WCT_WC_B - 1) WCT_VC_B = 23 by decide, sumRangeFrom_23]
    simp only [Nat.one_mul, show (12 : Nat) - 1 = 11 from rfl]
    unfold E3BFastSlice
    rfl
  rw [hunfold, eval_E3B_1, eval_E3B_2, eval_E3B_3, eval_E3B_4, eval_E3B_5, eval_E3B_6, eval_E3B_7,
      eval_E3B_8, eval_E3B_9, eval_E3B_10, eval_E3B_11, eval_E3B_12, eval_E3B_13, eval_E3B_14,
      eval_E3B_15, eval_E3B_16, eval_E3B_17, eval_E3B_18, eval_E3B_19, eval_E3B_20, eval_E3B_21,
      eval_E3B_22, eval_E3B_23]

set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E4B_1 : E4BFastSlice 1 = 638177540 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E4B_2 : E4BFastSlice 2 = 2013251438 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E4B_3 : E4BFastSlice 3 = 3537430269 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E4B_4 : E4BFastSlice 4 = 4860701744 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E4B_5 : E4BFastSlice 5 = 5807000786 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E4B_6 : E4BFastSlice 6 = 6320690016 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E4B_7 : E4BFastSlice 7 = 6423531662 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E4B_8 : E4BFastSlice 8 = 6181638272 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E4B_9 : E4BFastSlice 9 = 5681369406 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E4B_10 : E4BFastSlice 10 = 5012793974 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E4B_11 : E4BFastSlice 11 = 4259165153 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E4B_12 : E4BFastSlice 12 = 3490859736 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E4B_13 : E4BFastSlice 13 = 2762420024 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E4B_14 : E4BFastSlice 14 = 2111708522 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E4B_15 : E4BFastSlice 15 = 1560576270 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E4B_16 : E4BFastSlice 16 = 1115014048 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E4B_17 : E4BFastSlice 17 = 769878958 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E4B_18 : E4BFastSlice 18 = 513213870 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E4B_19 : E4BFastSlice 19 = 329812753 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E4B_20 : E4BFastSlice 20 = 203892832 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E4B_21 : E4BFastSlice 21 = 120880812 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E4B_22 : E4BFastSlice 22 = 68415516 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in private theorem eval_E4B_23 : E4BFastSlice 23 = 36722712 := rfl

private theorem eval_E4BFast : E4BFast = 63819146313 := by
  have hunfold : E4BFast =
      E4BFastSlice 1 + (E4BFastSlice 2 + (E4BFastSlice 3 + (E4BFastSlice 4 + (E4BFastSlice 5 + (E4BFastSlice 6 + (E4BFastSlice 7 + (E4BFastSlice 8 + (E4BFastSlice 9 + (E4BFastSlice 10 + (E4BFastSlice 11 + (E4BFastSlice 12 + (E4BFastSlice 13 + (E4BFastSlice 14 + (E4BFastSlice 15 + (E4BFastSlice 16 + (E4BFastSlice 17 + (E4BFastSlice 18 + (E4BFastSlice 19 + (E4BFastSlice 20 + (E4BFastSlice 21 + (E4BFastSlice 22 + (E4BFastSlice 23 + 0)))))))))))))))))))))) := by
    unfold E4BFast
    rw [sumDistB_step, show min (WCT_WC_B - 1) WCT_VC_B = 23 by decide, sumRangeFrom_23]
    simp only [Nat.one_mul, show (12 : Nat) - 1 = 11 from rfl]
    unfold E4BFastSlice
    rfl
  rw [hunfold, eval_E4B_1, eval_E4B_2, eval_E4B_3, eval_E4B_4, eval_E4B_5, eval_E4B_6, eval_E4B_7,
      eval_E4B_8, eval_E4B_9, eval_E4B_10, eval_E4B_11, eval_E4B_12, eval_E4B_13, eval_E4B_14,
      eval_E4B_15, eval_E4B_16, eval_E4B_17, eval_E4B_18, eval_E4B_19, eval_E4B_20, eval_E4B_21,
      eval_E4B_22, eval_E4B_23]

/-! ### 3. Generic `(L, w, V)` Prefix Counts, Constrained Sums, and Inclusion-Exclusion -/

def prefixCount (w : Nat) : (k : Nat) → (Fin k → Fin w) → Nat → Nat
  | 0, _, a => if a = 0 then 1 else 0
  | k + 1, cs, a => convSpec (cs (Fin.last k)).val (prefixCount w k (fun i => cs i.castSucc)) a

theorem card_prefix_eq (w : Nat) : ∀ (k : Nat) (cs : Fin k → Fin w) (a : Nat),
    (Finset.univ.filter fun u : Fin k → Fin w =>
      (∀ i : Fin k, (u i).val < (cs i).val) ∧ ∑ i : Fin k, (u i).val = a).card =
      prefixCount w k cs a := by
  intro k
  induction k with
  | zero =>
    intro cs a
    cases a <;> simp [prefixCount]
  | succ k ih =>
    intro cs a
    simp only [prefixCount, convSpec]
    let lastVal : (Fin (k + 1) → Fin w) → Nat := fun u => (u (Fin.last k)).val
    have hmaps : ∀ u ∈ Finset.univ.filter (fun u : Fin (k + 1) → Fin w =>
        (∀ i : Fin (k + 1), (u i).val < (cs i).val) ∧ ∑ i : Fin (k + 1), (u i).val = a),
        lastVal u ∈ Finset.range (cs (Fin.last k)).val := by
      intro u hu
      exact Finset.mem_range.mpr ((Finset.mem_filter.mp hu).2.1 (Fin.last k))
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro d hd
    have hdc : d < (cs (Fin.last k)).val := Finset.mem_range.mp hd
    have hdw : d < w := lt_trans hdc (cs (Fin.last k)).isLt
    by_cases hda : d ≤ a
    · simp only [hda, ↓reduceIte, ← ih (fun i => cs i.castSucc) (a - d)]
      apply Finset.card_bij (fun (u : Fin (k + 1) → Fin w) _ => fun i : Fin k => u i.castSucc)
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, lastVal] at hu ⊢
        rw [Fin.sum_univ_castSucc] at hu
        exact ⟨fun i => hu.1.1 i.castSucc, by omega⟩
      · intro u1 hu1 u2 hu2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, lastVal] at hu1 hu2
        funext i
        refine Fin.lastCases ?_ (fun j => congrFun heq j) i
        exact Fin.ext (hu1.2.trans hu2.2.symm)
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨Fin.snoc v ⟨d, hdw⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_castSucc,
            Fin.snoc_castSucc, Fin.snoc_last, lastVal]
          refine ⟨⟨fun i => Fin.lastCases (by simpa using hdc) (fun j => by simpa using hv.1 j) i,
                  by omega⟩, trivial⟩
        · funext j; simp
    · simp only [hda, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu hlast
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rw [Fin.sum_univ_castSucc] at hu
      change (u (Fin.last k)).val = d at hlast
      omega

theorem prefixCount_zero_of_exists_zero (w : Nat) : ∀ (k : Nat) (cs : Fin k → Fin w) (a : Nat),
    (∃ i : Fin k, (cs i).val = 0) → prefixCount w k cs a = 0 := by
  intro k
  induction k with
  | zero => intro cs a ⟨i, _⟩; exact Fin.elim0 i
  | succ k ih =>
    intro cs a ⟨i, hi⟩
    simp only [prefixCount, convSpec]
    refine Fin.lastCases ?_ (fun j hj => ?_) i hi
    · intro hlast; simp [hlast]
    · apply Finset.sum_eq_zero; intro d _
      by_cases hda : d ≤ a
      · simp only [hda, ↓reduceIte]; exact ih _ _ ⟨j, hj⟩
      · simp [hda]

def wConstrained (L w V k : Nat) (cs : Fin k → Fin w) : Nat :=
  ∑ a ∈ Finset.range (V + 1), prefixCount w k cs a * dpBounded w (L - k) (V - a)

private theorem wConstrained_cast {L w V m n : Nat} (h : m = n)
    (cs1 : Fin m → Fin w) (cs2 : Fin n → Fin w)
    (hagree : ∀ x : Fin m, cs1 x = cs2 ⟨x.val, by omega⟩) :
    wConstrained L w V m cs1 = wConstrained L w V n cs2 := by
  subst h
  have hfun : cs1 = cs2 := funext fun x => hagree x
  rw [hfun]

def validWctGen (L w V : Nat) : Finset (Fin L → Fin w) :=
  Finset.univ.filter fun u : Fin L → Fin w => ∑ i : Fin L, (u i).val = V

theorem mem_validWctGen {L w V : Nat} {u : Fin L → Fin w} :
    u ∈ validWctGen L w V ↔ ∑ i : Fin L, (u i).val = V := by
  simp [validWctGen]

theorem card_constrained (L w V : Nat) (hw : 0 < w) (k : Nat) (hk : k ≤ L) (cs : Fin k → Fin w) :
    (Finset.univ.filter fun u : Fin L → Fin w =>
      (∑ i : Fin L, (u i).val) = V ∧ ∀ i : Fin k, (u ⟨i.val, by omega⟩).val < (cs i).val).card =
      wConstrained L w V k cs := by
  unfold wConstrained
  let preSum : (Fin L → Fin w) → Nat := fun u => ∑ i : Fin k, (u ⟨i.val, by omega⟩).val
  have hsplit : ∀ u : Fin L → Fin w,
      (∑ i : Fin L, (u i).val) = preSum u + ∑ j : Fin (L - k), (u ⟨k + j.val, by omega⟩).val := by
    intro u
    unfold preSum
    have hL : L = k + (L - k) := by omega
    let g : Nat → Nat := fun i => if h : i < L then (u ⟨i, h⟩).val else 0
    have hl : (∑ i : Fin L, (u i).val) = ∑ i ∈ Finset.range L, g i := by
      have h1 : (∑ i : Fin L, (u i).val) = ∑ i : Fin L, g i.val :=
        Finset.sum_congr rfl (fun i _ => by simp [g])
      rw [h1, Fin.sum_univ_eq_sum_range]
    have hp : (∑ i : Fin k, (u ⟨i.val, by omega⟩).val) = ∑ i ∈ Finset.range k, g i := by
      have h1 : (∑ i : Fin k, (u ⟨i.val, by omega⟩).val) = ∑ i : Fin k, g i.val :=
        Finset.sum_congr rfl (fun i _ => by simp [g, show i.val < L by omega])
      rw [h1, Fin.sum_univ_eq_sum_range]
    have hs : (∑ j : Fin (L - k), (u ⟨k + j.val, by omega⟩).val) =
        ∑ j ∈ Finset.range (L - k), g (k + j) := by
      have h1 : (∑ j : Fin (L - k), (u ⟨k + j.val, by omega⟩).val) = ∑ j : Fin (L - k), g (k + j.val) :=
        Finset.sum_congr rfl (fun j _ => by simp [g, show k + j.val < L by omega])
      rw [h1, Fin.sum_univ_eq_sum_range (fun j => g (k + j)) (L - k)]
    rw [hl, hp, hs, ← Finset.sum_range_add, ← hL]
  have hmaps : ∀ u ∈ Finset.univ.filter (fun u : Fin L → Fin w =>
      (∑ i : Fin L, (u i).val) = V ∧ ∀ i : Fin k, (u ⟨i.val, by omega⟩).val < (cs i).val),
      preSum u ∈ Finset.range (V + 1) := by
    intro u hu
    have hsu := (Finset.mem_filter.mp hu).2.1
    have hsp := hsplit u
    exact Finset.mem_range.mpr (by omega)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro a ha
  have haLe : a ≤ V := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [← card_prefix_eq w k cs a, ← card_fin_sum_eq w hw (L - k) (V - a), ← Finset.card_product]
  apply Finset.card_bij (fun u _ =>
      (fun i : Fin k => u ⟨i.val, by omega⟩, fun j : Fin (L - k) => u ⟨k + j.val, by omega⟩))
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hu ⊢
    have hsp := hsplit u
    exact ⟨⟨hu.1.2, hu.2⟩, by omega⟩
  · intro u1 _ u2 _ heq
    funext i
    by_cases hlt : i.val < k
    · exact congrFun (congrArg Prod.fst heq) ⟨i.val, hlt⟩
    · have hj : i.val - k < L - k := by omega
      have h := congrFun (congrArg Prod.snd heq) ⟨i.val - k, hj⟩
      simpa [show k + (i.val - k) = i.val by omega] using h
  · intro p hp
    rcases p with ⟨u1, u2⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    let u : Fin L → Fin w := fun i =>
      if h : i.val < k then u1 ⟨i.val, h⟩ else u2 ⟨i.val - k, by omega⟩
    refine ⟨u, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hpre : preSum u = a := by
        unfold preSum
        have heq : (∑ i : Fin k, (u ⟨i.val, by omega⟩).val) = ∑ i : Fin k, (u1 i).val :=
          Finset.sum_congr rfl (fun i _ => by simp [u, i.isLt])
        rw [heq]; exact hp.1.2
      have hsuf : (∑ j : Fin (L - k), (u ⟨k + j.val, by omega⟩).val) = V - a := by
        have heq : (∑ j : Fin (L - k), (u ⟨k + j.val, by omega⟩).val) = ∑ j : Fin (L - k), (u2 j).val :=
          Finset.sum_congr rfl (fun j _ => by simp [u, show ¬ (k + j.val < k) by omega])
        rw [heq]; exact hp.2
      have hsp := hsplit u
      refine ⟨⟨by omega, fun i => by simp [u, i.isLt]; exact hp.1.1 i⟩, hpre⟩
    · apply Prod.ext
      · funext i; simp [u, i.isLt]
      · funext j; simp [u, show ¬ (k + j.val < k) by omega]

def ECard (L w V k : Nat) : Nat :=
  ∑ t3 ∈ validWctGen L w V,
    ((validWctGen L w V).filter fun t1 => ∀ i : Fin L, i.val < k → (t1 i).val < (t3 i).val).card *
    ((validWctGen L w V).filter fun t2 => ∀ i : Fin L, i.val < k → (t2 i).val < (t3 i).val).card

theorem ECard_L_eq_zero (L w V : Nat) (hL : 0 < L) : ECard L w V L = 0 := by
  unfold ECard
  apply Finset.sum_eq_zero; intro t3 ht3
  have h3 : ∑ i : Fin L, (t3 i).val = V := mem_validWctGen.mp ht3
  have hempty : ((validWctGen L w V).filter fun t1 => ∀ i : Fin L, i.val < L → (t1 i).val < (t3 i).val).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t1 ht1 hlt
    have h1 : ∑ i : Fin L, (t1 i).val = V := mem_validWctGen.mp ht1
    have hsumLt : ∑ i : Fin L, (t1 i).val < ∑ i : Fin L, (t3 i).val :=
      Finset.sum_lt_sum (fun i _ => le_of_lt (hlt i i.isLt)) ⟨⟨0, hL⟩, Finset.mem_univ _, hlt ⟨0, hL⟩ hL⟩
    omega
  rw [hempty, zero_mul]

theorem ECard_eq_sum_prefix (L w V : Nat) (hw : 0 < w) (k : Nat) (hk : k ≤ L) :
    ECard L w V k = ∑ cs : Fin k → Fin w,
      (if ∑ i : Fin k, (cs i).val ≤ V then
        dpBounded w (L - k) (V - ∑ i : Fin k, (cs i).val) *
          wConstrained L w V k cs * wConstrained L w V k cs
       else 0) := by
  unfold ECard
  let getPre : (Fin L → Fin w) → (Fin k → Fin w) := fun t3 i => t3 ⟨i.val, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := getPre) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro cs _
  have htermEq : ∀ t3 ∈ (validWctGen L w V).filter (fun u => getPre u = cs),
      ((validWctGen L w V).filter fun t1 => ∀ i : Fin L, i.val < k → (t1 i).val < (t3 i).val).card =
        wConstrained L w V k cs := by
    intro t3 ht3
    have hpre : ∀ i : Fin k, t3 ⟨i.val, by omega⟩ = cs i := fun i => congrFun (Finset.mem_filter.mp ht3).2 i
    rw [← card_constrained L w V hw k hk cs]
    congr 1; ext t1
    simp only [validWctGen, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, hlt⟩; exact ⟨h1, fun i => by rw [← hpre i]; exact hlt ⟨i.val, by omega⟩ i.isLt⟩
    · rintro ⟨h1, hlt⟩; exact ⟨h1, fun i hi => by have := hlt ⟨i.val, hi⟩; rw [← hpre ⟨i.val, hi⟩] at this; exact this⟩
  have hsumConst : (∑ t3 ∈ (validWctGen L w V).filter (fun u => getPre u = cs),
      ((validWctGen L w V).filter fun t1 => ∀ i : Fin L, i.val < k → (t1 i).val < (t3 i).val).card *
      ((validWctGen L w V).filter fun t2 => ∀ i : Fin L, i.val < k → (t2 i).val < (t3 i).val).card) =
      ((validWctGen L w V).filter (fun u => getPre u = cs)).card * (wConstrained L w V k cs * wConstrained L w V k cs) := by
    have hcongr : ∀ t3 ∈ (validWctGen L w V).filter (fun u => getPre u = cs),
        ((validWctGen L w V).filter fun t1 => ∀ i : Fin L, i.val < k → (t1 i).val < (t3 i).val).card *
        ((validWctGen L w V).filter fun t2 => ∀ i : Fin L, i.val < k → (t2 i).val < (t3 i).val).card =
        wConstrained L w V k cs * wConstrained L w V k cs := fun t3 ht3 => by rw [htermEq t3 ht3]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
  rw [hsumConst, ← mul_assoc]
  have hsplit3 : ∀ u : Fin L → Fin w, (∀ i : Fin k, u ⟨i.val, by omega⟩ = cs i) →
      (∑ i : Fin L, (u i).val) = (∑ i : Fin k, (cs i).val) + ∑ j : Fin (L - k), (u ⟨k + j.val, by omega⟩).val := by
    intro u hu
    let g : Nat → Nat := fun i => if h : i < L then (u ⟨i, h⟩).val else 0
    have hl : (∑ i : Fin L, (u i).val) = ∑ i ∈ Finset.range L, g i := by
      have h1 : (∑ i : Fin L, (u i).val) = ∑ i : Fin L, g i.val :=
        Finset.sum_congr rfl (fun i _ => by simp [g])
      rw [h1, Fin.sum_univ_eq_sum_range]
    have hp : (∑ i : Fin k, (cs i).val) = ∑ i ∈ Finset.range k, g i := by
      have h1 : (∑ i : Fin k, (cs i).val) = ∑ i : Fin k, g i.val :=
        Finset.sum_congr rfl (fun i _ => by simp [g, show i.val < L by omega, hu i])
      rw [h1, Fin.sum_univ_eq_sum_range]
    have hs : (∑ j : Fin (L - k), (u ⟨k + j.val, by omega⟩).val) =
        ∑ j ∈ Finset.range (L - k), g (k + j) := by
      have h1 : (∑ j : Fin (L - k), (u ⟨k + j.val, by omega⟩).val) = ∑ j : Fin (L - k), g (k + j.val) :=
        Finset.sum_congr rfl (fun j _ => by simp [g, show k + j.val < L by omega])
      rw [h1, Fin.sum_univ_eq_sum_range (fun j => g (k + j)) (L - k)]
    have hL : L = k + (L - k) := by omega
    rw [hl, hp, hs, ← Finset.sum_range_add, ← hL]
  by_cases hsum : ∑ i : Fin k, (cs i).val ≤ V
  · rw [if_pos hsum]
    congr 2
    rw [← card_fin_sum_eq w hw (L - k) (V - ∑ i : Fin k, (cs i).val)]
    apply Finset.card_bij (fun u _ => fun j : Fin (L - k) => u ⟨k + j.val, by omega⟩)
    · intro u hu
      simp only [validWctGen, Finset.mem_filter, Finset.mem_univ, true_and, getPre] at hu ⊢
      have hsp := hsplit3 u (fun i => congrFun hu.2 i)
      omega
    · intro u1 hu1 u2 hu2 heq
      simp only [validWctGen, Finset.mem_filter, Finset.mem_univ, true_and, getPre] at hu1 hu2
      funext i
      by_cases hlt : i.val < k
      · exact (congrFun hu1.2 ⟨i.val, hlt⟩).trans (congrFun hu2.2 ⟨i.val, hlt⟩).symm
      · have h := congrFun heq ⟨i.val - k, by omega⟩
        simpa [show k + (i.val - k) = i.val by omega] using h
    · intro suf hsuf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsuf
      let u : Fin L → Fin w := fun i => if h : i.val < k then cs ⟨i.val, h⟩ else suf ⟨i.val - k, by omega⟩
      have hpre : ∀ i : Fin k, u ⟨i.val, by omega⟩ = cs i := fun i => by simp [u, i.isLt]
      refine ⟨u, ?_, by funext j; simp [u, show ¬ (k + j.val < k) by omega]⟩
      simp only [validWctGen, Finset.mem_filter, Finset.mem_univ, true_and, getPre]
      refine ⟨?_, funext hpre⟩
      rw [hsplit3 u hpre]
      have hs : (∑ j : Fin (L - k), (u ⟨k + j.val, by omega⟩).val) = V - ∑ i : Fin k, (cs i).val := by
        have heq : (∑ j : Fin (L - k), (u ⟨k + j.val, by omega⟩).val) = ∑ j : Fin (L - k), (suf j).val :=
          Finset.sum_congr rfl (fun j _ => by simp [u, show ¬ (k + j.val < k) by omega])
        rw [heq]; exact hsuf
      omega
  · rw [if_neg hsum]
    have hempty : ((validWctGen L w V).filter (fun u => getPre u = cs)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu hpre
      have h3 := mem_validWctGen.mp hu
      have hsp := hsplit3 u (fun i => congrFun hpre i)
      omega
    rw [hempty, zero_mul, zero_mul]

/-! ### 4. Generic `sumEFast_spec` and `sumDistB_spec` -/

private theorem split_ext_sum {w kRem : Nat} (f : (Fin (kRem + 1) → Fin w) → Nat) :
    (∑ csExt : Fin (kRem + 1) → Fin w, f csExt) =
      ∑ c : Fin w, ∑ csTail : Fin kRem → Fin w, f (Fin.cons c csTail) := by
  rw [← Fintype.sum_prod_type']
  let eSplit : (Fin (kRem + 1) → Fin w) ≃ Fin w × (Fin kRem → Fin w) := {
    toFun := fun g => (g 0, fun j => g j.succ)
    invFun := fun p => Fin.cons p.1 p.2
    left_inv := fun g => by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
    right_inv := fun p => Prod.ext (by simp) (by funext j; simp)
  }
  exact Fintype.sum_equiv eSplit _ _ (fun csExt => by
    dsimp only [eSplit, Equiv.coe_fn_mk]
    congr 1; funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp)

theorem sumEFast_spec (L w V : Nat) (hw : 0 < w)
    (sufRow : List Nat) (remCoords : Nat)
    (hsufLen : sufRow.length = V + 1)
    (hsufSpec : ∀ s ≤ V, sufRow.getD s 0 = dpBounded w remCoords s) :
    ∀ (kBase kRem : Nat) (csBase : Fin kBase → Fin w) (dist : List Nat),
      kBase + kRem + remCoords = L →
      (∑ i : Fin kBase, (csBase i).val) ≤ V →
      dist.length = V + 1 →
      (∀ s ≤ V, dist.getD s 0 = prefixCount w kBase csBase s) →
      sumEFast w V sufRow sufRow.reverse remCoords
          kRem (V - ∑ i : Fin kBase, (csBase i).val) dist =
        ∑ csExt : Fin kRem → Fin w,
          let cs : Fin (kBase + kRem) → Fin w := fun i =>
            if h : i.val < kBase then csBase ⟨i.val, h⟩ else csExt ⟨i.val - kBase, by omega⟩
          if ∑ i : Fin (kBase + kRem), (cs i).val ≤ V then
            dpBounded w remCoords (V - ∑ i : Fin (kBase + kRem), (cs i).val) *
              wConstrained L w V (kBase + kRem) cs * wConstrained L w V (kBase + kRem) cs
          else 0 := by
  intro kBase kRem
  induction kRem generalizing kBase with
  | zero =>
    intro csBase dist htot hsum hlen hdist
    simp only [sumEFast, Nat.add_zero]
    rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin w)
        (fun b _ hb => absurd (funext fun i => Fin.elim0 i) hb)
        (fun h => absurd (Finset.mem_univ _) h)]
    have hcsFun : (fun i : Fin kBase => if h : i.val < kBase then csBase ⟨i.val, h⟩ else
        (⟨i.val - kBase, by omega⟩ : Fin 0).elim0) = csBase :=
      funext fun i => by simp [i.isLt]
    have hcsSum : (∑ x : Fin kBase, (if h : x.val < kBase then csBase ⟨x.val, h⟩ else
        (⟨x.val - kBase, by omega⟩ : Fin 0).elim0).val) = ∑ i : Fin kBase, (csBase i).val :=
      Finset.sum_congr rfl (fun x _ => by simp [x.isLt])
    rw [hcsSum, if_pos hsum, hcsFun]
    have hdot : dotList dist sufRow.reverse = wConstrained L w V kBase csBase := by
      rw [dotList_eq_sum _ _ (by rw [hlen, List.length_reverse, hsufLen]), hlen]
      unfold wConstrained
      apply Finset.sum_congr rfl
      intro a ha
      have haLe : a ≤ V := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [hdist a haLe, getD_reverse_eq _ a (by rw [hsufLen]; omega),
          hsufLen, show V + 1 - 1 - a = V - a by omega,
          hsufSpec (V - a) (by omega), show L - kBase = remCoords by omega]
    rw [hdot, hsufSpec _ (by omega)]
  | succ kRem ih =>
    intro csBase dist htot hsum hlen hdist
    set remSum := V - ∑ i : Fin kBase, (csBase i).val
    unfold sumEFast
    by_cases hgt : remSum > (w - 1) * (kRem + 1 + remCoords)
    · simp only [hgt, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero; intro csExt _
      set cs : Fin (kBase + (kRem + 1)) → Fin w := fun i =>
        if h : i.val < kBase then csBase ⟨i.val, h⟩ else csExt ⟨i.val - kBase, by omega⟩
      change (if ∑ i : Fin (kBase + (kRem + 1)), (cs i).val ≤ V then
        dpBounded w remCoords (V - ∑ i : Fin (kBase + (kRem + 1)), (cs i).val) *
          wConstrained L w V (kBase + (kRem + 1)) cs * wConstrained L w V (kBase + (kRem + 1)) cs else 0) = 0
      by_cases hle : ∑ i : Fin (kBase + (kRem + 1)), (cs i).val ≤ V
      · rw [if_pos hle]
        have hcsSum : (∑ i : Fin (kBase + (kRem + 1)), (cs i).val) =
            (∑ i : Fin kBase, (csBase i).val) + ∑ j : Fin (kRem + 1), (csExt j).val := by
          let g : Nat → Nat := fun i => if h : i < kBase + (kRem + 1) then (cs ⟨i, h⟩).val else 0
          have h1 : (∑ i : Fin (kBase + (kRem + 1)), (cs i).val) = ∑ i ∈ Finset.range (kBase + (kRem + 1)), g i := by
            rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl (fun i _ => by simp [g])
          have h2 : (∑ i : Fin kBase, (csBase i).val) = ∑ i ∈ Finset.range kBase, g i := by
            rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl (fun i _ => by simp [g, cs, i.isLt, show i.val < kBase + (kRem + 1) by omega])
          have h3 : (∑ j : Fin (kRem + 1), (csExt j).val) = ∑ j ∈ Finset.range (kRem + 1), g (kBase + j) := by
            rw [← Fin.sum_univ_eq_sum_range (fun j => g (kBase + j))]
            exact Finset.sum_congr rfl (fun j _ => by simp [g, cs, show ¬ (kBase + j.val < kBase) by omega, show kBase + j.val < kBase + (kRem + 1) by omega])
          rw [h1, h2, h3, ← Finset.sum_range_add]
        have hextLe : ∑ j : Fin (kRem + 1), (csExt j).val ≤ (w - 1) * (kRem + 1) := by
          calc ∑ j : Fin (kRem + 1), (csExt j).val
              ≤ ∑ _ : Fin (kRem + 1), (w - 1) := Finset.sum_le_sum (fun j _ => by have := (csExt j).isLt; omega)
            _ = (w - 1) * (kRem + 1) := by simp [Nat.mul_comm]
        have hmul : (w - 1) * (kRem + 1 + remCoords) = (w - 1) * (kRem + 1) + (w - 1) * remCoords := by ring
        rw [dpBounded_eq_zero_of_gt w remCoords _ (by omega)]; simp
      · rw [if_neg hle]
    · simp only [hgt, ↓reduceIte, sumRangeFrom_eq_sum]
      rw [split_ext_sum]
      let fc : Fin w → Nat := fun c =>
        ∑ csTail : Fin kRem → Fin w,
          let cs : Fin (kBase + (kRem + 1)) → Fin w := fun i =>
            if h : i.val < kBase then csBase ⟨i.val, h⟩
            else (Fin.cons c csTail : Fin (kRem + 1) → Fin w) ⟨i.val - kBase, by omega⟩
          if ∑ i : Fin (kBase + (kRem + 1)), (cs i).val ≤ V then
            dpBounded w remCoords (V - ∑ i : Fin (kBase + (kRem + 1)), (cs i).val) *
              wConstrained L w V (kBase + (kRem + 1)) cs * wConstrained L w V (kBase + (kRem + 1)) cs
          else 0
      change _ = ∑ c : Fin w, fc c
      have hfinw : (∑ c : Fin w, fc c) = ∑ c ∈ Finset.range w, if hc : c < w then fc ⟨c, hc⟩ else 0 := by
        have h1 : (∑ c : Fin w, fc c) = ∑ c : Fin w, if hc : c.val < w then fc ⟨c.val, hc⟩ else 0 :=
          Finset.sum_congr rfl (fun c _ => by simp)
        rw [h1, Fin.sum_univ_eq_sum_range (fun c => if hc : c < w then fc ⟨c, hc⟩ else 0) w]
      rw [hfinw]
      conv_rhs => rw [show Finset.range w = Finset.range ((w - 1) + 1) by congr 1; omega]
      rw [Finset.sum_range_succ']
      have hc0 : fc ⟨0, hw⟩ = 0 := by
        dsimp only [fc]
        apply Finset.sum_eq_zero; intro csTail _
        split_ifs
        · have hw0 : wConstrained L w V (kBase + (kRem + 1)) (fun i =>
              if h : i.val < kBase then csBase ⟨i.val, h⟩
              else (Fin.cons (⟨0, hw⟩ : Fin w) csTail : Fin (kRem + 1) → Fin w) ⟨i.val - kBase, by omega⟩) = 0 := by
            unfold wConstrained
            apply Finset.sum_eq_zero; intro a _
            rw [prefixCount_zero_of_exists_zero w _ _ a ⟨⟨kBase, by omega⟩, by simp⟩]; simp
          rw [hw0]; simp
        · rfl
      simp only [hw, ↓reduceDIte, hc0, Nat.add_zero]
      have hhiLe : min (w - 1) remSum ≤ w - 1 := Nat.min_le_left (w - 1) remSum
      conv_rhs => rw [show w - 1 = min (w - 1) remSum + (w - 1 - min (w - 1) remSum) by omega, Finset.sum_range_add]
      have htail0 : (∑ j ∈ Finset.range (w - 1 - min (w - 1) remSum),
          if hc : min (w - 1) remSum + j + 1 < w then fc ⟨min (w - 1) remSum + j + 1, hc⟩ else 0) = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        have hjLt : j < w - 1 - min (w - 1) remSum := Finset.mem_range.mp hj
        split_ifs with hc
        · dsimp only [fc]
          apply Finset.sum_eq_zero; intro csTail _
          let cs : Fin (kBase + (kRem + 1)) → Fin w := fun i =>
            if h : i.val < kBase then csBase ⟨i.val, h⟩
            else (Fin.cons (⟨min (w - 1) remSum + j + 1, by omega⟩ : Fin w) csTail : Fin (kRem + 1) → Fin w) ⟨i.val - kBase, by omega⟩
          have hgtSum : ¬ (∑ i : Fin (kBase + (kRem + 1)), (cs i).val ≤ V) := by
            have hge : (∑ i : Fin kBase, (csBase i).val) + (min (w - 1) remSum + j + 1) ≤
                ∑ i : Fin (kBase + (kRem + 1)), (cs i).val := by
              let S : Finset (Fin (kBase + (kRem + 1))) := Finset.univ.filter (fun i => i.val ≤ kBase)
              have hle1 : ∑ i ∈ S, (cs i).val ≤ ∑ i : Fin (kBase + (kRem + 1)), (cs i).val :=
                Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
              have hS : ∑ i ∈ S, (cs i).val = (∑ i : Fin kBase, (csBase i).val) + (min (w - 1) remSum + j + 1) := by
                have hSk : S = insert ⟨kBase, by omega⟩ (Finset.univ.image (fun i : Fin kBase => ⟨i.val, by omega⟩)) := by
                  ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                    Finset.mem_image, Fin.ext_iff]
                  constructor
                  · intro hi; by_cases heq : i.val = kBase
                    · exact Or.inl heq
                    · exact Or.inr ⟨⟨i.val, by omega⟩, rfl⟩
                  · rintro (heq | ⟨a, ha⟩)
                    · omega
                    · have := a.isLt; omega
                rw [hSk, Finset.sum_insert (by simp only [Finset.mem_image, Fin.ext_iff]; rintro ⟨a, ha⟩; have := a.isLt; omega)]
                rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by injection h))]
                have h1 : (cs ⟨kBase, by omega⟩).val = min (w - 1) remSum + j + 1 := by simp [cs]
                have h2 : (∑ i : Fin kBase, (cs ⟨i.val, by omega⟩).val) = ∑ i : Fin kBase, (csBase i).val :=
                  Finset.sum_congr rfl (fun i _ => by simp [cs, i.isLt])
                rw [h1, h2, Nat.add_comm]
              omega
            omega
          exact if_neg hgtSum
        · rfl
      rw [htail0, Nat.add_zero]
      apply Finset.sum_congr rfl
      intro i hi
      have hiLt : i < min (w - 1) remSum := Finset.mem_range.mp hi
      have hcw : i + 1 < w := by omega
      have hcomm : 1 + i = i + 1 := by omega
      rw [dif_pos (by omega), hcomm]
      dsimp only [fc]
      let csBase' : Fin (kBase + 1) → Fin w := Fin.snoc csBase ⟨i + 1, hcw⟩
      have hsumBase' : ∑ x : Fin (kBase + 1), (csBase' x).val = (∑ x : Fin kBase, (csBase x).val) + (i + 1) := by
        rw [Fin.sum_univ_castSucc]; simp [csBase']
      have hconv := convWin_spec (i + 1) V (by omega) dist (prefixCount w kBase csBase) hdist
        (fun s hs => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl)
      have hdist' : ∀ s ≤ V, (convWin (i + 1) V dist).getD s 0 = prefixCount w (kBase + 1) csBase' s := by
        intro s hs
        rw [hconv.2 s hs]
        have hfun : (fun x : Fin kBase => csBase' x.castSucc) = csBase :=
          funext fun x => by simp [csBase']
        simp only [prefixCount, hfun]
        simp [csBase']
      have hremEq : remSum - (i + 1) = V - ∑ x : Fin (kBase + 1), (csBase' x).val := by
        rw [hsumBase']; omega
      rw [hremEq, ih (kBase + 1) csBase' (convWin (i + 1) V dist) (by omega) (by omega) hconv.1 hdist']
      apply Finset.sum_congr rfl
      intro csTail _
      have hcast : kBase + 1 + kRem = kBase + (kRem + 1) := by omega
      let cs1 : Fin (kBase + 1 + kRem) → Fin w := fun x =>
        if h : x.val < kBase + 1 then csBase' ⟨x.val, h⟩ else csTail ⟨x.val - (kBase + 1), by omega⟩
      let cs2 : Fin (kBase + (kRem + 1)) → Fin w := fun x =>
        if h : x.val < kBase then csBase ⟨x.val, h⟩
        else (Fin.cons (⟨i + 1, hcw⟩ : Fin w) csTail : Fin (kRem + 1) → Fin w) ⟨x.val - kBase, by omega⟩
      have hcsAgree : ∀ (x : Fin (kBase + 1 + kRem)), cs1 x = cs2 ⟨x.val, by omega⟩ := by
        intro x
        dsimp only [cs1, cs2]
        by_cases h1 : x.val < kBase
        · have h2 : x.val < kBase + 1 := by omega
          simp only [h1, h2, ↓reduceDIte, csBase']
          change (Fin.snoc csBase (⟨i + 1, hcw⟩ : Fin w) : Fin (kBase + 1) → Fin w) (Fin.castSucc (⟨x.val, h1⟩ : Fin kBase)) = csBase ⟨x.val, h1⟩
          rw [Fin.snoc_castSucc]
        · by_cases h2 : x.val = kBase
          · have hlt : x.val < kBase + 1 := by omega
            simp only [h1, hlt, ↓reduceDIte, csBase']
            have hlast : (⟨x.val, hlt⟩ : Fin (kBase + 1)) = Fin.last kBase := Fin.ext h2
            have hzero : (⟨x.val - kBase, by omega⟩ : Fin (kRem + 1)) = 0 := Fin.ext (by simp; omega)
            rw [hlast, Fin.snoc_last, hzero, Fin.cons_zero]
          · have hlt : ¬ (x.val < kBase + 1) := by omega
            simp only [h1, hlt, ↓reduceDIte]
            have hsucc : (⟨x.val - kBase, by omega⟩ : Fin (kRem + 1)) = Fin.succ ⟨x.val - (kBase + 1), by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hsucc, Fin.cons_succ]
      have hsumEq : (∑ x : Fin (kBase + 1 + kRem), (cs1 x).val) = ∑ x : Fin (kBase + (kRem + 1)), (cs2 x).val := by
        refine Finset.sum_bij (fun x _ => ⟨x.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by injection h))
          (fun y _ => ⟨⟨y.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun x _ => congrArg Fin.val (hcsAgree x))
      have hwEq : wConstrained L w V (kBase + 1 + kRem) cs1 = wConstrained L w V (kBase + (kRem + 1)) cs2 :=
        wConstrained_cast hcast cs1 cs2 hcsAgree
      change (if ∑ x : Fin (kBase + 1 + kRem), (cs1 x).val ≤ V then
        dpBounded w remCoords (V - ∑ x : Fin (kBase + 1 + kRem), (cs1 x).val) *
          wConstrained L w V (kBase + 1 + kRem) cs1 * wConstrained L w V (kBase + 1 + kRem) cs1 else 0) =
        (if ∑ x : Fin (kBase + (kRem + 1)), (cs2 x).val ≤ V then
        dpBounded w remCoords (V - ∑ x : Fin (kBase + (kRem + 1)), (cs2 x).val) *
          wConstrained L w V (kBase + (kRem + 1)) cs2 * wConstrained L w V (kBase + (kRem + 1)) cs2 else 0)
      rw [hsumEq, hwEq]

theorem sumDistB_spec (w V B : Nat) (hw : 0 < w) (hB : 0 < B)
    (K : Nat) (baseFn : Nat → Nat → List Nat → Nat)
    (termFn : (Fin K → Fin w) → Nat)
    (htermZero : ∀ cs : Fin K → Fin w, (∃ i : Fin K, (cs i).val = 0) → termFn cs = 0)
    (htermGt : ∀ cs : Fin K → Fin w, ¬ (∑ i : Fin K, (cs i).val ≤ V) → termFn cs = 0)
    (hbase : ∀ (cs : Fin K → Fin w) (distB : List Nat),
      (∀ i : Fin K, 1 ≤ (cs i).val) →
      (∑ i : Fin K, (cs i).val) ≤ V →
      distB.length = B →
      (∀ s < B, distB.getD s 0 = prefixCount w K cs s) →
      baseFn (V - ∑ i : Fin K, (cs i).val) (∏ i : Fin K, (cs i).val) distB = termFn cs) :
    ∀ (kBase kRem : Nat) (csBase : Fin kBase → Fin w) (distB : List Nat)
      (_htot : kBase + kRem = K),
      (∀ i : Fin kBase, 1 ≤ (csBase i).val) →
      (∑ i : Fin kBase, (csBase i).val) ≤ V →
      distB.length = B →
      (∀ s < B, distB.getD s 0 = prefixCount w kBase csBase s) →
      sumDistB w B baseFn kRem (V - ∑ i : Fin kBase, (csBase i).val) (∏ i : Fin kBase, (csBase i).val) distB =
        ∑ csExt : Fin kRem → Fin w,
          termFn fun i =>
            if h : i.val < kBase then csBase ⟨i.val, h⟩ else csExt ⟨i.val - kBase, by have := i.isLt; omega⟩ := by
  intro kBase kRem
  induction kRem generalizing kBase with
  | zero =>
    intro csBase distB htot hpos hsum hlen hdist
    have hkEq : kBase = K := by omega
    subst hkEq
    simp only [sumDistB]
    rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin w)
        (fun b _ hb => absurd (funext fun i => Fin.elim0 i) hb)
        (fun h => absurd (Finset.mem_univ _) h)]
    have hcsFun : (fun i : Fin kBase => if h : i.val < kBase then csBase ⟨i.val, h⟩ else
        (⟨i.val - kBase, by omega⟩ : Fin 0).elim0) = csBase :=
      funext fun i => by simp [i.isLt]
    rw [hcsFun]
    exact hbase csBase distB hpos hsum hlen hdist
  | succ kRem ih =>
    intro csBase distB htot hpos hsum hlen hdist
    set remSum := V - ∑ i : Fin kBase, (csBase i).val
    unfold sumDistB
    rw [sumRangeFrom_eq_sum, split_ext_sum]
    let fc : Fin w → Nat := fun c =>
      ∑ csTail : Fin kRem → Fin w,
        termFn fun i =>
          if h : i.val < kBase then csBase ⟨i.val, h⟩
          else (Fin.cons c csTail : Fin (kRem + 1) → Fin w) ⟨i.val - kBase, by omega⟩
    change _ = ∑ c : Fin w, fc c
    have hfinw : (∑ c : Fin w, fc c) = ∑ c ∈ Finset.range w, if hc : c < w then fc ⟨c, hc⟩ else 0 := by
      have h1 : (∑ c : Fin w, fc c) = ∑ c : Fin w, if hc : c.val < w then fc ⟨c.val, hc⟩ else 0 :=
        Finset.sum_congr rfl (fun c _ => by simp)
      rw [h1, Fin.sum_univ_eq_sum_range (fun c => if hc : c < w then fc ⟨c, hc⟩ else 0) w]
    rw [hfinw]
    conv_rhs => rw [show Finset.range w = Finset.range ((w - 1) + 1) by congr 1; omega]
    rw [Finset.sum_range_succ']
    have hc0 : fc ⟨0, hw⟩ = 0 := by
      dsimp only [fc]
      apply Finset.sum_eq_zero; intro csTail _
      exact htermZero _ ⟨⟨kBase, by omega⟩, by simp⟩
    simp only [hw, ↓reduceDIte, hc0, Nat.add_zero]
    have hhiLe : min (w - 1) remSum ≤ w - 1 := Nat.min_le_left (w - 1) remSum
    conv_rhs => rw [show w - 1 = min (w - 1) remSum + (w - 1 - min (w - 1) remSum) by omega, Finset.sum_range_add]
    have htail0 : (∑ j ∈ Finset.range (w - 1 - min (w - 1) remSum),
        if hc : min (w - 1) remSum + j + 1 < w then fc ⟨min (w - 1) remSum + j + 1, hc⟩ else 0) = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      have hjLt : j < w - 1 - min (w - 1) remSum := Finset.mem_range.mp hj
      split_ifs with hc
      · dsimp only [fc]
        apply Finset.sum_eq_zero; intro csTail _
        let cs : Fin K → Fin w := fun i =>
          if h : i.val < kBase then csBase ⟨i.val, h⟩
          else (Fin.cons (⟨min (w - 1) remSum + j + 1, by omega⟩ : Fin w) csTail : Fin (kRem + 1) → Fin w) ⟨i.val - kBase, by omega⟩
        apply htermGt cs
        have hge : (∑ i : Fin kBase, (csBase i).val) + (min (w - 1) remSum + j + 1) ≤ ∑ i : Fin K, (cs i).val := by
          let S : Finset (Fin K) := Finset.univ.filter (fun i => i.val ≤ kBase)
          have hle1 : ∑ i ∈ S, (cs i).val ≤ ∑ i : Fin K, (cs i).val :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          have hS : ∑ i ∈ S, (cs i).val = (∑ i : Fin kBase, (csBase i).val) + (min (w - 1) remSum + j + 1) := by
            have hSk : S = insert ⟨kBase, by omega⟩ (Finset.univ.image (fun i : Fin kBase => ⟨i.val, by omega⟩)) := by
              ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_image, Fin.ext_iff]
              constructor
              · intro hi; by_cases heq : i.val = kBase
                · exact Or.inl heq
                · exact Or.inr ⟨⟨i.val, by omega⟩, rfl⟩
              · rintro (heq | ⟨a, ha⟩)
                · omega
                · have := a.isLt; omega
            rw [hSk, Finset.sum_insert (by simp only [Finset.mem_image, Fin.ext_iff]; rintro ⟨a, ha⟩; have := a.isLt; omega)]
            rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by injection h))]
            have h1 : (cs ⟨kBase, by omega⟩).val = min (w - 1) remSum + j + 1 := by simp [cs]
            have h2 : (∑ i : Fin kBase, (cs ⟨i.val, by omega⟩).val) = ∑ i : Fin kBase, (csBase i).val :=
              Finset.sum_congr rfl (fun i _ => by simp [cs, i.isLt])
            rw [h1, h2, Nat.add_comm]
          omega
        omega
      · rfl
    rw [htail0, Nat.add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have hiLt : i < min (w - 1) remSum := Finset.mem_range.mp hi
    have hcw : i + 1 < w := by omega
    have hcomm : 1 + i = i + 1 := by omega
    rw [dif_pos (by omega), hcomm]
    dsimp only [fc]
    let csBase' : Fin (kBase + 1) → Fin w := Fin.snoc csBase ⟨i + 1, hcw⟩
    have hpos' : ∀ x : Fin (kBase + 1), 1 ≤ (csBase' x).val := by
      intro x; refine Fin.lastCases ?_ (fun j => ?_) x
      · simp [csBase']
      · simpa [csBase'] using hpos j
    have hsumBase' : ∑ x : Fin (kBase + 1), (csBase' x).val = (∑ x : Fin kBase, (csBase x).val) + (i + 1) := by
      rw [Fin.sum_univ_castSucc]; simp [csBase']
    have hprodBase' : ∏ x : Fin (kBase + 1), (csBase' x).val = (∏ x : Fin kBase, (csBase x).val) * (i + 1) := by
      rw [Fin.prod_univ_castSucc]; simp [csBase']
    have hconv := convWin_spec (i + 1) (B - 1) (by omega) distB (prefixCount w kBase csBase)
      (fun s hs => hdist s (by omega))
      (fun s hs => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl)
    have hdist' : ∀ s < B, (convWin (i + 1) (B - 1) distB).getD s 0 = prefixCount w (kBase + 1) csBase' s := by
      intro s hs
      rw [hconv.2 s (by omega)]
      have hfun : (fun x : Fin kBase => csBase' x.castSucc) = csBase :=
        funext fun x => by simp [csBase']
      simp only [prefixCount, hfun]
      simp [csBase']
    have hremEq : remSum - (i + 1) = V - ∑ x : Fin (kBase + 1), (csBase' x).val := by
      rw [hsumBase']; omega
    rw [hremEq, ← hprodBase', ih (kBase + 1) csBase' (convWin (i + 1) (B - 1) distB)
        (by omega) hpos' (by omega) (by omega) hdist']
    apply Finset.sum_congr rfl
    intro csTail _
    congr 1
    funext x
    by_cases h1 : x.val < kBase
    · have h2 : x.val < kBase + 1 := by omega
      simp only [h1, h2, ↓reduceDIte, csBase']
      change (Fin.snoc csBase (⟨i + 1, hcw⟩ : Fin w) : Fin (kBase + 1) → Fin w) (Fin.castSucc (⟨x.val, h1⟩ : Fin kBase)) = csBase ⟨x.val, h1⟩
      rw [Fin.snoc_castSucc]
    · by_cases h2 : x.val = kBase
      · have hlt : x.val < kBase + 1 := by omega
        simp only [h1, hlt, ↓reduceDIte, csBase']
        have hlast : (⟨x.val, hlt⟩ : Fin (kBase + 1)) = Fin.last kBase := Fin.ext h2
        have hzero : (⟨x.val - kBase, by omega⟩ : Fin (kRem + 1)) = 0 := Fin.ext (by simp; omega)
        rw [hlast, Fin.snoc_last, hzero, Fin.cons_zero]
      · have hlt : ¬ (x.val < kBase + 1) := by omega
        simp only [h1, hlt, ↓reduceDIte]
        have hsucc : (⟨x.val - kBase, by omega⟩ : Fin (kRem + 1)) = Fin.succ ⟨x.val - (kBase + 1), by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hsucc, Fin.cons_succ]

/-! ### 5. Box Product / Symmetry Identities and Closed-Form `wConstrained` Proofs -/

private theorem card_box_eq_prod (w k : Nat) (cs : Fin k → Fin w) :
    (Finset.univ.filter fun u : Fin k → Fin w => ∀ i : Fin k, (u i).val < (cs i).val).card =
      ∏ i : Fin k, (cs i).val := by
  rw [← Fintype.card_subtype]
  let e : {u : Fin k → Fin w // ∀ i : Fin k, (u i).val < (cs i).val} ≃
      ((i : Fin k) → Fin (cs i).val) := {
    toFun := fun ⟨u, hu⟩ i => ⟨(u i).val, hu i⟩
    invFun := fun f => ⟨fun i => ⟨(f i).val, lt_trans (f i).isLt (cs i).isLt⟩, fun i => (f i).isLt⟩
    left_inv := fun ⟨u, _⟩ => by apply Subtype.ext; funext i; apply Fin.ext; rfl
    right_inv := fun f => by funext i; apply Fin.ext; rfl
  }
  rw [Fintype.card_congr e, Fintype.card_pi]
  simp

private theorem sum_prefixCount_eq_prod (w V k : Nat) (cs : Fin k → Fin w)
    (hsum : ∑ i : Fin k, (cs i).val ≤ V) :
    (∑ a ∈ Finset.range (V + 1), prefixCount w k cs a) = ∏ i : Fin k, (cs i).val := by
  let S : Finset (Fin k → Fin w) :=
    Finset.univ.filter fun u : Fin k → Fin w => ∀ i : Fin k, (u i).val < (cs i).val
  have hmaps : ∀ u ∈ S, (∑ i : Fin k, (u i).val) ∈ Finset.range (V + 1) := by
    intro u hu
    have hlt := (Finset.mem_filter.mp hu).2
    have hle : ∑ i : Fin k, (u i).val ≤ ∑ i : Fin k, (cs i).val :=
      Finset.sum_le_sum (fun i _ => le_of_lt (hlt i))
    exact Finset.mem_range.mpr (by omega)
  rw [← card_box_eq_prod w k cs, Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl; intro a _
  rw [← card_prefix_eq w k cs a]
  congr 1; ext u; simp [S]

private theorem two_mul_sum_a_prefixCount (w V k : Nat) (cs : Fin k → Fin w)
    (hpos : ∀ i : Fin k, 1 ≤ (cs i).val) (hsum : ∑ i : Fin k, (cs i).val ≤ V) :
    2 * (∑ a ∈ Finset.range (V + 1), a * prefixCount w k cs a) =
      (∏ i : Fin k, (cs i).val) * ((∑ i : Fin k, (cs i).val) - k) := by
  let S : Finset (Fin k → Fin w) :=
    Finset.univ.filter fun u : Fin k → Fin w => ∀ i : Fin k, (u i).val < (cs i).val
  have hmaps : ∀ u ∈ S, (∑ i : Fin k, (u i).val) ∈ Finset.range (V + 1) := by
    intro u hu
    have hlt := (Finset.mem_filter.mp hu).2
    have hle : ∑ i : Fin k, (u i).val ≤ ∑ i : Fin k, (cs i).val :=
      Finset.sum_le_sum (fun i _ => le_of_lt (hlt i))
    exact Finset.mem_range.mpr (by omega)
  have hfib : (∑ a ∈ Finset.range (V + 1), a * prefixCount w k cs a) =
      ∑ u ∈ S, ∑ i : Fin k, (u i).val := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl; intro a _
    have hconst : (∑ u ∈ S.filter (fun u => ∑ i : Fin k, (u i).val = a), ∑ i : Fin k, (u i).val) =
        ∑ _ ∈ S.filter (fun u => ∑ i : Fin k, (u i).val = a), a :=
      Finset.sum_congr rfl (fun u hu => (Finset.mem_filter.mp hu).2)
    rw [hconst, Finset.sum_const, smul_eq_mul, Nat.mul_comm, ← card_prefix_eq w k cs a]
    congr 2; ext u; simp [S]
  rw [hfib]
  let flip : (Fin k → Fin w) → (Fin k → Fin w) := fun u i =>
    ⟨(cs i).val - 1 - (u i).val, by have := (cs i).isLt; omega⟩
  have hflip_mem : ∀ u ∈ S, flip u ∈ S := by
    intro u hu
    have hlt := (Finset.mem_filter.mp hu).2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, flip]
    intro i; have := hpos i; have := hlt i; omega
  have hflip_inv : ∀ u ∈ S, flip (flip u) = u := by
    intro u hu
    have hlt := (Finset.mem_filter.mp hu).2
    funext i; apply Fin.ext; dsimp only [flip]
    have := hpos i; have := hlt i; omega
  have hflip_sum : ∑ u ∈ S, ∑ i : Fin k, (flip u i).val = ∑ u ∈ S, ∑ i : Fin k, (u i).val := by
    refine Finset.sum_bij (fun u _ => flip u) hflip_mem
      (fun u1 hu1 u2 hu2 h => by rw [← hflip_inv u1 hu1, ← hflip_inv u2 hu2, h])
      (fun u hu => ⟨flip u, hflip_mem u hu, hflip_inv u hu⟩) (fun _ _ => rfl)
  have hpair : ∀ u ∈ S,
      (∑ i : Fin k, (u i).val) + (∑ i : Fin k, (flip u i).val) = (∑ i : Fin k, (cs i).val) - k := by
    intro u hu
    have hlt := (Finset.mem_filter.mp hu).2
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ i : Fin k, (u i).val + (flip u i).val = (cs i).val - 1 := by
      intro i; dsimp only [flip]; have := hpos i; have := hlt i; omega
    have hsum1 : (∑ i : Fin k, ((cs i).val - 1)) + k = ∑ i : Fin k, (cs i).val := by
      have hadd : (∑ i : Fin k, ((cs i).val - 1)) + ∑ _ : Fin k, (1 : Nat) = ∑ i : Fin k, (cs i).val := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by have := hpos i; omega)
      simpa using hadd
    rw [Finset.sum_congr rfl (fun i _ => hpt i)]
    omega
  calc 2 * (∑ u ∈ S, ∑ i : Fin k, (u i).val)
      = (∑ u ∈ S, ∑ i : Fin k, (u i).val) + (∑ u ∈ S, ∑ i : Fin k, (flip u i).val) := by
          rw [hflip_sum]; omega
    _ = ∑ u ∈ S, ((∑ i : Fin k, (u i).val) + (∑ i : Fin k, (flip u i).val)) :=
          (Finset.sum_add_distrib).symm
    _ = ∑ _ ∈ S, ((∑ i : Fin k, (cs i).val) - k) := Finset.sum_congr rfl hpair
    _ = S.card * ((∑ i : Fin k, (cs i).val) - k) := by rw [Finset.sum_const, smul_eq_mul]
    _ = (∏ i : Fin k, (cs i).val) * ((∑ i : Fin k, (cs i).val) - k) := by rw [card_box_eq_prod]

private theorem dpBounded_one (w s : Nat) :
    dpBounded w 1 s = if s < w then 1 else 0 := by
  simp only [dpBounded, convSpec]
  by_cases h : s < w
  · rw [if_pos h, Finset.sum_eq_single s]
    · simp
    · intro d _ hne
      by_cases hle : d ≤ s
      · simp [hle, show s - d ≠ 0 by omega]
      · simp [hle]
    · intro hmem; exact absurd (Finset.mem_range.mpr h) hmem
  · rw [if_neg h]
    apply Finset.sum_eq_zero; intro d hd
    have hdw := Finset.mem_range.mp hd
    simp [show d ≤ s by omega, show s - d ≠ 0 by omega]

private theorem dpBounded_two_24 (s : Nat) (hs : s ≤ WCT_VC_B) :
    dpBounded WCT_WC_B 2 s = if s < 24 then s + 1 else 47 - s := by
  rw [← wctCntBFast_spec 2 s hs]
  simp only [WCT_VC_B] at hs
  interval_cases s <;> rfl

/-- Closed-form `wConstrained (L - 1) (Fin.snoc csPrev cLast)` when `V = (w - 1) + B`. -/
private theorem wConstrained_last (L w V B : Nat) (hL : 2 ≤ L) (hw : 0 < w)
    (hB : V = (w - 1) + B)
    (csPrev : Fin (L - 2) → Fin w) (cLast : Fin w)
    (hsum : (∑ i : Fin (L - 2), (csPrev i).val) + cLast.val ≤ V) :
    wConstrained L w V (L - 1) (Fin.snoc csPrev cLast ∘ Fin.cast (by omega)) =
      (∏ i : Fin (L - 2), (csPrev i).val) * cLast.val -
        ∑ u ∈ Finset.range B, prefixCount w (L - 2) csPrev u * min cLast.val (B - u) := by
  let cs : Fin (L - 2 + 1) → Fin w := Fin.snoc csPrev cLast
  have hcast : wConstrained L w V (L - 1) (cs ∘ Fin.cast (by omega)) =
      wConstrained L w V (L - 2 + 1) cs :=
    wConstrained_cast (by omega) _ cs (fun x => rfl)
  rw [hcast]
  unfold wConstrained
  have hsumCs : ∑ i : Fin (L - 2 + 1), (cs i).val ≤ V := by
    rw [Fin.sum_univ_castSucc]; simp [cs]; exact hsum
  have hprodCs : ∏ i : Fin (L - 2 + 1), (cs i).val = (∏ i : Fin (L - 2), (csPrev i).val) * cLast.val := by
    rw [Fin.prod_univ_castSucc]; simp [cs]
  have hsplit :
      (∑ a ∈ Finset.range (V + 1), prefixCount w (L - 2 + 1) cs a * dpBounded w (L - (L - 2 + 1)) (V - a)) +
        (∑ a ∈ Finset.range B, prefixCount w (L - 2 + 1) cs a) =
      ∑ a ∈ Finset.range (V + 1), prefixCount w (L - 2 + 1) cs a := by
    have hBsub : (∑ a ∈ Finset.range B, prefixCount w (L - 2 + 1) cs a) =
        ∑ a ∈ Finset.range (V + 1), if a < B then prefixCount w (L - 2 + 1) cs a else 0 := by
      rw [show V + 1 = B + (V + 1 - B) by omega, Finset.sum_range_add]
      have hhi : (∑ j ∈ Finset.range (V + 1 - B), if B + j < B then prefixCount w (L - 2 + 1) cs (B + j) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp
      rw [hhi]; simp only [Nat.add_zero]
      apply Finset.sum_congr rfl; intro a ha; simp [Finset.mem_range.mp ha]
    rw [hBsub, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a ha
    have haLe : a ≤ V := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [show L - (L - 2 + 1) = 1 by omega, dpBounded_one]
    by_cases hlt : a < B
    · simp [hlt, show ¬ (V - a < w) by omega]
    · simp [hlt, show V - a < w by omega]
  have hpreConv : ∀ a, prefixCount w (L - 2 + 1) cs a = convSpec cLast.val (prefixCount w (L - 2) csPrev) a := by
    intro a
    have hfun : (fun i : Fin (L - 2) => cs i.castSucc) = csPrev := funext fun i => by simp [cs]
    simp only [prefixCount, hfun]
    simp [cs]
  have hdot : (∑ a ∈ Finset.range B, prefixCount w (L - 2 + 1) cs a) =
      ∑ u ∈ Finset.range B, prefixCount w (L - 2) csPrev u * min cLast.val (B - u) := by
    simp_rw [hpreConv]
    exact sum_convSpec_eq_dotMin cLast.val B (prefixCount w (L - 2) csPrev)
  rw [sum_prefixCount_eq_prod w V (L - 2 + 1) cs hsumCs, hprodCs, hdot] at hsplit
  omega

/-- Closed-form `wConstrained` for Shape B `k = 3` (`L = 5, w = 24, V = 35, B = 12`). -/
private theorem wConstrained_three_B (cs : Fin 3 → Fin 24)
    (hpos : ∀ i : Fin 3, 1 ≤ (cs i).val) (hsum : ∑ i : Fin 3, (cs i).val ≤ WCT_VC_B) :
    wConstrained 5 WCT_WC_B WCT_VC_B 3 cs =
      ((∏ i : Fin 3, (cs i).val) * (40 + (WCT_VC_B - ∑ i : Fin 3, (cs i).val)) -
        2 * (∑ a ∈ Finset.range 12, 2 * (12 - a) * prefixCount WCT_WC_B 3 cs a)) / 2 := by
  unfold wConstrained
  have hrel : ∀ a ∈ Finset.range (WCT_VC_B + 1),
      prefixCount WCT_WC_B 3 cs a * dpBounded WCT_WC_B (5 - 3) (WCT_VC_B - a) +
        (if a < 12 then 2 * (12 - a) * prefixCount WCT_WC_B 3 cs a else 0) +
        a * prefixCount WCT_WC_B 3 cs a = 36 * prefixCount WCT_WC_B 3 cs a := by
    intro a ha
    have haLe : a ≤ WCT_VC_B := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hdp := dpBounded_two_24 (WCT_VC_B - a) (by omega)
    change prefixCount WCT_WC_B 3 cs a * dpBounded WCT_WC_B 2 (WCT_VC_B - a) +
      (if a < 12 then 2 * (12 - a) * prefixCount WCT_WC_B 3 cs a else 0) +
      a * prefixCount WCT_WC_B 3 cs a = 36 * prefixCount WCT_WC_B 3 cs a
    rw [hdp]
    simp only [WCT_VC_B] at haLe ⊢
    by_cases hlt : a < 12
    · have hge : ¬ (35 - a < 24) := by omega
      simp only [hlt, hge, ↓reduceIte]
      have hcoe : (47 - (35 - a)) + 2 * (12 - a) + a = 36 := by omega
      calc prefixCount WCT_WC_B 3 cs a * (47 - (35 - a)) + 2 * (12 - a) * prefixCount WCT_WC_B 3 cs a + a * prefixCount WCT_WC_B 3 cs a
          = ((47 - (35 - a)) + 2 * (12 - a) + a) * prefixCount WCT_WC_B 3 cs a := by ring
        _ = 36 * prefixCount WCT_WC_B 3 cs a := by rw [hcoe]
    · have hlt2 : 35 - a < 24 := by omega
      simp only [hlt, hlt2, ↓reduceIte, Nat.add_zero]
      have hcoe : (35 - a + 1) + a = 36 := by omega
      calc prefixCount WCT_WC_B 3 cs a * (35 - a + 1) + a * prefixCount WCT_WC_B 3 cs a
          = ((35 - a + 1) + a) * prefixCount WCT_WC_B 3 cs a := by ring
        _ = 36 * prefixCount WCT_WC_B 3 cs a := by rw [hcoe]
  have hsumEq := Finset.sum_congr rfl hrel
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_prefixCount_eq_prod WCT_WC_B WCT_VC_B 3 cs hsum] at hsumEq
  have hcorr : (∑ a ∈ Finset.range (WCT_VC_B + 1), if a < 12 then 2 * (12 - a) * prefixCount WCT_WC_B 3 cs a else 0) =
      ∑ a ∈ Finset.range 12, 2 * (12 - a) * prefixCount WCT_WC_B 3 cs a := by
    rw [show WCT_VC_B + 1 = 12 + (WCT_VC_B + 1 - 12) by simp [WCT_VC_B], Finset.sum_range_add]
    have hhi : (∑ j ∈ Finset.range (WCT_VC_B + 1 - 12), if 12 + j < 12 then 2 * (12 - (12 + j)) * prefixCount WCT_WC_B 3 cs (12 + j) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp
    rw [hhi, Nat.add_zero]
    apply Finset.sum_congr rfl; intro a ha; simp [Finset.mem_range.mp ha]
  rw [hcorr] at hsumEq
  have h2 := two_mul_sum_a_prefixCount WCT_WC_B WCT_VC_B 3 cs hpos hsum
  have hge3 : 3 ≤ ∑ i : Fin 3, (cs i).val := by
    calc 3 = ∑ _ : Fin 3, (1 : Nat) := by simp
      _ ≤ ∑ i : Fin 3, (cs i).val := Finset.sum_le_sum (fun i _ => hpos i)
  have hmul : (∏ i : Fin 3, (cs i).val) * (40 + (WCT_VC_B - ∑ i : Fin 3, (cs i).val)) =
      2 * (36 * ∏ i : Fin 3, (cs i).val) -
        (∏ i : Fin 3, (cs i).val) * ((∑ i : Fin 3, (cs i).val) - 3) := by
    have h1 : 40 + (WCT_VC_B - ∑ i : Fin 3, (cs i).val) + ((∑ i : Fin 3, (cs i).val) - 3) = 72 := by
      simp only [WCT_VC_B] at hsum ⊢; omega
    have h2' : (∏ i : Fin 3, (cs i).val) * (40 + (WCT_VC_B - ∑ i : Fin 3, (cs i).val)) +
        (∏ i : Fin 3, (cs i).val) * ((∑ i : Fin 3, (cs i).val) - 3) =
        2 * (36 * ∏ i : Fin 3, (cs i).val) := by
      calc _ = (∏ i : Fin 3, (cs i).val) *
                 (40 + (WCT_VC_B - ∑ i : Fin 3, (cs i).val) + ((∑ i : Fin 3, (cs i).val) - 3)) := by ring
        _ = (∏ i : Fin 3, (cs i).val) * 72 := by rw [h1]
        _ = 2 * (36 * ∏ i : Fin 3, (cs i).val) := by ring
    omega
  rw [hmul, ← h2]
  have h2eq : 2 * (∑ a ∈ Finset.range (WCT_VC_B + 1), prefixCount WCT_WC_B 3 cs a * dpBounded WCT_WC_B (5 - 3) (WCT_VC_B - a)) =
      2 * (36 * ∏ i : Fin 3, (cs i).val) -
        2 * (∑ a ∈ Finset.range (WCT_VC_B + 1), a * prefixCount WCT_WC_B 3 cs a) -
        2 * (∑ a ∈ Finset.range 12, 2 * (12 - a) * prefixCount WCT_WC_B 3 cs a) := by omega
  rw [← h2eq]; omega

/-- Connect `ECard L w V (L - 1)` directly to `sumDistB w B (baseLast w B) (L - 2) V 1 initB`. -/
private theorem ECard_last_eq_sumDistB (L w V B : Nat) (hL : 2 ≤ L) (hw : 0 < w) (hB : 0 < B)
    (hV : V = (w - 1) + B) :
    ECard L w V (L - 1) =
      sumDistB w B (baseLast w B) (L - 2) V 1 (1 :: List.replicate (B - 1) 0) := by
  rw [ECard_eq_sum_prefix L w V hw (L - 1) (by omega)]
  -- Split `cs : Fin (L - 1) → Fin w` into `(csPrev : Fin (L - 2) → Fin w, cLast : Fin w)`
  let eLast : (Fin (L - 1) → Fin w) ≃ (Fin (L - 2) → Fin w) × Fin w := {
    toFun := fun cs => (fun i => cs ⟨i.val, by omega⟩, cs ⟨L - 2, by omega⟩)
    invFun := fun p => Fin.snoc p.1 p.2 ∘ Fin.cast (by omega)
    left_inv := fun cs => by
      funext i; dsimp only [Function.comp_apply, Fin.cast]
      by_cases hlt : i.val < L - 2
      · have h : (⟨i.val, by omega⟩ : Fin (L - 2 + 1)) = (⟨i.val, hlt⟩ : Fin (L - 2)).castSucc := rfl
        rw [h, Fin.snoc_castSucc]
      · have h : (⟨i.val, by omega⟩ : Fin (L - 2 + 1)) = Fin.last (L - 2) := Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
        rw [h, Fin.snoc_last]; congr 1; apply Fin.ext; dsimp only; have := i.isLt; omega
    right_inv := fun ⟨p1, p2⟩ => by
      apply Prod.ext
      · funext i
        have h : (⟨i.val, by omega⟩ : Fin (L - 2 + 1)) = i.castSucc := rfl
        simp [h]
      · have h : (⟨L - 2, by omega⟩ : Fin (L - 2 + 1)) = Fin.last (L - 2) := rfl
        simp [h]
  }
  let termPrev : (Fin (L - 2) → Fin w) → Nat := fun csPrev =>
    ∑ cLast : Fin w,
      let cs : Fin (L - 1) → Fin w := Fin.snoc csPrev cLast ∘ Fin.cast (by omega)
      if ∑ i : Fin (L - 1), (cs i).val ≤ V then
        dpBounded w (L - (L - 1)) (V - ∑ i : Fin (L - 1), (cs i).val) *
          wConstrained L w V (L - 1) cs * wConstrained L w V (L - 1) cs
      else 0
  have hsplit : (∑ cs : Fin (L - 1) → Fin w,
      if ∑ i : Fin (L - 1), (cs i).val ≤ V then
        dpBounded w (L - (L - 1)) (V - ∑ i : Fin (L - 1), (cs i).val) *
          wConstrained L w V (L - 1) cs * wConstrained L w V (L - 1) cs
      else 0) = ∑ csPrev : Fin (L - 2) → Fin w, termPrev csPrev := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv eLast _ _ (fun cs => ?_)
    have hinv : eLast.symm (eLast cs) = cs := eLast.symm_apply_apply cs
    have hcsEq : (Fin.snoc (eLast cs).1 (eLast cs).2 ∘ Fin.cast (by omega) : Fin (L - 1) → Fin w) = cs := hinv
    dsimp only [termPrev]
    rw [hcsEq]
  rw [hsplit]
  have hsumSnoc : ∀ (csPrev : Fin (L - 2) → Fin w) (cLast : Fin w),
      (∑ i : Fin (L - 1), ((Fin.snoc csPrev cLast ∘ Fin.cast (by omega)) i).val) =
        (∑ i : Fin (L - 2), (csPrev i).val) + cLast.val := by
    intro csPrev cLast
    let fSnoc : Fin (L - 2 + 1) → Fin w := Fin.snoc csPrev cLast
    have h1 : (∑ i : Fin (L - 1), ((Fin.snoc csPrev cLast ∘ Fin.cast (by omega)) i).val) =
        ∑ j : Fin (L - 2 + 1), (fSnoc j).val :=
      Finset.sum_bij (fun i _ => Fin.cast (by omega) i) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h))
        (fun y _ => ⟨Fin.cast (by omega) y, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    rw [h1, Fin.sum_univ_castSucc]; simp [fSnoc]
  have hspec := sumDistB_spec w V B hw hB (L - 2) (baseLast w B) termPrev
    (fun csPrev ⟨i0, hi0⟩ => by
      dsimp only [termPrev]
      apply Finset.sum_eq_zero; intro cLast _
      split_ifs
      · have hw0 : wConstrained L w V (L - 1) (Fin.snoc csPrev cLast ∘ Fin.cast (by omega)) = 0 := by
          unfold wConstrained
          apply Finset.sum_eq_zero; intro a _
          rw [prefixCount_zero_of_exists_zero w _ _ a ⟨⟨i0.val, by omega⟩, by
            have h : (⟨i0.val, by omega⟩ : Fin (L - 2 + 1)) = i0.castSucc := rfl
            simp [h, hi0]⟩]; simp
        rw [hw0]; simp
      · rfl)
    (fun csPrev hgt => by
      dsimp only [termPrev]
      apply Finset.sum_eq_zero; intro cLast _
      have hge : ∑ i : Fin (L - 2), (csPrev i).val ≤
          ∑ i : Fin (L - 1), ((Fin.snoc csPrev cLast ∘ Fin.cast (by omega)) i).val := by
        rw [hsumSnoc csPrev cLast]; omega
      rw [if_neg (by omega)])
    (fun csPrev distB hpos hsum hlen hdist => by
      dsimp only [termPrev, baseLast]
      set remSum := V - ∑ i : Fin (L - 2), (csPrev i).val
      -- Rewrite RHS `∑ cLast : Fin w` over `Finset.range w`
      let fc : Nat → Nat := fun c =>
        if hc : c < w then
          let cLast : Fin w := ⟨c, hc⟩
          let cs : Fin (L - 1) → Fin w := Fin.snoc csPrev cLast ∘ Fin.cast (by omega)
          if ∑ i : Fin (L - 1), (cs i).val ≤ V then
            dpBounded w (L - (L - 1)) (V - ∑ i : Fin (L - 1), (cs i).val) *
              wConstrained L w V (L - 1) cs * wConstrained L w V (L - 1) cs
          else 0
        else 0
      have hrhs : (∑ cLast : Fin w,
          let cs : Fin (L - 1) → Fin w := Fin.snoc csPrev cLast ∘ Fin.cast (by omega)
          if ∑ i : Fin (L - 1), (cs i).val ≤ V then
            dpBounded w (L - (L - 1)) (V - ∑ i : Fin (L - 1), (cs i).val) *
              wConstrained L w V (L - 1) cs * wConstrained L w V (L - 1) cs
          else 0) = ∑ c ∈ Finset.range w, fc c := by
        rw [← Fin.sum_univ_eq_sum_range fc w]
        apply Finset.sum_congr rfl; intro c _; simp [fc, c.isLt]
      rw [hrhs]
      set lo := if remSum ≥ w then remSum - (w - 1) else 1
      set hi := min (w - 1) remSum
      have hfc_eq : ∀ c ∈ Finset.range w, fc c =
          if lo ≤ c ∧ c ≤ hi then
            let wc := (∏ i : Fin (L - 2), (csPrev i).val) * c - dotMinGo c B distB
            wc * wc
          else 0 := by
        intro c hcMem
        have hcw : c < w := Finset.mem_range.mp hcMem
        dsimp only [fc]
        rw [dif_pos hcw, hsumSnoc csPrev ⟨c, hcw⟩, show L - (L - 1) = 1 by omega]
        by_cases hband : lo ≤ c ∧ c ≤ hi
        · rw [if_pos hband]
          have hleV : (∑ i : Fin (L - 2), (csPrev i).val) + c ≤ V := by omega
          have hltw : V - ((∑ i : Fin (L - 2), (csPrev i).val) + c) < w := by
            dsimp only [lo, remSum] at hband; split_ifs at hband <;> omega
          rw [if_pos hleV, dpBounded_one, if_pos hltw, one_mul]
          have hwc := wConstrained_last L w V B hL hw hV csPrev ⟨c, hcw⟩ hleV
          have hdotEq : dotMinGo c B distB = ∑ u ∈ Finset.range B, prefixCount w (L - 2) csPrev u * min c (B - u) := by
            rw [dotMinGo_eq_sum c B distB hlen]
            apply Finset.sum_congr rfl; intro u hu
            rw [hdist u (Finset.mem_range.mp hu)]
          rw [hwc, hdotEq]
        · rw [if_neg hband]
          by_cases hc0 : c = 0
          · subst hc0
            split_ifs
            · have hw0 : wConstrained L w V (L - 1) (Fin.snoc csPrev ⟨0, hcw⟩ ∘ Fin.cast (by omega)) = 0 := by
                unfold wConstrained
                apply Finset.sum_eq_zero; intro a _
                rw [prefixCount_zero_of_exists_zero w _ _ a ⟨⟨L - 2, by omega⟩, by
                  have h : (⟨L - 2, by omega⟩ : Fin (L - 2 + 1)) = Fin.last (L - 2) := rfl
                  simp [h]⟩]; simp
              rw [hw0]; simp
            · rfl
          · by_cases hleV : (∑ i : Fin (L - 2), (csPrev i).val) + c ≤ V
            · rw [if_pos hleV, dpBounded_one]
              have hnotw : ¬ (V - ((∑ i : Fin (L - 2), (csPrev i).val) + c) < w) := by
                dsimp only [lo, hi, remSum] at hband; split_ifs at hband <;> omega
              rw [if_neg hnotw]; simp
            · rw [if_neg hleV]
      rw [Finset.sum_congr rfl hfc_eq]
      by_cases hlh : lo ≤ hi
      · rw [if_pos hlh, sumRangeFrom_eq_sum]
        have hsub : (∑ c ∈ Finset.range w, if lo ≤ c ∧ c ≤ hi then
            ((∏ i : Fin (L - 2), (csPrev i).val) * c - dotMinGo c B distB) *
              ((∏ i : Fin (L - 2), (csPrev i).val) * c - dotMinGo c B distB) else 0) =
            ∑ c ∈ (Finset.range w).filter (fun c => lo ≤ c ∧ c ≤ hi),
              ((∏ i : Fin (L - 2), (csPrev i).val) * c - dotMinGo c B distB) *
                ((∏ i : Fin (L - 2), (csPrev i).val) * c - dotMinGo c B distB) := by
          rw [Finset.sum_filter]
        rw [hsub]
        refine Finset.sum_bij (fun k _ => lo + k) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro k hk
          have hkLt := Finset.mem_range.mp hk
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, by omega, by omega⟩
        · intro a _ b _ h; omega
        · intro c hc
          simp only [Finset.mem_filter, Finset.mem_range] at hc
          exact ⟨c - lo, Finset.mem_range.mpr (by omega), by omega⟩
      · rw [if_neg hlh]
        symm
        apply Finset.sum_eq_zero; intro c _
        rw [if_neg (by omega)])
    0 (L - 2) Fin.elim0 (1 :: List.replicate (B - 1) 0) (by omega)
    (fun i => Fin.elim0 i) (by simp) (by simp; omega)
    (fun s hs => by
      cases s with
      | zero => rfl
      | succ s' => simp [prefixCount, List.getD_eq_getElem?_getD, show s' < B - 1 by omega])
  simp only [Fin.sum_univ_zero, Fin.prod_univ_zero, Nat.sub_zero] at hspec
  rw [hspec]
  refine Finset.sum_bij (fun cs _ => cs) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => h) (fun cs _ => ⟨cs, Finset.mem_univ _, rfl⟩) (fun cs _ => ?_)
  congr 1

/-! ### 6. Connect `ECard` to Evaluators for Both Shapes -/

private theorem ECardA_eq_EAVal (k : Nat) (hk : k ≤ 3) : ECard 4 WCT_WC_A WCT_VC_A k = EAVal k := by
  rw [ECard_eq_sum_prefix 4 WCT_WC_A WCT_VC_A (by decide) k (by omega)]
  unfold EAVal
  have hsufLen : (wctCntAFast (4 - k)).length = WCT_VC_A + 1 := by
    have hiter := (convWin_iter_spec WCT_WC_A WCT_VC_A (by decide) (4 - k)).1
    have heq : wctCntAFast (4 - k) = Nat.iterate (convWin WCT_WC_A WCT_VC_A) (4 - k) (1 :: List.replicate WCT_VC_A 0) := by
      clear hiter; generalize 4 - k = m; induction m with
      | zero => rfl
      | succ m ih => rw [wctCntAFast, ih, Function.iterate_succ_apply']
    rw [heq]; exact hiter
  have hspec := sumEFast_spec 4 WCT_WC_A WCT_VC_A (by decide) (wctCntAFast (4 - k)) (4 - k)
    hsufLen (fun s hs => wctCntAFast_spec (4 - k) s hs) 0 k Fin.elim0
    (1 :: List.replicate WCT_VC_A 0) (by omega) (by simp) (by simp)
    (fun s hs => by
      cases s with
      | zero => rfl
      | succ s' => simp [prefixCount, List.getD_eq_getElem?_getD, show s' < WCT_VC_A by omega])
  simp only [Fin.sum_univ_zero, Nat.sub_zero] at hspec
  rw [hspec]
  refine Finset.sum_bij (fun cs _ => cs) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => h) (fun cs _ => ⟨cs, Finset.mem_univ _, rfl⟩) (fun cs _ => ?_)
  have hagree : ∀ x : Fin (0 + k),
      (if h : x.val < 0 then Fin.elim0 ⟨x.val, h⟩ else cs ⟨x.val, by omega⟩) = cs ⟨x.val, by omega⟩ :=
    fun x => by simp
  have hsum : (∑ x : Fin (0 + k), (if h : x.val < 0 then Fin.elim0 ⟨x.val, h⟩ else cs ⟨x.val, by omega⟩).val) =
      ∑ i : Fin k, (cs i).val :=
    Finset.sum_bij (fun x _ => ⟨x.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by injection h))
      (fun y _ => ⟨⟨y.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun x _ => congrArg Fin.val (hagree x))
  have hw := wConstrained_cast (L := 4) (w := WCT_WC_A) (V := WCT_VC_A) (Nat.zero_add k)
    (fun x : Fin (0 + k) => if h : x.val < 0 then Fin.elim0 ⟨x.val, h⟩ else cs ⟨x.val, by omega⟩) cs
    (fun x => by simp)
  rw [hsum, hw]

private theorem ECardA_3_eq_E3AFast : ECard 4 WCT_WC_A WCT_VC_A 3 = E3AFast :=
  ECard_last_eq_sumDistB 4 WCT_WC_A WCT_VC_A 12 (by decide) (by decide) (by decide) (by decide)

private theorem ECardB_eq_EBVal (k : Nat) (hk : k ≤ 4) : ECard 5 WCT_WC_B WCT_VC_B k = EBVal k := by
  rw [ECard_eq_sum_prefix 5 WCT_WC_B WCT_VC_B (by decide) k (by omega)]
  unfold EBVal
  have hsufLen : (wctCntBFast (5 - k)).length = WCT_VC_B + 1 := by
    have hiter := (convWin_iter_spec WCT_WC_B WCT_VC_B (by decide) (5 - k)).1
    have heq : wctCntBFast (5 - k) = Nat.iterate (convWin WCT_WC_B WCT_VC_B) (5 - k) (1 :: List.replicate WCT_VC_B 0) := by
      clear hiter; generalize 5 - k = m; induction m with
      | zero => rfl
      | succ m ih => rw [wctCntBFast, ih, Function.iterate_succ_apply']
    rw [heq]; exact hiter
  have hspec := sumEFast_spec 5 WCT_WC_B WCT_VC_B (by decide) (wctCntBFast (5 - k)) (5 - k)
    hsufLen (fun s hs => wctCntBFast_spec (5 - k) s hs) 0 k Fin.elim0
    (1 :: List.replicate WCT_VC_B 0) (by omega) (by simp) (by simp)
    (fun s hs => by
      cases s with
      | zero => rfl
      | succ s' => simp [prefixCount, List.getD_eq_getElem?_getD, show s' < WCT_VC_B by omega])
  simp only [Fin.sum_univ_zero, Nat.sub_zero] at hspec
  rw [hspec]
  refine Finset.sum_bij (fun cs _ => cs) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => h) (fun cs _ => ⟨cs, Finset.mem_univ _, rfl⟩) (fun cs _ => ?_)
  have hagree : ∀ x : Fin (0 + k),
      (if h : x.val < 0 then Fin.elim0 ⟨x.val, h⟩ else cs ⟨x.val, by omega⟩) = cs ⟨x.val, by omega⟩ :=
    fun x => by simp
  have hsum : (∑ x : Fin (0 + k), (if h : x.val < 0 then Fin.elim0 ⟨x.val, h⟩ else cs ⟨x.val, by omega⟩).val) =
      ∑ i : Fin k, (cs i).val :=
    Finset.sum_bij (fun x _ => ⟨x.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by injection h))
      (fun y _ => ⟨⟨y.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun x _ => congrArg Fin.val (hagree x))
  have hw := wConstrained_cast (L := 5) (w := WCT_WC_B) (V := WCT_VC_B) (Nat.zero_add k)
    (fun x : Fin (0 + k) => if h : x.val < 0 then Fin.elim0 ⟨x.val, h⟩ else cs ⟨x.val, by omega⟩) cs
    (fun x => by simp)
  rw [hsum, hw]

private theorem ECardB_3_eq_E3BFast : ECard 5 WCT_WC_B WCT_VC_B 3 = E3BFast := by
  rw [ECard_eq_sum_prefix 5 WCT_WC_B WCT_VC_B (by decide) 3 (by decide)]
  unfold E3BFast
  let term3 : (Fin 3 → Fin WCT_WC_B) → Nat := fun cs =>
    if ∑ i : Fin 3, (cs i).val ≤ WCT_VC_B then
      dpBounded WCT_WC_B (5 - 3) (WCT_VC_B - ∑ i : Fin 3, (cs i).val) *
        wConstrained 5 WCT_WC_B WCT_VC_B 3 cs * wConstrained 5 WCT_WC_B WCT_VC_B 3 cs
    else 0
  have hspec := sumDistB_spec WCT_WC_B WCT_VC_B 12 (by decide) (by decide) 3 baseE3B term3
    (fun cs ⟨i0, hi0⟩ => by
      dsimp only [term3]
      split_ifs
      · have hw0 : wConstrained 5 WCT_WC_B WCT_VC_B 3 cs = 0 := by
          unfold wConstrained
          apply Finset.sum_eq_zero; intro a _
          rw [prefixCount_zero_of_exists_zero WCT_WC_B 3 cs a ⟨i0, hi0⟩]; simp
        rw [hw0]; simp
      · rfl)
    (fun cs hgt => by dsimp only [term3]; rw [if_neg hgt])
    (fun cs distB hpos hsum hlen hdist => by
      dsimp only [term3, baseE3B]
      rw [if_pos hsum, ← dpBounded_two_24 _ (by omega)]
      have hlin : dotLinGo 12 distB = ∑ a ∈ Finset.range 12, 2 * (12 - a) * prefixCount WCT_WC_B 3 cs a := by
        rw [dotLinGo_eq_sum 12 distB hlen]
        apply Finset.sum_congr rfl; intro a ha; rw [hdist a (Finset.mem_range.mp ha)]
      rw [hlin, ← wConstrained_three_B cs hpos hsum])
    0 3 Fin.elim0 (1 :: List.replicate 11 0) (by decide)
    (fun i => Fin.elim0 i) (by simp) (by simp)
    (fun s hs => by
      cases s with
      | zero => rfl
      | succ s' =>
        simp only [prefixCount, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
        have hs' : s' < 11 := by omega
        interval_cases s' <;> rfl)
  simp only [Fin.sum_univ_zero, Fin.prod_univ_zero, Nat.sub_zero] at hspec
  rw [hspec]
  refine Finset.sum_bij (fun cs _ => cs) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => h) (fun cs _ => ⟨cs, Finset.mem_univ _, rfl⟩) (fun cs _ => ?_)
  dsimp only [term3]
  congr 1

private theorem ECardB_4_eq_E4BFast : ECard 5 WCT_WC_B WCT_VC_B 4 = E4BFast :=
  ECard_last_eq_sumDistB 5 WCT_WC_B WCT_VC_B 12 (by decide) (by decide) (by decide) (by decide)

/-! ### 7. Generic Inclusion-Exclusion on `Fin L` → Both `WCT_TRIPLES_A` and `WCT_TRIPLES_B` -/

private def badAt {L w : Nat} (i : Fin L) (t1 t2 t3 : Fin L → Fin w) : Prop :=
  (t1 i).val < (t3 i).val ∧ (t2 i).val < (t3 i).val

private instance {L w : Nat} (i : Fin L) (t1 t2 t3 : Fin L → Fin w) : Decidable (badAt i t1 t2 t3) := by
  unfold badAt; infer_instance

private theorem ECard_symm (L w V : Nat) (S : Finset (Fin L)) :
    (∑ t3 ∈ validWctGen L w V,
      ((validWctGen L w V).filter fun t1 => ∀ i ∈ S, (t1 i).val < (t3 i).val).card *
      ((validWctGen L w V).filter fun t2 => ∀ i ∈ S, (t2 i).val < (t3 i).val).card) =
      ECard L w V S.card := by
  let T : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => i.val < S.card)
  have hTcard : T.card = S.card := by
    have hle : S.card ≤ L := by simpa using Finset.card_le_univ S
    rw [← Finset.card_range S.card]
    apply Finset.card_bij (fun i _ => i.val)
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro _ _ _ _ h; exact Fin.ext h
    · intro n hn; exact ⟨⟨n, lt_of_lt_of_le (Finset.mem_range.mp hn) hle⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩
  let e1 : {x // x ∈ T} ≃ {x // x ∈ S} := Fintype.equivOfCardEq (by simp [hTcard])
  let e2 : {x // x ∉ T} ≃ {x // x ∉ S} := Fintype.equivOfCardEq (by
    simpa only [Finset.mem_compl] using (by simp [hTcard] : Fintype.card {x // x ∈ Tᶜ} = Fintype.card {x // x ∈ Sᶜ}))
  let τ : Equiv.Perm (Fin L) := {
    toFun := fun i => if h : i ∈ T then (e1 ⟨i, h⟩).1 else (e2 ⟨i, h⟩).1
    invFun := fun j => if h : j ∈ S then (e1.symm ⟨j, h⟩).1 else (e2.symm ⟨j, h⟩).1
    left_inv := fun i => by
      by_cases h : i ∈ T
      · simp only [h, ↓reduceDIte, (e1 ⟨i, h⟩).2]
        have hEq : (⟨(e1 ⟨i, h⟩).1, (e1 ⟨i, h⟩).2⟩ : {x // x ∈ S}) = e1 ⟨i, h⟩ := Subtype.ext rfl
        rw [hEq, Equiv.symm_apply_apply]
      · simp only [h, ↓reduceDIte, (e2 ⟨i, h⟩).2]
        have hEq : (⟨(e2 ⟨i, h⟩).1, (e2 ⟨i, h⟩).2⟩ : {x // x ∉ S}) = e2 ⟨i, h⟩ := Subtype.ext rfl
        rw [hEq, Equiv.symm_apply_apply]
    right_inv := fun j => by
      by_cases h : j ∈ S
      · simp only [h, ↓reduceDIte, (e1.symm ⟨j, h⟩).2]
        have hEq : (⟨(e1.symm ⟨j, h⟩).1, (e1.symm ⟨j, h⟩).2⟩ : {x // x ∈ T}) = e1.symm ⟨j, h⟩ := Subtype.ext rfl
        rw [hEq, Equiv.apply_symm_apply]
      · simp only [h, ↓reduceDIte, (e2.symm ⟨j, h⟩).2]
        have hEq : (⟨(e2.symm ⟨j, h⟩).1, (e2.symm ⟨j, h⟩).2⟩ : {x // x ∉ T}) = e2.symm ⟨j, h⟩ := Subtype.ext rfl
        rw [hEq, Equiv.apply_symm_apply]
  }
  have hτMem : ∀ i : Fin L, τ i ∈ S ↔ i.val < S.card := by
    intro i
    by_cases h : i ∈ T
    · have hi : i.val < S.card := (Finset.mem_filter.mp h).2
      simp only [τ, Equiv.coe_fn_mk, h, ↓reduceDIte, (e1 ⟨i, h⟩).2, hi]
    · have hi : ¬ (i.val < S.card) := by intro hlt; exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      simp only [τ, Equiv.coe_fn_mk, h, ↓reduceDIte, (e2 ⟨i, h⟩).2, hi]
  have hsumPerm : ∀ (σ : Equiv.Perm (Fin L)) (u : Fin L → Fin w),
      (∑ i : Fin L, ((u ∘ σ) i).val) = ∑ i : Fin L, (u i).val := fun σ u =>
    Equiv.sum_comp σ (fun i => (u i).val)
  unfold ECard
  refine Finset.sum_bij (fun t3 _ => t3 ∘ τ)
    (fun t3 ht3 => mem_validWctGen.mpr (by rw [hsumPerm, mem_validWctGen.mp ht3]))
    (fun a _ b _ h => by funext j; simpa using congrFun h (τ.symm j))
    (fun t3 ht3 => ⟨t3 ∘ τ.symm, mem_validWctGen.mpr (by rw [hsumPerm, mem_validWctGen.mp ht3]), by funext i; simp⟩)
    (fun t3 _ => ?_)
  have hcardEq : ((validWctGen L w V).filter fun t1 => ∀ i ∈ S, (t1 i).val < (t3 i).val).card =
      ((validWctGen L w V).filter fun t1 => ∀ i : Fin L, i.val < S.card → (t1 i).val < ((t3 ∘ τ) i).val).card := by
    apply Finset.card_bij (fun t1 _ => t1 ∘ τ)
    · intro t1 ht1
      simp only [Finset.mem_filter, mem_validWctGen] at ht1 ⊢
      exact ⟨by rw [hsumPerm, ht1.1], fun i hi => ht1.2 (τ i) ((hτMem i).mpr hi)⟩
    · intro a _ b _ h; funext j; simpa using congrFun h (τ.symm j)
    · intro t1 ht1
      simp only [Finset.mem_filter, mem_validWctGen] at ht1
      refine ⟨t1 ∘ τ.symm, ?_, by funext i; simp⟩
      simp only [Finset.mem_filter, mem_validWctGen]
      refine ⟨by rw [hsumPerm, ht1.1], fun j hj => ?_⟩
      have hlt : (τ.symm j).val < S.card := (hτMem (τ.symm j)).mp (by simpa using hj)
      simpa using ht1.2 (τ.symm j) hlt
  rw [hcardEq]

private theorem ie_prod_indicator {L : Nat} (P : Fin L → Prop) [DecidablePred P] :
    (if ∀ i : Fin L, ¬ P i then (1 : Int) else 0) =
      ∑ S : Finset (Fin L), (-1 : Int) ^ S.card * (if ∀ i ∈ S, P i then (1 : Int) else 0) := by
  have hlhs : (if ∀ i : Fin L, ¬ P i then (1 : Int) else 0) =
      ∏ i : Fin L, ((if P i then (-1 : Int) else 0) + 1) := by
    by_cases hall : ∀ i : Fin L, ¬ P i
    · rw [if_pos hall]
      symm; apply Finset.prod_eq_one; intro i _; simp [hall i]
    · rw [if_neg hall]
      push Not at hall
      rcases hall with ⟨i0, hi0⟩
      symm; exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])
  rw [hlhs, Finset.prod_add]
  have hpow : (Finset.univ : Finset (Fin L)).powerset = Finset.univ := by ext S; simp
  rw [hpow]
  apply Finset.sum_congr rfl
  intro S _
  simp only [Finset.prod_const_one, mul_one]
  by_cases hall : ∀ i ∈ S, P i
  · rw [if_pos hall, mul_one]
    have hprod : ∏ i ∈ S, (if P i then (-1 : Int) else 0) = ∏ _ ∈ S, (-1 : Int) :=
      Finset.prod_congr rfl (fun i hi => by simp [hall i hi])
    rw [hprod, Finset.prod_const]
  · rw [if_neg hall, mul_zero]
    push Not at hall
    rcases hall with ⟨i0, hi0S, hnot⟩
    exact Finset.prod_eq_zero hi0S (by simp [hnot])

private theorem card_domTriples_eq_ie (L w V : Nat) :
    ((∑ t1 ∈ validWctGen L w V, ∑ t2 ∈ validWctGen L w V,
      ((validWctGen L w V).filter fun t3 => ∀ i : Fin L, (t3 i).val ≤ max (t1 i).val (t2 i).val).card : Nat) : Int) =
      ∑ k ∈ Finset.range (L + 1), (Nat.choose L k : Int) * ((-1 : Int) ^ k * (ECard L w V k : Int)) := by
  push_cast
  have hinner : ∀ t1 ∈ validWctGen L w V, ∀ t2 ∈ validWctGen L w V,
      (((validWctGen L w V).filter fun t3 => ∀ i : Fin L, (t3 i).val ≤ max (t1 i).val (t2 i).val).card : Int) =
      ∑ t3 ∈ validWctGen L w V, ∑ S : Finset (Fin L),
        (-1 : Int) ^ S.card * (if ∀ i ∈ S, badAt i t1 t2 t3 then (1 : Int) else 0) := by
    intro t1 _ t2 _
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl; intro t3 _
    rw [← ie_prod_indicator (fun i => badAt i t1 t2 t3)]
    have hiff : (∀ i : Fin L, (t3 i).val ≤ max (t1 i).val (t2 i).val) ↔ ∀ i : Fin L, ¬ badAt i t1 t2 t3 := by
      constructor
      · intro h i ⟨ha, hb⟩; have := h i; omega
      · intro h i; by_contra hgt; exact h i ⟨by omega, by omega⟩
    by_cases hc : ∀ i : Fin L, (t3 i).val ≤ max (t1 i).val (t2 i).val
    · rw [if_pos hc, if_pos (hiff.mp hc)]; rfl
    · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]; rfl
  have hsum1 : (∑ t1 ∈ validWctGen L w V, ∑ t2 ∈ validWctGen L w V,
      (((validWctGen L w V).filter fun t3 => ∀ i : Fin L, (t3 i).val ≤ max (t1 i).val (t2 i).val).card : Int)) =
      ∑ t1 ∈ validWctGen L w V, ∑ t2 ∈ validWctGen L w V, ∑ t3 ∈ validWctGen L w V, ∑ S : Finset (Fin L),
        (-1 : Int) ^ S.card * (if ∀ i ∈ S, badAt i t1 t2 t3 then (1 : Int) else 0) :=
    Finset.sum_congr rfl fun t1 ht1 => Finset.sum_congr rfl fun t2 ht2 => hinner t1 ht1 t2 ht2
  rw [hsum1]
  simp_rw [Finset.sum_comm (s := validWctGen L w V) (t := (Finset.univ : Finset (Finset (Fin L))))]
  have hsum2 : (∑ S : Finset (Fin L), ∑ t1 ∈ validWctGen L w V, ∑ t2 ∈ validWctGen L w V, ∑ t3 ∈ validWctGen L w V,
      (-1 : Int) ^ S.card * (if ∀ i ∈ S, badAt i t1 t2 t3 then (1 : Int) else 0)) =
      ∑ S : Finset (Fin L), (-1 : Int) ^ S.card * (ECard L w V S.card : Int) := by
    apply Finset.sum_congr rfl; intro S _
    simp_rw [← Finset.mul_sum]
    apply congrArg ((-1 : Int) ^ S.card * ·)
    rw [← ECard_symm L w V S, Nat.cast_sum]
    rw [Finset.sum_comm (s := validWctGen L w V) (t := validWctGen L w V)]
    have hswap : (∑ t2 ∈ validWctGen L w V, ∑ t1 ∈ validWctGen L w V, ∑ t3 ∈ validWctGen L w V,
        if ∀ i ∈ S, badAt i t1 t2 t3 then (1 : Int) else 0) =
        ∑ t3 ∈ validWctGen L w V, ∑ t1 ∈ validWctGen L w V, ∑ t2 ∈ validWctGen L w V,
        if ∀ i ∈ S, badAt i t1 t2 t3 then (1 : Int) else 0 := by
      calc _ = ∑ t2 ∈ validWctGen L w V, ∑ t3 ∈ validWctGen L w V, ∑ t1 ∈ validWctGen L w V,
                if ∀ i ∈ S, badAt i t1 t2 t3 then (1 : Int) else 0 :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ t3 ∈ validWctGen L w V, ∑ t2 ∈ validWctGen L w V, ∑ t1 ∈ validWctGen L w V,
                if ∀ i ∈ S, badAt i t1 t2 t3 then (1 : Int) else 0 := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    rw [hswap]
    apply Finset.sum_congr rfl; intro t3 _
    have hfac : ∀ t1 t2,
        (if ∀ i ∈ S, badAt i t1 t2 t3 then (1 : Int) else 0) =
        (if ∀ i ∈ S, (t1 i).val < (t3 i).val then (1 : Int) else 0) *
        (if ∀ i ∈ S, (t2 i).val < (t3 i).val then (1 : Int) else 0) := by
      intro t1 t2
      by_cases h1 : ∀ i ∈ S, (t1 i).val < (t3 i).val <;>
      by_cases h2 : ∀ i ∈ S, (t2 i).val < (t3 i).val
      · have hb : ∀ i ∈ S, badAt i t1 t2 t3 := fun i hi => ⟨h1 i hi, h2 i hi⟩
        rw [if_pos hb, if_pos h1, if_pos h2]; ring
      · have hn : ¬ ∀ i ∈ S, badAt i t1 t2 t3 := fun h => h2 (fun i hi => (h i hi).2)
        rw [if_neg hn, if_pos h1, if_neg h2]; ring
      · have hn : ¬ ∀ i ∈ S, badAt i t1 t2 t3 := fun h => h1 (fun i hi => (h i hi).1)
        rw [if_neg hn, if_neg h1, if_pos h2]; ring
      · have hn : ¬ ∀ i ∈ S, badAt i t1 t2 t3 := fun h => h1 (fun i hi => (h i hi).1)
        rw [if_neg hn, if_neg h1, if_neg h2]; ring
    simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul, Nat.cast_mul, Finset.card_filter, Nat.cast_sum]
    refine congrArg₂ (· * ·) ?_ ?_ <;> (apply Finset.sum_congr rfl; intro u _; split_ifs <;> rfl)
  rw [hsum2]
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset (Fin L))), S.card ∈ Finset.range (L + 1) := fun S _ =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl; intro k _
  have hconst : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin L) => S.card = k),
      (-1 : Int) ^ S.card * (ECard L w V S.card : Int)) =
      ∑ _ ∈ Finset.univ.filter (fun S : Finset (Fin L) => S.card = k),
        ((-1 : Int) ^ k * (ECard L w V k : Int)) :=
    Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_filter.mp hS).2])
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hcardK : (Finset.univ.filter (fun S : Finset (Fin L) => S.card = k)).card = Nat.choose L k := by
    have heq : Finset.univ.filter (fun S : Finset (Fin L) => S.card = k) =
        Finset.powersetCard k (Finset.univ : Finset (Fin L)) := by
      ext S; simp [Finset.mem_powersetCard]
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcardK]

/-! ### 8. Public Exported Theorems for Shape A and Shape B -/

private theorem sum_eq_wctSumA (u : Fin 4 → Fin 32) : (∑ i : Fin 4, (u i).val) = wctSumA u := by
  unfold wctSumA; exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)

private theorem sum_eq_wctSumB (u : Fin 5 → Fin 24) : (∑ i : Fin 5, (u i).val) = wctSumB u := by
  unfold wctSumB; exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)

theorem card_wctADomTriples :
    (∑ t1 ∈ validWctGen 4 32 WCT_VC_A, ∑ t2 ∈ validWctGen 4 32 WCT_VC_A,
      ((validWctGen 4 32 WCT_VC_A).filter fun t3 =>
        ∀ i : Fin 4, (t3 i).val ≤ max (t1 i).val (t2 i).val).card) =
      WCT_TRIPLES_A := by
  apply Nat.cast_injective (R := Int)
  rw [card_domTriples_eq_ie 4 32 WCT_VC_A]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have he : ∀ k, ECard 4 32 WCT_VC_A k = ECard 4 WCT_WC_A WCT_VC_A k := fun _ => rfl
  simp only [he]
  rw [ECardA_eq_EAVal 0 (by decide), ECardA_eq_EAVal 1 (by decide), ECardA_eq_EAVal 2 (by decide),
      ECardA_3_eq_E3AFast, ECard_L_eq_zero 4 WCT_WC_A WCT_VC_A (by decide),
      eval_EA0, eval_EA1, eval_EA2, eval_E3AFast]
  have hc2 : Nat.choose 4 2 = 6 := rfl
  have hc3 : Nat.choose 4 3 = 4 := rfl
  rw [hc2, hc3]
  norm_num [WCT_TRIPLES_A]

theorem card_wctUnrankADomTriples_le :
    (∑ r1 : Fin WCT_M_A, ∑ r2 : Fin WCT_M_A,
      (Finset.univ.filter fun r3 : Fin WCT_M_A =>
        ∀ i : Fin 4, (wctUnrankA r3 i).val ≤ max (wctUnrankA r1 i).val (wctUnrankA r2 i).val).card) ≤
      WCT_TRIPLES_A := by
  rw [← card_wctADomTriples]
  have himg : (Finset.univ.image wctUnrankA) ⊆ validWctGen 4 32 WCT_VC_A := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩
    exact (@mem_validWctGen 4 32 WCT_VC_A (wctUnrankA r)).mpr ((sum_eq_wctSumA _).trans (wctUnrankA_sum r))
  calc
    (∑ r1 : Fin WCT_M_A, ∑ r2 : Fin WCT_M_A,
        (Finset.univ.filter fun r3 : Fin WCT_M_A =>
          ∀ i : Fin 4, (wctUnrankA r3 i).val ≤ max (wctUnrankA r1 i).val (wctUnrankA r2 i).val).card)
      ≤ ∑ r1 : Fin WCT_M_A, ∑ r2 : Fin WCT_M_A,
          ((validWctGen 4 32 WCT_VC_A).filter fun t3 =>
            ∀ i : Fin 4, (t3 i).val ≤ max (wctUnrankA r1 i).val (wctUnrankA r2 i).val).card := by
        apply Finset.sum_le_sum; intro r1 _
        apply Finset.sum_le_sum; intro r2 _
        apply Finset.card_le_card_of_injOn wctUnrankA
        · intro r3 hr3
          have hdom : ∀ i : Fin 4, (wctUnrankA r3 i).val ≤ max (wctUnrankA r1 i).val (wctUnrankA r2 i).val :=
            (Finset.mem_filter.mp (Finset.mem_coe.mp hr3)).2
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(@mem_validWctGen 4 32 WCT_VC_A (wctUnrankA r3)).mpr ((sum_eq_wctSumA _).trans (wctUnrankA_sum r3)), hdom⟩)
        · intro a _ b _ h; exact wctUnrankA_inj h
    _ = ∑ t1 ∈ Finset.univ.image wctUnrankA, ∑ t2 ∈ Finset.univ.image wctUnrankA,
          ((validWctGen 4 32 WCT_VC_A).filter fun t3 =>
            ∀ i : Fin 4, (t3 i).val ≤ max (t1 i).val (t2 i).val).card := by
        rw [Finset.sum_image (fun a _ b _ h => wctUnrankA_inj h)]
        apply Finset.sum_congr rfl; intro r1 _
        rw [Finset.sum_image (fun a _ b _ h => wctUnrankA_inj h)]
    _ ≤ ∑ t1 ∈ validWctGen 4 32 WCT_VC_A, ∑ t2 ∈ validWctGen 4 32 WCT_VC_A,
          ((validWctGen 4 32 WCT_VC_A).filter fun t3 =>
            ∀ i : Fin 4, (t3 i).val ≤ max (t1 i).val (t2 i).val).card := by
        refine le_trans (Finset.sum_le_sum fun t1 _ => Finset.sum_le_sum_of_subset himg) ?_
        exact Finset.sum_le_sum_of_subset himg

theorem card_wctBDomTriples :
    (∑ t1 ∈ validWctGen 5 24 WCT_VC_B, ∑ t2 ∈ validWctGen 5 24 WCT_VC_B,
      ((validWctGen 5 24 WCT_VC_B).filter fun t3 =>
        ∀ i : Fin 5, (t3 i).val ≤ max (t1 i).val (t2 i).val).card) =
      WCT_TRIPLES_B := by
  apply Nat.cast_injective (R := Int)
  rw [card_domTriples_eq_ie 5 24 WCT_VC_B]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have he : ∀ k, ECard 5 24 WCT_VC_B k = ECard 5 WCT_WC_B WCT_VC_B k := fun _ => rfl
  simp only [he]
  rw [ECardB_eq_EBVal 0 (by decide), ECardB_eq_EBVal 1 (by decide), ECardB_eq_EBVal 2 (by decide),
      ECardB_3_eq_E3BFast, ECardB_4_eq_E4BFast, ECard_L_eq_zero 5 WCT_WC_B WCT_VC_B (by decide),
      eval_EB0, eval_EB1, eval_EB2, eval_E3BFast, eval_E4BFast]
  have hc2 : Nat.choose 5 2 = 10 := rfl
  have hc3 : Nat.choose 5 3 = 10 := rfl
  rw [hc2, hc3]
  norm_num [WCT_TRIPLES_B]

theorem card_wctUnrankBDomTriples_le :
    (∑ r1 : Fin WCT_M_B, ∑ r2 : Fin WCT_M_B,
      (Finset.univ.filter fun r3 : Fin WCT_M_B =>
        ∀ i : Fin 5, (wctUnrankB r3 i).val ≤ max (wctUnrankB r1 i).val (wctUnrankB r2 i).val).card) ≤
      WCT_TRIPLES_B := by
  rw [← card_wctBDomTriples]
  have himg : (Finset.univ.image wctUnrankB) ⊆ validWctGen 5 24 WCT_VC_B := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩
    exact (@mem_validWctGen 5 24 WCT_VC_B (wctUnrankB r)).mpr ((sum_eq_wctSumB _).trans (wctUnrankB_sum r))
  calc
    (∑ r1 : Fin WCT_M_B, ∑ r2 : Fin WCT_M_B,
        (Finset.univ.filter fun r3 : Fin WCT_M_B =>
          ∀ i : Fin 5, (wctUnrankB r3 i).val ≤ max (wctUnrankB r1 i).val (wctUnrankB r2 i).val).card)
      ≤ ∑ r1 : Fin WCT_M_B, ∑ r2 : Fin WCT_M_B,
          ((validWctGen 5 24 WCT_VC_B).filter fun t3 =>
            ∀ i : Fin 5, (t3 i).val ≤ max (wctUnrankB r1 i).val (wctUnrankB r2 i).val).card := by
        apply Finset.sum_le_sum; intro r1 _
        apply Finset.sum_le_sum; intro r2 _
        apply Finset.card_le_card_of_injOn wctUnrankB
        · intro r3 hr3
          have hdom : ∀ i : Fin 5, (wctUnrankB r3 i).val ≤ max (wctUnrankB r1 i).val (wctUnrankB r2 i).val :=
            (Finset.mem_filter.mp (Finset.mem_coe.mp hr3)).2
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(@mem_validWctGen 5 24 WCT_VC_B (wctUnrankB r3)).mpr ((sum_eq_wctSumB _).trans (wctUnrankB_sum r3)), hdom⟩)
        · intro a _ b _ h; exact wctUnrankB_inj h
    _ = ∑ t1 ∈ Finset.univ.image wctUnrankB, ∑ t2 ∈ Finset.univ.image wctUnrankB,
          ((validWctGen 5 24 WCT_VC_B).filter fun t3 =>
            ∀ i : Fin 5, (t3 i).val ≤ max (t1 i).val (t2 i).val).card := by
        rw [Finset.sum_image (fun a _ b _ h => wctUnrankB_inj h)]
        apply Finset.sum_congr rfl; intro r1 _
        rw [Finset.sum_image (fun a _ b _ h => wctUnrankB_inj h)]
    _ ≤ ∑ t1 ∈ validWctGen 5 24 WCT_VC_B, ∑ t2 ∈ validWctGen 5 24 WCT_VC_B,
          ((validWctGen 5 24 WCT_VC_B).filter fun t3 =>
            ∀ i : Fin 5, (t3 i).val ≤ max (t1 i).val (t2 i).val).card := by
        refine le_trans (Finset.sum_le_sum fun t1 _ => Finset.sum_le_sum_of_subset himg) ?_
        exact Finset.sum_le_sum_of_subset himg

end ShrincsGolfCandidate.Wct5.WctTriples
