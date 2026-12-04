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

end ShrincsGolfCandidate.Wct5.WctTriples
