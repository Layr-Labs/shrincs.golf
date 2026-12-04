import ShrincsGolfCandidate.Wct5.Codebook
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum

/-!
# Exact Dominated-Triple Count for het_3437 WCT (`WCT_TRIPLES = 959,195,445,352`)

Proves `card_wctDomTriples` and `card_wctUnrankDomTriples_le` with zero `sorry`
and zero `native_decide` for `(L_c = 4, w_c = 43, V_c = 51, M = 24,144)`, via
inclusion-exclusion on `Fin 4` and kernel-reduced prefix convolutions reusing
`Codebook.convWin`.
-/

namespace ShrincsGolfCandidate.Wct5.WctTriples

attribute [-instance] FinEnum.instFintype

open ShrincsGolfCandidate.Wct5
open ShrincsGolfCandidate.Wct5.Codebook
open scoped BigOperators

def WCT_TRIPLES : Nat := 959195445352

/-! ### Fast Structural Helpers (`sumRangeFrom`, `dotList`, `dotMin`, `sumEFast`, `sumConv9`) -/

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

def dotMin (c : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | rem, x :: xs => x * min c rem + dotMin c (rem - 1) xs

theorem dotMin_eq_sum (c : Nat) :
    ∀ (l : List Nat) (rem : Nat), l.length ≤ rem →
      dotMin c rem l = ∑ i ∈ Finset.range l.length, l.getD i 0 * min c (rem - i) := by
  intro l
  induction l with
  | nil => intro rem _; simp [dotMin]
  | cons x xs ih =>
    intro rem hlen
    simp only [List.length_cons] at hlen ⊢
    simp only [dotMin, ih (rem - 1) (by omega), Finset.sum_range_succ']
    have h0 : (x :: xs).getD 0 0 = x := rfl
    have hsucc : ∀ k, (x :: xs).getD (k + 1) 0 = xs.getD k 0 := fun _ => rfl
    simp only [h0, hsucc, Nat.sub_zero]
    have hshift : (∑ k ∈ Finset.range xs.length, xs.getD k 0 * min c (rem - 1 - k)) =
        ∑ k ∈ Finset.range xs.length, xs.getD k 0 * min c (rem - (k + 1)) := by
      apply Finset.sum_congr rfl; intro k _
      rw [show rem - 1 - k = rem - (k + 1) by omega]
    rw [hshift]; omega

theorem sum_range_convSpec (c : Nat) (f : Nat → Nat) :
    ∀ n : Nat, (∑ a ∈ Finset.range n, convSpec c f a) =
      ∑ s ∈ Finset.range n, f s * min c (n - s) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hmin_step : ∀ s ∈ Finset.range n,
        f s * min c (n + 1 - s) = f s * min c (n - s) + (if n - s < c then f s else 0) := by
      intro s hs
      have hsn : s < n := Finset.mem_range.mp hs
      by_cases hlt : n - s < c
      · simp only [hlt, ↓reduceIte]
        have h1 : min c (n + 1 - s) = n + 1 - s := Nat.min_eq_right (by omega)
        have h2 : min c (n - s) = n - s := Nat.min_eq_right (by omega)
        rw [h1, h2, show n + 1 - s = (n - s) + 1 by omega, Nat.mul_add, Nat.mul_one]
      · simp only [hlt, ↓reduceIte, Nat.add_zero]
        have h1 : min c (n + 1 - s) = c := Nat.min_eq_left (by omega)
        have h2 : min c (n - s) = c := Nat.min_eq_left (by omega)
        rw [h1, h2]
    rw [Finset.sum_congr rfl hmin_step, Finset.sum_add_distrib]
    have hlast : f n * min c (n + 1 - n) = if n - n < c then f n else 0 := by
      rw [show n + 1 - n = 1 by omega, Nat.sub_self]
      by_cases hc : 0 < c
      · simp [hc, Nat.min_eq_right (by omega : 1 ≤ c)]
      · have hc0 : c = 0 := by omega
        subst hc0; simp
    rw [hlast, add_assoc]
    congr 1
    rw [← Finset.sum_range_succ (fun s => if n - s < c then f s else 0) n]
    rw [← Finset.sum_range_reflect (fun s => if n - s < c then f s else 0) (n + 1)]
    have href : (∑ d ∈ Finset.range (n + 1), if n - (n + 1 - 1 - d) < c then f (n + 1 - 1 - d) else 0) =
        ∑ d ∈ Finset.range (n + 1), if d < c then f (n - d) else 0 := by
      apply Finset.sum_congr rfl; intro d hd
      have hdn : d ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      rw [show n + 1 - 1 - d = n - d by omega, show n - (n - d) = d by omega]
    rw [href]
    unfold convSpec
    by_cases hle : c ≤ n + 1
    · conv_rhs => rw [show n + 1 = c + (n + 1 - c) by omega, Finset.sum_range_add]
      have h0 : (∑ j ∈ Finset.range (n + 1 - c), if c + j < c then f (n - (c + j)) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => if_neg (by omega)
      rw [h0, Nat.add_zero]
      apply Finset.sum_congr rfl; intro d hd
      have hdc : d < c := Finset.mem_range.mp hd
      simp [hdc, show d ≤ n by omega]
    · conv_lhs => rw [show c = (n + 1) + (c - (n + 1)) by omega, Finset.sum_range_add]
      have h0 : (∑ j ∈ Finset.range (c - (n + 1)), if n + 1 + j ≤ n then f (n - (n + 1 + j)) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => if_neg (by omega)
      rw [h0, Nat.add_zero]
      apply Finset.sum_congr rfl; intro d hd
      have hdn : d < n + 1 := Finset.mem_range.mp hd
      simp [show d ≤ n by omega, show d < c by omega]

theorem getD_reverse_eq (l : List Nat) (i : Nat) (hi : i < l.length) :
    l.reverse.getD i 0 = l.getD (l.length - 1 - i) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_reverse hi]

theorem dpBounded_eq_zero_of_gt : ∀ m s, s > 42 * m → dpBounded WCT_WC m s = 0 := by
  intro m
  induction m with
  | zero => intro s hs; simp [dpBounded, show s ≠ 0 by omega]
  | succ m ih =>
    intro s hs
    simp only [dpBounded, convSpec]
    apply Finset.sum_eq_zero
    intro d hd
    have hdw : d < WCT_WC := Finset.mem_range.mp hd
    simp only [WCT_WC] at hdw
    by_cases hds : d ≤ s
    · simp only [hds, ↓reduceIte]
      exact ih (s - d) (by omega)
    · simp [hds]

def sumEFast (sufRow sufRowRev : List Nat) (remCoords : Nat) : Nat → Nat → List Nat → Nat
  | 0, remSum, dist =>
      let w := dotList dist sufRowRev
      sufRow.getD remSum 0 * w * w
  | k + 1, remSum, dist =>
      if remSum > 42 * (k + 1 + remCoords) then 0
      else
        let hi := min 42 remSum
        sumRangeFrom (fun c =>
          sumEFast sufRow sufRowRev remCoords k (remSum - c) (convWin c WCT_VC dist)) 1 hi

def EVal (k : Nat) : Nat :=
  let r := 4 - k
  let suf := wctCntFast r
  sumEFast suf suf.reverse r k WCT_VC (1 :: List.replicate WCT_VC 0)

def sumConv9 (baseFn : Nat → Nat → List Nat → Nat) : Nat → Nat → Nat → List Nat → Nat
  | 0, remSum, prod, dist => baseFn remSum prod dist
  | k + 1, remSum, prod, dist =>
      sumRangeFrom (fun c =>
        sumConv9 baseFn k (remSum - c) (prod * c) (convWin c 8 dist)) 1 (min 42 remSum)

def baseE2 (remSum prod : Nat) (dist : List Nat) : Nat :=
  let w := (prod * (55 + remSum) - 4 * dotMin 9 9 dist) / 2
  let s2 := if remSum < 43 then remSum + 1 else 85 - remSum
  s2 * w * w

def baseE3 (remSum prod : Nat) (dist : List Nat) : Nat :=
  sumRangeFrom (fun c2 =>
    if remSum - c2 < 43 then
      let w := prod * c2 - dotMin c2 9 dist
      w * w
    else 0) 1 (min 42 remSum)

def E2Fast : Nat := sumConv9 baseE2 2 WCT_VC 1 (1 :: List.replicate 8 0)
def E3Fast : Nat := sumConv9 baseE3 2 WCT_VC 1 (1 :: List.replicate 8 0)

def E3FastSlice (c0 : Nat) : Nat :=
  sumConv9 baseE3 1 (WCT_VC - c0) c0 (convWin c0 8 (1 :: List.replicate 8 0))

set_option maxRecDepth 20000 in private theorem eval_E0 : EVal 0 = 14074327977984 := rfl
set_option maxRecDepth 20000 in private theorem eval_E1 : EVal 1 = 4511965869223 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E2Fast : E2Fast = 854757898730 := rfl

set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_1 : E3FastSlice 1 = 70019490 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_2 : E3FastSlice 2 = 253720784 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_3 : E3FastSlice 3 = 515047948 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_4 : E3FastSlice 4 = 822694059 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_5 : E3FastSlice 5 = 1150133711 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_6 : E3FastSlice 6 = 1475529463 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_7 : E3FastSlice 7 = 1781510785 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_8 : E3FastSlice 8 = 2054824014 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_9 : E3FastSlice 9 = 2285851788 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_10 : E3FastSlice 10 = 2468000382 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_11 : E3FastSlice 11 = 2597284624 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_12 : E3FastSlice 12 = 2674387935 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_13 : E3FastSlice 13 = 2701935967 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_14 : E3FastSlice 14 = 2683987308 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_15 : E3FastSlice 15 = 2625595677 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_16 : E3FastSlice 16 = 2532437757 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_17 : E3FastSlice 17 = 2410501038 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_18 : E3FastSlice 18 = 2265826266 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_19 : E3FastSlice 19 = 2104299318 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_20 : E3FastSlice 20 = 1931487547 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_21 : E3FastSlice 21 = 1752515865 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_22 : E3FastSlice 22 = 1571978056 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_23 : E3FastSlice 23 = 1393879035 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_24 : E3FastSlice 24 = 1221603993 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_25 : E3FastSlice 25 = 1057910592 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_26 : E3FastSlice 26 = 904940598 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_27 : E3FastSlice 27 = 764247564 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_28 : E3FastSlice 28 = 636837399 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_29 : E3FastSlice 29 = 523218883 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_30 : E3FastSlice 30 = 423461412 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_31 : E3FastSlice 31 = 337257481 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_32 : E3FastSlice 32 = 263987637 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_33 : E3FastSlice 33 = 202785858 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_34 : E3FastSlice 34 = 152603538 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_35 : E3FastSlice 35 = 112270482 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_36 : E3FastSlice 36 = 80551537 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_37 : E3FastSlice 37 = 56197707 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_38 : E3FastSlice 38 = 37990822 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_39 : E3FastSlice 39 = 24781053 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_40 : E3FastSlice 40 = 15516787 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_41 : E3FastSlice 41 = 9266598 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in private theorem eval_E3Fast_42 : E3FastSlice 42 = 5233272 := rfl

private theorem sumConv9_succ_eq (baseFn : Nat → Nat → List Nat → Nat)
    (k remSum prod : Nat) (dist : List Nat) :
    sumConv9 baseFn (k + 1) remSum prod dist =
      sumRangeFrom (fun c =>
        sumConv9 baseFn k (remSum - c) (prod * c) (convWin c 8 dist)) 1 (min 42 remSum) := rfl

private theorem sumRangeFrom_congr (f g : Nat → Nat) (h : ∀ x, f x = g x) :
    ∀ lo n, sumRangeFrom f lo n = sumRangeFrom g lo n
  | _, 0 => rfl
  | lo, n + 1 => by simp only [sumRangeFrom, h lo, sumRangeFrom_congr f g h (lo + 1) n]

private theorem sumRangeFrom_42 (f : Nat → Nat) :
    sumRangeFrom f 1 42 =
      f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 +
      (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 +
      (f 13 + (f 14 + (f 15 + (f 16 + (f 17 + (f 18 +
      (f 19 + (f 20 + (f 21 + (f 22 + (f 23 + (f 24 +
      (f 25 + (f 26 + (f 27 + (f 28 + (f 29 + (f 30 +
      (f 31 + (f 32 + (f 33 + (f 34 + (f 35 + (f 36 +
      (f 37 + (f 38 + (f 39 + (f 40 + (f 41 + (f 42 +
      0))))))))))))))))))))))))))))))))))))))))) := rfl

private theorem E3Fast_eq_sumRangeFrom : E3Fast = sumRangeFrom E3FastSlice 1 42 := by
  unfold E3Fast
  rw [sumConv9_succ_eq, show min 42 WCT_VC = 42 by decide]
  exact sumRangeFrom_congr _ E3FastSlice (fun c => by unfold E3FastSlice; rw [Nat.one_mul]) 1 42

private theorem eval_E3Fast : E3Fast = 48954112030 := by
  rw [E3Fast_eq_sumRangeFrom, sumRangeFrom_42,
    eval_E3Fast_1, eval_E3Fast_2, eval_E3Fast_3, eval_E3Fast_4, eval_E3Fast_5, eval_E3Fast_6,
    eval_E3Fast_7, eval_E3Fast_8, eval_E3Fast_9, eval_E3Fast_10, eval_E3Fast_11, eval_E3Fast_12,
    eval_E3Fast_13, eval_E3Fast_14, eval_E3Fast_15, eval_E3Fast_16, eval_E3Fast_17, eval_E3Fast_18,
    eval_E3Fast_19, eval_E3Fast_20, eval_E3Fast_21, eval_E3Fast_22, eval_E3Fast_23, eval_E3Fast_24,
    eval_E3Fast_25, eval_E3Fast_26, eval_E3Fast_27, eval_E3Fast_28, eval_E3Fast_29, eval_E3Fast_30,
    eval_E3Fast_31, eval_E3Fast_32, eval_E3Fast_33, eval_E3Fast_34, eval_E3Fast_35, eval_E3Fast_36,
    eval_E3Fast_37, eval_E3Fast_38, eval_E3Fast_39, eval_E3Fast_40, eval_E3Fast_41, eval_E3Fast_42]

/-! ### Prefix-Constrained Counts and Specification of `sumEFast` -/

def prefixCount : (k : Nat) → (Fin k → Fin 43) → Nat → Nat
  | 0, _, a => if a = 0 then 1 else 0
  | k + 1, cs, a => convSpec (cs (Fin.last k)).val (prefixCount k (fun i => cs i.castSucc)) a

theorem card_prefix_eq : ∀ (k : Nat) (cs : Fin k → Fin 43) (a : Nat),
    (Finset.univ.filter fun u : Fin k → Fin 43 =>
      (∀ i : Fin k, (u i).val < (cs i).val) ∧ ∑ i : Fin k, (u i).val = a).card =
      prefixCount k cs a := by
  intro k
  induction k with
  | zero =>
    intro cs a
    cases a <;> simp [prefixCount]
  | succ k ih =>
    intro cs a
    simp only [prefixCount, convSpec]
    let lastVal : (Fin (k + 1) → Fin 43) → Nat := fun u => (u (Fin.last k)).val
    have hmaps : ∀ u ∈ Finset.univ.filter (fun u : Fin (k + 1) → Fin 43 =>
        (∀ i : Fin (k + 1), (u i).val < (cs i).val) ∧ ∑ i : Fin (k + 1), (u i).val = a),
        lastVal u ∈ Finset.range (cs (Fin.last k)).val := by
      intro u hu
      exact Finset.mem_range.mpr ((Finset.mem_filter.mp hu).2.1 (Fin.last k))
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro d hd
    have hdc : d < (cs (Fin.last k)).val := Finset.mem_range.mp hd
    have hd43 : d < 43 := lt_trans hdc (cs (Fin.last k)).isLt
    by_cases hda : d ≤ a
    · simp only [hda, ↓reduceIte, ← ih (fun i => cs i.castSucc) (a - d)]
      apply Finset.card_bij (fun (u : Fin (k + 1) → Fin 43) _ => fun i : Fin k => u i.castSucc)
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
        refine ⟨Fin.snoc v ⟨d, hd43⟩, ?_, ?_⟩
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

theorem prefixCount_zero_of_exists_zero : ∀ (k : Nat) (cs : Fin k → Fin 43) (a : Nat),
    (∃ i : Fin k, (cs i).val = 0) → prefixCount k cs a = 0 := by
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

def wConstrained (k : Nat) (cs : Fin k → Fin 43) : Nat :=
  ∑ a ∈ Finset.range (WCT_VC + 1), prefixCount k cs a * dpBounded WCT_WC (4 - k) (WCT_VC - a)

theorem card_constrained_wct (k : Nat) (hk : k ≤ 4) (cs : Fin k → Fin 43) :
    (Finset.univ.filter fun u : WctDigits =>
      wctSum u = WCT_VC ∧ ∀ i : Fin k, (u ⟨i.val, by omega⟩).val < (cs i).val).card =
      wConstrained k cs := by
  unfold wConstrained
  let preSum : WctDigits → Nat := fun u => ∑ i : Fin k, (u ⟨i.val, by omega⟩).val
  have hsplit : ∀ u : WctDigits,
      wctSum u = preSum u + ∑ j : Fin (4 - k), (u ⟨k + j.val, by omega⟩).val := by
    intro u
    unfold wctSum preSum
    have h4 : (4 : Nat) = k + (4 - k) := by omega
    let g : Nat → Nat := fun i => if h : i < 4 then (u ⟨i, h⟩).val else 0
    have hl : (∑ i : Fin 4, (u i).val) = ∑ i ∈ Finset.range 4, g i := by
      have h1 : (∑ i : Fin 4, (u i).val) = ∑ i : Fin 4, g i.val :=
        Finset.sum_congr rfl (fun i _ => by simp [g])
      rw [h1, Fin.sum_univ_eq_sum_range]
    have hp : (∑ i : Fin k, (u ⟨i.val, by omega⟩).val) = ∑ i ∈ Finset.range k, g i := by
      have h1 : (∑ i : Fin k, (u ⟨i.val, by omega⟩).val) = ∑ i : Fin k, g i.val :=
        Finset.sum_congr rfl (fun i _ => by simp [g, show i.val < 4 by omega])
      rw [h1, Fin.sum_univ_eq_sum_range]
    have hs : (∑ j : Fin (4 - k), (u ⟨k + j.val, by omega⟩).val) =
        ∑ j ∈ Finset.range (4 - k), g (k + j) := by
      have h1 : (∑ j : Fin (4 - k), (u ⟨k + j.val, by omega⟩).val) = ∑ j : Fin (4 - k), g (k + j.val) :=
        Finset.sum_congr rfl (fun j _ => by simp [g, show k + j.val < 4 by omega])
      rw [h1, Fin.sum_univ_eq_sum_range (fun j => g (k + j)) (4 - k)]
    rw [hl, hp, hs, ← Finset.sum_range_add, ← h4]
  have hmaps : ∀ u ∈ Finset.univ.filter (fun u : WctDigits =>
      wctSum u = WCT_VC ∧ ∀ i : Fin k, (u ⟨i.val, by omega⟩).val < (cs i).val),
      preSum u ∈ Finset.range (WCT_VC + 1) := by
    intro u hu
    have hsu := (Finset.mem_filter.mp hu).2.1
    have hsp := hsplit u
    exact Finset.mem_range.mpr (by omega)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro a ha
  have haLe : a ≤ WCT_VC := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hdp43 : dpBounded WCT_WC (4 - k) (WCT_VC - a) = dpBounded 43 (4 - k) (WCT_VC - a) := rfl
  rw [hdp43, ← card_prefix_eq k cs a, ← card_fin_sum_eq 43 (by decide) (4 - k) (WCT_VC - a),
      ← Finset.card_product]
  apply Finset.card_bij (fun u _ =>
      (fun i : Fin k => u ⟨i.val, by omega⟩, fun j : Fin (4 - k) => u ⟨k + j.val, by omega⟩))
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hu ⊢
    have hsp := hsplit u
    exact ⟨⟨hu.1.2, hu.2⟩, by omega⟩
  · intro u1 _ u2 _ heq
    funext i
    by_cases hlt : i.val < k
    · exact congrFun (congrArg Prod.fst heq) ⟨i.val, hlt⟩
    · have hj : i.val - k < 4 - k := by omega
      have h := congrFun (congrArg Prod.snd heq) ⟨i.val - k, hj⟩
      simpa [show k + (i.val - k) = i.val by omega] using h
  · intro p hp
    rcases p with ⟨u1, u2⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    let u : WctDigits := fun i =>
      if h : i.val < k then u1 ⟨i.val, h⟩ else u2 ⟨i.val - k, by omega⟩
    refine ⟨u, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hpre : preSum u = a := by
        unfold preSum
        have heq : (∑ i : Fin k, (u ⟨i.val, by omega⟩).val) = ∑ i : Fin k, (u1 i).val :=
          Finset.sum_congr rfl (fun i _ => by simp [u, i.isLt])
        rw [heq]; exact hp.1.2
      have hsuf : (∑ j : Fin (4 - k), (u ⟨k + j.val, by omega⟩).val) = WCT_VC - a := by
        have heq : (∑ j : Fin (4 - k), (u ⟨k + j.val, by omega⟩).val) = ∑ j : Fin (4 - k), (u2 j).val :=
          Finset.sum_congr rfl (fun j _ => by simp [u, show ¬ (k + j.val < k) by omega])
        rw [heq]; exact hp.2
      have hsp := hsplit u
      refine ⟨⟨by omega, fun i => by simp [u, i.isLt]; exact hp.1.1 i⟩, hpre⟩
    · apply Prod.ext
      · funext i; simp [u, i.isLt]
      · funext j; simp [u, show ¬ (k + j.val < k) by omega]

/-- The finite set of all valid WCT digit vectors (`L_c = 4, w_c = 43, sum = 51`, card = 24,144). -/
def validWct : Finset WctDigits :=
  Finset.univ.filter fun u : WctDigits => wctSum u = WCT_VC

theorem mem_validWct {u : WctDigits} : u ∈ validWct ↔ wctSum u = WCT_VC := by
  simp [validWct]

/-- Exact triple count with the first `k` coordinates violating dominance (`t1_i < t3_i ∧ t2_i < t3_i`). -/
def ECard (k : Nat) : Nat :=
  ∑ t3 ∈ validWct,
    (validWct.filter fun t1 => ∀ i : Fin 4, i.val < k → (t1 i).val < (t3 i).val).card *
    (validWct.filter fun t2 => ∀ i : Fin 4, i.val < k → (t2 i).val < (t3 i).val).card

theorem ECard_four : ECard 4 = 0 := by
  unfold ECard
  apply Finset.sum_eq_zero; intro t3 ht3
  have h3 : wctSum t3 = WCT_VC := mem_validWct.mp ht3
  have hempty : (validWct.filter fun t1 => ∀ i : Fin 4, i.val < 4 → (t1 i).val < (t3 i).val).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t1 ht1 hlt
    have h1 : wctSum t1 = WCT_VC := mem_validWct.mp ht1
    have hsumLt : ∑ i : Fin 4, (t1 i).val < ∑ i : Fin 4, (t3 i).val :=
      Finset.sum_lt_sum (fun i _ => le_of_lt (hlt i i.isLt)) ⟨0, Finset.mem_univ 0, hlt 0 (by decide)⟩
    unfold wctSum at h1 h3
    omega
  rw [hempty, zero_mul]

theorem ECard_eq_sum_prefix (k : Nat) (hk : k ≤ 4) :
    ECard k = ∑ cs : Fin k → Fin 43,
      (if ∑ i : Fin k, (cs i).val ≤ WCT_VC then
        dpBounded WCT_WC (4 - k) (WCT_VC - ∑ i : Fin k, (cs i).val) *
          wConstrained k cs * wConstrained k cs
       else 0) := by
  unfold ECard
  let getPre : WctDigits → (Fin k → Fin 43) := fun t3 i => t3 ⟨i.val, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := getPre) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro cs _
  have htermEq : ∀ t3 ∈ validWct.filter (fun u => getPre u = cs),
      (validWct.filter fun t1 => ∀ i : Fin 4, i.val < k → (t1 i).val < (t3 i).val).card = wConstrained k cs := by
    intro t3 ht3
    have hpre : ∀ i : Fin k, t3 ⟨i.val, by omega⟩ = cs i := fun i => congrFun (Finset.mem_filter.mp ht3).2 i
    rw [← card_constrained_wct k hk cs]
    apply congrArg Finset.card; ext t1
    simp only [validWct, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, hlt⟩; exact ⟨h1, fun i => by rw [← hpre i]; exact hlt ⟨i.val, by omega⟩ i.isLt⟩
    · rintro ⟨h1, hlt⟩; exact ⟨h1, fun i hi => by have := hlt ⟨i.val, hi⟩; rw [← hpre ⟨i.val, hi⟩] at this; exact this⟩
  have hsumConst : (∑ t3 ∈ validWct.filter (fun u => getPre u = cs),
      (validWct.filter fun t1 => ∀ i : Fin 4, i.val < k → (t1 i).val < (t3 i).val).card *
      (validWct.filter fun t2 => ∀ i : Fin 4, i.val < k → (t2 i).val < (t3 i).val).card) =
      (validWct.filter (fun u => getPre u = cs)).card * (wConstrained k cs * wConstrained k cs) := by
    have hcongr : ∀ t3 ∈ validWct.filter (fun u => getPre u = cs),
        (validWct.filter fun t1 => ∀ i : Fin 4, i.val < k → (t1 i).val < (t3 i).val).card *
        (validWct.filter fun t2 => ∀ i : Fin 4, i.val < k → (t2 i).val < (t3 i).val).card =
        wConstrained k cs * wConstrained k cs := fun t3 ht3 => by rw [htermEq t3 ht3]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
  rw [hsumConst, ← mul_assoc]
  have hsplit3 : ∀ u : WctDigits, (∀ i : Fin k, u ⟨i.val, by omega⟩ = cs i) →
      wctSum u = (∑ i : Fin k, (cs i).val) + ∑ j : Fin (4 - k), (u ⟨k + j.val, by omega⟩).val := by
    intro u hu
    unfold wctSum
    let g : Nat → Nat := fun i => if h : i < 4 then (u ⟨i, h⟩).val else 0
    have hl : (∑ i : Fin 4, (u i).val) = ∑ i ∈ Finset.range 4, g i := by
      have h1 : (∑ i : Fin 4, (u i).val) = ∑ i : Fin 4, g i.val :=
        Finset.sum_congr rfl (fun i _ => by simp [g])
      rw [h1, Fin.sum_univ_eq_sum_range]
    have hp : (∑ i : Fin k, (cs i).val) = ∑ i ∈ Finset.range k, g i := by
      have h1 : (∑ i : Fin k, (cs i).val) = ∑ i : Fin k, g i.val :=
        Finset.sum_congr rfl (fun i _ => by simp [g, show i.val < 4 by omega, hu i])
      rw [h1, Fin.sum_univ_eq_sum_range]
    have hs : (∑ j : Fin (4 - k), (u ⟨k + j.val, by omega⟩).val) =
        ∑ j ∈ Finset.range (4 - k), g (k + j) := by
      have h1 : (∑ j : Fin (4 - k), (u ⟨k + j.val, by omega⟩).val) = ∑ j : Fin (4 - k), g (k + j.val) :=
        Finset.sum_congr rfl (fun j _ => by simp [g, show k + j.val < 4 by omega])
      rw [h1, Fin.sum_univ_eq_sum_range (fun j => g (k + j)) (4 - k)]
    have h4 : (4 : Nat) = k + (4 - k) := by omega
    rw [hl, hp, hs, ← Finset.sum_range_add, ← h4]
  by_cases hsum : ∑ i : Fin k, (cs i).val ≤ WCT_VC
  · rw [if_pos hsum]
    congr 2
    have hdp43 : dpBounded WCT_WC (4 - k) (WCT_VC - ∑ i : Fin k, (cs i).val) =
        dpBounded 43 (4 - k) (WCT_VC - ∑ i : Fin k, (cs i).val) := rfl
    rw [hdp43, ← card_fin_sum_eq 43 (by decide) (4 - k) (WCT_VC - ∑ i : Fin k, (cs i).val)]
    apply Finset.card_bij (fun u _ => fun j : Fin (4 - k) => u ⟨k + j.val, by omega⟩)
    · intro u hu
      simp only [validWct, Finset.mem_filter, Finset.mem_univ, true_and, getPre] at hu ⊢
      have hsp := hsplit3 u (fun i => congrFun hu.2 i)
      omega
    · intro u1 hu1 u2 hu2 heq
      simp only [validWct, Finset.mem_filter, Finset.mem_univ, true_and, getPre] at hu1 hu2
      funext i
      by_cases hlt : i.val < k
      · exact (congrFun hu1.2 ⟨i.val, hlt⟩).trans (congrFun hu2.2 ⟨i.val, hlt⟩).symm
      · have h := congrFun heq ⟨i.val - k, by omega⟩
        simpa [show k + (i.val - k) = i.val by omega] using h
    · intro suf hsuf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsuf
      let u : WctDigits := fun i => if h : i.val < k then cs ⟨i.val, h⟩ else suf ⟨i.val - k, by omega⟩
      have hpre : ∀ i : Fin k, u ⟨i.val, by omega⟩ = cs i := fun i => by simp [u, i.isLt]
      refine ⟨u, ?_, by funext j; simp [u, show ¬ (k + j.val < k) by omega]⟩
      simp only [validWct, Finset.mem_filter, Finset.mem_univ, true_and, getPre]
      refine ⟨?_, funext hpre⟩
      rw [hsplit3 u hpre]
      have hs : (∑ j : Fin (4 - k), (u ⟨k + j.val, by omega⟩).val) = WCT_VC - ∑ i : Fin k, (cs i).val := by
        have heq : (∑ j : Fin (4 - k), (u ⟨k + j.val, by omega⟩).val) = ∑ j : Fin (4 - k), (suf j).val :=
          Finset.sum_congr rfl (fun j _ => by simp [u, show ¬ (k + j.val < k) by omega])
        rw [heq]; exact hsuf
      omega
  · rw [if_neg hsum]
    have hempty : (validWct.filter (fun u => getPre u = cs)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu hpre
      have h3 := mem_validWct.mp hu
      have hsp := hsplit3 u (fun i => congrFun hpre i)
      omega
    rw [hempty, zero_mul, zero_mul]

private theorem wConstrained_cast {m n : Nat} (h : m = n)
    (cs1 : Fin m → Fin 43) (cs2 : Fin n → Fin 43)
    (hagree : ∀ x : Fin m, cs1 x = cs2 ⟨x.val, by omega⟩) :
    wConstrained m cs1 = wConstrained n cs2 := by
  subst h
  have hfun : cs1 = cs2 := funext fun x => hagree x
  rw [hfun]

theorem sumEFast_spec (remCoords : Nat) (hrc : remCoords ≤ 4) :
    ∀ (kBase kRem : Nat) (csBase : Fin kBase → Fin 43) (dist : List Nat),
      kBase + kRem + remCoords = 4 →
      (∑ i : Fin kBase, (csBase i).val) ≤ WCT_VC →
      dist.length = WCT_VC + 1 →
      (∀ s ≤ WCT_VC, dist.getD s 0 = prefixCount kBase csBase s) →
      sumEFast (wctCntFast remCoords) (wctCntFast remCoords).reverse remCoords
          kRem (WCT_VC - ∑ i : Fin kBase, (csBase i).val) dist =
        ∑ csExt : Fin kRem → Fin 43,
          let cs : Fin (kBase + kRem) → Fin 43 := fun i =>
            if h : i.val < kBase then csBase ⟨i.val, h⟩ else csExt ⟨i.val - kBase, by omega⟩
          if ∑ i : Fin (kBase + kRem), (cs i).val ≤ WCT_VC then
            dpBounded WCT_WC remCoords (WCT_VC - ∑ i : Fin (kBase + kRem), (cs i).val) *
              wConstrained (kBase + kRem) cs * wConstrained (kBase + kRem) cs
          else 0 := by
  intro kBase kRem
  induction kRem generalizing kBase with
  | zero =>
    intro csBase dist htot hsum hlen hdist
    simp only [sumEFast, Nat.add_zero]
    rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin 43)
        (fun b _ hb => absurd (funext fun i => Fin.elim0 i) hb)
        (fun h => absurd (Finset.mem_univ _) h)]
    have hcsFun : (fun i : Fin kBase => if h : i.val < kBase then csBase ⟨i.val, h⟩ else
        (⟨i.val - kBase, by omega⟩ : Fin 0).elim0) = csBase :=
      funext fun i => by simp [i.isLt]
    have hcsSum : (∑ x : Fin kBase, (if h : x.val < kBase then csBase ⟨x.val, h⟩ else
        (⟨x.val - kBase, by omega⟩ : Fin 0).elim0).val) = ∑ i : Fin kBase, (csBase i).val :=
      Finset.sum_congr rfl (fun x _ => by simp [x.isLt])
    rw [hcsSum, if_pos hsum, hcsFun]
    have hdot : dotList dist (wctCntFast remCoords).reverse = wConstrained kBase csBase := by
      rw [dotList_eq_sum _ _ (by rw [hlen, List.length_reverse, wctCntFast_length]), hlen]
      unfold wConstrained
      apply Finset.sum_congr rfl
      intro a ha
      have haLe : a ≤ WCT_VC := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [hdist a haLe, getD_reverse_eq _ a (by rw [wctCntFast_length]; omega),
          wctCntFast_length, show WCT_VC + 1 - 1 - a = WCT_VC - a by omega,
          wctCntFast_spec remCoords (WCT_VC - a) (by omega), show 4 - kBase = remCoords by omega]
    rw [hdot, wctCntFast_spec remCoords _ (by omega)]
  | succ kRem ih =>
    intro csBase dist htot hsum hlen hdist
    set remSum := WCT_VC - ∑ i : Fin kBase, (csBase i).val
    unfold sumEFast
    have hsplitExt : ∀ (f : (Fin (kRem + 1) → Fin 43) → Nat),
        (∑ csExt : Fin (kRem + 1) → Fin 43, f csExt) =
          ∑ c : Fin 43, ∑ csTail : Fin kRem → Fin 43, f (Fin.cons c csTail) := by
      intro f
      rw [← Fintype.sum_prod_type']
      let eSplit : (Fin (kRem + 1) → Fin 43) ≃ Fin 43 × (Fin kRem → Fin 43) := {
        toFun := fun g => (g 0, fun j => g j.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun g => by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
        right_inv := fun p => Prod.ext (by simp) (by funext j; simp)
      }
      exact Fintype.sum_equiv eSplit _ _ (fun csExt => by
        dsimp only [eSplit, Equiv.coe_fn_mk]
        congr 1; funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp)
    by_cases hgt : remSum > 42 * (kRem + 1 + remCoords)
    · simp only [hgt, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero; intro csExt _
      set cs : Fin (kBase + (kRem + 1)) → Fin 43 := fun i =>
        if h : i.val < kBase then csBase ⟨i.val, h⟩ else csExt ⟨i.val - kBase, by omega⟩
      change (if ∑ i : Fin (kBase + (kRem + 1)), (cs i).val ≤ WCT_VC then
        dpBounded WCT_WC remCoords (WCT_VC - ∑ i : Fin (kBase + (kRem + 1)), (cs i).val) *
          wConstrained (kBase + (kRem + 1)) cs * wConstrained (kBase + (kRem + 1)) cs else 0) = 0
      by_cases hle : ∑ i : Fin (kBase + (kRem + 1)), (cs i).val ≤ WCT_VC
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
        have hextLe : ∑ j : Fin (kRem + 1), (csExt j).val ≤ 42 * (kRem + 1) := by
          calc ∑ j : Fin (kRem + 1), (csExt j).val
              ≤ ∑ _ : Fin (kRem + 1), 42 := Finset.sum_le_sum (fun j _ => by have := (csExt j).isLt; omega)
            _ = 42 * (kRem + 1) := by simp [Nat.mul_comm]
        rw [dpBounded_eq_zero_of_gt remCoords _ (by omega)]; simp
      · rw [if_neg hle]
    · simp only [hgt, ↓reduceIte, sumRangeFrom_eq_sum]
      rw [hsplitExt]
      let fc : Fin 43 → Nat := fun c =>
        ∑ csTail : Fin kRem → Fin 43,
          let cs : Fin (kBase + (kRem + 1)) → Fin 43 := fun i =>
            if h : i.val < kBase then csBase ⟨i.val, h⟩
            else (Fin.cons c csTail : Fin (kRem + 1) → Fin 43) ⟨i.val - kBase, by omega⟩
          if ∑ i : Fin (kBase + (kRem + 1)), (cs i).val ≤ WCT_VC then
            dpBounded WCT_WC remCoords (WCT_VC - ∑ i : Fin (kBase + (kRem + 1)), (cs i).val) *
              wConstrained (kBase + (kRem + 1)) cs * wConstrained (kBase + (kRem + 1)) cs
          else 0
      change _ = ∑ c : Fin 43, fc c
      have hfin43 : (∑ c : Fin 43, fc c) = ∑ c ∈ Finset.range 43, if hc : c < 43 then fc ⟨c, hc⟩ else 0 := by
        have h1 : (∑ c : Fin 43, fc c) = ∑ c : Fin 43, if hc : c.val < 43 then fc ⟨c.val, hc⟩ else 0 :=
          Finset.sum_congr rfl (fun c _ => by simp)
        rw [h1, Fin.sum_univ_eq_sum_range (fun c => if hc : c < 43 then fc ⟨c, hc⟩ else 0) 43]
      rw [hfin43, Finset.sum_range_succ']
      have hc0 : fc ⟨0, by decide⟩ = 0 := by
        dsimp only [fc]
        apply Finset.sum_eq_zero; intro csTail _
        split_ifs
        · have hw0 : wConstrained (kBase + (kRem + 1)) (fun i =>
              if h : i.val < kBase then csBase ⟨i.val, h⟩
              else (Fin.cons (⟨0, by decide⟩ : Fin 43) csTail : Fin (kRem + 1) → Fin 43) ⟨i.val - kBase, by omega⟩) = 0 := by
            unfold wConstrained
            apply Finset.sum_eq_zero; intro a _
            rw [prefixCount_zero_of_exists_zero _ _ a ⟨⟨kBase, by omega⟩, by simp⟩]; simp
          rw [hw0]; simp
        · rfl
      simp only [Nat.zero_lt_succ, ↓reduceDIte, hc0, Nat.add_zero]
      have hhiLe : min 42 remSum ≤ 42 := Nat.min_le_left 42 remSum
      conv_rhs => rw [show (42 : Nat) = min 42 remSum + (42 - min 42 remSum) by omega, Finset.sum_range_add]
      have htail0 : (∑ j ∈ Finset.range (42 - min 42 remSum),
          if hc : min 42 remSum + j + 1 < 43 then fc ⟨min 42 remSum + j + 1, hc⟩ else 0) = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        have hjLt : j < 42 - min 42 remSum := Finset.mem_range.mp hj
        split_ifs with hc
        · dsimp only [fc]
          apply Finset.sum_eq_zero; intro csTail _
          let cs : Fin (kBase + (kRem + 1)) → Fin 43 := fun i =>
            if h : i.val < kBase then csBase ⟨i.val, h⟩
            else (Fin.cons (⟨min 42 remSum + j + 1, hc⟩ : Fin 43) csTail : Fin (kRem + 1) → Fin 43) ⟨i.val - kBase, by omega⟩
          have hgtSum : ¬ (∑ i : Fin (kBase + (kRem + 1)), (cs i).val ≤ WCT_VC) := by
            have hge : (∑ i : Fin kBase, (csBase i).val) + (min 42 remSum + j + 1) ≤
                ∑ i : Fin (kBase + (kRem + 1)), (cs i).val := by
              let S : Finset (Fin (kBase + (kRem + 1))) := Finset.univ.filter (fun i => i.val ≤ kBase)
              have hle1 : ∑ i ∈ S, (cs i).val ≤ ∑ i : Fin (kBase + (kRem + 1)), (cs i).val :=
                Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
              have hS : ∑ i ∈ S, (cs i).val = (∑ i : Fin kBase, (csBase i).val) + (min 42 remSum + j + 1) := by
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
                have h1 : (cs ⟨kBase, by omega⟩).val = min 42 remSum + j + 1 := by simp [cs]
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
      have hiLt : i < min 42 remSum := Finset.mem_range.mp hi
      have hc43 : i + 1 < 43 := by omega
      have hcomm : 1 + i = i + 1 := by omega
      rw [dif_pos hc43, hcomm]
      dsimp only [fc]
      let csBase' : Fin (kBase + 1) → Fin 43 := Fin.snoc csBase ⟨i + 1, hc43⟩
      have hsumBase' : ∑ x : Fin (kBase + 1), (csBase' x).val = (∑ x : Fin kBase, (csBase x).val) + (i + 1) := by
        rw [Fin.sum_univ_castSucc]
        simp [csBase']
      have hconv := convWin_spec (i + 1) WCT_VC (by omega) dist (prefixCount kBase csBase) hdist
        (fun s hs => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl)
      have hdist' : ∀ s ≤ WCT_VC, (convWin (i + 1) WCT_VC dist).getD s 0 = prefixCount (kBase + 1) csBase' s := by
        intro s hs
        rw [hconv.2 s hs]
        have hfun : (fun x : Fin kBase => csBase' x.castSucc) = csBase :=
          funext fun x => by simp [csBase']
        simp only [prefixCount, hfun]
        simp [csBase']
      have hremEq : remSum - (i + 1) = WCT_VC - ∑ x : Fin (kBase + 1), (csBase' x).val := by
        rw [hsumBase']; omega
      rw [hremEq, ih (kBase + 1) csBase' (convWin (i + 1) WCT_VC dist) (by omega) (by omega) hconv.1 hdist']
      apply Finset.sum_congr rfl
      intro csTail _
      have hcast : kBase + 1 + kRem = kBase + (kRem + 1) := by omega
      let cs1 : Fin (kBase + 1 + kRem) → Fin 43 := fun x =>
        if h : x.val < kBase + 1 then csBase' ⟨x.val, h⟩ else csTail ⟨x.val - (kBase + 1), by omega⟩
      let cs2 : Fin (kBase + (kRem + 1)) → Fin 43 := fun x =>
        if h : x.val < kBase then csBase ⟨x.val, h⟩
        else (Fin.cons (⟨i + 1, hc43⟩ : Fin 43) csTail : Fin (kRem + 1) → Fin 43) ⟨x.val - kBase, by omega⟩
      have hcsAgree : ∀ (x : Fin (kBase + 1 + kRem)), cs1 x = cs2 ⟨x.val, by omega⟩ := by
        intro x
        dsimp only [cs1, cs2]
        by_cases h1 : x.val < kBase
        · have h2 : x.val < kBase + 1 := by omega
          simp only [h1, h2, ↓reduceDIte, csBase']
          change (Fin.snoc csBase (⟨i + 1, hc43⟩ : Fin 43) : Fin (kBase + 1) → Fin 43) (Fin.castSucc (⟨x.val, h1⟩ : Fin kBase)) = csBase ⟨x.val, h1⟩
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
      have hwEq : wConstrained (kBase + 1 + kRem) cs1 = wConstrained (kBase + (kRem + 1)) cs2 :=
        wConstrained_cast hcast cs1 cs2 hcsAgree
      change (if ∑ x : Fin (kBase + 1 + kRem), (cs1 x).val ≤ WCT_VC then
        dpBounded WCT_WC remCoords (WCT_VC - ∑ x : Fin (kBase + 1 + kRem), (cs1 x).val) *
          wConstrained (kBase + 1 + kRem) cs1 * wConstrained (kBase + 1 + kRem) cs1 else 0) =
        (if ∑ x : Fin (kBase + (kRem + 1)), (cs2 x).val ≤ WCT_VC then
        dpBounded WCT_WC remCoords (WCT_VC - ∑ x : Fin (kBase + (kRem + 1)), (cs2 x).val) *
          wConstrained (kBase + (kRem + 1)) cs2 * wConstrained (kBase + (kRem + 1)) cs2 else 0)
      rw [hsumEq, hwEq]

theorem ECard_eq_EVal (k : Nat) (hk : k ≤ 3) : ECard k = EVal k := by
  rw [ECard_eq_sum_prefix k (by omega)]
  unfold EVal
  have hspec := sumEFast_spec (4 - k) (by omega) 0 k Fin.elim0 (1 :: List.replicate WCT_VC 0)
    (by omega) (by simp) (by simp) (fun s hs => by
      cases s with
      | zero => rfl
      | succ s' => simp [prefixCount, List.getD_eq_getElem?_getD, show s' < WCT_VC by omega])
  simp only [Fin.sum_univ_zero, Nat.sub_zero] at hspec
  rw [hspec]
  refine Finset.sum_bij (fun cs _ => cs) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => h) (fun cs _ => ⟨cs, Finset.mem_univ _, rfl⟩) (fun cs _ => ?_)
  have hEq : (fun i : Fin (0 + k) => if h : i.val < 0 then Fin.elim0 ⟨i.val, h⟩ else cs ⟨i.val, by omega⟩) =
      (fun i : Fin (0 + k) => cs ⟨i.val, by omega⟩) := by funext i; simp
  have hsum : (∑ i : Fin (0 + k), (if h : i.val < 0 then Fin.elim0 ⟨i.val, h⟩ else cs ⟨i.val, by omega⟩).val) =
      ∑ i : Fin k, (cs i).val := by
    have h1 : (∑ i : Fin (0 + k), (if h : i.val < 0 then Fin.elim0 ⟨i.val, h⟩ else cs ⟨i.val, by omega⟩).val) =
        ∑ i : Fin (0 + k), (cs ⟨i.val, by omega⟩).val :=
      Finset.sum_congr rfl (fun i _ => by simp)
    rw [h1]
    exact Finset.sum_bij (fun i _ => (⟨i.val, by omega⟩ : Fin k)) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by injection h))
      (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
  have hw : wConstrained (0 + k) (fun i : Fin (0 + k) => if h : i.val < 0 then Fin.elim0 ⟨i.val, h⟩ else cs ⟨i.val, by omega⟩) =
      wConstrained k cs := by
    rw [hEq, ← card_constrained_wct (0 + k) (by omega), ← card_constrained_wct k (by omega)]
    apply congrArg Finset.card; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨hs, hlt⟩ <;> refine ⟨hs, fun i => ?_⟩
    · exact hlt ⟨i.val, by omega⟩
    · exact hlt ⟨i.val, by omega⟩
  rw [hsum, hw]

/-! ### Fast Closed-Form Evaluators for `ECard 2` and `ECard 3` (`E2Fast`, `E3Fast`) -/

private theorem card_box_eq_prod (k : Nat) (cs : Fin k → Fin 43) :
    (Finset.univ.filter fun u : Fin k → Fin 43 => ∀ i : Fin k, (u i).val < (cs i).val).card =
      ∏ i : Fin k, (cs i).val := by
  rw [← Fintype.card_subtype]
  let e : {u : Fin k → Fin 43 // ∀ i : Fin k, (u i).val < (cs i).val} ≃
      ((i : Fin k) → Fin (cs i).val) := {
    toFun := fun ⟨u, hu⟩ i => ⟨(u i).val, hu i⟩
    invFun := fun f => ⟨fun i => ⟨(f i).val, lt_trans (f i).isLt (cs i).isLt⟩, fun i => (f i).isLt⟩
    left_inv := fun ⟨u, _⟩ => by apply Subtype.ext; funext i; apply Fin.ext; rfl
    right_inv := fun f => by funext i; apply Fin.ext; rfl
  }
  rw [Fintype.card_congr e, Fintype.card_pi]
  simp

private theorem sum_prefixCount_eq_prod (k : Nat) (cs : Fin k → Fin 43)
    (hsum : ∑ i : Fin k, (cs i).val ≤ WCT_VC) :
    (∑ a ∈ Finset.range (WCT_VC + 1), prefixCount k cs a) = ∏ i : Fin k, (cs i).val := by
  let S : Finset (Fin k → Fin 43) :=
    Finset.univ.filter fun u : Fin k → Fin 43 => ∀ i : Fin k, (u i).val < (cs i).val
  have hmaps : ∀ u ∈ S, (∑ i : Fin k, (u i).val) ∈ Finset.range (WCT_VC + 1) := by
    intro u hu
    have hlt := (Finset.mem_filter.mp hu).2
    have hle : ∑ i : Fin k, (u i).val ≤ ∑ i : Fin k, (cs i).val :=
      Finset.sum_le_sum (fun i _ => le_of_lt (hlt i))
    exact Finset.mem_range.mpr (by omega)
  rw [← card_box_eq_prod k cs, Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl; intro a _
  rw [← card_prefix_eq k cs a]
  congr 1; ext u; simp [S]

private theorem two_mul_sum_a_prefixCount (k : Nat) (cs : Fin k → Fin 43)
    (hpos : ∀ i : Fin k, 1 ≤ (cs i).val) (hsum : ∑ i : Fin k, (cs i).val ≤ WCT_VC) :
    2 * (∑ a ∈ Finset.range (WCT_VC + 1), a * prefixCount k cs a) =
      (∏ i : Fin k, (cs i).val) * ((∑ i : Fin k, (cs i).val) - k) := by
  let S : Finset (Fin k → Fin 43) :=
    Finset.univ.filter fun u : Fin k → Fin 43 => ∀ i : Fin k, (u i).val < (cs i).val
  have hmaps : ∀ u ∈ S, (∑ i : Fin k, (u i).val) ∈ Finset.range (WCT_VC + 1) := by
    intro u hu
    have hlt := (Finset.mem_filter.mp hu).2
    have hle : ∑ i : Fin k, (u i).val ≤ ∑ i : Fin k, (cs i).val :=
      Finset.sum_le_sum (fun i _ => le_of_lt (hlt i))
    exact Finset.mem_range.mpr (by omega)
  have hfib : (∑ a ∈ Finset.range (WCT_VC + 1), a * prefixCount k cs a) =
      ∑ u ∈ S, ∑ i : Fin k, (u i).val := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl; intro a _
    have hconst : (∑ u ∈ S.filter (fun u => ∑ i : Fin k, (u i).val = a), ∑ i : Fin k, (u i).val) =
        ∑ _ ∈ S.filter (fun u => ∑ i : Fin k, (u i).val = a), a :=
      Finset.sum_congr rfl (fun u hu => (Finset.mem_filter.mp hu).2)
    rw [hconst, Finset.sum_const, smul_eq_mul, Nat.mul_comm, ← card_prefix_eq k cs a]
    congr 2; ext u; simp [S]
  rw [hfib]
  let flip : (Fin k → Fin 43) → (Fin k → Fin 43) := fun u i =>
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

private theorem dpBounded_one_val (s : Nat) (hs : s ≤ WCT_VC) :
    dpBounded WCT_WC 1 s = if s < 43 then 1 else 0 := by
  rw [← wctCntFast_spec 1 s hs]
  simp only [WCT_VC] at hs
  interval_cases s <;> rfl

private theorem dpBounded_two_val (s : Nat) (hs : s ≤ WCT_VC) :
    dpBounded WCT_WC 2 s = if s < 43 then s + 1 else 85 - s := by
  rw [← wctCntFast_spec 2 s hs]
  simp only [WCT_VC] at hs
  interval_cases s <;> rfl

private theorem wConstrained_three (cs : Fin 3 → Fin 43)
    (hsum : ∑ i : Fin 3, (cs i).val ≤ WCT_VC) :
    wConstrained 3 cs =
      (∏ i : Fin 3, (cs i).val) - ∑ a ∈ Finset.range 9, prefixCount 3 cs a := by
  unfold wConstrained
  have hsplit : (∑ a ∈ Finset.range (WCT_VC + 1), prefixCount 3 cs a * dpBounded WCT_WC (4 - 3) (WCT_VC - a)) +
      (∑ a ∈ Finset.range 9, prefixCount 3 cs a) =
      ∑ a ∈ Finset.range (WCT_VC + 1), prefixCount 3 cs a := by
    have h9 : (∑ a ∈ Finset.range 9, prefixCount 3 cs a) =
        ∑ a ∈ Finset.range (WCT_VC + 1), if a < 9 then prefixCount 3 cs a else 0 := by
      have hr : WCT_VC + 1 = 9 + (WCT_VC + 1 - 9) := by simp [WCT_VC]
      rw [hr, Finset.sum_range_add]
      have hhi : (∑ j ∈ Finset.range (WCT_VC + 1 - 9), if 9 + j < 9 then prefixCount 3 cs (9 + j) else 0) = 0 :=
        Finset.sum_eq_zero (fun j _ => by simp)
      rw [hhi, Nat.add_zero]
      apply Finset.sum_congr rfl; intro a ha
      rw [if_pos (Finset.mem_range.mp ha)]
    rw [h9, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a ha
    have haLe : a ≤ WCT_VC := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hdp := dpBounded_one_val (WCT_VC - a) (by omega)
    change prefixCount 3 cs a * dpBounded WCT_WC 1 (WCT_VC - a) +
      (if a < 9 then prefixCount 3 cs a else 0) = prefixCount 3 cs a
    rw [hdp]
    simp only [WCT_VC] at haLe ⊢
    by_cases hlt : a < 9
    · have hge : ¬ (51 - a < 43) := by omega
      simp [hlt, hge]
    · have hlt2 : 51 - a < 43 := by omega
      simp [hlt, hlt2]
  rw [sum_prefixCount_eq_prod 3 cs hsum] at hsplit
  omega

private theorem wConstrained_two (cs : Fin 2 → Fin 43)
    (hpos : ∀ i : Fin 2, 1 ≤ (cs i).val) (hsum : ∑ i : Fin 2, (cs i).val ≤ WCT_VC) :
    wConstrained 2 cs =
      ((∏ i : Fin 2, (cs i).val) * (55 + (WCT_VC - ∑ i : Fin 2, (cs i).val)) -
        4 * ∑ a ∈ Finset.range 9, prefixCount 2 cs a * min 9 (9 - a)) / 2 := by
  unfold wConstrained
  have hrel : ∀ a ∈ Finset.range (WCT_VC + 1),
      prefixCount 2 cs a * dpBounded WCT_WC (4 - 2) (WCT_VC - a) +
        (if a < 9 then (18 - 2 * a) * prefixCount 2 cs a else 0) +
        a * prefixCount 2 cs a = 52 * prefixCount 2 cs a := by
    intro a ha
    have haLe : a ≤ WCT_VC := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hdp := dpBounded_two_val (WCT_VC - a) (by omega)
    change prefixCount 2 cs a * dpBounded WCT_WC 2 (WCT_VC - a) +
      (if a < 9 then (18 - 2 * a) * prefixCount 2 cs a else 0) +
      a * prefixCount 2 cs a = 52 * prefixCount 2 cs a
    rw [hdp]
    simp only [WCT_VC] at haLe ⊢
    by_cases hlt : a < 9
    · have hge : ¬ (51 - a < 43) := by omega
      simp only [hlt, hge, ↓reduceIte]
      have hcoe : (85 - (51 - a)) + (18 - 2 * a) + a = 52 := by omega
      calc prefixCount 2 cs a * (85 - (51 - a)) + (18 - 2 * a) * prefixCount 2 cs a + a * prefixCount 2 cs a
          = ((85 - (51 - a)) + (18 - 2 * a) + a) * prefixCount 2 cs a := by ring
        _ = 52 * prefixCount 2 cs a := by rw [hcoe]
    · have hlt2 : 51 - a < 43 := by omega
      simp only [hlt, hlt2, ↓reduceIte, Nat.add_zero]
      have hcoe : (51 - a + 1) + a = 52 := by omega
      calc prefixCount 2 cs a * (51 - a + 1) + a * prefixCount 2 cs a
          = ((51 - a + 1) + a) * prefixCount 2 cs a := by ring
        _ = 52 * prefixCount 2 cs a := by rw [hcoe]
  have hsumEq := Finset.sum_congr rfl hrel
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_prefixCount_eq_prod 2 cs hsum] at hsumEq
  have hcorr : (∑ a ∈ Finset.range (WCT_VC + 1), if a < 9 then (18 - 2 * a) * prefixCount 2 cs a else 0) =
      2 * ∑ a ∈ Finset.range 9, prefixCount 2 cs a * min 9 (9 - a) := by
    have hr : WCT_VC + 1 = 9 + (WCT_VC + 1 - 9) := by simp [WCT_VC]
    rw [hr, Finset.sum_range_add]
    have hhi : (∑ j ∈ Finset.range (WCT_VC + 1 - 9),
        if 9 + j < 9 then (18 - 2 * (9 + j)) * prefixCount 2 cs (9 + j) else 0) = 0 :=
      Finset.sum_eq_zero (fun j _ => by simp)
    rw [hhi, Nat.add_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a ha
    have ha9 : a < 9 := Finset.mem_range.mp ha
    rw [if_pos ha9, Nat.min_eq_right (by omega : 9 - a ≤ 9)]
    have h18 : 18 - 2 * a = 2 * (9 - a) := by omega
    rw [h18]; ring
  rw [hcorr] at hsumEq
  have h2 := two_mul_sum_a_prefixCount 2 cs hpos hsum
  have hge2 : 2 ≤ ∑ i : Fin 2, (cs i).val := by
    calc 2 = ∑ _ : Fin 2, (1 : Nat) := by simp
      _ ≤ ∑ i : Fin 2, (cs i).val := Finset.sum_le_sum (fun i _ => hpos i)
  have hmul : (∏ i : Fin 2, (cs i).val) * (55 + (WCT_VC - ∑ i : Fin 2, (cs i).val)) =
      2 * (52 * ∏ i : Fin 2, (cs i).val) -
        (∏ i : Fin 2, (cs i).val) * ((∑ i : Fin 2, (cs i).val) - 2) := by
    have h1 : 55 + (WCT_VC - ∑ i : Fin 2, (cs i).val) + ((∑ i : Fin 2, (cs i).val) - 2) = 104 := by
      simp only [WCT_VC] at hsum ⊢; omega
    have h2' : (∏ i : Fin 2, (cs i).val) * (55 + (WCT_VC - ∑ i : Fin 2, (cs i).val)) +
        (∏ i : Fin 2, (cs i).val) * ((∑ i : Fin 2, (cs i).val) - 2) =
        2 * (52 * ∏ i : Fin 2, (cs i).val) := by
      calc _ = (∏ i : Fin 2, (cs i).val) *
                 (55 + (WCT_VC - ∑ i : Fin 2, (cs i).val) + ((∑ i : Fin 2, (cs i).val) - 2)) := by ring
        _ = (∏ i : Fin 2, (cs i).val) * 104 := by rw [h1]
        _ = 2 * (52 * ∏ i : Fin 2, (cs i).val) := by ring
    omega
  rw [hmul, ← h2]
  have h2eq : 2 * (∑ a ∈ Finset.range (WCT_VC + 1), prefixCount 2 cs a * dpBounded WCT_WC (4 - 2) (WCT_VC - a)) =
      2 * (52 * ∏ i : Fin 2, (cs i).val) -
        2 * (∑ a ∈ Finset.range (WCT_VC + 1), a * prefixCount 2 cs a) -
        4 * (∑ a ∈ Finset.range 9, prefixCount 2 cs a * min 9 (9 - a)) := by omega
  rw [← h2eq]; omega

private theorem sumConv9_spec (baseFn : Nat → Nat → List Nat → Nat)
    (evalTarget : (Fin 2 → Fin 43) → Nat)
    (hzero : ∀ cs : Fin 2 → Fin 43, (∃ i : Fin 2, (cs i).val = 0) → evalTarget cs = 0)
    (hgt : ∀ cs : Fin 2 → Fin 43, ¬ (∑ i : Fin 2, (cs i).val ≤ WCT_VC) → evalTarget cs = 0)
    (hbase : ∀ (cs : Fin 2 → Fin 43) (dist : List Nat),
      (∀ i : Fin 2, 1 ≤ (cs i).val) →
      (∑ i : Fin 2, (cs i).val) ≤ WCT_VC →
      dist.length = 9 →
      (∀ s ≤ 8, dist.getD s 0 = prefixCount 2 cs s) →
      baseFn (WCT_VC - ∑ i : Fin 2, (cs i).val) (∏ i : Fin 2, (cs i).val) dist = evalTarget cs) :
    ∀ (kBase kRem : Nat) (csBase : Fin kBase → Fin 43) (dist : List Nat),
      (htot : kBase + kRem = 2) →
      (∀ i : Fin kBase, 1 ≤ (csBase i).val) →
      (∑ i : Fin kBase, (csBase i).val) ≤ WCT_VC →
      dist.length = 9 →
      (∀ s ≤ 8, dist.getD s 0 = prefixCount kBase csBase s) →
      sumConv9 baseFn kRem (WCT_VC - ∑ i : Fin kBase, (csBase i).val) (∏ i : Fin kBase, (csBase i).val) dist =
        ∑ csExt : Fin kRem → Fin 43,
          let cs : Fin 2 → Fin 43 := fun i =>
            if h : i.val < kBase then csBase ⟨i.val, h⟩ else csExt ⟨i.val - kBase, by omega⟩
          evalTarget cs := by
  intro kBase kRem
  induction kRem generalizing kBase with
  | zero =>
    intro csBase dist htot hpos hsum hlen hdist
    have hk2 : kBase = 2 := by omega
    subst hk2
    simp only [sumConv9]
    rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin 43)
        (fun b _ hb => absurd (funext fun i => Fin.elim0 i) hb)
        (fun h => absurd (Finset.mem_univ _) h)]
    have hcsFun : (fun i : Fin 2 => if h : i.val < 2 then csBase ⟨i.val, h⟩ else
        (⟨i.val - 2, by omega⟩ : Fin 0).elim0) = csBase :=
      funext fun i => by simp [i.isLt]
    rw [hcsFun]
    exact hbase csBase dist hpos hsum hlen hdist
  | succ kRem ih =>
    intro csBase dist htot hpos hsum hlen hdist
    set remSum := WCT_VC - ∑ i : Fin kBase, (csBase i).val
    unfold sumConv9
    rw [sumRangeFrom_eq_sum]
    have hsplitExt : ∀ (f : (Fin (kRem + 1) → Fin 43) → Nat),
        (∑ csExt : Fin (kRem + 1) → Fin 43, f csExt) =
          ∑ c : Fin 43, ∑ csTail : Fin kRem → Fin 43, f (Fin.cons c csTail) := by
      intro f
      rw [← Fintype.sum_prod_type']
      let eSplit : (Fin (kRem + 1) → Fin 43) ≃ Fin 43 × (Fin kRem → Fin 43) := {
        toFun := fun g => (g 0, fun j => g j.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun g => by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
        right_inv := fun p => Prod.ext (by simp) (by funext j; simp)
      }
      exact Fintype.sum_equiv eSplit _ _ (fun csExt => by
        dsimp only [eSplit, Equiv.coe_fn_mk]
        congr 1; funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp)
    rw [hsplitExt]
    let fc : Fin 43 → Nat := fun c =>
      ∑ csTail : Fin kRem → Fin 43,
        evalTarget (fun i =>
          if h : i.val < kBase then csBase ⟨i.val, h⟩
          else (Fin.cons c csTail : Fin (kRem + 1) → Fin 43) ⟨i.val - kBase, by omega⟩)
    change _ = ∑ c : Fin 43, fc c
    have hfin43 : (∑ c : Fin 43, fc c) = ∑ c ∈ Finset.range 43, if hc : c < 43 then fc ⟨c, hc⟩ else 0 := by
      have h1 : (∑ c : Fin 43, fc c) = ∑ c : Fin 43, if hc : c.val < 43 then fc ⟨c.val, hc⟩ else 0 :=
        Finset.sum_congr rfl (fun c _ => by simp)
      rw [h1, Fin.sum_univ_eq_sum_range (fun c => if hc : c < 43 then fc ⟨c, hc⟩ else 0) 43]
    rw [hfin43, Finset.sum_range_succ']
    have hc0 : fc ⟨0, by decide⟩ = 0 := by
      dsimp only [fc]
      apply Finset.sum_eq_zero; intro csTail _
      exact hzero _ ⟨⟨kBase, by omega⟩, by simp⟩
    simp only [Nat.zero_lt_succ, ↓reduceDIte, hc0, Nat.add_zero]
    have hhiLe : min 42 remSum ≤ 42 := Nat.min_le_left 42 remSum
    conv_rhs => rw [show (42 : Nat) = min 42 remSum + (42 - min 42 remSum) by omega, Finset.sum_range_add]
    have htail0 : (∑ j ∈ Finset.range (42 - min 42 remSum),
        if hc : min 42 remSum + j + 1 < 43 then fc ⟨min 42 remSum + j + 1, hc⟩ else 0) = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      have hjLt : j < 42 - min 42 remSum := Finset.mem_range.mp hj
      split_ifs with hc
      · dsimp only [fc]
        apply Finset.sum_eq_zero; intro csTail _
        let cs : Fin 2 → Fin 43 := fun i =>
          if h : i.val < kBase then csBase ⟨i.val, h⟩
          else (Fin.cons (⟨min 42 remSum + j + 1, hc⟩ : Fin 43) csTail : Fin (kRem + 1) → Fin 43) ⟨i.val - kBase, by omega⟩
        apply hgt cs
        have hge : (∑ i : Fin kBase, (csBase i).val) + (min 42 remSum + j + 1) ≤
            ∑ i : Fin 2, (cs i).val := by
          let S : Finset (Fin 2) := Finset.univ.filter (fun i => i.val ≤ kBase)
          have hle1 : ∑ i ∈ S, (cs i).val ≤ ∑ i : Fin 2, (cs i).val :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          have hS : ∑ i ∈ S, (cs i).val = (∑ i : Fin kBase, (csBase i).val) + (min 42 remSum + j + 1) := by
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
            have h1 : (cs ⟨kBase, by omega⟩).val = min 42 remSum + j + 1 := by simp [cs]
            have h2 : (∑ i : Fin kBase, (cs ⟨i.val, by omega⟩).val) = ∑ i : Fin kBase, (csBase i).val :=
              Finset.sum_congr rfl (fun i _ => by simp [cs, i.isLt])
            rw [h1, h2, Nat.add_comm]
          omega
        omega
      · rfl
    rw [htail0, Nat.add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have hiLt : i < min 42 remSum := Finset.mem_range.mp hi
    have hc43 : i + 1 < 43 := by omega
    have hcomm : 1 + i = i + 1 := by omega
    rw [dif_pos hc43, hcomm]
    dsimp only [fc]
    let csBase' : Fin (kBase + 1) → Fin 43 := Fin.snoc (α := fun _ => Fin 43) csBase ⟨i + 1, hc43⟩
    have hpos' : ∀ x : Fin (kBase + 1), 1 ≤ (csBase' x).val := by
      intro x; refine Fin.lastCases ?_ (fun j => ?_) x
      · simp only [csBase', Fin.snoc_last]; omega
      · simpa only [csBase', Fin.snoc_castSucc] using hpos j
    have hsumBase' : ∑ x : Fin (kBase + 1), (csBase' x).val = (∑ x : Fin kBase, (csBase x).val) + (i + 1) := by
      rw [Fin.sum_univ_castSucc]; simp only [csBase', Fin.snoc_castSucc, Fin.snoc_last]
    have hprodBase' : ∏ x : Fin (kBase + 1), (csBase' x).val = (∏ x : Fin kBase, (csBase x).val) * (i + 1) := by
      rw [Fin.prod_univ_castSucc]; simp only [csBase', Fin.snoc_castSucc, Fin.snoc_last]
    have hconv := convWin_spec (i + 1) 8 (by omega) dist (prefixCount kBase csBase) hdist
      (fun s hs => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl)
    have hdist' : ∀ s ≤ 8, (convWin (i + 1) 8 dist).getD s 0 = prefixCount (kBase + 1) csBase' s := by
      intro s hs
      rw [hconv.2 s hs]
      have hfun : (fun x : Fin kBase => csBase' x.castSucc) = csBase :=
        funext fun x => by simp only [csBase', Fin.snoc_castSucc]
      simp only [prefixCount, hfun]
      simp only [csBase', Fin.snoc_last]
    have hremEq : remSum - (i + 1) = WCT_VC - ∑ x : Fin (kBase + 1), (csBase' x).val := by
      rw [hsumBase']; omega
    rw [hremEq, ← hprodBase', ih (kBase + 1) csBase' (convWin (i + 1) 8 dist) (by omega) hpos' (by omega) hconv.1 hdist']
    apply Finset.sum_congr rfl
    intro csTail _
    dsimp only
    apply congrArg evalTarget; funext x
    by_cases h1 : x.val < kBase
    · have h2 : x.val < kBase + 1 := by omega
      simp only [h1, h2, ↓reduceDIte, csBase']
      change Fin.snoc (α := fun _ => Fin 43) csBase (⟨i + 1, hc43⟩ : Fin 43) (Fin.castSucc (⟨x.val, h1⟩ : Fin kBase)) = csBase ⟨x.val, h1⟩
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

private theorem sumConv9_top (baseFn : Nat → Nat → List Nat → Nat)
    (evalTarget : (Fin 2 → Fin 43) → Nat)
    (hzero : ∀ cs : Fin 2 → Fin 43, (∃ i : Fin 2, (cs i).val = 0) → evalTarget cs = 0)
    (hgt : ∀ cs : Fin 2 → Fin 43, ¬ (∑ i : Fin 2, (cs i).val ≤ WCT_VC) → evalTarget cs = 0)
    (hbase : ∀ (cs : Fin 2 → Fin 43) (dist : List Nat),
      (∀ i : Fin 2, 1 ≤ (cs i).val) →
      (∑ i : Fin 2, (cs i).val) ≤ WCT_VC →
      dist.length = 9 →
      (∀ s ≤ 8, dist.getD s 0 = prefixCount 2 cs s) →
      baseFn (WCT_VC - ∑ i : Fin 2, (cs i).val) (∏ i : Fin 2, (cs i).val) dist = evalTarget cs) :
    sumConv9 baseFn 2 WCT_VC 1 (1 :: List.replicate 8 0) = ∑ cs : Fin 2 → Fin 43, evalTarget cs := by
  have hspec := sumConv9_spec baseFn evalTarget hzero hgt hbase 0 2 Fin.elim0 (1 :: List.replicate 8 0)
    (by decide) (fun i => Fin.elim0 i) (by simp) (by decide) (fun s hs => by
      cases s with
      | zero => rfl
      | succ s' => simp only [prefixCount, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
          List.getElem?_replicate, show s' < 8 by omega, ↓reduceIte, Option.getD_some,
          Nat.succ_ne_zero])
  simp only [Fin.sum_univ_zero, Fin.prod_univ_zero, Nat.sub_zero] at hspec
  rw [hspec]
  apply Finset.sum_congr rfl; intro cs _
  apply congrArg evalTarget; funext i; simp

theorem ECard_2_eq_E2Fast : ECard 2 = E2Fast := by
  rw [ECard_eq_sum_prefix 2 (by decide)]
  unfold E2Fast
  symm
  refine sumConv9_top baseE2 (fun cs =>
    if ∑ i : Fin 2, (cs i).val ≤ WCT_VC then
      dpBounded WCT_WC (4 - 2) (WCT_VC - ∑ i : Fin 2, (cs i).val) *
        wConstrained 2 cs * wConstrained 2 cs
    else 0) ?_ ?_ ?_
  · intro cs ⟨i, hi⟩
    split_ifs
    · have hw0 : wConstrained 2 cs = 0 := by
        unfold wConstrained; apply Finset.sum_eq_zero; intro a _
        rw [prefixCount_zero_of_exists_zero 2 cs a ⟨i, hi⟩]; simp
      rw [hw0]; simp
    · rfl
  · intro cs hnot; exact if_neg hnot
  · intro cs dist hpos hsum hlen hdist
    rw [if_pos hsum]
    unfold baseE2
    have hdot : dotMin 9 9 dist = ∑ a ∈ Finset.range 9, prefixCount 2 cs a * min 9 (9 - a) := by
      rw [dotMin_eq_sum 9 dist 9 (by omega), hlen]
      apply Finset.sum_congr rfl; intro a ha
      rw [hdist a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]
    rw [hdot, ← wConstrained_two cs hpos hsum, dpBounded_two_val _ (by omega)]

theorem ECard_3_eq_E3Fast : ECard 3 = E3Fast := by
  rw [ECard_eq_sum_prefix 3 (by decide)]
  -- Split `Fin 3 → Fin 43` into `(Fin 2 → Fin 43) × Fin 43` via `Fin.snoc`
  let e3 : (Fin 3 → Fin 43) ≃ (Fin 2 → Fin 43) × Fin 43 := {
    toFun := fun cs => (fun i => cs i.castSucc, cs (Fin.last 2))
    invFun := fun p => Fin.snoc (α := fun _ => Fin 43) p.1 p.2
    left_inv := fun cs => by
      funext i; refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]
    right_inv := fun p => Prod.ext (by funext j; simp only [Fin.snoc_castSucc]) (by simp only [Fin.snoc_last])
  }
  rw [Fintype.sum_equiv e3 _ (fun p =>
      let cs := Fin.snoc (α := fun _ => Fin 43) p.1 p.2
      if ∑ i : Fin 3, (cs i).val ≤ WCT_VC then
        dpBounded WCT_WC (4 - 3) (WCT_VC - ∑ i : Fin 3, (cs i).val) *
          wConstrained 3 cs * wConstrained 3 cs
      else 0)
    (fun cs => by
      have h : Fin.snoc (α := fun _ => Fin 43) (e3 cs).1 (e3 cs).2 = cs := e3.left_inv cs
      dsimp only; rw [h])]
  rw [Fintype.sum_prod_type]
  unfold E3Fast
  symm
  refine sumConv9_top baseE3 (fun cs2 =>
    ∑ c2 : Fin 43,
      let cs := Fin.snoc (α := fun _ => Fin 43) cs2 c2
      if ∑ i : Fin 3, (cs i).val ≤ WCT_VC then
        dpBounded WCT_WC (4 - 3) (WCT_VC - ∑ i : Fin 3, (cs i).val) *
          wConstrained 3 cs * wConstrained 3 cs
      else 0) ?_ ?_ ?_
  · intro cs2 ⟨i, hi⟩
    apply Finset.sum_eq_zero; intro c2 _
    dsimp only
    split_ifs
    · have hw0 : wConstrained 3 (Fin.snoc (α := fun _ => Fin 43) cs2 c2) = 0 := by
        unfold wConstrained; apply Finset.sum_eq_zero; intro a _
        rw [prefixCount_zero_of_exists_zero 3 (Fin.snoc (α := fun _ => Fin 43) cs2 c2) a
          ⟨i.castSucc, by simp only [Fin.snoc_castSucc]; exact hi⟩]; simp
      rw [hw0]; simp
    · rfl
  · intro cs2 hnot
    apply Finset.sum_eq_zero; intro c2 _
    have hnot3 : ¬ (∑ i : Fin 3, (Fin.snoc (α := fun _ => Fin 43) cs2 c2 i).val ≤ WCT_VC) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      omega
    exact if_neg hnot3
  · intro cs2 dist hpos hsum hlen hdist
    unfold baseE3
    rw [sumRangeFrom_eq_sum]
    set remSum := WCT_VC - ∑ i : Fin 2, (cs2 i).val
    let g : Fin 43 → Nat := fun c2 =>
      let cs := Fin.snoc (α := fun _ => Fin 43) cs2 c2
      if ∑ i : Fin 3, (cs i).val ≤ WCT_VC then
        dpBounded WCT_WC (4 - 3) (WCT_VC - ∑ i : Fin 3, (cs i).val) *
          wConstrained 3 cs * wConstrained 3 cs
      else 0
    change _ = ∑ c2 : Fin 43, g c2
    have hfin43 : (∑ c2 : Fin 43, g c2) = ∑ c ∈ Finset.range 43, if hc : c < 43 then g ⟨c, hc⟩ else 0 := by
      have h1 : (∑ c2 : Fin 43, g c2) = ∑ c2 : Fin 43, if hc : c2.val < 43 then g ⟨c2.val, hc⟩ else 0 :=
        Finset.sum_congr rfl (fun c2 _ => by simp)
      rw [h1, Fin.sum_univ_eq_sum_range (fun c => if hc : c < 43 then g ⟨c, hc⟩ else 0) 43]
    rw [hfin43, Finset.sum_range_succ']
    have hc0 : g ⟨0, by decide⟩ = 0 := by
      dsimp only [g]
      split_ifs
      · have hw0 : wConstrained 3 (Fin.snoc (α := fun _ => Fin 43) cs2 ⟨0, by decide⟩) = 0 := by
          unfold wConstrained; apply Finset.sum_eq_zero; intro a _
          rw [prefixCount_zero_of_exists_zero 3 _ a ⟨Fin.last 2, by rw [Fin.snoc_last]⟩]; simp
        rw [hw0]; simp
      · rfl
    simp only [Nat.zero_lt_succ, ↓reduceDIte, hc0, Nat.add_zero]
    have hhiLe : min 42 remSum ≤ 42 := Nat.min_le_left 42 remSum
    conv_rhs => rw [show (42 : Nat) = min 42 remSum + (42 - min 42 remSum) by omega, Finset.sum_range_add]
    have htail0 : (∑ j ∈ Finset.range (42 - min 42 remSum),
        if hc : min 42 remSum + j + 1 < 43 then g ⟨min 42 remSum + j + 1, hc⟩ else 0) = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      have hjLt : j < 42 - min 42 remSum := Finset.mem_range.mp hj
      split_ifs with hc
      · dsimp only [g]
        have hnot3 : ¬ (∑ i : Fin 3, (Fin.snoc (α := fun _ => Fin 43) cs2 (⟨min 42 remSum + j + 1, hc⟩ : Fin 43) i).val ≤ WCT_VC) := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          omega
        exact if_neg hnot3
      · rfl
    rw [htail0, Nat.add_zero]
    apply Finset.sum_congr rfl; intro i hi
    have hiLt : i < min 42 remSum := Finset.mem_range.mp hi
    have hc43 : i + 1 < 43 := by omega
    rw [dif_pos hc43, show 1 + i = i + 1 by omega]
    dsimp only [g]
    set c2 : Fin 43 := ⟨i + 1, hc43⟩
    set cs : Fin 3 → Fin 43 := Fin.snoc (α := fun _ => Fin 43) cs2 c2
    have hsum3 : (∑ x : Fin 3, (cs x).val) = (∑ x : Fin 2, (cs2 x).val) + (i + 1) := by
      rw [Fin.sum_univ_castSucc]
      simp only [cs, Fin.snoc_castSucc, Fin.snoc_last, c2]
    have hle3 : ∑ x : Fin 3, (cs x).val ≤ WCT_VC := by omega
    have hrem3 : WCT_VC - ∑ x : Fin 3, (cs x).val = remSum - (i + 1) := by omega
    rw [if_pos hle3, hrem3, dpBounded_one_val _ (by omega)]
    have hprod3 : (∏ x : Fin 3, (cs x).val) = (∏ x : Fin 2, (cs2 x).val) * (i + 1) := by
      rw [Fin.prod_univ_castSucc]
      simp only [cs, Fin.snoc_castSucc, Fin.snoc_last, c2]
    have hdot : dotMin (i + 1) 9 dist = ∑ a ∈ Finset.range 9, prefixCount 3 cs a := by
      rw [dotMin_eq_sum (i + 1) dist 9 (by omega), hlen]
      have hconv : (∑ a ∈ Finset.range 9, prefixCount 3 cs a) =
          ∑ a ∈ Finset.range 9, convSpec (i + 1) (prefixCount 2 cs2) a := by
        apply Finset.sum_congr rfl; intro a _
        have hfun : (fun j : Fin 2 => cs j.castSucc) = cs2 := funext fun j => by
          simp only [cs, Fin.snoc_castSucc]
        have hlast : (cs (Fin.last 2)).val = i + 1 := by
          simp only [cs, Fin.snoc_last, c2]
        change convSpec (cs (Fin.last 2)).val (prefixCount 2 (fun j => cs j.castSucc)) a = _
        rw [hfun, hlast]
      rw [hconv, sum_range_convSpec (i + 1) (prefixCount 2 cs2) 9]
      apply Finset.sum_congr rfl; intro s hs
      rw [hdist s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]
    have hw3 : wConstrained 3 cs = (∏ x : Fin 2, (cs2 x).val) * (i + 1) - dotMin (i + 1) 9 dist := by
      rw [wConstrained_three cs hle3, hprod3, hdot]
    by_cases hlt : remSum - (i + 1) < 43
    · simp [hlt, hw3]
    · simp [hlt]

/-! ### Inclusion-Exclusion on `Fin 4` → Exact `WCT_TRIPLES` -/

private def badAt (i : Fin 4) (t1 t2 t3 : WctDigits) : Prop :=
  (t1 i).val < (t3 i).val ∧ (t2 i).val < (t3 i).val

private instance (i : Fin 4) (t1 t2 t3 : WctDigits) : Decidable (badAt i t1 t2 t3) := by
  unfold badAt; infer_instance

private theorem ECard_symm (S : Finset (Fin 4)) :
    (∑ t3 ∈ validWct,
      (validWct.filter fun t1 => ∀ i ∈ S, (t1 i).val < (t3 i).val).card *
      (validWct.filter fun t2 => ∀ i ∈ S, (t2 i).val < (t3 i).val).card) = ECard S.card := by
  let T : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => i.val < S.card)
  have hTcard : T.card = S.card := by
    have hle : S.card ≤ 4 := by simpa using Finset.card_le_univ S
    rw [← Finset.card_range S.card]
    apply Finset.card_bij (fun i _ => i.val)
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro _ _ _ _ h; exact Fin.ext h
    · intro n hn; exact ⟨⟨n, lt_of_lt_of_le (Finset.mem_range.mp hn) hle⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩
  let e1 : {x // x ∈ T} ≃ {x // x ∈ S} := Fintype.equivOfCardEq (by simp [hTcard])
  let e2 : {x // x ∉ T} ≃ {x // x ∉ S} := Fintype.equivOfCardEq (by
    simpa only [Finset.mem_compl] using (by simp [hTcard] : Fintype.card {x // x ∈ Tᶜ} = Fintype.card {x // x ∈ Sᶜ}))
  let τ : Equiv.Perm (Fin 4) := {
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
  have hτMem : ∀ i : Fin 4, τ i ∈ S ↔ i.val < S.card := by
    intro i
    by_cases h : i ∈ T
    · have hi : i.val < S.card := (Finset.mem_filter.mp h).2
      simp only [τ, Equiv.coe_fn_mk, h, ↓reduceDIte, (e1 ⟨i, h⟩).2, hi]
    · have hi : ¬ (i.val < S.card) := by intro hlt; exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      simp only [τ, Equiv.coe_fn_mk, h, ↓reduceDIte, (e2 ⟨i, h⟩).2, hi]
  have hsumPerm : ∀ (σ : Equiv.Perm (Fin 4)) (u : WctDigits), wctSum (u ∘ σ) = wctSum u := fun σ u =>
    Equiv.sum_comp σ (fun i => (u i).val)
  unfold ECard
  refine Finset.sum_bij (fun t3 _ => t3 ∘ τ)
    (fun t3 ht3 => mem_validWct.mpr (by rw [hsumPerm, mem_validWct.mp ht3]))
    (fun a _ b _ h => by funext j; simpa using congrFun h (τ.symm j))
    (fun t3 ht3 => ⟨t3 ∘ τ.symm, mem_validWct.mpr (by rw [hsumPerm, mem_validWct.mp ht3]), by funext i; simp⟩)
    (fun t3 _ => ?_)
  have hcardEq : (validWct.filter fun t1 => ∀ i ∈ S, (t1 i).val < (t3 i).val).card =
      (validWct.filter fun t1 => ∀ i : Fin 4, i.val < S.card → (t1 i).val < ((t3 ∘ τ) i).val).card := by
    apply Finset.card_bij (fun t1 _ => t1 ∘ τ)
    · intro t1 ht1
      simp only [Finset.mem_filter, mem_validWct] at ht1 ⊢
      exact ⟨by rw [hsumPerm, ht1.1], fun i hi => ht1.2 (τ i) ((hτMem i).mpr hi)⟩
    · intro a _ b _ h; funext j; simpa using congrFun h (τ.symm j)
    · intro t1 ht1
      simp only [Finset.mem_filter, mem_validWct] at ht1
      refine ⟨t1 ∘ τ.symm, ?_, by funext i; simp⟩
      simp only [Finset.mem_filter, mem_validWct]
      refine ⟨by rw [hsumPerm, ht1.1], fun j hj => ?_⟩
      have hlt : (τ.symm j).val < S.card := (hτMem (τ.symm j)).mp (by simpa using hj)
      simpa using ht1.2 (τ.symm j) hlt
  rw [hcardEq]

private theorem ie_prod_indicator (P : Fin 4 → Prop) [DecidablePred P] :
    (if ∀ i : Fin 4, ¬ P i then (1 : Int) else 0) =
      ∑ S : Finset (Fin 4), (-1 : Int) ^ S.card * (if ∀ i ∈ S, P i then (1 : Int) else 0) := by
  have hlhs : (if ∀ i : Fin 4, ¬ P i then (1 : Int) else 0) =
      ∏ i : Fin 4, ((if P i then (-1 : Int) else 0) + 1) := by
    by_cases hall : ∀ i : Fin 4, ¬ P i
    · rw [if_pos hall]
      symm; apply Finset.prod_eq_one; intro i _; simp [hall i]
    · rw [if_neg hall]
      push Not at hall
      rcases hall with ⟨i0, hi0⟩
      symm; exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])
  rw [hlhs, Finset.prod_add]
  have hpow : (Finset.univ : Finset (Fin 4)).powerset = Finset.univ := by ext S; simp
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

theorem card_wctDomTriples :
    (∑ t1 ∈ validWct, ∑ t2 ∈ validWct,
      (validWct.filter fun t3 => ∀ i : Fin 4, (t3 i).val ≤ max (t1 i).val (t2 i).val).card) =
      WCT_TRIPLES := by
  have hcast : ((∑ t1 ∈ validWct, ∑ t2 ∈ validWct,
      (validWct.filter fun t3 => ∀ i : Fin 4, (t3 i).val ≤ max (t1 i).val (t2 i).val).card : Nat) : Int) =
      (WCT_TRIPLES : Int) := by
    push_cast
    have hinner : ∀ t1 ∈ validWct, ∀ t2 ∈ validWct,
        ((validWct.filter fun t3 => ∀ i : Fin 4, (t3 i).val ≤ max (t1 i).val (t2 i).val).card : Int) =
        ∑ t3 ∈ validWct, ∑ S : Finset (Fin 4),
          (-1 : Int) ^ S.card * (if ∀ i ∈ S, badAt i t1 t2 t3 then (1 : Int) else 0) := by
      intro t1 _ t2 _
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro t3 _
      rw [← ie_prod_indicator (fun i => badAt i t1 t2 t3)]
      have hiff : (∀ i : Fin 4, (t3 i).val ≤ max (t1 i).val (t2 i).val) ↔ ∀ i : Fin 4, ¬ badAt i t1 t2 t3 := by
        constructor
        · intro h i ⟨ha, hb⟩; have := h i; omega
        · intro h i; by_contra hgt; exact h i ⟨by omega, by omega⟩
      by_cases hc : ∀ i : Fin 4, (t3 i).val ≤ max (t1 i).val (t2 i).val
      · rw [if_pos hc, if_pos (hiff.mp hc)]; rfl
      · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]; rfl
    have hsum1 : (∑ t1 ∈ validWct, ∑ t2 ∈ validWct,
        ((validWct.filter fun t3 => ∀ i : Fin 4, (t3 i).val ≤ max (t1 i).val (t2 i).val).card : Int)) =
        ∑ t1 ∈ validWct, ∑ t2 ∈ validWct, ∑ t3 ∈ validWct, ∑ S : Finset (Fin 4),
          (-1 : Int) ^ S.card * (if ∀ i ∈ S, badAt i t1 t2 t3 then (1 : Int) else 0) :=
      Finset.sum_congr rfl fun t1 ht1 => Finset.sum_congr rfl fun t2 ht2 => hinner t1 ht1 t2 ht2
    rw [hsum1]
    simp_rw [Finset.sum_comm (s := validWct) (t := (Finset.univ : Finset (Finset (Fin 4))))]
    have hsum2 : (∑ S : Finset (Fin 4), ∑ t1 ∈ validWct, ∑ t2 ∈ validWct, ∑ t3 ∈ validWct,
        (-1 : Int) ^ S.card * (if ∀ i ∈ S, badAt i t1 t2 t3 then (1 : Int) else 0)) =
        ∑ S : Finset (Fin 4), (-1 : Int) ^ S.card * (ECard S.card : Int) := by
      apply Finset.sum_congr rfl; intro S _
      simp_rw [← Finset.mul_sum]
      apply congrArg ((-1 : Int) ^ S.card * ·)
      rw [← ECard_symm S, Nat.cast_sum]
      rw [Finset.sum_comm (s := validWct) (t := validWct)]
      have hswap : (∑ t2 ∈ validWct, ∑ t1 ∈ validWct, ∑ t3 ∈ validWct,
          if ∀ i ∈ S, badAt i t1 t2 t3 then (1 : Int) else 0) =
          ∑ t3 ∈ validWct, ∑ t1 ∈ validWct, ∑ t2 ∈ validWct,
          if ∀ i ∈ S, badAt i t1 t2 t3 then (1 : Int) else 0 := by
        calc _ = ∑ t2 ∈ validWct, ∑ t3 ∈ validWct, ∑ t1 ∈ validWct,
                  if ∀ i ∈ S, badAt i t1 t2 t3 then (1 : Int) else 0 :=
                Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          _ = ∑ t3 ∈ validWct, ∑ t2 ∈ validWct, ∑ t1 ∈ validWct,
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
    have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset (Fin 4))), S.card ∈ Finset.range 5 := fun S _ =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ k ∈ Finset.range 5,
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) => S.card = k),
          (-1 : Int) ^ S.card * (ECard S.card : Int)) =
        (Nat.choose 4 k : Int) * ((-1 : Int) ^ k * (ECard k : Int)) := by
      intro k _
      have hconst : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) => S.card = k),
          (-1 : Int) ^ S.card * (ECard S.card : Int)) =
          ∑ _ ∈ Finset.univ.filter (fun S : Finset (Fin 4) => S.card = k),
            ((-1 : Int) ^ k * (ECard k : Int)) :=
        Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_filter.mp hS).2])
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
      have hcardK : (Finset.univ.filter (fun S : Finset (Fin 4) => S.card = k)).card = Nat.choose 4 k := by
        have heq : Finset.univ.filter (fun S : Finset (Fin 4) => S.card = k) =
            Finset.powersetCard k (Finset.univ : Finset (Fin 4)) := by
          ext S; simp [Finset.mem_powersetCard]
        rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [hcardK]
    rw [Finset.sum_congr rfl hfib]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [ECard_eq_EVal 0 (by decide), ECard_eq_EVal 1 (by decide),
        ECard_2_eq_E2Fast, ECard_3_eq_E3Fast, ECard_four,
        eval_E0, eval_E1, eval_E2Fast, eval_E3Fast]
    have hc2 : Nat.choose 4 2 = 6 := rfl
    have hc3 : Nat.choose 4 3 = 4 := rfl
    rw [hc2, hc3]
    norm_num [WCT_TRIPLES]
  exact Int.ofNat.inj hcast

theorem card_wctUnrankDomTriples_le :
    (∑ r1 : Fin WCT_M, ∑ r2 : Fin WCT_M,
      (Finset.univ.filter fun r3 : Fin WCT_M =>
        ∀ i : Fin 4, (wctUnrank r3 i).val ≤ max (wctUnrank r1 i).val (wctUnrank r2 i).val).card) ≤
      WCT_TRIPLES := by
  rw [← card_wctDomTriples]
  have himg : (Finset.univ.image wctUnrank) ⊆ validWct := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩
    exact mem_validWct.mpr (wctUnrank_sum r)
  calc
    (∑ r1 : Fin WCT_M, ∑ r2 : Fin WCT_M,
        (Finset.univ.filter fun r3 : Fin WCT_M =>
          ∀ i : Fin 4, (wctUnrank r3 i).val ≤ max (wctUnrank r1 i).val (wctUnrank r2 i).val).card)
      ≤ ∑ r1 : Fin WCT_M, ∑ r2 : Fin WCT_M,
          (validWct.filter fun t3 =>
            ∀ i : Fin 4, (t3 i).val ≤ max (wctUnrank r1 i).val (wctUnrank r2 i).val).card := by
        apply Finset.sum_le_sum; intro r1 _
        apply Finset.sum_le_sum; intro r2 _
        apply Finset.card_le_card_of_injOn wctUnrank
        · intro r3 hr3
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, mem_validWct] at hr3 ⊢
          exact ⟨wctUnrank_sum r3, hr3⟩
        · intro a _ b _ h; exact wctUnrank_inj h
    _ = ∑ t1 ∈ Finset.univ.image wctUnrank, ∑ t2 ∈ Finset.univ.image wctUnrank,
          (validWct.filter fun t3 => ∀ i : Fin 4, (t3 i).val ≤ max (t1 i).val (t2 i).val).card := by
        rw [Finset.sum_image (fun _ _ _ _ h => wctUnrank_inj h)]
        apply Finset.sum_congr rfl; intro r1 _
        rw [Finset.sum_image (fun _ _ _ _ h => wctUnrank_inj h)]
    _ ≤ ∑ t1 ∈ validWct, ∑ t2 ∈ validWct,
          (validWct.filter fun t3 => ∀ i : Fin 4, (t3 i).val ≤ max (t1 i).val (t2 i).val).card := by
        refine le_trans (Finset.sum_le_sum_of_subset himg) ?_
        apply Finset.sum_le_sum; intro t1 _
        exact Finset.sum_le_sum_of_subset himg

end ShrincsGolfCandidate.Wct5.WctTriples
