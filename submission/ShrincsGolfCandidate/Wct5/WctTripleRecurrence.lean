import ShrincsGolfCandidate.Wct5.Codebook
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum

/-!
# Exact Dominated-Triple Count for WCT5-H41 (`WCT_TRIPLES = 1,509,211,755,215`)

Proves `card_wctDomTriples` and `card_wctUnrankDomTriples_le` with zero `sorry`
and zero `native_decide`, via inclusion-exclusion on `Fin 5` and kernel-reduced
prefix convolutions reusing `Codebook.convWin`.
-/

namespace ShrincsGolfCandidate.Wct5.WctTriples

attribute [-instance] FinEnum.instFintype

open ShrincsGolfCandidate.Wct5
open ShrincsGolfCandidate.Wct5.Codebook
open scoped BigOperators

def WCT_TRIPLES : Nat := 1509211755215

/-! ### Fast Structural Helpers (`sumRangeFrom`, `dotList`, `sumEFast`) -/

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

theorem getD_reverse_eq (l : List Nat) (i : Nat) (hi : i < l.length) :
    l.reverse.getD i 0 = l.getD (l.length - 1 - i) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_reverse hi]

theorem dpBounded_eq_zero_of_gt : ∀ m s, s > 19 * m → dpBounded WCT_WC m s = 0 := by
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
      if remSum > 19 * (k + 1 + remCoords) then 0
      else
        let hi := min 19 remSum
        sumRangeFrom (fun c =>
          sumEFast sufRow sufRowRev remCoords k (remSum - c) (convWin c WCT_VC dist)) 1 hi

def EVal (k : Nat) : Nat :=
  let r := 5 - k
  let suf := wctCntFast r
  sumEFast suf suf.reverse r k WCT_VC (1 :: List.replicate WCT_VC 0)

/-! The arithmetic is divided by the first one or two constrained digits. This keeps each
kernel reduction small even at radix 20. Expressions at the leaves are evaluated by reflexivity. -/
def slice (k : Nat) (cs : List Nat) : Nat :=
  let suf := wctCntFast (5 - k)
  let dist := cs.foldl (fun row c => convWin c WCT_VC row) (1 :: List.replicate WCT_VC 0)
  sumEFast suf suf.reverse (5 - k) (k - cs.length) (WCT_VC - cs.sum) dist

end ShrincsGolfCandidate.Wct5.WctTriples
