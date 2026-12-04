import Mathlib.Data.List.GetD

/-!
# Kernel-Evaluated Dynamic Program for Wave 3 Octopus Subset Counting

Computes the exact number `N = 270,345,589,169,258,030,387,987,297,963,474,944` of `9`-element
subsets of `[0, 2^17)` with Octopus auth size `≤ 92`.

At height `h`, row `k < 10`, column `b < 93`, `tab h` stores the number of `k`-element subsets of
`[0, 2^h)` with `octSizeAux h ≤ b`, using the level-halving recurrence `S ↦ S.image (· / 2)` with
fiber weight `wt m k`.
-/

namespace ShrincsGolfCandidate.W3.Prob.OctCount

/-- Fiber weight: number of `k`-element subsets of `{2t, 2t+1 : t ∈ T}` hitting every `t ∈ T`,
where `|T| = m`. -/
def wt : Nat → Nat → Nat
  | 0, k => if k = 0 then 1 else 0
  | m + 1, k => (if 1 ≤ k then 2 * wt m (k - 1) else 0) + (if 2 ≤ k then wt m (k - 2) else 0)

def shiftRow (d : Nat) (r : List Nat) : List Nat := (List.replicate d 0 ++ r).take 93

def scaleRow (c : Nat) (r : List Nat) : List Nat := r.map (c * ·)

def addRow : List Nat → List Nat → List Nat
  | a :: as, b :: bs => (a + b) :: addRow as bs
  | [], bs => bs
  | as, [] => as

def rowAt (t : List (List Nat)) (k : Nat) : List Nat :=
  (List.range 10).foldr
    (fun m acc =>
      let c := wt m k
      if c = 0 then acc
      else addRow (scaleRow c (shiftRow (2 * m - k) (t.getD m []))) acc)
    (List.replicate 93 0)

def stepTab (t : List (List Nat)) : List (List Nat) := (List.range 10).map (rowAt t)

def tab0 : List (List Nat) :=
  List.replicate 93 1 :: List.replicate 93 1 :: List.replicate 8 (List.replicate 93 0)

def tab : Nat → List (List Nat)
  | 0 => tab0
  | h + 1 => stepTab (tab h)

/-- Exact DP count of `9`-element subsets of `[0, 2^17)` with Octopus auth size `≤ 92`. -/
theorem tab_val : ((tab 17).getD 9 []).getD 92 0 = 270345589169258030387987297963474944 := rfl

end ShrincsGolfCandidate.W3.Prob.OctCount
