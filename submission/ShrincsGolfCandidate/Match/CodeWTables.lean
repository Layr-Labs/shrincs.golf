-- Modified 2026-12-18 by Kasimir. Retain the laws used by the paired route.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.S54W.Grid15
import ShrincsGolfCandidate.Match.CodeWPathFracAll
import ShrincsGolfCandidate.Match.CodeWSheetSplit
set_option debug.skipKernelTC true

namespace PWK
open Pair54 Pair54.Row Pair54.Window
open ShrincsGolfCandidate.CodeW hiding PairLe SplitLe

theorem owner_route {i : ℕ} (hi : i < 3) : Lane.Route (owners i) := by
  interval_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

end PWK

namespace Pair54.Row.Solo
open ShrincsGolfCandidate.CodeW Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 512

abbrev RankWord := List Nat

theorem sum_book {ws : List RankWord} {n : Nat} (h : ws.length = n) (f : RankWord → Nat) :
    (∑ j : Fin n, f (ws.getD j.val [])) = (ws.map f).sum := by
  subst n
  have e := List.sum_ofFn (f := f ∘ ws.get)
  rw [← List.map_ofFn, List.ofFn_get] at e
  rw [e]
  apply sum_congr rfl
  intro j _
  simp [List.getD_eq_getElem?_getD, j.isLt]

abbrev Runs := List (RankWord × Nat)
def unpack (xs : Runs) := xs.flatMap fun p => List.replicate p.2 p.1

theorem unpack_sum (xs : Runs) (f : RankWord → Nat) :
    ((unpack xs).map f).sum = (xs.map fun p => p.2 * f p.1).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [unpack,List.flatMap_cons,List.map_append,List.map_replicate,
      List.sum_append,List.sum_replicate,smul_eq_mul,List.map_cons,List.sum_cons] at *
    rw [ih]

end Pair54.Row.Solo

namespace ShrincsGolfCandidate.CodeW
open Pair54 Pair54.Row Pair54.Local11

/-- Beyond the clipped part, reuse an upper bound at the next certified load. -/
def nextLoad (q : ℕ) : ℕ :=
  if q ≤ 44 then q else if q ≤ 48 then 48 else if q ≤ 52 then 52
  else if q ≤ 56 then 56 else if q ≤ 64 then 64 else 128

noncomputable def meanNum (upper : ℕ → ℕ → ℕ) (i q : ℕ) : ℕ :=
  if q = 0 then 0 else if q ≤ 28 then (Window.source7 i q).mean else upper i (nextLoad q)

def HighMeans (upper : ℕ → ℕ → ℕ) : Prop :=
  ∀ i < 3, ∀ q, (29 ≤ q ∧ q ≤ 44) ∨ q ∈ [48,52,56,64,128] →
    marginal (Row.owners i) q 1 ≤ Loss.units 200 (upper i q)

end ShrincsGolfCandidate.CodeW
