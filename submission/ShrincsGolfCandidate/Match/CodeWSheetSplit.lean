-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWPathFracAll
import ShrincsGolfCandidate.S54W.Bills8

/-! The three split tables use the same entries as the nine window sums.
The window weights start at load one. Load zero has no visitors. -/
namespace ShrincsGolfCandidate.CodeW.SheetSplit

def column (j : Nat) : List (List Nat) :=
  Pair54.Window.dataNew.map fun rows => 0 :: rows.map fun row => row.getD j 0

def Hc := column 0
def Lc := column 1
def Pu := column 2

theorem column_succ (j i q : Nat) :
    Sheet.at2 (column j) i (q+1) =
      (((Pair54.Window.dataNew.getD i []).getD q []).getD j 0) := by
  simp only [Sheet.at2, column, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases Pair54.Window.dataNew[i]? with
  | none => simp
  | some rows =>
    simp only [Option.map_some, Option.getD_some, List.getElem?_cons_succ, List.getElem?_map]
    cases rows[q]? <;> simp

theorem column_zero (j i : Nat) : Sheet.at2 (column j) i 0 = 0 := by
  simp only [Sheet.at2, column, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases Pair54.Window.dataNew[i]? <;> simp

theorem split_zero (i U : Nat) [NeZero U] :
    Route.SplitLe U 0 (Sheet.at2 Hc i 0 / 2^140) (Sheet.at2 Lc i 0 / 2^165)
      (Sheet.at2 Pu i 0 / 2^320) := by
  simp only [Hc, Lc, Pu, column_zero, Nat.cast_zero, zero_div]
  exact Pair54.Row.empty_split U

end ShrincsGolfCandidate.CodeW.SheetSplit
