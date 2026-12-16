-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Sampler10
import ShrincsGolfCandidate.S54W.Head0
import ShrincsGolfCandidate.S54W.Head1
import ShrincsGolfCandidate.S54W.Project
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
namespace Pair54.Row.CDF
open ShrincsGolfCandidate.CodeW (umean umean_prod umean_const)

-- Strict coordinate cutoffs give the zero border in the four head grids.
abbrev Words := List (List Nat)
def read (T : P512G.T4) (i j k l : Nat) :=
  ((((T.getD i []).getD j []).getD k []).getD l 0)
def below (d n : Nat) (w : List Nat) := decide (w.getD d 0 < n)
def atD (d n : Nat) (w : List Nat) := w.getD d 0 == n
def mass (ws : Words) (i j k l : Nat) :=
  ((((ws.filter (atD 0 i)).filter (atD 1 j)).filter (below 2 k)).countP (below 3 l))
def line (ws : Words) (T : P512G.T4) (i j C D : Nat) :=
  (List.range C).all fun k => (List.range D).all fun l =>
    if i == 0 || j == 0 then read T i j k l == 0
    else read T i j k l + read T (i-1) (j-1) k l ==
      read T i (j-1) k l + read T (i-1) j k l + mass ws (i-1) (j-1) k l
def block (ws : Words) (T : P512G.T4) (i B C D : Nat) :=
  (List.range B).all fun j => line ws T i j C D
def Grid (ws : Words) (T : P512G.T4) (A B C D : Nat) :=
  ∀ i < A, block ws T i B C D = true

theorem initial : Grid first Head0.ranks 6 8 10 10 := by
  intro i hi
  interval_cases i <;> decide +kernel
theorem narrowRaw : Grid raw Split.ranks0 8 8 9 7 := by
  intro i hi
  interval_cases i <;> decide +kernel
theorem narrowSynth : Grid synth Split.ranks1 7 8 9 7 := by
  intro i hi
  interval_cases i <;> decide +kernel
theorem broad : Grid wide Head1.ranks 9 9 8 5 := by
  intro i hi
  interval_cases i <;> decide +kernel
end Pair54.Row.CDF
