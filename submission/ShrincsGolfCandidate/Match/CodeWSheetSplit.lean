import ShrincsGolfCandidate.Match.CodeWPathFracAll
import ShrincsGolfCandidate.S54W.Bills8
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.CodeW.SheetSplit
def column (j : Nat) : List (List Nat) :=
  Pair54.Window.dataNew.map fun rows => 0 :: rows.map fun row => row.getD j 0
def Hc := column 0
def Lc := column 1
def Pu := column 2
end ShrincsGolfCandidate.CodeW.SheetSplit
