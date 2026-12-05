import ShrincsGolfCandidate.Bgs4.Machine.BuildTreeSub

/-! Bounds and register preservation for the signer’s tree-building wrappers. -/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignBuildTree

open RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4.Machine.BuildTree

/-- Step upper bound for a full `ht_build_tree` call of height `height`. -/
def htBuildTreeMaxSteps (height : Nat) : Nat := subtreeMaxSteps height + 20

/-- Cycle upper bound for a full `ht_build_tree` call of height `height`. -/
def htBuildTreeMaxCycles (height : Nat) : Nat := subtreeMaxCycles height + 20

theorem hbtBodyClob_of_htBuildTreeClob (r : Reg)
    (hr : r ∉ htBuildTreeClob) (h1 : r ≠ .x1) (h2 : r ≠ .x2) (h22 : r ≠ .x22)
    (h23 : r ≠ .x23) (h24 : r ≠ .x24) (h25 : r ≠ .x25) : r ∉ hbtBodyClob := by
  cases r <;> simp_all [hbtBodyClob, htBuildTreeClob]

end ShrincsGolfCandidate.Bgs4.Machine.SignBuildTree
