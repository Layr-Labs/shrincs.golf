-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.CenSplit
import ShrincsGolfCandidate.S2795.FireNum

/-! # Firewall: loads and the final sum (`FireLoad.lean`)

As in `CenLoad` and `CenSplit`, but with load weights that are not rounded up to `2^-120`: the firewall is smaller than that. -/

namespace ShrincsGolfCandidate.S2795.Fire

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795.Security
open ShrincsGolfCandidate.S2795.Cen
open scoped BigOperators ENNReal

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

/-- Poisson weight of load `j` at one end of the weight range. -/
def wE (y k j : Nat) : ℚ := (((Sheet.LD * Sheet.slot k) ^ j * (Sheet.ex.getD (3 * k + y) (0, 0)).2 : Nat) : ℚ) / ((Nat.factorial j * Sheet.Y y ^ j * 2 ^ 160 : Nat) : ℚ)
def wF (k j : Nat) : ℚ := max (wE 0 k j) (wE 2 k j)
variable {S : Finset HTPos} {P : Prm Salt GoodDigest}

/-! ### The gap -/

def fireK (k : Nat) : ℚ := (List.range 128).foldl (fun s i => s + wF k (i + 1) * gB k (i + 1)) 0
theorem foldl_sum (f : Nat → ℚ) (n : Nat) : (List.range n).foldl (fun s i => s + f i) 0 = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; rfl

end ShrincsGolfCandidate.S2795.Fire
