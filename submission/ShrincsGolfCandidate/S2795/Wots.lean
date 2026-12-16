-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.Params
import Mathlib.Algebra.BigOperators.Intervals

/-!
# WOTS words: all digit vectors with digits below `w` and sum `V` (`Wots.lean`)

Unranking splits a word into two halves: the sum of the left half ascending, then the left rank, then the right rank; inside a
half the first digit first, ascending.
-/

namespace ShrincsGolfCandidate.S2795

/-- Words of `k` digits below `w` with digit sum `s`. -/
def cntW (w : Nat) : Nat → Nat → Nat
  | 0, s => if s = 0 then 1 else 0
  | k + 1, s => ∑ d ∈ Finset.range w, if d ≤ s then cntW w k (s - d) else 0

/-- First digit at or after `d` of word number `r`, and the rank that is left. -/
def digFind (w k s : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, d, r => (d, r)
  | fuel + 1, d, r =>
    let c := if d ≤ s then cntW w k (s - d) else 0
    if r < c then (d, r) else digFind w k s fuel (d + 1) (r - c)

def unrankHalf (w : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k + 1, s, r => let x := digFind w k s w 0 r; x.1 :: unrankHalf w k (s - x.1) x.2

/-- Sum of the left half at or after `s0` of word number `r`, and the rank that is left. -/
def splitFind (w h g V : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, s0, r => (s0, r)
  | fuel + 1, s0, r =>
    let c := cntW w h s0 * cntW w g (V - s0)
    if r < c then (s0, r) else splitFind w h g V fuel (s0 + 1) (r - c)

/-- Word number `r` of layer `l`. -/
def unrankWots (l r : Nat) : List Nat :=
  let x := splitFind (htW l) (htLeft l) (htRight l) (htV l) (htV l) 0 r
  let R := cntW (htW l) (htRight l) (htV l - x.1)
  unrankHalf (htW l) (htLeft l) x.1 (x.2 / R) ++ unrankHalf (htW l) (htRight l) (htV l - x.1) (x.2 % R)

/-- A word of layer `l`. -/
def WotsOK (l : Nat) (v : List Nat) : Prop := v.length = htL l ∧ (∀ d ∈ v, d < htW l) ∧ v.sum = htV l

/-- Digits `w - 1` disclose the start of the chain; the signer skips words with more than 2 of them. -/
def startsOf (l : Nat) (v : List Nat) : Nat := v.count (htW l - 1)
def skipOK (l : Nat) (v : List Nat) : Bool := decide (startsOf l v ≤ START_MAX)

/-- Low 144 bits of the counter hash: word number, then the carried part of `auth0`. -/
def hWotsX (ans : BitVec 256) : Nat := (ans.extractLsb' 0 144).toNat

def decodeHWots (l : Nat) (ans : BitVec 256) : Option (List Nat × Nat) :=
  let x := hWotsX ans
  if x < K_HIT_144 * htCarryT l * N_HTX l then some (unrankWots l (x % N_HTX l), x / N_HTX l % htCarryT l) else none

/-- The signer needs the carry of its own `auth0`. -/
def decodeHWotsTarget (l target : Nat) (ans : BitVec 256) : Option (List Nat) :=
  match decodeHWots l ans with
  | some (v, c) => if c = target then some v else none
  | none => none

end ShrincsGolfCandidate.S2795
