-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.Params
import Mathlib.Algebra.BigOperators.Intervals

namespace ShrincsGolfCandidate.S2795

def cntW (w : Nat) : Nat → Nat → Nat
  | 0, s => if s = 0 then 1 else 0
  | k + 1, s => ∑ d ∈ Finset.range w, if d ≤ s then cntW w k (s - d) else 0

def digFind (w k s : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, d, r => (d, r)
  | fuel + 1, d, r =>
    let c := if d ≤ s then cntW w k (s - d) else 0
    if r < c then (d, r) else digFind w k s fuel (d + 1) (r - c)

def unrankHalf (w : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k + 1, s, r => let x := digFind w k s w 0 r; x.1 :: unrankHalf w k (s - x.1) x.2

def splitFind (w h g V : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, s0, r => (s0, r)
  | fuel + 1, s0, r =>
    let c := cntW w h s0 * cntW w g (V - s0)
    if r < c then (s0, r) else splitFind w h g V fuel (s0 + 1) (r - c)

def unrankWots (l r : Nat) : List Nat :=
  let x := splitFind (htW l) (htLeft l) (htRight l) (htV l) (htV l) 0 r
  let R := cntW (htW l) (htRight l) (htV l - x.1)
  unrankHalf (htW l) (htLeft l) x.1 (x.2 / R) ++ unrankHalf (htW l) (htRight l) (htV l - x.1) (x.2 % R)

def WotsOK (l : Nat) (v : List Nat) : Prop := v.length = htL l ∧ (∀ d ∈ v, d < htW l) ∧ v.sum = htV l

def startsOf (l : Nat) (v : List Nat) : Nat := v.count (htW l - 1)
def skipOK (l : Nat) (v : List Nat) : Bool := decide (startsOf l v ≤ START_MAX)

def hWotsX (ans : BitVec 256) : Nat := (ans.extractLsb' 0 144).toNat

def decodeHWots (l : Nat) (ans : BitVec 256) : Option (List Nat × Nat) :=
  let x := hWotsX ans
  if x < K_HIT_144 * htCarryT l * N_HTX l then some (unrankWots l (x % N_HTX l), x / N_HTX l % htCarryT l) else none

def decodeHWotsTarget (l target : Nat) (ans : BitVec 256) : Option (List Nat) :=
  match decodeHWots l ans with
  | some (v, c) => if c = target then some v else none
  | none => none

end ShrincsGolfCandidate.S2795
