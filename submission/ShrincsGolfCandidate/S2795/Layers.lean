-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
/-!
# Shape of the four hypertree layers (`Layers.lean`)

Everything about a layer that depends on its WOTS code or tree size. Layer 0 is the bottom. No few-time, path or pair table imports
this file. Proofs should use these names, not their values.
-/

namespace ShrincsGolfCandidate.S2795

/-- Leaves of a tree, deep leaves, height, first address bit. -/
def htN : Nat → Nat | 0 => 512 | 1 => 960 | 2 => 512 | _ => 423
def htDeep : Nat → Nat | 0 => 512 | 1 => 896 | 2 => 512 | _ => 334
def htHeight : Nat → Nat | 1 => 10 | _ => 9
def htBitOffset : Nat → Nat | 0 => 0 | 1 => 9 | 2 => 19 | _ => 28
/-- Levels below the root whose nodes are hashed twice. Leaves are never among them. -/
def htDbl : Nat → Nat | 0 => 8 | 1 => 8 | 2 => 8 | _ => 7

/-- Chains, chain length, digit sum. -/
def htL : Nat → Nat | 0 => 21 | 1 => 22 | 2 => 21 | _ => 22
def htW : Nat → Nat | 0 => 55 | 1 => 43 | 2 => 55 | _ => 43
def htV : Nat → Nat | 0 => 430 | 1 => 389 | 2 => 430 | _ => 389
/-- Most chains of any layer; spaces the points of the start polynomials. -/
abbrev L_MAX : Nat := 22
/-- The decoder splits a word into a left and a right half; the left one is longer if `htL l` is odd. -/
def htLeft (l : Nat) : Nat := (htL l + 1) / 2
def htRight (l : Nat) : Nat := htL l / 2

/-- Words with digits below `htW l` and sum `htV l`; those with at most 2 digits `htW l - 1`. -/
def N_HTX : Nat → Nat | 0 => 3331520087226273024906154737497868 | 1 => 2720361991733064388581614793949184 | 2 => 3331520087226273024906154737497868 | _ => 2720361991733064388581614793949184
def N_SKIP : Nat → Nat | 0 => 3330787613049549883397301340607604 | 1 => 2715642638007470289297807338176664 | 2 => 3330787613049549883397301340607604 | _ => 2715642638007470289297807338176664
/-- Values of the part of `auth0` that the counter search carries, and radix of the top digit of the rest. -/
def htCarryT : Nat → Nat | 0 => 55857 | 1 => 68407 | 2 => 55857 | _ => 68407
def htAuth0HiRadix : Nat → Nat | 0 => 165 | 1 => 135 | 2 => 165 | _ => 135
/-- Counter caps; a leaf has no hit with probability at most `2^-htB l`. -/
def htMaxCtr : Nat → Nat | 0 => 735795 | 1 => 1092462 | 2 => 1084330 | _ => 1614943
def htB : Nat → Nat | 0 => 19 | 1 => 23 | 2 => 28 | _ => 34
/-- Failed leaves per layer that a key of the strong and of the weak tier stays below. -/
def failStrong : Nat → Nat | 0 => 610464 | 1 => 83 | 2 => 3 | _ => 1
def failWeak : Nat → Nat | 0 => 610464 | 1 => 145 | 2 => 13 | _ => 6

end ShrincsGolfCandidate.S2795
