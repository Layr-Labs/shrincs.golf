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
/-- Top levels of a path whose nodes have fixed signature slots (the lower ones depend on the leaf). Every node below the root
is hashed twice (`htNodeExtra`). -/
def htDbl : Nat → Nat | 0 => 8 | 1 => 8 | 2 => 8 | _ => 7
/-- Extra hash calls of a WOTS leaf: layer 3's leaves are hashed twice. -/
def htLeafExtra (l : Nat) : Nat := if l = 3 then 1 else 0

/-- Chains, chain length, digit sum. -/
def htL : Nat → Nat | 0 => 21 | 1 => 22 | 2 => 21 | _ => 22
def htW : Nat → Nat | 0 => 55 | 1 => 43 | 2 => 55 | _ => 43
def htV : Nat → Nat | 0 => 427 | 1 => 388 | 2 => 427 | _ => 388
/-- Most chains of any layer; spaces the points of the start polynomials. -/
abbrev L_MAX : Nat := 22
/-- The decoder splits a word into a left and a right half; the left one is longer if `htL l` is odd. -/
def htLeft (l : Nat) : Nat := (htL l + 1) / 2
def htRight (l : Nat) : Nat := htL l / 2

/-- Words with digits below `htW l` and sum `htV l`; those with at most 2 digits `htW l - 1`. -/
def N_HTX : Nat → Nat | 0 => 3078542694075661572406486231252707 | 1 => 2662740290907438572826736044497633 | 2 => 3078542694075661572406486231252707 | _ => 2662740290907438572826736044497633
def N_SKIP : Nat → Nat | 0 => 3077917547119506313957514858887575 | 1 => 2658239018547229329942730521877862 | 2 => 3077917547119506313957514858887575 | _ => 2658239018547229329942730521877862
/-- Values of the part of `auth0` that the counter search carries, and radix of the top digit of the rest. -/
def htCarryT : Nat → Nat | 0 => 60448 | 1 => 69887 | 2 => 60448 | _ => 69887
def htAuth0HiRadix : Nat → Nat | 0 => 152 | 1 => 132 | 2 => 152 | _ => 66
/-- Counter caps; a leaf has no hit with probability at most `2^-htB l`. -/
def htMaxCtr : Nat → Nat | 0 => 838154 | 1 => 1019005 | 2 => 1047692 | _ => 1407197
def htB : Nat → Nat | 0 => 20 | 1 => 21 | 2 => 25 | _ => 29
/-- Failed leaves per layer that a key of the strong and of the weak tier stays below. -/
def failStrong : Nat → Nat | 0 => 305232 | 1 => 284 | 2 => 4 | _ => 1
def failWeak : Nat → Nat | 0 => 305232 | 1 => 365 | 2 => 17 | _ => 8

end ShrincsGolfCandidate.S2795
