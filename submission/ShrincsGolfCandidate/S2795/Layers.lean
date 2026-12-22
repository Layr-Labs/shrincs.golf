-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
/-!
# Shape of the four hypertree layers (`Layers.lean`)

Everything about a layer that depends on its WOTS code or tree size. Layer 0 is the bottom. No few-time, path or pair table imports
this file. Proofs should use these names, not their values.
-/

namespace ShrincsGolfCandidate.S2795

def htN : Nat → Nat | 0 => 512 | 1 => 960 | 2 => 512 | _ => 423
def htDeep : Nat → Nat | 0 => 512 | 1 => 896 | 2 => 512 | _ => 334
def htHeight : Nat → Nat | 1 => 10 | _ => 9
def htBitOffset : Nat → Nat | 0 => 0 | 1 => 9 | 2 => 19 | _ => 28

def htDbl : Nat → Nat | 0 => 8 | 1 => 8 | 2 => 8 | _ => 7

def htL : Nat → Nat | 0 => 21 | 1 => 22 | 2 => 21 | _ => 22
def htW : Nat → Nat | 0 => 55 | 1 => 43 | 2 => 55 | _ => 43
def htV : Nat → Nat | 0 => 430 | 1 => 389 | 2 => 430 | _ => 389

abbrev L_MAX : Nat := 22

def htLeft (l : Nat) : Nat := (htL l + 1) / 2
def htRight (l : Nat) : Nat := htL l / 2

def N_HTX : Nat → Nat | 0 => 3331520087226273024906154737497868 | 1 => 2720361991733064388581614793949184 | 2 => 3331520087226273024906154737497868 | _ => 2720361991733064388581614793949184
def N_SKIP : Nat → Nat | 0 => 3330787613049549883397301340607604 | 1 => 2715642638007470289297807338176664 | 2 => 3330787613049549883397301340607604 | _ => 2715642638007470289297807338176664

def htCarryT : Nat → Nat | 0 => 55857 | 1 => 68407 | 2 => 55857 | _ => 68407
def htAuth0HiRadix : Nat → Nat | 0 => 165 | 1 => 135 | 2 => 165 | _ => 135

def htMaxCtr : Nat → Nat | 0 => 735795 | 1 => 1092462 | 2 => 1084330 | _ => 1614943
def htB : Nat → Nat | 0 => 19 | 1 => 23 | 2 => 28 | _ => 34

def failStrong : Nat → Nat | 0 => 610464 | 1 => 83 | 2 => 3 | _ => 1
def failWeak : Nat → Nat | 0 => 610464 | 1 => 145 | 2 => 13 | _ => 6

end ShrincsGolfCandidate.S2795
