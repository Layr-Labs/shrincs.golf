import ShrincsGolf
import Mathlib.Data.BitVec
import Mathlib.Tactic.NormNum

/-!
# `M167_2832` FTS-Only Parameters (`FtsParams.lean`)

Split from `Params.lean` so WOTS/HT/PIS-2/`S_BYTES` edits do not invalidate
`BgsCode`, `Occ*`, or `PairDP*` `.olean` caches.
-/

namespace ShrincsGolfCandidate.M167_2832

/-! ### Zero-Guard Sparse De Bruijn BGS-CC FTS parameters (`u = 16`, `R = 12`, `L11 = 2 G+lgt`) -/

abbrev BGS_U : Nat := 16
abbrev BGS_U_LOG : Nat := 4
abbrev BGS_ROUNDS : Nat := 12

abbrev BGS_E0 : Nat := 12
abbrev BGS_EM : Nat := 10
abbrev BGS_EL : Nat := 21

abbrev BGS_N0 : Nat := 402
abbrev BGS_NM : Nat := 212
abbrev BGS_NL : Nat := 171

def cap0 : Nat → Nat
  | 0 => 7 | 1 => 9 | 2 => 10 | 3 => 10 | _ => 0

def capM : Nat → Nat
  | 0 => 7 | 1 => 8 | 2 => 8 | 3 => 4 | _ => 0

def capL : Nat → Nat
  | 0 => 10 | 1 => 16 | 2 => 20 | _ => 0

/-- Round `ri ∈ 0..11` depth `L` (`4` for `r = 0..10`, `2` for `r = 11`). -/
def bgsRoundL (ri : Nat) : Nat := if ri = 11 then 2 else 4

/-- Round `ri ∈ 0..11` cap at index `d` (`d < 4` for `r = 0..10`; `d < 3` for `r = 11`, `d = 2` is guard). -/
def bgsRoundCap (ri d : Nat) : Nat :=
  if ri = 0 then cap0 d else if ri = 11 then capL d else capM d

/-- Round `ri ∈ 0..11` target digit sum `E`. -/
def bgsRoundE (ri : Nat) : Nat :=
  if ri = 0 then BGS_E0 else if ri = 11 then BGS_EL else BGS_EM

/-- Round `ri ∈ 0..11` codebook size `N`. -/
def bgsRoundN (ri : Nat) : Nat :=
  if ri = 0 then BGS_N0 else if ri = 11 then BGS_NL else BGS_NM

end ShrincsGolfCandidate.M167_2832
