import Mathlib.Data.BitVec
import Mathlib.Tactic.NormNum

/-!
# Shape of the few-time code (`FtsShape.lean`)

Rounds, rank radices, codeword counts, digit caps and digit sums. The heavy `Occ*` / `PairDP*` tables import this file
and nothing about positions, signing load, hashing or the wire format, so those settings can change without
rebuilding a table. Keep it free of everything else.
-/

namespace ShrincsGolfCandidate.M167_2832

/-! ### Zero-Guard Sparse De Bruijn BGS-CC FTS parameters (`u = 16`, `R = 12`, `L11 = 2 G+lgt`) -/

abbrev BGS_U : Nat := 16
abbrev BGS_U_LOG : Nat := 4
abbrev BGS_ROUNDS : Nat := 12

abbrev BGS_E0 : Nat := 11
abbrev BGS_EM : Nat := 9
abbrev BGS_EL : Nat := 20

/-- Rank radices of the `H_msg` digest fields (`rk0 : Fin BGS_N0`, `rkM k : Fin BGS_NM`, `rk11 : Fin BGS_NL`).
    Weighted codeword law (all rounds `0..11`): a rank maps to a codeword through the cumulative table of
    `OccLocalWCut0.wt0` / `OccLocalWCutM.wtM` / `OccLocalWCutL.wtL` (`BgsCode.cumIdx`, `BgsCode.wordOfRank`). -/
abbrev BGS_N0 : Nat := 512
abbrev BGS_NM : Nat := 2048
abbrev BGS_NL : Nat := 512

/-- Codeword counts of round `0`, middle rounds, and round `11` (`sw shape{0,M,L} 0 E{0,M,L}`). -/
abbrev BGS_CW0 : Nat := 311
abbrev BGS_CWM : Nat := 167
abbrev BGS_CWL : Nat := 143

/-- Aliases of the rank radices (prefer `BGS_N0` / `BGS_NM` / `BGS_NL`). -/
abbrev BGS_WT0 : Nat := BGS_N0
abbrev BGS_WTM : Nat := BGS_NM
abbrev BGS_WTL : Nat := BGS_NL

def cap0 : Nat → Nat
  | 0 => 6 | 1 => 8 | 2 => 9 | 3 => 9 | _ => 0

def capM : Nat → Nat
  | 0 => 6 | 1 => 7 | 2 => 7 | 3 => 4 | _ => 0

def capL : Nat → Nat
  | 0 => 9 | 1 => 14 | 2 => 19 | _ => 0

/-- Round `ri ∈ 0..11` depth `L` (`4` for `r = 0..10`, `2` for `r = 11`). -/
def bgsRoundL (ri : Nat) : Nat := if ri = 11 then 2 else 4

/-- Round `ri ∈ 0..11` cap at index `d` (`d < 4` for `r = 0..10`; `d < 3` for `r = 11`, `d = 2` is guard). -/
def bgsRoundCap (ri d : Nat) : Nat :=
  if ri = 0 then cap0 d else if ri = 11 then capL d else capM d

/-- Round `ri ∈ 0..11` target digit sum `E`. -/
def bgsRoundE (ri : Nat) : Nat :=
  if ri = 0 then BGS_E0 else if ri = 11 then BGS_EL else BGS_EM

/-- Round `ri ∈ 0..11` codebook size (codeword count; the rank radices are `BGS_N0` / `BGS_NM` / `BGS_NL`). -/
def bgsRoundN (ri : Nat) : Nat :=
  if ri = 0 then BGS_CW0 else if ri = 11 then BGS_CWL else BGS_CWM

end ShrincsGolfCandidate.M167_2832
