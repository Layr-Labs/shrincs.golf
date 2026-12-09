import ShrincsGolf
import ShrincsGolfCandidate.M167_2832.FtsShape
import Mathlib.Data.BitVec
import Mathlib.Tactic.NormNum

/-!
# Signing load, instance counts and leaf coordinates (`ParamsFts.lean`, `CHAMP_A` `S = 2,802 B`)

Read by the occupancy summaries (`OccSummary160`, `OccComplete`), never by the heavy tables: those
import `FtsShape.lean` only.
-/

namespace ShrincsGolfCandidate.M167_2832

/-! ### Signing load (`R_BITS = 96`: `R97_EARLY_CAP = 2^32 + 2^20`) -/

abbrev LIFETIME_SIGN : Nat := 2 ^ 40
abbrev R97_EARLY_CAP : Nat := 2 ^ 32 + 2 ^ 20
abbrev LOAD_R97 : Nat := LIFETIME_SIGN + R97_EARLY_CAP

/-! ### Hypertree instance counts and leaf coordinates -/

abbrev HT_INST : Nat := 960 * 960 * 512 * 422
abbrev M_PR : Nat := 199103610721

def htHeight : Nat → Nat
  | 0 => 10
  | 1 => 10
  | 2 => 9
  | _ => 9

def htBitOffset : Nat → Nat
  | 0 => 0
  | 1 => 10
  | 2 => 20
  | _ => 29

def htN : Nat → Nat
  | 0 => 960
  | 1 => 960
  | 2 => 512
  | _ => 422

/-- Hypertree leaf and tree index from packed 38-bit `pos`. -/
def htLeaf (l pos : Nat) : Nat := (pos / 2 ^ htBitOffset l) % 2 ^ htHeight l
def htTree (l pos : Nat) : Nat := pos / 2 ^ (htBitOffset l + htHeight l)

theorem htN_le_pow (l : Nat) : htN l ≤ 2 ^ htHeight l := by
  rcases l with _ | _ | _ | _ | k <;> simp [htN, htHeight]

end ShrincsGolfCandidate.M167_2832
