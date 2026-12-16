-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.Params

/-!
# Chain starts: one polynomial over a prime field for four neighbouring leaves (`Starts.lean`)

Group `g` of a tree holds leaves `4g, ..., 4g + 3`. Its PRF answers, read as one integer (first answer lowest), are reduced
jointly to base-`P_F` digits: the coefficients. At most 2 starts per leaf are disclosed, so a group of `n` leaves needs `2n + 1`
coefficients: 9 from 5 answers, and 7 from 4 answers for the last group of layer 3, which has 3 leaves.
-/

namespace ShrincsGolfCandidate.S2795

/-- The prime just below the chain radix. -/
abbrev P_F : Nat := 140 * 2 ^ 121 - 89

theorem p_lt_chain : P_F < CHAIN_RADIX := by decide

/-- Leaves in group `g` of a tree of layer `l`, PRF calls and coefficients of a group. -/
def grpLeaves (l g : Nat) : Nat := min 4 (htN l - 4 * g)
def grpCalls (l g : Nat) : Nat := grpLeaves l g + 1
def grpCoefs (l g : Nat) : Nat := 2 * grpLeaves l g + 1
/-- Groups of a tree. -/
def nGrps (l : Nat) : Nat := (htN l + 3) / 4

/-- PRF answers as one integer, first answer lowest. -/
def joinAns : List (BitVec 256) → Nat
  | [] => 0
  | a :: as => a.toNat + 2 ^ 256 * joinAns as

/-- `n` base-`P_F` digits of `X`, lowest first. -/
def coefsOf : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, X => X % P_F :: coefsOf n (X / P_F)

/-- Value of the polynomial at `x`, modulo `P_F` (Horner). -/
def polyAt (x : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => (c + x * polyAt x cs) % P_F

/-- Start of chain `ch` of leaf `lf`: the group's polynomial at `L_MAX (lf mod 4) + ch + 1`, a point between 1 and 88. -/
def startOf (coefs : List Nat) (lf ch : Nat) : Node := BitVec.ofNat 129 (polyAt (L_MAX * (lf % 4) + ch + 1) coefs)

theorem polyAt_lt (x : Nat) : ∀ cs, polyAt x cs < P_F
  | [] => by rw [polyAt]; decide
  | _ :: _ => Nat.mod_lt _ (by decide)

theorem inChain_startOf (coefs : List Nat) (lf ch : Nat) : InChain (startOf coefs lf ch) := by
  have h := polyAt_lt (L_MAX * (lf % 4) + ch + 1) coefs
  unfold InChain startOf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h.trans (p_lt_chain.trans chainRadix_lt))]
  exact h.trans p_lt_chain

end ShrincsGolfCandidate.S2795
