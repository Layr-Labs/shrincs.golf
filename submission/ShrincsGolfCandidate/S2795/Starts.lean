-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.Params

namespace ShrincsGolfCandidate.S2795

abbrev P_F : Nat := 140 * 2 ^ 121 - 89

theorem p_lt_chain : P_F < CHAIN_RADIX := by decide

def grpLeaves (l g : Nat) : Nat := min 4 (htN l - 4 * g)
def grpCalls (l g : Nat) : Nat := grpLeaves l g + 1
def grpCoefs (l g : Nat) : Nat := 2 * grpLeaves l g + 1

def nGrps (l : Nat) : Nat := (htN l + 3) / 4

def joinAns : List (BitVec 256) → Nat
  | [] => 0
  | a :: as => a.toNat + 2 ^ 256 * joinAns as

def coefsOf : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, X => X % P_F :: coefsOf n (X / P_F)

def polyAt (x : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => (c + x * polyAt x cs) % P_F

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
