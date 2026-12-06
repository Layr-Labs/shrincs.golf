import ShrincsGolfCandidate.F5_2871.Requests

/-!
# Radix-39 top symbol of a node

A chain node `(lo64, hi62, quint)` has the top symbol `5 * (hi62 >>> 59) + quint` (40 combinations of
the top three `hi` bits and the base-5 digit); a Merkle node `(lo64, hi61, quint)` has
`5 * (hi61 >>> 58) + quint`. Hash-derived nodes take only the 39 symbols `0 .. 38`, i.e. the
combination (top three bits `= 7`, quint `= 4`) never occurs. The wire transmits the symbol as one
base-39 digit.
-/

namespace ShrincsGolfCandidate.F5_2871.Top39

open ShrincsGolfCandidate.F5_2871.Requests

/-- Top symbol of a chain node: `5 * (hi62 / 2^59) + quint`, in `0 .. 39`. -/
def topC (n : NodeC) : Nat := 5 * (n.2.1.toNat / 2 ^ 59) + n.2.2.val

/-- Top symbol of a Merkle node: `5 * (hi61 / 2^58) + quint`, in `0 .. 39`. -/
def topM (n : NodeM) : Nat := 5 * (n.2.1.toNat / 2 ^ 58) + n.2.2.val

/-- A chain node is valid when its top symbol is a base-39 digit. -/
def ValidC (n : NodeC) : Prop := topC n < 39

/-- A Merkle node is valid when its top symbol is a base-39 digit. -/
def ValidM (n : NodeM) : Prop := topM n < 39

instance (n : NodeC) : Decidable (ValidC n) := by unfold ValidC; infer_instance
instance (n : NodeM) : Decidable (ValidM n) := by unfold ValidM; infer_instance

/-! ### Hash-derived nodes are valid (radix-39 top symbol `t = w2 % 39`) -/

theorem loNodeC_hi_toNat (x : BitVec 256) :
    (loNodeC x).2.1.toNat = (x.extractLsb' 64 59).toNat + 2 ^ 59 * (top39Of x / 5) := by
  have h1 := (x.extractLsb' 64 59).isLt
  have h2 := top39Of_lt x
  simp only [loNodeC, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  omega

theorem loNodeM_hi_toNat (x : BitVec 256) :
    (loNodeM x).2.1.toNat = (x.extractLsb' 64 58).toNat + 2 ^ 58 * (top39Of x / 5) := by
  have h1 := (x.extractLsb' 64 58).isLt
  have h2 := top39Of_lt x
  simp only [loNodeM, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  omega

theorem loNodeC_quint (x : BitVec 256) : (loNodeC x).2.2.val = top39Of x % 5 := rfl

theorem loNodeM_quint (x : BitVec 256) : (loNodeM x).2.2.val = top39Of x % 5 := rfl

/-- The top symbol of a hash-derived chain node is `t = w2 % 39`. -/
theorem topC_loNodeC (x : BitVec 256) : topC (loNodeC x) = top39Of x := by
  unfold topC
  rw [loNodeC_hi_toNat, loNodeC_quint]
  have h1 := (x.extractLsb' 64 59).isLt
  omega

/-- The top symbol of a hash-derived Merkle node is `t = w2 % 39`. -/
theorem topM_loNodeM (x : BitVec 256) : topM (loNodeM x) = top39Of x := by
  unfold topM
  rw [loNodeM_hi_toNat, loNodeM_quint]
  have h1 := (x.extractLsb' 64 58).isLt
  omega

theorem loNodeC_valid (x : BitVec 256) : ValidC (loNodeC x) := by
  unfold ValidC; rw [topC_loNodeC]; exact top39Of_lt x

theorem loNodeM_valid (x : BitVec 256) : ValidM (loNodeM x) := by
  unfold ValidM; rw [topM_loNodeM]; exact top39Of_lt x

/-- Low `123` bits of the answer are determined by a hash-derived chain node. -/
theorem loNodeC_low (x : BitVec 256) :
    x.toNat % 2 ^ 123 = (loNodeC x).1.toNat + 2 ^ 64 * ((loNodeC x).2.1.toNat % 2 ^ 59) := by
  rw [loNodeC_hi_toNat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (x.extractLsb' 64 59).isLt]
  simp only [loNodeC, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_zero, Nat.div_one]
  rw [show (123 : Nat) = 64 + 59 by decide, pow_add, Nat.mod_mul]

/-- Low `122` bits of the answer are determined by a hash-derived Merkle node. -/
theorem loNodeM_low (x : BitVec 256) :
    x.toNat % 2 ^ 122 = (loNodeM x).1.toNat + 2 ^ 64 * ((loNodeM x).2.1.toNat % 2 ^ 58) := by
  rw [loNodeM_hi_toNat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (x.extractLsb' 64 58).isLt]
  simp only [loNodeM, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_zero, Nat.div_one]
  rw [show (122 : Nat) = 64 + 58 by decide, pow_add, Nat.mod_mul]

end ShrincsGolfCandidate.F5_2871.Top39

namespace ShrincsGolfCandidate.F5_2871.Requests

/-- Public-key / tree-root 2-word projection of an oracle answer: the packed radix-39 Merkle node
    `packNodeM (loNodeM x)` (as opposed to the WOTS digest parse `merkleWords`). -/
def rootWords (x : BitVec 256) : Node := packNodeM (loNodeM x)

end ShrincsGolfCandidate.F5_2871.Requests
