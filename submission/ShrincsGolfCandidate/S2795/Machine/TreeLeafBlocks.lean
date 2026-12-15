import ShrincsGolfCandidate.S2795.Machine.TreeLeafBase

/-! # Lane T1: active straight-line blocks and helpers -/

namespace ShrincsGolfCandidate.S2795.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

def lfB : List (BitVec 32) := (CODE_ht_leaf_s1.drop 0).take 6
def lfG : List (BitVec 32) := (CODE_ht_leaf_s3.drop 1).take 4
shrincs_block lfBSym := symRun {} lfB 0x1000#64 30
shrincs_block lfGSym := symRun {} lfG 0x1000#64 30

/-- Addresses as numbers. -/
macro "natw" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] $(loc)?)

/-- Obligations of a block once the registers are rewritten: valid accesses and different addresses. -/
macro "oblw" : tactic => `(tactic| (
  repeat' with_reducible apply And.intro
  all_goals first
    | exact True.intro
    | (apply accessValid_of_nat <;> natw <;> omega)
    | (intro h; have h' := congrArg BitVec.toNat h; natw at h'; omega)))

/-- Read back from a list of stores. -/
macro "memw" : tactic => `(tactic| (
  repeat first
    | (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; natw; (try omega); done))
    | (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; natw at h'; omega))
  try rfl))

theorem shl_ofNat (n k : Nat) : (BitVec.ofNat 64 n <<< k : Word) = BitVec.ofNat 64 (n * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

/-- Addresses below the old stack pointer, without arithmetic on numbers near `2 ^ 64`. -/
theorem below_sp (F n m k : Nat) (h : n + m = 2 ^ 64 + k) : (BitVec.ofNat 64 (F + n) + BitVec.ofNat 64 m : Word) = BitVec.ofNat 64 (F + k) := by
  apply BitVec.eq_of_toNat_eq
  rw [← BitVec.ofNat_add, Nat.add_assoc, h, Nat.add_left_comm, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_mod_left]

end ShrincsGolfCandidate.S2795.Machine.TreeT
