import ShrincsGolfCandidate.M167_2832.SmallKeygen.Support

open ShrincsGolf ShrincsGolf.Riscv
open RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv

namespace ShrincsGolfCandidate.M167_2832.SmallKeygen.StackFrame

def reservedOffset (difference : Nat) : Prop :=
  difference % 72 = 56 ∨ difference % 72 = 16 ∨ difference % 72 = 8

def reserved (address : Word) : Prop :=
  0x4000 ≤ address.toNat ∧ reservedOffset (MEMORY_BYTES - address.toNat)

def aligned (parent : Nat) : Prop := (MEMORY_BYTES - parent) % 72 = 0

def address (parent offset : Nat) : Word := BitVec.ofNat 64 (parent - 72 + offset)

theorem address_toNat {parent offset : Nat} (floor : 72 ≤ parent)
    (ceiling : parent ≤ MEMORY_BYTES) (inside : offset < 72) :
    (address parent offset).toNat = parent - 72 + offset := by
  unfold address
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  unfold MEMORY_BYTES at ceiling
  omega

theorem child_aligned {parent : Nat} (floor : 72 ≤ parent) (ceiling : parent ≤ MEMORY_BYTES)
    (h : aligned parent) : aligned (parent - 72) := by
  unfold aligned at *
  rw [show MEMORY_BYTES - (parent - 72) = MEMORY_BYTES - parent + 72 by omega]
  simpa using h

theorem address_class {parent offset : Nat} (floor : 0x4000 + 72 ≤ parent)
    (ceiling : parent ≤ MEMORY_BYTES) (alignment : aligned parent) (inside : offset < 72) :
    reserved (address parent offset) ↔ offset = 16 ∨ offset = 56 ∨ offset = 64 := by
  have hFloor : 72 ≤ parent := by omega
  unfold reserved reservedOffset
  rw [address_toNat hFloor ceiling inside]
  rw [show MEMORY_BYTES - (parent - 72 + offset) = MEMORY_BYTES - parent + (72 - offset) by omega]
  unfold aligned at alignment
  change 0x4000 ≤ _ ∧ _ ↔ _
  simp only [show 0x4000 ≤ parent - 72 + offset by omega, true_and]
  rw [Nat.add_mod, alignment, Nat.zero_add, Nat.mod_mod]
  omega

theorem stored_address_disjoint {parent offset : Nat} (floor : 0x4000 + 72 ≤ parent)
    (ceiling : parent ≤ MEMORY_BYTES) (alignment : aligned parent)
    (written : offset = 0 ∨ offset = 8 ∨ offset = 24 ∨ offset = 32 ∨ offset = 40 ∨ offset = 48) :
    ¬ reserved (address parent offset) := by
  have inside : offset < 72 := by omega
  rw [address_class floor ceiling alignment inside]
  omega

theorem query_range_valid {parent : Nat} (floor : 0x4000 + 72 ≤ parent)
    (ceiling : parent ≤ MEMORY_BYTES) :
    (address parent 8).toNat + 64 ≤ MEMORY_BYTES := by
  rw [address_toNat (by omega) ceiling (by decide)]
  omega

theorem address_outside_parent {parent offset : Nat} (floor : 72 ≤ parent)
    (ceiling : parent ≤ MEMORY_BYTES) (inside : offset < 72) :
    (address parent offset).toNat < parent := by
  rw [address_toNat floor ceiling inside]
  omega

end ShrincsGolfCandidate.M167_2832.SmallKeygen.StackFrame
