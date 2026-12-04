import ShrincsGolfCandidate.ShrincsRvBytes
import ShrincsGolfCandidate.LegacyGolf

/-!
# Input-buffer loading

Word-aligned buffer writes preserve memory outside their written words. For
buffers that do not wrap the address space, each complete word matches the
corresponding little-endian slice of the contract input.
-/

namespace ShrincsGolfCandidate.ShrincsLoading
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
theorem write_frame (bs : List (BitVec 8)) (s : MachineState) (base addr : Word)
    (h : ∀ i : Nat, 8 * i < bs.length → addr ≠ base + BitVec.ofNat 64 (8 * i)) :
    (s.writeBytesAsWords base bs).getMem addr = s.getMem addr := by
  generalize hn : bs.length = n
  induction n using Nat.strong_induction_on generalizing bs s base with
  | h n ih =>
    cases bs with
    | nil => simp
    | cons b bs =>
      rw [MachineState.writeBytesAsWords]
      rw [ih ((b :: bs).drop 8).length (by simp at hn ⊢; omega) ((b :: bs).drop 8)]
      · apply MachineState.getMem_setMem_ne
        simpa using h 0 (by simp)
      · intro i hi
        have hn := h (i + 1) (by simp at hi ⊢; omega)
        have he : base + 8 + BitVec.ofNat 64 (8 * i) =
            base + BitVec.ofNat 64 (8 * (i + 1)) := by
          rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, BitVec.add_assoc]
          congr 1
          exact BitVec.add_comm _ _
        rwa [he]
      · rfl

/-- A loaded doubleword contains the corresponding eight source bytes. -/
theorem written_word (k : Nat) (bs : List (BitVec 8)) (s : MachineState) (base : Word)
    (hin : 8 * k < bs.length) (hbound : base.toNat + bs.length + 8 < 2 ^ 64) :
    (s.writeBytesAsWords base bs).getMem (base + BitVec.ofNat 64 (8 * k)) =
      bytesToWordLE ((bs.drop (8 * k)).take 8) := by
  induction k generalizing bs s base with
  | zero =>
      cases bs with
      | nil => simp at hin
      | cons b bs =>
          simp only [Nat.mul_zero, BitVec.add_zero, List.drop_zero]
          rw [MachineState.writeBytesAsWords, write_frame]
          · exact MachineState.getMem_setMem_eq
          · intro i hi he
            have hnat := congrArg BitVec.toNat he
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
              show (8 : Word).toNat = 8 from rfl] at hnat
            simp only [List.length_drop, List.length_cons] at hi hbound
            omega
  | succ k ih =>
      cases bs with
      | nil => simp at hin
      | cons b bs =>
          rw [MachineState.writeBytesAsWords]
          have he : base + BitVec.ofNat 64 (8 * (k + 1)) =
              (base + 8) + BitVec.ofNat 64 (8 * k) := by
            rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, BitVec.add_assoc]
            congr 1
            exact BitVec.add_comm _ _
          rw [he, ih]
          · simp only [List.drop_drop, Nat.mul_add, Nat.mul_one, Nat.add_comm]
          · simp only [List.length_drop, List.length_cons] at hin ⊢
            omega
          · simp only [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl,
              List.length_drop, List.length_cons] at hbound hin ⊢
            omega

/-- A later buffer load preserves addresses outside its word starts. -/
theorem write_outside (bs : List (BitVec 8)) (s : MachineState) (base addr : Nat)
    (hbound : base + bs.length + 8 < 2 ^ 64) (haddr : addr < 2 ^ 64)
    (hout : addr < base ∨ base + bs.length ≤ addr) :
    (s.writeBytesAsWords (BitVec.ofNat 64 base) bs).getMem (BitVec.ofNat 64 addr) =
      s.getMem (BitVec.ofNat 64 addr) := by
  apply write_frame
  intro i hi he
  have hn := congrArg BitVec.toNat he
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hn
  omega

theorem encoded_word {n : Nat} (value : Bytes n) (k : Nat) (hk : 8 * k + 8 ≤ n) :
    bytesToWordLE (((bytes value).drop (8 * k)).take 8) =
      value.extractLsb' (64 * k) 64 := by
  simp (disch := omega) [bytesToWordLE, bytes, List.getElem?_range]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb']
  interval_cases j <;> simp (disch := omega) [Nat.mul_add, Nat.add_assoc]

  all_goals (congr 1; omega)

/-- Exact input slices after loading the contract's byte encoding. -/
theorem written_value {n : Nat} (value : Bytes n) (k : Nat) (s : MachineState) (base : Nat)
    (hk : 8 * k + 8 ≤ n) (hbound : base + n + 8 < 2 ^ 64) :
    (s.writeBytesAsWords (BitVec.ofNat 64 base) (bytes value)).getMem
        (BitVec.ofNat 64 (base + 8 * k)) = value.extractLsb' (64 * k) 64 := by
  rw [BitVec.ofNat_add, written_word]
  · exact encoded_word value k hk
  · simp only [bytes, List.length_map, List.length_range]
    omega
  · simp only [bytes, List.length_map, List.length_range, BitVec.toNat_ofNat]
    omega

end ShrincsGolfCandidate.ShrincsLoading
