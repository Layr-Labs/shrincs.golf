/-
M.Ver.SigMem (VERIFY-M). The loaded signature read as SPEC-A reads it: a state whose signature area agrees
with the initial state (`SigAt`) has, when `unpack` accepts, slot `k` = `getSlot`, tail bit `b` = the tail's bit,
GETBITS fields of the tail = `bitField` of the tail; the padding test is `unpack = none`.
-/
import ShrincsGolfCandidate.BigRung.M.Ver.Input
import ShrincsGolfCandidate.BigRung.M.Lib.Bits
import ShrincsGolfCandidate.BigRung.Rv.Words
import ShrincsGolfCandidate.BigRung.Spec.Signature

namespace ShrincsGolfCandidate.BigRung.M.Ver.Input

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Rv (read128 tailDw tailBit)
open ShrincsGolfCandidate.BigRung.Spec (SigFlat unpack SLOTS TAIL_BITS)

/-- The signature area of `s` is the loaded signature. -/
def SigAt (sig : Bytes Spec.SIGNATURE_BYTES) (s : MachineState) : Prop :=
  ∀ k < 414, s.getMem (BitVec.ofNat 64 (2048 + 8 * k)) = sig.extractLsb' (64 * k) 64

theorem sigAt_S0 (msg : Message) (pk : PublicKey) (sig : Bytes Spec.SIGNATURE_BYTES) : SigAt sig (S0 msg pk sig) :=
  fun k hk => mem_sig msg pk sig k hk

theorem SigAt.congr {sig : Bytes Spec.SIGNATURE_BYTES} {s t : MachineState} (h : SigAt sig s)
    (ht : ∀ a : Word, 2048 ≤ a.toNat → a.toNat < 5360 → t.getMem a = s.getMem a) : SigAt sig t := fun k hk => by
  rw [ht _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
  exact h k hk

theorem slots_val : SLOTS = 205 := Spec.slots_eq
theorem tail_val : TAIL_BITS = 254 := by decide

/-- `unpack` accepts: the flat form. -/
theorem unpack_some (sig : Bytes Spec.SIGNATURE_BYTES) (h : sig.toNat / 2 ^ (128 * SLOTS + TAIL_BITS) = 0) :
    unpack sig = some ⟨Spec.uncatNat SLOTS sig.toNat, BitVec.ofNat TAIL_BITS (sig.toNat / 2 ^ (128 * SLOTS))⟩ := by
  simp [unpack, h]

theorem getLsbD_word (sig : Bytes Spec.SIGNATURE_BYTES) (k i : ℕ) (hi : i < 64) :
    (sig.extractLsb' (64 * k) 64).getLsbD i = sig.toNat.testBit (64 * k + i) := by
  simp [BitVec.getLsbD_extractLsb', hi, BitVec.testBit_toNat]

/-- Slot `k`. -/
theorem slot_eq (sig : Bytes Spec.SIGNATURE_BYTES) (s : MachineState) (h : SigAt sig s) (k : ℕ) (hk : k < 205) :
    read128 s (BitVec.ofNat 64 (2048 + 16 * k)) = BitVec.ofNat 128 (sig.toNat / 2 ^ (128 * k) % 2 ^ 128) := by
  have e8 : BitVec.ofNat 64 (2048 + 16 * k) + 8 = BitVec.ofNat 64 (2048 + 8 * (2 * k + 1)) := by
    rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 1; ring
  rw [read128, e8, show 2048 + 16 * k = 2048 + 8 * (2 * k) by ring, h _ (by omega), h _ (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h64 : i < 64
  · rw [if_pos h64, getLsbD_word _ _ _ h64]; simp [hi]; congr 1; ring
  · rw [if_neg h64, getLsbD_word _ _ _ (by omega)]; simp [hi]; congr 1; omega

/-- Tail doubleword `j`. -/
theorem tailDw_eq (sig : Bytes Spec.SIGNATURE_BYTES) (s : MachineState) (h : SigAt sig s) (j : ℕ) (hj : j < 4) :
    tailDw s j = sig.extractLsb' (64 * (410 + j)) 64 := by
  rw [tailDw, show Rv.TAIL.base + 8 * j = 2048 + 8 * (410 + j) by simp only [Rv.TAIL]; ring]
  exact h _ (by omega)

/-- Tail bit `b`. -/
theorem tailBit_eq (sig : Bytes Spec.SIGNATURE_BYTES) (s : MachineState) (h : SigAt sig s) (b : ℕ) (hb : b < 256) :
    tailBit s b = sig.toNat.testBit (128 * 205 + b) := by
  rw [tailBit, tailDw_eq sig s h _ (by omega), getLsbD_word _ _ _ (Nat.mod_lt _ (by norm_num))]
  congr 1; omega

/-- A GETBITS field of the tail. -/
theorem field_eq (sig : Bytes Spec.SIGNATURE_BYTES) (s : MachineState) (h : SigAt sig s) (p w : ℕ)
    (hp : p / 64 + 1 < 4) (hw : p % 64 + w ≤ 128) :
    Lib.field (tailDw s (p / 64)) (tailDw s (p / 64 + 1)) (p % 64) w =
      sig.toNat / 2 ^ (128 * 205 + p) % 2 ^ w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Lib.field, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Nat.testBit_div_two_pow, BitVec.testBit_toNat, BitVec.getLsbD_append]
  by_cases hi : i < w
  · simp only [hi, decide_true, Bool.true_and]
    by_cases h64 : p % 64 + i < 64
    · rw [if_pos h64, tailDw_eq sig s h _ (by omega), getLsbD_word _ _ _ h64]; congr 1; omega
    · rw [if_neg h64, tailDw_eq sig s h _ (by omega), getLsbD_word _ _ _ (by omega)]; congr 1; omega
  · simp [hi]

/-- The padding test of `_start`: tail doubleword 3 shifted by 62. -/
theorem padding_eq (sig : Bytes Spec.SIGNATURE_BYTES) (s : MachineState) (h : SigAt sig s) :
    (tailDw s 3 >>> 62 = 0) ↔ sig.toNat / 2 ^ (128 * SLOTS + TAIL_BITS) = 0 := by
  rw [tailDw_eq sig s h 3 (by norm_num), slots_val, tail_val]
  have hlt : sig.toNat < 2 ^ 26496 := by have := sig.isLt; simpa [Spec.SIGNATURE_BYTES] using this
  have hM : sig.toNat / 2 ^ (64 * (410 + 3)) < 2 ^ 64 := by
    apply Nat.div_lt_of_lt_mul; rw [← pow_add]; exact lt_of_lt_of_le hlt (le_of_eq (by norm_num))
  have hdiv : sig.toNat / 2 ^ (64 * (410 + 3)) / 2 ^ 62 = sig.toNat / 2 ^ (128 * 205 + 254) := by
    rw [Nat.div_div_eq_div_mul, ← pow_add]
  rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hM, hdiv]
  simp

end ShrincsGolfCandidate.BigRung.M.Ver.Input
