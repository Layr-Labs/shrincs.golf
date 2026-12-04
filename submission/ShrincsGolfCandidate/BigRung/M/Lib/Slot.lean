/-
M.Lib.Slot (MLIB). Slot addresses and tail bits shared by REC and LOADV: a slot is a 16-byte value at an
8-aligned address inside the signature's slot area `[2048, 5328)`; tail bit `b < 256` lives in tail
doubleword `b div 64` at `5328 + 8 (b div 64)`, which the code computes as `((b >> 6) << 3) + 5328`.
-/
import ShrincsGolfCandidate.BigRung.M.Lib.Bits

namespace ShrincsGolfCandidate.BigRung.M.Lib

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Rv (TAIL tailDw tailBit)

/-- A slot address of the signature buffer. -/
structure SlotAddr (a : Word) : Prop where
  align : a.toNat % 8 = 0
  lo : 2048 ≤ a.toNat
  hi : a.toNat + 16 ≤ 5328

/-- The address of the tail doubleword of bit `b`, as the code computes it. -/
def tailAddr (b : Word) : Word := (b >>> 6 <<< 3) + 5328

theorem tailAddr_eq (b : Word) (hb : b.toNat < 256) :
    tailAddr b = BitVec.ofNat 64 (TAIL.base + 8 * (b.toNat / 64)) := by
  rw [tailAddr, show (5328 : Word) = BitVec.ofNat 64 5328 from rfl, dwIndex_add _ _ (by omega)]
  rfl

theorem tailAddr_toNat (b : Word) (hb : b.toNat < 256) :
    (tailAddr b).toNat = 5328 + 8 * (b.toNat / 64) := by
  rw [tailAddr_eq b hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [show TAIL.base = 5328 from rfl]; omega)]
  rfl

theorem tailAddr_valid (b : Word) (hb : b.toNat < 256) : accessValid (tailAddr b) 8 = true := by
  have := tailAddr_toNat b hb
  simp only [accessValid, rangeValid, MEMORY_BYTES, this]
  simp; omega

theorem ne_of_toNat_ne {a b : Word} (h : a.toNat ≠ b.toNat) : a ≠ b := fun e => h (e ▸ rfl)

theorem SlotAddr.toNat_add {a : Word} (h : SlotAddr a) (c : ℕ) (hc : c ≤ 8) :
    (a + BitVec.ofNat 64 c).toNat = a.toNat + c := by
  have := h.hi
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := c) (by omega), Nat.mod_eq_of_lt (by omega)]

theorem SlotAddr.valid {a : Word} (h : SlotAddr a) (c : ℕ) (hc : c = 0 ∨ c = 8) :
    accessValid (a + BitVec.ofNat 64 c) 8 = true := by
  have e := h.toNat_add c (by omega)
  have := h.hi; have := h.align
  simp only [accessValid, rangeValid, MEMORY_BYTES, e]
  simp; omega

/-- The tail doubleword of bit `b` is never a slot doubleword. -/
theorem tailAddr_ne_slot {a b : Word} (h : SlotAddr a) (hb : b.toNat < 256) (c : ℕ) (hc : c ≤ 8) :
    tailAddr b ≠ a + BitVec.ofNat 64 c := by
  apply ne_of_toNat_ne
  rw [tailAddr_toNat b hb, h.toNat_add c hc]
  have := h.hi; omega

/-- A chain-buffer doubleword is never a slot doubleword. -/
theorem cb_ne_slot {a : Word} (h : SlotAddr a) (x : ℕ) (hx : x < 2048) (c : ℕ) (hc : c ≤ 8) :
    BitVec.ofNat 64 x ≠ a + BitVec.ofNat 64 c := by
  apply ne_of_toNat_ne
  rw [h.toNat_add c hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have := h.lo; omega

theorem tailAddr_ne_cb (b : Word) (hb : b.toNat < 256) (x : ℕ) (hx : x < 2048) :
    tailAddr b ≠ BitVec.ofNat 64 x := by
  apply ne_of_toNat_ne
  rw [tailAddr_toNat b hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The tail doubleword of bit `b` is `tailDw` of `b div 64`. -/
theorem getMem_tailAddr (s : MachineState) (b : Word) (hb : b.toNat < 256) :
    s.getMem (tailAddr b) = tailDw s (b.toNat / 64) := by
  rw [tailAddr_eq b hb]; rfl

/-- The bit the code reads, `(dw >> r) & 1`, as a one-bit vector. -/
theorem bit_extract (w : Word) (r : ℕ) :
    ((w >>> r) &&& 1#64).extractLsb' 0 1 = BitVec.ofBool (w.getLsbD r) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : i = 0 := by omega
  subst this
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]

/-- The bit REC sets: bit `r` of `x ||| (c << r)` is `x[r] || c[0]`. -/
theorem or_shift_bit (x c : Word) (r : ℕ) (hr : r < 64) :
    (x ||| (c <<< r)).getLsbD r = (x.getLsbD r || c.getLsbD 0) := by
  simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hr]

end ShrincsGolfCandidate.BigRung.M.Lib
