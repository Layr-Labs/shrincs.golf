/-
M.Lib.PUTBITS (MLIB). The tail-field writer PUTBITS (CONTRACTS.md 5, leaves; 16 instructions, link t6;
sign). In: a0 = value v, a1 = tail bit p. With `k = p div 64`, `r = p mod 64`: ORs `v << r` into tail
doubleword `k` and `(v >> 1) >> (63 - r)` into tail doubleword `k + 1`.

Contract (`contract`): `p < 192` (both doublewords inside the 32-byte tail), even link: 16 steps,
16 cycles, no oracle input; the two tail doublewords as above (`tailDw`), every other doubleword
unchanged; registers preserved except t1..t4.
-/
import ShrincsGolfCandidate.BigRung.M.Lib.Bits

namespace ShrincsGolfCandidate.BigRung.M.Lib.PUTBITS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Rv (Reaches Routine RegsPreserved Frame Region TAIL tailDw)

/-- Byte offset of tail doubleword `k` from the tail, as the code computes it. -/
def off (s : MachineState) : Word := s.getReg .x11 >>> 6 <<< 3

def Obl (s : MachineState) : Prop :=
  accessValid (off s + 5336) 8 = true ∧ accessValid (off s + 5328) 8 = true

structure Blocks (image : Image) where
  entry : Word
  body : ∀ s : MachineState, s.pc = entry → Obl s → ∃ t, Steps image s 15 15 t ∧ t.pc = entry + 60 ∧
    (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → t.getReg r = s.getReg r) ∧
    ∀ a, t.getMem a = if a = off s + 5336 then
        s.getMem (off s + 5336) ||| ((s.getReg .x10 >>> 1) >>> ((s.getReg .x11 ^^^ 63#64).toNat % 64))
      else if a = off s + 5328 then s.getMem (off s + 5328) ||| (s.getReg .x10 <<< ((s.getReg .x11).toNat % 64))
      else s.getMem a
  ret : ∀ s : MachineState, s.pc = entry + 60 → fetch image s = some (.base (.JALR .x0 .x31 0))

def pos (s : MachineState) : ℕ := (s.getReg .x11).toNat

structure Pre (s : MachineState) : Prop where
  pos : pos s < 192
  link : (s.getReg .x31).toNat % 2 = 0

/-- What PUTBITS leaves (`v = a0`, `k = p div 64`, `r = p mod 64`). -/
structure Post (s t : MachineState) : Prop where
  dw0 : tailDw t (pos s / 64) = tailDw s (pos s / 64) ||| (s.getReg .x10 <<< (pos s % 64))
  dw1 : tailDw t (pos s / 64 + 1) =
    tailDw s (pos s / 64 + 1) ||| ((s.getReg .x10 >>> 1) >>> (63 - pos s % 64))
  frame : ∀ a, a ≠ BitVec.ofNat 64 (TAIL.base + 8 * (pos s / 64)) →
    a ≠ BitVec.ofNat 64 (TAIL.base + 8 * (pos s / 64 + 1)) → t.getMem a = s.getMem a
  regs : RegsPreserved s t [.x6, .x7, .x28, .x29]

theorem off_add (s : MachineState) (h : Pre s) (c : ℕ) (hc : c < 2 ^ 32) :
    off s + BitVec.ofNat 64 c = BitVec.ofNat 64 (c + 8 * (pos s / 64)) :=
  dwIndex_add _ c (by have := h.pos; unfold pos at this; omega)

theorem obl_of_pre (s : MachineState) (h : Pre s) : Obl s := by
  have := h.pos
  refine ⟨?_, ?_⟩
  · rw [show (5336 : Word) = BitVec.ofNat 64 5336 from rfl, off_add s h _ (by norm_num)]
    simp only [accessValid, rangeValid, MEMORY_BYTES, BitVec.toNat_ofNat]
    simp; omega
  · rw [show (5328 : Word) = BitVec.ofNat 64 5328 from rfl, off_add s h _ (by norm_num)]
    simp only [accessValid, rangeValid, MEMORY_BYTES, BitVec.toNat_ofNat]
    simp; omega

/-- **PUTBITS**: 16 instructions, 16 cycles, no oracle input. -/
theorem contract {image : Image} (B : Blocks image) (H : Hash) :
    Routine H image B.entry .x31 Pre (fun _ => 16) (fun _ => 16) (fun _ => []) Post := by
  intro s hpc hp
  obtain ⟨t, hst, hpct, hreg, hmem⟩ := B.body s hpc (obl_of_pre s hp)
  have r₁ := Reaches.of_steps (H := H) hst
  have r₂ := Reaches.of_steps (H := H) (ShrincsGolfCandidate.BigRung.Rv.Steps.ret (B.ret t hpct))
  have e0 : off s + 5328 = BitVec.ofNat 64 (TAIL.base + 8 * (pos s / 64)) :=
    off_add s hp 5328 (by norm_num)
  have e1 : off s + 5336 = BitVec.ofNat 64 (TAIL.base + 8 * (pos s / 64 + 1)) := by
    rw [show (5336 : Word) = BitVec.ofNat 64 5336 from rfl, off_add s hp _ (by norm_num)]
    congr 1; rw [show TAIL.base = 5328 from rfl]; omega
  have hne : BitVec.ofNat 64 (TAIL.base + 8 * (pos s / 64)) ≠
      BitVec.ofNat 64 (TAIL.base + 8 * (pos s / 64 + 1)) := by
    intro h
    have h2 := congrArg BitVec.toNat h
    have := hp.pos
    rw [show TAIL.base = 5328 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
    omega
  have hx := xor63 (s.getReg .x11)
  refine ⟨_, (r₁.trans r₂).of_eq rfl rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · show (t.getReg .x31 &&& ~~~1#64) = _
    rw [hreg .x31 (by decide) (by decide) (by decide) (by decide)]
    exact ShrincsGolfCandidate.BigRung.Rv.and_not_one_of_even hp.link
  · show t.getMem _ = _
    rw [hmem, e0, e1, if_neg (fun h => hne h), if_pos rfl]
    rfl
  · show t.getMem _ = _
    rw [hmem, e0, e1, if_pos rfl, hx]
    rfl
  · intro a h0 h1
    show t.getMem a = _
    rw [hmem, e0, e1, if_neg h1, if_neg h0]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact hreg r hr.1 hr.2.1 hr.2.2.1 hr.2.2.2

open ShrincsGolfCandidate.BigRung.Rv (tailField tailBit tailField_testBit)

/-- **The field written**: if the `w` bits at `p` were zero and `v < 2^w` (field inside two doublewords),
then afterwards the `w`-bit tail field at `p` is `v` (GETBITS / `tailField` reads it back). -/
theorem Post.field {s t : MachineState} (h : Post s t) (hp : Pre s) (w : ℕ)
    (hv : (s.getReg .x10).toNat < 2 ^ w) (hw : pos s % 64 + w ≤ 128) (hz : tailField s (pos s) w = 0) :
    tailField t (pos s) w = (s.getReg .x10).toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [tailField_testBit t _ _ _ hw]
  have hzi : ∀ i < w, tailBit s (pos s + i) = false := by
    intro i hi
    have := tailField_testBit s (pos s) w i hw
    rw [hz, Nat.zero_testBit] at this
    simp only [hi, decide_true, Bool.true_and] at this
    exact this.symm
  by_cases hi : i < w
  · simp only [hi, decide_true, Bool.true_and]
    have hz' := hzi i hi
    simp only [tailBit] at hz' ⊢
    set v := s.getReg .x10
    set r := pos s % 64
    by_cases h64 : r + i < 64
    · have e1 : (pos s + i) / 64 = pos s / 64 := by omega
      have e2 : (pos s + i) % 64 = r + i := by omega
      rw [e1, e2] at hz' ⊢
      rw [h.dw0, BitVec.getLsbD_or, hz', Bool.false_or, BitVec.getLsbD_shiftLeft, ← BitVec.testBit_toNat]
      have e3 : r + i - pos s % 64 = i := by omega
      have e4 : ¬ (r + i < pos s % 64) := by omega
      simp [h64, e3, e4, v]
    · have e1 : (pos s + i) / 64 = pos s / 64 + 1 := by omega
      have e2 : (pos s + i) % 64 = r + i - 64 := by omega
      rw [e1, e2] at hz' ⊢
      rw [h.dw1, BitVec.getLsbD_or, hz', Bool.false_or, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_ushiftRight, ← BitVec.testBit_toNat]
      rw [show 1 + (63 - r + (r + i - 64)) = i by omega]
  · simp only [hi, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm

end ShrincsGolfCandidate.BigRung.M.Lib.PUTBITS

#print axioms ShrincsGolfCandidate.BigRung.M.Lib.PUTBITS.contract
