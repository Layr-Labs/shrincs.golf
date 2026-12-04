/-
M.Lib.REC (MLIB). The value recorder REC (CONTRACTS.md 5, leaves; 15 instructions, link t6; sign, and
present but never executed in keygen). In: a4 = slot address, a5 = tail bit b. Writes the 16 bytes
CB[16..31] to the slot and ORs `CB[32] << (b mod 64)` into tail doubleword `b div 64`.

Contract (`contract`): a4 a slot address (`SlotAddr`), `b < 256`, even link: 15 steps, 15 cycles, no
oracle input; slot = CB[16..31] (`Post.slot`), tail bit b := tail bit b OR CB[32] bit 0 (`Post.bit`;
exact word form `Post.dw`), nothing else written; registers preserved except t1..t4.
-/
import ShrincsGolfCandidate.BigRung.M.Lib.Slot

namespace ShrincsGolfCandidate.BigRung.M.Lib.REC

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Rv (Reaches Routine RegsPreserved Frame Region TAIL tailDw tailBit read128)

def off (s : MachineState) : Word := s.getReg .x15 >>> 6 <<< 3

/-- The obligations of the block (executor's order). -/
def Obl (s : MachineState) : Prop :=
  off s + 5328 ≠ s.getReg .x14 + 0 ∧ off s + 5328 ≠ s.getReg .x14 + 8 ∧
    accessValid (off s + 5328) 8 = true ∧ (160 : Word) ≠ s.getReg .x14 + 0 ∧
    (160 : Word) ≠ s.getReg .x14 + 8 ∧ accessValid (s.getReg .x14 + 8) 8 = true ∧
    (152 : Word) ≠ s.getReg .x14 + 0 ∧ accessValid (s.getReg .x14 + 0) 8 = true

structure Blocks (image : Image) where
  entry : Word
  body : ∀ s : MachineState, s.pc = entry → Obl s → ∃ t, Steps image s 14 14 t ∧ t.pc = entry + 56 ∧
    (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → t.getReg r = s.getReg r) ∧
    ∀ a, t.getMem a = if a = off s + 5328 then
        s.getMem (off s + 5328) ||| (s.getMem 160 <<< ((s.getReg .x15).toNat % 64))
      else if a = s.getReg .x14 + 8 then s.getMem 152
      else if a = s.getReg .x14 + 0 then s.getMem 144 else s.getMem a
  ret : ∀ s : MachineState, s.pc = entry + 56 → fetch image s = some (.base (.JALR .x0 .x31 0))

def bit (s : MachineState) : ℕ := (s.getReg .x15).toNat

structure Pre (s : MachineState) : Prop where
  slot : SlotAddr (s.getReg .x14)
  bit : bit s < 256
  link : (s.getReg .x31).toNat % 2 = 0

/-- What REC leaves. -/
structure Post (s t : MachineState) : Prop where
  w0 : t.getMem (s.getReg .x14) = s.getMem 0x90
  w1 : t.getMem (s.getReg .x14 + 8) = s.getMem 0x98
  dw : tailDw t (bit s / 64) = tailDw s (bit s / 64) ||| (s.getMem 0xa0 <<< (bit s % 64))
  frame : ∀ a, a ≠ s.getReg .x14 → a ≠ s.getReg .x14 + 8 →
    a ≠ BitVec.ofNat 64 (TAIL.base + 8 * (bit s / 64)) → t.getMem a = s.getMem a
  regs : RegsPreserved s t [.x6, .x7, .x28, .x29]

theorem obl_of_pre (s : MachineState) (h : Pre s) : Obl s := by
  have hs := h.slot; have hb := h.bit
  have t1 := tailAddr_ne_slot hs hb 0 (by omega)
  have t2 := tailAddr_ne_slot hs hb 8 (by omega)
  exact ⟨t1, t2, tailAddr_valid _ hb, cb_ne_slot hs 160 (by omega) 0 (by omega),
    cb_ne_slot hs 160 (by omega) 8 (by omega), hs.valid 8 (by omega),
    cb_ne_slot hs 152 (by omega) 0 (by omega), hs.valid 0 (by omega)⟩

/-- **REC**: 15 instructions, 15 cycles, no oracle input. -/
theorem contract {image : Image} (B : Blocks image) (H : Hash) :
    Routine H image B.entry .x31 Pre (fun _ => 15) (fun _ => 15) (fun _ => []) Post := by
  intro s hpc hp
  have ho := obl_of_pre s hp
  obtain ⟨t, hst, hpct, hreg, hmem⟩ := B.body s hpc ho
  have r₁ := Reaches.of_steps (H := H) hst
  have r₂ := Reaches.of_steps (H := H) (ShrincsGolfCandidate.BigRung.Rv.Steps.ret (B.ret t hpct))
  have e0 : s.getReg .x14 + 0 = s.getReg .x14 := BitVec.add_zero _
  have et : off s + 5328 = BitVec.ofNat 64 (TAIL.base + 8 * (bit s / 64)) := tailAddr_eq _ hp.bit
  rw [e0, et] at hmem
  obtain ⟨n1, n2, -, -, -, -, -, -⟩ := ho
  rw [e0, et] at n1
  rw [et] at n2
  refine ⟨_, (r₁.trans r₂).of_eq rfl rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (t.getReg .x31 &&& ~~~1#64) = _
    rw [hreg .x31 (by decide) (by decide) (by decide) (by decide)]
    exact ShrincsGolfCandidate.BigRung.Rv.and_not_one_of_even hp.link
  · show t.getMem _ = _
    have hne : s.getReg .x14 ≠ s.getReg .x14 + 8 := by
      apply ne_of_toNat_ne; rw [show (s.getReg .x14 + 8) = s.getReg .x14 + BitVec.ofNat 64 8 from rfl, hp.slot.toNat_add 8 (by omega)]; omega
    rw [hmem, if_neg (fun h => n1 h.symm), if_neg hne, if_pos rfl]
  · show t.getMem _ = _
    rw [hmem, if_neg (fun h => n2 h.symm), if_pos rfl]
  · show t.getMem _ = _
    rw [tailDw, hmem, if_pos rfl]; rfl
  · intro a h0 h1 h2
    show t.getMem a = _
    rw [hmem, if_neg h2, if_neg h1, if_neg h0]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact hreg r hr.1 hr.2.1 hr.2.2.1 hr.2.2.2

theorem Post.slot {s t : MachineState} (h : Post s t) : read128 t (s.getReg .x14) = read128 s 0x90 := by
  simp only [read128]; rw [h.w0, h.w1]; rfl

/-- The recorded tail bit: tail bit `b` becomes `tail bit b OR CB[32] bit 0`. -/
theorem Post.bit {s t : MachineState} (h : Post s t) :
    tailBit t (bit s) = (tailBit s (bit s) || (s.getMem 0xa0).getLsbD 0) := by
  simp only [tailBit]; rw [h.dw, or_shift_bit _ _ _ (Nat.mod_lt _ (by norm_num))]

end ShrincsGolfCandidate.BigRung.M.Lib.REC

#print axioms ShrincsGolfCandidate.BigRung.M.Lib.REC.contract
