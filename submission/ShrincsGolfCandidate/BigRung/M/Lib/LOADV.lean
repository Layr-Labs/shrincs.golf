/-
M.Lib.LOADV (MLIB). The value loader LOADV (CONTRACTS.md 5, leaves; 15 instructions, link t6; verify).
In: a4 = slot address, a5 = tail bit b. CB[16..31] := the slot; CB[32..39] := W(tail bit b);
CB[40..47] := 0.

Contract (`contract`): a4 a slot address (`SlotAddr`), `b < 256`, even link: 15 steps, 15 cycles, no
oracle input; `read129 CB+16 = tail bit b :: slot` (`Post.value`), nothing written outside CB[16..47];
registers preserved except t1..t3.
-/
import ShrincsGolfCandidate.BigRung.M.Lib.Slot

namespace ShrincsGolfCandidate.BigRung.M.Lib.LOADV

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Rv (Reaches Routine RegsPreserved Frame Region CB TAIL tailDw tailBit
  read128 read129)

def off (s : MachineState) : Word := s.getReg .x15 >>> 6 <<< 3

def Obl (s : MachineState) : Prop :=
  off s + 5328 ≠ (144 : Word) ∧ off s + 5328 ≠ (152 : Word) ∧ accessValid (off s + 5328) 8 = true ∧
    s.getReg .x14 + 8 ≠ (144 : Word) ∧ accessValid (s.getReg .x14 + 8) 8 = true ∧
    accessValid (s.getReg .x14 + 0) 8 = true

structure Blocks (image : Image) where
  entry : Word
  body : ∀ s : MachineState, s.pc = entry → Obl s → ∃ t, Steps image s 14 14 t ∧ t.pc = entry + 56 ∧
    (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → t.getReg r = s.getReg r) ∧
    ∀ a, t.getMem a = if a = 168 then 0 else
      if a = 160 then (s.getMem (off s + 5328) >>> ((s.getReg .x15).toNat % 64)) &&& 1#64 else
      if a = 152 then s.getMem (s.getReg .x14 + 8) else
      if a = 144 then s.getMem (s.getReg .x14) else s.getMem a
  ret : ∀ s : MachineState, s.pc = entry + 56 → fetch image s = some (.base (.JALR .x0 .x31 0))

def bit (s : MachineState) : ℕ := (s.getReg .x15).toNat

structure Pre (s : MachineState) : Prop where
  slot : SlotAddr (s.getReg .x14)
  bit : bit s < 256
  link : (s.getReg .x31).toNat % 2 = 0

/-- What LOADV leaves. -/
structure Post (s t : MachineState) : Prop where
  w0 : t.getMem 0x90 = s.getMem (s.getReg .x14)
  w1 : t.getMem 0x98 = s.getMem (s.getReg .x14 + 8)
  w2 : t.getMem 0xa0 = (tailDw s (bit s / 64) >>> (bit s % 64)) &&& 1#64
  w3 : t.getMem 0xa8 = 0
  frame : Frame s t (CB.sub 16 32)
  regs : RegsPreserved s t [.x6, .x7, .x28]

theorem obl_of_pre (s : MachineState) (h : Pre s) : Obl s := by
  have hs := h.slot; have hb := h.bit
  have := hs.lo
  exact ⟨tailAddr_ne_cb _ hb 144 (by omega), tailAddr_ne_cb _ hb 152 (by omega),
    tailAddr_valid _ hb, fun e => cb_ne_slot hs 144 (by omega) 8 (by omega) e.symm,
    hs.valid 8 (by omega), hs.valid 0 (by omega)⟩

/-- **LOADV**: 15 instructions, 15 cycles, no oracle input. -/
theorem contract {image : Image} (B : Blocks image) (H : Hash) :
    Routine H image B.entry .x31 Pre (fun _ => 15) (fun _ => 15) (fun _ => []) Post := by
  intro s hpc hp
  obtain ⟨t, hst, hpct, hreg, hmem⟩ := B.body s hpc (obl_of_pre s hp)
  have r₁ := Reaches.of_steps (H := H) hst
  have r₂ := Reaches.of_steps (H := H) (ShrincsGolfCandidate.BigRung.Rv.Steps.ret (B.ret t hpct))
  have et : s.getMem (off s + 5328) = tailDw s (bit s / 64) := getMem_tailAddr s _ hp.bit
  refine ⟨_, (r₁.trans r₂).of_eq rfl rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (t.getReg .x31 &&& ~~~1#64) = _
    rw [hreg .x31 (by decide) (by decide) (by decide)]
    exact ShrincsGolfCandidate.BigRung.Rv.and_not_one_of_even hp.link
  · show t.getMem _ = _; rw [hmem]; rfl
  · show t.getMem _ = _; rw [hmem]; rfl
  · show t.getMem _ = _; rw [hmem]; simp only [show ¬ ((0xa0 : Word) = 168) from by decide, if_false,
      if_true, et]; rfl
  · show t.getMem _ = _; rw [hmem]; rfl
  · intro a ha
    show t.getMem a = _
    rw [hmem]
    have h1 : a ≠ 168 := by rintro rfl; exact ha (by decide)
    have h2 : a ≠ 160 := by rintro rfl; exact ha (by decide)
    have h3 : a ≠ 152 := by rintro rfl; exact ha (by decide)
    have h4 : a ≠ 144 := by rintro rfl; exact ha (by decide)
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact hreg r hr.1 hr.2.1 hr.2.2

/-- The value in the chain buffer: the slot, with tail bit `b` as the extra bit. -/
theorem Post.value {s t : MachineState} (h : Post s t) :
    read129 t 0x90 = BitVec.ofBool (tailBit s (bit s)) ++ read128 s (s.getReg .x14) := by
  simp only [read129, read128]
  rw [show (0x90 : Word) + 16 = 0xa0 from rfl, show (0x90 : Word) + 8 = 0x98 from rfl, h.w0, h.w1, h.w2,
    bit_extract]
  rfl

end ShrincsGolfCandidate.BigRung.M.Lib.LOADV

#print axioms ShrincsGolfCandidate.BigRung.M.Lib.LOADV.contract
