/-
M.Lib.GETBITS (MLIB). The bit-field reader GETBITS (CONTRACTS.md 5, leaves; 15 instructions, link t6;
sign, verify). In: a0 = base, a1 = p, a2 = width. Reads the doublewords `dw[k]`, `dw[k+1]` at
`base + 8k`, `k = p div 64` (always both), and returns in a0 the `width`-bit field at bit `p mod 64` of
`dw[k+1] ++ dw[k]` (`field`, `Bits.getbits_word`).

Contract (`contract`): `a2 < 64`, `a0` 8-aligned, `a0 + 8 (p div 64) + 16 ≤ 2^24`, even link:
15 steps, 15 cycles, no oracle input; `a0 = field dw[k] dw[k+1] (p mod 64) width`; memory unchanged;
registers preserved except t1..t4 and a0.
-/
import ShrincsGolfCandidate.BigRung.M.Lib.Bits

namespace ShrincsGolfCandidate.BigRung.M.Lib.GETBITS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Rv (Reaches Routine RegsPreserved Frame Region)

/-- Address of `dw[k]`, as the code computes it. -/
def base (s : MachineState) : Word := (s.getReg .x11 >>> 6 <<< 3) + s.getReg .x10

/-- The memory obligations of the block (in the executor's order). -/
def Obl (s : MachineState) : Prop :=
  accessValid (base s + 8) 8 = true ∧ accessValid (base s + 0) 8 = true

/-- The value the block leaves in a0 (the machine expression). -/
def raw (s : MachineState) : Word :=
  ((s.getMem (base s) >>> ((s.getReg .x11).toNat % 64)) |||
    ((s.getMem (base s + 8) <<< 1) <<< ((s.getReg .x11 ^^^ 63#64).toNat % 64))) &&&
    ((1#64 <<< ((s.getReg .x12).toNat % 64)) + 0xffffffffffffffff)

/-- The path equations of one instance of GETBITS (generated per image). -/
structure Blocks (image : Image) where
  entry : Word
  body : ∀ s : MachineState, s.pc = entry → Obl s → ∃ t, Steps image s 14 14 t ∧ t.pc = entry + 56 ∧
    t.getReg .x10 = raw s ∧
    (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x28 → r ≠ .x29 → t.getReg r = s.getReg r) ∧
    ∀ a, t.getMem a = s.getMem a
  ret : ∀ s : MachineState, s.pc = entry + 56 → fetch image s = some (.base (.JALR .x0 .x31 0))

/-- Bit position `p` and width. -/
def pos (s : MachineState) : ℕ := (s.getReg .x11).toNat
def width (s : MachineState) : ℕ := (s.getReg .x12).toNat

structure Pre (s : MachineState) : Prop where
  width : width s < 64
  a0_align : (s.getReg .x10).toNat % 8 = 0
  range : (s.getReg .x10).toNat + 8 * (pos s / 64) + 16 ≤ MEMORY_BYTES
  link : (s.getReg .x31).toNat % 2 = 0

/-- What GETBITS leaves. -/
structure Post (s t : MachineState) : Prop where
  addr : base s = s.getReg .x10 + BitVec.ofNat 64 (8 * (pos s / 64))
  value : t.getReg .x10 = BitVec.ofNat 64 (field (s.getMem (base s)) (s.getMem (base s + 8)) (pos s % 64)
    (width s))
  mem : ∀ a, t.getMem a = s.getMem a
  regs : RegsPreserved s t [.x6, .x7, .x10, .x28, .x29]

theorem base_toNat (s : MachineState) (h : Pre s) :
    (base s).toNat = (s.getReg .x10).toNat + 8 * (pos s / 64) := by
  have := h.range
  simp only [MEMORY_BYTES] at this
  rw [base, BitVec.toNat_add, dwIndex_toNat, Nat.mod_eq_of_lt (by unfold pos at this; omega)]
  unfold pos; omega

theorem obl_of_pre (s : MachineState) (h : Pre s) : Obl s := by
  have hb := base_toNat s h
  have := h.range; have := h.a0_align
  simp only [MEMORY_BYTES] at *
  constructor <;> simp only [accessValid, rangeValid, MEMORY_BYTES, BitVec.toNat_add, hb] <;>
    simp <;> omega

theorem raw_eq (s : MachineState) (h : Pre s) :
    raw s = BitVec.ofNat 64 (field (s.getMem (base s)) (s.getMem (base s + 8)) (pos s % 64) (width s)) := by
  have hw := h.width
  rw [raw, xor63, show (s.getReg .x12).toNat % 64 = width s from Nat.mod_eq_of_lt hw, mask_eq _ hw]
  exact getbits_word _ _ _ _ (Nat.mod_lt _ (by norm_num)) hw

/-- **GETBITS**: 15 instructions, 15 cycles, no oracle input. -/
theorem contract {image : Image} (B : Blocks image) (H : Hash) :
    Routine H image B.entry .x31 Pre (fun _ => 15) (fun _ => 15) (fun _ => []) Post := by
  intro s hpc hp
  obtain ⟨t, hst, hpct, h10, hreg, hmem⟩ := B.body s hpc (obl_of_pre s hp)
  have r₁ := Reaches.of_steps (H := H) hst
  have r₂ := Reaches.of_steps (H := H) (ShrincsGolfCandidate.BigRung.Rv.Steps.ret (B.ret t hpct))
  refine ⟨_, (r₁.trans r₂).of_eq rfl rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · show (t.getReg .x31 &&& ~~~1#64) = _
    rw [hreg .x31 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact ShrincsGolfCandidate.BigRung.Rv.and_not_one_of_even hp.link
  · apply BitVec.eq_of_toNat_eq
    have := hp.range; simp only [MEMORY_BYTES] at this
    rw [base_toNat s hp, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * _) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  · show t.getReg .x10 = _; rw [h10, raw_eq s hp]
  · intro a; exact hmem a
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact hreg r hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2

end ShrincsGolfCandidate.BigRung.M.Lib.GETBITS

#print axioms ShrincsGolfCandidate.BigRung.M.Lib.GETBITS.contract
