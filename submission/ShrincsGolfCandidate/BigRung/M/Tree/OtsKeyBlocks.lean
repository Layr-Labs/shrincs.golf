/-
M.Tree.OtsKeyBlocks (KEYGEN-M). The path equations of OTSKEY (CONTRACTS.md 5, level tp; 49 instructions,
link tp; sign and keygen), relative to its entry, over any image: the structure `OTSKEY.Blocks image`,
instantiated by the generated files `M/Tree/Blocks/OTSKEY.lean` (`calc/mkey/gen_tree.py`, keygen and sign).
Code (offsets from the entry):

    +0x00 ld t1,0(s5); slli t1,t1,8; slli t2,a0,24; or s8,t1,t2; ori t1,s8,3; sd t1,PB
    +0x18 ld t1,16(s5); slli t1,t1,4; sd zero,PB+8(t1); ld a4,48(s5); ld a5,56(s5); li s9,0
    +0x30 loop: ori a0,s8,1; mv a1,s9; jal t5,SEED
    +0x3c ori t1,s8,2; sd t1,CB; li a7,0; +0x48 beq a6,zero,+0x50; +0x4c lbu a7,XD(s9)
    +0x50 ld a3,24(s5); addi a3,a3,-1; sub a3,a3,a7; jal t5,STEPS
    +0x60 beq a6,zero,+0x68; +0x64 jal t6,REC; +0x68 mv a3,a7; jal t5,STEPS
    +0x70 slot s9 of PB := CB[16..31]; bitmap |= CB[32] << s9; a4 += 16; a5 += 1; s9 += 1; t1 := l
    +0xb0 bne s9,t1,loop; +0xb4 li a0,PB; ld a1,64(s5); jal t6,HN; +0xc0 jalr zero,0(tp)

The two blocks with symbolic memory bases carry the executor's obligations as literal lists (`obl0`,
`obl70`; the instance passes them through `Oblig.all_iff`), discharged once in `M.Tree.OtsKey`.
-/
import ShrincsGolfCandidate.BigRung.M.Lib.SEED
import ShrincsGolfCandidate.BigRung.M.Lib.STEPS
import ShrincsGolfCandidate.BigRung.M.Lib.REC
import ShrincsGolfCandidate.BigRung.M.Lib.HN

namespace ShrincsGolfCandidate.BigRung.M.Tree.OTSKEY

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv


/-- `lhu t1, 4(s5); slli t1, t1, 4`: the address base of the bitmap word. -/
def L4 : E := .bin .sll (.un (.ld .hu 4) (.ld (.reg .x21))) (.c 4)
/-- `slli t3, s9, 4`: the address base of the current slot. -/
def S4 : E := .bin .sll (.reg .x25) (.c 4)

/-- Obligations of the prologue (executor's order). -/
def obl0 : List Oblig :=
  [.ne ⟨some (.reg .x21), 8⟩ ⟨none, 832⟩, .ne ⟨some (.reg .x21), 8⟩ ⟨some L4, 840⟩,
   .valid ⟨some (.reg .x21), 14⟩ 2, .ne ⟨some (.reg .x21), 8⟩ ⟨none, 832⟩,
   .ne ⟨some (.reg .x21), 8⟩ ⟨some L4, 840⟩, .valid ⟨some (.reg .x21), 12⟩ 2,
   .valid ⟨some L4, 840⟩ 8, .ne ⟨some (.reg .x21), 0⟩ ⟨none, 832⟩,
   .valid ⟨some (.reg .x21), 4⟩ 2, .align8 (.reg .x21), .valid ⟨some (.reg .x21), 0⟩ 2]

/-- Obligations of the slot / bitmap block. -/
def obl70 : List Oblig :=
  [.ne ⟨some (.reg .x21), 0⟩ ⟨some S4, 840⟩, .ne ⟨some (.reg .x21), 0⟩ ⟨some S4, 848⟩,
   .ne ⟨some (.reg .x21), 0⟩ ⟨some L4, 840⟩, .ne ⟨some L4, 840⟩ ⟨some S4, 840⟩,
   .ne ⟨some L4, 840⟩ ⟨some S4, 848⟩, .valid ⟨some L4, 840⟩ 8,
   .ne ⟨some (.reg .x21), 0⟩ ⟨some S4, 840⟩, .ne ⟨some (.reg .x21), 0⟩ ⟨some S4, 848⟩,
   .align8 (.reg .x21), .valid ⟨some (.reg .x21), 4⟩ 2,
   .ne ⟨none, 160⟩ ⟨some S4, 840⟩, .ne ⟨none, 160⟩ ⟨some S4, 848⟩,
   .valid ⟨some S4, 848⟩ 8, .valid ⟨some S4, 840⟩ 8]

/-- The path equations of one instance of OTSKEY (generated per image). -/
structure Blocks (image : Image) where
  entry : Word
  seed : M.Lib.SEED.Blocks image
  steps : M.Lib.STEPS.Blocks image
  /-- Whether this image has the recorder REC (keygen never records and does not). -/
  recOk : Prop
  recb : recOk → M.Lib.REC.Blocks image
  hn : M.Lib.HN.Blocks image
  init : ∀ s : MachineState, s.pc = entry → Oblig.all s obl0 → ∃ t, Steps image s 12 12 t ∧
    t.pc = entry + 0x30 ∧
    t.getReg .x6 = Rv.hw (s.getMem (s.getReg .x21)) 2 <<< 4 ∧ t.getReg .x7 = s.getReg .x10 <<< 24 ∧
    t.getReg .x14 = Rv.hw (s.getMem (s.getReg .x21 + 8)) 2 ∧ t.getReg .x15 = Rv.hw (s.getMem (s.getReg .x21 + 8)) 3 ∧
    t.getReg .x24 = (Rv.hw (s.getMem (s.getReg .x21)) 0 <<< 8) ||| (s.getReg .x10 <<< 24) ∧ t.getReg .x25 = 0 ∧
    (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x14 → r ≠ .x15 → r ≠ .x24 → r ≠ .x25 → t.getReg r = s.getReg r) ∧
    ∀ a, t.getMem a = if a = (Rv.hw (s.getMem (s.getReg .x21)) 2 <<< 4) + 840 then (0 : Word)
      else if a = 832 then ((Rv.hw (s.getMem (s.getReg .x21)) 0 <<< 8) ||| (s.getReg .x10 <<< 24)) ||| 3
      else s.getMem a
  callSeed : ∀ s : MachineState, s.pc = entry + 0x30 → ∃ t, Steps image s 3 3 t ∧ t.pc = seed.entry ∧
    t.getReg .x10 = s.getReg .x24 ||| 1 ∧ t.getReg .x11 = s.getReg .x25 ∧ t.getReg .x30 = entry + 0x3c ∧
    (∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x30 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  afterSeed : ∀ s : MachineState, s.pc = entry + 0x3c → ∃ t, Steps image s 3 3 t ∧ t.pc = entry + 0x48 ∧
    t.getReg .x6 = s.getReg .x24 ||| 2 ∧ t.getReg .x17 = 0 ∧
    (∀ r, r ≠ .x6 → r ≠ .x17 → t.getReg r = s.getReg r) ∧
    ∀ a, t.getMem a = if a = 128 then s.getReg .x24 ||| 2 else s.getMem a
  br1 : ∀ s : MachineState, s.pc = entry + 0x48 → fetch image s = some (.base (.BEQ .x16 .x0 8))
  lbu : ∀ s : MachineState, s.pc = entry + 0x4c → fetch image s = some (.base (.LBU .x17 .x25 0x548))
  callSteps1 : ∀ s : MachineState, s.pc = entry + 0x50 →
    Oblig.all s [.align8 (.reg .x21), .valid ⟨some (.reg .x21), 6⟩ 2] →
    ∃ t, Steps image s 4 4 t ∧ t.pc = steps.entry ∧
    t.getReg .x13 = (Rv.hw (s.getMem (s.getReg .x21)) 3 + 0xffffffffffffffff) - s.getReg .x17 ∧
    t.getReg .x30 = entry + 0x60 ∧
    (∀ r, r ≠ .x13 → r ≠ .x30 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  br2 : ∀ s : MachineState, s.pc = entry + 0x60 → fetch image s = some (.base (.BEQ .x16 .x0 8))
  callRec : ∀ h : recOk, ∀ s : MachineState, s.pc = entry + 0x64 → ∃ t, Steps image s 1 1 t ∧ t.pc = (recb h).entry ∧
    t.getReg .x31 = entry + 0x68 ∧ (∀ r, r ≠ .x31 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  callSteps2 : ∀ s : MachineState, s.pc = entry + 0x68 → ∃ t, Steps image s 2 2 t ∧ t.pc = steps.entry ∧
    t.getReg .x13 = s.getReg .x17 ∧ t.getReg .x30 = entry + 0x70 ∧
    (∀ r, r ≠ .x13 → r ≠ .x30 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  store : ∀ s : MachineState, s.pc = entry + 0x70 → Oblig.all s obl70 → ∃ t, Steps image s 16 16 t ∧
    t.pc = entry + 0xb0 ∧
    t.getReg .x6 = Rv.hw (s.getMem (s.getReg .x21)) 2 ∧
    t.getReg .x7 = s.getMem ((Rv.hw (s.getMem (s.getReg .x21)) 2 <<< 4) + 840) ||| (s.getMem 160 <<< ((s.getReg .x25).toNat % 64)) ∧
    t.getReg .x14 = s.getReg .x14 + 16 ∧ t.getReg .x15 = s.getReg .x15 + 1 ∧
    t.getReg .x25 = s.getReg .x25 + 1 ∧ t.getReg .x28 = s.getReg .x25 <<< 4 ∧
    t.getReg .x29 = Rv.hw (s.getMem (s.getReg .x21)) 2 <<< 4 ∧
    (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x14 → r ≠ .x15 → r ≠ .x25 → r ≠ .x28 → r ≠ .x29 →
      t.getReg r = s.getReg r) ∧
    ∀ a, t.getMem a = if a = (Rv.hw (s.getMem (s.getReg .x21)) 2 <<< 4) + 840 then
        s.getMem ((Rv.hw (s.getMem (s.getReg .x21)) 2 <<< 4) + 840) ||| (s.getMem 160 <<< ((s.getReg .x25).toNat % 64))
      else if a = (s.getReg .x25 <<< 4) + 848 then s.getMem 152
      else if a = (s.getReg .x25 <<< 4) + 840 then s.getMem 144 else s.getMem a
  br3 : ∀ s : MachineState, s.pc = entry + 0xb0 → fetch image s = some (.base (.BNE .x25 .x6 0x1f80))
  callHn : ∀ s : MachineState, s.pc = entry + 0xb4 →
    Oblig.all s [.align8 (.reg .x21), .valid ⟨some (.reg .x21), 16⟩ 2] →
    ∃ t, Steps image s 3 3 t ∧ t.pc = hn.entry ∧
    t.getReg .x10 = 832 ∧ t.getReg .x11 = Rv.hw (s.getMem (s.getReg .x21 + 16)) 0 ∧ t.getReg .x31 = entry + 0xc0 ∧
    (∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x31 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  ret : ∀ s : MachineState, s.pc = entry + 0xc0 → fetch image s = some (.base (.JALR .x0 .x4 0))
  pc48 : entry + 0x48 + 8 = entry + 0x50
  pc48' : entry + 0x48 + 4 = entry + 0x4c
  pc4c : entry + 0x4c + 4 = entry + 0x50
  pc60 : entry + 0x60 + 8 = entry + 0x68
  pc60' : entry + 0x60 + 4 = entry + 0x64
  pcb0 : entry + 0xb0 + 0xffffffffffffff80 = entry + 0x30
  pcb0' : entry + 0xb0 + 4 = entry + 0xb4
  even3c : (entry + 0x3c).toNat % 2 = 0
  even60 : (entry + 0x60).toNat % 2 = 0
  even68 : (entry + 0x68).toNat % 2 = 0
  even70 : (entry + 0x70).toNat % 2 = 0
  evenc0 : (entry + 0xc0).toNat % 2 = 0

end ShrincsGolfCandidate.BigRung.M.Tree.OTSKEY
