/-
M.Tree.ReduceBlocks (KEYGEN-M). The path equations of REDUCE (CONTRACTS.md 5, level tp; 51 instructions, link
tp; sign and keygen): the in-place Merkle reduction of LV[0 .. 2^h) with optional path recording, relative to
its entry, over any image. Instances: `M.Tree.Blocks.{Keygen,Sign}.reduce` (`calc/mkey/tmpl/REDUCE.tmpl`).

    +0x00 li s9,1
    +0x04 outer: bltu s8,s9,end(+0xc8)
    +0x08 beq a3,zero,+0x30
    +0x0c [a3] := LV[s11 xor 1] (two doublewords); a3 += 16
    +0x30 srli s11,s11,1; li s10,0
    +0x38 inner: t2 := 1 << (s8 - s9); +0x44 beq s10,t2,+0xc0
    +0x48 NB[8..39] := LV[2 s10], LV[2 s10 + 1]; NB[0] := ((a4 >> s9) + s10) << a7 | s9 << a6 | a5;
          a0 := NB; a1 := 64; jal t6,HN
    +0x9c LV[s10] := NB[8..23]; s10 += 1; j inner
    +0xc0 s9 += 1; j outer
    +0xc8 end: jalr zero,0(tp)
-/
import ShrincsGolfCandidate.BigRung.M.Lib.HN

namespace ShrincsGolfCandidate.BigRung.M.Tree.REDUCE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv

/-- `((s11 xor 1) << 4)`. -/
def X4 : E := .bin .sll (.bin .xor (.reg .x27) (.c 1)) (.c 4)
/-- `s10 << 5`. -/
def Y5 : E := .bin .sll (.reg .x26) (.c 5)
/-- `s10 << 4`. -/
def Y4 : E := .bin .sll (.reg .x26) (.c 4)

def oblP : List Oblig :=
  [.valid ⟨some (.reg .x13), 8⟩ 8, .valid ⟨some (.reg .x13), 0⟩ 8, .valid ⟨some X4, 8200⟩ 8,
   .valid ⟨some X4, 8192⟩ 8]

def oblB : List Oblig :=
  [.ne ⟨some Y5, 8216⟩ ⟨none, 200⟩, .ne ⟨some Y5, 8216⟩ ⟨none, 208⟩, .ne ⟨some Y5, 8216⟩ ⟨none, 216⟩,
   .valid ⟨some Y5, 8216⟩ 8, .ne ⟨some Y5, 8208⟩ ⟨none, 200⟩, .ne ⟨some Y5, 8208⟩ ⟨none, 208⟩,
   .valid ⟨some Y5, 8208⟩ 8, .ne ⟨some Y5, 8200⟩ ⟨none, 200⟩, .valid ⟨some Y5, 8200⟩ 8,
   .valid ⟨some Y5, 8192⟩ 8]

def oblK : List Oblig :=
  [.valid ⟨some Y4, 8200⟩ 8, .ne ⟨none, 208⟩ ⟨some Y4, 8192⟩, .valid ⟨some Y4, 8192⟩ 8]

/-- The node word the code forms. -/
def nodeWord (s : MachineState) : Word :=
  ((((s.getReg .x14 >>> ((s.getReg .x25).toNat % 64)) + s.getReg .x26) <<< ((s.getReg .x17).toNat % 64)) |||
    (s.getReg .x25 <<< ((s.getReg .x16).toNat % 64))) ||| s.getReg .x15

structure Blocks (image : Image) where
  entry : Word
  hn : M.Lib.HN.Blocks image
  init : ∀ s : MachineState, s.pc = entry → ∃ t, Steps image s 1 1 t ∧ t.pc = entry + 4 ∧
    t.getReg .x25 = 1 ∧ (∀ r, r ≠ .x25 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  head : ∀ s : MachineState, s.pc = entry + 4 → fetch image s = some (.base (.BLTU .x24 .x25 0xc4))
  pbr : ∀ s : MachineState, s.pc = entry + 8 → fetch image s = some (.base (.BEQ .x13 .x0 0x28))
  path : ∀ s : MachineState, s.pc = entry + 0xc → Oblig.all s oblP → ∃ t, Steps image s 9 9 t ∧
    t.pc = entry + 0x30 ∧ t.getReg .x13 = s.getReg .x13 + 16 ∧
    (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x13 → r ≠ .x28 → r ≠ .x29 → t.getReg r = s.getReg r) ∧
    ∀ a, t.getMem a = if a = s.getReg .x13 + 8 then s.getMem (((s.getReg .x27 ^^^ 1) <<< 4) + 8200)
      else if a = s.getReg .x13 + 0 then s.getMem (((s.getReg .x27 ^^^ 1) <<< 4) + 8192) else s.getMem a
  shift : ∀ s : MachineState, s.pc = entry + 0x30 → ∃ t, Steps image s 2 2 t ∧ t.pc = entry + 0x38 ∧
    t.getReg .x27 = s.getReg .x27 >>> 1 ∧ t.getReg .x26 = 0 ∧
    (∀ r, r ≠ .x26 → r ≠ .x27 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  ihead : ∀ s : MachineState, s.pc = entry + 0x38 → ∃ t, Steps image s 3 3 t ∧ t.pc = entry + 0x44 ∧
    t.getReg .x7 = 1 <<< ((s.getReg .x24 - s.getReg .x25).toNat % 64) ∧
    (∀ r, r ≠ .x6 → r ≠ .x7 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  ibr : ∀ s : MachineState, s.pc = entry + 0x44 → fetch image s = some (.base (.BEQ .x26 .x7 0x7c))
  body : ∀ s : MachineState, s.pc = entry + 0x48 → Oblig.all s oblB → ∃ t, Steps image s 21 21 t ∧
    t.pc = hn.entry ∧ t.getReg .x10 = 192 ∧ t.getReg .x11 = 64 ∧ t.getReg .x31 = entry + 0x9c ∧
    (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
    ∀ a, t.getMem a = if a = 192 then nodeWord s
      else if a = 224 then s.getMem ((s.getReg .x26 <<< 5) + 8216)
      else if a = 216 then s.getMem ((s.getReg .x26 <<< 5) + 8208)
      else if a = 208 then s.getMem ((s.getReg .x26 <<< 5) + 8200)
      else if a = 200 then s.getMem ((s.getReg .x26 <<< 5) + 8192) else s.getMem a
  back : ∀ s : MachineState, s.pc = entry + 0x9c → Oblig.all s oblK → ∃ t, Steps image s 9 9 t ∧
    t.pc = entry + 0x38 ∧ t.getReg .x26 = s.getReg .x26 + 1 ∧
    (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x26 → t.getReg r = s.getReg r) ∧
    ∀ a, t.getMem a = if a = (s.getReg .x26 <<< 4) + 8200 then s.getMem 208
      else if a = (s.getReg .x26 <<< 4) + 8192 then s.getMem 200 else s.getMem a
  next : ∀ s : MachineState, s.pc = entry + 0xc0 → ∃ t, Steps image s 2 2 t ∧ t.pc = entry + 4 ∧
    t.getReg .x25 = s.getReg .x25 + 1 ∧ (∀ r, r ≠ .x25 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  ret : ∀ s : MachineState, s.pc = entry + 0xc8 → fetch image s = some (.base (.JALR .x0 .x4 0))
  pc4 : entry + 4 + 0xc4 = entry + 0xc8
  pc4' : entry + 4 + 4 = entry + 8
  pc8 : entry + 8 + 0x28 = entry + 0x30
  pc8' : entry + 8 + 4 = entry + 0xc
  pc44 : entry + 0x44 + 0x7c = entry + 0xc0
  pc44' : entry + 0x44 + 4 = entry + 0x48
  even9c : (entry + 0x9c).toNat % 2 = 0

end ShrincsGolfCandidate.BigRung.M.Tree.REDUCE
