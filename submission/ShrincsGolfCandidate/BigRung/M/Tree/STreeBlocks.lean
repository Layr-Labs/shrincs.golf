import ShrincsGolfCandidate.BigRung.M.Tree.OtsKeyBlocks
import ShrincsGolfCandidate.BigRung.M.Tree.ReduceBlocks

namespace ShrincsGolfCandidate.BigRung.M.Tree.STREE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Rv (RegsPreserved)

def storeY : E := .bin .sll (.reg .x22) (.c 4)
def storeObls : List Oblig := [.valid ⟨some storeY,8200⟩ 8, .ne ⟨none,208⟩ ⟨some storeY,8192⟩,
  .valid ⟨some storeY,8192⟩ 8]

structure Blocks (image : Image) where
  entry : Word
  ots : OTSKEY.Blocks image
  red : REDUCE.Blocks image
  init : ∀ s : MachineState, s.pc = entry → Oblig.all s [.align8 (.reg .x21), .valid ⟨some (.reg .x21), 2⟩ 2] →
    ∃ t, Steps image s 5 5 t ∧ t.pc = entry+0x14 ∧ t.getReg .x18 = s.getReg .x12 ∧ t.getReg .x19 = s.getReg .x13 ∧
      t.getReg .x23 = s.getReg .x11 <<< ((Rv.hw (s.getMem (s.getReg .x21)) 1).toNat % 64) ∧ t.getReg .x22 = 0 ∧
      RegsPreserved s t [.x6,.x18,.x19,.x22,.x23] ∧ ∀ a, t.getMem a = s.getMem a
  head : ∀ s : MachineState, s.pc = entry+0x14 → Oblig.all s [.align8 (.reg .x21), .valid ⟨some (.reg .x21), 2⟩ 2] →
    ∃ t, Steps image s 3 3 t ∧ t.pc = entry+0x20 ∧ t.getReg .x7 = (1 : Word) <<< ((Rv.hw (s.getMem (s.getReg .x21)) 1).toNat % 64) ∧
      RegsPreserved s t [.x6,.x7] ∧ ∀ a, t.getMem a = s.getMem a
  br : ∀ s : MachineState, s.pc = entry+0x20 → fetch image s = some (.base (.BEQ .x22 .x7 0x38))
  callOts : ∀ s : MachineState, s.pc = entry+0x24 → ∃ t, Steps image s 4 4 t ∧ t.pc = ots.entry ∧
    t.getReg .x4 = entry+0x34 ∧ t.getReg .x10 = s.getReg .x23 + s.getReg .x22 ∧
    t.getReg .x16 = (if (s.getReg .x22 - s.getReg .x18).ult 1 then 1 else 0) ∧
    RegsPreserved s t [.x4,.x6,.x10,.x16] ∧ ∀ a, t.getMem a = s.getMem a
  store : ∀ s : MachineState, s.pc = entry+0x34 → Oblig.all s storeObls →
    ∃ t, Steps image s 9 9 t ∧ t.pc = entry+0x14 ∧ t.getReg .x22 = s.getReg .x22+1 ∧
      RegsPreserved s t [.x6,.x7,.x22] ∧ ∀ a, t.getMem a = if a = (s.getReg .x22 <<< 4)+8200 then s.getMem 208
        else if a = (s.getReg .x22 <<< 4)+8192 then s.getMem 200 else s.getMem a
  callRed : ∀ s : MachineState, s.pc = entry+0x58 →
    Oblig.all s [.valid ⟨some (.reg .x21), 0⟩ 2, .align8 (.reg .x21), .valid ⟨some (.reg .x21), 2⟩ 2] →
    ∃ t, Steps image s 10 10 t ∧ t.pc = red.entry ∧
      t.getReg .x4 = entry+0x80 ∧ t.getReg .x24 = Rv.hw (s.getMem (s.getReg .x21)) 1 ∧ t.getReg .x27 = s.getReg .x18 ∧
      t.getReg .x13 = s.getReg .x19 ∧ t.getReg .x14 = s.getReg .x23 ∧ t.getReg .x15 = (Rv.hw (s.getMem (s.getReg .x21)) 0 <<< 8) ||| 4 ∧
      t.getReg .x16 = 16 ∧ t.getReg .x17 = 24 ∧ RegsPreserved s t [.x4,.x6,.x13,.x14,.x15,.x16,.x17,.x24,.x27] ∧
      ∀ a, t.getMem a = s.getMem a
  ret : ∀ s : MachineState, s.pc = entry+0x80 → fetch image s = some (.base (.JALR .x0 .x3 0))
  outPC : entry+0x20+0x38 = entry+0x58
  bodyPC : entry+0x20+4 = entry+0x24
  even34 : (entry+0x34).toNat % 2 = 0
  even80 : (entry+0x80).toNat % 2 = 0

end ShrincsGolfCandidate.BigRung.M.Tree.STREE
