import ShrincsGolfCandidate.BigRung.M.Tree.SChildBlocks
import ShrincsGolfCandidate.BigRung.M.Tree.ReduceBlocks

namespace ShrincsGolfCandidate.BigRung.M.Tree.STREEF

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Rv (RegsPreserved)

def storeWord (s : MachineState) (off : Word) : Word := (s.getReg .x21 <<< 4) + off

def StoreOK (s : MachineState) : Prop :=
  accessValid (storeWord s 8200) 8 = true ∧ (208 : Word) ≠ storeWord s 8192 ∧
    accessValid (storeWord s 8192) 8 = true

structure Blocks (image : Image) where
  entry : Word
  childEntry : Word
  reduceEntry : Word
  child : SCHILD.Blocks image
  reduce : REDUCE.Blocks image
  child_at : child.entry = childEntry
  reduce_at : reduce.entry = reduceEntry
  init : ∀ s : MachineState, s.pc = entry → accessValid ((s.getReg .x10 <<< 3) + 1288) 8 = true →
    ∃ t, Steps image s 13 19 t ∧ t.pc = entry + 52 ∧ t.getReg .x18 = s.getReg .x10 ∧
    t.getReg .x19 = s.getMem ((s.getReg .x10 <<< 3) + 1288) ∧ t.getReg .x20 = s.getReg .x10 <<< 7 ∧
    t.getReg .x21 = 0 ∧ t.getReg .x22 = s.getReg .x10 * 288 + 2064 ∧
    t.getReg .x23 = s.getReg .x10 * 11 + 117 ∧
    RegsPreserved s t [.x6,.x18,.x19,.x20,.x21,.x22,.x23] ∧ ∀ a, t.getMem a = s.getMem a
  call : ∀ s : MachineState, s.pc = entry + 52 → ∃ t, Steps image s 6 6 t ∧ t.pc = childEntry ∧
    t.getReg .x4 = entry + 76 ∧ t.getReg .x10 = s.getReg .x20 + s.getReg .x21 ∧
    t.getReg .x11 = (if (s.getReg .x21 - s.getReg .x19).ult 1 then 1 else 0) ∧
    t.getReg .x14 = s.getReg .x22 ∧ t.getReg .x15 = s.getReg .x23 ∧
    RegsPreserved s t [.x4,.x6,.x10,.x11,.x14,.x15] ∧ ∀ a, t.getMem a = s.getMem a
  store : ∀ s : MachineState, s.pc = entry + 76 → StoreOK s → ∃ t, Steps image s 9 9 t ∧
    t.pc = entry + 112 ∧ t.getReg .x21 = s.getReg .x21 + 1 ∧ t.getReg .x6 = 128 ∧
    RegsPreserved s t [.x6,.x7,.x21] ∧ ∀ a, t.getMem a =
      if a = storeWord s 8200 then s.getMem 208 else if a = storeWord s 8192 then s.getMem 200 else s.getMem a
  back : ∀ s : MachineState, s.pc = entry + 112 → fetch image s = some (.base (.BNE .x21 .x6 0x1fc4))
  setup : ∀ s : MachineState, s.pc = entry + 116 → ∃ t, Steps image s 10 10 t ∧ t.pc = reduceEntry ∧
    t.getReg .x4 = entry + 156 ∧ t.getReg .x24 = 7 ∧ t.getReg .x27 = s.getReg .x19 ∧
    t.getReg .x13 = s.getReg .x22 + 176 ∧ t.getReg .x14 = s.getReg .x20 ∧
    t.getReg .x15 = (s.getMem 1280 <<< 24 ||| 11) ∧ t.getReg .x16 = 20 ∧ t.getReg .x17 = 8 ∧
    RegsPreserved s t [.x4,.x6,.x13,.x14,.x15,.x16,.x17,.x24,.x27] ∧ ∀ a, t.getMem a = s.getMem a
  ret : ∀ s : MachineState, s.pc = entry + 156 → fetch image s = some (.base (.JALR .x0 .x1 0))
  evenChild : (entry + 76).toNat % 2 = 0
  evenReduce : (entry + 156).toNat % 2 = 0

theorem branch {image : Image} (B : Blocks image) (s : MachineState) (pc : s.pc = B.entry + 112) :
    Steps image s 1 1 (s.setPC (if s.getReg .x21 = s.getReg .x6 then B.entry + 116 else B.entry + 52)) := by
  have h := ShrincsGolfCandidate.BigRung.Rv.Steps.branch (B.back s pc)
    (show classify (.base (.BNE .x21 .x6 0x1fc4)) = some (.branch .ne .x21 .x6 0xffffffffffffffc4) from rfl) rfl
  by_cases eq : s.getReg .x21 = s.getReg .x6 <;>
    simpa [CmpOp.eval, eq, pc, BitVec.add_assoc] using h

end ShrincsGolfCandidate.BigRung.M.Tree.STREEF

#print axioms ShrincsGolfCandidate.BigRung.M.Tree.STREEF.branch
