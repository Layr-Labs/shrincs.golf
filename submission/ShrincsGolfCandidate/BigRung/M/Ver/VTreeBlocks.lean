import ShrincsGolfCandidate.BigRung.M.Ver.CLIMB
import ShrincsGolfCandidate.BigRung.M.Lib.LOADV
import ShrincsGolfCandidate.BigRung.M.Lib.STEPS
import ShrincsGolfCandidate.BigRung.M.Lib.Bytes

namespace ShrincsGolfCandidate.BigRung.M.Ver.VTREE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv

def overlay {α : Type} [DecidableEq α] (base : α → Word) : List (α × Word) → α → Word
  | [], key => base key
  | (key', value) :: rest, key => if key = key' then value else overlay base rest key

def Segment (image : Image) (start stop : Word) (steps cycles : ℕ) (ok : MachineState → Prop)
    (trash : List Reg) (regs : MachineState → List (Reg × Word)) (mem : MachineState → List (Word × Word)) :=
  ∀ s : MachineState, s.pc = start → ok s → ∃ t, Steps image s steps cycles t ∧ t.pc = stop ∧
    (∀ reg, reg ∉ trash → t.getReg reg = overlay s.getReg (regs s) reg) ∧
    ∀ addr, t.getMem addr = overlay s.getMem (mem s) addr

abbrev shl := BinOp.eval .sll
abbrev bor := BinOp.eval .or
abbrev sub := BinOp.eval .sub
abbrev mul := BinOp.eval .mul
abbrev yes (_ : MachineState) := True
abbrev empty {α : Type} (_ : MachineState) : List α := []

def ctAddr (s : MachineState) : Word := shl (s.getReg .x10) 3 + 1288
def globalChild (s : MachineState) : Word := shl (s.getReg .x10) 7 + s.getMem (ctAddr s)
def baseWord (s : MachineState) : Word := bor (shl (s.getMem 1280) 24) (shl (globalChild s) 8)

def packAddr (s : MachineState) (idx : Reg) (base : Word) : Word := shl (s.getReg idx) 4 + base

def storeOk (idx : Reg) (base bitmap : Word) (s : MachineState) : Prop :=
  bitmap ≠ packAddr s idx (base + 8) ∧ bitmap ≠ packAddr s idx (base + 16) ∧
  160 ≠ packAddr s idx (base + 8) ∧ 160 ≠ packAddr s idx (base + 16) ∧
  accessValid (packAddr s idx (base + 16)) 8 = true ∧ accessValid (packAddr s idx (base + 8)) 8 = true

def storeWords (idx : Reg) (base bitmap : Word) (s : MachineState) : List (Word × Word) :=
  [(bitmap, bor (s.getMem bitmap) (shl (s.getMem 160) (s.getReg idx))),
   (packAddr s idx (base + 16), s.getMem 152), (packAddr s idx (base + 8), s.getMem 144)]

structure Blocks (image : Image) where
  entry : Word
  loadv : Lib.LOADV.Blocks image
  steps : Lib.STEPS.Blocks image
  hc : Lib.HC.Blocks image
  hn : Lib.HN.Blocks image
  climb : CLIMB.Blocks image
  start : Segment image entry (entry + 80) 20 26 (fun s => accessValid (ctAddr s) 8 = true) [.x6,.x7]
    (fun s => [(.x18,globalChild s), (.x14,2064 + mul (s.getReg .x10) 288),
      (.x15,mul (s.getReg .x10) 11 + 117), (.x20,baseWord s), (.x19,0)])
    (fun s => [(696,0), (576,bor (baseWord s) 10)])
  rev : ∀ s : MachineState, s.pc = entry + 80 → fetch image s = some (.base (.LBU .x6 .x19 1384))
  test : ∀ s : MachineState, s.pc = entry + 84 → fetch image s = some (.base (.BEQ .x6 .x0 152))
  reset : Segment image (entry + 88) (entry + 96) 2 2 yes [] (fun _ => [(.x16,0)]) (fun _ => [(568,0)])
  loadChain : Segment image (entry + 96) loadv.entry 1 1 yes [] (fun _ => [(.x31,entry+100)]) empty
  chainIndex : Segment image (entry + 100) (entry + 124) 6 6 yes [.x6]
    (fun s => [(.x14,s.getReg .x14 + 16), (.x15,s.getReg .x15 + 1), (.x7,shl (s.getReg .x19) 2 + s.getReg .x16)])
    (fun s => [(128,bor (s.getReg .x20) 7)])
  chainDigit : ∀ s : MachineState, s.pc = entry + 124 → fetch image s = some (.base (.LBU .x13 .x7 1392))
  chainSteps : Segment image (entry + 128) steps.entry 6 6 yes [.x6] (fun _ => [(.x30,entry+152)])
    (fun s => [(136,bor (shl (sub 31 (s.getReg .x13)) 8) (s.getReg .x16))])
  putChain : Segment image (entry + 152) (entry + 200) 12 12 (storeOk .x16 512 568) [.x7,.x28]
    (fun s => [(.x16,s.getReg .x16 + 1), (.x6,3)]) (storeWords .x16 512 568)
  chainNext : ∀ s : MachineState, s.pc = entry + 200 → fetch image s = some (.base (.BNE .x16 .x6 8088))
  groupHash : Segment image (entry + 204) hc.entry 5 5 yes [.x6]
    (fun _ => [(.x10,512),(.x11,64),(.x31,entry+224)]) (fun s => [(512,bor (s.getReg .x20) 8)])
  fullGroup : Segment image (entry + 224) (entry + 272) 3 3 yes [] (fun _ => [(.x13,15)]) (fun _ => [(136,0)])
  loadHidden : Segment image (entry + 236) loadv.entry 1 1 yes [] (fun _ => [(.x31,entry+240)]) empty
  hiddenIndex : Segment image (entry + 240) (entry + 252) 3 3 yes []
    (fun s => [(.x14,s.getReg .x14 + 16), (.x15,s.getReg .x15 + 1),(.x7,shl (s.getReg .x19) 2)]) empty
  hiddenDigit : ∀ s : MachineState, s.pc = entry + 252 → fetch image s = some (.base (.LBU .x13 .x7 1395))
  shortGroup : Segment image (entry + 256) (entry + 272) 4 4 yes [.x6] empty
    (fun s => [(136,shl (sub 15 (s.getReg .x13)) 8)])
  groupSteps : Segment image (entry + 272) steps.entry 3 3 yes [.x6] (fun _ => [(.x30,entry+284)])
    (fun s => [(128,bor (s.getReg .x20) 9)])
  putGroup : Segment image (entry + 284) (entry + 344) 15 15 (storeOk .x19 576 696) [.x7,.x28]
    (fun s => [(.x19,s.getReg .x19 + 1), (.x20,s.getReg .x20 + 1048576), (.x6,7)]) (storeWords .x19 576 696)
  groupNext : ∀ s : MachineState, s.pc = entry + 344 → fetch image s = some (.base (.BNE .x19 .x6 7928))
  childHash : Segment image (entry + 348) hn.entry 3 3 yes [] (fun _ => [(.x10,576),(.x11,128),(.x31,entry+360)]) empty
  path : Segment image (entry + 360) climb.entry 9 9 yes [.x6]
    (fun s => [(.x10,bor (shl (s.getMem 1280) 24) 11),(.x11,s.getReg .x18),(.x12,7),(.x13,20),
      (.x15,s.getReg .x14),(.x14,8),(.x3,entry+396)]) empty
  ret : ∀ s : MachineState, s.pc = entry + 396 → fetch image s = some (.base (.JALR .x0 .x1 0))
  even : ∀ offset : ℕ, offset % 2 = 0 → (entry + BitVec.ofNat 64 offset).toNat % 2 = 0

end ShrincsGolfCandidate.BigRung.M.Ver.VTREE
