import ShrincsGolfCandidate.BigRung.M.Main.SignDSearch
import ShrincsGolfCandidate.BigRung.M.Lib.PUTBITS
import ShrincsGolfCandidate.BigRung.M.Lib.Table

namespace ShrincsGolfCandidate.BigRung.M.Main.SignStart

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.ShrincsRv

def setupMem (s : MachineState) (a : Word) : Word :=
  if a = 304 then s.getMem 24 else if a = 448 then s.getMem 24 else
  if a = 296 then s.getMem 16 else if a = 440 then s.getMem 16 else
  if a = 288 then s.getMem 8 else if a = 432 then s.getMem 8 else
  if a = 280 then s.getMem 0 else if a = 424 then s.getMem 0 else
  if a = 416 then s.getMem 56 else if a = 408 then s.getMem 48 else
  if a = 400 then s.getMem 40 else if a = 392 then s.getMem 32 else
  if a = 384 then 13 else Lib.Table.mem s a

def copyMem (s : MachineState) (a : Word) : Word :=
  if a = 272 then s.getMem 208 else if a = 2056 then s.getMem 208 else
  if a = 264 then s.getMem 200 else if a = 2048 then s.getMem 200 else s.getMem a

structure Blocks (image : Image) where
  search : DSearch.Blocks image
  put : Lib.PUTBITS.Blocks image
  setup : ∀ s : MachineState, s.pc = search.entry → ∃ t, Steps image s 861 1008 t ∧
    t.pc = search.hn.entry ∧ t.getReg .x31 = search.entry + 100 ∧ t.getReg .x10 = 384 ∧
    t.getReg .x11 = 128 ∧ t.getReg .x2 = BitVec.ofNat 64 Rv.DATA.base ∧ ∀ a, t.getMem a = setupMem s a
  copyR : ∀ s : MachineState, s.pc = search.entry + 100 → ∃ t, Steps image s 9 9 t ∧
    t.pc = search.entry + 136 ∧ t.getReg .x8 = 0 ∧ t.getReg .x2 = s.getReg .x2 ∧
    ∀ a, t.getMem a = copyMem s a
  callPut : ∀ s : MachineState, s.pc = search.entry + 184 → ∃ t, Steps image s 3 3 t ∧
    t.pc = put.entry ∧ t.getReg .x31 = search.entry + 196 ∧ t.getReg .x10 = s.getReg .x8 ∧
    t.getReg .x11 = 0 ∧ t.getReg .x2 = s.getReg .x2 ∧ ∀ a, t.getMem a = s.getMem a
  firstTree : ∀ s : MachineState, s.pc = search.entry + 196 → ∃ t, Steps image s 1 1 t ∧
    t.pc = search.entry + 200 ∧ t.getReg .x8 = 0 ∧ t.getReg .x2 = s.getReg .x2 ∧
    ∀ a, t.getMem a = s.getMem a
  success : ∀ s : MachineState, s.pc = search.entry + 488 → ∃ t, Steps image s 3 3 t ∧
    fetch image t = some (.base .ECALL) ∧ t.getReg .x5 = 1 ∧ t.getReg .x10 = 0 ∧
    ∀ a, t.getMem a = s.getMem a
  even100 : (search.entry + 100).toNat % 2 = 0
  even196 : (search.entry + 196).toNat % 2 = 0

end ShrincsGolfCandidate.BigRung.M.Main.SignStart
