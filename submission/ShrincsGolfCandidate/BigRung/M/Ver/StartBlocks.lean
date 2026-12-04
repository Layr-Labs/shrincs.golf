import ShrincsGolfCandidate.BigRung.M.Dig.ADMIT
import ShrincsGolfCandidate.BigRung.M.Dig.UNRANK
import ShrincsGolfCandidate.BigRung.M.Ver.VLAYER
import ShrincsGolfCandidate.BigRung.M.Lib.Table

namespace ShrincsGolfCandidate.BigRung.M.Ver.Start

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv

abbrev W := BitVec.ofNat 64

def Same (s t : MachineState) : Prop :=
  t.getReg .x2 = s.getReg .x2 ∧ ∀ a, t.getMem a = s.getMem a

def MdigMem (s t : MachineState) : Prop := ∀ a, t.getMem a =
  if a = 304 then s.getMem 24 else if a = 296 then s.getMem 16 else
  if a = 288 then s.getMem 8 else if a = 280 then s.getMem 0 else
  if a = 272 then s.getMem 2056 else if a = 264 then s.getMem 2048 else
  if a = 256 then (s.getReg .x10 <<< 8) ||| 14 else s.getMem a

def Bne (image : Riscv.Image) (pc : Word) (x y : Reg) (yes no : Word) : Prop :=
  ∀ s : MachineState, s.pc = pc → Steps image s 1 1 (s.setPC (if s.getReg x ≠ s.getReg y then yes else no))

def LegacyPad (image : Riscv.Image) (entry : Word) : Prop := ∀ s : MachineState, s.pc = entry → ∃ t, Steps image s 4 4 t ∧ t.pc = entry + 16 ∧
    t.getReg .x6 = Rv.tailDw s 3 >>> 62 ∧ t.getReg .x9 = 5328 ∧ Same s t

def LegacyParsed (image : Riscv.Image) (entry : Word) : Prop := Bne image (entry + 120) .x10 .x0 (entry + 268) (entry + 124)

structure Blocks (image : Riscv.Image) where
  entry : Word
  getbits : Lib.GETBITS.Blocks image
  hn : Lib.HN.Blocks image
  admitB : Dig.ADMIT.Blocks image
  unrank : Dig.UNRANK.Blocks image
  vtree : Word
  vlayer : VLAYER.Blocks image
  even : ∀ n ∈ [36,116,120,140,148,208,220], (entry + W n).toNat % 2 = 0
  padding : Bne image (entry + 16) .x6 .x0 (entry + 268) (entry + 20)
  counter : ∀ s : MachineState, s.pc = entry + 20 → ∃ t, Steps image s 4 4 t ∧ t.pc = getbits.entry ∧
    t.getReg .x10 = s.getReg .x9 ∧ t.getReg .x11 = 0 ∧ t.getReg .x12 = 25 ∧ t.getReg .x31 = entry + 36 ∧ Same s t
  mdig : ∀ s : MachineState, s.pc = entry + 36 → ∃ t, Steps image s 20 20 t ∧ t.pc = hn.entry ∧
    t.getReg .x10 = 256 ∧ t.getReg .x11 = 64 ∧ t.getReg .x31 = entry + 116 ∧ t.getReg .x2 = s.getReg .x2 ∧ MdigMem s t
  gate : ∀ s : MachineState, s.pc = entry + 116 → ∃ t, Steps image s 1 1 t ∧ t.pc = admitB.entry ∧
    t.getReg .x1 = entry + 120 ∧ Same s t
  forest : ∀ s : MachineState, s.pc = entry + 124 → ∃ t, Steps image s 1 1 t ∧ t.pc = entry + 128 ∧
    t.getReg .x8 = 0 ∧ Same s t
  rank : ∀ (i : Fin 4) (s : MachineState), s.pc = entry + 128 → s.getReg .x8 = W i →
    ∃ t, Steps image s 3 3 t ∧ t.pc = unrank.entry ∧ t.getReg .x10 = s.getMem (W (1320 + 8 * i)) ∧
      t.getReg .x1 = entry + 140 ∧ t.getReg .x8 = s.getReg .x8 ∧ Same s t
  tree : ∀ s : MachineState, s.pc = entry + 140 → ∃ t, Steps image s 2 2 t ∧ t.pc = vtree ∧
    t.getReg .x10 = s.getReg .x8 ∧ t.getReg .x1 = entry + 148 ∧ t.getReg .x8 = s.getReg .x8 ∧ Same s t
  store : ∀ (i : Fin 4) (s : MachineState), s.pc = entry + 148 → s.getReg .x8 = W i →
    ∃ t, Steps image s 7 7 t ∧ t.pc = entry + 176 ∧ t.getReg .x8 = W (i.val + 1) ∧ t.getReg .x6 = 4 ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ a, t.getMem a = if a = W (720 + 16 * i) then s.getMem 208 else
        if a = W (712 + 16 * i) then s.getMem 200 else s.getMem a
  treeBack : Bne image (entry + 176) .x8 .x6 (entry + 128) (entry + 180)
  root : ∀ s : MachineState, s.pc = entry + 180 → ∃ t, Steps image s 7 7 t ∧ t.pc = hn.entry ∧
    t.getReg .x10 = 704 ∧ t.getReg .x11 = 128 ∧ t.getReg .x31 = entry + 208 ∧ t.getReg .x2 = s.getReg .x2 ∧
    ∀ a, t.getMem a = if a = 704 then (s.getMem 1280 <<< 24) ||| 12 else s.getMem a
  layers : ∀ s : MachineState, s.pc = entry + 208 → ∃ t, Steps image s 1 1 t ∧ t.pc = entry + 212 ∧
    t.getReg .x8 = 0 ∧ Same s t
  layer : ∀ s : MachineState, s.pc = entry + 212 → ∃ t, Steps image s 2 2 t ∧ t.pc = vlayer.entry ∧
    t.getReg .x10 = s.getReg .x8 ∧ t.getReg .x1 = entry + 220 ∧ t.getReg .x8 = s.getReg .x8 ∧ Same s t
  verdict : Bne image (entry + 220) .x10 .x0 (entry + 268) (entry + 224)
  nextL : ∀ s : MachineState, s.pc = entry + 224 → ∃ t, Steps image s 2 2 t ∧ t.pc = entry + 232 ∧
    t.getReg .x8 = s.getReg .x8 + 1 ∧ t.getReg .x6 = 4 ∧ Same s t
  layerBack : Bne image (entry + 232) .x8 .x6 (entry + 212) (entry + 236)
  low : ∀ s : MachineState, s.pc = entry + 236 → ∃ t, Steps image s 2 2 t ∧ t.pc = entry + 244 ∧
    t.getReg .x6 = s.getMem 200 ∧ t.getReg .x7 = s.getMem 64 ∧ Same s t
  lowNe : Bne image (entry + 244) .x6 .x7 (entry + 268) (entry + 248)
  high : ∀ s : MachineState, s.pc = entry + 248 → ∃ t, Steps image s 2 2 t ∧ t.pc = entry + 256 ∧
    t.getReg .x6 = s.getMem 208 ∧ t.getReg .x7 = s.getMem 72
  highNe : Bne image (entry + 256) .x6 .x7 (entry + 268) (entry + 260)
  accept : ∀ s : MachineState, s.pc = entry + 260 → ∃ t, Steps image s 3 3 t ∧ t.pc = entry + 276 ∧
    t.getReg .x5 = 1 ∧ t.getReg .x10 = 0
  reject : ∀ s : MachineState, s.pc = entry + 268 → ∃ t, Steps image s 2 2 t ∧ t.pc = entry + 276 ∧
    t.getReg .x5 = 1 ∧ t.getReg .x10 = 1
  halt : ∀ s : MachineState, s.pc = entry + 276 → fetch image s = some (.base .ECALL)

end ShrincsGolfCandidate.BigRung.M.Ver.Start
