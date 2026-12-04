import ShrincsGolfCandidate.BigRung.M.Tree.SChildSplit
import ShrincsGolfCandidate.BigRung.M.Tree.SChildExit
import ShrincsGolfCandidate.BigRung.M.Lib.SEED
import ShrincsGolfCandidate.BigRung.M.Lib.Bytes

namespace ShrincsGolfCandidate.BigRung.M.Tree.SCHILD

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.M.Lib
open ShrincsGolfCandidate.BigRung.Rv (RegsPreserved)

abbrev Same (s t : MachineState) := ∀ a, t.getMem a = s.getMem a
def tagBase (s : MachineState) : Word := (s.getMem 1280 <<< 24) ||| (s.getReg .x10 <<< 8)
def indexWord (s : MachineState) (group : Bool) : Word :=
  if group then s.getReg .x25 <<< 2 else (s.getReg .x25 <<< 2) + s.getReg .x26
def dstLow (base n : ℕ) := word (base + 8 + 16*n)
def dstHigh (base n : ℕ) := word (base + 16 + 16*n)
def bmp (base cap : ℕ) := word (base + 8 + 16*cap)
def emit (s : MachineState) (base cap n : ℕ) (a : Word) : Word :=
  if a = bmp base cap then s.getMem (bmp base cap) ||| (s.getMem 160 <<< (n % 64))
  else if a = dstHigh base n then s.getMem 152 else if a = dstLow base n then s.getMem 144 else s.getMem a

structure DigitBlocks (image : Image) (group : Bool) where
  entry : Word
  test : ∀ s : MachineState, s.pc = entry → Steps image s 1 1 (s.setPC (if s.getReg .x16 = 0 then
    entry + (if group then 12 else 16) else entry + 4))
  addr : ∀ s : MachineState, s.pc = entry + 4 → ∃ t,
    Steps image s (if group then 1 else 2) (if group then 1 else 2) t ∧ t.pc = entry + (if group then 8 else 12) ∧
    t.getReg .x6 = indexWord s group ∧ RegsPreserved s t [.x6] ∧ Same s t
  load : ∀ s : MachineState, s.pc = entry + (if group then 8 else 12) → fetch image s =
    some (.base (.LBU .x17 .x6 (if group then 1395 else 1392)))

structure Blocks (image : Image) extends ExitBlocks image where
  seed : SEED.Blocks image
  hc : HC.Blocks image
  csplit : SplitBlocks image 31
  gsplit : SplitBlocks image 15
  cdist : DigitBlocks image false
  gdist : DigitBlocks image true
  csplit_pc : csplit.entry = entry + 92
  gsplit_pc : gsplit.entry = entry + 240
  cdist_pc : cdist.entry = entry + 76
  gdist_pc : gdist.entry = entry + 228
  evenSeed : (entry + 64).toNat % 2 = 0
  evenHC : (entry + 200).toNat % 2 = 0
  init : ∀ s : MachineState, s.pc = entry → ∃ t, Steps image s 9 9 t ∧ t.pc = entry + 36 ∧
    t.getReg .x27 = s.getReg .x11 ∧ t.getReg .x24 = tagBase s ∧ t.getReg .x25 = 0 ∧
    RegsPreserved s t [.x6,.x7,.x24,.x25,.x27] ∧ ∀ a, t.getMem a = if a = 696 then 0 else
      if a = 576 then tagBase s ||| 10 else s.getMem a
  rev1 : ∀ s : MachineState, s.pc = entry + 36 → fetch image s = some (.base (.LBU .x6 .x25 1384))
  groupInit : ∀ s : MachineState, s.pc = entry + 40 → ∃ t, Steps image s 3 3 t ∧ t.pc = entry + 52 ∧
    t.getReg .x16 = s.getReg .x6 &&& s.getReg .x27 ∧ t.getReg .x26 = 0 ∧
    RegsPreserved s t [.x16,.x26] ∧ ∀ a, t.getMem a = if a = 568 then 0 else s.getMem a
  callSeed : ∀ s : MachineState, s.pc = entry + 52 → ∃ t, Steps image s 3 3 t ∧ t.pc = seed.entry ∧
    t.getReg .x10 = s.getReg .x24 ||| 6 ∧ t.getReg .x11 = s.getReg .x26 ∧ t.getReg .x30 = entry + 64 ∧
    RegsPreserved s t [.x10,.x11,.x30] ∧ Same s t
  afterSeed : ∀ s : MachineState, s.pc = entry + 64 → ∃ t, Steps image s 3 3 t ∧ t.pc = entry + 76 ∧
    t.getReg .x17 = 0 ∧ RegsPreserved s t [.x6,.x17] ∧ ∀ a, t.getMem a =
      if a = 128 then s.getReg .x24 ||| 7 else s.getMem a
  saveC : ∀ s : MachineState, s.pc = entry + 128 → ∀ n < 3, s.getReg .x26 = word n →
    ∃ t, Steps image s 12 12 t ∧ t.pc = entry + 176 ∧ t.getReg .x26 = word (n+1) ∧ t.getReg .x6 = 3 ∧
      RegsPreserved s t [.x6,.x7,.x26,.x28] ∧ ∀ a, t.getMem a = emit s 512 3 n a
  backC : ∀ s : MachineState, s.pc = entry + 176 → Steps image s 1 1
    (s.setPC (if s.getReg .x26 = s.getReg .x6 then entry + 180 else entry + 52))
  fgrp : ∀ s : MachineState, s.pc = entry + 180 → ∃ t, Steps image s 5 5 t ∧ t.pc = hc.entry ∧
    t.getReg .x10 = 512 ∧ t.getReg .x11 = 64 ∧ t.getReg .x31 = entry + 200 ∧
    RegsPreserved s t [.x6,.x10,.x11,.x31] ∧ ∀ a, t.getMem a = if a = 512 then s.getReg .x24 ||| 8 else s.getMem a
  afterHC : ∀ s : MachineState, s.pc = entry + 200 → ∃ t, Steps image s 3 3 t ∧ t.pc = entry + 212 ∧
    RegsPreserved s t [.x6] ∧ ∀ a, t.getMem a = if a = 136 then 0 else if a = 128 then s.getReg .x24 ||| 9 else s.getMem a
  rev2 : ∀ s : MachineState, s.pc = entry + 212 → fetch image s = some (.base (.LBU .x6 .x25 1384))
  hidden : ∀ s : MachineState, s.pc = entry + 216 → ∃ t, Steps image s 3 3 t ∧ t.pc = entry + 228 ∧
    t.getReg .x16 = (s.getReg .x6 ^^^ 1) &&& s.getReg .x27 ∧ t.getReg .x17 = 0 ∧
    RegsPreserved s t [.x6,.x16,.x17] ∧ Same s t
  saveG : ∀ s : MachineState, s.pc = entry + 276 → ∀ n < 7, s.getReg .x25 = word n →
    ∃ t, Steps image s 15 15 t ∧ t.pc = entry + 336 ∧ t.getReg .x25 = word (n+1) ∧ t.getReg .x6 = 7 ∧
      t.getReg .x24 = s.getReg .x24 + 1048576 ∧ RegsPreserved s t [.x6,.x7,.x24,.x25,.x28] ∧
      ∀ a, t.getMem a = emit s 576 7 n a
  backG : ∀ s : MachineState, s.pc = entry + 336 → Steps image s 1 1
    (s.setPC (if s.getReg .x25 = s.getReg .x6 then entry + 340 else entry + 36))

end ShrincsGolfCandidate.BigRung.M.Tree.SCHILD
