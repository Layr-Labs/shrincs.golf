/-
M.Ver.VLAYERBlocks (VERIFY-M). The path equations of VLAYER (CONTRACTS.md 5, level ra; 77 instructions,
link ra), instantiated in `M/Ver/Blocks/VLAYER.lean` (generated). Offsets from the entry:

    +0   entry := sp + 512 + 24 a0; q := IDX >> E_O; s4 := i<<8 | q<<24; DB[0] := s4|5; GETBITS(TAIL, E_CTRPOS, 23)
    +68  DB[8] := ctr; DB[16..31] := NB[8..23]; HN(DB, 64)          +100 DECODE(entry)
    +108 bnez a0, ret
    +112 CB[0] := s4|2; PB[0] := s4|3; PB bitmap := 0; a4, a5 := E_SLOT, E_BIT; a6 := 0
    +152 loop: LOADV   +156 lbu a3, XD(a6)   +160 CB[8] := CW(a6, w-1-a3); STEPS
    +188 PB slot a6 := CB[16..31]; bitmap |= CB[32] << a6; a4 += 16; a5 += 1; a6 += 1   +252 bne a6, l, loop
    +256 HN(PB, E_OPKLEN)   +268 CLIMB(s4 & 0x7ff | 4, q, E_H, 16, 24, a4)   +300 a0 := 0   +304 ret
-/
import ShrincsGolfCandidate.BigRung.M.Ver.CLIMB
import ShrincsGolfCandidate.BigRung.M.Lib.GETBITS
import ShrincsGolfCandidate.BigRung.M.Lib.LOADV
import ShrincsGolfCandidate.BigRung.M.Lib.STEPS
import ShrincsGolfCandidate.BigRung.M.Dig.DECODE

namespace ShrincsGolfCandidate.BigRung.M.Ver.VLAYER

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Rv (RegsPreserved)

/-- The layer entry address `sp + 512 + 24 a0`. -/
def ent (s : MachineState) : Word := BinOp.eval .add (BinOp.eval .add (s.getReg .x2) 512) (BinOp.eval .mul (s.getReg .x10) 24)
/-- `q = IDX >> E_O` (`E_O` the halfword at `entry + 10`). -/
def qW (s : MachineState) : Word := BinOp.eval .srl (s.getMem 1280) (BigRung.Rv.hw (s.getMem (ent s + 8)) 1)
/-- `s4 = i << 8 | q << 24`. -/
def s4W (s : MachineState) : Word := BinOp.eval .or (BinOp.eval .sll (s.getReg .x10) 8) (BinOp.eval .sll (qW s) 24)

def OblA (s : MachineState) : Prop :=
  ent s + 16 ≠ 320 ∧ accessValid (ent s + 18) 2 = true ∧ (ent s).toNat % 8 = 0 ∧ accessValid (ent s + 10) 2 = true

/-- The bitmap address `(E_L << 4) + 840`, from the entry in s2. -/
def bmA (s : MachineState) : Word := BinOp.eval .sll (BigRung.Rv.hw (s.getMem (s.getReg .x18)) 2) 4 + 840

def OblD (s : MachineState) : Prop :=
  s.getReg .x18 + 8 ≠ 128 ∧ s.getReg .x18 + 8 ≠ 832 ∧ s.getReg .x18 + 8 ≠ bmA s ∧
  accessValid (s.getReg .x18 + 14) 2 = true ∧
  s.getReg .x18 + 8 ≠ 128 ∧ s.getReg .x18 + 8 ≠ 832 ∧ s.getReg .x18 + 8 ≠ bmA s ∧
  accessValid (s.getReg .x18 + 12) 2 = true ∧ accessValid (bmA s) 8 = true ∧
  s.getReg .x18 + 0 ≠ 128 ∧ s.getReg .x18 + 0 ≠ 832 ∧ (s.getReg .x18).toNat % 8 = 0 ∧
  accessValid (s.getReg .x18 + 4) 2 = true

/-- The slot address of chain `a6` in PB: `(a6 << 4) + 840`. -/
def slA (s : MachineState) : Word := BinOp.eval .sll (s.getReg .x16) 4 + 840
/-- Its second doubleword `(a6 << 4) + 848`. -/
def slB (s : MachineState) : Word := BinOp.eval .sll (s.getReg .x16) 4 + 848

def OblH (s : MachineState) : Prop :=
  s.getReg .x18 + 0 ≠ slA s ∧ s.getReg .x18 + 0 ≠ slB s ∧ s.getReg .x18 + 0 ≠ bmA s ∧
  bmA s ≠ slA s ∧ bmA s ≠ slB s ∧ accessValid (bmA s) 8 = true ∧
  s.getReg .x18 + 0 ≠ slA s ∧ s.getReg .x18 + 0 ≠ slB s ∧ (s.getReg .x18).toNat % 8 = 0 ∧
  accessValid (s.getReg .x18 + 4) 2 = true ∧
  (160 : Word) ≠ slA s ∧ (160 : Word) ≠ slB s ∧ accessValid (slB s) 8 = true ∧
  accessValid (slA s) 8 = true

structure Blocks (image : Image) where
  entry : Word
  getbits : Lib.GETBITS.Blocks image
  hn : Lib.HN.Blocks image
  decode : Dig.DECODE.Blocks image
  loadv : Lib.LOADV.Blocks image
  steps : Lib.STEPS.Blocks image
  climb : CLIMB.Blocks image
  start : ∀ s : MachineState, s.pc = entry → OblA s → ∃ t, Steps image s 17 20 t ∧ t.pc = getbits.entry ∧
    t.getReg .x10 = 5328 ∧ t.getReg .x11 = BigRung.Rv.hw (s.getMem (ent s + 16)) 1 ∧ t.getReg .x12 = 23 ∧
    t.getReg .x18 = ent s ∧ t.getReg .x19 = qW s ∧ t.getReg .x20 = s4W s ∧ t.getReg .x31 = entry + 68 ∧
    RegsPreserved s t [.x6, .x7, .x10, .x11, .x12, .x18, .x19, .x20, .x31] ∧
    ∀ a, t.getMem a = if a = 320 then BinOp.eval .or (s4W s) 5 else s.getMem a
  dig : ∀ s : MachineState, s.pc = entry + 68 → ∃ t, Steps image s 8 8 t ∧ t.pc = hn.entry ∧
    t.getReg .x10 = 320 ∧ t.getReg .x11 = 64 ∧ t.getReg .x31 = entry + 100 ∧
    RegsPreserved s t [.x6, .x10, .x11, .x31] ∧
    ∀ a, t.getMem a = if a = 344 then s.getMem 208 else if a = 336 then s.getMem 200 else
      if a = 328 then s.getReg .x10 else s.getMem a
  dec : ∀ s : MachineState, s.pc = entry + 100 → ∃ t, Steps image s 2 2 t ∧ t.pc = decode.entry ∧
    t.getReg .x10 = s.getReg .x18 ∧ t.getReg .x31 = entry + 108 ∧ RegsPreserved s t [.x10, .x31] ∧
    ∀ a, t.getMem a = s.getMem a
  setup : ∀ s : MachineState, s.pc = entry + 112 → OblD s → ∃ t, Steps image s 10 10 t ∧ t.pc = entry + 152 ∧
    t.getReg .x14 = BigRung.Rv.hw (s.getMem (s.getReg .x18 + 8)) 2 ∧ t.getReg .x15 = BigRung.Rv.hw (s.getMem (s.getReg .x18 + 8)) 3 ∧
    t.getReg .x16 = 0 ∧ RegsPreserved s t [.x6, .x14, .x15, .x16] ∧
    ∀ a, t.getMem a = if a = bmA s then 0 else if a = 832 then BinOp.eval .or (s.getReg .x20) 3 else
      if a = 128 then BinOp.eval .or (s.getReg .x20) 2 else s.getMem a
  callLoadv : ∀ s : MachineState, s.pc = entry + 152 → ∃ t, Steps image s 1 1 t ∧ t.pc = loadv.entry ∧
    t.getReg .x31 = entry + 156 ∧ RegsPreserved s t [.x31] ∧ ∀ a, t.getMem a = s.getMem a
  digit : ∀ s : MachineState, s.pc = entry + 156 → fetch image s = some (.base (.LBU .x13 .x16 0x548))
  callSteps : ∀ s : MachineState, s.pc = entry + 160 →
    (s.getReg .x18).toNat % 8 = 0 ∧ accessValid (s.getReg .x18 + 6) 2 = true →
    ∃ t, Steps image s 7 7 t ∧ t.pc = steps.entry ∧ t.getReg .x30 = entry + 188 ∧
    RegsPreserved s t [.x6, .x30] ∧
    ∀ a, t.getMem a = if a = 136 then BinOp.eval .or (BinOp.eval .sll (BinOp.eval .sub
      (BinOp.eval .add (BigRung.Rv.hw (s.getMem (s.getReg .x18)) 3) 18446744073709551615) (s.getReg .x13)) 8) (s.getReg .x16)
      else s.getMem a
  store : ∀ s : MachineState, s.pc = entry + 188 → OblH s → ∃ t, Steps image s 16 16 t ∧ t.pc = entry + 252 ∧
    t.getReg .x6 = BigRung.Rv.hw (s.getMem (s.getReg .x18)) 2 ∧ t.getReg .x15 = s.getReg .x15 + 1 ∧
    t.getReg .x16 = s.getReg .x16 + 1 ∧ t.getReg .x14 = s.getReg .x14 + 16 ∧
    RegsPreserved s t [.x6, .x7, .x14, .x15, .x16, .x28, .x29] ∧
    ∀ a, t.getMem a = if a = bmA s then BinOp.eval .or (s.getMem (bmA s))
        (BinOp.eval .sll (s.getMem 160) (s.getReg .x16))
      else if a = slB s then s.getMem 152 else if a = slA s then s.getMem 144 else s.getMem a
  next : ∀ s : MachineState, s.pc = entry + 252 → fetch image s = some (.base (.BNE .x16 .x6 0x1f9c))
  opk : ∀ s : MachineState, s.pc = entry + 256 →
    (s.getReg .x18).toNat % 8 = 0 ∧ accessValid (s.getReg .x18 + 16) 2 = true →
    ∃ t, Steps image s 3 3 t ∧ t.pc = hn.entry ∧ t.getReg .x10 = 832 ∧
    t.getReg .x11 = BigRung.Rv.hw (s.getMem (s.getReg .x18 + 16)) 0 ∧ t.getReg .x31 = entry + 268 ∧
    RegsPreserved s t [.x10, .x11, .x31] ∧ ∀ a, t.getMem a = s.getMem a
  path : ∀ s : MachineState, s.pc = entry + 268 →
    (s.getReg .x18).toNat % 8 = 0 ∧ accessValid (s.getReg .x18 + 2) 2 = true →
    ∃ t, Steps image s 8 8 t ∧ t.pc = climb.entry ∧
    t.getReg .x10 = BinOp.eval .or (BinOp.eval .and (s.getReg .x20) 2047) 4 ∧ t.getReg .x11 = s.getReg .x19 ∧
    t.getReg .x12 = BigRung.Rv.hw (s.getMem (s.getReg .x18)) 1 ∧ t.getReg .x13 = 16 ∧ t.getReg .x14 = 24 ∧
    t.getReg .x15 = s.getReg .x14 ∧ t.getReg .x3 = entry + 300 ∧
    RegsPreserved s t [.x3, .x10, .x11, .x12, .x13, .x14, .x15] ∧ ∀ a, t.getMem a = s.getMem a
  ok : ∀ s : MachineState, s.pc = entry + 300 → ∃ t, Steps image s 1 1 t ∧ t.pc = entry + 304 ∧
    t.getReg .x10 = 0 ∧ RegsPreserved s t [.x10] ∧ ∀ a, t.getMem a = s.getMem a
  ret : ∀ s : MachineState, s.pc = entry + 304 → fetch image s = some (.base (.JALR .x0 .x1 0))
  pcRej : entry + 108 + 196 = entry + 304
  pcAcc : entry + 108 + 4 = entry + 112
  pcLoop : entry + 252 + 18446744073709551516 = entry + 152
  pcExit : entry + 252 + 4 = entry + 256
  pcDigit : entry + 156 + 4 = entry + 160
  even68 : (entry + 68).toNat % 2 = 0
  even100 : (entry + 100).toNat % 2 = 0
  even108 : (entry + 108).toNat % 2 = 0
  even156 : (entry + 156).toNat % 2 = 0
  even188 : (entry + 188).toNat % 2 = 0
  even268 : (entry + 268).toNat % 2 = 0
  even300 : (entry + 300).toNat % 2 = 0

/-- The single-trial A39 branch, used solely by the legacy abstract contract. -/
def LegacyGuard {image : Image} (B : Blocks image) : Prop :=
  ∀ s : MachineState, s.pc = B.entry + 108 → fetch image s = some (.base (.BNE .x10 .x0 0xc4))

end ShrincsGolfCandidate.BigRung.M.Ver.VLAYER
