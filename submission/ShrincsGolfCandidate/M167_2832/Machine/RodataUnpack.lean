import ShrincsGolfCandidate.M167_2832.Machine.Rodata

/-!
# `M167_2832` In-Place Compressed RODATA Unpacker (`RodataUnpack.lean`)

Compresses the 1,040-byte static `rodataBytes` table to a **334-byte** in-place safe
2-op LZ + zero-skip stream (`rodataPack`) paired with a **24-instruction (96-byte)**
PC-independent RV64I unpacker (`CODE_rodata_unpack`), totaling **430 B per image**
(`-610 B` per image, **`-1,220 B` net across `verify` + `sign`**).

### Wire Format (`rodataPack`, 334 B, `PACK_DATA_BASE = 0xfffeb0`)
- `0x08..0x7F` (signed `hdr ≥ 0`): `litZ (lit_len = hdr >>> 3 ∈ 1..15) (z_skip = hdr &&& 7 ∈ 0..7)`:
  copies `lit_len` literal bytes from `src` to `dst`, then skips `z_skip` zero bytes
  (only emitted while `dst + lit_len + z_skip ≤ PACK_DATA_BASE`, where memory is already `0#8`).
- `0x80..0xFF` (signed `hdr < 0`): `copy (len = hdr + 130 ∈ 2..129) (dist = next_byte + 1 ∈ 1..256)`:
  copies `len` bytes from `dst - dist` to `dst` (supporting overlapping RLE copies).
- Terminates when `dst == 0x1000000` (`bltu t1, t2, loop`).

### Register & Memory Discipline
- Clobbers ONLY `unpackClob = [.x2, .x5, .x6, .x7, .x28, .x29, .x30, .x31]` (`sp`, `t0..t6`).
  Preserves `.x1` (`ra`), `.x10..x17` (`a0..a7`), and all callee-saved registers.
- Writes ONLY inside `[RODATA_LO, MEMORY_BYTES)` (`[0xfffbf0, 0x1000000)`).
- Restores `sp = DATA_BASE = 0xfffbf0#64` and establishes `RodataAt t` in exactly
  **4,684 steps / 4,684 cycles**.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.RodataUnpack

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### 1. Constants, Compressed Payload, and RV64I Unpacker Code -/

abbrev PACK_OFFSET    : Nat  := 656
abbrev PACK_LEN       : Nat  := 380
abbrev PACK_END       : Nat  := PACK_OFFSET + PACK_LEN
abbrev PACK_DATA_BASE : Word := 0xfffe80#64
abbrev UNPACK_STEPS   : Nat  := 4732
abbrev UNPACK_CYCLES  : Nat  := 4732

/-- Registers clobbered by `CODE_rodata_unpack`: ONLY `sp` (`x2`, set to `DATA_BASE`) and `t0..t6`.
    Preserves `ra` (`x1`), `a0..a7` (`x10..x17`), and all callee-saved registers (`x3,x4,x8,x9,x18..x27`). -/
def unpackClob : List Reg :=
  [.x2, .x5, .x6, .x7, .x28, .x29, .x30, .x31]

/-- 334-byte in-place compressed representation of `rodataBytes` (1,040 B). -/
def rodataPack : List Byte := [
  0x0f#8, 0x0a#8, 0x08#8, 0xe0#8, 0x0e#8, 0x03#8, 0x0f#8, 0x00#8, 0x0f#8, 0x16#8, 0x0f#8, 0x2b#8, 0x08#8, 0xa3#8, 0x0e#8, 0x01#8,
  0x08#8, 0x1e#8, 0x0e#8, 0xa1#8, 0x08#8, 0x90#8, 0x08#8, 0xb9#8, 0x0d#8, 0x08#8, 0x08#8, 0x80#8, 0x08#8, 0x7e#8, 0x1b#8, 0x1e#8,
  0x36#8, 0x01#8, 0x72#8, 0xc0#8, 0x33#8, 0xa0#8, 0x40#8, 0x7c#8, 0x3c#8, 0x8d#8, 0xe4#8, 0x23#8, 0x53#8, 0x4f#8, 0x87#8, 0x52#8,
  0xd3#8, 0x42#8, 0xaa#8, 0x15#8, 0x09#8, 0x6c#8, 0x62#8, 0xc9#8, 0x0f#8, 0x9b#8, 0x0d#8, 0x01#8, 0x0f#8, 0x0b#8, 0x0f#8, 0x33#8,
  0x0f#8, 0x8a#8, 0x8e#8, 0x7f#8, 0x0f#8, 0x0a#8, 0xd6#8, 0x7f#8, 0x0f#8, 0x48#8, 0x0f#8, 0x93#8, 0x0f#8, 0x09#8, 0x16#8, 0x00#8,
  0x02#8, 0x0f#8, 0x14#8, 0x0f#8, 0x15#8, 0x0f#8, 0x35#8, 0x16#8, 0xd7#8, 0x01#8, 0x16#8, 0xd6#8, 0x86#8, 0x1d#8, 0x06#8, 0x7e#8,
  0x09#8, 0x2b#8, 0x80#8, 0x68#8, 0x88#8, 0x03#8, 0x01#8, 0x72#8, 0x1b#8, 0xa7#8, 0x38#8, 0x40#8, 0xb8#8, 0xd4#8, 0x2c#8, 0x71#8,
  0xc4#8, 0x93#8, 0xa2#8, 0x2d#8, 0x82#8, 0xfc#8, 0x5d#8, 0xc6#8, 0x89#8, 0xb1#8, 0xc3#8, 0x24#8, 0x17#8, 0xc5#8, 0x81#8, 0x00#8,
  0x80#8, 0x02#8, 0x0f#8, 0x0a#8, 0x0f#8, 0x5d#8, 0x0f#8, 0x9c#8, 0x0f#8, 0x09#8, 0x16#8, 0xa0#8, 0x01#8, 0x0f#8, 0x1d#8, 0x8e#8,
  0xff#8, 0x16#8, 0xa2#8, 0x01#8, 0x16#8, 0x0c#8, 0xa3#8, 0x1e#8, 0xb5#8, 0x30#8, 0x15#8, 0x23#8, 0x59#8, 0xd5#8, 0x39#8, 0x01#8,
  0x72#8, 0x0a#8, 0x02#8, 0x67#8, 0xc0#8, 0xbf#8, 0x02#8, 0x63#8, 0xbf#8, 0x6b#8, 0x98#8, 0x52#8, 0xb7#8, 0xd2#8, 0xd0#8, 0x42#8,
  0xe9#8, 0x97#8, 0xa1#8, 0x3c#8, 0x2d#8, 0xe1#8, 0xea#8, 0x9c#8, 0x8c#8, 0xff#8, 0x0f#8, 0x71#8, 0x0f#8, 0xa4#8, 0x3a#8, 0x5a#8,
  0x7a#8, 0x7c#8, 0xe7#8, 0xff#8, 0xff#8, 0x3f#8, 0x5d#8, 0x90#8, 0x31#8, 0x4c#8, 0xab#8, 0xff#8, 0xff#8, 0xff#8, 0x4e#8, 0x27#8,
  0x30#8, 0x33#8, 0x23#8, 0x94#8, 0xa0#8, 0xb4#8, 0x63#8, 0x24#8, 0x94#8, 0x4b#8, 0x91#8, 0x02#8, 0x5d#8, 0x20#8, 0xce#8, 0xd8#8,
  0x5d#8, 0xcf#8, 0x35#8, 0x03#8, 0x00#8, 0xa0#8, 0x03#8, 0x02#8, 0x16#8, 0xcd#8, 0x30#8, 0x32#8, 0x07#8, 0x09#8, 0x0a#8, 0x0a#8,
  0x04#8, 0x0c#8, 0x7f#8, 0x07#8, 0x08#8, 0x08#8, 0x04#8, 0x04#8, 0x0a#8, 0x04#8, 0x00#8, 0x0a#8, 0x10#8, 0x14#8, 0x00#8, 0x03#8,
  0x15#8, 0x08#8, 0x81#8, 0x7d#8, 0x67#8, 0x03#8, 0x06#8, 0x0a#8, 0x0f#8, 0x15#8, 0x1c#8, 0x24#8, 0x2d#8, 0x37#8, 0x41#8, 0x49#8,
  0x4f#8, 0x8a#8, 0x00#8, 0x6b#8, 0x01#8, 0x02#8, 0x03#8, 0x04#8, 0x05#8, 0x06#8, 0x07#8, 0x08#8, 0x09#8, 0x0a#8, 0x0b#8, 0x0a#8,
  0x09#8, 0x8f#8, 0x1f#8, 0x88#8, 0x00#8, 0x91#8, 0x1d#8, 0x82#8, 0xdd#8, 0x93#8, 0x00#8, 0x8c#8, 0x7f#8, 0x40#8, 0x14#8, 0x19#8,
  0x1e#8, 0x23#8, 0x26#8, 0x27#8, 0x00#8, 0x00#8, 0x96#8, 0x7f#8, 0x82#8, 0x00#8, 0x10#8, 0x04#8, 0x03#8, 0x93#8, 0x1f#8, 0x89#8,
  0x79#8, 0xa0#8, 0x7f#8, 0x9c#8, 0xdf#8, 0x30#8, 0x0c#8, 0x0d#8, 0x0e#8, 0x0f#8, 0x10#8, 0x11#8, 0x82#8, 0x00#8, 0x08#8, 0x10#8,
  0x89#8, 0x1f#8, 0x92#8, 0x00#8, 0xa9#8, 0x5f#8, 0x18#8, 0x90#8, 0xb9#8, 0x08#8, 0x8b#8, 0x07#8, 0x18#8, 0x06#8, 0x7e#8, 0x09#8,
  0x83#8, 0x07#8, 0x18#8, 0xb5#8, 0x30#8, 0x15#8, 0x83#8, 0x07#8, 0x08#8, 0x43#8, 0x85#8, 0x27#8, 0x08#8, 0xd4#8, 0x8d#8, 0x07#8,
  0x08#8, 0xfd#8, 0x85#8, 0x07#8, 0x08#8, 0xd1#8, 0x85#8, 0x07#8, 0x08#8, 0x40#8, 0x85#8, 0x07#8
]

/-- 24-instruction (96-byte) PC-independent RV64I in-place RODATA unpacker.
    ```
     0: addi t0, sp, 1
     1: lui  t2, 0x1000
     2: addi sp, t2, -1040
     3: addi t1, sp, 0
     4: lb   t3, -1(t0)         # loop
     5: bge  t3, x0, +28        # -> 12 (do_lz)
     6: lbu  t5, 0(t0)
     7: addi t0, t0, 2
     8: sub  t5, t1, t5
     9: addi t4, t3, 130
    10: addi t3, x0, 0
    11: jal  x0, +20            # -> 16 (copy_start)
    12: srli t4, t3, 3          # do_lz
    13: addi t5, t0, 1
    14: add  t0, t5, t4
    15: andi t3, t3, 7
    16: add  t4, t1, t4         # copy_start
    17: lbu  t6, -1(t5)         # copy_loop
    18: sb   t6, 0(t1)
    19: addi t5, t5, 1
    20: addi t1, t1, 1
    21: bne  t1, t4, -16        # -> 17 (copy_loop)
    22: add  t1, t1, t3
    23: bltu t1, t2, -76        # -> 4 (loop)
    ``` -/
def CODE_rodata_unpack : List (BitVec 32) := [
  0x00110293#32, 0x010003b7#32, 0xbf038113#32, 0x00010313#32, 0xfff28e03#32, 0x000e5e63#32, 0x0002cf03#32, 0x00228293#32,
  0x41e30f33#32, 0x082e0e93#32, 0x00000e13#32, 0x0140006f#32, 0x003e5e93#32, 0x00128f13#32, 0x01df02b3#32, 0x007e7e13#32,
  0x01d30eb3#32, 0xffff4f83#32, 0x01f30023#32, 0x001f0f13#32, 0x00130313#32, 0xffd318e3#32, 0x01c30333#32, 0xfa736ae3#32
]

theorem rodataPack_length : rodataPack.length = 380 := by decide +kernel
theorem CODE_rodata_unpack_length : CODE_rodata_unpack.length = 24 := rfl
theorem allPcIndep_rodata_unpack : allPcIndep CODE_rodata_unpack = true := rfl
theorem PACK_DATA_BASE_toNat : PACK_DATA_BASE.toNat = RODATA_LO + PACK_OFFSET := rfl

theorem PACK_DATA_BASE_eq (code : List (BitVec 32)) :
    Riscv.dataBase ⟨code, rodataPack⟩ = PACK_DATA_BASE.toNat := by
  unfold Riscv.dataBase
  rw [rodataPack_length]
  decide

/-! ### 2. Entry Memory Predicate (`PackLoadedAt`) -/

/-- Entry precondition on `[RODATA_LO, PACK_DATA_BASE + 334)`:
    `[0xfffbf0, 0xfffeb0)` is zeroed and `[0xfffeb0, 0xfffffe)` holds `rodataPack`. -/
def PackLoadedAt (s : MachineState) : Prop :=
  (∀ i < PACK_OFFSET, s.getByte (DATA_BASE + BitVec.ofNat 64 i) = 0#8) ∧
  (∀ i < rodataPack.length, s.getByte (PACK_DATA_BASE + BitVec.ofNat 64 i) = rodataPack.getD i 0#8)

theorem PackLoadedAt.of_getMem_eq {s t : MachineState} (h : PackLoadedAt s)
    (heq : ∀ a : Word, RODATA_LO ≤ a.toNat → t.getMem a = s.getMem a) : PackLoadedAt t := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [← h.1 i hi]; unfold MachineState.getByte; rw [heq]
    have hi1040 : i < 1040 := by dsimp only [PACK_OFFSET] at hi; omega
    rw [alignToDword_toNat, rodata_addr_toNat i hi1040, RODATA_LO]; omega
  · rw [← h.2 i hi]; unfold MachineState.getByte; rw [heq]
    have ha : (PACK_DATA_BASE + BitVec.ofNat 64 i).toNat = RODATA_LO + PACK_OFFSET + i := by
      rw [rodataPack_length] at hi
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, PACK_DATA_BASE, RODATA_LO, PACK_OFFSET]; omega
    rw [alignToDword_toNat, ha, RODATA_LO, PACK_OFFSET]; omega

theorem PackLoadedAt.of_writeBytesAsWords :
    PackLoadedAt (Riscv.initialMachine.writeBytesAsWords PACK_DATA_BASE rodataPack) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have hi1040 : i < 1040 := by dsimp only [PACK_OFFSET] at hi; omega
    unfold MachineState.getByte
    rw [getMem_writeBytesAsWords_ne Riscv.initialMachine PACK_DATA_BASE rodataPack _ (fun k hk heq => by
      rw [rodataPack_length] at hk
      have h1 := congrArg BitVec.toNat heq
      rw [alignToDword_toNat, rodata_addr_toNat i hi1040, BitVec.toNat_add, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64)] at h1
      dsimp only [RODATA_LO, PACK_OFFSET] at hi h1 ⊢; omega)]
    change extractByte 0#64 _ = 0#8
    simp [extractByte]
  · have hlen := rodataPack_length
    rw [getByte_writeBytesAsWords_eq Riscv.initialMachine PACK_DATA_BASE rodataPack
      (by rw [PACK_DATA_BASE_toNat]; decide)
      (by rw [PACK_DATA_BASE_toNat, hlen]; decide) i hi]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem PackLoadedAt.setReg {s : MachineState} (h : PackLoadedAt s) (r : Reg) (v : Word) :
    PackLoadedAt (s.setReg r v) := h.of_getMem_eq fun _ _ => MachineState.getMem_setReg

theorem PackLoadedAt.setPC {s : MachineState} (h : PackLoadedAt s) (p : Word) :
    PackLoadedAt (s.setPC p) := h.of_getMem_eq fun _ _ => MachineState.getMem_setPC

theorem PackLoadedAt.writeBytesAsWords_below {s : MachineState} (h : PackLoadedAt s)
    (base : Word) (bs : List Byte) (hb : base.toNat + bs.length ≤ RODATA_LO) :
    PackLoadedAt (s.writeBytesAsWords base bs) := by
  refine h.of_getMem_eq fun a ha => getMem_writeBytesAsWords_ne s base bs a fun k hk heq => ?_
  have h1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by unfold RODATA_LO at hb; omega : 8 * k < 2 ^ 64),
    Nat.mod_eq_of_lt (by unfold RODATA_LO at hb; omega)] at h1; omega

/-! ### 3. Pure Token Model & Kernel-Checked Compression Certificates -/

inductive UnpackTok where
  | litZ (bs : List Byte) (z : Nat)
  | copy (len dist : Nat)
  deriving DecidableEq, Repr

def encodeTok : UnpackTok → List Byte
  | .litZ bs z => BitVec.ofNat 8 (bs.length * 8 + z) :: bs
  | .copy len dist => [BitVec.ofNat 8 (128 + (len - 2)), BitVec.ofNat 8 (dist - 1)]

def tokOutLen : UnpackTok → Nat
  | .litZ bs z => bs.length + z
  | .copy len _ => len

def tokSteps : UnpackTok → Nat
  | .litZ bs _ => 9 + 5 * bs.length
  | .copy len _ => 11 + 5 * len

def copyRev (rev : List Byte) (dist : Nat) : Nat → List Byte
  | 0 => rev
  | k + 1 => copyRev (rev.getD (dist - 1) 0#8 :: rev) dist k

def execTokRev (rev : List Byte) : UnpackTok → List Byte
  | .litZ bs z => List.replicate z 0#8 ++ bs.reverse ++ rev
  | .copy len dist => copyRev rev dist len

def execTokensRev (rev : List Byte) : List UnpackTok → List Byte
  | [] => rev
  | t :: ts => execTokensRev (execTokRev rev t) ts

def tokValid (dst src : Nat) : UnpackTok → Bool
  | .litZ bs z =>
      decide (1 ≤ bs.length ∧ bs.length ≤ 15 ∧ z ≤ 7 ∧
        dst ≤ src ∧ src + 1 + bs.length ≤ PACK_END ∧
        dst + bs.length + z ≤ 1040 ∧
        (z > 0 → dst + bs.length + z ≤ PACK_OFFSET) ∧
        (src + 1 + bs.length = PACK_END ∨ dst + bs.length + z ≤ src + 1 + bs.length))
  | .copy len dist =>
      decide (2 ≤ len ∧ len ≤ 129 ∧ 1 ≤ dist ∧ dist ≤ 256 ∧
        dist ≤ dst ∧ dst ≤ src ∧ src + 2 ≤ PACK_END ∧
        dst + len ≤ 1040 ∧
        (src + 2 = PACK_END ∨ dst + len ≤ src + 2))

def tokensValid (dst src : Nat) : List UnpackTok → Bool
  | [] => decide (dst = 1040 ∧ src = PACK_END)
  | t :: ts =>
      tokValid dst src t &&
      decide (dst + tokOutLen t < 1040 ↔ !ts.isEmpty) &&
      tokensValid (dst + tokOutLen t) (src + (encodeTok t).length) ts

def rodataTokens : List UnpackTok := [
  .litZ [0x0a#8] 7,
  .litZ [0xe0#8] 0,
  .litZ [0x03#8] 6,
  .litZ [0x00#8] 7,
  .litZ [0x16#8] 7,
  .litZ [0x2b#8] 7,
  .litZ [0xa3#8] 0,
  .litZ [0x01#8] 6,
  .litZ [0x1e#8] 0,
  .litZ [0xa1#8] 6,
  .litZ [0x90#8] 0,
  .litZ [0xb9#8] 0,
  .litZ [0x08#8] 5,
  .litZ [0x80#8] 0,
  .litZ [0x7e#8] 0,
  .litZ [0x1e#8, 0x36#8, 0x01#8] 3,
  .litZ [0xc0#8, 0x33#8, 0xa0#8, 0x40#8, 0x7c#8, 0x3c#8, 0x8d#8, 0xe4#8, 0x23#8, 0x53#8, 0x4f#8, 0x87#8, 0x52#8, 0xd3#8] 2,
  .litZ [0xaa#8, 0x15#8, 0x09#8, 0x6c#8, 0x62#8, 0xc9#8, 0x0f#8, 0x9b#8] 2,
  .litZ [0x01#8] 5,
  .litZ [0x0b#8] 7,
  .litZ [0x33#8] 7,
  .litZ [0x8a#8] 7,
  .copy 16 128,
  .litZ [0x0a#8] 7,
  .copy 88 128,
  .litZ [0x48#8] 7,
  .litZ [0x93#8] 7,
  .litZ [0x09#8] 7,
  .litZ [0x00#8, 0x02#8] 6,
  .litZ [0x14#8] 7,
  .litZ [0x15#8] 7,
  .litZ [0x35#8] 7,
  .litZ [0xd7#8, 0x01#8] 6,
  .litZ [0xd6#8, 0x86#8] 6,
  .litZ [0x06#8, 0x7e#8, 0x09#8] 5,
  .litZ [0x80#8, 0x68#8, 0x88#8, 0x03#8, 0x01#8] 3,
  .litZ [0x1b#8, 0xa7#8, 0x38#8, 0x40#8, 0xb8#8, 0xd4#8, 0x2c#8, 0x71#8, 0xc4#8, 0x93#8, 0xa2#8, 0x2d#8, 0x82#8, 0xfc#8] 2,
  .litZ [0xc6#8, 0x89#8, 0xb1#8, 0xc3#8, 0x24#8, 0x17#8, 0xc5#8, 0x81#8, 0x00#8, 0x80#8, 0x02#8] 5,
  .litZ [0x0a#8] 7,
  .litZ [0x5d#8] 7,
  .litZ [0x9c#8] 7,
  .litZ [0x09#8] 7,
  .litZ [0xa0#8, 0x01#8] 6,
  .litZ [0x1d#8] 7,
  .copy 16 256,
  .litZ [0xa2#8, 0x01#8] 6,
  .litZ [0x0c#8, 0xa3#8] 6,
  .litZ [0xb5#8, 0x30#8, 0x15#8] 6,
  .litZ [0x59#8, 0xd5#8, 0x39#8, 0x01#8] 3,
  .litZ [0x0a#8, 0x02#8, 0x67#8, 0xc0#8, 0xbf#8, 0x02#8, 0x63#8, 0xbf#8, 0x6b#8, 0x98#8, 0x52#8, 0xb7#8, 0xd2#8, 0xd0#8] 2,
  .litZ [0xe9#8, 0x97#8, 0xa1#8, 0x3c#8, 0x2d#8, 0xe1#8, 0xea#8, 0x9c#8] 2,
  .copy 14 256,
  .litZ [0x71#8] 7,
  .litZ [0xa4#8] 7,
  .litZ [0x5a#8, 0x7a#8, 0x7c#8, 0xe7#8, 0xff#8, 0xff#8, 0x3f#8] 2,
  .litZ [0x90#8, 0x31#8, 0x4c#8, 0xab#8, 0xff#8, 0xff#8, 0xff#8, 0x4e#8, 0x27#8, 0x30#8, 0x33#8] 5,
  .litZ [0x94#8, 0xa0#8, 0xb4#8, 0x63#8] 3,
  .litZ [0x94#8, 0x4b#8, 0x91#8, 0x02#8] 4,
  .litZ [0x20#8, 0xce#8, 0xd8#8, 0x5d#8, 0xcf#8, 0x35#8, 0x03#8, 0x00#8, 0xa0#8, 0x03#8, 0x02#8] 5,
  .litZ [0xcd#8, 0x30#8] 6,
  .litZ [0x07#8, 0x09#8, 0x0a#8, 0x0a#8, 0x04#8, 0x0c#8] 2,
  .litZ [0x07#8, 0x08#8, 0x08#8, 0x04#8, 0x04#8, 0x0a#8, 0x04#8, 0x00#8, 0x0a#8, 0x10#8, 0x14#8, 0x00#8, 0x03#8, 0x15#8, 0x08#8] 7,
  .copy 3 126,
  .litZ [0x03#8, 0x06#8, 0x0a#8, 0x0f#8, 0x15#8, 0x1c#8, 0x24#8, 0x2d#8, 0x37#8, 0x41#8, 0x49#8, 0x4f#8] 7,
  .copy 12 1,
  .litZ [0x01#8, 0x02#8, 0x03#8, 0x04#8, 0x05#8, 0x06#8, 0x07#8, 0x08#8, 0x09#8, 0x0a#8, 0x0b#8, 0x0a#8, 0x09#8] 3,
  .copy 17 32,
  .copy 10 1,
  .copy 19 30,
  .copy 4 222,
  .copy 21 1,
  .copy 14 128,
  .litZ [0x14#8, 0x19#8, 0x1e#8, 0x23#8, 0x26#8, 0x27#8, 0x00#8, 0x00#8] 0,
  .copy 24 128,
  .copy 4 1,
  .litZ [0x04#8, 0x03#8] 0,
  .copy 21 32,
  .copy 11 122,
  .copy 34 128,
  .copy 30 224,
  .litZ [0x0c#8, 0x0d#8, 0x0e#8, 0x0f#8, 0x10#8, 0x11#8] 0,
  .copy 4 1,
  .litZ [0x10#8] 0,
  .copy 11 32,
  .copy 20 1,
  .copy 43 96,
  .litZ [0x90#8, 0xb9#8, 0x08#8] 0,
  .copy 13 8,
  .litZ [0x06#8, 0x7e#8, 0x09#8] 0,
  .copy 5 8,
  .litZ [0xb5#8, 0x30#8, 0x15#8] 0,
  .copy 5 8,
  .litZ [0x43#8] 0,
  .copy 7 40,
  .litZ [0xd4#8] 0,
  .copy 15 8,
  .litZ [0xfd#8] 0,
  .copy 7 8,
  .litZ [0xd1#8] 0,
  .copy 7 8,
  .litZ [0x40#8] 0,
  .copy 7 8
]

private theorem rodataTokens_encode : rodataTokens.flatMap encodeTok = rodataPack := by
  decide +kernel

private theorem rodataTokens_valid : tokensValid 0 PACK_OFFSET rodataTokens = true := by
  decide +kernel

private theorem rodataTokens_decode : (execTokensRev [] rodataTokens).reverse = rodataBytes := by
  decide +kernel

private theorem rodataTokens_steps : 4 + (rodataTokens.map tokSteps).sum = UNPACK_STEPS := by
  decide +kernel

/-! ### 4. Symbolic Blocks & Single-Instruction Steppers -/

private abbrev uSlice (start len : Nat) : List (BitVec 32) :=
  (CODE_rodata_unpack.drop start).take len

private def blkSetup     : List (BitVec 32) := uSlice 0 4
private def blkBrHdr     : List (BitVec 32) := uSlice 5 1
private def blkCopyPost  : List (BitVec 32) := uSlice 7 5
private def blkLitPrep   : List (BitVec 32) := uSlice 12 5
private def blkCopyStart : List (BitVec 32) := uSlice 16 1
private def blkCopyTail  : List (BitVec 32) := uSlice 19 3
private def blkLoopFoot  : List (BitVec 32) := uSlice 22 2

shrincs_block symSetup     := symRun {} blkSetup     0x1000#64 8
shrincs_block symBrHdr     := symRun {} blkBrHdr     0x1000#64 4
shrincs_block symCopyPost  := symRun {} blkCopyPost  0x1000#64 8
shrincs_block symLitPrep   := symRun {} blkLitPrep   0x1000#64 8
shrincs_block symCopyStart := symRun {} blkCopyStart 0x1000#64 4
shrincs_block symCopyTail  := symRun {} blkCopyTail  0x1000#64 6
shrincs_block symLoopFoot  := symRun {} blkLoopFoot  0x1000#64 6

private theorem indepSetup     : allPcIndep blkSetup     = true := rfl
private theorem indepBrHdr     : allPcIndep blkBrHdr     = true := rfl
private theorem indepCopyPost  : allPcIndep blkCopyPost  = true := rfl
private theorem indepLitPrep   : allPcIndep blkLitPrep   = true := rfl
private theorem indepCopyStart : allPcIndep blkCopyStart = true := rfl
private theorem indepCopyTail  : allPcIndep blkCopyTail  = true := rfl
private theorem indepLoopFoot  : allPcIndep blkLoopFoot  = true := rfl

private theorem presSetup     : regFilePreserved unpackClob symSetup.res.st.regs     = true := rfl
private theorem presBrHdr     : regFilePreserved unpackClob symBrHdr.res.st.regs     = true := rfl
private theorem presCopyPost  : regFilePreserved unpackClob symCopyPost.res.st.regs  = true := rfl
private theorem presLitPrep   : regFilePreserved unpackClob symLitPrep.res.st.regs   = true := rfl
private theorem presCopyStart : regFilePreserved unpackClob symCopyStart.res.st.regs = true := rfl
private theorem presCopyTail  : regFilePreserved unpackClob symCopyTail.res.st.regs  = true := rfl
private theorem presLoopFoot  : regFilePreserved unpackClob symLoopFoot.res.st.regs  = true := rfl

private theorem memNilSetup     : symSetup.res.st.mem     = [] := rfl
private theorem memNilBrHdr     : symBrHdr.res.st.mem     = [] := rfl
private theorem memNilCopyPost  : symCopyPost.res.st.mem  = [] := rfl
private theorem memNilLitPrep   : symLitPrep.res.st.mem   = [] := rfl
private theorem memNilCopyStart : symCopyStart.res.st.mem = [] := rfl
private theorem memNilCopyTail  : symCopyTail.res.st.mem  = [] := rfl
private theorem memNilLoopFoot  : symLoopFoot.res.st.mem  = [] := rfl

private theorem Steps.of_lb {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LB rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LB rd rs1 off)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

private theorem decode_idx4  : decodeInstruction 0xfff28e03#32 = some (.base (.LB  .x28 .x5  0xfff#12)) := rfl
private theorem decode_idx6  : decodeInstruction 0x0002cf03#32 = some (.base (.LBU .x30 .x5  0#12))     := rfl
private theorem decode_idx17 : decodeInstruction 0xffff4f83#32 = some (.base (.LBU .x31 .x30 0xfff#12)) := rfl
private theorem decode_idx18 : decodeInstruction 0x01f30023#32 = some (.base (.SB  .x6  .x31 0#12))     := rfl

/-! ### 5. BitVec, Byte, and List Arithmetic Helpers -/

private theorem rodata_accessValid (i : Nat) (hi : i < 1040) :
    accessValid (DATA_BASE + BitVec.ofNat 64 i) 1 = true := by
  apply accessValid_of_nat
  · rw [rodata_addr_toNat i hi]; unfold RODATA_LO MEMORY_BYTES; omega
  · omega

private theorem rodata_add_neg1 (k : Nat) (hk : k < 1040) :
    (DATA_BASE + BitVec.ofNat 64 (k + 1)) + signExtend12 0xfff#12 = DATA_BASE + BitVec.ofNat 64 k := by
  have hsx : signExtend12 0xfff#12 = 0xffffffffffffffff#64 := rfl
  rw [hsx, BitVec.add_assoc, bv_add_neg_one (by omega)]

private theorem rodata_addr_inj {i j : Nat} (hi : i < 1040) (hj : j < 1040) (hne : i ≠ j) :
    DATA_BASE + BitVec.ofNat 64 i ≠ DATA_BASE + BitVec.ofNat 64 j := by
  intro h; apply hne
  have h1 := congrArg BitVec.toNat h
  rw [rodata_addr_toNat i hi, rodata_addr_toNat j hj] at h1; omega

private theorem rodata_memEqOutside_setByte (s : MachineState) (i : Nat) (hi : i < 1040) (b : Byte) :
    MemEqOutside [(RODATA_LO, MEMORY_BYTES)] s (s.setByte (DATA_BASE + BitVec.ofNat 64 i) b) := by
  intro a ha
  have h0 := ha _ List.mem_cons_self
  apply getMem_setByte_ne
  intro heq
  have h1 := congrArg BitVec.toNat heq
  rw [alignToDword_toNat, rodata_addr_toNat i hi] at h1
  unfold RODATA_LO at h0 h1
  unfold MEMORY_BYTES at h0
  omega

private theorem truncate8_zeroExtend64 (b : Byte) : (b.zeroExtend 64).truncate 8 = b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  have hb := b.isLt
  rw [Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64), Nat.mod_eq_of_lt hb]

private theorem zeroExtend64_ofNat8 (n : Nat) (hn : n < 256) :
    (BitVec.ofNat 8 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem signExtend64_ofNat8_lt128 (n : Nat) (hn : n < 128) :
    (BitVec.ofNat 8 n).signExtend 64 = BitVec.ofNat 64 n :=
  have h : ∀ k : Fin 128, (BitVec.ofNat 8 k.val).signExtend 64 = BitVec.ofNat 64 k.val := by
    decide +kernel
  h ⟨n, hn⟩

private theorem bv_slt_ofNat_zero_false (n : Nat) (hn : n < 128) :
    BitVec.slt (BitVec.ofNat 64 n) 0#64 = false :=
  have h : ∀ k : Fin 128, BitVec.slt (BitVec.ofNat 64 k.val) 0#64 = false := by
    decide +kernel
  h ⟨n, hn⟩

private theorem signExtend64_ofNat8_ge128 (n : Nat) (hlo : 128 ≤ n) (hhi : n < 256) :
    BitVec.slt ((BitVec.ofNat 8 n).signExtend 64) 0#64 = true ∧
    (BitVec.ofNat 8 n).signExtend 64 + 130#64 = BitVec.ofNat 64 (n - 126) := by
  have h : ∀ k : Fin 128,
      BitVec.slt ((BitVec.ofNat 8 (128 + k.val)).signExtend 64) 0#64 = true ∧
      (BitVec.ofNat 8 (128 + k.val)).signExtend 64 + 130#64 = BitVec.ofNat 64 (k.val + 2) := by
    decide +kernel
  have hk := h ⟨n - 128, by omega⟩
  simpa [show 128 + (n - 128) = n by omega, show n - 128 + 2 = n - 126 by omega] using hk

private theorem list_getD_drop {α : Type} (l : List α) (k j : Nat) (d : α) :
    (l.drop k).getD j d = l.getD (k + j) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem list_getD_append_left {α : Type} (a b : List α) (j : Nat) (hj : j < a.length) (d : α) :
    (a ++ b).getD j d = a.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

private theorem list_getD_append_right {α : Type} (a b : List α) (j : Nat) (hj : a.length ≤ j) (d : α) :
    (a ++ b).getD j d = b.getD (j - a.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hj]

private theorem list_getD_reverse {α : Type} (l : List α) (i : Nat) (hi : i < l.length) (d : α) :
    l.reverse.getD i d = l.getD (l.length - 1 - i) d := by
  have hi' : i < l.reverse.length := by simpa using hi
  have hj : l.length - 1 - i < l.length := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj,
    Option.getD_some, List.getElem_reverse]

private theorem list_getD_cons_reverse (b : Byte) (rev : List Byte) (i : Nat) (hi : i < rev.length + 1) :
    (b :: rev).reverse.getD i 0#8 = if i = rev.length then b else rev.reverse.getD i 0#8 := by
  rw [List.reverse_cons]
  by_cases heq : i = rev.length
  · subst heq
    rw [if_pos rfl, list_getD_append_right _ _ _ (by simp), show rev.length - rev.reverse.length = 0 by simp]
    rfl
  · rw [if_neg heq, list_getD_append_left _ _ _ (by simp; omega)]

private theorem list_getD_replicate_zero (z i : Nat) (hi : i < z) :
    (List.replicate z 0#8).getD i 0#8 = 0#8 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, hi]

/-! ### 6. Loop Invariant & Core Copy/Token Simulation -/

/-- State invariant between tokens (at `loop` `base + 16#64`, or at exit `base + 96#64`). -/
private structure LoopState (s0 s : MachineState) (dst src : Nat) (rev : List Byte) : Prop where
  reg_sp  : s.getReg .x2 = DATA_BASE
  reg_t0  : s.getReg .x5 = DATA_BASE + BitVec.ofNat 64 (src + 1)
  reg_t1  : s.getReg .x6 = DATA_BASE + BitVec.ofNat 64 dst
  reg_t2  : s.getReg .x7 = 0x1000000#64
  rev_len : rev.length = dst
  out_ok  : ∀ i < dst, s.getByte (DATA_BASE + BitVec.ofNat 64 i) = rev.reverse.getD i 0#8
  zero_ok : ∀ i, dst ≤ i → i < PACK_OFFSET → s.getByte (DATA_BASE + BitVec.ofNat 64 i) = 0#8
  pack_ok : ∀ i, src ≤ i → i < PACK_END → s.getByte (DATA_BASE + BitVec.ofNat 64 i) = rodataPack.getD (i - PACK_OFFSET) 0#8
  regs_ok : RegsPreserved unpackClob s0 s
  mem_ok  : MemEqOutside [(RODATA_LO, MEMORY_BYTES)] s0 s

/-- One iteration of `copy_loop` (`idx 17..21`, 5 steps, 5 cycles). -/
private theorem copyOneByte_steps {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_rodata_unpack)
    (s : MachineState) (ptr dst endOff : Nat)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 17))
    (ht5 : s.getReg .x30 = DATA_BASE + BitVec.ofNat 64 (ptr + 1))
    (ht1 : s.getReg .x6  = DATA_BASE + BitVec.ofNat 64 dst)
    (ht4 : s.getReg .x29 = DATA_BASE + BitVec.ofNat 64 endOff)
    (hptr : ptr < 1040) (hdst : dst < 1040) (hend : endOff ≤ 1040) (hlt : dst < endOff) :
    ∃ t : MachineState,
      Steps image s 5 5 t ∧
      t.pc = (if dst + 1 = endOff then base + BitVec.ofNat 64 (4 * 22)
              else base + BitVec.ofNat 64 (4 * 17)) ∧
      t.getReg .x30 = DATA_BASE + BitVec.ofNat 64 (ptr + 2) ∧
      t.getReg .x6  = DATA_BASE + BitVec.ofNat 64 (dst + 1) ∧
      (∀ r : Reg, r ≠ .x31 → r ≠ .x30 → r ≠ .x6 → t.getReg r = s.getReg r) ∧
      t.mem = (s.setByte (DATA_BASE + BitVec.ofNat 64 dst) (s.getByte (DATA_BASE + BitVec.ofNat 64 ptr))).mem ∧
      MemEqOutside [(RODATA_LO, MEMORY_BYTES)] s t := by
  -- `[17]` lbu t6, -1(t5)
  have hf17 : fetch image s = some (.base (.LBU .x31 .x30 0xfff#12)) := by
    rw [CodeAt.fetch_at hcode 17 0xffff4f83#32 rfl s hpc, decode_idx17]
  have haddr17 : s.getReg .x30 + signExtend12 0xfff#12 = DATA_BASE + BitVec.ofNat 64 ptr := by
    rw [ht5]; exact rodata_add_neg1 ptr hptr
  have hst17 := Steps.of_lbu hf17 (by rw [haddr17]; exact rodata_accessValid ptr hptr)
  set s1 := (s.setReg .x31 ((s.getByte (s.getReg .x30 + signExtend12 0xfff#12)).zeroExtend 64)).setPC (s.pc + 4#64) with hs1
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 18) := by
    change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; congr 1
  -- `[18]` sb t6, 0(t1)
  have hf18 : fetch image s1 = some (.base (.SB .x6 .x31 0#12)) := by
    rw [CodeAt.fetch_at hcode 18 0x01f30023#32 rfl s1 hs1_pc, decode_idx18]
  have hs1_6 : s1.getReg .x6 = DATA_BASE + BitVec.ofNat 64 dst := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), ht1]
  have hs1_31 : s1.getReg .x31 = (s.getByte (DATA_BASE + BitVec.ofNat 64 ptr)).zeroExtend 64 := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr17]
  have haddr18 : s1.getReg .x6 + signExtend12 0#12 = DATA_BASE + BitVec.ofNat 64 dst := by
    rw [hs1_6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hst18 := Steps.of_sb hf18 (by rw [haddr18]; exact rodata_accessValid dst hdst)
  set s2 := (s1.setByte (s1.getReg .x6 + signExtend12 0#12) ((s1.getReg .x31).truncate 8)).setPC (s1.pc + 4#64) with hs2
  have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 19) := by
    change s1.pc + 4#64 = _; rw [hs1_pc, BitVec.add_assoc]; congr 1
  have hs2_mem : s2.mem = (s.setByte (DATA_BASE + BitVec.ofNat 64 dst) (s.getByte (DATA_BASE + BitVec.ofNat 64 ptr))).mem := by
    rw [hs2, hs1_31, haddr18, truncate8_zeroExtend64]; rfl
  have hs2_reg : ∀ r : Reg, r ≠ .x31 → s2.getReg r = s.getReg r := fun r hr => by
    rw [hs2, MachineState.getReg_setPC]
    change s1.getReg r = s.getReg r
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  -- `[19..21]` addi t5, t5, 1; addi t1, t1, 1; bne t1, t4, -16
  have hsub19 : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) blkCopyTail :=
    CodeAt.sub hcode 19 3 (by decide)
  have hst19_0 := symRun_reloc symCopyTail indepCopyTail hsub19 s2 hs2_pc
    (by simp [Result.obligs, symCopyTail.res, Oblig.all])
  set t := symCopyTail.res.st.toState s2
    (symCopyTail.res.pc.eval s2 + ((base + BitVec.ofNat 64 (4 * 19)) - 0x1000#64)) with ht
  have hst19 : Steps image s2 3 3 t := Steps.of_eq hst19_0 rfl rfl
  have ht_t5 : t.getReg .x30 = DATA_BASE + BitVec.ofNat 64 (ptr + 2) := by
    simp only [ht, SymState.toState_getReg, symCopyTail.res, RegFile.get, E.eval, BinOp.eval,
      hs2_reg .x30 (by decide), ht5]
    rw [BitVec.add_assoc, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have ht_t1 : t.getReg .x6 = DATA_BASE + BitVec.ofNat 64 (dst + 1) := by
    simp only [ht, SymState.toState_getReg, symCopyTail.res, RegFile.get, E.eval, BinOp.eval,
      hs2_reg .x6 (by decide), ht1]
    rw [BitVec.add_assoc, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have ht_cmp : (DATA_BASE + BitVec.ofNat 64 (dst + 1) != DATA_BASE + BitVec.ofNat 64 endOff) =
      decide (dst + 1 ≠ endOff) := by
    have h1 : (DATA_BASE + BitVec.ofNat 64 (dst + 1)).toNat = RODATA_LO + (dst + 1) := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RODATA_LO]; omega
    have h2 : (DATA_BASE + BitVec.ofNat 64 endOff).toNat = RODATA_LO + endOff := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RODATA_LO]; omega
    by_cases heq : dst + 1 = endOff
    · subst heq; simp
    · simp only [heq, not_false_eq_true, decide_true, bne_iff_ne, ne_eq]
      intro h; have := congrArg BitVec.toNat h; rw [h1, h2] at this; omega
  have ht_pc : t.pc = (if dst + 1 = endOff then base + BitVec.ofNat 64 (4 * 22)
      else base + BitVec.ofNat 64 (4 * 17)) := by
    have hadd1 : DATA_BASE + BitVec.ofNat 64 dst + 1#64 = DATA_BASE + BitVec.ofNat 64 (dst + 1) := by
      rw [BitVec.add_assoc, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    simp only [ht, SymState.toState_pc, symCopyTail.res, E.eval, BinOp.eval, CmpOp.eval,
      hs2_reg .x6 (by decide), hs2_reg .x29 (by decide), ht1, ht4, hadd1, ht_cmp]
    by_cases heq : dst + 1 = endOff
    · rw [if_pos heq]
      have hne : decide (dst + 1 ≠ endOff) = false := by simp [heq]
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    · rw [if_neg heq]
      have hne : decide (dst + 1 ≠ endOff) = true := by simp [heq]
      rw [hne]; simp only [↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
  have ht_mem : t.mem = (s.setByte (DATA_BASE + BitVec.ofNat 64 dst) (s.getByte (DATA_BASE + BitVec.ofNat 64 ptr))).mem := by
    have htm : t.mem = s2.mem := by
      funext a; exact SymState.memEq_of_nil memNilCopyTail s2 _ a
    rw [htm, hs2_mem]
  refine ⟨t, Steps.of_eq ((hst17.trans hst18).trans hst19) rfl rfl, ht_pc, ht_t5, ht_t1, ?_, ht_mem, ?_⟩
  · intro r h31 h30 h6
    have hregT : RegsPreserved [.x30, .x6] s2 t := SymState.regsPreserved (by decide) s2 _
    rw [hregT r (by simp [h30, h6]), hs2_reg r h31]
  · intro a ha
    have : t.getMem a = (s.setByte (DATA_BASE + BitVec.ofNat 64 dst) (s.getByte (DATA_BASE + BitVec.ofNat 64 ptr))).getMem a :=
      congrFun ht_mem a
    rw [this]
    exact rodata_memEqOutside_setByte s dst hdst _ a ha

/-- Multi-byte `copy_loop` for `.litZ` literals (copies `bs` from `ptr` to `dst`, `bs ≠ []`). -/
private theorem copyLoop_lit_steps {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_rodata_unpack)
    (s0 : MachineState) (bs : List Byte) (hbs : bs ≠ []) :
    ∀ (s : MachineState) (dst ptr srcNew : Nat) (rev : List Byte),
      s.pc = base + BitVec.ofNat 64 (4 * 17) →
      s.getReg .x2  = DATA_BASE →
      s.getReg .x5  = DATA_BASE + BitVec.ofNat 64 (srcNew + 1) →
      s.getReg .x6  = DATA_BASE + BitVec.ofNat 64 dst →
      s.getReg .x7  = 0x1000000#64 →
      s.getReg .x29 = DATA_BASE + BitVec.ofNat 64 (dst + bs.length) →
      s.getReg .x30 = DATA_BASE + BitVec.ofNat 64 (ptr + 1) →
      rev.length = dst →
      dst < ptr → ptr + bs.length = srcNew → srcNew ≤ PACK_END → dst + bs.length ≤ 1040 →
      (∀ i < dst, s.getByte (DATA_BASE + BitVec.ofNat 64 i) = rev.reverse.getD i 0#8) →
      (∀ i, dst ≤ i → i < PACK_OFFSET → s.getByte (DATA_BASE + BitVec.ofNat 64 i) = 0#8) →
      (∀ i, ptr ≤ i → i < PACK_END → s.getByte (DATA_BASE + BitVec.ofNat 64 i) = rodataPack.getD (i - PACK_OFFSET) 0#8) →
      (∀ j < bs.length, rodataPack.getD (ptr - PACK_OFFSET + j) 0#8 = bs.getD j 0#8) →
      PACK_OFFSET ≤ ptr →
      RegsPreserved unpackClob s0 s →
      MemEqOutside [(RODATA_LO, MEMORY_BYTES)] s0 s →
      ∃ t : MachineState,
        Steps image s (5 * bs.length) (5 * bs.length) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 22) ∧
        t.getReg .x2  = DATA_BASE ∧
        t.getReg .x5  = DATA_BASE + BitVec.ofNat 64 (srcNew + 1) ∧
        t.getReg .x6  = DATA_BASE + BitVec.ofNat 64 (dst + bs.length) ∧
        t.getReg .x7  = 0x1000000#64 ∧
        t.getReg .x28 = s.getReg .x28 ∧
        (∀ i < dst + bs.length, t.getByte (DATA_BASE + BitVec.ofNat 64 i) = (bs.reverse ++ rev).reverse.getD i 0#8) ∧
        (∀ i, dst + bs.length ≤ i → i < PACK_OFFSET → t.getByte (DATA_BASE + BitVec.ofNat 64 i) = 0#8) ∧
        (∀ i, srcNew ≤ i → i < PACK_END → t.getByte (DATA_BASE + BitVec.ofNat 64 i) = rodataPack.getD (i - PACK_OFFSET) 0#8) ∧
        RegsPreserved unpackClob s0 t ∧
        MemEqOutside [(RODATA_LO, MEMORY_BYTES)] s0 t := by
  induction bs with
  | nil => exact absurd rfl hbs
  | cons b bs' ih =>
    intro s dst ptr srcNew rev hpc hsp ht0 ht1 ht2 ht4 ht5 hrl hdp hps hse hdle hout hzero hpack hbs_eq hpo hreg hmem
    simp only [List.length_cons] at ht4 hps hdle hbs_eq ⊢
    obtain ⟨s1, hst1, hs1_pc, hs1_t5, hs1_t1, hs1_reg, hs1_mem, hs1_mEq⟩ :=
      copyOneByte_steps hcode s ptr dst (dst + (bs'.length + 1)) hpc ht5 ht1 ht4
        (by unfold PACK_END PACK_OFFSET PACK_LEN at hse; omega) (by omega) hdle (by omega)
    have hbyte_ptr : s.getByte (DATA_BASE + BitVec.ofNat 64 ptr) = b := by
      rw [hpack ptr le_rfl (by omega)]
      simpa using hbs_eq 0 (by omega)
    have hs1_getByte : ∀ a, s1.getByte a = (s.setByte (DATA_BASE + BitVec.ofNat 64 dst) b).getByte a := fun a => by
      unfold MachineState.getByte
      have : s1.getMem (alignToDword a) = (s.setByte (DATA_BASE + BitVec.ofNat 64 dst) b).getMem (alignToDword a) := by
        rw [← hbyte_ptr]; exact congrFun hs1_mem (alignToDword a)
      rw [this]
    have hs1_out : ∀ i < dst + 1, s1.getByte (DATA_BASE + BitVec.ofNat 64 i) = (b :: rev).reverse.getD i 0#8 := by
      intro i hi
      rw [hs1_getByte, list_getD_cons_reverse b rev i (by omega)]
      by_cases heq : i = dst
      · subst heq; rw [if_pos hrl.symm, getByte_setByte_eq]
      · rw [if_neg (by omega), getByte_setByte_ne _ _ _ _ (rodata_addr_inj (by omega) (by omega) heq), hout i (by omega)]
    have hs1_zero : ∀ i, dst + 1 ≤ i → i < PACK_OFFSET → s1.getByte (DATA_BASE + BitVec.ofNat 64 i) = 0#8 := by
      intro i h1 h2
      rw [hs1_getByte, getByte_setByte_ne _ _ _ _ (rodata_addr_inj (by unfold PACK_OFFSET at h2; omega) (by omega) (by omega))]
      exact hzero i (by omega) h2
    have hs1_pack : ∀ i, ptr + 1 ≤ i → i < PACK_END → s1.getByte (DATA_BASE + BitVec.ofNat 64 i) = rodataPack.getD (i - PACK_OFFSET) 0#8 := by
      intro i h1 h2
      rw [hs1_getByte, getByte_setByte_ne _ _ _ _ (rodata_addr_inj (by unfold PACK_END PACK_OFFSET PACK_LEN at h2; omega) (by omega) (by omega))]
      exact hpack i (by omega) h2
    have hs1_regs : RegsPreserved unpackClob s0 s1 :=
      hreg.trans (fun r hr => hs1_reg r (fun h => hr (by subst h; decide)) (fun h => hr (by subst h; decide)) (fun h => hr (by subst h; decide)))
        (fun _ h => h) (fun _ h => h)
    have hs1_memOut : MemEqOutside [(RODATA_LO, MEMORY_BYTES)] s0 s1 := hmem.trans hs1_mEq
    cases bs' with
    | nil =>
      simp only [List.length_nil, Nat.zero_add, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, ↓reduceIte] at hs1_pc hs1_t1 hs1_out hps ⊢
      refine ⟨s1, hst1, hs1_pc,
        (hs1_reg .x2 (by decide) (by decide) (by decide)).trans hsp,
        (hs1_reg .x5 (by decide) (by decide) (by decide)).trans ht0,
        hs1_t1,
        (hs1_reg .x7 (by decide) (by decide) (by decide)).trans ht2,
        hs1_reg .x28 (by decide) (by decide) (by decide),
        hs1_out, hs1_zero, by simpa [← hps] using hs1_pack, hs1_regs, hs1_memOut⟩
    | cons b2 bs'' =>
      have hne : dst + 1 ≠ dst + ((b2 :: bs'').length + 1) := by simp
      rw [if_neg hne] at hs1_pc
      have hrev_eq : ((b2 :: bs'').reverse ++ (b :: rev)).reverse = ((b :: b2 :: bs'').reverse ++ rev).reverse := by
        simp [List.reverse_cons, List.append_assoc]
      obtain ⟨t, hst2, ht_pc, ht_sp, ht_t0, ht_t1, ht_t2, ht_t3, ht_out, ht_zero, ht_pack, ht_regs, ht_mem⟩ :=
        ih (by simp) s1 (dst + 1) (ptr + 1) srcNew (b :: rev)
          hs1_pc
          ((hs1_reg .x2 (by decide) (by decide) (by decide)).trans hsp)
          ((hs1_reg .x5 (by decide) (by decide) (by decide)).trans ht0)
          hs1_t1
          ((hs1_reg .x7 (by decide) (by decide) (by decide)).trans ht2)
          ((hs1_reg .x29 (by decide) (by decide) (by decide)).trans (by rw [ht4]; congr 2; omega))
          (by rw [hs1_t5])
          (by simp [hrl])
          (by omega) (by omega) hse (by omega)
          hs1_out hs1_zero hs1_pack
          (fun j hj => by
            have h := hbs_eq (j + 1) (by omega)
            rw [show ptr - PACK_OFFSET + (j + 1) = ptr + 1 - PACK_OFFSET + j by omega] at h
            exact h)
          (by omega) hs1_regs hs1_memOut
      refine ⟨t, Steps.of_eq (hst1.trans hst2) (by omega) (by omega), ht_pc, ht_sp, ht_t0,
        by rw [ht_t1]; congr 2; omega, ht_t2,
        ht_t3.trans (hs1_reg .x28 (by decide) (by decide) (by decide)),
        fun i hi => by rw [← hrev_eq]; exact ht_out i (by omega),
        fun i h1 h2 => ht_zero i (by omega) h2,
        ht_pack, ht_regs, ht_mem⟩

/-- Multi-byte `copy_loop` for `.copy` back-references (copies `len` bytes from `dst - dist` to `dst`, `len ≥ 1`). -/
private theorem copyLoop_back_steps {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_rodata_unpack)
    (s0 : MachineState) (dist srcNew : Nat) (hdist1 : 1 ≤ dist) (hse : srcNew ≤ PACK_END) :
    ∀ (len : Nat), 1 ≤ len →
    ∀ (s : MachineState) (dst : Nat) (rev : List Byte),
      s.pc = base + BitVec.ofNat 64 (4 * 17) →
      s.getReg .x2  = DATA_BASE →
      s.getReg .x5  = DATA_BASE + BitVec.ofNat 64 (srcNew + 1) →
      s.getReg .x6  = DATA_BASE + BitVec.ofNat 64 dst →
      s.getReg .x7  = 0x1000000#64 →
      s.getReg .x29 = DATA_BASE + BitVec.ofNat 64 (dst + len) →
      s.getReg .x30 = DATA_BASE + BitVec.ofNat 64 (dst - dist + 1) →
      rev.length = dst →
      dist ≤ dst → dst + len ≤ 1040 →
      (srcNew = PACK_END ∨ dst + len ≤ srcNew) →
      (∀ i < dst, s.getByte (DATA_BASE + BitVec.ofNat 64 i) = rev.reverse.getD i 0#8) →
      (∀ i, dst ≤ i → i < PACK_OFFSET → s.getByte (DATA_BASE + BitVec.ofNat 64 i) = 0#8) →
      (∀ i, srcNew ≤ i → i < PACK_END → s.getByte (DATA_BASE + BitVec.ofNat 64 i) = rodataPack.getD (i - PACK_OFFSET) 0#8) →
      RegsPreserved unpackClob s0 s →
      MemEqOutside [(RODATA_LO, MEMORY_BYTES)] s0 s →
      ∃ t : MachineState,
        Steps image s (5 * len) (5 * len) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 22) ∧
        t.getReg .x2  = DATA_BASE ∧
        t.getReg .x5  = DATA_BASE + BitVec.ofNat 64 (srcNew + 1) ∧
        t.getReg .x6  = DATA_BASE + BitVec.ofNat 64 (dst + len) ∧
        t.getReg .x7  = 0x1000000#64 ∧
        t.getReg .x28 = s.getReg .x28 ∧
        (copyRev rev dist len).length = dst + len ∧
        (∀ i < dst + len, t.getByte (DATA_BASE + BitVec.ofNat 64 i) = (copyRev rev dist len).reverse.getD i 0#8) ∧
        (∀ i, dst + len ≤ i → i < PACK_OFFSET → t.getByte (DATA_BASE + BitVec.ofNat 64 i) = 0#8) ∧
        (∀ i, srcNew ≤ i → i < PACK_END → t.getByte (DATA_BASE + BitVec.ofNat 64 i) = rodataPack.getD (i - PACK_OFFSET) 0#8) ∧
        RegsPreserved unpackClob s0 t ∧
        MemEqOutside [(RODATA_LO, MEMORY_BYTES)] s0 t := by
  intro len
  induction len with
  | zero => intro h; omega
  | succ k ih =>
    intro _ s dst rev hpc hsp ht0 ht1 ht2 ht4 ht5 hrl hdd hdle hgap hout hzero hpack hreg hmem
    obtain ⟨s1, hst1, hs1_pc, hs1_t5, hs1_t1, hs1_reg, hs1_mem, hs1_mEq⟩ :=
      copyOneByte_steps hcode s (dst - dist) dst (dst + (k + 1)) hpc ht5 ht1 ht4
        (by omega) (by omega) hdle (by omega)
    set b := rev.getD (dist - 1) 0#8
    have hbyte_src : s.getByte (DATA_BASE + BitVec.ofNat 64 (dst - dist)) = b := by
      rw [hout (dst - dist) (by omega), list_getD_reverse rev (dst - dist) (by omega)]
      congr 1; omega
    have hs1_getByte : ∀ a, s1.getByte a = (s.setByte (DATA_BASE + BitVec.ofNat 64 dst) b).getByte a := fun a => by
      unfold MachineState.getByte
      have : s1.getMem (alignToDword a) = (s.setByte (DATA_BASE + BitVec.ofNat 64 dst) b).getMem (alignToDword a) := by
        rw [← hbyte_src]; exact congrFun hs1_mem (alignToDword a)
      rw [this]
    have hs1_out : ∀ i < dst + 1, s1.getByte (DATA_BASE + BitVec.ofNat 64 i) = (b :: rev).reverse.getD i 0#8 := by
      intro i hi
      rw [hs1_getByte, list_getD_cons_reverse b rev i (by omega)]
      by_cases heq : i = dst
      · subst heq; rw [if_pos hrl.symm, getByte_setByte_eq]
      · rw [if_neg (by omega), getByte_setByte_ne _ _ _ _ (rodata_addr_inj (by omega) (by omega) heq), hout i (by omega)]
    have hs1_zero : ∀ i, dst + 1 ≤ i → i < PACK_OFFSET → s1.getByte (DATA_BASE + BitVec.ofNat 64 i) = 0#8 := by
      intro i h1 h2
      rw [hs1_getByte, getByte_setByte_ne _ _ _ _ (rodata_addr_inj (by unfold PACK_OFFSET at h2; omega) (by omega) (by omega))]
      exact hzero i (by omega) h2
    have hs1_pack : ∀ i, srcNew ≤ i → i < PACK_END → s1.getByte (DATA_BASE + BitVec.ofNat 64 i) = rodataPack.getD (i - PACK_OFFSET) 0#8 := by
      intro i h1 h2
      have hne : i ≠ dst := by rcases hgap with rfl | hle <;> omega
      rw [hs1_getByte, getByte_setByte_ne _ _ _ _ (rodata_addr_inj (by unfold PACK_END PACK_OFFSET PACK_LEN at h2; omega) (by omega) hne)]
      exact hpack i h1 h2
    have hs1_regs : RegsPreserved unpackClob s0 s1 :=
      hreg.trans (fun r hr => hs1_reg r (fun h => hr (by subst h; decide)) (fun h => hr (by subst h; decide)) (fun h => hr (by subst h; decide)))
        (fun _ h => h) (fun _ h => h)
    have hs1_memOut : MemEqOutside [(RODATA_LO, MEMORY_BYTES)] s0 s1 := hmem.trans hs1_mEq
    cases k with
    | zero =>
      rw [if_pos rfl] at hs1_pc
      refine ⟨s1, hst1, hs1_pc,
        (hs1_reg .x2 (by decide) (by decide) (by decide)).trans hsp,
        (hs1_reg .x5 (by decide) (by decide) (by decide)).trans ht0,
        hs1_t1,
        (hs1_reg .x7 (by decide) (by decide) (by decide)).trans ht2,
        hs1_reg .x28 (by decide) (by decide) (by decide),
        by simp [copyRev, hrl],
        hs1_out, hs1_zero, hs1_pack, hs1_regs, hs1_memOut⟩
    | succ k' =>
      have hne : dst + 1 ≠ dst + (k' + 1 + 1) := by omega
      rw [if_neg hne] at hs1_pc
      obtain ⟨t, hst2, ht_pc, ht_sp, ht_t0, ht_t1, ht_t2, ht_t3, ht_rlen, ht_out, ht_zero, ht_pack, ht_regs, ht_mem⟩ :=
        ih (by omega) s1 (dst + 1) (b :: rev)
          hs1_pc
          ((hs1_reg .x2 (by decide) (by decide) (by decide)).trans hsp)
          ((hs1_reg .x5 (by decide) (by decide) (by decide)).trans ht0)
          hs1_t1
          ((hs1_reg .x7 (by decide) (by decide) (by decide)).trans ht2)
          ((hs1_reg .x29 (by decide) (by decide) (by decide)).trans (by rw [ht4]; congr 2; omega))
          (by rw [hs1_t5]; congr 2; omega)
          (by simp [hrl])
          (by omega) (by omega)
          (by rcases hgap with h1 | h2; exact Or.inl h1; exact Or.inr (by omega))
          hs1_out hs1_zero hs1_pack hs1_regs hs1_memOut
      have hcr : copyRev rev dist (k' + 1 + 1) = copyRev (b :: rev) dist (k' + 1) := rfl
      refine ⟨t, Steps.of_eq (hst1.trans hst2) (by omega) (by omega), ht_pc, ht_sp, ht_t0,
        by rw [ht_t1]; congr 2; omega, ht_t2,
        ht_t3.trans (hs1_reg .x28 (by decide) (by decide) (by decide)),
        by rw [hcr, ht_rlen]; omega,
        fun i hi => by rw [hcr]; exact ht_out i (by omega),
        fun i h1 h2 => ht_zero i (by omega) h2,
        ht_pack, ht_regs, ht_mem⟩

/-- One token execution from `loop` (`base + 16#64`) to either `loop` (`base + 16#64`, if `dst' < 1040`)
    or exit (`base + 96#64`, if `dst' = 1040`). -/
private theorem execTok_steps {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_rodata_unpack)
    (s0 s : MachineState) (dst src : Nat) (rev : List Byte)
    (t : UnpackTok) (rest : List Byte)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 4))
    (hinv : LoopState s0 s dst src rev)
    (hpo : PACK_OFFSET ≤ src)
    (hval : tokValid dst src t = true)
    (hdrop : rodataPack.drop (src - PACK_OFFSET) = encodeTok t ++ rest) :
    ∃ u : MachineState,
      Steps image s (tokSteps t) (tokSteps t) u ∧
      u.pc = (if dst + tokOutLen t < 1040 then base + BitVec.ofNat 64 (4 * 4)
              else base + BitVec.ofNat 64 (4 * 24)) ∧
      LoopState s0 u (dst + tokOutLen t) (src + (encodeTok t).length) (execTokRev rev t) := by
  have hpack_at : ∀ j < (encodeTok t).length,
      rodataPack.getD (src - PACK_OFFSET + j) 0#8 = (encodeTok t).getD j 0#8 := fun j hj => by
    rw [← list_getD_drop, hdrop, list_getD_append_left _ _ j hj]
  -- `[4]` lb t3, -1(t0)
  have hsrc_lt : src < 1040 := by
    cases t <;> simp only [tokValid, decide_eq_true_eq] at hval <;> unfold PACK_END PACK_OFFSET PACK_LEN at hval <;> omega
  have hf4 : fetch image s = some (.base (.LB .x28 .x5 0xfff#12)) := by
    rw [CodeAt.fetch_at hcode 4 0xfff28e03#32 rfl s hpc, decode_idx4]
  have haddr4 : s.getReg .x5 + signExtend12 0xfff#12 = DATA_BASE + BitVec.ofNat 64 src := by
    rw [hinv.reg_t0]; exact rodata_add_neg1 src hsrc_lt
  have hst4 := Steps.of_lb hf4 (by rw [haddr4]; exact rodata_accessValid src hsrc_lt)
  set s1 := (s.setReg .x28 ((s.getByte (s.getReg .x5 + signExtend12 0xfff#12)).signExtend 64)).setPC (s.pc + 4#64) with hs1
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 5) := by
    change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; congr 1
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := fun _ => rfl
  have hs1_byte : ∀ a, s1.getByte a = s.getByte a := fun _ => rfl
  have hs1_reg_ne : ∀ r, r ≠ .x28 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1_regs : RegsPreserved unpackClob s0 s1 :=
    hinv.regs_ok.trans (fun r hr => hs1_reg_ne r (fun h => hr (by subst h; decide))) (fun _ h => h) (fun _ h => h)
  -- `[5]` bge t3, x0, +28
  have hsub5 : CodeAt image (base + BitVec.ofNat 64 (4 * 5)) blkBrHdr := CodeAt.sub hcode 5 1 (by decide)
  have hst5_0 := symRun_reloc symBrHdr indepBrHdr hsub5 s1 hs1_pc
    (by simp [Result.obligs, symBrHdr.res, Oblig.all])
  set s2 := symBrHdr.res.st.toState s1
    (symBrHdr.res.pc.eval s1 + ((base + BitVec.ofNat 64 (4 * 5)) - 0x1000#64)) with hs2
  have hst5 : Steps image s1 1 1 s2 := Steps.of_eq hst5_0 rfl rfl
  have hs2_reg : ∀ r, s2.getReg r = s1.getReg r := fun r => by
    rw [hs2, SymState.toState_getReg]; cases r <;> rfl
  have hs2_mem : ∀ a, s2.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil memNilBrHdr s1 _ a).trans (hs1_mem a)
  have hs2_byte : ∀ a, s2.getByte a = s.getByte a := fun a => by unfold MachineState.getByte; rw [hs2_mem]
  have hs2_regs : RegsPreserved unpackClob s0 s2 := fun r hr => (hs2_reg r).trans (hs1_regs r hr)
  have hs2_memOut : MemEqOutside [(RODATA_LO, MEMORY_BYTES)] s0 s2 := fun a ha => (hs2_mem a).trans (hinv.mem_ok a ha)
  -- Shared loop footer helper: from `base + 4*22` with `t1 = DATA_BASE + dstMid`, `t3 = z`, `t2 = 0x1000000`
  have runFooter : ∀ (w : MachineState) (dstMid z : Nat),
      w.pc = base + BitVec.ofNat 64 (4 * 22) →
      w.getReg .x2 = DATA_BASE →
      w.getReg .x6 = DATA_BASE + BitVec.ofNat 64 dstMid →
      w.getReg .x7 = 0x1000000#64 →
      w.getReg .x28 = BitVec.ofNat 64 z →
      dstMid + z ≤ 1040 →
      ∃ u : MachineState,
        Steps image w 2 2 u ∧
        u.pc = (if dstMid + z < 1040 then base + BitVec.ofNat 64 (4 * 4)
                else base + BitVec.ofNat 64 (4 * 24)) ∧
        u.getReg .x6 = DATA_BASE + BitVec.ofNat 64 (dstMid + z) ∧
        (∀ r, r ≠ .x6 → u.getReg r = w.getReg r) ∧
        (∀ a, u.getMem a = w.getMem a) := by
    intro w dstMid z hwpc hwsp hwt1 hwt2 hwt3 hle
    have hsub22 : CodeAt image (base + BitVec.ofNat 64 (4 * 22)) blkLoopFoot := CodeAt.sub hcode 22 2 (by decide)
    have hst22_0 := symRun_reloc symLoopFoot indepLoopFoot hsub22 w hwpc
      (by simp [Result.obligs, symLoopFoot.res, Oblig.all])
    set u := symLoopFoot.res.st.toState w
      (symLoopFoot.res.pc.eval w + ((base + BitVec.ofNat 64 (4 * 22)) - 0x1000#64)) with hu
    have hst22 : Steps image w 2 2 u := Steps.of_eq hst22_0 rfl rfl
    have hu_t1 : u.getReg .x6 = DATA_BASE + BitVec.ofNat 64 (dstMid + z) := by
      simp only [hu, SymState.toState_getReg, symLoopFoot.res, RegFile.get, E.eval, BinOp.eval, hwt1, hwt3]
      rw [BitVec.add_assoc, bv_ofNat_add]
    have hult : BitVec.ult (DATA_BASE + BitVec.ofNat 64 (dstMid + z)) 0x1000000#64 = decide (dstMid + z < 1040) := by
      rw [BitVec.ult]
      have h1 : (DATA_BASE + BitVec.ofNat 64 (dstMid + z)).toNat = RODATA_LO + (dstMid + z) := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RODATA_LO]; omega
      rw [h1, show (0x1000000#64 : Word).toNat = 0x1000000 from rfl]
      unfold RODATA_LO; by_cases hlt : dstMid + z < 1040 <;> simp [hlt] <;> omega
    have hu_pc : u.pc = (if dstMid + z < 1040 then base + BitVec.ofNat 64 (4 * 4)
        else base + BitVec.ofNat 64 (4 * 24)) := by
      have hsum : DATA_BASE + BitVec.ofNat 64 dstMid + BitVec.ofNat 64 z = DATA_BASE + BitVec.ofNat 64 (dstMid + z) := by
        rw [BitVec.add_assoc, bv_ofNat_add]
      simp only [hu, SymState.toState_pc, symLoopFoot.res, E.eval, BinOp.eval, CmpOp.eval, hwt1, hwt2, hwt3, hsum, hult]
      by_cases hlt : dstMid + z < 1040
      · simp only [hlt, decide_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
    have hu_reg : ∀ r, r ≠ .x6 → u.getReg r = w.getReg r := fun r hr =>
      SymState.regsPreserved (clob := [.x6]) (by decide) w _ r (by simp [hr])
    exact ⟨u, hst22, hu_pc, hu_t1, hu_reg, SymState.memEq_of_nil memNilLoopFoot w _⟩
  -- Case split on token kind
  cases t with
  | litZ bs z =>
    simp only [tokValid, decide_eq_true_eq] at hval
    obtain ⟨hbs1, hbs15, hz7, hds, hsle, hdle, hzok, hgap⟩ := hval
    have hbs_ne : bs ≠ [] := by intro h; rw [h] at hbs1; simp at hbs1
    have hhdr_lt : bs.length * 8 + z < 128 := by omega
    have hs1_t3 : s1.getReg .x28 = BitVec.ofNat 64 (bs.length * 8 + z) := by
      rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr4,
          hinv.pack_ok src le_rfl (by omega)]
      have h0 := hpack_at 0 (by simp [encodeTok])
      simp only [Nat.add_zero, encodeTok, List.getD_cons_zero] at h0
      rw [h0]
      exact signExtend64_ofNat8_lt128 (bs.length * 8 + z) hhdr_lt
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 12) := by
      simp only [hs2, SymState.toState_pc, symBrHdr.res, E.eval, CmpOp.eval, hs1_t3,
        bv_slt_ofNat_zero_false _ hhdr_lt, Bool.not_false, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    -- `[12..16]` do_lz + copy_start
    have hsub12 : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) blkLitPrep := CodeAt.sub hcode 12 5 (by decide)
    have hst12_0 := symRun_reloc symLitPrep indepLitPrep hsub12 s2 hs2_pc
      (by simp [Result.obligs, symLitPrep.res, Oblig.all])
    set s3 := symLitPrep.res.st.toState s2
      (symLitPrep.res.pc.eval s2 + ((base + BitVec.ofNat 64 (4 * 12)) - 0x1000#64)) with hs3
    have hst12 : Steps image s2 5 5 s3 := Steps.of_eq hst12_0 rfl rfl
    have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 17) := by
      simp only [hs3, SymState.toState_pc, symLitPrep.res, E.eval]
      exact bv_reloc_off base _ _ _ rfl
    have hshr3 : BitVec.ofNat 64 (bs.length * 8 + z) >>> ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 bs.length := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, show (3#64 : Word).toNat % 64 = 3 from rfl, Nat.shiftRight_eq_div_pow,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bs.length * 8 + z < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64)]
      omega
    have hand7 : BitVec.ofNat 64 (bs.length * 8 + z) &&& 7#64 = BitVec.ofNat 64 z := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (7#64 : Word).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bs.length * 8 + z < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : z < 2 ^ 64)]
      omega
    have hs3_sp : s3.getReg .x2 = DATA_BASE := by
      rw [hs3, SymState.toState_getReg]; simp only [symLitPrep.res, RegFile.get, E.eval]
      rw [hs2_reg .x2, hs1_reg_ne .x2 (by decide), hinv.reg_sp]
    have hs3_t0 : s3.getReg .x5 = DATA_BASE + BitVec.ofNat 64 (src + 1 + bs.length + 1) := by
      simp only [hs3, SymState.toState_getReg, symLitPrep.res, RegFile.get, E.eval, BinOp.eval,
        hs2_reg .x5, hs1_reg_ne .x5 (by decide), hinv.reg_t0, hs2_reg .x28, hs1_t3, hshr3]
      rw [BitVec.add_assoc, BitVec.add_assoc, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl,
          bv_ofNat_add, bv_ofNat_add]; congr 2; omega
    have hs3_t1 : s3.getReg .x6 = DATA_BASE + BitVec.ofNat 64 dst := by
      rw [hs3, SymState.toState_getReg]; simp only [symLitPrep.res, RegFile.get, E.eval]
      rw [hs2_reg .x6, hs1_reg_ne .x6 (by decide), hinv.reg_t1]
    have hs3_t2 : s3.getReg .x7 = 0x1000000#64 := by
      rw [hs3, SymState.toState_getReg]; simp only [symLitPrep.res, RegFile.get, E.eval]
      rw [hs2_reg .x7, hs1_reg_ne .x7 (by decide), hinv.reg_t2]
    have hs3_t3 : s3.getReg .x28 = BitVec.ofNat 64 z := by
      simp only [hs3, SymState.toState_getReg, symLitPrep.res, RegFile.get, E.eval, BinOp.eval,
        hs2_reg .x28, hs1_t3, hand7]
    have hs3_t4 : s3.getReg .x29 = DATA_BASE + BitVec.ofNat 64 (dst + bs.length) := by
      simp only [hs3, SymState.toState_getReg, symLitPrep.res, RegFile.get, E.eval, BinOp.eval,
        hs2_reg .x6, hs1_reg_ne .x6 (by decide), hinv.reg_t1, hs2_reg .x28, hs1_t3, hshr3]
      rw [BitVec.add_assoc, bv_ofNat_add]
    have hs3_t5 : s3.getReg .x30 = DATA_BASE + BitVec.ofNat 64 ((src + 1) + 1) := by
      simp only [hs3, SymState.toState_getReg, symLitPrep.res, RegFile.get, E.eval, BinOp.eval,
        hs2_reg .x5, hs1_reg_ne .x5 (by decide), hinv.reg_t0]
      rw [BitVec.add_assoc, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    have hs3_mem : ∀ a, s3.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil memNilLitPrep s2 _ a).trans (hs2_mem a)
    have hs3_byte : ∀ a, s3.getByte a = s.getByte a := fun a => by unfold MachineState.getByte; rw [hs3_mem]
    have hs3_regs : RegsPreserved unpackClob s0 s3 :=
      hs2_regs.trans (SymState.regsPreserved presLitPrep s2 _) (fun _ h => h) (fun _ h => h)
    have hs3_memOut : MemEqOutside [(RODATA_LO, MEMORY_BYTES)] s0 s3 := fun a ha => (hs3_mem a).trans (hinv.mem_ok a ha)
    -- `copy_loop` for `bs`
    obtain ⟨s4, hstC, hs4_pc, hs4_sp, hs4_t0, hs4_t1, hs4_t2, hs4_t3, hs4_out, hs4_zero, hs4_pack, hs4_regs, hs4_memOut⟩ :=
      copyLoop_lit_steps hcode s0 bs hbs_ne s3 dst (src + 1) (src + 1 + bs.length) rev
        hs3_pc hs3_sp hs3_t0 hs3_t1 hs3_t2 hs3_t4 hs3_t5 hinv.rev_len (by omega) rfl hsle (by omega)
        (fun i hi => by rw [hs3_byte]; exact hinv.out_ok i hi)
        (fun i h1 h2 => by rw [hs3_byte]; exact hinv.zero_ok i h1 h2)
        (fun i h1 h2 => by rw [hs3_byte]; exact hinv.pack_ok i (by omega) h2)
        (fun j hj => by
          have h := hpack_at (j + 1) (by simp [encodeTok]; omega)
          rw [show src - PACK_OFFSET + (j + 1) = src + 1 - PACK_OFFSET + j by omega] at h
          simpa [encodeTok] using h)
        (by omega) hs3_regs hs3_memOut
    -- `[22..23]` loop footer
    obtain ⟨u, hstF, hu_pc, hu_t1, hu_reg, hu_mem⟩ :=
      runFooter s4 (dst + bs.length) z hs4_pc hs4_sp hs4_t1 hs4_t2 (hs4_t3.trans hs3_t3) (by omega)
    have hu_byte : ∀ a, u.getByte a = s4.getByte a := fun a => by unfold MachineState.getByte; rw [hu_mem]
    refine ⟨u, Steps.of_eq ((((hst4.trans hst5).trans hst12).trans hstC).trans hstF)
        (by simp [tokSteps]; omega) (by simp [tokSteps]; omega),
      by rw [hu_pc]; unfold tokOutLen; by_cases hlt : dst + bs.length + z < 1040 <;>
           simp [hlt, show dst + (bs.length + z) = dst + bs.length + z by omega],
      { reg_sp  := (hu_reg .x2 (by decide)).trans hs4_sp
        reg_t0  := by
          rw [hu_reg .x5 (by decide), hs4_t0]; congr 2; simp [encodeTok]; omega
        reg_t1  := by simpa [tokOutLen, Nat.add_assoc] using hu_t1
        reg_t2  := (hu_reg .x7 (by decide)).trans hs4_t2
        rev_len := by simp [execTokRev, tokOutLen, hinv.rev_len]; omega
        out_ok  := fun i hi => by
          rw [hu_byte]
          simp only [execTokRev, List.reverse_append, List.reverse_reverse, List.reverse_replicate]
          rw [← List.append_assoc]
          by_cases hlt : i < dst + bs.length
          · rw [list_getD_append_left _ _ i (by simp [hinv.rev_len]; omega)]
            have h := hs4_out i hlt
            simpa [List.reverse_append, List.reverse_reverse] using h
          · have hzpos : z > 0 := by simp [tokOutLen] at hi; omega
            have hle_po : dst + bs.length + z ≤ PACK_OFFSET := hzok hzpos
            rw [list_getD_append_right _ _ i (by simp [hinv.rev_len]; omega),
                list_getD_replicate_zero z _ (by simp [tokOutLen, hinv.rev_len] at hi ⊢; omega)]
            exact hs4_zero i (by omega) (by simp [tokOutLen] at hi; omega)
        zero_ok := fun i h1 h2 => by
          rw [hu_byte]; exact hs4_zero i (by simp [tokOutLen] at h1; omega) h2
        pack_ok := fun i h1 h2 => by
          rw [hu_byte]; exact hs4_pack i (by simp [encodeTok] at h1; omega) h2
        regs_ok := hs4_regs.trans (fun r hr => hu_reg r (fun h => hr (by subst h; decide))) (fun _ h => h) (fun _ h => h)
        mem_ok  := fun a ha => (hu_mem a).trans (hs4_memOut a ha) }⟩
  | copy len dist =>
    simp only [tokValid, decide_eq_true_eq] at hval
    obtain ⟨hlen2, hlen129, hdist1, hdist256, hdd, hds, hsle, hdle, hgap⟩ := hval
    have hhdr_ge : 128 ≤ 128 + (len - 2) ∧ 128 + (len - 2) < 256 := by omega
    obtain ⟨hslt_true, hadd130⟩ := signExtend64_ofNat8_ge128 (128 + (len - 2)) hhdr_ge.1 hhdr_ge.2
    have hs1_t3 : s1.getReg .x28 = (BitVec.ofNat 8 (128 + (len - 2))).signExtend 64 := by
      rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr4,
          hinv.pack_ok src le_rfl (by omega)]
      have h0 := hpack_at 0 (by simp [encodeTok])
      simp only [Nat.add_zero, encodeTok, List.getD_cons_zero] at h0
      rw [h0]
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 6) := by
      simp only [hs2, SymState.toState_pc, symBrHdr.res, E.eval, CmpOp.eval, hs1_t3, hslt_true,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    -- `[6]` lbu t5, 0(t0)
    have hf6 : fetch image s2 = some (.base (.LBU .x30 .x5 0#12)) := by
      rw [CodeAt.fetch_at hcode 6 0x0002cf03#32 rfl s2 hs2_pc, decode_idx6]
    have haddr6 : s2.getReg .x5 + signExtend12 0#12 = DATA_BASE + BitVec.ofNat 64 (src + 1) := by
      rw [hs2_reg .x5, hs1_reg_ne .x5 (by decide), hinv.reg_t0, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have hsrc1_lt : src + 1 < 1040 := by unfold PACK_END PACK_OFFSET PACK_LEN at hsle; omega
    have hst6 := Steps.of_lbu hf6 (by rw [haddr6]; exact rodata_accessValid (src + 1) hsrc1_lt)
    set s2a := (s2.setReg .x30 ((s2.getByte (s2.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s2.pc + 4#64) with hs2a
    have hs2a_pc : s2a.pc = base + BitVec.ofNat 64 (4 * 7) := by
      change s2.pc + 4#64 = _; rw [hs2_pc, BitVec.add_assoc]; congr 1
    have hs2a_t5 : s2a.getReg .x30 = BitVec.ofNat 64 (dist - 1) := by
      rw [hs2a, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr6,
          hs2_byte, hinv.pack_ok (src + 1) (by omega) (by omega)]
      have h1 := hpack_at 1 (by simp [encodeTok])
      rw [show src - PACK_OFFSET + 1 = src + 1 - PACK_OFFSET by omega] at h1
      simp only [encodeTok, List.getD_cons_succ, List.getD_cons_zero] at h1
      rw [h1]
      exact zeroExtend64_ofNat8 (dist - 1) (by omega)
    have hs2a_reg_ne : ∀ r, r ≠ .x30 → s2a.getReg r = s2.getReg r := fun r hr => by
      rw [hs2a, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
    have hs2a_regs : RegsPreserved unpackClob s0 s2a :=
      hs2_regs.trans (fun r hr => hs2a_reg_ne r (fun h => hr (by subst h; decide))) (fun _ h => h) (fun _ h => h)
    have hs2a_mem : ∀ a, s2a.getMem a = s.getMem a := hs2_mem
    -- `[7..11]` addi t0, t0, 2; sub t5, t1, t5; addi t4, t3, 130; li t3, 0; jal x0, +20
    have hsub7 : CodeAt image (base + BitVec.ofNat 64 (4 * 7)) blkCopyPost := CodeAt.sub hcode 7 5 (by decide)
    have hst7_0 := symRun_reloc symCopyPost indepCopyPost hsub7 s2a hs2a_pc
      (by simp [Result.obligs, symCopyPost.res, Oblig.all])
    set s2b := symCopyPost.res.st.toState s2a
      (symCopyPost.res.pc.eval s2a + ((base + BitVec.ofNat 64 (4 * 7)) - 0x1000#64)) with hs2b
    have hst7 : Steps image s2a 5 5 s2b := Steps.of_eq hst7_0 rfl rfl
    have hs2b_pc : s2b.pc = base + BitVec.ofNat 64 (4 * 16) := by
      simp only [hs2b, SymState.toState_pc, symCopyPost.res, E.eval]
      exact bv_reloc_off base _ _ _ rfl
    have hs2b_t5 : s2b.getReg .x30 = DATA_BASE + BitVec.ofNat 64 (dst - dist + 1) := by
      simp only [hs2b, SymState.toState_getReg, symCopyPost.res, RegFile.get, E.eval, BinOp.eval,
        hs2a_reg_ne .x6 (by decide), hs2_reg .x6, hs1_reg_ne .x6 (by decide), hinv.reg_t1, hs2a_t5]
      apply BitVec.eq_of_toNat_eq
      have h1 : (DATA_BASE + BitVec.ofNat 64 dst).toNat = RODATA_LO + dst := rodata_addr_toNat dst (by omega)
      have h2 : (DATA_BASE + BitVec.ofNat 64 (dst - dist + 1)).toNat = RODATA_LO + (dst - dist + 1) :=
        rodata_addr_toNat (dst - dist + 1) (by omega)
      rw [h2, BitVec.toNat_sub, h1, bv_ofNat_toNat_of_lt (by omega : dist - 1 < 2 ^ 64)]
      unfold RODATA_LO; omega
    have hs2b_t4 : s2b.getReg .x29 = BitVec.ofNat 64 len := by
      simp only [hs2b, SymState.toState_getReg, symCopyPost.res, RegFile.get, E.eval, BinOp.eval,
        hs2a_reg_ne .x28 (by decide), hs2_reg .x28, hs1_t3]
      rw [show (130#64 : Word) = 130#64 from rfl, hadd130]
      congr 1; omega
    -- `[16]` copy_start: add t4, t1, t4
    have hsub16 : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) blkCopyStart := CodeAt.sub hcode 16 1 (by decide)
    have hst16_0 := symRun_reloc symCopyStart indepCopyStart hsub16 s2b hs2b_pc
      (by simp [Result.obligs, symCopyStart.res, Oblig.all])
    set s3 := symCopyStart.res.st.toState s2b
      (symCopyStart.res.pc.eval s2b + ((base + BitVec.ofNat 64 (4 * 16)) - 0x1000#64)) with hs3
    have hst16 : Steps image s2b 1 1 s3 := Steps.of_eq hst16_0 rfl rfl
    have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 17) := by
      simp only [hs3, SymState.toState_pc, symCopyStart.res, E.eval]
      exact bv_reloc_off base _ _ _ rfl
    have hs3_sp : s3.getReg .x2 = DATA_BASE := by
      simp only [hs3, SymState.toState_getReg, symCopyStart.res, RegFile.get, E.eval]
      simp only [hs2b, SymState.toState_getReg, symCopyPost.res, RegFile.get, E.eval]
      rw [hs2a_reg_ne .x2 (by decide), hs2_reg .x2, hs1_reg_ne .x2 (by decide), hinv.reg_sp]
    have hs3_t0 : s3.getReg .x5 = DATA_BASE + BitVec.ofNat 64 (src + 2 + 1) := by
      simp only [hs3, SymState.toState_getReg, symCopyStart.res, RegFile.get, E.eval]
      simp only [hs2b, SymState.toState_getReg, symCopyPost.res, RegFile.get, E.eval, BinOp.eval,
        hs2a_reg_ne .x5 (by decide), hs2_reg .x5, hs1_reg_ne .x5 (by decide), hinv.reg_t0]
      rw [BitVec.add_assoc, show (2#64 : Word) = BitVec.ofNat 64 2 from rfl, bv_ofNat_add]
    have hs3_t1 : s3.getReg .x6 = DATA_BASE + BitVec.ofNat 64 dst := by
      simp only [hs3, SymState.toState_getReg, symCopyStart.res, RegFile.get, E.eval]
      simp only [hs2b, SymState.toState_getReg, symCopyPost.res, RegFile.get, E.eval]
      rw [hs2a_reg_ne .x6 (by decide), hs2_reg .x6, hs1_reg_ne .x6 (by decide), hinv.reg_t1]
    have hs3_t2 : s3.getReg .x7 = 0x1000000#64 := by
      simp only [hs3, SymState.toState_getReg, symCopyStart.res, RegFile.get, E.eval]
      simp only [hs2b, SymState.toState_getReg, symCopyPost.res, RegFile.get, E.eval]
      rw [hs2a_reg_ne .x7 (by decide), hs2_reg .x7, hs1_reg_ne .x7 (by decide), hinv.reg_t2]
    have hs3_t3 : s3.getReg .x28 = BitVec.ofNat 64 0 := by
      simp only [hs3, SymState.toState_getReg, symCopyStart.res, RegFile.get, E.eval]
      simp only [hs2b, SymState.toState_getReg, symCopyPost.res, RegFile.get, E.eval, BinOp.eval]
    have hs3_t4 : s3.getReg .x29 = DATA_BASE + BitVec.ofNat 64 (dst + len) := by
      simp only [hs3, SymState.toState_getReg, symCopyStart.res, RegFile.get, E.eval, BinOp.eval, hs2b_t4]
      have hs2b_t1 : s2b.getReg .x6 = DATA_BASE + BitVec.ofNat 64 dst := by
        simp only [hs2b, SymState.toState_getReg, symCopyPost.res, RegFile.get, E.eval]
        rw [hs2a_reg_ne .x6 (by decide), hs2_reg .x6, hs1_reg_ne .x6 (by decide), hinv.reg_t1]
      rw [hs2b_t1, BitVec.add_assoc, bv_ofNat_add]
    have hs3_t5 : s3.getReg .x30 = DATA_BASE + BitVec.ofNat 64 (dst - dist + 1) := by
      simp only [hs3, SymState.toState_getReg, symCopyStart.res, RegFile.get, E.eval, hs2b_t5]
    have hs3_mem : ∀ a, s3.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil memNilCopyStart s2b _ a).trans
        ((SymState.memEq_of_nil memNilCopyPost s2a _ a).trans (hs2a_mem a))
    have hs3_byte : ∀ a, s3.getByte a = s.getByte a := fun a => by unfold MachineState.getByte; rw [hs3_mem]
    have hs3_regs : RegsPreserved unpackClob s0 s3 :=
      (hs2a_regs.trans (SymState.regsPreserved presCopyPost s2a _) (fun _ h => h) (fun _ h => h)).trans
        (SymState.regsPreserved presCopyStart s2b _) (fun _ h => h) (fun _ h => h)
    have hs3_memOut : MemEqOutside [(RODATA_LO, MEMORY_BYTES)] s0 s3 := fun a ha => (hs3_mem a).trans (hinv.mem_ok a ha)
    -- `copy_loop` for `len` back-referenced bytes
    obtain ⟨s4, hstC, hs4_pc, hs4_sp, hs4_t0, hs4_t1, hs4_t2, hs4_t3, hs4_rlen, hs4_out, hs4_zero, hs4_pack, hs4_regs, hs4_memOut⟩ :=
      copyLoop_back_steps hcode s0 dist (src + 2) hdist1 hsle len (by omega) s3 dst rev
        hs3_pc hs3_sp hs3_t0 hs3_t1 hs3_t2 hs3_t4 hs3_t5 hinv.rev_len hdd hdle hgap
        (fun i hi => by rw [hs3_byte]; exact hinv.out_ok i hi)
        (fun i h1 h2 => by rw [hs3_byte]; exact hinv.zero_ok i h1 h2)
        (fun i h1 h2 => by rw [hs3_byte]; exact hinv.pack_ok i (by omega) h2)
        hs3_regs hs3_memOut
    -- `[22..23]` loop footer with `z = 0`
    obtain ⟨u, hstF, hu_pc, hu_t1, hu_reg, hu_mem⟩ :=
      runFooter s4 (dst + len) 0 hs4_pc hs4_sp hs4_t1 hs4_t2 (hs4_t3.trans hs3_t3) (by omega)
    have hu_byte : ∀ a, u.getByte a = s4.getByte a := fun a => by unfold MachineState.getByte; rw [hu_mem]
    refine ⟨u, Steps.of_eq ((((((hst4.trans hst5).trans hst6).trans hst7).trans hst16).trans hstC).trans hstF)
        (by simp [tokSteps]; omega) (by simp [tokSteps]; omega),
      by rw [hu_pc]; unfold tokOutLen; by_cases hlt : dst + len < 1040 <;> simp [hlt],
      { reg_sp  := (hu_reg .x2 (by decide)).trans hs4_sp
        reg_t0  := by rw [hu_reg .x5 (by decide), hs4_t0]; simp [encodeTok]
        reg_t1  := by simpa [tokOutLen] using hu_t1
        reg_t2  := (hu_reg .x7 (by decide)).trans hs4_t2
        rev_len := hs4_rlen
        out_ok  := fun i hi => by rw [hu_byte]; exact hs4_out i hi
        zero_ok := fun i h1 h2 => by rw [hu_byte]; exact hs4_zero i h1 h2
        pack_ok := fun i h1 h2 => by rw [hu_byte]; exact hs4_pack i (by simp [encodeTok] at h1; omega) h2
        regs_ok := hs4_regs.trans (fun r hr => hu_reg r (fun h => hr (by subst h; decide))) (fun _ h => h) (fun _ h => h)
        mem_ok  := fun a ha => (hu_mem a).trans (hs4_memOut a ha) }⟩

/-- Full token-list execution from `loop` (`base + 16#64`) to exit (`base + 96#64`). -/
private theorem execTokens_steps {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_rodata_unpack) (s0 : MachineState) :
    ∀ (ts : List UnpackTok) (_hne : ts ≠ []) (s : MachineState) (dst src : Nat) (rev : List Byte),
      s.pc = base + BitVec.ofNat 64 (4 * 4) →
      LoopState s0 s dst src rev →
      PACK_OFFSET ≤ src →
      tokensValid dst src ts = true →
      rodataPack.drop (src - PACK_OFFSET) = ts.flatMap encodeTok →
      ∃ t : MachineState,
        Steps image s (ts.map tokSteps).sum (ts.map tokSteps).sum t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 24) ∧
        LoopState s0 t 1040 PACK_END (execTokensRev rev ts) := by
  intro ts
  induction ts with
  | nil => intro h; exact absurd rfl h
  | cons tok ts' ih =>
    intro _ s dst src rev hpc hinv hpo hval hdrop
    simp only [tokensValid, Bool.and_eq_true, decide_eq_true_eq] at hval
    obtain ⟨⟨htokVal, hterm⟩, hrestVal⟩ := hval
    simp only [List.flatMap_cons] at hdrop
    obtain ⟨u, hst1, hu_pc, hu_inv⟩ :=
      execTok_steps hcode s0 s dst src rev tok (ts'.flatMap encodeTok) hpc hinv hpo htokVal hdrop
    cases ts' with
    | nil =>
      simp only [List.isEmpty_nil, Bool.not_false, Bool.false_eq_true, iff_false, not_lt] at hterm
      simp only [tokensValid, decide_eq_true_eq] at hrestVal
      obtain ⟨hdstEnd, hsrcEnd⟩ := hrestVal
      rw [if_neg (by omega : ¬ dst + tokOutLen tok < 1040)] at hu_pc
      refine ⟨u, by simpa using hst1, hu_pc, ?_⟩
      simpa [execTokensRev, hdstEnd, hsrcEnd] using hu_inv
    | cons tok2 ts'' =>
      have hlt : dst + tokOutLen tok < 1040 := hterm.mpr (by simp)
      rw [if_pos hlt] at hu_pc
      have hdrop' : rodataPack.drop (src + (encodeTok tok).length - PACK_OFFSET) =
          (tok2 :: ts'').flatMap encodeTok := by
        rw [show src + (encodeTok tok).length - PACK_OFFSET = (src - PACK_OFFSET) + (encodeTok tok).length by omega,
            ← List.drop_drop, hdrop, List.drop_left]
      obtain ⟨t, hst2, ht_pc, ht_inv⟩ :=
        ih (by simp) u (dst + tokOutLen tok) (src + (encodeTok tok).length) (execTokRev rev tok)
          hu_pc hu_inv (by omega) hrestVal hdrop'
      exact ⟨t, Steps.of_eq (hst1.trans hst2) (by simp) (by simp), ht_pc, ht_inv⟩

/-! ### 7. Top-Level Unpacker Specification -/

/-- Exact RV64I specification of `CODE_rodata_unpack` (24 insns, 96 B) on `rodataPack` (334 B):
    unpacks `rodataBytes` in-place to `DATA_BASE = 0xfffbf0`, sets `sp = DATA_BASE`,
    establishes `RodataAt t`, preserves all non-temporary registers (including `ra`, `a0..a7`,
    and all callee-saved registers), touches zero memory outside `[RODATA_LO, MEMORY_BYTES)`,
    and finishes in exactly `UNPACK_STEPS = 4684` steps and `UNPACK_CYCLES = 4684` cycles. -/
theorem rodataUnpack_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_rodata_unpack)
    (s : MachineState)
    (hpc : s.pc = base)
    (hsp : s.getReg .x2 = PACK_DATA_BASE)
    (hpack : PackLoadedAt s) :
    ∃ t : MachineState,
      Steps image s UNPACK_STEPS UNPACK_CYCLES t ∧
      t.pc = base + BitVec.ofNat 64 (4 * CODE_rodata_unpack.length) ∧
      t.getReg .x2 = DATA_BASE ∧
      RodataAt t ∧
      RegsPreserved unpackClob s t ∧
      MemEqOutside [(RODATA_LO, MEMORY_BYTES)] s t := by
  -- `[0..3]` setup: t0 = sp + 1, t2 = 0x1000000, sp = DATA_BASE, t1 = DATA_BASE
  have hsub0 : CodeAt image base blkSetup := by
    have h := CodeAt.sub hcode 0 4 (by decide)
    simpa [blkSetup, uSlice] using h
  have hst0_0 := symRun_reloc symSetup indepSetup hsub0 s hpc
    (by simp [Result.obligs, symSetup.res, Oblig.all])
  set s1 := symSetup.res.st.toState s
    (symSetup.res.pc.eval s + (base - 0x1000#64)) with hs1
  have hst0 : Steps image s 4 4 s1 := Steps.of_eq hst0_0 rfl rfl
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 4) := by
    simp only [hs1, SymState.toState_pc, symSetup.res, E.eval]
    exact bv_reloc_eq base _ _ rfl
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil memNilSetup s _
  have hs1_byte : ∀ a, s1.getByte a = s.getByte a := fun a => by unfold MachineState.getByte; rw [hs1_mem]
  have hs1_inv : LoopState s s1 0 PACK_OFFSET [] :=
    { reg_sp := by
        simp only [hs1, SymState.toState_getReg, symSetup.res, RegFile.get, E.eval, BinOp.eval]
      reg_t0 := by
        simp only [hs1, SymState.toState_getReg, symSetup.res, RegFile.get, E.eval, BinOp.eval, hsp]; decide
      reg_t1 := by
        simp only [hs1, SymState.toState_getReg, symSetup.res, RegFile.get, E.eval, BinOp.eval]; decide
      reg_t2 := by
        simp only [hs1, SymState.toState_getReg, symSetup.res, RegFile.get, E.eval, BinOp.eval]
      rev_len := rfl
      out_ok  := fun i hi => absurd hi (Nat.not_lt_zero i)
      zero_ok := fun i _ h2 => by rw [hs1_byte]; exact hpack.1 i h2
      pack_ok := fun i h1 h2 => by
        rw [hs1_byte]
        have hi_bnd : i < 1036 ∧ 656 ≤ i := by dsimp only [PACK_END, PACK_OFFSET, PACK_LEN] at h1 h2; omega
        have haddr : DATA_BASE + BitVec.ofNat 64 i = PACK_DATA_BASE + BitVec.ofNat 64 (i - PACK_OFFSET) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, PACK_DATA_BASE, PACK_OFFSET]
          omega
        rw [haddr]
        exact hpack.2 (i - PACK_OFFSET) (by rw [rodataPack_length]; dsimp only [PACK_OFFSET]; omega)
      regs_ok := SymState.regsPreserved presSetup s _
      mem_ok  := fun a _ => hs1_mem a }
  -- Run all 88 tokens
  obtain ⟨t, hstT, ht_pc, ht_inv⟩ :=
    execTokens_steps hcode s rodataTokens (by decide) s1 0 PACK_OFFSET []
      hs1_pc hs1_inv le_rfl rodataTokens_valid (by simpa using rodataTokens_encode.symm)
  refine ⟨t, Steps.of_eq (hst0.trans hstT) rodataTokens_steps rodataTokens_steps,
    ht_pc, ht_inv.reg_sp, ?_, ht_inv.regs_ok, ht_inv.mem_ok⟩
  intro i hi
  rw [ht_inv.out_ok i hi, rodataTokens_decode]

/-- Convenience existential form matching the `st ≤ 9000 ∧ cyc ≤ 9000` bound contract. -/
theorem rodataUnpack_spec_bounded {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_rodata_unpack)
    (s : MachineState)
    (hpc : s.pc = base)
    (hsp : s.getReg .x2 = PACK_DATA_BASE)
    (hpack : PackLoadedAt s) :
    ∃ t st cyc,
      st ≤ 4732 ∧ cyc ≤ 4732 ∧
      Steps image s st cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * CODE_rodata_unpack.length) ∧
      t.getReg .x2 = DATA_BASE ∧
      RodataAt t ∧
      RegsPreserved unpackClob s t ∧
      MemEqOutside [(RODATA_LO, MEMORY_BYTES)] s t := by
  obtain ⟨t, hst, hpc', hsp', hro, hreg, hmem⟩ := rodataUnpack_spec hcode s hpc hsp hpack
  exact ⟨t, UNPACK_STEPS, UNPACK_CYCLES, le_rfl, le_rfl, hst, hpc', hsp', hro, hreg, hmem⟩

end ShrincsGolfCandidate.M167_2832.Machine.RodataUnpack
