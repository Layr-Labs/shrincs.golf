import ShrincsGolf.Riscv
import ShrincsGolf.Parameters

/-!
# Wave 2 Frozen Memory Map, Buffer Layout, and Calling Convention

Shared layout contract for Wave 2 (`S = 4,243 B`) across Owners A (`Keygen`, `Sign`),
B (`Spec`, `Honest`), and C (`Common`, `Verify`).

## Address Space (`0x000000 .. 0x1000000`, 16 MiB, `image.data = []`)
- `[0x000000 .. 0x000020)` : `message` (32 B, 16-byte aligned)
- `[0x000020 .. 0x000040)` : `secretKey` (32 B, 16-byte aligned)
- `[0x000040 .. 0x000050)` : `publicKey` (16 B, 16-byte aligned)
- `[0x000080 .. 0x001114)` : `signature` (4,243 B, 16-byte aligned; word-padded to `0x001118`)
- `[0x002000 .. 0x002800)` : `SCRATCH` (`gp = 0x2000`, all slots reachable via 12-bit offset `off(gp)`)
  - `gp + 0x000` (`0x2000`, 384 B): `HASH_IN` (6 × 64B blocks, 64-byte aligned)
  - `gp + 0x180` (`0x2180`,  32 B): `HASH_OUT` (32-byte aligned)
  - `gp + 0x1A0` (`0x21A0`,  32 B): `CUR_NODE` (current 16B/32B node accumulator)
  - `gp + 0x1C0` (`0x21C0`,  32 B): `DIGEST` (`H_msg` or `digestC` 32B digest)
  - `gp + 0x1E0` (`0x21E0`,  32 B): `AUX_NODE` (auxiliary 16B/32B buffer)
  - `gp + 0x200` (`0x2200`, 128 B): `FORS_ROOTS` (8 × 16B FORS roots)
  - `gp + 0x280` (`0x2280`, 320 B): `WOTS_PK` (20 × 16B WOTS chain endpoints)
  - `gp + 0x3C0` (`0x23C0`,  64 B): `FRAME_TMP` (1-block aligned scratch frame)
  - `gp + 0x400` (`0x2400`,  32 B): `WOTS_DIGITS` (20 unpacked 6-bit WOTS digits)
  - `gp + 0x420 .. 0x800` (992 B): reserved scratch inside `gp + imm12`
- `[0x003000 .. 0x100000)` : `SIGN_SCRATCH` (exclusive to Keygen/Sign TreeHash & caches)
- `[0xF00000 .. 0x1000000)` : runtime call stack (`sp` starts at `dataBase = 0x1000000`, grows down)

## Calling Convention
- `gp` (`x3`): holds constant `SCRATCH_BASE = 0x2000` (initialized once at program entry).
- `sp` (`x2`): stack pointer, 16-byte aligned, callee-saved.
- `s0..s11`: callee-saved.
- `a0..a7`: arguments / return values (`a0`, `a1`), caller-saved.
- `t0..t6`, `ra`: caller-saved temporaries.
- Leaf memory utilities (`memcpyBytes`, `memcpyWords`, `zeroWords`, `memeqWords`) clobber
  only `{a0, a1, a2, t0, t1}` (see per-procedure contracts) and never touch `sp`, `gp`, or `s0..s11`.
-/

namespace ShrincsGolfCandidate.W2.Asm
open ShrincsGolf ShrincsGolf.Riscv

/-! ### Wave 2 sizes and I/O layout -/

def W2_SIG_BYTES : Nat := 3987

def W2_SIZES : Sizes := ⟨W2_SIG_BYTES⟩

def ADDR_MESSAGE   : Nat := 0x0000
def ADDR_SECRETKEY : Nat := 0x0020
def ADDR_PUBLICKEY : Nat := 0x0040
def ADDR_SIGNATURE : Nat := 0x0080

def W2_LAYOUT : Layout where
  message   := ADDR_MESSAGE
  secretKey := ADDR_SECRETKEY
  publicKey := ADDR_PUBLICKEY
  signature := ADDR_SIGNATURE

/-! ### Frozen scratchpad offsets relative to `gp = SCRATCH_BASE` -/

def SCRATCH_BASE        : Nat := 0x2000
def OFF_HASH_IN         : Nat := 0x000
def OFF_HASH_OUT        : Nat := 0x180
def OFF_CUR_NODE        : Nat := 0x1A0
def OFF_DIGEST          : Nat := 0x1C0
def OFF_AUX_NODE        : Nat := 0x1E0
def OFF_FORS_ROOTS      : Nat := 0x200
def OFF_WOTS_PK         : Nat := 0x280
def OFF_FRAME_TMP       : Nat := 0x3C0
def OFF_WOTS_DIGITS     : Nat := 0x400
def OFF_PORS_IDXS       : Nat := 0x420
def OFF_PORS_VALS       : Nat := 0x480

def ADDR_HASH_IN        : Nat := SCRATCH_BASE + OFF_HASH_IN
def ADDR_HASH_OUT       : Nat := SCRATCH_BASE + OFF_HASH_OUT
def ADDR_CUR_NODE       : Nat := SCRATCH_BASE + OFF_CUR_NODE
def ADDR_DIGEST         : Nat := SCRATCH_BASE + OFF_DIGEST
def ADDR_AUX_NODE       : Nat := SCRATCH_BASE + OFF_AUX_NODE
def ADDR_FORS_ROOTS     : Nat := SCRATCH_BASE + OFF_FORS_ROOTS
def ADDR_WOTS_PK        : Nat := SCRATCH_BASE + OFF_WOTS_PK
def ADDR_FRAME_TMP      : Nat := SCRATCH_BASE + OFF_FRAME_TMP
def ADDR_WOTS_DIGITS    : Nat := SCRATCH_BASE + OFF_WOTS_DIGITS
def ADDR_PORS_IDXS      : Nat := SCRATCH_BASE + OFF_PORS_IDXS
def ADDR_PORS_VALS      : Nat := SCRATCH_BASE + OFF_PORS_VALS

def SCRATCH_END         : Nat := 0x2800
def SIGN_SCRATCH_BASE   : Nat := 0x3000
def PORS_BUF_BASE       : Nat := 0x200000
def SIGN_SCRATCH_END    : Nat := 0x500000
def STACK_LIMIT         : Nat := 0xF00000
def STACK_TOP           : Nat := MEMORY_BYTES

/-! ### Admission & layout validity proofs -/

theorem W2_sizes_valid : W2_SIZES.Valid := by
  decide

theorem dataBase_of_data_nil (image : Image) (h : image.data = []) :
    dataBase image = MEMORY_BYTES := by
  simp [dataBase, h, MEMORY_BYTES]

theorem W2_layout_valid (image : Image) (hdata : image.data = []) :
    LayoutValid W2_LAYOUT W2_SIZES image := by
  have hdb : dataBase image = MEMORY_BYTES := dataBase_of_data_nil image hdata
  unfold LayoutValid layoutBuffers DisjointBuffers W2_LAYOUT W2_SIZES
  rw [hdb]
  simp [ADDR_MESSAGE, ADDR_SECRETKEY, ADDR_PUBLICKEY, ADDR_SIGNATURE, W2_SIG_BYTES, MEMORY_BYTES]

theorem W2_image_valid (image : Image) (hdata : image.data = [])
    (hsize : 4 * image.code.length < MAX_PROGRAM_BYTES) :
    image.Valid W2_SIZES W2_LAYOUT := by
  refine ⟨?_, W2_layout_valid image hdata⟩
  simpa [Image.byteSize, hdata] using hsize

/-! ### Scratchpad bounds & alignment facts -/

theorem scratch_aligned_8 :
    ADDR_HASH_IN % 8 = 0 ∧ ADDR_HASH_OUT % 8 = 0 ∧ ADDR_CUR_NODE % 8 = 0 ∧
    ADDR_DIGEST % 8 = 0 ∧ ADDR_AUX_NODE % 8 = 0 ∧ ADDR_FORS_ROOTS % 8 = 0 ∧
    ADDR_WOTS_PK % 8 = 0 ∧ ADDR_FRAME_TMP % 8 = 0 ∧ ADDR_WOTS_DIGITS % 8 = 0 := by
  decide

theorem io_below_scratch :
    ADDR_SIGNATURE + W2_SIG_BYTES + 4 ≤ SCRATCH_BASE := by
  decide

theorem scratch_below_sign :
    SCRATCH_END ≤ SIGN_SCRATCH_BASE ∧ SIGN_SCRATCH_END ≤ STACK_LIMIT ∧
    STACK_LIMIT ≤ MEMORY_BYTES := by
  decide

end ShrincsGolfCandidate.W2.Asm

#print axioms ShrincsGolfCandidate.W2.Asm.W2_image_valid
