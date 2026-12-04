import ShrincsGolf.Riscv
import ShrincsGolf.Parameters

/-!
# Wave 3 Frozen Memory Map, Buffer Layout, and Calling Convention (`B2`, `S = 3,939 B`)

Shared layout contract for Wave 3 (`B2`: `S = 3,939 B`, `CPORS+FP`, `c = 2, B = 0, a = 17, k = 9, m_max = 92`,
`WOTS_TARGET_SUM = 670`) across Owners A (`Keygen`, `Sign`), B (`Spec`, `Honest`), and C (`Common`, `Verify`).

## Signature Wire Layout (`S = 3,939 B`, starting at `ADDR_SIGNATURE = 0x0080`)
All 245 16-byte nodes / `R_lo` are 16-byte aligned (`ld`/`sd` only!):
- `0 .. 16` (`0x0080 .. 0x0090`): `R_lo` (16 B: low 128 bits of 132-bit `R`)
- `16 .. 1632` (`0x0090 .. 0x06E0`): CPORS (`1,616 B = 101 × 16 B`, `B = 0`, single height-17 tree):
  - `16 .. 160` (`0x0090 .. 0x0120`): `9` sorted chain values (`9 × 16 = 144 B`)
  - `160 .. 1632` (`0x0120 .. 0x06E0`): `92` Octopus auth slots (`92 × 16 = 1,472 B`, unused tail all-zero)
- `1632 .. 3920` (`0x06E0 .. 0x0FD0`): Hypertree nodes (`2,288 B = 143 × 16 B`, layers `(9,9,9,8,8)`)
- `3920 .. 3939` (`0x0FD0 .. 0x0FE3`): `19 B` tail:
  - `3920 .. 3924` (`0x0FD0 .. 0x0FD4`): `rhc` (`4 B` LE: `(R_hi4 & 0xF) | (ctr << 4)`)
  - `3924 .. 3939` (`0x0FD4 .. 0x0FE3`): `wotsCtr[0..4]` (`5 × 3 B = 15 B`)

## Address Space (`0x000000 .. 0x1000000`, 16 MiB, `image.data = []`)
- `[0x000000 .. 0x000020)` : `message` (32 B, 16-byte aligned)
- `[0x000020 .. 0x000040)` : `secretKey` (32 B, 16-byte aligned)
- `[0x000040 .. 0x000050)` : `publicKey` (16 B, 16-byte aligned)
- `[0x000080 .. 0x000FE3)` : `signature` (3,939 B, 16-byte aligned; word-padded to `0x000FE8`)
- `[0x002000 .. 0x002800)` : `SCRATCH` (`gp = 0x2000`, all slots reachable via `off(gp)` with `0 ≤ off < 0x800`)
  - `gp + 0x000` (`0x2000`, 384 B): `HASH_IN` (6 × 64B blocks, 64-byte aligned)
  - `gp + 0x180` (`0x2180`,  32 B): `HASH_OUT` (32-byte aligned)
  - `gp + 0x1A0` (`0x21A0`,  32 B): `CUR_NODE` (current 16B/32B node accumulator)
  - `gp + 0x1C0` (`0x21C0`,  32 B): `DIGEST` (`H_msg` or `digestC` 32B digest)
  - `gp + 0x1E0` (`0x21E0`,  32 B): `AUX_NODE` (auxiliary 16B/32B buffer)
  - `gp + 0x200` (`0x2200`, 128 B): `OCT_IDX` (up to 16 × 8B active CPORS packed `(idx << 1) | h`)
  - `gp + 0x280` (`0x2280`, 320 B): `WOTS_PK` (20 × 16B WOTS chain endpoints)
  - `gp + 0x3C0` (`0x23C0`,  64 B): `FRAME_TMP` (1-block aligned scratch frame)
  - `gp + 0x400` (`0x2400`,  32 B): `WOTS_DIGITS` (20 unpacked 6-bit WOTS digits)
  - `gp + 0x420` (`0x2420`, 256 B): `OCT_NODES` (up to 16 × 16B active Octopus nodes, 16-byte aligned)
  - `gp + 0x520` (`0x2520`, 128 B): `OCT_AUX` (up to 16 × 8B active Octopus indices, 8-byte aligned)
- `[0x003000 .. 0x100000)` : `SIGN_SCRATCH` (exclusive to Keygen/Sign TreeHash & caches)
- `[0xF00000 .. 0x1000000)` : runtime call stack (`sp` starts at `dataBase = 0x1000000`, grows down)
-/

namespace ShrincsGolfCandidate.W3.Asm
open ShrincsGolf ShrincsGolf.Riscv

/-! ### Wave 3 (`B2`) sizes and I/O layout -/

def W3_SIG_BYTES : Nat := 3939

def W3_SIZES : Sizes := ⟨W3_SIG_BYTES⟩

def ADDR_MESSAGE   : Nat := 0x0000
def ADDR_SECRETKEY : Nat := 0x0020
def ADDR_PUBLICKEY : Nat := 0x0040
def ADDR_SIGNATURE : Nat := 0x0080

def W3_LAYOUT : Layout where
  message   := ADDR_MESSAGE
  secretKey := ADDR_SECRETKEY
  publicKey := ADDR_PUBLICKEY
  signature := ADDR_SIGNATURE

/-! ### Signature wire offsets (relative to `ADDR_SIGNATURE = 0x0080`) -/

def SIG_OFF_R_LO         : Nat := 0
def SIG_OFF_CPORS        : Nat := 16
def SIG_OFF_CPORS_CHAINS : Nat := 16
def SIG_OFF_CPORS_OCT    : Nat := 160
def SIG_OFF_HT_NODES     : Nat := 1632
def SIG_OFF_TAIL         : Nat := 3920
def SIG_OFF_RHI_CTR      : Nat := 3920
def SIG_OFF_WOTS_CTR     : Nat := 3924

/-! ### Frozen scratchpad offsets relative to `gp = SCRATCH_BASE` -/

def SCRATCH_BASE        : Nat := 0x2000
def OFF_HASH_IN         : Nat := 0x000
def OFF_HASH_OUT        : Nat := 0x180
def OFF_CUR_NODE        : Nat := 0x1A0
def OFF_DIGEST          : Nat := 0x1C0
def OFF_AUX_NODE        : Nat := 0x1E0
def OFF_OCT_IDX         : Nat := 0x200
def OFF_WOTS_PK         : Nat := 0x280
def OFF_FRAME_TMP       : Nat := 0x3C0
def OFF_WOTS_DIGITS     : Nat := 0x400
def OFF_OCT_NODES       : Nat := 0x420
def OFF_OCT_AUX         : Nat := 0x520

def ADDR_HASH_IN        : Nat := SCRATCH_BASE + OFF_HASH_IN
def ADDR_HASH_OUT       : Nat := SCRATCH_BASE + OFF_HASH_OUT
def ADDR_CUR_NODE       : Nat := SCRATCH_BASE + OFF_CUR_NODE
def ADDR_DIGEST         : Nat := SCRATCH_BASE + OFF_DIGEST
def ADDR_AUX_NODE       : Nat := SCRATCH_BASE + OFF_AUX_NODE
def ADDR_OCT_IDX        : Nat := SCRATCH_BASE + OFF_OCT_IDX
def ADDR_WOTS_PK        : Nat := SCRATCH_BASE + OFF_WOTS_PK
def ADDR_FRAME_TMP      : Nat := SCRATCH_BASE + OFF_FRAME_TMP
def ADDR_WOTS_DIGITS    : Nat := SCRATCH_BASE + OFF_WOTS_DIGITS
def ADDR_OCT_NODES      : Nat := SCRATCH_BASE + OFF_OCT_NODES
def ADDR_OCT_AUX        : Nat := SCRATCH_BASE + OFF_OCT_AUX

def SCRATCH_END         : Nat := 0x2800
def SIGN_SCRATCH_BASE   : Nat := 0x3000
def SIGN_SCRATCH_END    : Nat := 0x100000
def STACK_LIMIT         : Nat := 0xF00000
def STACK_TOP           : Nat := MEMORY_BYTES

/-! ### Admission & layout validity proofs -/

theorem W3_sizes_valid : W3_SIZES.Valid := by
  decide

theorem dataBase_of_data_nil (image : Image) (h : image.data = []) :
    dataBase image = MEMORY_BYTES := by
  simp [dataBase, h, MEMORY_BYTES]

theorem W3_layout_valid (image : Image) (hdata : image.data = []) :
    LayoutValid W3_LAYOUT W3_SIZES image := by
  have hdb : dataBase image = MEMORY_BYTES := dataBase_of_data_nil image hdata
  unfold LayoutValid layoutBuffers DisjointBuffers W3_LAYOUT W3_SIZES
  rw [hdb]
  simp [ADDR_MESSAGE, ADDR_SECRETKEY, ADDR_PUBLICKEY, ADDR_SIGNATURE, W3_SIG_BYTES, MEMORY_BYTES]

theorem W3_image_valid (image : Image) (hdata : image.data = [])
    (hsize : 4 * image.code.length < MAX_PROGRAM_BYTES) :
    image.Valid W3_SIZES W3_LAYOUT := by
  refine ⟨?_, W3_layout_valid image hdata⟩
  simpa [Image.byteSize, hdata] using hsize

/-! ### Scratchpad & wire alignment facts -/

theorem sig_sections_aligned_16 :
    (ADDR_SIGNATURE + SIG_OFF_R_LO) % 16 = 0 ∧
    (ADDR_SIGNATURE + SIG_OFF_CPORS_CHAINS) % 16 = 0 ∧
    (ADDR_SIGNATURE + SIG_OFF_CPORS_OCT) % 16 = 0 ∧
    (ADDR_SIGNATURE + SIG_OFF_HT_NODES) % 16 = 0 ∧
    (ADDR_SIGNATURE + SIG_OFF_TAIL) % 16 = 0 ∧
    SIG_OFF_TAIL + 19 = W3_SIG_BYTES := by
  decide

theorem scratch_aligned_8 :
    ADDR_HASH_IN % 8 = 0 ∧ ADDR_HASH_OUT % 8 = 0 ∧ ADDR_CUR_NODE % 8 = 0 ∧
    ADDR_DIGEST % 8 = 0 ∧ ADDR_AUX_NODE % 8 = 0 ∧ ADDR_OCT_IDX % 8 = 0 ∧
    ADDR_WOTS_PK % 8 = 0 ∧ ADDR_FRAME_TMP % 8 = 0 ∧ ADDR_WOTS_DIGITS % 8 = 0 ∧
    ADDR_OCT_NODES % 16 = 0 ∧ ADDR_OCT_AUX % 8 = 0 := by
  decide

theorem io_below_scratch :
    ADDR_SIGNATURE + W3_SIG_BYTES + 8 ≤ SCRATCH_BASE := by
  decide

theorem scratch_below_sign :
    SCRATCH_END ≤ SIGN_SCRATCH_BASE ∧ SIGN_SCRATCH_END ≤ STACK_LIMIT ∧
    STACK_LIMIT ≤ MEMORY_BYTES := by
  decide

end ShrincsGolfCandidate.W3.Asm

#print axioms ShrincsGolfCandidate.W3.Asm.W3_image_valid
