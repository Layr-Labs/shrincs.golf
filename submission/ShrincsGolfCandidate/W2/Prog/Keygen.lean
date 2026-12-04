import ShrincsGolfCandidate.W2.Asm.Encode
import ShrincsGolfCandidate.W2.Asm.Layout

/-!
# Wave 2 Clean-Room RV64IM Keygen Program (`keygenImage`)

Computes `pk = xmssTreeRoot (layer := 4) (treeIdx := 0) sk (h := 8) (startIdx := 0)`
using a direct left-to-right post-order recursion (`h = 8 .. 0`) with 2-secret PRF2
WOTS+C leaf generation, matching `W2.Spec.keygenTrace` query-for-query (`326,911` compressions).

All memory accesses are 8-byte aligned; `data = []`; total image size is `672` bytes (`168` RV64IM
instructions).
-/

namespace ShrincsGolfCandidate.W2.Prog.Keygen
open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.W2.Asm

/-- Signed 21-bit PC-relative offset from instruction index `fromIdx` to `toIdx`. -/
def rel21 (fromIdx toIdx : Nat) : BitVec 21 :=
  BitVec.ofInt 21 (4 * ((toIdx : Int) - (fromIdx : Int)))

/-- Signed 13-bit PC-relative offset from instruction index `fromIdx` to `toIdx`. -/
def rel13 (fromIdx toIdx : Nat) : BitVec 13 :=
  BitVec.ofInt 13 (4 * ((toIdx : Int) - (fromIdx : Int)))

/-! ### Instruction-index and PC layout of `keygenCode` -/

def IDX_ENTRY      : Nat := 0
def LEN_ENTRY      : Nat := 10

def IDX_XMSS       : Nat := IDX_ENTRY + LEN_ENTRY           -- 10
def LEN_XMSS       : Nat := 43

def IDX_WOTS_LEAF  : Nat := IDX_XMSS + LEN_XMSS             -- 53
def LEN_WOTS_LEAF  : Nat := 85

def IDX_WOTS_CHAIN : Nat := IDX_WOTS_LEAF + LEN_WOTS_LEAF   -- 138
def LEN_WOTS_CHAIN : Nat := 30

def PC_BASE        : Word := 0x1000#64
def pcAt (idx : Nat) : Word := PC_BASE + BitVec.ofNat 64 (4 * idx)

def PC_ENTRY       : Word := pcAt IDX_ENTRY
def PC_XMSS        : Word := pcAt IDX_XMSS
def PC_WOTS_LEAF   : Word := pcAt IDX_WOTS_LEAF
def PC_WOTS_CHAIN  : Word := pcAt IDX_WOTS_CHAIN

/-- Entry point (`IDX_ENTRY = 0`, 10 instructions):
sets `gp = 0x2000`, `s10 = 0x400` (`layer = 4, treeIdx = 0`), calls `procXmssTree(8, 0)`,
stores `pk` at `ADDR_PUBLICKEY = 0x0040`, and halts with status 0. -/
def entryCode : List (BitVec 32) :=
  [ lui  gp 2#20,                             --  0: gp = 0x2000
    addi s10 zero 0x400#12,                   --  1: s10 = layer 4 << 8
    addi a0 zero 8#12,                        --  2: h = 8
    addi a1 zero 0#12,                        --  3: startIdx = 0
    call (rel21 (IDX_ENTRY + 4) IDX_XMSS),    --  4: (a0, a1) = xmssTree(8, 0)
    sd   zero a0 0x40#12,                     --  5: mem[0x40] = pk.lo
    sd   zero a1 0x48#12,                     --  6: mem[0x48] = pk.hi
    addi t0 zero 1#12,                        --  7: HALT
    addi a0 zero 0#12,                        --  8: exit 0 (success)
    ecall ]                                   --  9

/-- Recursive XMSS tree (`IDX_XMSS = 10`, 43 instructions).
Inputs: `a0 = h`, `a1 = startIdx`; invariants: `gp = 0x2000`, `s10 = (treeIdx << 16) | (layer << 8)`.
Returns `(a0, a1) = root`; preserves `sp, gp, s0..s11`. -/
def xmssCode : List (BitVec 32) :=
  [ bne  a0 zero 8#13,                        --  0: if h ≠ 0 goto rec (+2 insns)
    j    (rel21 (IDX_XMSS + 1) IDX_WOTS_LEAF),--  1: tail-call procWotsLeafGen(a1 = startIdx)
    -- rec (index 2):
    addi sp sp (BitVec.ofInt 12 (-48)),       --  2: allocate 48B frame (16B aligned)
    sd   sp ra 0#12,                          --  3
    sd   sp s0 8#12,                          --  4
    sd   sp s1 16#12,                         --  5
    mv   s0 a0,                               --  6: s0 = h
    mv   s1 a1,                               --  7: s1 = startIdx
    addi a0 s0 (BitVec.ofInt 12 (-1)),        --  8: a0 = h - 1 (a1 = startIdx)
    call (rel21 (IDX_XMSS + 9) IDX_XMSS),     --  9: leftRoot = xmssTree(h - 1, startIdx)
    sd   sp a0 24#12,                         -- 10: save leftRoot.lo
    sd   sp a1 32#12,                         -- 11: save leftRoot.hi
    addi a0 s0 (BitVec.ofInt 12 (-1)),        -- 12: a0 = h - 1
    addi t0 zero 1#12,                        -- 13
    sll  t0 t0 a0,                            -- 14: t0 = 1 << (h - 1)
    add  a1 s1 t0,                            -- 15: a1 = startIdx + 2^(h - 1)
    call (rel21 (IDX_XMSS + 16) IDX_XMSS),    -- 16: rightRoot = xmssTree(h - 1, startIdx + 2^(h-1))
    -- qXmssNode (tag = 6):
    ori  t0 s10 6#12,                         -- 17: w0 = s10 | 6
    sd   gp t0 0#12,                          -- 18: HASH_IN[0] = w0
    srl  t1 s1 s0,                            -- 19: nodeIdx = startIdx >> h
    slli t1 t1 16#6,                          -- 20: nodeIdx << 16
    or   t1 t1 s0,                            -- 21: w1 = h | (nodeIdx << 16)
    sd   gp t1 8#12,                          -- 22: HASH_IN[8] = w1
    ld   t0 sp 24#12,                         -- 23: leftRoot.lo
    ld   t1 sp 32#12,                         -- 24: leftRoot.hi
    sd   gp t0 16#12,                         -- 25: HASH_IN[16] = leftRoot.lo
    sd   gp t1 24#12,                         -- 26: HASH_IN[24] = leftRoot.hi
    sd   gp a0 32#12,                         -- 27: HASH_IN[32] = rightRoot.lo
    sd   gp a1 40#12,                         -- 28: HASH_IN[40] = rightRoot.hi
    sd   gp zero 48#12,                       -- 29: HASH_IN[48] = 0
    sd   gp zero 56#12,                       -- 30: HASH_IN[56] = 0
    addi a0 gp 0#12,                          -- 31: src = HASH_IN
    addi a1 zero 64#12,                       -- 32: len = 64
    addi a2 gp 0x180#12,                      -- 33: dst = HASH_OUT
    addi t0 zero 0#12,                        -- 34: HASH
    ecall,                                    -- 35
    ld   a0 gp 0x180#12,                      -- 36: parent.lo
    ld   a1 gp 0x188#12,                      -- 37: parent.hi
    ld   ra sp 0#12,                          -- 38
    ld   s0 sp 8#12,                          -- 39
    ld   s1 sp 16#12,                         -- 40
    addi sp sp 48#12,                         -- 41: free frame
    ret ]                                     -- 42

/-- WOTS+C leaf public-key generation (`IDX_WOTS_LEAF = 53`, 85 instructions).
Input: `a1 = leafIdx`; invariants: `gp = 0x2000`, `s10 = (treeIdx << 16) | (layer << 8)`.
Returns `(a0, a1) = leafPk`; preserves `sp, gp, s0..s11`. -/
def wotsLeafCode : List (BitVec 32) :=
  [ addi sp sp (BitVec.ofInt 12 (-32)),       --  0: allocate 32B frame
    sd   sp ra 0#12,                          --  1
    sd   sp s0 8#12,                          --  2
    sd   sp s1 16#12,                         --  3
    sd   sp s2 24#12,                         --  4
    mv   s0 a1,                               --  5: s0 = leafIdx
    addi s1 zero 0#12,                        --  6: s1 = pairIdx = 0
    addi s2 zero 10#12,                       --  7: s2 = 10
    -- pairLoop (index 8):
    beq  s1 s2 (rel13 8 54),                  --  8: if pairIdx == 10 goto pairDone (index 54)
    -- qPrf2Wots (tag = 3):
    ori  t0 s10 3#12,                         --  9
    sd   gp t0 0#12,                          -- 10: HASH_IN[0] = w0
    slli t1 s1 16#6,                          -- 11
    or   t1 t1 s0,                            -- 12: w1 = leafIdx | (pairIdx << 16)
    sd   gp t1 8#12,                          -- 13: HASH_IN[8] = w1
    ld   t0 zero 0x20#12,                     -- 14: sk[0..8)
    sd   gp t0 16#12,                         -- 15
    ld   t0 zero 0x28#12,                     -- 16: sk[8..16)
    sd   gp t0 24#12,                         -- 17
    ld   t0 zero 0x30#12,                     -- 18: sk[16..24)
    sd   gp t0 32#12,                         -- 19
    ld   t0 zero 0x38#12,                     -- 20: sk[24..32)
    sd   gp t0 40#12,                         -- 21
    sd   gp zero 48#12,                       -- 22
    sd   gp zero 56#12,                       -- 23
    addi a0 gp 0#12,                          -- 24
    addi a1 zero 64#12,                       -- 25
    addi a2 gp 0x180#12,                      -- 26
    addi t0 zero 0#12,                        -- 27
    ecall,                                    -- 28: HASH_OUT = s0 || s1
    -- save s1 to AUX_NODE (gp + 0x1E0):
    ld   t0 gp 0x190#12,                      -- 29
    sd   gp t0 0x1E0#12,                      -- 30
    ld   t0 gp 0x198#12,                      -- 31
    sd   gp t0 0x1E8#12,                      -- 32
    -- chain c0 = 2 * pairIdx:
    mv   a0 s0,                               -- 33: leafIdx
    slli a1 s1 1#6,                           -- 34: c0 = 2 * pairIdx
    ld   a2 gp 0x180#12,                      -- 35: s0.lo
    ld   a3 gp 0x188#12,                      -- 36: s0.hi
    call (rel21 (IDX_WOTS_LEAF + 37) IDX_WOTS_CHAIN), -- 37: (a0, a1) = ep0
    slli t0 s1 5#6,                           -- 38: 32 * pairIdx
    add  t0 t0 gp,                            -- 39
    sd   t0 a0 0x280#12,                      -- 40: WOTS_PK[c0].lo
    sd   t0 a1 0x288#12,                      -- 41: WOTS_PK[c0].hi
    -- chain c1 = 2 * pairIdx + 1:
    mv   a0 s0,                               -- 42: leafIdx
    slli a1 s1 1#6,                           -- 43
    addi a1 a1 1#12,                          -- 44: c1 = 2 * pairIdx + 1
    ld   a2 gp 0x1E0#12,                      -- 45: s1.lo
    ld   a3 gp 0x1E8#12,                      -- 46: s1.hi
    call (rel21 (IDX_WOTS_LEAF + 47) IDX_WOTS_CHAIN), -- 47: (a0, a1) = ep1
    slli t0 s1 5#6,                           -- 48
    add  t0 t0 gp,                            -- 49
    sd   t0 a0 0x290#12,                      -- 50: WOTS_PK[c1].lo
    sd   t0 a1 0x298#12,                      -- 51: WOTS_PK[c1].hi
    addi s1 s1 1#12,                          -- 52: pairIdx += 1
    j    (rel21 53 8),                        -- 53: loop back to pairLoop (index 8)
    -- pairDone (index 54):
    -- qWotsPk (tag = 5, 6 blocks = 384 bytes):
    ori  t0 s10 5#12,                         -- 54
    sd   gp t0 0#12,                          -- 55: HASH_IN[0] = w0
    sd   gp s0 8#12,                          -- 56: HASH_IN[8] = leafIdx
    addi t1 gp 0x280#12,                      -- 57: src = WOTS_PK
    addi t2 gp 0x10#12,                       -- 58: dst = HASH_IN + 16
    addi t3 zero 40#12,                       -- 59: 40 words (320 B)
    -- cpLoop (index 60):
    ld   t0 t1 0#12,                          -- 60
    sd   t2 t0 0#12,                          -- 61
    addi t1 t1 8#12,                          -- 62
    addi t2 t2 8#12,                          -- 63
    addi t3 t3 (BitVec.ofInt 12 (-1)),        -- 64
    bne  t3 zero (rel13 65 60),               -- 65: loop back to cpLoop (index 60)
    -- zero tail 48 bytes (6 words: HASH_IN + 336..376 = 0x150..0x178):
    sd   gp zero 0x150#12,                    -- 66
    sd   gp zero 0x158#12,                    -- 67
    sd   gp zero 0x160#12,                    -- 68
    sd   gp zero 0x168#12,                    -- 69
    sd   gp zero 0x170#12,                    -- 70
    sd   gp zero 0x178#12,                    -- 71
    addi a0 gp 0#12,                          -- 72
    addi a1 zero 384#12,                      -- 73: len = 384 (6 blocks)
    addi a2 gp 0x180#12,                      -- 74
    addi t0 zero 0#12,                        -- 75
    ecall,                                    -- 76
    ld   a0 gp 0x180#12,                      -- 77: leafPk.lo
    ld   a1 gp 0x188#12,                      -- 78: leafPk.hi
    ld   ra sp 0#12,                          -- 79
    ld   s0 sp 8#12,                          -- 80
    ld   s1 sp 16#12,                         -- 81
    ld   s2 sp 24#12,                         -- 82
    addi sp sp 32#12,                         -- 83
    ret ]                                     -- 84

/-- Leaf 63-step WOTS+C chain (`IDX_WOTS_CHAIN = 138`, 30 instructions).
Inputs: `a0 = leafIdx`, `a1 = chainIdx`, `a2 = node.lo`, `a3 = node.hi`.
Returns `(a0, a1) = endpoint`; preserves `sp, gp, s0..s11`. -/
def wotsChainCode : List (BitVec 32) :=
  [ ori  t0 s10 4#12,                         --  0: w0 = s10 | 4
    sd   gp t0 0#12,                          --  1: HASH_IN[0] = w0
    slli t1 a1 16#6,                          --  2
    or   t1 t1 a0,                            --  3: t1 = leafIdx | (chainIdx << 16)
    sd   gp a2 16#12,                         --  4: HASH_IN[16] = node.lo
    sd   gp a3 24#12,                         --  5: HASH_IN[24] = node.hi
    sd   gp zero 32#12,                       --  6
    sd   gp zero 40#12,                       --  7
    sd   gp zero 48#12,                       --  8
    sd   gp zero 56#12,                       --  9
    addi t2 zero 0#12,                        -- 10: step = 0
    addi t3 zero 63#12,                       -- 11: limit = 63
    -- chainLoop (index 12):
    beq  t2 t3 (rel13 12 27),                 -- 12: if step == 63 goto chainDone (index 27)
    slli t4 t2 32#6,                          -- 13
    or   t4 t4 t1,                            -- 14: w1 = leafIdx | (chainIdx << 16) | (step << 32)
    sd   gp t4 8#12,                          -- 15: HASH_IN[8] = w1
    addi a0 gp 0#12,                          -- 16
    addi a1 zero 64#12,                       -- 17
    addi a2 gp 0x180#12,                      -- 18
    addi t0 zero 0#12,                        -- 19
    ecall,                                    -- 20: HASH
    ld   t4 gp 0x180#12,                      -- 21
    ld   t5 gp 0x188#12,                      -- 22
    sd   gp t4 16#12,                         -- 23
    sd   gp t5 24#12,                         -- 24
    addi t2 t2 1#12,                          -- 25: step += 1
    j    (rel21 26 12),                       -- 26: loop back to chainLoop (index 12)
    -- chainDone (index 27):
    ld   a0 gp 16#12,                         -- 27
    ld   a1 gp 24#12,                         -- 28
    ret ]                                     -- 29

def keygenCode : List (BitVec 32) :=
  entryCode ++ xmssCode ++ wotsLeafCode ++ wotsChainCode

def keygenImage : Image := ⟨keygenCode, []⟩

theorem entryCode_length : entryCode.length = LEN_ENTRY := rfl
theorem xmssCode_length : xmssCode.length = LEN_XMSS := rfl
theorem wotsLeafCode_length : wotsLeafCode.length = LEN_WOTS_LEAF := rfl
theorem wotsChainCode_length : wotsChainCode.length = LEN_WOTS_CHAIN := rfl

theorem keygenCode_length : keygenCode.length = 168 := by
  simp only [keygenCode, List.length_append, entryCode_length, xmssCode_length,
    wotsLeafCode_length, wotsChainCode_length]
  rfl

theorem keygenImage_byteSize : keygenImage.byteSize = 672 := by
  simp [Image.byteSize, keygenImage, keygenCode_length]

theorem keygenImage_valid : keygenImage.Valid W2_SIZES W2_LAYOUT :=
  W2_image_valid keygenImage rfl (by dsimp only [keygenImage]; rw [keygenCode_length]; decide)

end ShrincsGolfCandidate.W2.Prog.Keygen

#print axioms ShrincsGolfCandidate.W2.Prog.Keygen.keygenImage_valid
