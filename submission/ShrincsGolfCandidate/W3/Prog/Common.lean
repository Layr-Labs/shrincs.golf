import ShrincsGolfCandidate.W3.Asm.MemUtil

/-!
# Wave 3 Shared Parameter-Invariant Position-Independent RV64IM Leaf Procedures

All procedures in this module are 100% position-independent, stack-free leaf routines
that assume `gp = SCRATCH_BASE = 0x2000` and preserve `gp`, `sp`, `ra`, and `s0..s11`.
They are shared by Verify and available for direct reuse in Keygen and Sign.

1. `procChain` (31 insns / 124 B):
   Executes `a0` hash-chain steps in-place on `CUR_NODE` (`0x1A0(gp)`), with
   `a1 = hdrW0`, `a2 = hdrW1`, and `a3 = stepInc` (`1 <<< 32` for WOTS, `1 <<< 16` for CPORS).
   Clobbers `{a0, a1, a2, t0, t1, t2, t3, t4}`.
   Cycles: `2` if `steps = 0`, else `18 + 142 * steps`.

2. `procMerkleClimb` (45 insns / 180 B):
   Climbs `a0` aligned Merkle auth-path levels in-place on `CUR_NODE` (`0x1A0(gp)`) using
   `a1 = hdrW0`, `a2 = startIdx`, 8B-aligned `a3 = authPtr`, and `a4 = startHeight`
   (`1` for XMSS layers, `a + 1` for CPORS bucket climb).
   Clobbers `{a0, a1, a2, t0, t1, t2, t3, t4, t5, t6}`.
   Cycles: `2` if `rem = 0`, else `10 + 159 * rem`.

3. `procSortWords` (20 insns / 80 B):
   In-place unsigned 64-bit insertion sort of `a1` aligned words at `a0`.
   Clobbers `{t0, t1, t2, t3, t4, t5}`. Preserves `a0`, `a1`, and memory outside `[a0, a0 + 8*a1)`.

4. `procOctCount` (47 insns / 188 B):
   Given `a0 = k` (`≥ 1`) sorted packed words `(idx << a2) | h` in `OCT_IDX` (`0x200(gp)`),
   checks strict distinctness of `idx = w >>> a2` and simulates `a1 = a` levels of Octopus
   compaction in `OCT_AUX` (`0x520(gp)`), returning `a0 = 0x7FF` on duplicate else `a0 = m`.
   Clobbers `{a0, t0, t1, t2, t3, t4, t5, t6}`. Preserves `OCT_IDX` and memory outside `OCT_AUX`.

5. `procWotsDigestUnpack (targetSum : Nat)` (30 insns / 120 B):
   Checks `wotsDigestGood` (with sum `targetSum < 2048`) on `HASH_OUT` (`0x180(gp)`),
   returning `a0 = 1` (and unpacking the 20 6-bit digits into `WOTS_DIGITS` `0x400(gp)`)
   or `a0 = 0`. Clobbers `{a0, t0, t1, t2, t3, t4, t5}`.
-/

namespace ShrincsGolfCandidate.W3.Prog
open ShrincsGolfCandidate.W3.Asm

/-- `procChain` (31 insns / 124 B): unified WOTS/CPORS hash-chain evaluation on `CUR_NODE`. -/
def procChain : List (BitVec 32) :=
  [ beq  a0 zero 120#13,        -- 0  (+0):   if steps == 0 -> insn 30 (+120: ret)
    mv   t1 a0,                 -- 1  (+4):   t1 := rem
    sd   gp a1 0#12,            -- 2  (+8):   HASH_IN[0] := hdrW0
    mv   t2 a2,                 -- 3  (+12):  t2 := hdrW1
    mv   t3 a3,                 -- 4  (+16):  t3 := stepInc
    sd   gp zero 32#12,         -- 5  (+20):  zero HASH_IN[32..64)
    sd   gp zero 40#12,         -- 6  (+24)
    sd   gp zero 48#12,         -- 7  (+28)
    sd   gp zero 56#12,         -- 8  (+32)
    ld   t4 gp 0x1A0#12,        -- 9  (+36):  copy CUR_NODE -> HASH_IN[16..32)
    sd   gp t4 16#12,           -- 10 (+40)
    ld   t4 gp 0x1A8#12,        -- 11 (+44)
    sd   gp t4 24#12,           -- 12 (+48)
    sd   gp t2 8#12 ] ++        -- 13 (+52):  loop: HASH_IN[8] := hdrW1
  hashScratch 0#12 64#12 0x180#12 ++ -- 14..18 (+56..+72): 1-block HASH -> HASH_OUT
  [ ld   t4 gp 0x180#12,        -- 19 (+76):  copy HASH_OUT[0..16) -> HASH_IN[16..32)
    sd   gp t4 16#12,           -- 20 (+80)
    ld   t4 gp 0x188#12,        -- 21 (+84)
    sd   gp t4 24#12,           -- 22 (+88)
    add  t2 t2 t3,              -- 23 (+92):  hdrW1 += stepInc
    addi t1 t1 0xFFF#12,        -- 24 (+96):  rem -= 1
    bne  t1 zero 0x1FD0#13,     -- 25 (+100): branch -48 -> +52 (insn 13)
    ld   t4 gp 16#12,           -- 26 (+104): copy HASH_IN[16..32) -> CUR_NODE
    sd   gp t4 0x1A0#12,        -- 27 (+108)
    ld   t4 gp 24#12,           -- 28 (+112)
    sd   gp t4 0x1A8#12,        -- 29 (+116)
    ret ]                       -- 30 (+120)

/-- `procMerkleClimb` (45 insns / 180 B): unified aligned XMSS/CPORS-bucket Merkle climb on `CUR_NODE`. -/
def procMerkleClimb : List (BitVec 32) :=
  [ beq  a0 zero 176#13,        -- 0  (+0):   if rem == 0 -> insn 44 (+176: ret)
    mv   t1 a0,                 -- 1  (+4):   t1 := rem
    sd   gp a1 0#12,            -- 2  (+8):   HASH_IN[0] := hdrW0
    sd   gp zero 48#12,         -- 3  (+12):  zero HASH_IN[48..64)
    sd   gp zero 56#12,         -- 4  (+16)
    mv   t2 a4,                 -- 5  (+20):  t2 := height = startHeight
    mv   t3 a3,                 -- 6  (+24):  t3 := authPtr (8B-aligned)
    mv   t4 a2,                 -- 7  (+28):  t4 := idx
    andi t5 t4 1#12,            -- 8  (+32):  loop: t5 := idx & 1
    srli t4 t4 1#6,             -- 9  (+36):  t4 := idx >> 1
    slli t6 t4 16#6,            -- 10 (+40):  t6 := (idx >> 1) << 16
    or   t6 t2 t6,              -- 11 (+44):  hdrW1 := height | ((idx >> 1) << 16)
    sd   gp t6 8#12,            -- 12 (+48):  HASH_IN[8] := hdrW1
    bne  t5 zero 40#13,         -- 13 (+52):  if odd -> +92 (insn 23)
    ld   t6 gp 0x1A0#12,        -- 14 (+56):  even: left = CUR_NODE, right = mem[authPtr]
    sd   gp t6 16#12,           -- 15 (+60)
    ld   t6 gp 0x1A8#12,        -- 16 (+64)
    sd   gp t6 24#12,           -- 17 (+68)
    ld   t6 t3 0#12,            -- 18 (+72)
    sd   gp t6 32#12,           -- 19 (+76)
    ld   t6 t3 8#12,            -- 20 (+80)
    sd   gp t6 40#12,           -- 21 (+84)
    j    36#21,                 -- 22 (+88):  jump +36 -> +124 (insn 31)
    ld   t6 t3 0#12,            -- 23 (+92):  odd: left = mem[authPtr], right = CUR_NODE
    sd   gp t6 16#12,           -- 24 (+96)
    ld   t6 t3 8#12,            -- 25 (+100)
    sd   gp t6 24#12,           -- 26 (+104)
    ld   t6 gp 0x1A0#12,        -- 27 (+108)
    sd   gp t6 32#12,           -- 28 (+112)
    ld   t6 gp 0x1A8#12,        -- 29 (+116)
    sd   gp t6 40#12 ] ++       -- 30 (+120)
  hashScratch 0#12 64#12 0x180#12 ++ -- 31..35 (+124..+140)
  [ ld   t6 gp 0x180#12,        -- 36 (+144): copy HASH_OUT[0..16) -> CUR_NODE
    sd   gp t6 0x1A0#12,        -- 37 (+148)
    ld   t6 gp 0x188#12,        -- 38 (+152)
    sd   gp t6 0x1A8#12,        -- 39 (+156)
    addi t3 t3 16#12,           -- 40 (+160): authPtr += 16
    addi t2 t2 1#12,            -- 41 (+164): height += 1
    addi t1 t1 0xFFF#12,        -- 42 (+168): rem -= 1
    bne  t1 zero 0x1F74#13,     -- 43 (+172): branch -140 -> +32 (insn 8)
    ret ]                       -- 44 (+176)

/-- `procSortWords` (20 insns / 80 B): in-place unsigned 64-bit insertion sort of `a1` words at `a0`. -/
def procSortWords : List (BitVec 32) :=
  [ addi t0 zero 1#12,          -- 0  (+0):   i := 1
    bgeu t0 a1 72#13,           -- 1  (+4):   loop_out: if i >= n -> insn 19 (+76: ret)
    slli t1 t0 3#6,             -- 2  (+8):   t1 := 8 * i
    add  t1 a0 t1,              -- 3  (+12):  t1 := base + 8 * i
    ld   t2 t1 0#12,            -- 4  (+16):  key := mem[base + 8 * i]
    mv   t3 t0,                 -- 5  (+20):  j := i
    beq  t3 zero 32#13,         -- 6  (+24):  loop_in: if j == 0 -> insn 14 (+56: store)
    slli t4 t3 3#6,             -- 7  (+28):  t4 := 8 * j
    add  t4 a0 t4,              -- 8  (+32):  t4 := base + 8 * j
    ld   t5 t4 0xFF8#12,        -- 9  (+36):  prev := mem[base + 8*j - 8]
    bgeu t2 t5 16#13,           -- 10 (+40):  if key >= prev -> insn 14 (+56: store)
    sd   t4 t5 0#12,            -- 11 (+44):  mem[base + 8*j] := prev
    addi t3 t3 0xFFF#12,        -- 12 (+48):  j -= 1
    j    0x1FFFE4#21,           -- 13 (+52):  jump -28 -> +24 (insn 6)
    slli t4 t3 3#6,             -- 14 (+56):  store: t4 := 8 * j
    add  t4 a0 t4,              -- 15 (+60):  t4 := base + 8 * j
    sd   t4 t2 0#12,            -- 16 (+64):  mem[base + 8*j] := key
    addi t0 t0 1#12,            -- 17 (+68):  i += 1
    j    0x1FFFBC#21,           -- 18 (+72):  jump -68 -> +4 (insn 1)
    ret ]                       -- 19 (+76)

/-- `procOctCount` (47 insns / 188 B): check strict distinctness of `OCT_IDX[0..k) >>> shift`
and count Octopus auth nodes over `a` levels in `OCT_AUX`. Returns `0x7FF` on duplicate else `m`. -/
def procOctCount : List (BitVec 32) :=
  [ ld   t0 gp 0x200#12,        -- 0  (+0):   prev := OCT_IDX[0] >>> shift
    srl  t0 t0 a2,              -- 1  (+4)
    sd   gp t0 0x520#12,        -- 2  (+8):   OCT_AUX[0] := prev
    addi t1 zero 1#12,          -- 3  (+12):  i := 1
    bgeu t1 a0 40#13,           -- 4  (+16):  loop_a: if i >= k -> insn 14 (+56)
    slli t2 t1 3#6,             -- 5  (+20)
    add  t2 gp t2,              -- 6  (+24)
    ld   t3 t2 0x200#12,        -- 7  (+28):  cur := OCT_IDX[i] >>> shift
    srl  t3 t3 a2,              -- 8  (+32)
    bgeu t0 t3 144#13,          -- 9  (+36):  if prev >= cur -> insn 45 (+180: fail)
    sd   t2 t3 0x520#12,        -- 10 (+40):  OCT_AUX[i] := cur
    mv   t0 t3,                 -- 11 (+44):  prev := cur
    addi t1 t1 1#12,            -- 12 (+48):  i += 1
    j    0x1FFFDC#21,           -- 13 (+52):  jump -36 -> +16 (insn 4)
    mv   t0 a0,                 -- 14 (+56):  n := k
    addi a0 zero 0#12,          -- 15 (+60):  m := 0
    mv   t1 a1,                 -- 16 (+64):  remLvl := a
    beq  t1 zero 108#13,        -- 17 (+68):  loop_lvl: if remLvl == 0 -> insn 44 (+176: ret)
    addi t2 zero 0#12,          -- 18 (+72):  i := 0
    addi t3 zero 0#12,          -- 19 (+76):  w := 0
    bgeu t2 t0 84#13,           -- 20 (+80):  loop_i: if i >= n -> insn 41 (+164: end_lvl)
    slli t4 t2 3#6,             -- 21 (+84)
    add  t4 gp t4,              -- 22 (+88)
    ld   t5 t4 0x520#12,        -- 23 (+92):  x := OCT_AUX[i]
    andi t6 t5 1#12,            -- 24 (+96):  if x & 1 != 0 -> need_auth (insn 31, +124)
    bne  t6 zero 24#13,         -- 25 (+100)
    addi t6 t2 1#12,            -- 26 (+104): if i + 1 >= n -> need_auth (insn 31, +124)
    bgeu t6 t0 16#13,           -- 27 (+108)
    ld   t6 t4 0x528#12,        -- 28 (+112): y := OCT_AUX[i + 1]
    xori t6 t6 1#12,            -- 29 (+116): sibling iff (y ^ 1) == x
    beq  t6 t5 16#13,           -- 30 (+120): if sibling -> insn 34 (+136)
    addi a0 a0 1#12,            -- 31 (+124): need_auth: m += 1
    addi t2 t2 1#12,            -- 32 (+128): i += 1
    j    8#21,                  -- 33 (+132): jump +8 -> insn 35 (+140)
    addi t2 t2 2#12,            -- 34 (+136): sib_merge: i += 2
    srli t5 t5 1#6,             -- 35 (+140): write_parent: x >>= 1
    slli t4 t3 3#6,             -- 36 (+144)
    add  t4 gp t4,              -- 37 (+148)
    sd   t4 t5 0x520#12,        -- 38 (+152): OCT_AUX[w] := x >> 1
    addi t3 t3 1#12,            -- 39 (+156): w += 1
    j    0x1FFFB0#21,           -- 40 (+160): jump -80 -> +80 (insn 20)
    mv   t0 t3,                 -- 41 (+164): end_lvl: n := w
    addi t1 t1 0xFFF#12,        -- 42 (+168): remLvl -= 1
    j    0x1FFF98#21,           -- 43 (+172): jump -104 -> +68 (insn 17)
    ret,                        -- 44 (+176): return a0 = m
    addi a0 zero 0x7FF#12,      -- 45 (+180): fail: return 2047
    ret ]                       -- 46 (+184)

/-- `procWotsDigestUnpack` (30 insns / 120 B): check `wotsDigestGood` (with target sum `targetSum`)
on `HASH_OUT` and unpack the 20 6-bit digits into `WOTS_DIGITS` (`0x400(gp)`). -/
def procWotsDigestUnpack (targetSum : Nat) : List (BitVec 32) :=
  [ ld   t0 gp 0x180#12,        -- 0  (+0):   t0 := w0
    ld   t1 gp 0x188#12,        -- 1  (+4):   t1 := w1
    srli t2 t0 60#6,            -- 2  (+8):   t2 := b0Lo
    srli t3 t1 60#6,            -- 3  (+12):  t3 := b0Hi
    or   t2 t2 t3,              -- 4  (+16):  t2 := b0Lo | b0Hi
    bne  t2 zero 92#13,         -- 5  (+20):  if b0 != 0 -> insn 28 (+112: fail)
    addi t2 zero 0#12,          -- 6  (+24):  sum := 0
    addi t3 gp 0x400#12,        -- 7  (+28):  dst := WOTS_DIGITS
    addi t4 zero 10#12,         -- 8  (+32):  cnt := 10
    andi t5 t0 63#12,           -- 9  (+36):  loop1: digit = t0 & 63
    sb   t3 t5 0#12,            -- 10 (+40)
    add  t2 t2 t5,              -- 11 (+44):  sum += digit
    srli t0 t0 6#6,             -- 12 (+48)
    addi t3 t3 1#12,            -- 13 (+52)
    addi t4 t4 0xFFF#12,        -- 14 (+56)
    bne  t4 zero 0x1FE8#13,     -- 15 (+60):  branch -24 -> +36 (insn 9)
    addi t4 zero 10#12,         -- 16 (+64):  cnt := 10
    andi t5 t1 63#12,           -- 17 (+68):  loop2: digit = t1 & 63
    sb   t3 t5 0#12,            -- 18 (+72)
    add  t2 t2 t5,              -- 19 (+76)
    srli t1 t1 6#6,             -- 20 (+80)
    addi t3 t3 1#12,            -- 21 (+84)
    addi t4 t4 0xFFF#12,        -- 22 (+88)
    bne  t4 zero 0x1FE8#13,     -- 23 (+92):  branch -24 -> +68 (insn 17)
    addi t5 zero (BitVec.ofNat 12 targetSum), -- 24 (+96): t5 := targetSum
    bne  t2 t5 12#13,           -- 25 (+100): if sum != targetSum -> insn 28 (+112: fail)
    addi a0 zero 1#12,          -- 26 (+104): return 1
    ret,                        -- 27 (+108)
    addi a0 zero 0#12,          -- 28 (+112): fail: return 0
    ret ]                       -- 29 (+116)

theorem procChain_length : procChain.length = 31 := rfl
theorem procMerkleClimb_length : procMerkleClimb.length = 45 := rfl
theorem procSortWords_length : procSortWords.length = 20 := rfl
theorem procOctCount_length : procOctCount.length = 47 := rfl
theorem procWotsDigestUnpack_length (s : Nat) : (procWotsDigestUnpack s).length = 30 := rfl


/-- `procOctMerge` (78 insns / 312 B): in-place `a`-level Octopus hash compaction on
`OCT_AUX[0..k)` + `OCT_NODES[0..k)`, consuming 16B-aligned auth nodes from `a3 = authPtr`
and using `a2 = hdrW0` (`TAG_CPORS_NODE || 0 || pos48`). Clobbers `{a0..a7, t0..t6}`;
preserves `gp, sp, ra, s0..s11`. On return, `OCT_NODES[0]` holds the root and `a3` points
past the consumed auth nodes. -/
def procOctMerge : List (BitVec 32) :=
  [ sd   gp a2 0#12,            -- 0  (+0):   HASH_IN[0] := hdrW0
    sd   gp zero 48#12,         -- 1  (+4):   zero HASH_IN[48..64)
    sd   gp zero 56#12,         -- 2  (+8)
    mv   a4 a0,                 -- 3  (+12):  n := k
    mv   a5 a1,                 -- 4  (+16):  remLvl := a
    addi a6 zero 1#12,          -- 5  (+20):  height := 1
    beq  a5 zero 284#13,        -- 6  (+24):  loop_lvl: if remLvl == 0 -> insn 77 (+308: ret)
    addi a7 zero 0#12,          -- 7  (+28):  i := 0
    addi t1 zero 0#12,          -- 8  (+32):  w := 0
    bgeu a7 a4 256#13,          -- 9  (+36):  loop_i: if i >= n -> insn 73 (+292: end_lvl)
    slli t3 a7 3#6,             -- 10 (+40):  t3 := gp + 8*i
    add  t3 gp t3,              -- 11 (+44)
    ld   t2 t3 0x520#12,        -- 12 (+48):  x := OCT_AUX[i]
    slli t4 a7 4#6,             -- 13 (+52):  t4 := gp + 16*i
    add  t4 gp t4,              -- 14 (+56)
    andi t5 t2 1#12,            -- 15 (+60):  if x & 1 != 0 -> odd_auth (insn 43, +172)
    bne  t5 zero 108#13,        -- 16 (+64)
    addi t5 a7 1#12,            -- 17 (+68):  if i + 1 >= n -> even_auth (insn 32, +128)
    bgeu t5 a4 56#13,           -- 18 (+72)
    ld   t5 t3 0x528#12,        -- 19 (+76):  y := OCT_AUX[i + 1]
    xori t5 t5 1#12,            -- 20 (+80):  sibling iff (y ^ 1) == x
    bne  t5 t2 44#13,           -- 21 (+84):  if not sibling -> even_auth (insn 32, +128)
    ld   t6 t4 0x420#12,        -- 22 (+88):  sib_merge: L = OCT_NODES[i], R = OCT_NODES[i+1]
    sd   gp t6 16#12,           -- 23 (+92)
    ld   t6 t4 0x428#12,        -- 24 (+96)
    sd   gp t6 24#12,           -- 25 (+100)
    ld   t6 t4 0x430#12,        -- 26 (+104)
    sd   gp t6 32#12,           -- 27 (+108)
    ld   t6 t4 0x438#12,        -- 28 (+112)
    sd   gp t6 40#12,           -- 29 (+116)
    addi a7 a7 2#12,            -- 30 (+120): i += 2
    j    88#21,                 -- 31 (+124): jump +88 -> insn 53 (+212: do_hash)
    ld   t6 t4 0x420#12,        -- 32 (+128): even_auth: L = OCT_NODES[i], R = mem[a3]
    sd   gp t6 16#12,           -- 33 (+132)
    ld   t6 t4 0x428#12,        -- 34 (+136)
    sd   gp t6 24#12,           -- 35 (+140)
    ld   t6 a3 0#12,            -- 36 (+144)
    sd   gp t6 32#12,           -- 37 (+148)
    ld   t6 a3 8#12,            -- 38 (+152)
    sd   gp t6 40#12,           -- 39 (+156)
    addi a3 a3 16#12,           -- 40 (+160): authPtr += 16
    addi a7 a7 1#12,            -- 41 (+164): i += 1
    j    44#21,                 -- 42 (+168): jump +44 -> insn 53 (+212: do_hash)
    ld   t6 a3 0#12,            -- 43 (+172): odd_auth: L = mem[a3], R = OCT_NODES[i]
    sd   gp t6 16#12,           -- 44 (+176)
    ld   t6 a3 8#12,            -- 45 (+180)
    sd   gp t6 24#12,           -- 46 (+184)
    ld   t6 t4 0x420#12,        -- 47 (+188)
    sd   gp t6 32#12,           -- 48 (+192)
    ld   t6 t4 0x428#12,        -- 49 (+196)
    sd   gp t6 40#12,           -- 50 (+200)
    addi a3 a3 16#12,           -- 51 (+204): authPtr += 16
    addi a7 a7 1#12,            -- 52 (+208): i += 1
    srli t2 t2 1#6,             -- 53 (+212): do_hash: parentIdx := x >> 1
    slli t5 t2 16#6,            -- 54 (+216): parentIdx << 16
    or   t5 a6 t5,              -- 55 (+220): hdrW1 := height | (parentIdx << 16)
    sd   gp t5 8#12 ] ++        -- 56 (+224): HASH_IN[8] := hdrW1
  hashScratch 0#12 64#12 0x180#12 ++ -- 57..61 (+228..+244)
  [ slli t3 t1 3#6,             -- 62 (+248): OCT_AUX[w] := parentIdx
    add  t3 gp t3,              -- 63 (+252)
    sd   t3 t2 0x520#12,        -- 64 (+256)
    slli t4 t1 4#6,             -- 65 (+260): OCT_NODES[w] := HASH_OUT[0..16)
    add  t4 gp t4,              -- 66 (+264)
    ld   t6 gp 0x180#12,        -- 67 (+268)
    sd   t4 t6 0x420#12,        -- 68 (+272)
    ld   t6 gp 0x188#12,        -- 69 (+276)
    sd   t4 t6 0x428#12,        -- 70 (+280)
    addi t1 t1 1#12,            -- 71 (+284): w += 1
    j    0x1FFF04#21,           -- 72 (+288): jump -252 -> insn 9 (+36: loop_i)
    mv   a4 t1,                 -- 73 (+292): end_lvl: n := w
    addi a6 a6 1#12,            -- 74 (+296): height += 1
    addi a5 a5 0xFFF#12,        -- 75 (+300): remLvl -= 1
    j    0x1FFEE8#21,           -- 76 (+304): jump -280 -> insn 6 (+24: loop_lvl)
    ret ]                       -- 77 (+308)

theorem procOctMerge_length : procOctMerge.length = 78 := rfl

end ShrincsGolfCandidate.W3.Prog
