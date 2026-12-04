import ShrincsGolfCandidate.W2.Asm.MemUtil

/-!
# Wave 2 Shared Position-Independent RV64IM Leaf Procedures

All procedures in this module are 100% position-independent, stack-free leaf routines
that assume `gp = SCRATCH_BASE = 0x2000` and preserve `gp`, `sp`, `ra`, and `s0..s11`.
They are shared by Verify and available for reuse in Keygen and Sign.

1. `procWotsChain` (32 insns / 128 B):
   Executes `a0` steps of WOTS+C chaining starting from `CUR_NODE` with header words
   `a1 = hdrW0` (`TAG_CHAIN || layer<<8 || treeIdx<<16`) and
   `a2 = hdrW1` (`leafIdx || chainIdx<<16 || start<<32`), updating `CUR_NODE`.
   Clobbers `{a0, a1, a2, t0, t1, t2, t3, t4}`.
   Cycles: `2` if `steps = 0`, else `19 + 142 * steps`.

2. `procXmssClimb` (52 insns / 208 B):
   Climbs `a0` XMSS auth-path levels from `CUR_NODE` using `a1 = hdrW0`
   (`TAG_XMSS_NODE || layer<<8 || treeIdx<<16`), `a2 = leafIdx`, and unaligned `a3 = authPtr`,
   updating `CUR_NODE` to the recovered root.
   Clobbers `{a0, a1, a2, a4, t0, t1, t2, t3, t4, t5, t6}`.
   Cycles: `2` if `rem = 0`, else `≤ 9 + 254 * rem`.

3. `procPorsCheck` (54 insns / 216 B):
   Checks `powGood` on the 256-bit `H_msg` digest in `HASH_OUT` (`0x180(gp)..0x19F(gp)`):
   checks `powVal < 78`, extracts the 9 × 17-bit PORS leaf indices into `PORS_IDXS` (`0x420(gp)`),
   sorts them in-place via insertion sort, checks strict ascending order and
   `octClosedForm 17 sorted ≤ 94`, returning `a0 = 1` if valid (with sorted indices in `PORS_IDXS`)
   or `a0 = 0` otherwise.
   Clobbers `{a0, t0, t1, t2, t3, t4, t5, t6}`.
   Cycles: `6` on `powVal ≥ 78`, `≤ 700` worst case.

4. `procWotsDigestUnpack` (30 insns / 120 B):
   Checks `wotsDigestGood` on the 256-bit digest in `HASH_OUT` (`w0` at `0x180(gp)`,
   `w1` at `0x188(gp)`), returning `a0 = 1` if valid (and writing the 20 6-bit digits as bytes
   to `WOTS_DIGITS` at `0x400(gp)..0x413(gp)`), else `a0 = 0`.
   Clobbers `{a0, t0, t1, t2, t3, t4, t5}`.
   Cycles: `8` on nonzero `b0`, `154` otherwise (`≤ 155`).
-/

namespace ShrincsGolfCandidate.W2.Prog
open ShrincsGolfCandidate.W2.Asm

/-- `procWotsChain` (32 insns / 128 B): WOTS+C chain evaluation in-place on `CUR_NODE`. -/
def procWotsChain : List (BitVec 32) :=
  [ beq  a0 zero 124#13,        -- 0  (+0):   if steps == 0, jump to ret (insn 31 = +124)
    mv   t1 a0,                 -- 1  (+4):   t1 := rem
    sd   gp a1 0#12,            -- 2  (+8):   HASH_IN[0] := hdrW0
    mv   t2 a2,                 -- 3  (+12):  t2 := hdrW1
    addi t3 zero 1#12,          -- 4  (+16):  t3 := 1
    slli t3 t3 32#6,            -- 5  (+20):  t3 := 1 << 32
    sd   gp zero 32#12,         -- 6  (+24):  zero HASH_IN[32..64)
    sd   gp zero 40#12,         -- 7  (+28)
    sd   gp zero 48#12,         -- 8  (+32)
    sd   gp zero 56#12,         -- 9  (+36)
    ld   t4 gp 0x1A0#12,        -- 10 (+40):  copy CUR_NODE -> HASH_IN[16..32)
    sd   gp t4 16#12,           -- 11 (+44)
    ld   t4 gp 0x1A8#12,        -- 12 (+48)
    sd   gp t4 24#12,           -- 13 (+52)
    sd   gp t2 8#12 ] ++        -- 14 (+56):  loop: HASH_IN[8] := hdrW1
  hashScratch 0#12 64#12 0x180#12 ++ -- 15..19 (+60..+76): 1-block HASH -> HASH_OUT
  [ ld   t4 gp 0x180#12,        -- 20 (+80):  copy HASH_OUT[0..16) -> HASH_IN[16..32)
    sd   gp t4 16#12,           -- 21 (+84)
    ld   t4 gp 0x188#12,        -- 22 (+88)
    sd   gp t4 24#12,           -- 23 (+92)
    add  t2 t2 t3,              -- 24 (+96):  step += 1 (in bits 32..47)
    addi t1 t1 0xFFF#12,        -- 25 (+100): rem -= 1
    bne  t1 zero 0x1FD0#13,     -- 26 (+104): if rem != 0, branch -48 -> +56 (insn 14)
    ld   t4 gp 16#12,           -- 27 (+108): copy HASH_IN[16..32) -> CUR_NODE
    sd   gp t4 0x1A0#12,        -- 28 (+112)
    ld   t4 gp 24#12,           -- 29 (+116)
    sd   gp t4 0x1A8#12,        -- 30 (+120)
    ret ]                       -- 31 (+124)

/-- `procXmssClimb` (52 insns / 208 B): bottom-to-top XMSS auth-path climb on `CUR_NODE`. -/
def procXmssClimb : List (BitVec 32) :=
  [ beq  a0 zero 204#13,        -- 0  (+0):   if rem == 0, jump to ret (insn 51 = +204)
    mv   t1 a0,                 -- 1  (+4):   t1 := rem
    sd   gp a1 0#12,            -- 2  (+8):   HASH_IN[0] := hdrW0
    sd   gp zero 48#12,         -- 3  (+12):  zero HASH_IN[48..64)
    sd   gp zero 56#12,         -- 4  (+16)
    addi t2 zero 1#12,          -- 5  (+20):  t2 := height = 1
    mv   t3 a3,                 -- 6  (+24):  t3 := authPtr
    mv   t4 a2,                 -- 7  (+28):  t4 := idx
    addi t5 gp 0x1E0#12,        -- 8  (+32):  outer loop: dst := AUX_NODE
    addi t6 zero 16#12,         -- 9  (+36):  cnt := 16
    lbu  a4 t3 0#12,            -- 10 (+40):  copy16 loop
    sb   t5 a4 0#12,            -- 11 (+44)
    addi t3 t3 1#12,            -- 12 (+48)
    addi t5 t5 1#12,            -- 13 (+52)
    addi t6 t6 0xFFF#12,        -- 14 (+56)
    bne  t6 zero 0x1FEC#13,     -- 15 (+60):  branch -20 -> +40 (insn 10)
    andi t5 t4 1#12,            -- 16 (+64):  t5 := idx & 1
    srli t4 t4 1#6,             -- 17 (+68):  t4 := idx >> 1
    slli t6 t4 16#6,            -- 18 (+72):  t6 := (idx >> 1) << 16
    or   t6 t2 t6,              -- 19 (+76):  hdrW1 := height | ((idx >> 1) << 16)
    sd   gp t6 8#12,            -- 20 (+80):  HASH_IN[8] := hdrW1
    bne  t5 zero 40#13,         -- 21 (+84):  if odd, branch +40 -> +124 (insn 31)
    ld   t6 gp 0x1A0#12,        -- 22 (+88):  even: left = CUR_NODE, right = AUX_NODE
    sd   gp t6 16#12,           -- 23 (+92)
    ld   t6 gp 0x1A8#12,        -- 24 (+96)
    sd   gp t6 24#12,           -- 25 (+100)
    ld   t6 gp 0x1E0#12,        -- 26 (+104)
    sd   gp t6 32#12,           -- 27 (+108)
    ld   t6 gp 0x1E8#12,        -- 28 (+112)
    sd   gp t6 40#12,           -- 29 (+116)
    j    36#21,                 -- 30 (+120): jump +36 -> +156 (insn 39)
    ld   t6 gp 0x1E0#12,        -- 31 (+124): odd: left = AUX_NODE, right = CUR_NODE
    sd   gp t6 16#12,           -- 32 (+128)
    ld   t6 gp 0x1E8#12,        -- 33 (+132)
    sd   gp t6 24#12,           -- 34 (+136)
    ld   t6 gp 0x1A0#12,        -- 35 (+140)
    sd   gp t6 32#12,           -- 36 (+144)
    ld   t6 gp 0x1A8#12,        -- 37 (+148)
    sd   gp t6 40#12 ] ++       -- 38 (+152)
  hashScratch 0#12 64#12 0x180#12 ++ -- 39..43 (+156..+172)
  [ ld   t6 gp 0x180#12,        -- 44 (+176): copy HASH_OUT[0..16) -> CUR_NODE
    sd   gp t6 0x1A0#12,        -- 45 (+180)
    ld   t6 gp 0x188#12,        -- 46 (+184)
    sd   gp t6 0x1A8#12,        -- 47 (+188)
    addi t2 t2 1#12,            -- 48 (+192): height += 1
    addi t1 t1 0xFFF#12,        -- 49 (+196): rem -= 1
    bne  t1 zero 0x1F58#13,     -- 50 (+200): branch -168 -> +32 (insn 8)
    ret ]                       -- 51 (+204)

/-- Signed relative B-type offset `4 * (target - cur)` as `BitVec 13`. -/
def rel13 (cur target : Nat) : BitVec 13 :=
  if cur ≤ target then BitVec.ofNat 13 (4 * (target - cur))
  else BitVec.ofNat 13 (2 ^ 13 - 4 * (cur - target))

/-- Signed relative J-type offset `4 * (target - cur)` as `BitVec 21`. -/
def rel21 (cur target : Nat) : BitVec 21 :=
  if cur ≤ target then BitVec.ofNat 21 (4 * (target - cur))
  else BitVec.ofNat 21 (2 ^ 21 - 4 * (cur - target))

/-- `procPorsCheck` (54 insns / 216 B): check `powGood` on `HASH_OUT` and leave the 9 sorted
17-bit PORS leaf indices as 64-bit words in `PORS_IDXS` (`0x420(gp)..0x467(gp)`). -/
def procPorsCheck : List (BitVec 32) :=
  [ ld   t0 gp 0x180#12,            -- 0:  w0
    srli t0 t0 56#6,                -- 1:  powVal = w0 >> 56
    addi t1 zero 78#12,             -- 2:  POW_THRESH = 78
    bgeu t0 t1 (rel13 3 50),        -- 3:  if powVal >= 78 -> fail (50)
    addi t3 gp 0x188#12,            -- 4:  src := &HASH_OUT.w1
    addi t4 gp 0x1A0#12,            -- 5:  srcEnd := &HASH_OUT + 32
    addi t5 gp 0x420#12,            -- 6:  dst := &PORS_IDXS[0]
    ld   t0 t3 0#12,                -- 7:  extractLoop: w := *src
    slli t1 t0 47#6,                -- 8:  idx0 = w[0..17)
    srli t1 t1 47#6,                -- 9
    sd   t5 t1 0#12,                -- 10: dst[0] := idx0
    srli t0 t0 17#6,                -- 11
    slli t1 t0 47#6,                -- 12: idx1 = w[17..34)
    srli t1 t1 47#6,                -- 13
    sd   t5 t1 8#12,                -- 14: dst[1] := idx1
    srli t0 t0 17#6,                -- 15
    slli t1 t0 47#6,                -- 16: idx2 = w[34..51)
    srli t1 t1 47#6,                -- 17
    sd   t5 t1 16#12,               -- 18: dst[2] := idx2
    addi t3 t3 8#12,                -- 19: src += 8
    addi t5 t5 24#12,               -- 20: dst += 24
    bne  t3 t4 (rel13 21 7),        -- 21: loop 3 words -> 7
    addi t0 gp 0x428#12,            -- 22: p := &PORS_IDXS[1]
    addi t1 gp 0x468#12,            -- 23: pEnd := &PORS_IDXS[9]
    addi t6 gp 0x420#12,            -- 24: base := &PORS_IDXS[0]
    ld   t2 t0 0#12,                -- 25: sortOuter: key := *p
    mv   t3 t0,                     -- 26: q := p
    beq  t3 t6 (rel13 27 33),       -- 27: sortInner: if q == base -> 33
    ld   t4 t3 0xFF8#12,            -- 28: prev := *(q - 8)
    bgeu t2 t4 (rel13 29 33),       -- 29: if key >= prev -> 33
    sd   t3 t4 0#12,                -- 30: *q := prev
    addi t3 t3 0xFF8#12,            -- 31: q -= 8
    j    (rel21 32 27),             -- 32: -> sortInner (27)
    sd   t3 t2 0#12,                -- 33: *q := key
    addi t0 t0 8#12,                -- 34: p += 8
    bne  t0 t1 (rel13 35 25),       -- 35: if p != pEnd -> sortOuter (25)
    addi t0 gp 0x420#12,            -- 36: p := &PORS_IDXS[0]
    addi t1 gp 0x460#12,            -- 37: pEnd := &PORS_IDXS[8]
    addi t2 zero 1#12,              -- 38: sum := 1 (adds 1 + log2 per pair -> 9 + adjMsbSum)
    ld   t3 t0 0#12,                -- 39: chkLoop: a := p[0]
    ld   t4 t0 8#12,                -- 40: b := p[1]
    bgeu t3 t4 (rel13 41 50),       -- 41: if a >= b -> fail (50)
    xor  t3 t3 t4,                  -- 42: x := a ^^^ b >= 1
    addi t2 t2 1#12,                -- 43: msbLoop: sum += 1
    srli t3 t3 1#6,                 -- 44: x >>= 1
    bne  t3 zero (rel13 45 43),     -- 45: while x != 0 -> msbLoop (43)
    addi t0 t0 8#12,                -- 46: p += 8
    bne  t0 t1 (rel13 47 39),       -- 47: if p != pEnd -> chkLoop (39)
    addi t1 zero 95#12,             -- 48: PORS_MAX_AUTH + 1 = 95
    bltu t2 t1 (rel13 49 52),       -- 49: if sum < 95 -> ok (52)
    addi a0 zero 0#12,              -- 50: fail: return 0
    ret,                            -- 51
    addi a0 zero 1#12,              -- 52: ok: return 1
    ret ]                           -- 53

/-- `procWotsDigestUnpack` (30 insns / 120 B): check `wotsDigestGood` on `HASH_OUT`
and unpack the 20 6-bit digits into `WOTS_DIGITS` (`0x400(gp)`). -/
def procWotsDigestUnpack : List (BitVec 32) :=
  [ ld   t0 gp 0x180#12,        -- 0  (+0):   t0 := w0
    ld   t1 gp 0x188#12,        -- 1  (+4):   t1 := w1
    srli t2 t0 60#6,            -- 2  (+8):   t2 := b0Lo
    srli t3 t1 60#6,            -- 3  (+12):  t3 := b0Hi
    or   t2 t2 t3,              -- 4  (+16):  t2 := b0Lo | b0Hi
    bne  t2 zero 92#13,         -- 5  (+20):  if b0 != 0, branch +92 -> +112 (insn 28: fail)
    addi t2 zero 0#12,          -- 6  (+24):  t2 := sum = 0
    addi t3 gp 0x400#12,        -- 7  (+28):  t3 := dst = WOTS_DIGITS
    addi t4 zero 10#12,         -- 8  (+32):  t4 := cnt = 10
    andi t5 t0 63#12,           -- 9  (+36):  loop1: digit = t0 & 63
    sb   t3 t5 0#12,            -- 10 (+40):  mem[dst] := digit
    add  t2 t2 t5,              -- 11 (+44):  sum += digit
    srli t0 t0 6#6,             -- 12 (+48):  t0 >>= 6
    addi t3 t3 1#12,            -- 13 (+52):  dst += 1
    addi t4 t4 0xFFF#12,        -- 14 (+56):  cnt -= 1
    bne  t4 zero 0x1FE8#13,     -- 15 (+60):  branch -24 -> +36 (insn 9)
    addi t4 zero 10#12,         -- 16 (+64):  t4 := cnt = 10
    andi t5 t1 63#12,           -- 17 (+68):  loop2: digit = t1 & 63
    sb   t3 t5 0#12,            -- 18 (+72):  mem[dst] := digit
    add  t2 t2 t5,              -- 19 (+76):  sum += digit
    srli t1 t1 6#6,             -- 20 (+80):  t1 >>= 6
    addi t3 t3 1#12,            -- 21 (+84):  dst += 1
    addi t4 t4 0xFFF#12,        -- 22 (+88):  cnt -= 1
    bne  t4 zero 0x1FE8#13,     -- 23 (+92):  branch -24 -> +68 (insn 17)
    addi t5 zero 660#12,        -- 24 (+96):  t5 := 660
    bne  t2 t5 12#13,           -- 25 (+100): if sum != 660, branch +12 -> +112 (insn 28: fail)
    addi a0 zero 1#12,          -- 26 (+104): return 1
    ret,                        -- 27 (+108)
    addi a0 zero 0#12,          -- 28 (+112): fail: return 0
    ret ]                       -- 29 (+116)

theorem procWotsChain_length : procWotsChain.length = 32 := rfl
theorem procXmssClimb_length : procXmssClimb.length = 52 := rfl
theorem procPorsCheck_length : procPorsCheck.length = 54 := rfl
theorem procWotsDigestUnpack_length : procWotsDigestUnpack.length = 30 := rfl

end ShrincsGolfCandidate.W2.Prog
