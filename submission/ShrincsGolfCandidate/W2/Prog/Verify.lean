import ShrincsGolfCandidate.W2.Prog.Common

/-!
# Wave 3 (`S = 3,987 B`) Clean-Room RV64IM Verifier Image (`verifyImage`)

Compact, stack-free, verified RV64IM verifier (`446` instructions = `1,784 B`, `image.data = []`).

## Program Layout (entry at `0x1000`)
- `idx 0`   (`0x1000`): jump to `verifyMain` (`idx 197`, `0x1314`)
- `idx 1`   (`0x1004`): `procMemcpyBytes` (8 insns)
- `idx 9`   (`0x1024`): `procZeroWords` (6 insns)
- `idx 15`  (`0x103C`): `procMemcpyWords` (8 insns)
- `idx 23`  (`0x105C`): `procWotsChain` (32 insns)
- `idx 55`  (`0x10DC`): `procXmssClimb` (52 insns)
- `idx 107` (`0x11B0`): `procPorsCheck` (54 insns)
- `idx 161` (`0x1288`): `procWotsDigestUnpack` (30 insns)
- `idx 191` (`0x1300`): `haltFail` (3 insns)
- `idx 194` (`0x130C`): `haltOk` (3 insns)
- `idx 197` (`0x1314`): `verifyMain` (`249` insns):
  - `stageHmsg`    (`197..221`,  25 insns): `qHmsg`, `procPorsCheck` (`powVal < 78`, sort, `octClosedForm ≤ 94`), 44-bit `pos`
  - `stageFors`    (`222..346`, 125 insns): PORS+FP `9` leaf hashes + 17-level Octopus climb + trailing zero-pad check
  - `stageHt`      (`347..437`,  91 insns): 5 HT layers `(9,9,9,9,8)` (`qDigestC` + early reject + 20 chains + `qWotsPk` + `procXmssClimb`)
  - `stagePkCheck` (`438..445`,   8 insns): 16B `CUR_NODE == publicKey` check -> `haltOk`/`haltFail`
-/

namespace ShrincsGolfCandidate.W2.Prog
open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.ShrincsRv ShrincsGolfCandidate.W2.Asm

/-! ### Helper index table & PC-relative branch/call builders -/

def OFF_MEMCPY_BYTES  : Nat := 1
def OFF_ZERO_WORDS    : Nat := 9
def OFF_MEMCPY_WORDS  : Nat := 15
def OFF_WOTS_CHAIN    : Nat := 23
def OFF_XMSS_CLIMB    : Nat := 55
def OFF_PORS_CHECK    : Nat := 107
def OFF_DIGEST_UNPACK : Nat := 161
def OFF_HALT_FAIL     : Nat := 191
def OFF_HALT_OK       : Nat := 194
def OFF_VERIFY_MAIN   : Nat := 197

def IDX_HMSG          : Nat := 197
def IDX_FORS          : Nat := 222
def IDX_HT            : Nat := 347
def IDX_PK            : Nat := 438

def back21 (curIdx targetIdx : Nat) : BitVec 21 :=
  BitVec.ofNat 21 (2 ^ 21 - 4 * (curIdx - targetIdx))

def back13 (curIdx targetIdx : Nat) : BitVec 13 :=
  BitVec.ofNat 13 (2 ^ 13 - 4 * (curIdx - targetIdx))

def fwd13 (curIdx targetIdx : Nat) : BitVec 13 :=
  BitVec.ofNat 13 (4 * (targetIdx - curIdx))

def fwd21 (curIdx targetIdx : Nat) : BitVec 21 :=
  BitVec.ofNat 21 (4 * (targetIdx - curIdx))

def callBack (curIdx targetIdx : Nat) : BitVec 32 :=
  jal ra (back21 curIdx targetIdx)

/-- Shared leaf helper table (`196` instructions, `idx 1..196`). -/
def verifyHelpers : List (BitVec 32) :=
  procMemcpyBytes ++
  procZeroWords ++
  procMemcpyWords ++
  procWotsChain ++
  procXmssClimb ++
  procPorsCheck ++
  procWotsDigestUnpack ++
  haltFail ++
  haltOk

/-- Stage 1 (`idx 197..221`, 25 insns): init `gp`, compute `qHmsg`, `procPorsCheck` early reject, extract 44-bit `pos`. -/
def stageHmsg : List (BitVec 32) :=
  [ lui  gp 2#20,                           -- 197: gp := 0x2000
    addi a0 gp 0#12,                        -- 198: zero 8 words of HASH_IN
    addi a1 zero 8#12,                      -- 199
    callBack 200 OFF_ZERO_WORDS,            -- 200
    addi t0 zero 2#12,                      -- 201: HASH_IN[0] := TAG_HMSG (0x02)
    sb   gp t0 0#12,                        -- 202
    addi a0 gp 8#12,                        -- 203: copy RC[20] (sig+0 = 0x80 -> HASH_IN+8)
    addi a1 zero 0x80#12,                   -- 204
    addi a2 zero 20#12,                     -- 205
    callBack 206 OFF_MEMCPY_BYTES,          -- 206
    addi a0 gp 32#12,                       -- 207: copy msg[32] (0x00 -> HASH_IN+32, 4 words)
    addi a1 zero 0#12,                      -- 208
    addi a2 zero 4#12,                      -- 209
    callBack 210 OFF_MEMCPY_WORDS ] ++      -- 210
  hashScratch 0#12 64#12 0x180#12 ++        -- 211..215: qHmsg (1 block)
  [ callBack 216 OFF_PORS_CHECK,            -- 216: check powGood & sort 9 indices into PORS_IDXS
    bne  a0 zero 8#13,                      -- 217: if good -> 219
    j    (back21 218 OFF_HALT_FAIL),        -- 218: early reject!
    ld   s0 gp 0x180#12,                    -- 219: w0
    slli s0 s0 20#6,                        -- 220: pos = low 44 bits of w0
    srli s0 s0 20#6 ]                       -- 221: s0 := pos

/-- Stage 2 (`idx 222..346`, 125 insns): PORS+FP 9 leaf hashes, 17-level Octopus climb,
trailing zero-padding check on unused auth slots `[authUsed..94)`, copy root to `CUR_NODE`. -/
def stageFors : List (BitVec 32) :=
  -- Phase A: 9 leaf hashes (`222..252`, 31 insns)
  [ addi s2 zero 0x94#12,                   -- 222: sigPtr := ADDR_SIGNATURE + 20 (0x94)
    slli t0 s0 16#6,                        -- 223: qPorsLeaf hdrW0 := 0x09 | (pos << 16)
    ori  t0 t0 9#12,                        -- 224
    sd   gp t0 0#12,                        -- 225
    sd   gp zero 32#12,                     -- 226: zero HASH_IN[32..64)
    sd   gp zero 40#12,                     -- 227
    sd   gp zero 48#12,                     -- 228
    sd   gp zero 56#12,                     -- 229
    addi s4 gp 0x420#12,                    -- 230: idxPtr := &PORS_IDXS[0]
    addi s5 gp 0x480#12,                    -- 231: valPtr := &PORS_VALS[0]
    addi s6 zero 9#12,                      -- 232: rem := 9
    ld   t0 s4 0#12,                        -- 233: leafLoop: idx := *idxPtr
    sd   gp t0 8#12,                        -- 234: HASH_IN[8] := leafIdx (lo | hi<<16)
    addi a0 gp 16#12,                       -- 235: copy skVal[16] (sigPtr -> HASH_IN+16)
    mv   a1 s2,                             -- 236
    addi a2 zero 16#12,                     -- 237
    callBack 238 OFF_MEMCPY_BYTES,          -- 238
    addi s2 s2 16#12 ] ++                   -- 239: sigPtr += 16
  hashScratch 0#12 64#12 0x180#12 ++        -- 240..244: qPorsLeaf (1 block)
  [ ld   t0 gp 0x180#12,                    -- 245: store HASH_OUT[0..16) -> *valPtr
    sd   s5 t0 0#12,                        -- 246
    ld   t0 gp 0x188#12,                    -- 247
    sd   s5 t0 8#12,                        -- 248
    addi s4 s4 8#12,                        -- 249: idxPtr += 8
    addi s5 s5 16#12,                       -- 250: valPtr += 16
    addi s6 s6 0xFFF#12,                    -- 251: rem -= 1
    bne  s6 zero (rel13 252 233),           -- 252: while rem != 0 -> leafLoop (233)
  -- Phase B: 17-level Octopus climb (`253..329`, 77 insns)
    slli t0 s0 16#6,                        -- 253: qPorsNode hdrW0 := 0x0A | (pos << 16)
    ori  t0 t0 10#12,                       -- 254
    sd   gp t0 0#12,                        -- 255
    sd   gp zero 48#12,                     -- 256: zero HASH_IN[48..64)
    sd   gp zero 56#12,                     -- 257
    addi s1 zero 1#12,                      -- 258: height := 1
    addi s3 zero 9#12,                      -- 259: curLen := 9
    addi s8 zero 94#12,                     -- 260: authRem := 94 = PORS_MAX_AUTH
    addi s4 zero 0#12,                      -- 261: levelLoop: inIdx := 0
    addi s5 zero 0#12,                      -- 262: outIdx := 0
    slli t0 s4 3#6,                         -- 263: innerLoop: t0 := gp + 8*inIdx
    add  t0 t0 gp,                          -- 264
    ld   s6 t0 0x420#12,                    -- 265: x := PORS_IDXS[inIdx]
    slli t1 s4 4#6,                         -- 266: t1 := gp + 16*inIdx
    add  t1 t1 gp,                          -- 267
    andi t2 s6 1#12,                        -- 268: t2 := x & 1
    bne  t2 zero (rel13 269 285),           -- 269: if odd -> notPair (285)
    addi t3 s4 1#12,                        -- 270: inIdx + 1
    bgeu t3 s3 (rel13 271 285),             -- 271: if inIdx + 1 >= curLen -> notPair (285)
    ld   t4 t0 0x428#12,                    -- 272: y := PORS_IDXS[inIdx + 1]
    addi t5 s6 1#12,                        -- 273: x + 1
    bne  t4 t5 (rel13 274 285),             -- 274: if y != x + 1 -> notPair (285)
    ld   t4 t1 0x480#12,                    -- 275: pair: left = PORS_VALS[inIdx]
    sd   gp t4 16#12,                       -- 276
    ld   t4 t1 0x488#12,                    -- 277
    sd   gp t4 24#12,                       -- 278
    ld   t4 t1 0x490#12,                    -- 279: right = PORS_VALS[inIdx + 1]
    sd   gp t4 32#12,                       -- 280
    ld   t4 t1 0x498#12,                    -- 281
    sd   gp t4 40#12,                       -- 282
    addi s4 s4 2#12,                        -- 283: inIdx += 2
    j    (rel21 284 306),                   -- 284: -> doHash (306)
    bne  t2 zero (rel13 285 295),           -- 285: notPair: if odd -> oddBranch (295)
    ld   t4 t1 0x480#12,                    -- 286: even non-pair: left = PORS_VALS[inIdx]
    sd   gp t4 16#12,                       -- 287
    ld   t4 t1 0x488#12,                    -- 288
    sd   gp t4 24#12,                       -- 289
    addi a0 gp 32#12,                       -- 290: right = *sigPtr
    mv   a1 s2,                             -- 291
    addi a2 zero 16#12,                     -- 292
    callBack 293 OFF_MEMCPY_BYTES,          -- 293
    j    (rel21 294 303),                   -- 294: -> afterAuth (303)
    ld   t4 t1 0x480#12,                    -- 295: oddBranch: right = PORS_VALS[inIdx]
    sd   gp t4 32#12,                       -- 296
    ld   t4 t1 0x488#12,                    -- 297
    sd   gp t4 40#12,                       -- 298
    addi a0 gp 16#12,                       -- 299: left = *sigPtr
    mv   a1 s2,                             -- 300
    addi a2 zero 16#12,                     -- 301
    callBack 302 OFF_MEMCPY_BYTES,          -- 302
    addi s2 s2 16#12,                       -- 303: afterAuth: sigPtr += 16
    addi s8 s8 0xFFF#12,                    -- 304: authRem -= 1
    addi s4 s4 1#12,                        -- 305: inIdx += 1
    srli s6 s6 1#6,                         -- 306: doHash: parentIdx := x >> 1
    slli t0 s6 16#6,                        -- 307: hdrW1 = height | (parentIdx << 16)
    or   t0 t0 s1,                          -- 308
    sd   gp t0 8#12 ] ++                    -- 309
  hashScratch 0#12 64#12 0x180#12 ++        -- 310..314: qPorsNode (1 block)
  [ slli t0 s5 3#6,                         -- 315: PORS_IDXS[outIdx] := parentIdx
    add  t0 t0 gp,                          -- 316
    sd   t0 s6 0x420#12,                    -- 317
    slli t1 s5 4#6,                         -- 318: PORS_VALS[outIdx] := HASH_OUT[0..16)
    add  t1 t1 gp,                          -- 319
    ld   t0 gp 0x180#12,                    -- 320
    sd   t1 t0 0x480#12,                    -- 321
    ld   t0 gp 0x188#12,                    -- 322
    sd   t1 t0 0x488#12,                    -- 323
    addi s5 s5 1#12,                        -- 324: outIdx += 1
    bltu s4 s3 (rel13 325 263),             -- 325: while inIdx < curLen -> innerLoop (263)
    mv   s3 s5,                             -- 326: curLen := outIdx
    addi s1 s1 1#12,                        -- 327: height += 1
    addi t0 zero 18#12,                     -- 328
    bltu s1 t0 (rel13 329 261),             -- 329: while height < 18 -> levelLoop (261)
  -- Phase C: trailing zero-pad check + copy root to CUR_NODE (`330..346`, 17 insns)
    beq  s8 zero (rel13 330 343),           -- 330: padLoop: if authRem == 0 -> padOk (343)
    addi a0 gp 0x1E0#12,                    -- 331: copy 16B from sigPtr -> AUX_NODE
    mv   a1 s2,                             -- 332
    addi a2 zero 16#12,                     -- 333
    callBack 334 OFF_MEMCPY_BYTES,          -- 334
    ld   t0 gp 0x1E0#12,                    -- 335
    ld   t1 gp 0x1E8#12,                    -- 336
    or   t0 t0 t1,                          -- 337
    beq  t0 zero (rel13 338 340),           -- 338: if zero -> continue (340)
    j    (back21 339 OFF_HALT_FAIL),        -- 339: nonzero auth padding -> reject!
    addi s2 s2 16#12,                       -- 340: sigPtr += 16
    addi s8 s8 0xFFF#12,                    -- 341: authRem -= 1
    j    (rel21 342 330),                   -- 342: -> padLoop (330)
    ld   t0 gp 0x480#12,                    -- 343: padOk: copy PORS_VALS[0] -> CUR_NODE
    sd   gp t0 0x1A0#12,                    -- 344
    ld   t0 gp 0x488#12,                    -- 345
    sd   gp t0 0x1A8#12 ]                   -- 346

/-- Stage 3 (`idx 347..437`, 91 insns): 5 hypertree layers `(9,9,9,9,8)` with early reject on bad `digestC`. -/
def stageHt : List (BitVec 32) :=
  [ addi s1 zero 0#12,                      -- 347: layer := 0
    addi t0 zero 4#12,                      -- 348: HT layer loop start (layers 0..3 -> hp=9, layer 4 -> hp=8)
    bgeu s1 t0 (fwd13 349 354),             -- 349: if layer >= 4, hp := 8 (-> 354)
    addi s3 zero 9#12,                      -- 350: hp := 9
    andi s4 s0 0x1FF#12,                    -- 351: leafIdx := remPos & 511
    srli s0 s0 9#6,                         -- 352: remPos := remPos >> 9 (treeIdx)
    j    (fwd21 353 357),                   -- 353: -> 357
    addi s3 zero 8#12,                      -- 354: hp := 8
    andi s4 s0 0xFF#12,                     -- 355: leafIdx := remPos & 255
    srli s0 s0 8#6,                         -- 356: remPos := remPos >> 8 (treeIdx)
    slli t0 s1 8#6,                         -- 357: s8 := (layer << 8) | (treeIdx << 16)
    slli s8 s0 16#6,                        -- 358
    or   s8 s8 t0,                          -- 359
    addi a0 gp 0#12,                        -- 360: zero 8 words of HASH_IN
    addi a1 zero 8#12,                      -- 361
    callBack 362 OFF_ZERO_WORDS,            -- 362
    ori  t0 s8 7#12,                        -- 363: qDigestC hdrW0 := 0x07 | s8
    sd   gp t0 0#12,                        -- 364
    sd   gp s4 8#12,                        -- 365: qDigestC hdrW1 := leafIdx
    ld   t0 gp 0x1A0#12,                    -- 366: copy CUR_NODE (msgRoot) -> HASH_IN+16
    sd   gp t0 16#12,                       -- 367
    ld   t0 gp 0x1A8#12,                    -- 368
    sd   gp t0 24#12,                       -- 369
    addi a0 gp 32#12,                       -- 370: copy wotsCtr[3] (sigPtr -> HASH_IN+32)
    mv   a1 s2,                             -- 371
    addi a2 zero 3#12,                      -- 372
    callBack 373 OFF_MEMCPY_BYTES,          -- 373
    addi s2 s2 3#12 ] ++                    -- 374: sigPtr += 3
  hashScratch 0#12 64#12 0x180#12 ++        -- 375..379: qDigestC (1 block)
  [ callBack 380 OFF_DIGEST_UNPACK,         -- 380: check wotsDigestGood & unpack WOTS_DIGITS
    bne  a0 zero 8#13,                      -- 381: if good, continue (-> 383)
    j    (back21 382 OFF_HALT_FAIL),        -- 382: early reject!
    addi s6 zero 0#12,                      -- 383: c := 0
    addi s7 gp 0x280#12,                    -- 384: wotsPkDst := WOTS_PK
    addi s9 gp 0x400#12,                    -- 385: digitsPtr := WOTS_DIGITS
    addi a0 gp 0x1A0#12,                    -- 386: WOTS chain loop: copy wotsSig[c] -> CUR_NODE
    mv   a1 s2,                             -- 387
    addi a2 zero 16#12,                     -- 388
    callBack 389 OFF_MEMCPY_BYTES,          -- 389
    addi s2 s2 16#12,                       -- 390: sigPtr += 16
    lbu  t0 s9 0#12,                        -- 391: d := WOTS_DIGITS[c]
    addi s9 s9 1#12,                        -- 392: digitsPtr += 1
    addi t1 zero 63#12,                     -- 393
    sub  a0 t1 t0,                          -- 394: steps := 63 - d
    ori  a1 s8 4#12,                        -- 395: qChain hdrW0 := 0x04 | s8
    slli t1 s6 16#6,                        -- 396: qChain hdrW1 := leafIdx | (c << 16) | (d << 32)
    or   a2 s4 t1,                          -- 397
    slli t0 t0 32#6,                        -- 398
    or   a2 a2 t0,                          -- 399
    callBack 400 OFF_WOTS_CHAIN,            -- 400: procWotsChain
    ld   t0 gp 0x1A0#12,                    -- 401: store CUR_NODE -> WOTS_PK[c]
    sd   s7 t0 0#12,                        -- 402
    ld   t0 gp 0x1A8#12,                    -- 403
    sd   s7 t0 8#12,                        -- 404
    addi s7 s7 16#12,                       -- 405: wotsPkDst += 16
    addi s6 s6 1#12,                        -- 406: c += 1
    addi t0 zero 20#12,                     -- 407
    bltu s6 t0 (back13 408 386),            -- 408: loop while c < 20
    ori  t0 s8 5#12,                        -- 409: qWotsPk hdrW0 := 0x05 | s8
    sd   gp t0 0#12,                        -- 410
    sd   gp s4 8#12,                        -- 411: qWotsPk hdrW1 := leafIdx
    addi a0 gp 16#12,                       -- 412: copy 40 words (WOTS_PK -> HASH_IN+16)
    addi a1 gp 0x280#12,                    -- 413
    addi a2 zero 40#12,                     -- 414
    callBack 415 OFF_MEMCPY_WORDS,          -- 415
    addi a0 gp 336#12,                      -- 416: zero 6 words (HASH_IN+336..384)
    addi a1 zero 6#12,                      -- 417
    callBack 418 OFF_ZERO_WORDS ] ++        -- 418
  hashScratch 0#12 384#12 0x180#12 ++       -- 419..423: qWotsPk (6 blocks)
  [ ld   t0 gp 0x180#12,                    -- 424: copy HASH_OUT[0..16) -> CUR_NODE (leafPk)
    sd   gp t0 0x1A0#12,                    -- 425
    ld   t0 gp 0x188#12,                    -- 426
    sd   gp t0 0x1A8#12,                    -- 427
    mv   a0 s3,                             -- 428: procXmssClimb(hp, 0x06 | s8, leafIdx, sigPtr)
    ori  a1 s8 6#12,                        -- 429
    mv   a2 s4,                             -- 430
    mv   a3 s2,                             -- 431
    callBack 432 OFF_XMSS_CLIMB,            -- 432
    slli t0 s3 4#6,                         -- 433: sigPtr += 16 * hp
    add  s2 s2 t0,                          -- 434
    addi s1 s1 1#12,                        -- 435: layer += 1
    addi t0 zero 5#12,                      -- 436
    bltu s1 t0 (back13 437 348) ]           -- 437: loop while layer < 5

/-- Stage 4 (`idx 438..445`, 8 insns): compare recovered root in `CUR_NODE` with `publicKey` (`0x40`). -/
def stagePkCheck : List (BitVec 32) :=
  [ ld   t0 gp 0x1A0#12,                    -- 438
    ld   t1 zero 0x40#12,                   -- 439
    bne  t0 t1 20#13,                       -- 440: mismatch -> 445
    ld   t0 gp 0x1A8#12,                    -- 441
    ld   t1 zero 0x48#12,                   -- 442
    bne  t0 t1 8#13,                        -- 443: mismatch -> 445
    j    (back21 444 OFF_HALT_OK),          -- 444: accept!
    j    (back21 445 OFF_HALT_FAIL) ]       -- 445: reject!

def verifyMain : List (BitVec 32) :=
  stageHmsg ++ stageFors ++ stageHt ++ stagePkCheck

def verifyCode : List (BitVec 32) :=
  [j (fwd21 0 OFF_VERIFY_MAIN)] ++ verifyHelpers ++ verifyMain

/-- Clean-room Wave 3 RV64IM verifier image (`446` insns = `1,784 B`, `data = []`). -/
def verifyImage : Image :=
  { code := verifyCode, data := [] }

theorem procMemcpyBytes_length : procMemcpyBytes.length = 8 := rfl
theorem procZeroWords_length   : procZeroWords.length   = 6 := rfl
theorem procMemcpyWords_length : procMemcpyWords.length = 8 := rfl
theorem haltFail_length        : haltFail.length        = 3 := rfl
theorem haltOk_length          : haltOk.length          = 3 := rfl

theorem verifyHelpers_length : verifyHelpers.length = 196 := by
  simp only [verifyHelpers, List.length_append, procMemcpyBytes_length, procZeroWords_length,
    procMemcpyWords_length, procWotsChain_length, procXmssClimb_length, procPorsCheck_length,
    procWotsDigestUnpack_length, haltFail_length, haltOk_length]

theorem stageHmsg_length : stageHmsg.length = 25 := by
  simp only [stageHmsg, hashScratch, List.length_append]; rfl

theorem stageFors_length : stageFors.length = 125 := by
  simp only [stageFors, hashScratch, List.length_append]; rfl

theorem stageHt_length : stageHt.length = 91 := by
  simp only [stageHt, hashScratch, List.length_append]; rfl

theorem stagePkCheck_length : stagePkCheck.length = 8 := rfl

theorem verifyMain_length : verifyMain.length = 249 := by
  simp only [verifyMain, List.length_append, stageHmsg_length, stageFors_length,
    stageHt_length, stagePkCheck_length]

theorem verifyCode_length : verifyCode.length = 446 := by
  simp only [verifyCode, List.length_append, List.length_singleton, verifyHelpers_length,
    verifyMain_length]

theorem verifyImage_valid : verifyImage.Valid W2_SIZES W2_LAYOUT :=
  W2_image_valid verifyImage rfl (by
    have hlen : verifyImage.code.length = 446 := verifyCode_length
    rw [hlen]; decide)

/-! ### `CodeAt` slices for every helper and stage in `verifyImage` -/

theorem codeAt_verifyCode :
    CodeAt verifyImage 0x1000#64 verifyCode :=
  codeAt_of_image_code (image := verifyImage) (by
    have hlen : verifyImage.code.length = 446 := verifyCode_length
    rw [hlen]; decide)

private theorem codeAt_helper_slice {n : Nat} (pre mid post : List (BitVec 32))
    (heq : verifyCode = pre ++ mid ++ post) (hlen : pre.length = n) :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * n)) mid := by
  have h := codeAt_verifyCode
  rw [heq] at h
  have hs := codeAt_slice h
  rwa [hlen] at hs

theorem codeAt_verify_entry :
    CodeAt verifyImage 0x1000#64 [j (fwd21 0 OFF_VERIFY_MAIN)] := by
  have h := codeAt_verifyCode
  unfold verifyCode at h
  exact codeAt_of_append_left (codeAt_of_append_left h)

theorem codeAt_verify_memcpyBytes :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * OFF_MEMCPY_BYTES)) procMemcpyBytes := by
  refine codeAt_helper_slice [j (fwd21 0 OFF_VERIFY_MAIN)] procMemcpyBytes
    (procZeroWords ++ procMemcpyWords ++ procWotsChain ++ procXmssClimb ++
      procPorsCheck ++ procWotsDigestUnpack ++ haltFail ++ haltOk ++ verifyMain) ?_ rfl
  simp only [verifyCode, verifyHelpers, List.append_assoc]

theorem codeAt_verify_zeroWords :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * OFF_ZERO_WORDS)) procZeroWords := by
  refine codeAt_helper_slice ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ procMemcpyBytes) procZeroWords
    (procMemcpyWords ++ procWotsChain ++ procXmssClimb ++
      procPorsCheck ++ procWotsDigestUnpack ++ haltFail ++ haltOk ++ verifyMain) ?_ (by
        simp only [List.length_append, List.length_singleton, procMemcpyBytes_length]; rfl)
  simp only [verifyCode, verifyHelpers, List.append_assoc]

theorem codeAt_verify_memcpyWords :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * OFF_MEMCPY_WORDS)) procMemcpyWords := by
  refine codeAt_helper_slice
    ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ procMemcpyBytes ++ procZeroWords) procMemcpyWords
    (procWotsChain ++ procXmssClimb ++ procPorsCheck ++ procWotsDigestUnpack ++
      haltFail ++ haltOk ++ verifyMain) ?_ (by
        simp only [List.length_append, List.length_singleton, procMemcpyBytes_length,
          procZeroWords_length]; rfl)
  simp only [verifyCode, verifyHelpers, List.append_assoc]

theorem codeAt_verify_wotsChain :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * OFF_WOTS_CHAIN)) procWotsChain := by
  refine codeAt_helper_slice
    ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ procMemcpyBytes ++ procZeroWords ++ procMemcpyWords)
    procWotsChain
    (procXmssClimb ++ procPorsCheck ++ procWotsDigestUnpack ++ haltFail ++ haltOk ++ verifyMain) ?_ (by
        simp only [List.length_append, List.length_singleton, procMemcpyBytes_length,
          procZeroWords_length, procMemcpyWords_length]; rfl)
  simp only [verifyCode, verifyHelpers, List.append_assoc]

theorem codeAt_verify_xmssClimb :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * OFF_XMSS_CLIMB)) procXmssClimb := by
  refine codeAt_helper_slice
    ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ procMemcpyBytes ++ procZeroWords ++ procMemcpyWords ++ procWotsChain)
    procXmssClimb
    (procPorsCheck ++ procWotsDigestUnpack ++ haltFail ++ haltOk ++ verifyMain) ?_ (by
        simp only [List.length_append, List.length_singleton, procMemcpyBytes_length,
          procZeroWords_length, procMemcpyWords_length, procWotsChain_length]; rfl)
  simp only [verifyCode, verifyHelpers, List.append_assoc]

theorem codeAt_verify_porsCheck :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * OFF_PORS_CHECK)) procPorsCheck := by
  refine codeAt_helper_slice
    ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ procMemcpyBytes ++ procZeroWords ++ procMemcpyWords ++
      procWotsChain ++ procXmssClimb)
    procPorsCheck
    (procWotsDigestUnpack ++ haltFail ++ haltOk ++ verifyMain) ?_ (by
        simp only [List.length_append, List.length_singleton, procMemcpyBytes_length,
          procZeroWords_length, procMemcpyWords_length, procWotsChain_length, procXmssClimb_length]; rfl)
  simp only [verifyCode, verifyHelpers, List.append_assoc]

theorem codeAt_verify_digestUnpack :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * OFF_DIGEST_UNPACK)) procWotsDigestUnpack := by
  refine codeAt_helper_slice
    ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ procMemcpyBytes ++ procZeroWords ++ procMemcpyWords ++
      procWotsChain ++ procXmssClimb ++ procPorsCheck)
    procWotsDigestUnpack
    (haltFail ++ haltOk ++ verifyMain) ?_ (by
        simp only [List.length_append, List.length_singleton, procMemcpyBytes_length,
          procZeroWords_length, procMemcpyWords_length, procWotsChain_length,
          procXmssClimb_length, procPorsCheck_length]; rfl)
  simp only [verifyCode, verifyHelpers, List.append_assoc]

theorem codeAt_verify_haltFail :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * OFF_HALT_FAIL)) haltFail := by
  refine codeAt_helper_slice
    ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ procMemcpyBytes ++ procZeroWords ++ procMemcpyWords ++
      procWotsChain ++ procXmssClimb ++ procPorsCheck ++ procWotsDigestUnpack)
    haltFail
    (haltOk ++ verifyMain) ?_ (by
        simp only [List.length_append, List.length_singleton, procMemcpyBytes_length,
          procZeroWords_length, procMemcpyWords_length, procWotsChain_length,
          procXmssClimb_length, procPorsCheck_length, procWotsDigestUnpack_length]; rfl)
  simp only [verifyCode, verifyHelpers, List.append_assoc]

theorem codeAt_verify_haltOk :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * OFF_HALT_OK)) haltOk := by
  refine codeAt_helper_slice
    ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ procMemcpyBytes ++ procZeroWords ++ procMemcpyWords ++
      procWotsChain ++ procXmssClimb ++ procPorsCheck ++ procWotsDigestUnpack ++ haltFail)
    haltOk
    verifyMain ?_ (by
        simp only [List.length_append, List.length_singleton, procMemcpyBytes_length,
          procZeroWords_length, procMemcpyWords_length, procWotsChain_length,
          procXmssClimb_length, procPorsCheck_length, procWotsDigestUnpack_length,
          haltFail_length]; rfl)
  simp only [verifyCode, verifyHelpers, List.append_assoc]

theorem codeAt_verify_stageHmsg :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * IDX_HMSG)) stageHmsg := by
  refine codeAt_helper_slice ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ verifyHelpers) stageHmsg
    (stageFors ++ stageHt ++ stagePkCheck) ?_ (by
      simp only [List.length_append, List.length_singleton, verifyHelpers_length]; rfl)
  simp only [verifyCode, verifyMain, List.append_assoc]

theorem codeAt_verify_stageFors :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * IDX_FORS)) stageFors := by
  refine codeAt_helper_slice ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ verifyHelpers ++ stageHmsg) stageFors
    (stageHt ++ stagePkCheck) ?_ (by
      simp only [List.length_append, List.length_singleton, verifyHelpers_length,
        stageHmsg_length]; rfl)
  simp only [verifyCode, verifyMain, List.append_assoc]

theorem codeAt_verify_stageHt :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * IDX_HT)) stageHt := by
  refine codeAt_helper_slice
    ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ verifyHelpers ++ stageHmsg ++ stageFors) stageHt
    stagePkCheck ?_ (by
      simp only [List.length_append, List.length_singleton, verifyHelpers_length,
        stageHmsg_length, stageFors_length]; rfl)
  simp only [verifyCode, verifyMain, List.append_assoc]

theorem codeAt_verify_stagePkCheck :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * IDX_PK)) stagePkCheck := by
  refine codeAt_helper_slice
    ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ verifyHelpers ++ stageHmsg ++ stageFors ++ stageHt)
    stagePkCheck [] ?_ (by
      simp only [List.length_append, List.length_singleton, verifyHelpers_length,
        stageHmsg_length, stageFors_length, stageHt_length]; rfl)
  simp only [verifyCode, verifyMain, List.append_assoc, List.append_nil]

end ShrincsGolfCandidate.W2.Prog

#print axioms ShrincsGolfCandidate.W2.Prog.verifyImage_valid
