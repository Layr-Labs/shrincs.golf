import ShrincsGolfCandidate.W3.Prog.Common

/-!
# Wave 3 (`S = 3,939 B`, `B2`) Clean-Room RV64IM Verifier Image (`verifyImage`)

Compact, stack-free, verified RV64IM verifier (`510` instructions = `2,040 B`, `image.data = []`)
for frozen Wave 3 (`B2`): `CPORS+FP (c = 2, B = 0, a = 17, k = 9, m_max = 92, POW_THRESH = 37500)`
+ 5-layer hypertree `(9, 9, 9, 8, 8)` with WOTS+C (`w = 64, ℓ = 20, b₀ = 8, S_t = 670`).

## Program Layout (entry at `0x1000`)
- `idx 0`   (`0x1000`): jump to `verifyMain` (`idx 290`)
- `idx 1`   : `procMemcpyBytes` (8 insns)
- `idx 9`   : `procZeroWords` (6 insns)
- `idx 15`  : `procMemcpyWords` (8 insns)
- `idx 23`  : `procCheckZeroWords` (10 insns)
- `idx 33`  : `procChain` (31 insns)
- `idx 64`  : `procMerkleClimb` (45 insns)
- `idx 109` : `procSortWords` (20 insns)
- `idx 129` : `procOctCount` (47 insns)
- `idx 176` : `procOctMerge` (78 insns)
- `idx 254` : `procWotsDigestUnpack 670` (30 insns)
- `idx 284` : `haltFail` (3 insns)
- `idx 287` : `haltOk` (3 insns)
- `idx 290` : `verifyMain` (`220` insns):
  - `stageHmsg`    (`290..359`, 70 insns): 1-block `qHmsg`, PoW `< 37500`, unpack 9 fields,
                   `procSortWords`, `procOctCount`, `m ≤ 92`, `procCheckZeroWords` tail check
  - `stageCpors`   (`360..403`, 44 insns): 9 CPORS chains (`procChain`) + 17-level `procOctMerge`
  - `stageHt`      (`404..501`, 98 insns): 5 HT layers `(9,9,9,8,8)` (`qDigestC`, 20 WOTS chains,
                   `qWotsPk`, aligned `procMerkleClimb`)
  - `stagePkCheck` (`502..509`,  8 insns): 16B `CUR_NODE == publicKey` check -> `haltOk`/`haltFail`
-/

namespace ShrincsGolfCandidate.W3.Prog
open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.ShrincsRv ShrincsGolfCandidate.W3.Asm

/-! ### Helper index table & PC-relative branch/call builders -/

def OFF_MEMCPY_BYTES     : Nat := 1
def OFF_ZERO_WORDS       : Nat := 9
def OFF_MEMCPY_WORDS     : Nat := 15
def OFF_CHECK_ZERO_WORDS : Nat := 23
def OFF_CHAIN            : Nat := 33
def OFF_MERKLE_CLIMB     : Nat := 64
def OFF_SORT_WORDS       : Nat := 109
def OFF_OCT_COUNT        : Nat := 129
def OFF_OCT_MERGE        : Nat := 176
def OFF_DIGEST_UNPACK    : Nat := 254
def OFF_HALT_FAIL        : Nat := 284
def OFF_HALT_OK          : Nat := 287
def OFF_VERIFY_MAIN      : Nat := 290

def IDX_HMSG             : Nat := 290
def IDX_CPORS            : Nat := 360
def IDX_HT               : Nat := 404
def IDX_PK               : Nat := 502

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

/-- Shared leaf helper table (`289` instructions, `idx 1..289`). -/
def verifyHelpers : List (BitVec 32) :=
  procMemcpyBytes ++
  procZeroWords ++
  procMemcpyWords ++
  procCheckZeroWords ++
  procChain ++
  procMerkleClimb ++
  procSortWords ++
  procOctCount ++
  procOctMerge ++
  procWotsDigestUnpack 670 ++
  haltFail ++
  haltOk

/-- Stage 1 (`idx 290..359`, 70 insns): init `gp`, 1-block `qHmsg`, `cpCanonical` checks
(`powVal < 37500`, unpack & sort 9 fields into `OCT_IDX`, `procOctCount`, `m ≤ 92`, zero-pad check
on unused Octopus slots `m..91`), leaving `s0 = pos` and `OCT_IDX[0..9) = cpSorted d`. -/
def stageHmsg : List (BitVec 32) :=
  [ lui  gp 2#20,                           -- 290: gp := 0x2000
    addi a0 gp 0#12,                        -- 291: zero 8 words of HASH_IN
    addi a1 zero 8#12,                      -- 292
    callBack 293 OFF_ZERO_WORDS,            -- 293
    addi t0 zero 2#12,                      -- 294: HASH_IN[0] := TAG_HMSG (0x02)
    sb   gp t0 0#12,                        -- 295
    addi a0 gp 8#12,                        -- 296: copy R_lo[16] (0x80 -> HASH_IN+8)
    addi a1 zero 0x80#12,                   -- 297
    addi a2 zero 16#12,                     -- 298
    callBack 299 OFF_MEMCPY_BYTES,          -- 299
    addi a0 gp 24#12,                       -- 300: copy rhc[4] (0x0FD0 -> HASH_IN+24)
    lui  a1 1#20,                           -- 301: 0x1000 - 48 = 0x0FD0
    addi a1 a1 0xFD0#12,                    -- 302
    addi a2 zero 4#12,                      -- 303
    callBack 304 OFF_MEMCPY_BYTES,          -- 304
    addi a0 gp 28#12,                       -- 305: copy msg[32] (0x00 -> HASH_IN+28)
    addi a1 zero 0#12,                      -- 306
    addi a2 zero 32#12,                     -- 307
    callBack 308 OFF_MEMCPY_BYTES ] ++      -- 308
  hashScratch 0#12 64#12 0x180#12 ++        -- 309..313: qHmsg (1 block)
  [ ld   s0 gp 0x180#12,                    -- 314: d0 := HASH_OUT[0]
    srli t0 s0 48#6,                        -- 315: powVal := d0 >>> 48
    lui  t1 9#20,                           -- 316: POW_THRESH = 37500 = 0x9000 + 0x27C
    addi t1 t1 0x27C#12,                    -- 317
    bltu t0 t1 8#13,                        -- 318: if powVal < 37500 -> 320
    j    (back21 319 OFF_HALT_FAIL),        -- 319: early reject!
    slli s0 s0 21#6,                        -- 320: s0 := pos = d0[0..43)
    srli s0 s0 21#6,                        -- 321
    addi t0 gp 0x188#12,                    -- 322: unpack 9 × 18-bit fields from HASH_OUT[1..3]
    addi t1 gp 0x200#12,                    -- 323: dst := OCT_IDX
    addi t2 zero 3#12,                      -- 324: remWords := 3
    ld   t3 t0 0#12,                        -- 325: unpack_loop: w := mem[src]
    slli t4 t3 46#6,                        -- 326: f0 := w[0..18)
    srli t4 t4 46#6,                        -- 327
    sd   t1 t4 0#12,                        -- 328
    srli t3 t3 18#6,                        -- 329: f1 := w[18..36)
    slli t4 t3 46#6,                        -- 330
    srli t4 t4 46#6,                        -- 331
    sd   t1 t4 8#12,                        -- 332
    srli t3 t3 18#6,                        -- 333: f2 := w[36..54)
    slli t4 t3 46#6,                        -- 334
    srli t4 t4 46#6,                        -- 335
    sd   t1 t4 16#12,                       -- 336
    addi t0 t0 8#12,                        -- 337: src += 8
    addi t1 t1 24#12,                       -- 338: dst += 24
    addi t2 t2 0xFFF#12,                    -- 339: remWords -= 1
    bne  t2 zero (back13 340 325),          -- 340: loop while remWords != 0
    addi a0 gp 0x200#12,                    -- 341: sort OCT_IDX[0..9)
    addi a1 zero 9#12,                      -- 342
    callBack 343 OFF_SORT_WORDS,            -- 343
    addi a0 zero 9#12,                      -- 344: procOctCount(k=9, a=17, shift=1)
    addi a1 zero 17#12,                     -- 345
    addi a2 zero 1#12,                      -- 346
    callBack 347 OFF_OCT_COUNT,             -- 347
    addi t0 zero 93#12,                     -- 348: accept iff m < 93 (also rejects dup 0x7FF)
    bltu a0 t0 8#13,                        -- 349: if m <= 92 -> 351
    j    (back21 350 OFF_HALT_FAIL),        -- 350: early reject!
    slli t0 a0 4#6,                         -- 351: tailPtr := 0x120 + 16 * m
    addi t0 t0 0x120#12,                    -- 352
    addi t1 zero 92#12,                     -- 353: tailWords := 2 * (92 - m)
    sub  t1 t1 a0,                          -- 354
    slli a1 t1 1#6,                         -- 355
    mv   a0 t0,                             -- 356
    callBack 357 OFF_CHECK_ZERO_WORDS,      -- 357: check unused oct slots all-zero
    bne  a0 zero 8#13,                      -- 358: if all-zero -> 360 (stageCpors)
    j    (back21 359 OFF_HALT_FAIL) ]       -- 359: early reject!

/-- Stage 2 (`idx 360..403`, 44 insns): complete 9 CPORS chains (`cpLeavesV`) via `procChain`
and climb 17 Octopus levels (`octClimb`) via `procOctMerge`, leaving `cpRoot` in `CUR_NODE`. -/
def stageCpors : List (BitVec 32) :=
  [ addi s1 zero 0#12,                      -- 360: j := 0
    addi s2 zero 0x90#12,                   -- 361: sigPtr := ADDR_SIGNATURE + 16 (0x90)
    addi s3 gp 0x200#12,                    -- 362: idxPtr := OCT_IDX
    addi s4 gp 0x420#12,                    -- 363: nodePtr := OCT_NODES
    addi s5 gp 0x520#12,                    -- 364: auxPtr := OCT_AUX
    addi s6 zero 1#12,                      -- 365: stepInc := 1 <<< 32
    slli s6 s6 32#6,                        -- 366
    ld   t0 s2 0#12,                        -- 367: cp_loop: copy chain[j] (16B) -> CUR_NODE
    sd   gp t0 0x1A0#12,                    -- 368
    ld   t0 s2 8#12,                        -- 369
    sd   gp t0 0x1A8#12,                    -- 370
    addi s2 s2 16#12,                       -- 371: sigPtr += 16
    ld   t0 s3 0#12,                        -- 372: f := OCT_IDX[j]
    addi s3 s3 8#12,                        -- 373: idxPtr += 8
    srli t1 t0 1#6,                         -- 374: idx := f >>> 1
    sd   s5 t1 0#12,                        -- 375: OCT_AUX[j] := idx
    addi s5 s5 8#12,                        -- 376: auxPtr += 8
    andi t2 t0 1#12,                        -- 377: h := f & 1
    addi a0 zero 2#12,                      -- 378: steps := 2 - h
    sub  a0 a0 t2,                          -- 379
    slli a1 s0 16#6,                        -- 380: hdrW0 := TAG_CP_CHAIN (9) | (pos << 16)
    ori  a1 a1 9#12,                        -- 381
    slli t2 t2 32#6,                        -- 382: hdrW1 := idx | (h << 32)
    or   a2 t1 t2,                          -- 383
    mv   a3 s6,                             -- 384: stepInc = 1 <<< 32
    callBack 385 OFF_CHAIN,                 -- 385: procChain
    ld   t0 gp 0x1A0#12,                    -- 386: OCT_NODES[j] := CUR_NODE
    sd   s4 t0 0#12,                        -- 387
    ld   t0 gp 0x1A8#12,                    -- 388
    sd   s4 t0 8#12,                        -- 389
    addi s4 s4 16#12,                       -- 390: nodePtr += 16
    addi s1 s1 1#12,                        -- 391: j += 1
    addi t0 zero 9#12,                      -- 392
    bltu s1 t0 (back13 393 367),            -- 393: loop while j < 9 (exits with s2 = 0x120)
    addi a0 zero 9#12,                      -- 394: procOctMerge(k=9, a=17, hdrW0, authPtr=0x120)
    addi a1 zero 17#12,                     -- 395
    slli a2 s0 16#6,                        -- 396: hdrW0 := TAG_CP_NODE (10) | (pos << 16)
    ori  a2 a2 10#12,                       -- 397
    mv   a3 s2,                             -- 398: authPtr = 0x120
    callBack 399 OFF_OCT_MERGE,             -- 399
    ld   t0 gp 0x420#12,                    -- 400: CUR_NODE := OCT_NODES[0] (cpRoot)
    sd   gp t0 0x1A0#12,                    -- 401
    ld   t0 gp 0x428#12,                    -- 402
    sd   gp t0 0x1A8#12 ]                   -- 403

/-- Stage 3 (`idx 404..501`, 98 insns): 5 hypertree layers `(9,9,9,8,8)` with aligned 16B nodes
at `0x06E0`, 3B WOTS counters at `0x0FD4`, and early reject on bad `digestC` (`S_t = 670`). -/
def stageHt : List (BitVec 32) :=
  [ addi s1 zero 0#12,                      -- 404: layer := 0
    addi s2 zero 0x6E0#12,                  -- 405: nodePtr := ADDR_SIGNATURE + 1632 (0x06E0)
    lui  s10 1#20,                          -- 406: ctrPtr := 0x1000 - 44 = 0x0FD4
    addi s10 s10 0xFD4#12,                  -- 407
    addi s5 zero 1#12,                      -- 408: stepInc := 1 <<< 32
    slli s5 s5 32#6,                        -- 409
    addi t0 zero 3#12,                      -- 410: HT layer loop start
    bgeu s1 t0 (fwd13 411 416),             -- 411: if layer >= 3, hp := 8 (-> 416)
    addi s3 zero 9#12,                      -- 412: hp := 9
    andi s4 s0 0x1FF#12,                    -- 413: leafIdx := remPos & 511
    srli s0 s0 9#6,                         -- 414: remPos := remPos >> 9 (treeIdx)
    j    (fwd21 415 419),                   -- 415: -> 419
    addi s3 zero 8#12,                      -- 416: hp := 8
    andi s4 s0 0xFF#12,                     -- 417: leafIdx := remPos & 255
    srli s0 s0 8#6,                         -- 418: remPos := remPos >> 8 (treeIdx)
    slli t0 s1 8#6,                         -- 419: s8 := (layer << 8) | (treeIdx << 16)
    slli s8 s0 16#6,                        -- 420
    or   s8 s8 t0,                          -- 421
    addi a0 gp 0#12,                        -- 422: zero 8 words of HASH_IN
    addi a1 zero 8#12,                      -- 423
    callBack 424 OFF_ZERO_WORDS,            -- 424
    ori  t0 s8 7#12,                        -- 425: qDigestC hdrW0 := 0x07 | s8
    sd   gp t0 0#12,                        -- 426
    sd   gp s4 8#12,                        -- 427: qDigestC hdrW1 := leafIdx
    ld   t0 gp 0x1A0#12,                    -- 428: copy CUR_NODE (msgRoot) -> HASH_IN+16
    sd   gp t0 16#12,                       -- 429
    ld   t0 gp 0x1A8#12,                    -- 430
    sd   gp t0 24#12,                       -- 431
    addi a0 gp 32#12,                       -- 432: copy wotsCtr[3] (ctrPtr -> HASH_IN+32)
    mv   a1 s10,                            -- 433
    addi a2 zero 3#12,                      -- 434
    callBack 435 OFF_MEMCPY_BYTES,          -- 435
    addi s10 s10 3#12 ] ++                  -- 436: ctrPtr += 3
  hashScratch 0#12 64#12 0x180#12 ++        -- 437..441: qDigestC (1 block)
  [ callBack 442 OFF_DIGEST_UNPACK,         -- 442: check wotsDigestGood (670) & unpack WOTS_DIGITS
    bne  a0 zero 8#13,                      -- 443: if good -> 445
    j    (back21 444 OFF_HALT_FAIL),        -- 444: early reject!
    addi s6 zero 0#12,                      -- 445: c := 0
    addi s7 gp 0x280#12,                    -- 446: wotsPkDst := WOTS_PK
    addi s9 gp 0x400#12,                    -- 447: digitsPtr := WOTS_DIGITS
    ld   t0 s2 0#12,                        -- 448: WOTS chain loop: copy 16B wotsSig[c] -> CUR_NODE
    sd   gp t0 0x1A0#12,                    -- 449
    ld   t0 s2 8#12,                        -- 450
    sd   gp t0 0x1A8#12,                    -- 451
    addi s2 s2 16#12,                       -- 452: nodePtr += 16
    lbu  t0 s9 0#12,                        -- 453: d := WOTS_DIGITS[c]
    addi s9 s9 1#12,                        -- 454: digitsPtr += 1
    addi t1 zero 63#12,                     -- 455
    sub  a0 t1 t0,                          -- 456: steps := 63 - d
    ori  a1 s8 4#12,                        -- 457: qChain hdrW0 := 0x04 | s8
    slli t1 s6 16#6,                        -- 458: qChain hdrW1 := leafIdx | (c << 16) | (d << 32)
    or   a2 s4 t1,                          -- 459
    slli t0 t0 32#6,                        -- 460
    or   a2 a2 t0,                          -- 461
    mv   a3 s5,                             -- 462: stepInc = 1 <<< 32
    callBack 463 OFF_CHAIN,                 -- 463: procChain
    ld   t0 gp 0x1A0#12,                    -- 464: store CUR_NODE -> WOTS_PK[c]
    sd   s7 t0 0#12,                        -- 465
    ld   t0 gp 0x1A8#12,                    -- 466
    sd   s7 t0 8#12,                        -- 467
    addi s7 s7 16#12,                       -- 468: wotsPkDst += 16
    addi s6 s6 1#12,                        -- 469: c += 1
    addi t0 zero 20#12,                     -- 470
    bltu s6 t0 (back13 471 448),            -- 471: loop while c < 20
    ori  t0 s8 5#12,                        -- 472: qWotsPk hdrW0 := 0x05 | s8
    sd   gp t0 0#12,                        -- 473
    sd   gp s4 8#12,                        -- 474: qWotsPk hdrW1 := leafIdx
    addi a0 gp 16#12,                       -- 475: copy 40 words (WOTS_PK -> HASH_IN+16)
    addi a1 gp 0x280#12,                    -- 476
    addi a2 zero 40#12,                     -- 477
    callBack 478 OFF_MEMCPY_WORDS,          -- 478
    addi a0 gp 336#12,                      -- 479: zero 6 words (HASH_IN+336..384)
    addi a1 zero 6#12,                      -- 480
    callBack 481 OFF_ZERO_WORDS ] ++        -- 481
  hashScratch 0#12 384#12 0x180#12 ++       -- 482..486: qWotsPk (6 blocks)
  [ ld   t0 gp 0x180#12,                    -- 487: copy HASH_OUT[0..16) -> CUR_NODE (leafPk)
    sd   gp t0 0x1A0#12,                    -- 488
    ld   t0 gp 0x188#12,                    -- 489
    sd   gp t0 0x1A8#12,                    -- 490
    mv   a0 s3,                             -- 491: procMerkleClimb(hp, 0x06 | s8, leafIdx, nodePtr, 1)
    ori  a1 s8 6#12,                        -- 492
    mv   a2 s4,                             -- 493
    mv   a3 s2,                             -- 494
    addi a4 zero 1#12,                      -- 495
    callBack 496 OFF_MERKLE_CLIMB,          -- 496
    slli t0 s3 4#6,                         -- 497: nodePtr += 16 * hp
    add  s2 s2 t0,                          -- 498
    addi s1 s1 1#12,                        -- 499: layer += 1
    addi t0 zero 5#12,                      -- 500
    bltu s1 t0 (back13 501 410) ]           -- 501: loop while layer < 5

/-- Stage 4 (`idx 502..509`, 8 insns): compare recovered root in `CUR_NODE` with `publicKey` (`0x40`). -/
def stagePkCheck : List (BitVec 32) :=
  [ ld   t0 gp 0x1A0#12,                    -- 502
    ld   t1 zero 0x40#12,                   -- 503
    bne  t0 t1 20#13,                       -- 504: mismatch -> 509
    ld   t0 gp 0x1A8#12,                    -- 505
    ld   t1 zero 0x48#12,                   -- 506
    bne  t0 t1 8#13,                        -- 507: mismatch -> 509
    j    (back21 508 OFF_HALT_OK),          -- 508: accept!
    j    (back21 509 OFF_HALT_FAIL) ]       -- 509: reject!

def verifyMain : List (BitVec 32) :=
  stageHmsg ++ stageCpors ++ stageHt ++ stagePkCheck

def verifyCode : List (BitVec 32) :=
  [j (fwd21 0 OFF_VERIFY_MAIN)] ++ verifyHelpers ++ verifyMain

/-- Clean-room Wave 3 (`B2`, `S = 3,939 B`) RV64IM verifier image (`510` insns = `2,040 B`, `data = []`). -/
def verifyImage : Image :=
  { code := verifyCode, data := [] }

theorem procMemcpyBytes_length    : procMemcpyBytes.length    = 8  := rfl
theorem procZeroWords_length      : procZeroWords.length      = 6  := rfl
theorem procMemcpyWords_length    : procMemcpyWords.length    = 8  := rfl
theorem procCheckZeroWords_length : procCheckZeroWords.length = 10 := rfl
theorem haltFail_length           : haltFail.length           = 3  := rfl
theorem haltOk_length             : haltOk.length             = 3  := rfl

theorem verifyHelpers_length : verifyHelpers.length = 289 := by
  simp only [verifyHelpers, List.length_append, procMemcpyBytes_length, procZeroWords_length,
    procMemcpyWords_length, procCheckZeroWords_length, procChain_length, procMerkleClimb_length,
    procSortWords_length, procOctCount_length, procOctMerge_length, procWotsDigestUnpack_length,
    haltFail_length, haltOk_length]

theorem stageHmsg_length : stageHmsg.length = 70 := by
  simp only [stageHmsg, hashScratch, List.length_append]; rfl

theorem stageCpors_length : stageCpors.length = 44 := by
  simp only [stageCpors]; rfl

theorem stageHt_length : stageHt.length = 98 := by
  simp only [stageHt, hashScratch, List.length_append]; rfl

theorem stagePkCheck_length : stagePkCheck.length = 8 := rfl

theorem verifyMain_length : verifyMain.length = 220 := by
  simp only [verifyMain, List.length_append, stageHmsg_length, stageCpors_length,
    stageHt_length, stagePkCheck_length]

theorem verifyCode_length : verifyCode.length = 510 := by
  simp only [verifyCode, List.length_append, List.length_singleton, verifyHelpers_length,
    verifyMain_length]

theorem verifyImage_valid : verifyImage.Valid W3_SIZES W3_LAYOUT :=
  W3_image_valid verifyImage rfl (by
    have hlen : verifyImage.code.length = 510 := verifyCode_length
    rw [hlen]; decide)

theorem verifyImage_byteSize : verifyImage.byteSize = 2040 := by
  unfold Image.byteSize verifyImage
  simp only [List.length_nil, verifyCode_length]

/-! ### `CodeAt` slices for every helper and stage in `verifyImage` -/

theorem codeAt_verifyCode :
    CodeAt verifyImage 0x1000#64 verifyCode :=
  codeAt_of_image_code (image := verifyImage) (by
    have hlen : verifyImage.code.length = 510 := verifyCode_length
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
    (procZeroWords ++ procMemcpyWords ++ procCheckZeroWords ++ procChain ++ procMerkleClimb ++
      procSortWords ++ procOctCount ++ procOctMerge ++ procWotsDigestUnpack 670 ++
      haltFail ++ haltOk ++ verifyMain) ?_ rfl
  simp only [verifyCode, verifyHelpers, List.append_assoc]

theorem codeAt_verify_zeroWords :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * OFF_ZERO_WORDS)) procZeroWords := by
  refine codeAt_helper_slice ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ procMemcpyBytes) procZeroWords
    (procMemcpyWords ++ procCheckZeroWords ++ procChain ++ procMerkleClimb ++
      procSortWords ++ procOctCount ++ procOctMerge ++ procWotsDigestUnpack 670 ++
      haltFail ++ haltOk ++ verifyMain) ?_ (by
        simp only [List.length_append, List.length_singleton, procMemcpyBytes_length]; rfl)
  simp only [verifyCode, verifyHelpers, List.append_assoc]

theorem codeAt_verify_memcpyWords :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * OFF_MEMCPY_WORDS)) procMemcpyWords := by
  refine codeAt_helper_slice
    ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ procMemcpyBytes ++ procZeroWords) procMemcpyWords
    (procCheckZeroWords ++ procChain ++ procMerkleClimb ++
      procSortWords ++ procOctCount ++ procOctMerge ++ procWotsDigestUnpack 670 ++
      haltFail ++ haltOk ++ verifyMain) ?_ (by
        simp only [List.length_append, List.length_singleton, procMemcpyBytes_length,
          procZeroWords_length]; rfl)
  simp only [verifyCode, verifyHelpers, List.append_assoc]

theorem codeAt_verify_checkZeroWords :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * OFF_CHECK_ZERO_WORDS)) procCheckZeroWords := by
  refine codeAt_helper_slice
    ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ procMemcpyBytes ++ procZeroWords ++ procMemcpyWords)
    procCheckZeroWords
    (procChain ++ procMerkleClimb ++ procSortWords ++ procOctCount ++ procOctMerge ++
      procWotsDigestUnpack 670 ++ haltFail ++ haltOk ++ verifyMain) ?_ (by
        simp only [List.length_append, List.length_singleton, procMemcpyBytes_length,
          procZeroWords_length, procMemcpyWords_length]; rfl)
  simp only [verifyCode, verifyHelpers, List.append_assoc]

theorem codeAt_verify_chain :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * OFF_CHAIN)) procChain := by
  refine codeAt_helper_slice
    ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ procMemcpyBytes ++ procZeroWords ++ procMemcpyWords ++
      procCheckZeroWords) procChain
    (procMerkleClimb ++ procSortWords ++ procOctCount ++ procOctMerge ++
      procWotsDigestUnpack 670 ++ haltFail ++ haltOk ++ verifyMain) ?_ (by
        simp only [List.length_append, List.length_singleton, procMemcpyBytes_length,
          procZeroWords_length, procMemcpyWords_length, procCheckZeroWords_length]; rfl)
  simp only [verifyCode, verifyHelpers, List.append_assoc]

theorem codeAt_verify_merkleClimb :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * OFF_MERKLE_CLIMB)) procMerkleClimb := by
  refine codeAt_helper_slice
    ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ procMemcpyBytes ++ procZeroWords ++ procMemcpyWords ++
      procCheckZeroWords ++ procChain) procMerkleClimb
    (procSortWords ++ procOctCount ++ procOctMerge ++
      procWotsDigestUnpack 670 ++ haltFail ++ haltOk ++ verifyMain) ?_ (by
        simp only [List.length_append, List.length_singleton, procMemcpyBytes_length,
          procZeroWords_length, procMemcpyWords_length, procCheckZeroWords_length,
          procChain_length]; rfl)
  simp only [verifyCode, verifyHelpers, List.append_assoc]

theorem codeAt_verify_sortWords :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * OFF_SORT_WORDS)) procSortWords := by
  refine codeAt_helper_slice
    ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ procMemcpyBytes ++ procZeroWords ++ procMemcpyWords ++
      procCheckZeroWords ++ procChain ++ procMerkleClimb) procSortWords
    (procOctCount ++ procOctMerge ++ procWotsDigestUnpack 670 ++
      haltFail ++ haltOk ++ verifyMain) ?_ (by
        simp only [List.length_append, List.length_singleton, procMemcpyBytes_length,
          procZeroWords_length, procMemcpyWords_length, procCheckZeroWords_length,
          procChain_length, procMerkleClimb_length]; rfl)
  simp only [verifyCode, verifyHelpers, List.append_assoc]

theorem codeAt_verify_octCount :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * OFF_OCT_COUNT)) procOctCount := by
  refine codeAt_helper_slice
    ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ procMemcpyBytes ++ procZeroWords ++ procMemcpyWords ++
      procCheckZeroWords ++ procChain ++ procMerkleClimb ++ procSortWords) procOctCount
    (procOctMerge ++ procWotsDigestUnpack 670 ++ haltFail ++ haltOk ++ verifyMain) ?_ (by
        simp only [List.length_append, List.length_singleton, procMemcpyBytes_length,
          procZeroWords_length, procMemcpyWords_length, procCheckZeroWords_length,
          procChain_length, procMerkleClimb_length, procSortWords_length]; rfl)
  simp only [verifyCode, verifyHelpers, List.append_assoc]

theorem codeAt_verify_octMerge :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * OFF_OCT_MERGE)) procOctMerge := by
  refine codeAt_helper_slice
    ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ procMemcpyBytes ++ procZeroWords ++ procMemcpyWords ++
      procCheckZeroWords ++ procChain ++ procMerkleClimb ++ procSortWords ++ procOctCount)
    procOctMerge
    (procWotsDigestUnpack 670 ++ haltFail ++ haltOk ++ verifyMain) ?_ (by
        simp only [List.length_append, List.length_singleton, procMemcpyBytes_length,
          procZeroWords_length, procMemcpyWords_length, procCheckZeroWords_length,
          procChain_length, procMerkleClimb_length, procSortWords_length, procOctCount_length]; rfl)
  simp only [verifyCode, verifyHelpers, List.append_assoc]

theorem codeAt_verify_digestUnpack :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * OFF_DIGEST_UNPACK)) (procWotsDigestUnpack 670) := by
  refine codeAt_helper_slice
    ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ procMemcpyBytes ++ procZeroWords ++ procMemcpyWords ++
      procCheckZeroWords ++ procChain ++ procMerkleClimb ++ procSortWords ++ procOctCount ++
      procOctMerge)
    (procWotsDigestUnpack 670)
    (haltFail ++ haltOk ++ verifyMain) ?_ (by
        simp only [List.length_append, List.length_singleton, procMemcpyBytes_length,
          procZeroWords_length, procMemcpyWords_length, procCheckZeroWords_length,
          procChain_length, procMerkleClimb_length, procSortWords_length, procOctCount_length,
          procOctMerge_length]; rfl)
  simp only [verifyCode, verifyHelpers, List.append_assoc]

theorem codeAt_verify_haltFail :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * OFF_HALT_FAIL)) haltFail := by
  refine codeAt_helper_slice
    ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ procMemcpyBytes ++ procZeroWords ++ procMemcpyWords ++
      procCheckZeroWords ++ procChain ++ procMerkleClimb ++ procSortWords ++ procOctCount ++
      procOctMerge ++ procWotsDigestUnpack 670)
    haltFail
    (haltOk ++ verifyMain) ?_ (by
        simp only [List.length_append, List.length_singleton, procMemcpyBytes_length,
          procZeroWords_length, procMemcpyWords_length, procCheckZeroWords_length,
          procChain_length, procMerkleClimb_length, procSortWords_length, procOctCount_length,
          procOctMerge_length, procWotsDigestUnpack_length]; rfl)
  simp only [verifyCode, verifyHelpers, List.append_assoc]

theorem codeAt_verify_haltOk :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * OFF_HALT_OK)) haltOk := by
  refine codeAt_helper_slice
    ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ procMemcpyBytes ++ procZeroWords ++ procMemcpyWords ++
      procCheckZeroWords ++ procChain ++ procMerkleClimb ++ procSortWords ++ procOctCount ++
      procOctMerge ++ procWotsDigestUnpack 670 ++ haltFail)
    haltOk
    verifyMain ?_ (by
        simp only [List.length_append, List.length_singleton, procMemcpyBytes_length,
          procZeroWords_length, procMemcpyWords_length, procCheckZeroWords_length,
          procChain_length, procMerkleClimb_length, procSortWords_length, procOctCount_length,
          procOctMerge_length, procWotsDigestUnpack_length, haltFail_length]; rfl)
  simp only [verifyCode, verifyHelpers, List.append_assoc]

theorem codeAt_verify_stageHmsg :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * IDX_HMSG)) stageHmsg := by
  refine codeAt_helper_slice ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ verifyHelpers) stageHmsg
    (stageCpors ++ stageHt ++ stagePkCheck) ?_ (by
      simp only [List.length_append, List.length_singleton, verifyHelpers_length]; rfl)
  simp only [verifyCode, verifyMain, List.append_assoc]

theorem codeAt_verify_stageCpors :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * IDX_CPORS)) stageCpors := by
  refine codeAt_helper_slice ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ verifyHelpers ++ stageHmsg) stageCpors
    (stageHt ++ stagePkCheck) ?_ (by
      simp only [List.length_append, List.length_singleton, verifyHelpers_length,
        stageHmsg_length]; rfl)
  simp only [verifyCode, verifyMain, List.append_assoc]

theorem codeAt_verify_stageHt :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * IDX_HT)) stageHt := by
  refine codeAt_helper_slice
    ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ verifyHelpers ++ stageHmsg ++ stageCpors) stageHt
    stagePkCheck ?_ (by
      simp only [List.length_append, List.length_singleton, verifyHelpers_length,
        stageHmsg_length, stageCpors_length]; rfl)
  simp only [verifyCode, verifyMain, List.append_assoc]

theorem codeAt_verify_stagePkCheck :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * IDX_PK)) stagePkCheck := by
  refine codeAt_helper_slice
    ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ verifyHelpers ++ stageHmsg ++ stageCpors ++ stageHt)
    stagePkCheck [] ?_ (by
      simp only [List.length_append, List.length_singleton, verifyHelpers_length,
        stageHmsg_length, stageCpors_length, stageHt_length]; rfl)
  simp only [verifyCode, verifyMain, List.append_assoc, List.append_nil]

end ShrincsGolfCandidate.W3.Prog
