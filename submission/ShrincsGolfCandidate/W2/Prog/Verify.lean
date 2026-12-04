import ShrincsGolfCandidate.W2.Prog.Common

/-!
# Wave 2A (`S = 4,228 B`) Clean-Room RV64IM Verifier Image (`verifyImage`)

Compact, stack-free, verified RV64IM verifier (`406` instructions = `1,624 B`, `image.data = []`).

## Program Layout (entry at `0x1000`)
- `idx 0`   (`0x1000`): jump to `verifyMain` (`idx 197`, `0x1314`)
- `idx 1`   (`0x1004`): `procMemcpyBytes` (8 insns)
- `idx 9`   (`0x1024`): `procZeroWords` (6 insns)
- `idx 15`  (`0x103C`): `procMemcpyWords` (8 insns)
- `idx 23`  (`0x105C`): `procWotsChain` (32 insns)
- `idx 55`  (`0x10DC`): `procXmssClimb` (52 insns)
- `idx 107` (`0x11B0`): `procForsClimb` (54 insns)
- `idx 161` (`0x1288`): `procWotsDigestUnpack` (30 insns)
- `idx 191` (`0x1300`): `haltFail` (3 insns)
- `idx 194` (`0x130C`): `haltOk` (3 insns)
- `idx 197` (`0x1314`): `verifyMain` (`209` insns):
  - `stageHmsg`    (`197..236`, 40 insns): `qHmsg`, PoW `< 150` early reject, `DIGEST` & `pos`
  - `stageFors`    (`237..306`, 70 insns): 8 FORS trees of height `14×6, 13×2` (`qForsLeaf` + `procForsClimb`) + `qForsRoots`
  - `stageHt`      (`307..397`, 91 insns): 5 HT layers `(9,9,9,9,8)` (`qDigestC` + early reject + 20 chains + `qWotsPk` + `procXmssClimb`)
  - `stagePkCheck` (`398..405`,  8 insns): 16B `CUR_NODE == publicKey` check -> `haltOk`/`haltFail`
-/

namespace ShrincsGolfCandidate.W2.Prog
open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.ShrincsRv ShrincsGolfCandidate.W2.Asm

/-! ### Helper index table & PC-relative branch/call builders -/

def OFF_MEMCPY_BYTES  : Nat := 1
def OFF_ZERO_WORDS    : Nat := 9
def OFF_MEMCPY_WORDS  : Nat := 15
def OFF_WOTS_CHAIN    : Nat := 23
def OFF_XMSS_CLIMB    : Nat := 55
def OFF_FORS_CLIMB    : Nat := 107
def OFF_DIGEST_UNPACK : Nat := 161
def OFF_HALT_FAIL     : Nat := 191
def OFF_HALT_OK       : Nat := 194
def OFF_VERIFY_MAIN   : Nat := 197

def IDX_HMSG          : Nat := 197
def IDX_FORS          : Nat := 237
def IDX_HT            : Nat := 307
def IDX_PK            : Nat := 398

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
  procForsClimb ++
  procWotsDigestUnpack ++
  haltFail ++
  haltOk

/-- Stage 1 (`idx 197..236`, 40 insns): init `gp`, compute `qHmsg`, PoW `< 150` early reject, save `DIGEST` & `pos`. -/
def stageHmsg : List (BitVec 32) :=
  [ lui  gp 2#20,                           -- 197: gp := 0x2000
    addi a0 gp 0#12,                        -- 198: zero 8 words of HASH_IN
    addi a1 zero 8#12,                      -- 199
    callBack 200 OFF_ZERO_WORDS,            -- 200
    addi t0 zero 2#12,                      -- 201: HASH_IN[0] := TAG_HMSG (0x02)
    sb   gp t0 0#12,                        -- 202
    addi a0 gp 4#12,                        -- 203: copy powCtr[4] (sig+17 = 0x91 -> HASH_IN+4)
    addi a1 zero 0x91#12,                   -- 204
    addi a2 zero 4#12,                      -- 205
    callBack 206 OFF_MEMCPY_BYTES,          -- 206
    addi a0 gp 8#12,                        -- 207: copy msg[32] (0x00 -> HASH_IN+8, 4 words)
    addi a1 zero 0#12,                      -- 208
    addi a2 zero 4#12,                      -- 209
    callBack 210 OFF_MEMCPY_WORDS,          -- 210
    addi a0 gp 40#12,                       -- 211: copy R[17] (sig+0 = 0x80 -> HASH_IN+40)
    addi a1 zero 0x80#12,                   -- 212
    addi a2 zero 17#12,                     -- 213
    callBack 214 OFF_MEMCPY_BYTES ] ++      -- 214
  hashScratch 0#12 64#12 0x180#12 ++        -- 215..219: qHmsg (1 block)
  [ ld   t0 gp 0x180#12,                    -- 220: w0
    slli t0 t0 40#6,                        -- 221: powVal = low 24 bits of w0
    srli t0 t0 40#6,                        -- 222
    addi t1 zero 150#12,                    -- 223: POW_THRESH = 150
    bltu t0 t1 8#13,                        -- 224: if powVal < 150, continue (-> 226)
    j    (back21 225 OFF_HALT_FAIL),        -- 225: early reject!
    ld   t0 gp 0x180#12,                    -- 226: save HASH_OUT[0..32) -> DIGEST
    sd   gp t0 0x1C0#12,                    -- 227
    ld   t0 gp 0x188#12,                    -- 228
    sd   gp t0 0x1C8#12,                    -- 229
    ld   t0 gp 0x190#12,                    -- 230
    sd   gp t0 0x1D0#12,                    -- 231
    ld   t0 gp 0x198#12,                    -- 232
    sd   gp t0 0x1D8#12,                    -- 233
    ld   s0 gp 0x1C8#12,                    -- 234: w1
    slli s0 s0 20#6,                        -- 235: pos = low 44 bits of w1
    srli s0 s0 20#6 ]                       -- 236: s0 := pos

/-- Stage 2 (`idx 237..306`, 70 insns): 8 FORS trees (`qForsLeaf` + `procForsClimb`) + `qForsRoots`.
Trees `0..5` have height `14`, trees `6, 7` have height `13` (leaf index = 14-bit field `>> 1`). -/
def stageFors : List (BitVec 32) :=
  [ addi s1 zero 0#12,                      -- 237: t := 0
    addi s2 zero 0x95#12,                   -- 238: sigPtr := ADDR_SIGNATURE + 21 (0x95)
    ld   s3 gp 0x1D0#12,                    -- 239: idxWord := DIGEST.w2
    addi s5 gp 0x200#12,                    -- 240: forsRootDst := FORS_ROOTS
    addi t0 zero 4#12,                      -- 241: FORS loop start
    bne  s1 t0 8#13,                        -- 242: if t != 4, skip reload (-> 244)
    ld   s3 gp 0x1D8#12,                    -- 243: idxWord := DIGEST.w3
    sltiu s6 s1 6#12,                       -- 244: tall := (t < 6)
    addi s6 s6 13#12,                       -- 245: h := 13 + tall (tree height: 14 or 13)
    sub  t0 zero s6,                        -- 246: t0 := -h (low 6 bits = 64 - h)
    slli s4 s3 50#6,                        -- 247: leafIdx := (low 14 bits of idxWord) >> (14 - h)
    srl  s4 s4 t0,                          -- 248
    srli s3 s3 14#6,                        -- 249: idxWord >>= 14
    slli t0 s0 16#6,                        -- 250: qForsLeaf hdrW0 := 0x09 | (pos << 16)
    ori  t0 t0 9#12,                        -- 251
    sd   gp t0 0#12,                        -- 252
    slli t0 s4 16#6,                        -- 253: qForsLeaf hdrW1 := t | (leafIdx << 16)
    or   t0 s1 t0,                          -- 254
    sd   gp t0 8#12,                        -- 255
    addi a0 gp 16#12,                       -- 256: copy skVal[16] (sigPtr -> HASH_IN+16)
    mv   a1 s2,                             -- 257
    addi a2 zero 16#12,                     -- 258
    callBack 259 OFF_MEMCPY_BYTES,          -- 259
    addi s2 s2 16#12,                       -- 260: sigPtr += 16
    sd   gp zero 32#12,                     -- 261: zero HASH_IN[32..64)
    sd   gp zero 40#12,                     -- 262
    sd   gp zero 48#12,                     -- 263
    sd   gp zero 56#12 ] ++                 -- 264
  hashScratch 0#12 64#12 0x1A0#12 ++        -- 265..269: qForsLeaf (1 block), digest straight into CUR_NODE
  [ mv   a0 s6,                             -- 270: procForsClimb(h, 0x0A|(pos<<16), leafIdx, sigPtr, t)
    slli a1 s0 16#6,                        -- 271
    ori  a1 a1 10#12,                       -- 272
    mv   a2 s4,                             -- 273
    mv   a3 s2,                             -- 274
    mv   a5 s1,                             -- 275
    callBack 276 OFF_FORS_CLIMB,            -- 276
    slli t0 s6 4#6,                         -- 277: sigPtr += 16 * h
    add  s2 s2 t0,                          -- 278
    ld   t0 gp 0x1A0#12,                    -- 279: store CUR_NODE -> FORS_ROOTS[t]
    sd   s5 t0 0#12,                        -- 280
    ld   t0 gp 0x1A8#12,                    -- 281
    sd   s5 t0 8#12,                        -- 282
    addi s5 s5 16#12,                       -- 283: forsRootDst += 16
    addi s1 s1 1#12,                        -- 284: t += 1
    addi t0 zero 8#12,                      -- 285
    bltu s1 t0 (back13 286 241),            -- 286: loop while t < 8
    slli t0 s0 16#6,                        -- 287: qForsRoots hdrW0 := 0x0B | (pos << 16)
    ori  t0 t0 11#12,                       -- 288
    sd   gp t0 0#12,                        -- 289
    sd   gp zero 8#12,                      -- 290: qForsRoots hdrW1 := 0
    addi a0 gp 16#12,                       -- 291: copy 16 words (FORS_ROOTS -> HASH_IN+16)
    addi a1 gp 0x200#12,                    -- 292
    addi a2 zero 16#12,                     -- 293
    callBack 294 OFF_MEMCPY_WORDS,          -- 294
    addi a0 gp 144#12,                      -- 295: zero 6 words (HASH_IN+144..192)
    addi a1 zero 6#12,                      -- 296
    callBack 297 OFF_ZERO_WORDS ] ++        -- 297
  hashScratch 0#12 192#12 0x180#12 ++       -- 298..302: qForsRoots (3 blocks)
  [ ld   t0 gp 0x180#12,                    -- 303: copy HASH_OUT[0..16) -> CUR_NODE (forsRoot)
    sd   gp t0 0x1A0#12,                    -- 304
    ld   t0 gp 0x188#12,                    -- 305
    sd   gp t0 0x1A8#12 ]                   -- 306

/-- Stage 3 (`idx 307..397`, 91 insns): 5 hypertree layers `(9,9,9,9,8)` with early reject on bad `digestC`. -/
def stageHt : List (BitVec 32) :=
  [ addi s1 zero 0#12,                      -- 307: layer := 0
    addi t0 zero 4#12,                      -- 308: HT layer loop start
    bgeu s1 t0 (fwd13 309 314),             -- 309: if layer >= 4, hp := 8 (-> 314)
    addi s3 zero 9#12,                      -- 310: hp := 9
    andi s4 s0 0x1FF#12,                    -- 311: leafIdx := remPos & 511
    srli s0 s0 9#6,                         -- 312: remPos := remPos >> 9 (treeIdx)
    j    (fwd21 313 317),                   -- 313: -> 317
    addi s3 zero 8#12,                      -- 314: hp := 8
    andi s4 s0 0xFF#12,                     -- 315: leafIdx := remPos & 255
    srli s0 s0 8#6,                         -- 316: remPos := remPos >> 8 (treeIdx)
    slli t0 s1 8#6,                         -- 317: s8 := (layer << 8) | (treeIdx << 16)
    slli s8 s0 16#6,                        -- 318
    or   s8 s8 t0,                          -- 319
    addi a0 gp 0#12,                        -- 320: zero 8 words of HASH_IN
    addi a1 zero 8#12,                      -- 321
    callBack 322 OFF_ZERO_WORDS,            -- 322
    ori  t0 s8 7#12,                        -- 323: qDigestC hdrW0 := 0x07 | s8
    sd   gp t0 0#12,                        -- 324
    sd   gp s4 8#12,                        -- 325: qDigestC hdrW1 := leafIdx
    ld   t0 gp 0x1A0#12,                    -- 326: copy CUR_NODE (msgRoot) -> HASH_IN+16
    sd   gp t0 16#12,                       -- 327
    ld   t0 gp 0x1A8#12,                    -- 328
    sd   gp t0 24#12,                       -- 329
    addi a0 gp 32#12,                       -- 330: copy wotsCtr[3] (sigPtr -> HASH_IN+32)
    mv   a1 s2,                             -- 331
    addi a2 zero 3#12,                      -- 332
    callBack 333 OFF_MEMCPY_BYTES,          -- 333
    addi s2 s2 3#12 ] ++                    -- 334: sigPtr += 3
  hashScratch 0#12 64#12 0x180#12 ++        -- 335..339: qDigestC (1 block)
  [ callBack 340 OFF_DIGEST_UNPACK,         -- 340: check wotsDigestGood & unpack WOTS_DIGITS
    bne  a0 zero 8#13,                      -- 341: if good, continue (-> 343)
    j    (back21 342 OFF_HALT_FAIL),        -- 342: early reject!
    addi s6 zero 0#12,                      -- 343: c := 0
    addi s7 gp 0x280#12,                    -- 344: wotsPkDst := WOTS_PK
    addi s9 gp 0x400#12,                    -- 345: digitsPtr := WOTS_DIGITS
    addi a0 gp 0x1A0#12,                    -- 346: WOTS chain loop: copy wotsSig[c] -> CUR_NODE
    mv   a1 s2,                             -- 347
    addi a2 zero 16#12,                     -- 348
    callBack 349 OFF_MEMCPY_BYTES,          -- 349
    addi s2 s2 16#12,                       -- 350: sigPtr += 16
    lbu  t0 s9 0#12,                        -- 351: d := WOTS_DIGITS[c]
    addi s9 s9 1#12,                        -- 352: digitsPtr += 1
    addi t1 zero 63#12,                     -- 353
    sub  a0 t1 t0,                          -- 354: steps := 63 - d
    ori  a1 s8 4#12,                        -- 355: qChain hdrW0 := 0x04 | s8
    slli t1 s6 16#6,                        -- 356: qChain hdrW1 := leafIdx | (c << 16) | (d << 32)
    or   a2 s4 t1,                          -- 357
    slli t0 t0 32#6,                        -- 358
    or   a2 a2 t0,                          -- 359
    callBack 360 OFF_WOTS_CHAIN,            -- 360: procWotsChain
    ld   t0 gp 0x1A0#12,                    -- 361: store CUR_NODE -> WOTS_PK[c]
    sd   s7 t0 0#12,                        -- 362
    ld   t0 gp 0x1A8#12,                    -- 363
    sd   s7 t0 8#12,                        -- 364
    addi s7 s7 16#12,                       -- 365: wotsPkDst += 16
    addi s6 s6 1#12,                        -- 366: c += 1
    addi t0 zero 20#12,                     -- 367
    bltu s6 t0 (back13 368 346),            -- 368: loop while c < 20
    ori  t0 s8 5#12,                        -- 369: qWotsPk hdrW0 := 0x05 | s8
    sd   gp t0 0#12,                        -- 370
    sd   gp s4 8#12,                        -- 371: qWotsPk hdrW1 := leafIdx
    addi a0 gp 16#12,                       -- 372: copy 40 words (WOTS_PK -> HASH_IN+16)
    addi a1 gp 0x280#12,                    -- 373
    addi a2 zero 40#12,                     -- 374
    callBack 375 OFF_MEMCPY_WORDS,          -- 375
    addi a0 gp 336#12,                      -- 376: zero 6 words (HASH_IN+336..384)
    addi a1 zero 6#12,                      -- 377
    callBack 378 OFF_ZERO_WORDS ] ++        -- 378
  hashScratch 0#12 384#12 0x180#12 ++       -- 379..383: qWotsPk (6 blocks)
  [ ld   t0 gp 0x180#12,                    -- 384: copy HASH_OUT[0..16) -> CUR_NODE (leafPk)
    sd   gp t0 0x1A0#12,                    -- 385
    ld   t0 gp 0x188#12,                    -- 386
    sd   gp t0 0x1A8#12,                    -- 387
    mv   a0 s3,                             -- 388: procXmssClimb(hp, 0x06 | s8, leafIdx, sigPtr)
    ori  a1 s8 6#12,                        -- 389
    mv   a2 s4,                             -- 390
    mv   a3 s2,                             -- 391
    callBack 392 OFF_XMSS_CLIMB,            -- 392
    slli t0 s3 4#6,                         -- 393: sigPtr += 16 * hp
    add  s2 s2 t0,                          -- 394
    addi s1 s1 1#12,                        -- 395: layer += 1
    addi t0 zero 5#12,                      -- 396
    bltu s1 t0 (back13 397 308) ]           -- 397: loop while layer < 5

/-- Stage 4 (`idx 398..405`, 8 insns): compare recovered root in `CUR_NODE` with `publicKey` (`0x40`). -/
def stagePkCheck : List (BitVec 32) :=
  [ ld   t0 gp 0x1A0#12,                    -- 398
    ld   t1 zero 0x40#12,                   -- 399
    bne  t0 t1 20#13,                       -- 400: mismatch -> 405
    ld   t0 gp 0x1A8#12,                    -- 401
    ld   t1 zero 0x48#12,                   -- 402
    bne  t0 t1 8#13,                        -- 403: mismatch -> 405
    j    (back21 404 OFF_HALT_OK),          -- 404: accept!
    j    (back21 405 OFF_HALT_FAIL) ]       -- 405: reject!

def verifyMain : List (BitVec 32) :=
  stageHmsg ++ stageFors ++ stageHt ++ stagePkCheck

def verifyCode : List (BitVec 32) :=
  [j (fwd21 0 OFF_VERIFY_MAIN)] ++ verifyHelpers ++ verifyMain

/-- Clean-room Wave 2A RV64IM verifier image (`406` insns = `1,624 B`, `data = []`). -/
def verifyImage : Image :=
  { code := verifyCode, data := [] }

theorem procMemcpyBytes_length : procMemcpyBytes.length = 8 := rfl
theorem procZeroWords_length   : procZeroWords.length   = 6 := rfl
theorem procMemcpyWords_length : procMemcpyWords.length = 8 := rfl
theorem haltFail_length        : haltFail.length        = 3 := rfl
theorem haltOk_length          : haltOk.length          = 3 := rfl

theorem verifyHelpers_length : verifyHelpers.length = 196 := by
  simp only [verifyHelpers, List.length_append, procMemcpyBytes_length, procZeroWords_length,
    procMemcpyWords_length, procWotsChain_length, procXmssClimb_length, procForsClimb_length,
    procWotsDigestUnpack_length, haltFail_length, haltOk_length]

theorem stageHmsg_length : stageHmsg.length = 40 := by
  simp only [stageHmsg, hashScratch, List.length_append]; rfl

theorem stageFors_length : stageFors.length = 70 := by
  simp only [stageFors, hashScratch, List.length_append]; rfl

theorem stageHt_length : stageHt.length = 91 := by
  simp only [stageHt, hashScratch, List.length_append]; rfl

theorem stagePkCheck_length : stagePkCheck.length = 8 := rfl

theorem verifyMain_length : verifyMain.length = 209 := by
  simp only [verifyMain, List.length_append, stageHmsg_length, stageFors_length,
    stageHt_length, stagePkCheck_length]

theorem verifyCode_length : verifyCode.length = 406 := by
  simp only [verifyCode, List.length_append, List.length_singleton, verifyHelpers_length,
    verifyMain_length]

theorem verifyImage_valid : verifyImage.Valid W2_SIZES W2_LAYOUT :=
  W2_image_valid verifyImage rfl (by
    have hlen : verifyImage.code.length = 406 := verifyCode_length
    rw [hlen]; decide)

/-! ### `CodeAt` slices for every helper and stage in `verifyImage` -/

theorem codeAt_verifyCode :
    CodeAt verifyImage 0x1000#64 verifyCode :=
  codeAt_of_image_code (image := verifyImage) (by
    have hlen : verifyImage.code.length = 406 := verifyCode_length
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
      procForsClimb ++ procWotsDigestUnpack ++ haltFail ++ haltOk ++ verifyMain) ?_ rfl
  simp only [verifyCode, verifyHelpers, List.append_assoc]

theorem codeAt_verify_zeroWords :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * OFF_ZERO_WORDS)) procZeroWords := by
  refine codeAt_helper_slice ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ procMemcpyBytes) procZeroWords
    (procMemcpyWords ++ procWotsChain ++ procXmssClimb ++
      procForsClimb ++ procWotsDigestUnpack ++ haltFail ++ haltOk ++ verifyMain) ?_ (by
        simp only [List.length_append, List.length_singleton, procMemcpyBytes_length]; rfl)
  simp only [verifyCode, verifyHelpers, List.append_assoc]

theorem codeAt_verify_memcpyWords :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * OFF_MEMCPY_WORDS)) procMemcpyWords := by
  refine codeAt_helper_slice
    ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ procMemcpyBytes ++ procZeroWords) procMemcpyWords
    (procWotsChain ++ procXmssClimb ++ procForsClimb ++ procWotsDigestUnpack ++
      haltFail ++ haltOk ++ verifyMain) ?_ (by
        simp only [List.length_append, List.length_singleton, procMemcpyBytes_length,
          procZeroWords_length]; rfl)
  simp only [verifyCode, verifyHelpers, List.append_assoc]

theorem codeAt_verify_wotsChain :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * OFF_WOTS_CHAIN)) procWotsChain := by
  refine codeAt_helper_slice
    ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ procMemcpyBytes ++ procZeroWords ++ procMemcpyWords)
    procWotsChain
    (procXmssClimb ++ procForsClimb ++ procWotsDigestUnpack ++ haltFail ++ haltOk ++ verifyMain) ?_ (by
        simp only [List.length_append, List.length_singleton, procMemcpyBytes_length,
          procZeroWords_length, procMemcpyWords_length]; rfl)
  simp only [verifyCode, verifyHelpers, List.append_assoc]

theorem codeAt_verify_xmssClimb :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * OFF_XMSS_CLIMB)) procXmssClimb := by
  refine codeAt_helper_slice
    ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ procMemcpyBytes ++ procZeroWords ++ procMemcpyWords ++ procWotsChain)
    procXmssClimb
    (procForsClimb ++ procWotsDigestUnpack ++ haltFail ++ haltOk ++ verifyMain) ?_ (by
        simp only [List.length_append, List.length_singleton, procMemcpyBytes_length,
          procZeroWords_length, procMemcpyWords_length, procWotsChain_length]; rfl)
  simp only [verifyCode, verifyHelpers, List.append_assoc]

theorem codeAt_verify_forsClimb :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * OFF_FORS_CLIMB)) procForsClimb := by
  refine codeAt_helper_slice
    ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ procMemcpyBytes ++ procZeroWords ++ procMemcpyWords ++
      procWotsChain ++ procXmssClimb)
    procForsClimb
    (procWotsDigestUnpack ++ haltFail ++ haltOk ++ verifyMain) ?_ (by
        simp only [List.length_append, List.length_singleton, procMemcpyBytes_length,
          procZeroWords_length, procMemcpyWords_length, procWotsChain_length, procXmssClimb_length]; rfl)
  simp only [verifyCode, verifyHelpers, List.append_assoc]

theorem codeAt_verify_digestUnpack :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * OFF_DIGEST_UNPACK)) procWotsDigestUnpack := by
  refine codeAt_helper_slice
    ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ procMemcpyBytes ++ procZeroWords ++ procMemcpyWords ++
      procWotsChain ++ procXmssClimb ++ procForsClimb)
    procWotsDigestUnpack
    (haltFail ++ haltOk ++ verifyMain) ?_ (by
        simp only [List.length_append, List.length_singleton, procMemcpyBytes_length,
          procZeroWords_length, procMemcpyWords_length, procWotsChain_length,
          procXmssClimb_length, procForsClimb_length]; rfl)
  simp only [verifyCode, verifyHelpers, List.append_assoc]

theorem codeAt_verify_haltFail :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * OFF_HALT_FAIL)) haltFail := by
  refine codeAt_helper_slice
    ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ procMemcpyBytes ++ procZeroWords ++ procMemcpyWords ++
      procWotsChain ++ procXmssClimb ++ procForsClimb ++ procWotsDigestUnpack)
    haltFail
    (haltOk ++ verifyMain) ?_ (by
        simp only [List.length_append, List.length_singleton, procMemcpyBytes_length,
          procZeroWords_length, procMemcpyWords_length, procWotsChain_length,
          procXmssClimb_length, procForsClimb_length, procWotsDigestUnpack_length]; rfl)
  simp only [verifyCode, verifyHelpers, List.append_assoc]

theorem codeAt_verify_haltOk :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * OFF_HALT_OK)) haltOk := by
  refine codeAt_helper_slice
    ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ procMemcpyBytes ++ procZeroWords ++ procMemcpyWords ++
      procWotsChain ++ procXmssClimb ++ procForsClimb ++ procWotsDigestUnpack ++ haltFail)
    haltOk
    verifyMain ?_ (by
        simp only [List.length_append, List.length_singleton, procMemcpyBytes_length,
          procZeroWords_length, procMemcpyWords_length, procWotsChain_length,
          procXmssClimb_length, procForsClimb_length, procWotsDigestUnpack_length,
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
