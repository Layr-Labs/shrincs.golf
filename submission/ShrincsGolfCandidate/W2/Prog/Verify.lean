import ShrincsGolfCandidate.W2.Prog.Common

/-!
# Wave 2 (`S = 4,243 B`) Clean-Room RV64IM Verifier Image (`verifyImage`)

Compact, stack-free, verified RV64IM verifier (`402` instructions = `1,608 B`, `image.data = []`).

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
  - `stageHmsg`    (`197..236`, 40 insns): `qHmsg`, PoW `< 111` early reject, `DIGEST` & `pos`
  - `stageFors`    (`237..306`, 70 insns): 8 FORS trees (`qForsLeaf` + `procForsClimb`) + `qForsRoots`
  - `stageHt`      (`307..397`, 91 insns): 5 HT layers `(9,9,9,8,8)` (`qDigestC` + early reject + 20 chains + `qWotsPk` + `procXmssClimb`)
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
def IDX_FORS          : Nat := 233
def IDX_HT            : Nat := 303
def IDX_PK            : Nat := 394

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

/-- Stage 1 (`idx 197..236`, 40 insns): init `gp`, compute `qHmsg`, PoW `< 111` early reject, save `DIGEST` & `pos`. -/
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
  [ ld   t0 gp 0x180#12,                    -- 216: w0
    slli t0 t0 40#6,                        -- 217: powVal = low 24 bits of w0
    srli t0 t0 40#6,                        -- 218
    addi t1 zero 110#12,                    -- 219: POW_THRESH = 110
    bltu t0 t1 8#13,                        -- 220: if powVal < 110, continue (-> 226)
    j    (back21 221 OFF_HALT_FAIL),        -- 221: early reject!
    ld   t0 gp 0x180#12,                    -- 222: save HASH_OUT[0..32) -> DIGEST
    sd   gp t0 0x1C0#12,                    -- 223
    ld   t0 gp 0x188#12,                    -- 224
    sd   gp t0 0x1C8#12,                    -- 225
    ld   t0 gp 0x190#12,                    -- 226
    sd   gp t0 0x1D0#12,                    -- 227
    ld   t0 gp 0x198#12,                    -- 228
    sd   gp t0 0x1D8#12,                    -- 229
    ld   s0 gp 0x1C8#12,                    -- 230: w1
    slli s0 s0 21#6,                        -- 231: pos = low 43 bits of w1
    srli s0 s0 21#6 ]                       -- 232: s0 := pos

/-- Stage 2 (`idx 233..302`, 70 insns): 8 FORS trees (`qForsLeaf` + `procForsClimb`) + `qForsRoots`. -/
def stageFors : List (BitVec 32) :=
  [ addi s1 zero 0#12,                      -- 233: t := 0
    addi s2 zero 0x94#12,                   -- 234: sigPtr := ADDR_SIGNATURE + 20 (0x94)
    ld   s3 gp 0x1D0#12,                    -- 235: idxWord := DIGEST.w2
    addi s5 gp 0x200#12,                    -- 236: forsRootDst := FORS_ROOTS
    addi t0 zero 4#12,                      -- 237: FORS loop start
    bne  s1 t0 8#13,                        -- 238: if t != 4, skip reload (-> 244)
    ld   s3 gp 0x1D8#12,                    -- 239: idxWord := DIGEST.w3
    slli s4 s3 50#6,                        -- 240: leafIdx := low 14 bits of idxWord
    srli s4 s4 50#6,                        -- 241
    srli s3 s3 14#6,                        -- 242: idxWord >>= 14
    slli t0 s0 16#6,                        -- 243: qForsLeaf hdrW0 := 0x09 | (pos << 16)
    ori  t0 t0 9#12,                        -- 244
    sd   gp t0 0#12,                        -- 245
    slli t0 s4 16#6,                        -- 246: qForsLeaf hdrW1 := t | (leafIdx << 16)
    or   t0 s1 t0,                          -- 247
    sd   gp t0 8#12,                        -- 248
    addi a0 gp 16#12,                       -- 249: copy skVal[16] (sigPtr -> HASH_IN+16)
    mv   a1 s2,                             -- 250
    addi a2 zero 16#12,                     -- 251
    callBack 252 OFF_MEMCPY_BYTES,          -- 252
    addi s2 s2 16#12,                       -- 253: sigPtr += 16
    sd   gp zero 32#12,                     -- 254: zero HASH_IN[32..64)
    sd   gp zero 40#12,                     -- 255
    sd   gp zero 48#12,                     -- 256
    sd   gp zero 56#12 ] ++                 -- 257
  hashScratch 0#12 64#12 0x180#12 ++        -- 258..266: qForsLeaf (1 block)
  [ ld   t0 gp 0x180#12,                    -- 263: copy HASH_OUT[0..16) -> CUR_NODE
    sd   gp t0 0x1A0#12,                    -- 264
    ld   t0 gp 0x188#12,                    -- 265
    sd   gp t0 0x1A8#12,                    -- 266
    addi a0 zero 14#12,                     -- 267: procForsClimb(14, 0x0A|(pos<<16), leafIdx, sigPtr, t)
    slli a1 s0 16#6,                        -- 268
    ori  a1 a1 10#12,                       -- 269
    mv   a2 s4,                             -- 270
    mv   a3 s2,                             -- 271
    mv   a5 s1,                             -- 272
    callBack 273 OFF_FORS_CLIMB,            -- 273
    addi s2 s2 224#12,                      -- 274: sigPtr += 14 * 16 = 224
    ld   t0 gp 0x1A0#12,                    -- 275: store CUR_NODE -> FORS_ROOTS[t]
    sd   s5 t0 0#12,                        -- 276
    ld   t0 gp 0x1A8#12,                    -- 277
    sd   s5 t0 8#12,                        -- 278
    addi s5 s5 16#12,                       -- 279: forsRootDst += 16
    addi s1 s1 1#12,                        -- 280: t += 1
    addi t0 zero 8#12,                      -- 281
    bltu s1 t0 (back13 282 237),            -- 282: loop while t < 8
    slli t0 s0 16#6,                        -- 283: qForsRoots hdrW0 := 0x0B | (pos << 16)
    ori  t0 t0 11#12,                       -- 284
    sd   gp t0 0#12,                        -- 285
    sd   gp zero 8#12,                      -- 286: qForsRoots hdrW1 := 0
    addi a0 gp 16#12,                       -- 287: copy 16 words (FORS_ROOTS -> HASH_IN+16)
    addi a1 gp 0x200#12,                    -- 288
    addi a2 zero 16#12,                     -- 289
    callBack 290 OFF_MEMCPY_WORDS,          -- 290
    addi a0 gp 144#12,                      -- 291: zero 6 words (HASH_IN+144..192)
    addi a1 zero 6#12,                      -- 292
    callBack 293 OFF_ZERO_WORDS ] ++        -- 293
  hashScratch 0#12 192#12 0x180#12 ++       -- 294..302: qForsRoots (3 blocks)
  [ ld   t0 gp 0x180#12,                    -- 299: copy HASH_OUT[0..16) -> CUR_NODE (forsRoot)
    sd   gp t0 0x1A0#12,                    -- 300
    ld   t0 gp 0x188#12,                    -- 301
    sd   gp t0 0x1A8#12 ]                   -- 302

/-- Stage 3 (`idx 303..393`, 91 insns): 5 hypertree layers `(9,9,9,8,8)` with early reject on bad `digestC`. -/
def stageHt : List (BitVec 32) :=
  [ addi s1 zero 0#12,                      -- 303: layer := 0
    addi t0 zero 3#12,                      -- 304: HT layer loop start
    bgeu s1 t0 (fwd13 305 310),             -- 305: if layer >= 3, hp := 8 (-> 314)
    addi s3 zero 9#12,                      -- 306: hp := 9
    andi s4 s0 0x1FF#12,                    -- 307: leafIdx := remPos & 511
    srli s0 s0 9#6,                         -- 308: remPos := remPos >> 9 (treeIdx)
    j    (fwd21 309 313),                   -- 309: -> 317
    addi s3 zero 8#12,                      -- 310: hp := 8
    andi s4 s0 0xFF#12,                     -- 311: leafIdx := remPos & 255
    srli s0 s0 8#6,                         -- 312: remPos := remPos >> 8 (treeIdx)
    slli t0 s1 8#6,                         -- 313: s8 := (layer << 8) | (treeIdx << 16)
    slli s8 s0 16#6,                        -- 314
    or   s8 s8 t0,                          -- 315
    addi a0 gp 0#12,                        -- 316: zero 8 words of HASH_IN
    addi a1 zero 8#12,                      -- 317
    callBack 318 OFF_ZERO_WORDS,            -- 318
    ori  t0 s8 7#12,                        -- 319: qDigestC hdrW0 := 0x07 | s8
    sd   gp t0 0#12,                        -- 320
    sd   gp s4 8#12,                        -- 321: qDigestC hdrW1 := leafIdx
    ld   t0 gp 0x1A0#12,                    -- 322: copy CUR_NODE (msgRoot) -> HASH_IN+16
    sd   gp t0 16#12,                       -- 323
    ld   t0 gp 0x1A8#12,                    -- 324
    sd   gp t0 24#12,                       -- 325
    addi a0 gp 32#12,                       -- 326: copy wotsCtr[3] (sigPtr -> HASH_IN+32)
    mv   a1 s2,                             -- 327
    addi a2 zero 3#12,                      -- 328
    callBack 329 OFF_MEMCPY_BYTES,          -- 329
    addi s2 s2 3#12 ] ++                    -- 330: sigPtr += 3
  hashScratch 0#12 64#12 0x180#12 ++        -- 331..339: qDigestC (1 block)
  [ callBack 336 OFF_DIGEST_UNPACK,         -- 336: check wotsDigestGood & unpack WOTS_DIGITS
    bne  a0 zero 8#13,                      -- 337: if good, continue (-> 343)
    j    (back21 338 OFF_HALT_FAIL),        -- 338: early reject!
    addi s6 zero 0#12,                      -- 339: c := 0
    addi s7 gp 0x280#12,                    -- 340: wotsPkDst := WOTS_PK
    addi s9 gp 0x400#12,                    -- 341: digitsPtr := WOTS_DIGITS
    addi a0 gp 0x1A0#12,                    -- 342: WOTS chain loop: copy wotsSig[c] -> CUR_NODE
    mv   a1 s2,                             -- 343
    addi a2 zero 16#12,                     -- 344
    callBack 345 OFF_MEMCPY_BYTES,          -- 345
    addi s2 s2 16#12,                       -- 346: sigPtr += 16
    lbu  t0 s9 0#12,                        -- 347: d := WOTS_DIGITS[c]
    addi s9 s9 1#12,                        -- 348: digitsPtr += 1
    addi t1 zero 63#12,                     -- 349
    sub  a0 t1 t0,                          -- 350: steps := 63 - d
    ori  a1 s8 4#12,                        -- 351: qChain hdrW0 := 0x04 | s8
    slli t1 s6 16#6,                        -- 352: qChain hdrW1 := leafIdx | (c << 16) | (d << 32)
    or   a2 s4 t1,                          -- 353
    slli t0 t0 32#6,                        -- 354
    or   a2 a2 t0,                          -- 355
    callBack 356 OFF_WOTS_CHAIN,            -- 356: procWotsChain
    ld   t0 gp 0x1A0#12,                    -- 357: store CUR_NODE -> WOTS_PK[c]
    sd   s7 t0 0#12,                        -- 358
    ld   t0 gp 0x1A8#12,                    -- 359
    sd   s7 t0 8#12,                        -- 360
    addi s7 s7 16#12,                       -- 361: wotsPkDst += 16
    addi s6 s6 1#12,                        -- 362: c += 1
    addi t0 zero 20#12,                     -- 363
    bltu s6 t0 (back13 364 342),            -- 364: loop while c < 20
    ori  t0 s8 5#12,                        -- 365: qWotsPk hdrW0 := 0x05 | s8
    sd   gp t0 0#12,                        -- 366
    sd   gp s4 8#12,                        -- 367: qWotsPk hdrW1 := leafIdx
    addi a0 gp 16#12,                       -- 368: copy 40 words (WOTS_PK -> HASH_IN+16)
    addi a1 gp 0x280#12,                    -- 369
    addi a2 zero 40#12,                     -- 370
    callBack 371 OFF_MEMCPY_WORDS,          -- 371
    addi a0 gp 336#12,                      -- 372: zero 6 words (HASH_IN+336..384)
    addi a1 zero 6#12,                      -- 373
    callBack 374 OFF_ZERO_WORDS ] ++        -- 374
  hashScratch 0#12 384#12 0x180#12 ++       -- 375..383: qWotsPk (6 blocks)
  [ ld   t0 gp 0x180#12,                    -- 380: copy HASH_OUT[0..16) -> CUR_NODE (leafPk)
    sd   gp t0 0x1A0#12,                    -- 381
    ld   t0 gp 0x188#12,                    -- 382
    sd   gp t0 0x1A8#12,                    -- 383
    mv   a0 s3,                             -- 384: procXmssClimb(hp, 0x06 | s8, leafIdx, sigPtr)
    ori  a1 s8 6#12,                        -- 385
    mv   a2 s4,                             -- 386
    mv   a3 s2,                             -- 387
    callBack 388 OFF_XMSS_CLIMB,            -- 388
    slli t0 s3 4#6,                         -- 389: sigPtr += 16 * hp
    add  s2 s2 t0,                          -- 390
    addi s1 s1 1#12,                        -- 391: layer += 1
    addi t0 zero 5#12,                      -- 392
    bltu s1 t0 (back13 393 304) ]           -- 393: loop while layer < 5

/-- Stage 4 (`idx 394..401`, 8 insns): compare recovered root in `CUR_NODE` with `publicKey` (`0x40`). -/
def stagePkCheck : List (BitVec 32) :=
  [ ld   t0 gp 0x1A0#12,                    -- 394
    ld   t1 zero 0x40#12,                   -- 395
    bne  t0 t1 20#13,                       -- 396: mismatch -> 405
    ld   t0 gp 0x1A8#12,                    -- 397
    ld   t1 zero 0x48#12,                   -- 398
    bne  t0 t1 8#13,                        -- 399: mismatch -> 405
    j    (back21 400 OFF_HALT_OK),          -- 400: accept!
    j    (back21 401 OFF_HALT_FAIL) ]       -- 401: reject!

def verifyMain : List (BitVec 32) :=
  stageHmsg ++ stageFors ++ stageHt ++ stagePkCheck

def verifyCode : List (BitVec 32) :=
  [j (fwd21 0 OFF_VERIFY_MAIN)] ++ verifyHelpers ++ verifyMain

/-- Clean-room Wave 2 RV64IM verifier image (`402` insns = `1,608 B`, `data = []`). -/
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

theorem stageHmsg_length : stageHmsg.length = 36 := by
  simp only [stageHmsg, hashScratch, List.length_append]; rfl

theorem stageFors_length : stageFors.length = 70 := by
  simp only [stageFors, hashScratch, List.length_append]; rfl

theorem stageHt_length : stageHt.length = 91 := by
  simp only [stageHt, hashScratch, List.length_append]; rfl

theorem stagePkCheck_length : stagePkCheck.length = 8 := rfl

theorem verifyMain_length : verifyMain.length = 205 := by
  simp only [verifyMain, List.length_append, stageHmsg_length, stageFors_length,
    stageHt_length, stagePkCheck_length]

theorem verifyCode_length : verifyCode.length = 402 := by
  simp only [verifyCode, List.length_append, List.length_singleton, verifyHelpers_length,
    verifyMain_length]

theorem verifyImage_valid : verifyImage.Valid W2_SIZES W2_LAYOUT :=
  W2_image_valid verifyImage rfl (by
    have hlen : verifyImage.code.length = 402 := verifyCode_length
    rw [hlen]; decide)

/-! ### `CodeAt` slices for every helper and stage in `verifyImage` -/

theorem codeAt_verifyCode :
    CodeAt verifyImage 0x1000#64 verifyCode :=
  codeAt_of_image_code (image := verifyImage) (by
    have hlen : verifyImage.code.length = 402 := verifyCode_length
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
