import ShrincsGolfCandidate.W2.Prog.Common

/-!
# Wave 2 (`S = 4,243 B`) Clean-Room RV64IM Verifier Image (`verifyImage`)

Compact, stack-free, verified RV64IM verifier (`396` instructions = `1,584 B`, `image.data = []`).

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
- `idx 197` (`0x1314`): `verifyMain` (`199` insns):
  - `stageHmsg`    (`197..227`, 31 insns): `qHmsg`, PoW `< 110` early reject, `DIGEST` & `pos`
  - `stageFors`    (`228..297`, 70 insns): 8 FORS trees (`qForsLeaf` + `procForsClimb`) + `qForsRoots`
  - `stageHt`      (`298..387`, 90 insns): 5 HT layers `(9,9,9,8,8)` (`qDigestC` + early reject + 20 chains + `qWotsPk` + `procXmssClimb`)
  - `stagePkCheck` (`388..395`,  8 insns): 16B `CUR_NODE == publicKey` check -> `haltOk`/`haltFail`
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
def IDX_FORS          : Nat := 228
def IDX_HT            : Nat := 298
def IDX_PK            : Nat := 388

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

/-- Stage 1 (`idx 197..227`, 31 insns): init `gp`, compute `qHmsg`, PoW `< 110` early reject, save `DIGEST` & `pos`. -/
def stageHmsg : List (BitVec 32) :=
  [ lui  gp 2#20,                           -- 197
    addi a0 gp 0#12,                        -- 198
    addi a1 zero 8#12,                      -- 199
    callBack 200 OFF_ZERO_WORDS,            -- 200
    addi t0 zero 2#12,                      -- 201
    sb   gp t0 0#12,                        -- 202
    addi a0 gp 8#12,                        -- 203
    addi a1 zero 0x80#12,                   -- 204
    addi a2 zero 20#12,                     -- 205
    callBack 206 OFF_MEMCPY_BYTES,          -- 206
    addi a0 gp 32#12,                       -- 207
    addi a1 zero 0#12,                      -- 208
    addi a2 zero 4#12,                      -- 209
    callBack 210 OFF_MEMCPY_WORDS ] ++      -- 210
  hashScratch 0#12 64#12 0x180#12 ++        -- 211..215: qHmsg (1 block)
  [ ld   t0 gp 0x180#12,                    -- 216
    slli t0 t0 40#6,                        -- 217
    srli t0 t0 40#6,                        -- 218
    addi t1 zero 110#12,                    -- 219
    bgeu t0 t1 (back13 220 OFF_HALT_FAIL),   -- 220
    ld   s0 gp 0x188#12,                    -- 221
    ld   t0 gp 0x190#12,                    -- 222
    sd   gp t0 0x1D0#12,                    -- 223
    ld   t0 gp 0x198#12,                    -- 224
    sd   gp t0 0x1D8#12,                    -- 225
    slli s0 s0 21#6,                        -- 226
    srli s0 s0 21#6 ]                       -- 227

/-- Stage 2 (`idx 228..297`, 70 insns): 8 FORS trees (`qForsLeaf` + `procForsClimb`) + `qForsRoots`. -/
def stageFors : List (BitVec 32) :=
  [ addi s1 zero 0#12,                      -- 228
    addi s2 zero 0x94#12,                   -- 229
    ld   s3 gp 0x1D0#12,                    -- 230
    addi s5 gp 0x200#12,                    -- 231
    addi t0 zero 4#12,                      -- 232
    bne  s1 t0 8#13,                        -- 233
    ld   s3 gp 0x1D8#12,                    -- 234
    slli s4 s3 50#6,                        -- 235
    srli s4 s4 50#6,                        -- 236
    srli s3 s3 14#6,                        -- 237
    slli t0 s0 16#6,                        -- 238
    ori  t0 t0 9#12,                        -- 239
    sd   gp t0 0#12,                        -- 240
    slli t0 s4 16#6,                        -- 241
    or   t0 s1 t0,                          -- 242
    sd   gp t0 8#12,                        -- 243
    addi a0 gp 16#12,                       -- 244
    mv   a1 s2,                             -- 245
    addi a2 zero 16#12,                     -- 246
    callBack 247 OFF_MEMCPY_BYTES,          -- 247
    addi s2 s2 16#12,                       -- 248
    sd   gp zero 32#12,                     -- 249
    sd   gp zero 40#12,                     -- 250
    sd   gp zero 48#12,                     -- 251
    sd   gp zero 56#12 ] ++                 -- 252
  hashScratch 0#12 64#12 0x180#12 ++        -- 258..266: qForsLeaf (1 block)
  [ ld   t0 gp 0x180#12,                    -- 258
    sd   gp t0 0x1A0#12,                    -- 259
    ld   t0 gp 0x188#12,                    -- 260
    sd   gp t0 0x1A8#12,                    -- 261
    addi a0 zero 14#12,                     -- 262
    slli a1 s0 16#6,                        -- 263
    ori  a1 a1 10#12,                       -- 264
    mv   a2 s4,                             -- 265
    mv   a3 s2,                             -- 266
    mv   a5 s1,                             -- 267
    callBack 268 OFF_FORS_CLIMB,            -- 268
    addi s2 s2 224#12,                      -- 269
    ld   t0 gp 0x1A0#12,                    -- 270
    sd   s5 t0 0#12,                        -- 271
    ld   t0 gp 0x1A8#12,                    -- 272
    sd   s5 t0 8#12,                        -- 273
    addi s5 s5 16#12,                       -- 274
    addi s1 s1 1#12,                        -- 275
    addi t0 zero 8#12,                      -- 276
    bltu s1 t0 (back13 277 232),            -- 277
    slli t0 s0 16#6,                        -- 278
    ori  t0 t0 11#12,                       -- 279
    sd   gp t0 0#12,                        -- 280
    sd   gp zero 8#12,                      -- 281
    addi a0 gp 16#12,                       -- 282
    addi a1 gp 0x200#12,                    -- 283
    addi a2 zero 16#12,                     -- 284
    callBack 285 OFF_MEMCPY_WORDS,          -- 285
    addi a0 gp 144#12,                      -- 286
    addi a1 zero 6#12,                      -- 287
    callBack 288 OFF_ZERO_WORDS ] ++        -- 288
  hashScratch 0#12 192#12 0x180#12 ++       -- 294..302: qForsRoots (3 blocks)
  [ ld   t0 gp 0x180#12,                    -- 294
    sd   gp t0 0x1A0#12,                    -- 295
    ld   t0 gp 0x188#12,                    -- 296
    sd   gp t0 0x1A8#12 ]                   -- 297

/-- Stage 3 (`idx 298..387`, 90 insns): 5 hypertree layers `(9,9,9,8,8)` with early reject on bad `digestC`. -/
def stageHt : List (BitVec 32) :=
  [ addi s1 zero 0#12,                      -- 298
    addi t0 zero 3#12,                      -- 299
    bgeu s1 t0 (fwd13 300 305),             -- 300
    addi s3 zero 9#12,                      -- 301
    andi s4 s0 0x1FF#12,                    -- 302
    srli s0 s0 9#6,                         -- 303
    j    (fwd21 304 308),                   -- 304
    addi s3 zero 8#12,                      -- 305
    andi s4 s0 0xFF#12,                     -- 306
    srli s0 s0 8#6,                         -- 307
    slli t0 s1 8#6,                         -- 308
    slli s8 s0 16#6,                        -- 309
    or   s8 s8 t0,                          -- 310
    addi a0 gp 0#12,                        -- 311
    addi a1 zero 8#12,                      -- 312
    callBack 313 OFF_ZERO_WORDS,            -- 313
    ori  t0 s8 7#12,                        -- 314
    sd   gp t0 0#12,                        -- 315
    sd   gp s4 8#12,                        -- 316
    ld   t0 gp 0x1A0#12,                    -- 317
    sd   gp t0 16#12,                       -- 318
    ld   t0 gp 0x1A8#12,                    -- 319
    sd   gp t0 24#12,                       -- 320
    addi a0 gp 32#12,                       -- 321
    mv   a1 s2,                             -- 322
    addi a2 zero 3#12,                      -- 323
    callBack 324 OFF_MEMCPY_BYTES,          -- 324
    addi s2 s2 3#12 ] ++                    -- 325
  hashScratch 0#12 64#12 0x180#12 ++        -- 331..339: qDigestC (1 block)
  [ callBack 331 OFF_DIGEST_UNPACK,         -- 331
    beq  a0 zero (back13 332 OFF_HALT_FAIL), -- 332
    addi s6 zero 0#12,                      -- 333
    addi s7 gp 0x280#12,                    -- 334
    addi s9 gp 0x400#12,                    -- 335
    addi a0 gp 0x1A0#12,                    -- 336
    mv   a1 s2,                             -- 337
    addi a2 zero 16#12,                     -- 338
    callBack 339 OFF_MEMCPY_BYTES,          -- 339
    addi s2 s2 16#12,                       -- 340
    lbu  t0 s9 0#12,                        -- 341
    addi s9 s9 1#12,                        -- 342
    addi t1 zero 63#12,                     -- 343
    sub  a0 t1 t0,                          -- 344
    ori  a1 s8 4#12,                        -- 345
    slli t1 s6 16#6,                        -- 346
    or   a2 s4 t1,                          -- 347
    slli t0 t0 32#6,                        -- 348
    or   a2 a2 t0,                          -- 349
    callBack 350 OFF_WOTS_CHAIN,            -- 350
    ld   t0 gp 0x1A0#12,                    -- 351
    sd   s7 t0 0#12,                        -- 352
    ld   t0 gp 0x1A8#12,                    -- 353
    sd   s7 t0 8#12,                        -- 354
    addi s7 s7 16#12,                       -- 355
    addi s6 s6 1#12,                        -- 356
    addi t0 zero 20#12,                     -- 357
    bltu s6 t0 (back13 358 336),            -- 358
    ori  t0 s8 5#12,                        -- 359
    sd   gp t0 0#12,                        -- 360
    sd   gp s4 8#12,                        -- 361
    addi a0 gp 16#12,                       -- 362
    addi a1 gp 0x280#12,                    -- 363
    addi a2 zero 40#12,                     -- 364
    callBack 365 OFF_MEMCPY_WORDS,          -- 365
    addi a0 gp 336#12,                      -- 366
    addi a1 zero 6#12,                      -- 367
    callBack 368 OFF_ZERO_WORDS ] ++        -- 368
  hashScratch 0#12 384#12 0x180#12 ++       -- 375..383: qWotsPk (6 blocks)
  [ ld   t0 gp 0x180#12,                    -- 374
    sd   gp t0 0x1A0#12,                    -- 375
    ld   t0 gp 0x188#12,                    -- 376
    sd   gp t0 0x1A8#12,                    -- 377
    mv   a0 s3,                             -- 378
    ori  a1 s8 6#12,                        -- 379
    mv   a2 s4,                             -- 380
    mv   a3 s2,                             -- 381
    callBack 382 OFF_XMSS_CLIMB,            -- 382
    slli t0 s3 4#6,                         -- 383
    add  s2 s2 t0,                          -- 384
    addi s1 s1 1#12,                        -- 385
    addi t0 zero 5#12,                      -- 386
    bltu s1 t0 (back13 387 299) ]           -- 387

/-- Stage 4 (`idx 388..395`, 8 insns): compare recovered root in `CUR_NODE` with `publicKey` (`0x40`). -/
def stagePkCheck : List (BitVec 32) :=
  [ ld   t0 gp 0x1A0#12,                    -- 388
    ld   t1 zero 0x40#12,                   -- 389
    bne  t0 t1 20#13,                       -- 390
    ld   t0 gp 0x1A8#12,                    -- 391
    ld   t1 zero 0x48#12,                   -- 392
    bne  t0 t1 8#13,                        -- 393
    j    (back21 394 OFF_HALT_OK),          -- 394
    j    (back21 395 OFF_HALT_FAIL) ]       -- 395

def verifyMain : List (BitVec 32) :=
  stageHmsg ++ stageFors ++ stageHt ++ stagePkCheck

def verifyCode : List (BitVec 32) :=
  [j (fwd21 0 OFF_VERIFY_MAIN)] ++ verifyHelpers ++ verifyMain

/-- Clean-room Wave 2 RV64IM verifier image (`396` insns = `1,584 B`, `data = []`). -/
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

theorem stageHmsg_length : stageHmsg.length = 31 := by
  simp only [stageHmsg, hashScratch, List.length_append]; rfl

theorem stageFors_length : stageFors.length = 70 := by
  simp only [stageFors, hashScratch, List.length_append]; rfl

theorem stageHt_length : stageHt.length = 90 := by
  simp only [stageHt, hashScratch, List.length_append]; rfl

theorem stagePkCheck_length : stagePkCheck.length = 8 := rfl

theorem verifyMain_length : verifyMain.length = 199 := by
  simp only [verifyMain, List.length_append, stageHmsg_length, stageFors_length,
    stageHt_length, stagePkCheck_length]

theorem verifyCode_length : verifyCode.length = 396 := by
  simp only [verifyCode, List.length_append, List.length_singleton, verifyHelpers_length,
    verifyMain_length]

theorem verifyImage_valid : verifyImage.Valid W2_SIZES W2_LAYOUT :=
  W2_image_valid verifyImage rfl (by
    have hlen : verifyImage.code.length = 396 := verifyCode_length
    rw [hlen]; decide)

/-! ### `CodeAt` slices for every helper and stage in `verifyImage` -/

theorem codeAt_verifyCode :
    CodeAt verifyImage 0x1000#64 verifyCode :=
  codeAt_of_image_code (image := verifyImage) (by
    have hlen : verifyImage.code.length = 396 := verifyCode_length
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
