import ShrincsGolfCandidate.W2.Asm.Encode
import ShrincsGolfCandidate.W2.Asm.Layout
import ShrincsGolfCandidate.W2.Asm.MemUtil

/-!
# Wave 2 Clean-Room RV64IM Sign Program (`signImage`)

Computes `W2.Spec.signTrace sk msg` query-for-query with zero unaligned tree/chain accesses:
- `gp = 0x2000` (`SCRATCH_BASE`): `HASH_IN`, `HASH_OUT`, `CUR_NODE`, `DIGEST`, `AUX_NODE`,
  `FORS_ROOTS`, `WOTS_PK`, `WOTS_DIGITS`.
- `s11 = 0x3000` (`SIGN_SCRATCH_BASE`): aligned buffers `SIGN_WOTS_SIG`, `SIGN_XMSS_AUTH`,
  `SIGN_FORS_TREE`, `SIGN_R`, `SIGN_HMSG`, `SIGN_CUR_ROOT`, `SIGN_POW_CTR`, `SIGN_WOTS_CTR`,
  `SIGN_POS`, `SIGN_TARGET_LEAF`, `SIGN_HARVEST`.
- Uses verified `W2.Asm.MemUtil.{procMemcpyBytes, procMemcpyWords}` for byte/word transfers.
-/

namespace ShrincsGolfCandidate.W2.Prog.Sign
open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.W2.Asm

def PC_BASE : Word := 0x1000#64
def pcAt (idx : Nat) : Word := PC_BASE + BitVec.ofNat 64 (4 * idx)

def IDX_entry : Nat := 0
def IDX_powLoop : Nat := 51
def IDX_powOk : Nat := 66
def IDX_forsLoop : Nat := 82
def IDX_forsHiWord : Nat := 88
def IDX_forsExtract : Nat := 90
def IDX_forsDone : Nat := 111
def IDX_htLoop : Nat := 136
def IDX_htHpOk : Nat := 141
def IDX_htDone : Nat := 176
def IDX_haltFail : Nat := 179
def IDX_procMemcpyBytes : Nat := 182
def IDX_procMemcpyWords : Nat := 190
def IDX_procForsTree : Nat := 198
def IDX_forsBaseRight : Nat := 263
def IDX_forsBaseHash : Nat := 271
def IDX_forsRec : Nat := 293
def IDX_forsRecPickLeft : Nat := 321
def IDX_forsRecHash : Nat := 325
def IDX_procWotsGrind : Nat := 354
def IDX_grindLoop : Nat := 367
def IDX_grindUnpack0 : Nat := 383
def IDX_grindUnpack1 : Nat := 391
def IDX_grindNext : Nat := 400
def IDX_grindOk : Nat := 402
def IDX_grindFail : Nat := 405
def IDX_procXmssTreeSign : Nat := 407
def IDX_xmssRec : Nat := 409
def IDX_xmssPickLeft : Nat := 437
def IDX_xmssRecHash : Nat := 441
def IDX_procWotsLeafSign : Nat := 467
def IDX_leafHarvStore : Nat := 477
def IDX_leafPairLoop : Nat := 480
def IDX_leafPairDone : Nat := 519
def IDX_procWotsChainSign : Nat := 545
def IDX_chainStart : Nat := 562
def IDX_chainLoop : Nat := 564
def IDX_chainSkipHarv : Nat := 569
def IDX_chainDone : Nat := 584

def LEN_mainCode : Nat := 182
def LEN_memcpyBytesBlock : Nat := 8
def LEN_memcpyWordsBlock : Nat := 8
def LEN_forsTreeCode : Nat := 156
def LEN_wotsGrindCode : Nat := 53
def LEN_xmssTreeSignCode : Nat := 60
def LEN_wotsLeafSignCode : Nat := 78
def LEN_wotsChainSignCode : Nat := 40
def TOTAL_SIGN_INSNS : Nat := 594

def mainCode : List (BitVec 32) :=
    -- entry (global idx 0)
  [ lui  gp 0x2#20, -- 0
    lui  s11 0x3#20, -- 1
    addi t0 zero 0x1#12, -- 2
    sd   gp t0 0x0#12, -- 3
    ld   t0 zero 0x20#12, -- 4
    sd gp t0 0x8#12, -- 5
    ld   t0 zero 0x28#12, -- 6
    sd gp t0 0x10#12, -- 7
    ld   t0 zero 0x30#12, -- 8
    sd gp t0 0x18#12, -- 9
    ld   t0 zero 0x38#12, -- 10
    sd gp t0 0x20#12, -- 11
    ld   t0 zero 0x0#12, -- 12
    sd gp t0 0x28#12, -- 13
    ld   t0 zero 0x8#12, -- 14
    sd gp t0 0x30#12, -- 15
    ld   t0 zero 0x10#12, -- 16
    sd gp t0 0x38#12, -- 17
    ld   t0 zero 0x18#12, -- 18
    sd gp t0 0x40#12, -- 19
    addi a0 gp 0x0#12, -- 20
    addi a1 zero 128#12, -- 21
    addi a2 gp 0x180#12, -- 22
    addi t0 zero 0x0#12, -- 23
    ecall, -- 24
    ld   t1 gp 0x180#12, -- 25
    slli s2 t1 26#6, -- 26
    srli t1 t1 38#6, -- 27
    ld   t2 gp 0x188#12, -- 28
    slli t0 t2 26#6, -- 29
    or   t0 t0 t1, -- 30
    sd gp t0 0x10#12, -- 31
    srli t2 t2 38#6, -- 32
    ld   t0 gp 0x190#12, -- 33
    slli t0 t0 58#6, -- 34
    srli t0 t0 32#6, -- 35
    or   t0 t0 t2, -- 36
    sd gp t0 0x18#12, -- 37
    addi t0 zero 0x2#12, -- 38
    sd gp t0 0x0#12, -- 39
    ld   t0 zero 0x0#12, -- 40
    sd gp t0 0x20#12, -- 41
    ld   t0 zero 0x8#12, -- 42
    sd gp t0 0x28#12, -- 43
    ld   t0 zero 0x10#12, -- 44
    sd gp t0 0x30#12, -- 45
    ld   t0 zero 0x18#12, -- 46
    sd gp t0 0x38#12, -- 47
    addi s0 zero 0x0#12, -- 48
    lui  s1 0x2720#20, -- 49
    addi s1 s1 0x480#12, -- 50
    -- powLoop (global idx 51)
    beq  s0 s1 0x200#13, -- 51 -> 179
    or   t0 s2 s0, -- 52
    sd   gp t0 0x8#12, -- 53
    addi a0 gp 0x0#12, -- 54
    addi a1 zero 64#12, -- 55
    addi a2 gp 0x180#12, -- 56
    addi t0 zero 0x0#12, -- 57
    ecall, -- 58
    ld   t0 gp 0x180#12, -- 59
    slli t0 t0 40#6, -- 60
    srli t0 t0 40#6, -- 61
    addi t1 zero 110#12, -- 62
    bltu t0 t1 0xc#13, -- 63 -> 66
    addi s0 s0 0x1#12, -- 64
    j    0x1fffc8#21, -- 65 -> 51
    -- powOk (global idx 66)
    addi a0 zero 0x80#12, -- 66
    addi a1 gp 0x8#12, -- 67
    addi a2 zero 20#12, -- 68
    call 0x1c4#21, -- 69 -> 182
    ld   t0 gp 0x190#12, -- 70
    sd s11 t0 0x330#12, -- 71
    ld   t0 gp 0x198#12, -- 72
    sd s11 t0 0x338#12, -- 73
    ld   t0 gp 0x188#12, -- 74
    slli t0 t0 21#6, -- 75
    srli t0 t0 21#6, -- 76
    sd   s11 t0 0x360#12, -- 77
    slli s10 t0 16#6, -- 78
    addi s9 zero 0x0#12, -- 79
    addi s8 zero 0x94#12, -- 80
    addi s7 zero 8#12, -- 81
    -- forsLoop (global idx 82)
    beq  s9 s7 0x74#13, -- 82 -> 111
    addi t2 zero 4#12, -- 83
    bgeu s9 t2 0x10#13, -- 84 -> 88
    ld   t0 s11 0x330#12, -- 85
    mv   t1 s9, -- 86
    j    0xc#21, -- 87 -> 90
    -- forsHiWord (global idx 88)
    ld   t0 s11 0x338#12, -- 88
    addi t1 s9 0xFFC#12, -- 89
    -- forsExtract (global idx 90)
    slli t2 t1 4#6, -- 90
    slli t3 t1 1#6, -- 91
    sub  t2 t2 t3, -- 92
    srl  t0 t0 t2, -- 93
    slli t0 t0 50#6, -- 94
    srli t0 t0 50#6, -- 95
    sd   s11 t0 0x368#12, -- 96
    addi a0 zero 13#12, -- 97
    addi a1 zero 0x0#12, -- 98
    call 0x18c#21, -- 99 -> 198
    slli t0 s9 4#6, -- 100
    add  t0 t0 gp, -- 101
    sd   t0 a0 0x200#12, -- 102
    sd   t0 a1 0x208#12, -- 103
    mv   a0 s8, -- 104
    addi a1 s11 0x200#12, -- 105
    addi a2 zero 240#12, -- 106
    call 0x12c#21, -- 107 -> 182
    addi s8 s8 240#12, -- 108
    addi s9 s9 0x1#12, -- 109
    j    0x1fff90#21, -- 110 -> 82
    -- forsDone (global idx 111)
    ori  t0 s10 0xB#12, -- 111
    sd   gp t0 0x0#12, -- 112
    sd   gp zero 0x8#12, -- 113
    addi a0 gp 0x10#12, -- 114
    addi a1 gp 0x200#12, -- 115
    addi a2 zero 16#12, -- 116
    call 0x124#21, -- 117 -> 190
    sd   gp zero 0x90#12, -- 118
    sd   gp zero 0x98#12, -- 119
    sd   gp zero 0xA0#12, -- 120
    sd   gp zero 0xA8#12, -- 121
    sd   gp zero 0xB0#12, -- 122
    sd   gp zero 0xB8#12, -- 123
    addi a0 gp 0x0#12, -- 124
    addi a1 zero 192#12, -- 125
    addi a2 gp 0x180#12, -- 126
    addi t0 zero 0x0#12, -- 127
    ecall, -- 128
    ld   t0 gp 0x180#12, -- 129
    sd s11 t0 0x340#12, -- 130
    ld   t0 gp 0x188#12, -- 131
    sd s11 t0 0x348#12, -- 132
    addi s9 zero 0x0#12, -- 133
    ld   s7 s11 0x360#12, -- 134
    addi s4 zero 5#12, -- 135
    -- htLoop (global idx 136)
    beq  s9 s4 0xa0#13, -- 136 -> 176
    addi s6 zero 9#12, -- 137
    addi t0 zero 3#12, -- 138
    bltu s9 t0 0x8#13, -- 139 -> 141
    addi s6 zero 8#12, -- 140
    -- htHpOk (global idx 141)
    addi t0 zero 0x1#12, -- 141
    sll  t0 t0 s6, -- 142
    addi t0 t0 0xFFF#12, -- 143
    and  s5 s7 t0, -- 144
    srl  s7 s7 s6, -- 145
    slli t0 s7 16#6, -- 146
    slli t1 s9 8#6, -- 147
    or   s10 t0 t1, -- 148
    sd   s11 s5 0x368#12, -- 149
    mv   a0 s5, -- 150
    call 0x32c#21, -- 151 -> 354
    beq  a0 zero 0x6c#13, -- 152 -> 179
    mv   a0 s6, -- 153
    addi a1 zero 0x0#12, -- 154
    call 0x3f0#21, -- 155 -> 407
    sd   s11 a0 0x340#12, -- 156
    sd   s11 a1 0x348#12, -- 157
    mv   a0 s8, -- 158
    addi a1 s11 0x358#12, -- 159
    addi a2 zero 3#12, -- 160
    call 0x54#21, -- 161 -> 182
    addi s8 s8 3#12, -- 162
    mv   a0 s8, -- 163
    mv   a1 s11, -- 164
    addi a2 zero 320#12, -- 165
    call 0x40#21, -- 166 -> 182
    addi s8 s8 320#12, -- 167
    mv   a0 s8, -- 168
    addi a1 s11 0x140#12, -- 169
    slli a2 s6 4#6, -- 170
    call 0x2c#21, -- 171 -> 182
    slli t0 s6 4#6, -- 172
    add  s8 s8 t0, -- 173
    addi s9 s9 0x1#12, -- 174
    j    0x1fff64#21, -- 175 -> 136
    -- htDone (global idx 176)
    addi t0 zero 0x1#12, -- 176
    addi a0 zero 0x0#12, -- 177
    ecall, -- 178
    -- haltFail (global idx 179)
    addi t0 zero 0x1#12, -- 179
    addi a0 zero 0x1#12, -- 180
    ecall ] -- 181

abbrev memcpyBytesBlock : List (BitVec 32) := procMemcpyBytes

abbrev memcpyWordsBlock : List (BitVec 32) := procMemcpyWords

def forsTreeCode : List (BitVec 32) :=
    -- procForsTree (global idx 198)
  [ bne  a0 zero 0x17c#13, -- 198 -> 293
    mv   t5 a1, -- 199
    ori  t0 s10 0x8#12, -- 200
    sd   gp t0 0x0#12, -- 201
    slli t1 t5 16#6, -- 202
    or   t1 t1 s9, -- 203
    sd   gp t1 0x8#12, -- 204
    jal t6 0x5f0#21, -- 205 -> 585: copy secret key
    sd   gp zero 0x30#12, -- 206
    sd   gp zero 0x38#12, -- 207
    addi a0 gp 0x0#12, -- 208
    addi a1 zero 64#12, -- 209
    addi a2 gp 0x180#12, -- 210
    addi t0 zero 0x0#12, -- 211
    ecall, -- 212
    ld   t0 gp 0x180#12, -- 213
    sd gp t0 0x1A0#12, -- 214
    ld   t0 gp 0x188#12, -- 215
    sd gp t0 0x1A8#12, -- 216
    ld   t0 gp 0x190#12, -- 217
    sd gp t0 0x1E0#12, -- 218
    ld   t0 gp 0x198#12, -- 219
    sd gp t0 0x1E8#12, -- 220
    ori  t0 s10 0x9#12, -- 221
    sd   gp t0 0x0#12, -- 222
    slli t1 t5 17#6, -- 223
    or   t1 t1 s9, -- 224
    sd   gp t1 0x8#12, -- 225
    ld   t0 gp 0x1A0#12, -- 226
    sd gp t0 0x10#12, -- 227
    ld   t0 gp 0x1A8#12, -- 228
    sd gp t0 0x18#12, -- 229
    sd   gp zero 0x20#12, -- 230
    sd   gp zero 0x28#12, -- 231
    addi t0 zero 0x0#12, -- 232
    ecall, -- 233
    ld   t0 gp 0x180#12, -- 234
    sd gp t0 0x1C0#12, -- 235
    ld   t0 gp 0x188#12, -- 236
    sd gp t0 0x1C8#12, -- 237
    slli t1 t5 1#6, -- 238
    addi t1 t1 0x1#12, -- 239
    slli t1 t1 16#6, -- 240
    or   t1 t1 s9, -- 241
    sd   gp t1 0x8#12, -- 242
    ld   t0 gp 0x1E0#12, -- 243
    sd gp t0 0x10#12, -- 244
    ld   t0 gp 0x1E8#12, -- 245
    sd gp t0 0x18#12, -- 246
    addi t0 zero 0x0#12, -- 247
    ecall, -- 248
    ld   t0 s11 0x368#12, -- 249
    srli t1 t0 1#6, -- 250
    bne  t1 t5 0x50#13, -- 251 -> 271
    andi t2 t0 0x1#12, -- 252
    bne  t2 zero 0x28#13, -- 253 -> 263
    ld   t0 gp 0x1A0#12, -- 254
    sd s11 t0 0x200#12, -- 255
    ld   t0 gp 0x1A8#12, -- 256
    sd s11 t0 0x208#12, -- 257
    ld   t0 gp 0x180#12, -- 258
    sd s11 t0 0x210#12, -- 259
    ld   t0 gp 0x188#12, -- 260
    sd s11 t0 0x218#12, -- 261
    j    0x24#21, -- 262 -> 271
    -- forsBaseRight (global idx 263)
    ld   t0 gp 0x1E0#12, -- 263
    sd s11 t0 0x200#12, -- 264
    ld   t0 gp 0x1E8#12, -- 265
    sd s11 t0 0x208#12, -- 266
    ld   t0 gp 0x1C0#12, -- 267
    sd s11 t0 0x210#12, -- 268
    ld   t0 gp 0x1C8#12, -- 269
    sd s11 t0 0x218#12, -- 270
    -- forsBaseHash (global idx 271)
    ori  t0 s10 0xA#12, -- 271
    sd   gp t0 0x0#12, -- 272
    slli t1 t5 32#6, -- 273
    lui  t2 0x10#20, -- 274
    or   t1 t1 t2, -- 275
    or   t1 t1 s9, -- 276
    sd   gp t1 0x8#12, -- 277
    ld   t0 gp 0x1C0#12, -- 278
    sd gp t0 0x10#12, -- 279
    ld   t0 gp 0x1C8#12, -- 280
    sd gp t0 0x18#12, -- 281
    ld   t0 gp 0x180#12, -- 282
    sd gp t0 0x20#12, -- 283
    ld   t0 gp 0x188#12, -- 284
    sd gp t0 0x28#12, -- 285
    sd   gp zero 0x30#12, -- 286
    sd   gp zero 0x38#12, -- 287
    addi t0 zero 0x0#12, -- 288
    ecall, -- 289
    ld   a0 gp 0x180#12, -- 290
    ld   a1 gp 0x188#12, -- 291
    ret, -- 292
    -- forsRec (global idx 293)
    addi sp sp 0xFD0#12, -- 293
    sd   sp ra 0x0#12, -- 294
    sd   sp s0 0x8#12, -- 295
    sd   sp s1 0x10#12, -- 296
    mv   s0 a0, -- 297
    mv   s1 a1, -- 298
    addi a0 s0 0xFFF#12, -- 299
    call 0x1ffe68#21, -- 300 -> 198
    sd   sp a0 0x18#12, -- 301
    sd   sp a1 0x20#12, -- 302
    addi a0 s0 0xFFF#12, -- 303
    addi t0 zero 0x1#12, -- 304
    sll  t0 t0 a0, -- 305
    add  a1 s1 t0, -- 306
    call 0x1ffe4c#21, -- 307 -> 198
    ld   t0 s11 0x368#12, -- 308
    addi t1 s0 0x1#12, -- 309
    srl  t2 t0 t1, -- 310
    srl  t3 s1 s0, -- 311
    bne  t2 t3 0x34#13, -- 312 -> 325
    slli t4 s0 4#6, -- 313
    add  t4 t4 s11, -- 314
    srl  t2 t0 s0, -- 315
    andi t2 t2 0x1#12, -- 316
    bne  t2 zero 0x10#13, -- 317 -> 321
    sd   t4 a0 0x210#12, -- 318
    sd   t4 a1 0x218#12, -- 319
    j    0x14#21, -- 320 -> 325
    -- forsRecPickLeft (global idx 321)
    ld   t0 sp 0x18#12, -- 321
    ld   t1 sp 0x20#12, -- 322
    sd   t4 t0 0x210#12, -- 323
    sd   t4 t1 0x218#12, -- 324
    -- forsRecHash (global idx 325)
    ori  t0 s10 0xA#12, -- 325
    sd   gp t0 0x0#12, -- 326
    srl  t1 s1 s0, -- 327
    slli t1 t1 32#6, -- 328
    addi t2 s0 0x1#12, -- 329
    slli t2 t2 16#6, -- 330
    or   t1 t1 t2, -- 331
    or   t1 t1 s9, -- 332
    sd   gp t1 0x8#12, -- 333
    ld   t0 sp 0x18#12, -- 334
    ld   t1 sp 0x20#12, -- 335
    sd   gp t0 0x10#12, -- 336
    sd   gp t1 0x18#12, -- 337
    sd   gp a0 0x20#12, -- 338
    sd   gp a1 0x28#12, -- 339
    sd   gp zero 0x30#12, -- 340
    sd   gp zero 0x38#12, -- 341
    addi a0 gp 0x0#12, -- 342
    addi a1 zero 64#12, -- 343
    addi a2 gp 0x180#12, -- 344
    addi t0 zero 0x0#12, -- 345
    ecall, -- 346
    ld   a0 gp 0x180#12, -- 347
    ld   a1 gp 0x188#12, -- 348
    ld   ra sp 0x0#12, -- 349
    ld   s0 sp 0x8#12, -- 350
    ld   s1 sp 0x10#12, -- 351
    addi sp sp 48#12, -- 352
    ret ] -- 353

def wotsGrindCode : List (BitVec 32) :=
    -- procWotsGrind (global idx 354)
  [ ori  t0 s10 0x7#12, -- 354
    sd   gp t0 0x0#12, -- 355
    sd   gp a0 0x8#12, -- 356
    ld   t0 s11 0x340#12, -- 357
    sd gp t0 0x10#12, -- 358
    ld   t0 s11 0x348#12, -- 359
    sd gp t0 0x18#12, -- 360
    sd   gp zero 0x28#12, -- 361
    sd   gp zero 0x30#12, -- 362
    sd   gp zero 0x38#12, -- 363
    addi t5 zero 0x0#12, -- 364
    lui  t6 0x6AD#20, -- 365
    addi t6 t6 0xFC0#12, -- 366
    -- grindLoop (global idx 367)
    beq  t5 t6 0x98#13, -- 367 -> 405
    sd   gp t5 0x20#12, -- 368
    addi a0 gp 0x0#12, -- 369
    addi a1 zero 64#12, -- 370
    addi a2 gp 0x180#12, -- 371
    addi t0 zero 0x0#12, -- 372
    ecall, -- 373
    ld   t0 gp 0x180#12, -- 374
    ld   t1 gp 0x188#12, -- 375
    srli t2 t0 60#6, -- 376
    bne  t2 zero 0x5c#13, -- 377 -> 400
    srli t2 t1 60#6, -- 378
    bne  t2 zero 0x54#13, -- 379 -> 400
    addi t2 zero 0x0#12, -- 380
    addi t3 gp 0x400#12, -- 381
    addi t4 zero 10#12, -- 382
    -- grindUnpack0 (global idx 383)
    andi a0 t0 63#12, -- 383
    sb   t3 a0 0x0#12, -- 384
    add  t2 t2 a0, -- 385
    srli t0 t0 6#6, -- 386
    addi t3 t3 0x1#12, -- 387
    addi t4 t4 0xFFF#12, -- 388
    bne  t4 zero 0x1fe8#13, -- 389 -> 383
    addi t4 zero 10#12, -- 390
    -- grindUnpack1 (global idx 391)
    andi a0 t1 63#12, -- 391
    sb   t3 a0 0x0#12, -- 392
    add  t2 t2 a0, -- 393
    srli t1 t1 6#6, -- 394
    addi t3 t3 0x1#12, -- 395
    addi t4 t4 0xFFF#12, -- 396
    bne  t4 zero 0x1fe8#13, -- 397 -> 391
    addi t4 zero 660#12, -- 398
    beq  t2 t4 0xc#13, -- 399 -> 402
    -- grindNext (global idx 400)
    addi t5 t5 0x1#12, -- 400
    j    0x1fff78#21, -- 401 -> 367
    -- grindOk (global idx 402)
    sd   s11 t5 0x358#12, -- 402
    addi a0 zero 0x1#12, -- 403
    ret, -- 404
    -- grindFail (global idx 405)
    addi a0 zero 0x0#12, -- 405
    ret ] -- 406

def xmssTreeSignCode : List (BitVec 32) :=
    -- procXmssTreeSign (global idx 407)
  [ bne  a0 zero 0x8#13, -- 407 -> 409
    j    0xec#21, -- 408 -> 467
    -- xmssRec (global idx 409)
    addi sp sp 0xFD0#12, -- 409
    sd   sp ra 0x0#12, -- 410
    sd   sp s0 0x8#12, -- 411
    sd   sp s1 0x10#12, -- 412
    mv   s0 a0, -- 413
    mv   s1 a1, -- 414
    addi a0 s0 0xFFF#12, -- 415
    call 0x1fffdc#21, -- 416 -> 407
    sd   sp a0 0x18#12, -- 417
    sd   sp a1 0x20#12, -- 418
    addi a0 s0 0xFFF#12, -- 419
    addi t0 zero 0x1#12, -- 420
    sll  t0 t0 a0, -- 421
    add  a1 s1 t0, -- 422
    call 0x1fffc0#21, -- 423 -> 407
    ld   t0 s11 0x368#12, -- 424
    srl  t1 t0 s0, -- 425
    srl  t2 s1 s0, -- 426
    bne  t1 t2 0x38#13, -- 427 -> 441
    addi t3 s0 0xFFF#12, -- 428
    slli t4 t3 4#6, -- 429
    add  t4 t4 s11, -- 430
    srl  t1 t0 t3, -- 431
    andi t1 t1 0x1#12, -- 432
    bne  t1 zero 0x10#13, -- 433 -> 437
    sd   t4 a0 0x140#12, -- 434
    sd   t4 a1 0x148#12, -- 435
    j    0x14#21, -- 436 -> 441
    -- xmssPickLeft (global idx 437)
    ld   t0 sp 0x18#12, -- 437
    ld   t1 sp 0x20#12, -- 438
    sd   t4 t0 0x140#12, -- 439
    sd   t4 t1 0x148#12, -- 440
    -- xmssRecHash (global idx 441)
    ori  t0 s10 0x6#12, -- 441
    sd   gp t0 0x0#12, -- 442
    srl  t1 s1 s0, -- 443
    slli t1 t1 16#6, -- 444
    or   t1 t1 s0, -- 445
    sd   gp t1 0x8#12, -- 446
    ld   t0 sp 0x18#12, -- 447
    ld   t1 sp 0x20#12, -- 448
    sd   gp t0 0x10#12, -- 449
    sd   gp t1 0x18#12, -- 450
    sd   gp a0 0x20#12, -- 451
    sd   gp a1 0x28#12, -- 452
    sd   gp zero 0x30#12, -- 453
    sd   gp zero 0x38#12, -- 454
    addi a0 gp 0x0#12, -- 455
    addi a1 zero 64#12, -- 456
    addi a2 gp 0x180#12, -- 457
    addi t0 zero 0x0#12, -- 458
    ecall, -- 459
    ld   a0 gp 0x180#12, -- 460
    ld   a1 gp 0x188#12, -- 461
    ld   ra sp 0x0#12, -- 462
    ld   s0 sp 0x8#12, -- 463
    ld   s1 sp 0x10#12, -- 464
    addi sp sp 48#12, -- 465
    ret ] -- 466

def wotsLeafSignCode : List (BitVec 32) :=
    -- procWotsLeafSign (global idx 467)
  [ addi sp sp 0xFE0#12, -- 467
    sd   sp ra 0x0#12, -- 468
    sd   sp s0 0x8#12, -- 469
    sd   sp s1 0x10#12, -- 470
    sd   sp s2 0x18#12, -- 471
    mv   s0 a1, -- 472
    ld   t0 s11 0x368#12, -- 473
    addi t1 zero 0x0#12, -- 474
    bne  s0 t0 0x8#13, -- 475 -> 477
    addi t1 zero 0x1#12, -- 476
    -- leafHarvStore (global idx 477)
    sd   s11 t1 0x378#12, -- 477
    addi s1 zero 0x0#12, -- 478
    addi s2 zero 10#12, -- 479
    -- leafPairLoop (global idx 480)
    beq  s1 s2 0x9c#13, -- 480 -> 519
    ori  t0 s10 0x3#12, -- 481
    sd   gp t0 0x0#12, -- 482
    slli t1 s1 16#6, -- 483
    or   t1 t1 s0, -- 484
    sd   gp t1 0x8#12, -- 485
    jal t6 0x18c#21, -- 486 -> 585: copy secret key
    sd   gp zero 0x30#12, -- 487
    sd   gp zero 0x38#12, -- 488
    addi a0 gp 0x0#12, -- 489
    addi a1 zero 64#12, -- 490
    addi a2 gp 0x180#12, -- 491
    addi t0 zero 0x0#12, -- 492
    ecall, -- 493
    ld   t0 gp 0x190#12, -- 494
    sd gp t0 0x1E0#12, -- 495
    ld   t0 gp 0x198#12, -- 496
    sd gp t0 0x1E8#12, -- 497
    mv   a0 s0, -- 498
    slli a1 s1 1#6, -- 499
    ld   a2 gp 0x180#12, -- 500
    ld   a3 gp 0x188#12, -- 501
    call 0xac#21, -- 502 -> 545
    slli t0 s1 5#6, -- 503
    add  t0 t0 gp, -- 504
    sd   t0 a0 0x280#12, -- 505
    sd   t0 a1 0x288#12, -- 506
    mv   a0 s0, -- 507
    slli a1 s1 1#6, -- 508
    addi a1 a1 0x1#12, -- 509
    ld   a2 gp 0x1E0#12, -- 510
    ld   a3 gp 0x1E8#12, -- 511
    call 0x84#21, -- 512 -> 545
    slli t0 s1 5#6, -- 513
    add  t0 t0 gp, -- 514
    sd   t0 a0 0x290#12, -- 515
    sd   t0 a1 0x298#12, -- 516
    addi s1 s1 0x1#12, -- 517
    j    0x1fff68#21, -- 518 -> 480
    -- leafPairDone (global idx 519)
    ori  t0 s10 0x5#12, -- 519
    sd   gp t0 0x0#12, -- 520
    sd   gp s0 0x8#12, -- 521
    addi a0 gp 0x10#12, -- 522
    addi a1 gp 0x280#12, -- 523
    addi a2 zero 40#12, -- 524
    call 0x1ffac4#21, -- 525 -> 190
    sd   gp zero 0x150#12, -- 526
    sd   gp zero 0x158#12, -- 527
    sd   gp zero 0x160#12, -- 528
    sd   gp zero 0x168#12, -- 529
    sd   gp zero 0x170#12, -- 530
    sd   gp zero 0x178#12, -- 531
    addi a0 gp 0x0#12, -- 532
    addi a1 zero 384#12, -- 533
    addi a2 gp 0x180#12, -- 534
    addi t0 zero 0x0#12, -- 535
    ecall, -- 536
    ld   a0 gp 0x180#12, -- 537
    ld   a1 gp 0x188#12, -- 538
    ld   ra sp 0x0#12, -- 539
    ld   s0 sp 0x8#12, -- 540
    ld   s1 sp 0x10#12, -- 541
    ld   s2 sp 0x18#12, -- 542
    addi sp sp 32#12, -- 543
    ret ] -- 544

def wotsChainSignCode : List (BitVec 32) :=
    -- procWotsChainSign (global idx 545)
  [ ori  t0 s10 0x4#12, -- 545
    sd   gp t0 0x0#12, -- 546
    slli t1 a1 16#6, -- 547
    or   t1 t1 a0, -- 548
    sd   gp a2 0x10#12, -- 549
    sd   gp a3 0x18#12, -- 550
    sd   gp zero 0x20#12, -- 551
    sd   gp zero 0x28#12, -- 552
    sd   gp zero 0x30#12, -- 553
    sd   gp zero 0x38#12, -- 554
    slli a4 a1 4#6, -- 555
    add  a4 a4 s11, -- 556
    addi t6 zero 64#12, -- 557
    ld   t0 s11 0x378#12, -- 558
    beq  t0 zero 0xc#13, -- 559 -> 562
    add  t0 gp a1, -- 560
    lbu  t6 t0 0x400#12, -- 561
    -- chainStart (global idx 562)
    addi t2 zero 0x0#12, -- 562
    addi t3 zero 63#12, -- 563
    -- chainLoop (global idx 564)
    bne  t2 t6 0x14#13, -- 564 -> 569
    ld   t4 gp 0x10#12, -- 565
    ld   t5 gp 0x18#12, -- 566
    sd   a4 t4 0x0#12, -- 567
    sd   a4 t5 0x8#12, -- 568
    -- chainSkipHarv (global idx 569)
    beq  t2 t3 0x3c#13, -- 569 -> 584
    slli t4 t2 32#6, -- 570
    or   t4 t4 t1, -- 571
    sd   gp t4 0x8#12, -- 572
    addi a0 gp 0x0#12, -- 573
    addi a1 zero 64#12, -- 574
    addi a2 gp 0x180#12, -- 575
    addi t0 zero 0x0#12, -- 576
    ecall, -- 577
    ld   a0 gp 0x180#12, -- 578
    ld   a1 gp 0x188#12, -- 579
    sd   gp a0 0x10#12, -- 580
    sd   gp a1 0x18#12, -- 581
    addi t2 t2 0x1#12, -- 582
    j    0x1fffb4#21, -- 583 -> 564
    -- chainDone (global idx 584)
    ret ] -- 598: a0/a1 retain the final hash result

/-- Shared secret-key copy. The alternate link t6 leaves recursive ra intact.
Only t0 and t6 are clobbered; both callers rebuild t0 before HASH. -/
def copySkCode : List (BitVec 32) :=
  [ ld t0 zero 0x20#12, -- 585
    sd gp t0 0x10#12, -- 586
    ld t0 zero 0x28#12, -- 587
    sd gp t0 0x18#12, -- 588
    ld t0 zero 0x30#12, -- 589
    sd gp t0 0x20#12, -- 590
    ld t0 zero 0x38#12, -- 591
    sd gp t0 0x28#12, -- 592
    jalr zero t6 0#12 ] -- 593

def signCode : List (BitVec 32) :=
  mainCode ++ memcpyBytesBlock ++ memcpyWordsBlock ++ forsTreeCode ++ wotsGrindCode ++ xmssTreeSignCode ++ wotsLeafSignCode ++ wotsChainSignCode ++ copySkCode

def signImage : Image := ⟨signCode, []⟩

set_option maxRecDepth 4096
theorem mainCode_length : mainCode.length = LEN_mainCode := rfl
theorem memcpyBytesBlock_length : memcpyBytesBlock.length = LEN_memcpyBytesBlock := rfl
theorem memcpyWordsBlock_length : memcpyWordsBlock.length = LEN_memcpyWordsBlock := rfl
theorem forsTreeCode_length : forsTreeCode.length = LEN_forsTreeCode := rfl
theorem wotsGrindCode_length : wotsGrindCode.length = LEN_wotsGrindCode := rfl
theorem xmssTreeSignCode_length : xmssTreeSignCode.length = LEN_xmssTreeSignCode := rfl
theorem wotsLeafSignCode_length : wotsLeafSignCode.length = LEN_wotsLeafSignCode := rfl
theorem wotsChainSignCode_length : wotsChainSignCode.length = LEN_wotsChainSignCode := rfl

theorem copySkCode_length : copySkCode.length = 9 := rfl

theorem signCode_length : signCode.length = TOTAL_SIGN_INSNS := by
  simp only [signCode, List.length_append, mainCode_length, memcpyBytesBlock_length, memcpyWordsBlock_length, forsTreeCode_length, wotsGrindCode_length, xmssTreeSignCode_length, wotsLeafSignCode_length, wotsChainSignCode_length, copySkCode_length]
  rfl

theorem signImage_byteSize : signImage.byteSize = 2376 := by
  simp [Image.byteSize, signImage, signCode_length, TOTAL_SIGN_INSNS]

theorem signImage_valid : signImage.Valid W2_SIZES W2_LAYOUT :=
  W2_image_valid signImage rfl (by dsimp only [signImage]; rw [signCode_length]; decide)

end ShrincsGolfCandidate.W2.Prog.Sign

#print axioms ShrincsGolfCandidate.W2.Prog.Sign.signImage_valid
