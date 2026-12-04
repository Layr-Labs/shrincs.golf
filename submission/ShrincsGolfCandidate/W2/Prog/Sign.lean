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
def IDX_forsBaseRight : Nat := 270
def IDX_forsBaseHash : Nat := 278
def IDX_forsRec : Nat := 300
def IDX_forsRecPickLeft : Nat := 328
def IDX_forsRecHash : Nat := 332
def IDX_procWotsGrind : Nat := 361
def IDX_grindLoop : Nat := 374
def IDX_grindUnpack0 : Nat := 390
def IDX_grindUnpack1 : Nat := 398
def IDX_grindNext : Nat := 407
def IDX_grindOk : Nat := 409
def IDX_grindFail : Nat := 412
def IDX_procXmssTreeSign : Nat := 414
def IDX_xmssRec : Nat := 416
def IDX_xmssPickLeft : Nat := 444
def IDX_xmssRecHash : Nat := 448
def IDX_procWotsLeafSign : Nat := 474
def IDX_leafHarvStore : Nat := 484
def IDX_leafPairLoop : Nat := 487
def IDX_leafPairDone : Nat := 533
def IDX_procWotsChainSign : Nat := 559
def IDX_chainStart : Nat := 576
def IDX_chainLoop : Nat := 578
def IDX_chainSkipHarv : Nat := 583
def IDX_chainDone : Nat := 598

def LEN_mainCode : Nat := 182
def LEN_memcpyBytesBlock : Nat := 8
def LEN_memcpyWordsBlock : Nat := 8
def LEN_forsTreeCode : Nat := 163
def LEN_wotsGrindCode : Nat := 53
def LEN_xmssTreeSignCode : Nat := 60
def LEN_wotsLeafSignCode : Nat := 85
def LEN_wotsChainSignCode : Nat := 42
def TOTAL_SIGN_INSNS : Nat := 601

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
    beq s0 s1 0x200#13, -- 51 -> 179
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
    j 0x1fffc8#21, -- 65 -> 51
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
    beq s9 s7 0x74#13, -- 82 -> 111
    addi t2 zero 4#12, -- 83
    bgeu s9 t2 0x10#13, -- 84 -> 88
    ld   t0 s11 0x330#12, -- 85
    mv   t1 s9, -- 86
    j 0xc#21, -- 87 -> 90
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
    j 0x1fff90#21, -- 110 -> 82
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
    beq s9 s4 0xa0#13, -- 136 -> 176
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
    call 0x348#21, -- 151 -> 361
    beq a0 zero 0x6c#13, -- 152 -> 179
    mv   a0 s6, -- 153
    addi a1 zero 0x0#12, -- 154
    call 0x40c#21, -- 155 -> 414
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
    j 0x1fff64#21, -- 175 -> 136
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
  [ bne a0 zero 0x198#13, -- 198 -> 300
    mv   t5 a1, -- 199
    ori  t0 s10 0x8#12, -- 200
    sd   gp t0 0x0#12, -- 201
    slli t1 t5 16#6, -- 202
    or   t1 t1 s9, -- 203
    sd   gp t1 0x8#12, -- 204
    ld   t0 zero 0x20#12, -- 205
    sd gp t0 0x10#12, -- 206
    ld   t0 zero 0x28#12, -- 207
    sd gp t0 0x18#12, -- 208
    ld   t0 zero 0x30#12, -- 209
    sd gp t0 0x20#12, -- 210
    ld   t0 zero 0x38#12, -- 211
    sd gp t0 0x28#12, -- 212
    sd   gp zero 0x30#12, -- 213
    sd   gp zero 0x38#12, -- 214
    addi a0 gp 0x0#12, -- 215
    addi a1 zero 64#12, -- 216
    addi a2 gp 0x180#12, -- 217
    addi t0 zero 0x0#12, -- 218
    ecall, -- 219
    ld   t0 gp 0x180#12, -- 220
    sd gp t0 0x1A0#12, -- 221
    ld   t0 gp 0x188#12, -- 222
    sd gp t0 0x1A8#12, -- 223
    ld   t0 gp 0x190#12, -- 224
    sd gp t0 0x1E0#12, -- 225
    ld   t0 gp 0x198#12, -- 226
    sd gp t0 0x1E8#12, -- 227
    ori  t0 s10 0x9#12, -- 228
    sd   gp t0 0x0#12, -- 229
    slli t1 t5 17#6, -- 230
    or   t1 t1 s9, -- 231
    sd   gp t1 0x8#12, -- 232
    ld   t0 gp 0x1A0#12, -- 233
    sd gp t0 0x10#12, -- 234
    ld   t0 gp 0x1A8#12, -- 235
    sd gp t0 0x18#12, -- 236
    sd   gp zero 0x20#12, -- 237
    sd   gp zero 0x28#12, -- 238
    addi t0 zero 0x0#12, -- 239
    ecall, -- 240
    ld   t0 gp 0x180#12, -- 241
    sd gp t0 0x1C0#12, -- 242
    ld   t0 gp 0x188#12, -- 243
    sd gp t0 0x1C8#12, -- 244
    slli t1 t5 1#6, -- 245
    addi t1 t1 0x1#12, -- 246
    slli t1 t1 16#6, -- 247
    or   t1 t1 s9, -- 248
    sd   gp t1 0x8#12, -- 249
    ld   t0 gp 0x1E0#12, -- 250
    sd gp t0 0x10#12, -- 251
    ld   t0 gp 0x1E8#12, -- 252
    sd gp t0 0x18#12, -- 253
    addi t0 zero 0x0#12, -- 254
    ecall, -- 255
    ld   t0 s11 0x368#12, -- 256
    srli t1 t0 1#6, -- 257
    bne t1 t5 0x50#13, -- 258 -> 278
    andi t2 t0 0x1#12, -- 259
    bne t2 zero 0x28#13, -- 260 -> 270
    ld   t0 gp 0x1A0#12, -- 261
    sd s11 t0 0x200#12, -- 262
    ld   t0 gp 0x1A8#12, -- 263
    sd s11 t0 0x208#12, -- 264
    ld   t0 gp 0x180#12, -- 265
    sd s11 t0 0x210#12, -- 266
    ld   t0 gp 0x188#12, -- 267
    sd s11 t0 0x218#12, -- 268
    j 0x24#21, -- 269 -> 278
    -- forsBaseRight (global idx 270)
    ld   t0 gp 0x1E0#12, -- 270
    sd s11 t0 0x200#12, -- 271
    ld   t0 gp 0x1E8#12, -- 272
    sd s11 t0 0x208#12, -- 273
    ld   t0 gp 0x1C0#12, -- 274
    sd s11 t0 0x210#12, -- 275
    ld   t0 gp 0x1C8#12, -- 276
    sd s11 t0 0x218#12, -- 277
    -- forsBaseHash (global idx 278)
    ori  t0 s10 0xA#12, -- 278
    sd   gp t0 0x0#12, -- 279
    slli t1 t5 32#6, -- 280
    lui  t2 0x10#20, -- 281
    or   t1 t1 t2, -- 282
    or   t1 t1 s9, -- 283
    sd   gp t1 0x8#12, -- 284
    ld   t0 gp 0x1C0#12, -- 285
    sd gp t0 0x10#12, -- 286
    ld   t0 gp 0x1C8#12, -- 287
    sd gp t0 0x18#12, -- 288
    ld   t0 gp 0x180#12, -- 289
    sd gp t0 0x20#12, -- 290
    ld   t0 gp 0x188#12, -- 291
    sd gp t0 0x28#12, -- 292
    sd   gp zero 0x30#12, -- 293
    sd   gp zero 0x38#12, -- 294
    addi t0 zero 0x0#12, -- 295
    ecall, -- 296
    ld   a0 gp 0x180#12, -- 297
    ld   a1 gp 0x188#12, -- 298
    ret, -- 299
    -- forsRec (global idx 300)
    addi sp sp 0xFD0#12, -- 300
    sd   sp ra 0x0#12, -- 301
    sd   sp s0 0x8#12, -- 302
    sd   sp s1 0x10#12, -- 303
    mv   s0 a0, -- 304
    mv   s1 a1, -- 305
    addi a0 s0 0xFFF#12, -- 306
    call 0x1ffe4c#21, -- 307 -> 198
    sd   sp a0 0x18#12, -- 308
    sd   sp a1 0x20#12, -- 309
    addi a0 s0 0xFFF#12, -- 310
    addi t0 zero 0x1#12, -- 311
    sll  t0 t0 a0, -- 312
    add  a1 s1 t0, -- 313
    call 0x1ffe30#21, -- 314 -> 198
    ld   t0 s11 0x368#12, -- 315
    addi t1 s0 0x1#12, -- 316
    srl  t2 t0 t1, -- 317
    srl  t3 s1 s0, -- 318
    bne t2 t3 0x34#13, -- 319 -> 332
    slli t4 s0 4#6, -- 320
    add  t4 t4 s11, -- 321
    srl  t2 t0 s0, -- 322
    andi t2 t2 0x1#12, -- 323
    bne t2 zero 0x10#13, -- 324 -> 328
    sd   t4 a0 0x210#12, -- 325
    sd   t4 a1 0x218#12, -- 326
    j 0x14#21, -- 327 -> 332
    -- forsRecPickLeft (global idx 328)
    ld   t0 sp 0x18#12, -- 328
    ld   t1 sp 0x20#12, -- 329
    sd   t4 t0 0x210#12, -- 330
    sd   t4 t1 0x218#12, -- 331
    -- forsRecHash (global idx 332)
    ori  t0 s10 0xA#12, -- 332
    sd   gp t0 0x0#12, -- 333
    srl  t1 s1 s0, -- 334
    slli t1 t1 32#6, -- 335
    addi t2 s0 0x1#12, -- 336
    slli t2 t2 16#6, -- 337
    or   t1 t1 t2, -- 338
    or   t1 t1 s9, -- 339
    sd   gp t1 0x8#12, -- 340
    ld   t0 sp 0x18#12, -- 341
    ld   t1 sp 0x20#12, -- 342
    sd   gp t0 0x10#12, -- 343
    sd   gp t1 0x18#12, -- 344
    sd   gp a0 0x20#12, -- 345
    sd   gp a1 0x28#12, -- 346
    sd   gp zero 0x30#12, -- 347
    sd   gp zero 0x38#12, -- 348
    addi a0 gp 0x0#12, -- 349
    addi a1 zero 64#12, -- 350
    addi a2 gp 0x180#12, -- 351
    addi t0 zero 0x0#12, -- 352
    ecall, -- 353
    ld   a0 gp 0x180#12, -- 354
    ld   a1 gp 0x188#12, -- 355
    ld   ra sp 0x0#12, -- 356
    ld   s0 sp 0x8#12, -- 357
    ld   s1 sp 0x10#12, -- 358
    addi sp sp 48#12, -- 359
    ret ] -- 360

def wotsGrindCode : List (BitVec 32) :=
    -- procWotsGrind (global idx 361)
  [ ori  t0 s10 0x7#12, -- 361
    sd   gp t0 0x0#12, -- 362
    sd   gp a0 0x8#12, -- 363
    ld   t0 s11 0x340#12, -- 364
    sd gp t0 0x10#12, -- 365
    ld   t0 s11 0x348#12, -- 366
    sd gp t0 0x18#12, -- 367
    sd   gp zero 0x28#12, -- 368
    sd   gp zero 0x30#12, -- 369
    sd   gp zero 0x38#12, -- 370
    addi t5 zero 0x0#12, -- 371
    lui  t6 0x6AD#20, -- 372
    addi t6 t6 0xFC0#12, -- 373
    -- grindLoop (global idx 374)
    beq t5 t6 0x98#13, -- 374 -> 412
    sd   gp t5 0x20#12, -- 375
    addi a0 gp 0x0#12, -- 376
    addi a1 zero 64#12, -- 377
    addi a2 gp 0x180#12, -- 378
    addi t0 zero 0x0#12, -- 379
    ecall, -- 380
    ld   t0 gp 0x180#12, -- 381
    ld   t1 gp 0x188#12, -- 382
    srli t2 t0 60#6, -- 383
    bne t2 zero 0x5c#13, -- 384 -> 407
    srli t2 t1 60#6, -- 385
    bne t2 zero 0x54#13, -- 386 -> 407
    addi t2 zero 0x0#12, -- 387
    addi t3 gp 0x400#12, -- 388
    addi t4 zero 10#12, -- 389
    -- grindUnpack0 (global idx 390)
    andi a0 t0 63#12, -- 390
    sb   t3 a0 0x0#12, -- 391
    add  t2 t2 a0, -- 392
    srli t0 t0 6#6, -- 393
    addi t3 t3 0x1#12, -- 394
    addi t4 t4 0xFFF#12, -- 395
    bne t4 zero 0x1fe8#13, -- 396 -> 390
    addi t4 zero 10#12, -- 397
    -- grindUnpack1 (global idx 398)
    andi a0 t1 63#12, -- 398
    sb   t3 a0 0x0#12, -- 399
    add  t2 t2 a0, -- 400
    srli t1 t1 6#6, -- 401
    addi t3 t3 0x1#12, -- 402
    addi t4 t4 0xFFF#12, -- 403
    bne t4 zero 0x1fe8#13, -- 404 -> 398
    addi t4 zero 660#12, -- 405
    beq t2 t4 0xc#13, -- 406 -> 409
    -- grindNext (global idx 407)
    addi t5 t5 0x1#12, -- 407
    j 0x1fff78#21, -- 408 -> 374
    -- grindOk (global idx 409)
    sd   s11 t5 0x358#12, -- 409
    addi a0 zero 0x1#12, -- 410
    ret, -- 411
    -- grindFail (global idx 412)
    addi a0 zero 0x0#12, -- 412
    ret ] -- 413

def xmssTreeSignCode : List (BitVec 32) :=
    -- procXmssTreeSign (global idx 414)
  [ bne a0 zero 0x8#13, -- 414 -> 416
    j 0xec#21, -- 415 -> 474
    -- xmssRec (global idx 416)
    addi sp sp 0xFD0#12, -- 416
    sd   sp ra 0x0#12, -- 417
    sd   sp s0 0x8#12, -- 418
    sd   sp s1 0x10#12, -- 419
    mv   s0 a0, -- 420
    mv   s1 a1, -- 421
    addi a0 s0 0xFFF#12, -- 422
    call 0x1fffdc#21, -- 423 -> 414
    sd   sp a0 0x18#12, -- 424
    sd   sp a1 0x20#12, -- 425
    addi a0 s0 0xFFF#12, -- 426
    addi t0 zero 0x1#12, -- 427
    sll  t0 t0 a0, -- 428
    add  a1 s1 t0, -- 429
    call 0x1fffc0#21, -- 430 -> 414
    ld   t0 s11 0x368#12, -- 431
    srl  t1 t0 s0, -- 432
    srl  t2 s1 s0, -- 433
    bne t1 t2 0x38#13, -- 434 -> 448
    addi t3 s0 0xFFF#12, -- 435
    slli t4 t3 4#6, -- 436
    add  t4 t4 s11, -- 437
    srl  t1 t0 t3, -- 438
    andi t1 t1 0x1#12, -- 439
    bne t1 zero 0x10#13, -- 440 -> 444
    sd   t4 a0 0x140#12, -- 441
    sd   t4 a1 0x148#12, -- 442
    j 0x14#21, -- 443 -> 448
    -- xmssPickLeft (global idx 444)
    ld   t0 sp 0x18#12, -- 444
    ld   t1 sp 0x20#12, -- 445
    sd   t4 t0 0x140#12, -- 446
    sd   t4 t1 0x148#12, -- 447
    -- xmssRecHash (global idx 448)
    ori  t0 s10 0x6#12, -- 448
    sd   gp t0 0x0#12, -- 449
    srl  t1 s1 s0, -- 450
    slli t1 t1 16#6, -- 451
    or   t1 t1 s0, -- 452
    sd   gp t1 0x8#12, -- 453
    ld   t0 sp 0x18#12, -- 454
    ld   t1 sp 0x20#12, -- 455
    sd   gp t0 0x10#12, -- 456
    sd   gp t1 0x18#12, -- 457
    sd   gp a0 0x20#12, -- 458
    sd   gp a1 0x28#12, -- 459
    sd   gp zero 0x30#12, -- 460
    sd   gp zero 0x38#12, -- 461
    addi a0 gp 0x0#12, -- 462
    addi a1 zero 64#12, -- 463
    addi a2 gp 0x180#12, -- 464
    addi t0 zero 0x0#12, -- 465
    ecall, -- 466
    ld   a0 gp 0x180#12, -- 467
    ld   a1 gp 0x188#12, -- 468
    ld   ra sp 0x0#12, -- 469
    ld   s0 sp 0x8#12, -- 470
    ld   s1 sp 0x10#12, -- 471
    addi sp sp 48#12, -- 472
    ret ] -- 473

def wotsLeafSignCode : List (BitVec 32) :=
    -- procWotsLeafSign (global idx 474)
  [ addi sp sp 0xFE0#12, -- 474
    sd   sp ra 0x0#12, -- 475
    sd   sp s0 0x8#12, -- 476
    sd   sp s1 0x10#12, -- 477
    sd   sp s2 0x18#12, -- 478
    mv   s0 a1, -- 479
    ld   t0 s11 0x368#12, -- 480
    addi t1 zero 0x0#12, -- 481
    bne s0 t0 0x8#13, -- 482 -> 484
    addi t1 zero 0x1#12, -- 483
    -- leafHarvStore (global idx 484)
    sd   s11 t1 0x378#12, -- 484
    addi s1 zero 0x0#12, -- 485
    addi s2 zero 10#12, -- 486
    -- leafPairLoop (global idx 487)
    beq s1 s2 0xb8#13, -- 487 -> 533
    ori  t0 s10 0x3#12, -- 488
    sd   gp t0 0x0#12, -- 489
    slli t1 s1 16#6, -- 490
    or   t1 t1 s0, -- 491
    sd   gp t1 0x8#12, -- 492
    ld   t0 zero 0x20#12, -- 493
    sd gp t0 0x10#12, -- 494
    ld   t0 zero 0x28#12, -- 495
    sd gp t0 0x18#12, -- 496
    ld   t0 zero 0x30#12, -- 497
    sd gp t0 0x20#12, -- 498
    ld   t0 zero 0x38#12, -- 499
    sd gp t0 0x28#12, -- 500
    sd   gp zero 0x30#12, -- 501
    sd   gp zero 0x38#12, -- 502
    addi a0 gp 0x0#12, -- 503
    addi a1 zero 64#12, -- 504
    addi a2 gp 0x180#12, -- 505
    addi t0 zero 0x0#12, -- 506
    ecall, -- 507
    ld   t0 gp 0x190#12, -- 508
    sd gp t0 0x1E0#12, -- 509
    ld   t0 gp 0x198#12, -- 510
    sd gp t0 0x1E8#12, -- 511
    mv   a0 s0, -- 512
    slli a1 s1 1#6, -- 513
    ld   a2 gp 0x180#12, -- 514
    ld   a3 gp 0x188#12, -- 515
    call 0xac#21, -- 516 -> 559
    slli t0 s1 5#6, -- 517
    add  t0 t0 gp, -- 518
    sd   t0 a0 0x280#12, -- 519
    sd   t0 a1 0x288#12, -- 520
    mv   a0 s0, -- 521
    slli a1 s1 1#6, -- 522
    addi a1 a1 0x1#12, -- 523
    ld   a2 gp 0x1E0#12, -- 524
    ld   a3 gp 0x1E8#12, -- 525
    call 0x84#21, -- 526 -> 559
    slli t0 s1 5#6, -- 527
    add  t0 t0 gp, -- 528
    sd   t0 a0 0x290#12, -- 529
    sd   t0 a1 0x298#12, -- 530
    addi s1 s1 0x1#12, -- 531
    j 0x1fff4c#21, -- 532 -> 487
    -- leafPairDone (global idx 533)
    ori  t0 s10 0x5#12, -- 533
    sd   gp t0 0x0#12, -- 534
    sd   gp s0 0x8#12, -- 535
    addi a0 gp 0x10#12, -- 536
    addi a1 gp 0x280#12, -- 537
    addi a2 zero 40#12, -- 538
    call 0x1ffa8c#21, -- 539 -> 190
    sd   gp zero 0x150#12, -- 540
    sd   gp zero 0x158#12, -- 541
    sd   gp zero 0x160#12, -- 542
    sd   gp zero 0x168#12, -- 543
    sd   gp zero 0x170#12, -- 544
    sd   gp zero 0x178#12, -- 545
    addi a0 gp 0x0#12, -- 546
    addi a1 zero 384#12, -- 547
    addi a2 gp 0x180#12, -- 548
    addi t0 zero 0x0#12, -- 549
    ecall, -- 550
    ld   a0 gp 0x180#12, -- 551
    ld   a1 gp 0x188#12, -- 552
    ld   ra sp 0x0#12, -- 553
    ld   s0 sp 0x8#12, -- 554
    ld   s1 sp 0x10#12, -- 555
    ld   s2 sp 0x18#12, -- 556
    addi sp sp 32#12, -- 557
    ret ] -- 558

def wotsChainSignCode : List (BitVec 32) :=
    -- procWotsChainSign (global idx 559)
  [ ori  t0 s10 0x4#12, -- 559
    sd   gp t0 0x0#12, -- 560
    slli t1 a1 16#6, -- 561
    or   t1 t1 a0, -- 562
    sd   gp a2 0x10#12, -- 563
    sd   gp a3 0x18#12, -- 564
    sd   gp zero 0x20#12, -- 565
    sd   gp zero 0x28#12, -- 566
    sd   gp zero 0x30#12, -- 567
    sd   gp zero 0x38#12, -- 568
    slli a4 a1 4#6, -- 569
    add  a4 a4 s11, -- 570
    addi t6 zero 64#12, -- 571
    ld   t0 s11 0x378#12, -- 572
    beq t0 zero 0xc#13, -- 573 -> 576
    add  t0 gp a1, -- 574
    lbu  t6 t0 0x400#12, -- 575
    -- chainStart (global idx 576)
    addi t2 zero 0x0#12, -- 576
    addi t3 zero 63#12, -- 577
    -- chainLoop (global idx 578)
    bne t2 t6 0x14#13, -- 578 -> 583
    ld   t4 gp 0x10#12, -- 579
    ld   t5 gp 0x18#12, -- 580
    sd   a4 t4 0x0#12, -- 581
    sd   a4 t5 0x8#12, -- 582
    -- chainSkipHarv (global idx 583)
    beq t2 t3 0x3c#13, -- 583 -> 598
    slli t4 t2 32#6, -- 584
    or   t4 t4 t1, -- 585
    sd   gp t4 0x8#12, -- 586
    addi a0 gp 0x0#12, -- 587
    addi a1 zero 64#12, -- 588
    addi a2 gp 0x180#12, -- 589
    addi t0 zero 0x0#12, -- 590
    ecall, -- 591
    ld   t4 gp 0x180#12, -- 592
    ld   t5 gp 0x188#12, -- 593
    sd   gp t4 0x10#12, -- 594
    sd   gp t5 0x18#12, -- 595
    addi t2 t2 0x1#12, -- 596
    j 0x1fffb4#21, -- 597 -> 578
    -- chainDone (global idx 598)
    ld   a0 gp 0x10#12, -- 598
    ld   a1 gp 0x18#12, -- 599
    ret ] -- 600

def signCode : List (BitVec 32) :=
  mainCode ++ memcpyBytesBlock ++ memcpyWordsBlock ++ forsTreeCode ++ wotsGrindCode ++ xmssTreeSignCode ++ wotsLeafSignCode ++ wotsChainSignCode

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

theorem signCode_length : signCode.length = TOTAL_SIGN_INSNS := by
  simp only [signCode, List.length_append, mainCode_length, memcpyBytesBlock_length, memcpyWordsBlock_length, forsTreeCode_length, wotsGrindCode_length, xmssTreeSignCode_length, wotsLeafSignCode_length, wotsChainSignCode_length]
  rfl

theorem signImage_byteSize : signImage.byteSize = 2404 := by
  simp [Image.byteSize, signImage, signCode_length, TOTAL_SIGN_INSNS]

theorem signImage_valid : signImage.Valid W2_SIZES W2_LAYOUT :=
  W2_image_valid signImage rfl (by dsimp only [signImage]; rw [signCode_length]; decide)

end ShrincsGolfCandidate.W2.Prog.Sign

#print axioms ShrincsGolfCandidate.W2.Prog.Sign.signImage_valid
