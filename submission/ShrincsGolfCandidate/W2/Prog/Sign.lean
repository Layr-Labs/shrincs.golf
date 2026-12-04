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
def IDX_powLoop : Nat := 60
def IDX_powOk : Nat := 76
def IDX_forsLoop : Nat := 97
def IDX_forsHiWord : Nat := 103
def IDX_forsExtract : Nat := 105
def IDX_forsDone : Nat := 126
def IDX_htLoop : Nat := 151
def IDX_htHpOk : Nat := 156
def IDX_htDone : Nat := 191
def IDX_haltFail : Nat := 194
def IDX_procMemcpyBytes : Nat := 197
def IDX_procMemcpyWords : Nat := 205
def IDX_procForsTree : Nat := 213
def IDX_forsBaseRight : Nat := 293
def IDX_forsBaseHash : Nat := 301
def IDX_forsRec : Nat := 326
def IDX_forsRecPickLeft : Nat := 354
def IDX_forsRecHash : Nat := 358
def IDX_procWotsGrind : Nat := 387
def IDX_grindLoop : Nat := 400
def IDX_grindUnpack0 : Nat := 416
def IDX_grindUnpack1 : Nat := 424
def IDX_grindNext : Nat := 433
def IDX_grindOk : Nat := 435
def IDX_grindFail : Nat := 438
def IDX_procXmssTreeSign : Nat := 440
def IDX_xmssRec : Nat := 442
def IDX_xmssPickLeft : Nat := 470
def IDX_xmssRecHash : Nat := 474
def IDX_procWotsLeafSign : Nat := 500
def IDX_leafHarvStore : Nat := 510
def IDX_leafPairLoop : Nat := 513
def IDX_leafPairDone : Nat := 559
def IDX_procWotsChainSign : Nat := 585
def IDX_chainStart : Nat := 602
def IDX_chainLoop : Nat := 604
def IDX_chainSkipHarv : Nat := 609
def IDX_chainDone : Nat := 624
def IDX_forsBEntry : Nat := 627
def IDX_forsLoopB : Nat := 628
def IDX_forsHiWordB : Nat := 634
def IDX_forsExtractB : Nat := 636

def LEN_mainCode : Nat := 197
def LEN_memcpyBytesBlock : Nat := 8
def LEN_memcpyWordsBlock : Nat := 8
def LEN_forsTreeCode : Nat := 174
def LEN_wotsGrindCode : Nat := 53
def LEN_xmssTreeSignCode : Nat := 60
def LEN_wotsLeafSignCode : Nat := 85
def LEN_wotsChainSignCode : Nat := 42
def LEN_forsBCode : Nat := 30
def TOTAL_SIGN_INSNS : Nat := 657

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
    sd   gp zero 0x48#12, -- 20
    sd   gp zero 0x50#12, -- 21
    sd   gp zero 0x58#12, -- 22
    sd   gp zero 0x60#12, -- 23
    sd   gp zero 0x68#12, -- 24
    sd   gp zero 0x70#12, -- 25
    sd   gp zero 0x78#12, -- 26
    addi a0 gp 0x0#12, -- 27
    addi a1 zero 128#12, -- 28
    addi a2 gp 0x180#12, -- 29
    addi t0 zero 0x0#12, -- 30
    ecall, -- 31
    ld   t0 gp 0x180#12, -- 32
    sd s11 t0 0x300#12, -- 33
    ld   t0 gp 0x188#12, -- 34
    sd s11 t0 0x308#12, -- 35
    ld   t0 gp 0x190#12, -- 36
    andi t0 t0 0xFF#12, -- 37
    sd s11 t0 0x310#12, -- 38
    addi a0 zero 0x80#12, -- 39
    addi a1 s11 0x300#12, -- 40
    addi a2 zero 17#12, -- 41
    call 0x26C#21, -- 42 -> procMemcpyBytes (197)
    ld   t0 zero 0x0#12, -- 43
    sd gp t0 0x8#12, -- 44
    ld   t0 zero 0x8#12, -- 45
    sd gp t0 0x10#12, -- 46
    ld   t0 zero 0x10#12, -- 47
    sd gp t0 0x18#12, -- 48
    ld   t0 zero 0x18#12, -- 49
    sd gp t0 0x20#12, -- 50
    ld   t0 s11 0x300#12, -- 51
    sd gp t0 0x28#12, -- 52
    ld   t0 s11 0x308#12, -- 53
    sd gp t0 0x30#12, -- 54
    ld   t0 s11 0x310#12, -- 55
    sd gp t0 0x38#12, -- 56
    addi s0 zero 0x0#12, -- 57
    lui  s1 0x2687#20, -- 58
    addi s1 s1 0x480#12, -- 59
    -- powLoop (global idx 60)
    beq s0 s1 0x218#13, -- 60 -> haltFail (194)
    slli t0 s0 32#6, -- 61
    ori  t0 t0 0x2#12, -- 62
    sd   gp t0 0x0#12, -- 63
    addi a0 gp 0x0#12, -- 64
    addi a1 zero 64#12, -- 65
    addi a2 gp 0x180#12, -- 66
    addi t0 zero 0x0#12, -- 67
    ecall, -- 68
    ld   t0 gp 0x180#12, -- 69
    slli t0 t0 40#6, -- 70
    srli t0 t0 40#6, -- 71
    addi t1 zero 128#12, -- 72
    bltu t0 t1 0xC#13, -- 73 -> powOk (76)
    addi s0 s0 0x1#12, -- 74
    j 0x1FFFC4#21, -- 75 -> powLoop (60)
    -- powOk (global idx 76)
    sd   s11 s0 0x350#12, -- 76
    addi a0 zero 0x91#12, -- 77
    addi a1 s11 0x350#12, -- 78
    addi a2 zero 4#12, -- 79
    call 0x1D4#21, -- 80 -> procMemcpyBytes (197)
    ld   t0 gp 0x180#12, -- 81
    sd s11 t0 0x320#12, -- 82
    ld   t0 gp 0x188#12, -- 83
    sd s11 t0 0x328#12, -- 84
    ld   t0 gp 0x190#12, -- 85
    sd s11 t0 0x330#12, -- 86
    ld   t0 gp 0x198#12, -- 87
    sd s11 t0 0x338#12, -- 88
    ld   t0 s11 0x328#12, -- 89
    slli t0 t0 20#6, -- 90
    srli t0 t0 20#6, -- 91
    sd   s11 t0 0x360#12, -- 92
    slli s10 t0 16#6, -- 93
    addi s9 zero 0x0#12, -- 94
    addi s8 zero 0x95#12, -- 95
    addi s7 zero 6#12, -- 96
    -- forsLoop (global idx 97): long trees t = 0..5
    beq s9 s7 0x848#13, -- 97 -> forsBEntry (627)
    addi t2 zero 4#12, -- 98
    bgeu s9 t2 0x10#13, -- 99 -> forsHiWord (103)
    ld   t0 s11 0x330#12, -- 100
    mv   t1 s9, -- 101
    j 0xC#21, -- 102 -> forsExtract (105)
    -- forsHiWord (global idx 103)
    ld   t0 s11 0x338#12, -- 103
    addi t1 s9 0xFFC#12, -- 104
    -- forsExtract (global idx 105)
    slli t2 t1 4#6, -- 105
    slli t3 t1 1#6, -- 106
    sub  t2 t2 t3, -- 107
    srl  t0 t0 t2, -- 108
    slli t0 t0 50#6, -- 109
    srli t0 t0 50#6, -- 110
    sd   s11 t0 0x368#12, -- 111
    addi a0 zero 13#12, -- 112
    addi a1 zero 0x0#12, -- 113
    call 0x18C#21, -- 114 -> procForsTree (213)
    slli t0 s9 4#6, -- 115
    add  t0 t0 gp, -- 116
    sd   t0 a0 0x200#12, -- 117
    sd   t0 a1 0x208#12, -- 118
    mv   a0 s8, -- 119
    addi a1 s11 0x200#12, -- 120
    addi a2 zero 240#12, -- 121
    call 0x12C#21, -- 122 -> procMemcpyBytes (197)
    addi s8 s8 240#12, -- 123
    addi s9 s9 0x1#12, -- 124
    j 0x1FFF90#21, -- 125 -> forsLoop (97)
    -- forsDone (global idx 126)
    ori  t0 s10 0xB#12, -- 126
    sd   gp t0 0x0#12, -- 127
    sd   gp zero 0x8#12, -- 128
    addi a0 gp 0x10#12, -- 129
    addi a1 gp 0x200#12, -- 130
    addi a2 zero 16#12, -- 131
    call 0x124#21, -- 132 -> procMemcpyWords (205)
    sd   gp zero 0x90#12, -- 133
    sd   gp zero 0x98#12, -- 134
    sd   gp zero 0xA0#12, -- 135
    sd   gp zero 0xA8#12, -- 136
    sd   gp zero 0xB0#12, -- 137
    sd   gp zero 0xB8#12, -- 138
    addi a0 gp 0x0#12, -- 139
    addi a1 zero 192#12, -- 140
    addi a2 gp 0x180#12, -- 141
    addi t0 zero 0x0#12, -- 142
    ecall, -- 143
    ld   t0 gp 0x180#12, -- 144
    sd s11 t0 0x340#12, -- 145
    ld   t0 gp 0x188#12, -- 146
    sd s11 t0 0x348#12, -- 147
    addi s9 zero 0x0#12, -- 148
    ld   s7 s11 0x360#12, -- 149
    addi s4 zero 5#12, -- 150
    -- htLoop (global idx 151)
    beq s9 s4 0xA0#13, -- 151 -> htDone (191)
    addi s6 zero 9#12, -- 152
    addi t0 zero 4#12, -- 153
    bltu s9 t0 0x8#13, -- 154 -> htHpOk (156)
    addi s6 zero 8#12, -- 155
    -- htHpOk (global idx 156)
    addi t0 zero 0x1#12, -- 156
    sll  t0 t0 s6, -- 157
    addi t0 t0 0xFFF#12, -- 158
    and  s5 s7 t0, -- 159
    srl  s7 s7 s6, -- 160
    slli t0 s7 16#6, -- 161
    slli t1 s9 8#6, -- 162
    or   s10 t0 t1, -- 163
    sd   s11 s5 0x368#12, -- 164
    mv   a0 s5, -- 165
    call 0x374#21, -- 166 -> procWotsGrind (387)
    beq a0 zero 0x6C#13, -- 167 -> haltFail (194)
    mv   a0 s6, -- 168
    addi a1 zero 0x0#12, -- 169
    call 0x438#21, -- 170 -> procXmssTreeSign (440)
    sd   s11 a0 0x340#12, -- 171
    sd   s11 a1 0x348#12, -- 172
    mv   a0 s8, -- 173
    addi a1 s11 0x358#12, -- 174
    addi a2 zero 3#12, -- 175
    call 0x54#21, -- 176 -> procMemcpyBytes (197)
    addi s8 s8 3#12, -- 177
    mv   a0 s8, -- 178
    mv   a1 s11, -- 179
    addi a2 zero 320#12, -- 180
    call 0x40#21, -- 181 -> procMemcpyBytes (197)
    addi s8 s8 320#12, -- 182
    mv   a0 s8, -- 183
    addi a1 s11 0x140#12, -- 184
    slli a2 s6 4#6, -- 185
    call 0x2C#21, -- 186 -> procMemcpyBytes (197)
    slli t0 s6 4#6, -- 187
    add  s8 s8 t0, -- 188
    addi s9 s9 0x1#12, -- 189
    j 0x1FFF64#21, -- 190 -> htLoop (151)
    -- htDone (global idx 191)
    addi t0 zero 0x1#12, -- 191
    addi a0 zero 0x0#12, -- 192
    ecall, -- 193
    -- haltFail (global idx 194)
    addi t0 zero 0x1#12, -- 194
    addi a0 zero 0x1#12, -- 195
    ecall ] -- 196

abbrev memcpyBytesBlock : List (BitVec 32) := procMemcpyBytes

abbrev memcpyWordsBlock : List (BitVec 32) := procMemcpyWords

def forsTreeCode : List (BitVec 32) :=
    -- procForsTree (global idx 213)
  [ bne a0 zero 0x1C4#13, -- 213 -> forsRec (326)
    mv   t5 a1, -- 214
    ori  t0 s10 0x8#12, -- 215
    sd   gp t0 0x0#12, -- 216
    slli t1 t5 16#6, -- 217
    or   t1 t1 s9, -- 218
    sd   gp t1 0x8#12, -- 219
    ld   t0 zero 0x20#12, -- 220
    sd gp t0 0x10#12, -- 221
    ld   t0 zero 0x28#12, -- 222
    sd gp t0 0x18#12, -- 223
    ld   t0 zero 0x30#12, -- 224
    sd gp t0 0x20#12, -- 225
    ld   t0 zero 0x38#12, -- 226
    sd gp t0 0x28#12, -- 227
    sd   gp zero 0x30#12, -- 228
    sd   gp zero 0x38#12, -- 229
    addi a0 gp 0x0#12, -- 230
    addi a1 zero 64#12, -- 231
    addi a2 gp 0x180#12, -- 232
    addi t0 zero 0x0#12, -- 233
    ecall, -- 234
    ld   t0 gp 0x180#12, -- 235
    sd gp t0 0x1A0#12, -- 236
    ld   t0 gp 0x188#12, -- 237
    sd gp t0 0x1A8#12, -- 238
    ld   t0 gp 0x190#12, -- 239
    sd gp t0 0x1E0#12, -- 240
    ld   t0 gp 0x198#12, -- 241
    sd gp t0 0x1E8#12, -- 242
    ori  t0 s10 0x9#12, -- 243
    sd   gp t0 0x0#12, -- 244
    slli t1 t5 17#6, -- 245
    or   t1 t1 s9, -- 246
    sd   gp t1 0x8#12, -- 247
    ld   t0 gp 0x1A0#12, -- 248
    sd gp t0 0x10#12, -- 249
    ld   t0 gp 0x1A8#12, -- 250
    sd gp t0 0x18#12, -- 251
    sd   gp zero 0x20#12, -- 252
    sd   gp zero 0x28#12, -- 253
    sd   gp zero 0x30#12, -- 254
    sd   gp zero 0x38#12, -- 255
    addi a0 gp 0x0#12, -- 256
    addi a1 zero 64#12, -- 257
    addi a2 gp 0x180#12, -- 258
    addi t0 zero 0x0#12, -- 259
    ecall, -- 260
    ld   t0 gp 0x180#12, -- 261
    sd gp t0 0x1C0#12, -- 262
    ld   t0 gp 0x188#12, -- 263
    sd gp t0 0x1C8#12, -- 264
    slli t1 t5 1#6, -- 265
    addi t1 t1 0x1#12, -- 266
    slli t1 t1 16#6, -- 267
    or   t1 t1 s9, -- 268
    sd   gp t1 0x8#12, -- 269
    ld   t0 gp 0x1E0#12, -- 270
    sd gp t0 0x10#12, -- 271
    ld   t0 gp 0x1E8#12, -- 272
    sd gp t0 0x18#12, -- 273
    addi a0 gp 0x0#12, -- 274
    addi a1 zero 64#12, -- 275
    addi a2 gp 0x180#12, -- 276
    addi t0 zero 0x0#12, -- 277
    ecall, -- 278
    ld   t0 s11 0x368#12, -- 279
    srli t1 t0 1#6, -- 280
    bne t1 t5 0x50#13, -- 281 -> forsBaseHash (301)
    andi t2 t0 0x1#12, -- 282
    bne t2 zero 0x28#13, -- 283 -> forsBaseRight (293)
    ld   t0 gp 0x1A0#12, -- 284
    sd s11 t0 0x200#12, -- 285
    ld   t0 gp 0x1A8#12, -- 286
    sd s11 t0 0x208#12, -- 287
    ld   t0 gp 0x180#12, -- 288
    sd s11 t0 0x210#12, -- 289
    ld   t0 gp 0x188#12, -- 290
    sd s11 t0 0x218#12, -- 291
    j 0x24#21, -- 292 -> forsBaseHash (301)
    -- forsBaseRight (global idx 293)
    ld   t0 gp 0x1E0#12, -- 293
    sd s11 t0 0x200#12, -- 294
    ld   t0 gp 0x1E8#12, -- 295
    sd s11 t0 0x208#12, -- 296
    ld   t0 gp 0x1C0#12, -- 297
    sd s11 t0 0x210#12, -- 298
    ld   t0 gp 0x1C8#12, -- 299
    sd s11 t0 0x218#12, -- 300
    -- forsBaseHash (global idx 301)
    ori  t0 s10 0xA#12, -- 301
    sd   gp t0 0x0#12, -- 302
    slli t1 t5 32#6, -- 303
    lui  t2 0x10#20, -- 304
    or   t1 t1 t2, -- 305
    or   t1 t1 s9, -- 306
    sd   gp t1 0x8#12, -- 307
    ld   t0 gp 0x1C0#12, -- 308
    sd gp t0 0x10#12, -- 309
    ld   t0 gp 0x1C8#12, -- 310
    sd gp t0 0x18#12, -- 311
    ld   t0 gp 0x180#12, -- 312
    sd gp t0 0x20#12, -- 313
    ld   t0 gp 0x188#12, -- 314
    sd gp t0 0x28#12, -- 315
    sd   gp zero 0x30#12, -- 316
    sd   gp zero 0x38#12, -- 317
    addi a0 gp 0x0#12, -- 318
    addi a1 zero 64#12, -- 319
    addi a2 gp 0x180#12, -- 320
    addi t0 zero 0x0#12, -- 321
    ecall, -- 322
    ld   a0 gp 0x180#12, -- 323
    ld   a1 gp 0x188#12, -- 324
    ret, -- 325
    -- forsRec (global idx 326)
    addi sp sp 0xFD0#12, -- 326
    sd   sp ra 0x0#12, -- 327
    sd   sp s0 0x8#12, -- 328
    sd   sp s1 0x10#12, -- 329
    mv   s0 a0, -- 330
    mv   s1 a1, -- 331
    addi a0 s0 0xFFF#12, -- 332
    call 0x1FFE20#21, -- 333 -> procForsTree (213)
    sd   sp a0 0x18#12, -- 334
    sd   sp a1 0x20#12, -- 335
    addi a0 s0 0xFFF#12, -- 336
    addi t0 zero 0x1#12, -- 337
    sll  t0 t0 a0, -- 338
    add  a1 s1 t0, -- 339
    call 0x1FFE04#21, -- 340 -> procForsTree (213)
    ld   t0 s11 0x368#12, -- 341
    addi t1 s0 0x1#12, -- 342
    srl  t2 t0 t1, -- 343
    srl  t3 s1 s0, -- 344
    bne t2 t3 0x34#13, -- 345 -> forsRecHash (358)
    slli t4 s0 4#6, -- 346
    add  t4 t4 s11, -- 347
    srl  t2 t0 s0, -- 348
    andi t2 t2 0x1#12, -- 349
    bne t2 zero 0x10#13, -- 350 -> forsRecPickLeft (354)
    sd   t4 a0 0x210#12, -- 351
    sd   t4 a1 0x218#12, -- 352
    j 0x14#21, -- 353 -> forsRecHash (358)
    -- forsRecPickLeft (global idx 354)
    ld   t0 sp 0x18#12, -- 354
    ld   t1 sp 0x20#12, -- 355
    sd   t4 t0 0x210#12, -- 356
    sd   t4 t1 0x218#12, -- 357
    -- forsRecHash (global idx 358)
    ori  t0 s10 0xA#12, -- 358
    sd   gp t0 0x0#12, -- 359
    srl  t1 s1 s0, -- 360
    slli t1 t1 32#6, -- 361
    addi t2 s0 0x1#12, -- 362
    slli t2 t2 16#6, -- 363
    or   t1 t1 t2, -- 364
    or   t1 t1 s9, -- 365
    sd   gp t1 0x8#12, -- 366
    ld   t0 sp 0x18#12, -- 367
    ld   t1 sp 0x20#12, -- 368
    sd   gp t0 0x10#12, -- 369
    sd   gp t1 0x18#12, -- 370
    sd   gp a0 0x20#12, -- 371
    sd   gp a1 0x28#12, -- 372
    sd   gp zero 0x30#12, -- 373
    sd   gp zero 0x38#12, -- 374
    addi a0 gp 0x0#12, -- 375
    addi a1 zero 64#12, -- 376
    addi a2 gp 0x180#12, -- 377
    addi t0 zero 0x0#12, -- 378
    ecall, -- 379
    ld   a0 gp 0x180#12, -- 380
    ld   a1 gp 0x188#12, -- 381
    ld   ra sp 0x0#12, -- 382
    ld   s0 sp 0x8#12, -- 383
    ld   s1 sp 0x10#12, -- 384
    addi sp sp 48#12, -- 385
    ret ] -- 386

def wotsGrindCode : List (BitVec 32) :=
    -- procWotsGrind (global idx 387)
  [ ori  t0 s10 0x7#12, -- 387
    sd   gp t0 0x0#12, -- 388
    sd   gp a0 0x8#12, -- 389
    ld   t0 s11 0x340#12, -- 390
    sd gp t0 0x10#12, -- 391
    ld   t0 s11 0x348#12, -- 392
    sd gp t0 0x18#12, -- 393
    sd   gp zero 0x28#12, -- 394
    sd   gp zero 0x30#12, -- 395
    sd   gp zero 0x38#12, -- 396
    addi t5 zero 0x0#12, -- 397
    lui  t6 0x6AD#20, -- 398
    addi t6 t6 0xFC0#12, -- 399
    -- grindLoop (global idx 400)
    beq t5 t6 0x98#13, -- 400 -> grindFail (438)
    sd   gp t5 0x20#12, -- 401
    addi a0 gp 0x0#12, -- 402
    addi a1 zero 64#12, -- 403
    addi a2 gp 0x180#12, -- 404
    addi t0 zero 0x0#12, -- 405
    ecall, -- 406
    ld   t0 gp 0x180#12, -- 407
    ld   t1 gp 0x188#12, -- 408
    srli t2 t0 60#6, -- 409
    bne t2 zero 0x5C#13, -- 410 -> grindNext (433)
    srli t2 t1 60#6, -- 411
    bne t2 zero 0x54#13, -- 412 -> grindNext (433)
    addi t2 zero 0x0#12, -- 413
    addi t3 gp 0x400#12, -- 414
    addi t4 zero 10#12, -- 415
    -- grindUnpack0 (global idx 416)
    andi a0 t0 63#12, -- 416
    sb   t3 a0 0x0#12, -- 417
    add  t2 t2 a0, -- 418
    srli t0 t0 6#6, -- 419
    addi t3 t3 0x1#12, -- 420
    addi t4 t4 0xFFF#12, -- 421
    bne t4 zero 0x1FE8#13, -- 422 -> grindUnpack0 (416)
    addi t4 zero 10#12, -- 423
    -- grindUnpack1 (global idx 424)
    andi a0 t1 63#12, -- 424
    sb   t3 a0 0x0#12, -- 425
    add  t2 t2 a0, -- 426
    srli t1 t1 6#6, -- 427
    addi t3 t3 0x1#12, -- 428
    addi t4 t4 0xFFF#12, -- 429
    bne t4 zero 0x1FE8#13, -- 430 -> grindUnpack1 (424)
    addi t4 zero 660#12, -- 431
    beq t2 t4 0xC#13, -- 432 -> grindOk (435)
    -- grindNext (global idx 433)
    addi t5 t5 0x1#12, -- 433
    j 0x1FFF78#21, -- 434 -> grindLoop (400)
    -- grindOk (global idx 435)
    sd   s11 t5 0x358#12, -- 435
    addi a0 zero 0x1#12, -- 436
    ret, -- 437
    -- grindFail (global idx 438)
    addi a0 zero 0x0#12, -- 438
    ret ] -- 439

def xmssTreeSignCode : List (BitVec 32) :=
    -- procXmssTreeSign (global idx 440)
  [ bne a0 zero 0x8#13, -- 440 -> xmssRec (442)
    j 0xEC#21, -- 441 -> procWotsLeafSign (500)
    -- xmssRec (global idx 442)
    addi sp sp 0xFD0#12, -- 442
    sd   sp ra 0x0#12, -- 443
    sd   sp s0 0x8#12, -- 444
    sd   sp s1 0x10#12, -- 445
    mv   s0 a0, -- 446
    mv   s1 a1, -- 447
    addi a0 s0 0xFFF#12, -- 448
    call 0x1FFFDC#21, -- 449 -> procXmssTreeSign (440)
    sd   sp a0 0x18#12, -- 450
    sd   sp a1 0x20#12, -- 451
    addi a0 s0 0xFFF#12, -- 452
    addi t0 zero 0x1#12, -- 453
    sll  t0 t0 a0, -- 454
    add  a1 s1 t0, -- 455
    call 0x1FFFC0#21, -- 456 -> procXmssTreeSign (440)
    ld   t0 s11 0x368#12, -- 457
    srl  t1 t0 s0, -- 458
    srl  t2 s1 s0, -- 459
    bne t1 t2 0x38#13, -- 460 -> xmssRecHash (474)
    addi t3 s0 0xFFF#12, -- 461
    slli t4 t3 4#6, -- 462
    add  t4 t4 s11, -- 463
    srl  t1 t0 t3, -- 464
    andi t1 t1 0x1#12, -- 465
    bne t1 zero 0x10#13, -- 466 -> xmssPickLeft (470)
    sd   t4 a0 0x140#12, -- 467
    sd   t4 a1 0x148#12, -- 468
    j 0x14#21, -- 469 -> xmssRecHash (474)
    -- xmssPickLeft (global idx 470)
    ld   t0 sp 0x18#12, -- 470
    ld   t1 sp 0x20#12, -- 471
    sd   t4 t0 0x140#12, -- 472
    sd   t4 t1 0x148#12, -- 473
    -- xmssRecHash (global idx 474)
    ori  t0 s10 0x6#12, -- 474
    sd   gp t0 0x0#12, -- 475
    srl  t1 s1 s0, -- 476
    slli t1 t1 16#6, -- 477
    or   t1 t1 s0, -- 478
    sd   gp t1 0x8#12, -- 479
    ld   t0 sp 0x18#12, -- 480
    ld   t1 sp 0x20#12, -- 481
    sd   gp t0 0x10#12, -- 482
    sd   gp t1 0x18#12, -- 483
    sd   gp a0 0x20#12, -- 484
    sd   gp a1 0x28#12, -- 485
    sd   gp zero 0x30#12, -- 486
    sd   gp zero 0x38#12, -- 487
    addi a0 gp 0x0#12, -- 488
    addi a1 zero 64#12, -- 489
    addi a2 gp 0x180#12, -- 490
    addi t0 zero 0x0#12, -- 491
    ecall, -- 492
    ld   a0 gp 0x180#12, -- 493
    ld   a1 gp 0x188#12, -- 494
    ld   ra sp 0x0#12, -- 495
    ld   s0 sp 0x8#12, -- 496
    ld   s1 sp 0x10#12, -- 497
    addi sp sp 48#12, -- 498
    ret ] -- 499

def wotsLeafSignCode : List (BitVec 32) :=
    -- procWotsLeafSign (global idx 500)
  [ addi sp sp 0xFE0#12, -- 500
    sd   sp ra 0x0#12, -- 501
    sd   sp s0 0x8#12, -- 502
    sd   sp s1 0x10#12, -- 503
    sd   sp s2 0x18#12, -- 504
    mv   s0 a1, -- 505
    ld   t0 s11 0x368#12, -- 506
    addi t1 zero 0x0#12, -- 507
    bne s0 t0 0x8#13, -- 508 -> leafHarvStore (510)
    addi t1 zero 0x1#12, -- 509
    -- leafHarvStore (global idx 510)
    sd   s11 t1 0x378#12, -- 510
    addi s1 zero 0x0#12, -- 511
    addi s2 zero 10#12, -- 512
    -- leafPairLoop (global idx 513)
    beq s1 s2 0xB8#13, -- 513 -> leafPairDone (559)
    ori  t0 s10 0x3#12, -- 514
    sd   gp t0 0x0#12, -- 515
    slli t1 s1 16#6, -- 516
    or   t1 t1 s0, -- 517
    sd   gp t1 0x8#12, -- 518
    ld   t0 zero 0x20#12, -- 519
    sd gp t0 0x10#12, -- 520
    ld   t0 zero 0x28#12, -- 521
    sd gp t0 0x18#12, -- 522
    ld   t0 zero 0x30#12, -- 523
    sd gp t0 0x20#12, -- 524
    ld   t0 zero 0x38#12, -- 525
    sd gp t0 0x28#12, -- 526
    sd   gp zero 0x30#12, -- 527
    sd   gp zero 0x38#12, -- 528
    addi a0 gp 0x0#12, -- 529
    addi a1 zero 64#12, -- 530
    addi a2 gp 0x180#12, -- 531
    addi t0 zero 0x0#12, -- 532
    ecall, -- 533
    ld   t0 gp 0x190#12, -- 534
    sd gp t0 0x1E0#12, -- 535
    ld   t0 gp 0x198#12, -- 536
    sd gp t0 0x1E8#12, -- 537
    mv   a0 s0, -- 538
    slli a1 s1 1#6, -- 539
    ld   a2 gp 0x180#12, -- 540
    ld   a3 gp 0x188#12, -- 541
    call 0xAC#21, -- 542 -> procWotsChainSign (585)
    slli t0 s1 5#6, -- 543
    add  t0 t0 gp, -- 544
    sd   t0 a0 0x280#12, -- 545
    sd   t0 a1 0x288#12, -- 546
    mv   a0 s0, -- 547
    slli a1 s1 1#6, -- 548
    addi a1 a1 0x1#12, -- 549
    ld   a2 gp 0x1E0#12, -- 550
    ld   a3 gp 0x1E8#12, -- 551
    call 0x84#21, -- 552 -> procWotsChainSign (585)
    slli t0 s1 5#6, -- 553
    add  t0 t0 gp, -- 554
    sd   t0 a0 0x290#12, -- 555
    sd   t0 a1 0x298#12, -- 556
    addi s1 s1 0x1#12, -- 557
    j 0x1FFF4C#21, -- 558 -> leafPairLoop (513)
    -- leafPairDone (global idx 559)
    ori  t0 s10 0x5#12, -- 559
    sd   gp t0 0x0#12, -- 560
    sd   gp s0 0x8#12, -- 561
    addi a0 gp 0x10#12, -- 562
    addi a1 gp 0x280#12, -- 563
    addi a2 zero 40#12, -- 564
    call 0x1FFA60#21, -- 565 -> procMemcpyWords (205)
    sd   gp zero 0x150#12, -- 566
    sd   gp zero 0x158#12, -- 567
    sd   gp zero 0x160#12, -- 568
    sd   gp zero 0x168#12, -- 569
    sd   gp zero 0x170#12, -- 570
    sd   gp zero 0x178#12, -- 571
    addi a0 gp 0x0#12, -- 572
    addi a1 zero 384#12, -- 573
    addi a2 gp 0x180#12, -- 574
    addi t0 zero 0x0#12, -- 575
    ecall, -- 576
    ld   a0 gp 0x180#12, -- 577
    ld   a1 gp 0x188#12, -- 578
    ld   ra sp 0x0#12, -- 579
    ld   s0 sp 0x8#12, -- 580
    ld   s1 sp 0x10#12, -- 581
    ld   s2 sp 0x18#12, -- 582
    addi sp sp 32#12, -- 583
    ret ] -- 584

def wotsChainSignCode : List (BitVec 32) :=
    -- procWotsChainSign (global idx 585)
  [ ori  t0 s10 0x4#12, -- 585
    sd   gp t0 0x0#12, -- 586
    slli t1 a1 16#6, -- 587
    or   t1 t1 a0, -- 588
    sd   gp a2 0x10#12, -- 589
    sd   gp a3 0x18#12, -- 590
    sd   gp zero 0x20#12, -- 591
    sd   gp zero 0x28#12, -- 592
    sd   gp zero 0x30#12, -- 593
    sd   gp zero 0x38#12, -- 594
    slli a4 a1 4#6, -- 595
    add  a4 a4 s11, -- 596
    addi t6 zero 64#12, -- 597
    ld   t0 s11 0x378#12, -- 598
    beq t0 zero 0xC#13, -- 599 -> chainStart (602)
    add  t0 gp a1, -- 600
    lbu  t6 t0 0x400#12, -- 601
    -- chainStart (global idx 602)
    addi t2 zero 0x0#12, -- 602
    addi t3 zero 63#12, -- 603
    -- chainLoop (global idx 604)
    bne t2 t6 0x14#13, -- 604 -> chainSkipHarv (609)
    ld   t4 gp 0x10#12, -- 605
    ld   t5 gp 0x18#12, -- 606
    sd   a4 t4 0x0#12, -- 607
    sd   a4 t5 0x8#12, -- 608
    -- chainSkipHarv (global idx 609)
    beq t2 t3 0x3C#13, -- 609 -> chainDone (624)
    slli t4 t2 32#6, -- 610
    or   t4 t4 t1, -- 611
    sd   gp t4 0x8#12, -- 612
    addi a0 gp 0x0#12, -- 613
    addi a1 zero 64#12, -- 614
    addi a2 gp 0x180#12, -- 615
    addi t0 zero 0x0#12, -- 616
    ecall, -- 617
    ld   t4 gp 0x180#12, -- 618
    ld   t5 gp 0x188#12, -- 619
    sd   gp t4 0x10#12, -- 620
    sd   gp t5 0x18#12, -- 621
    addi t2 t2 0x1#12, -- 622
    j 0x1FFFB4#21, -- 623 -> chainLoop (604)
    -- chainDone (global idx 624)
    ld   a0 gp 0x10#12, -- 624
    ld   a1 gp 0x18#12, -- 625
    ret ] -- 626

/-- Short-tree FORS loop (`t = 6, 7`, height `13`), reached from the long-tree loop exit (`idx 97`).
Same layout as `forsLoop` (`idx 97..125` ↦ `628..656`) with a `13`-bit leaf mask, `a0 = 12` and a
`224 B` tree signature; exits to `forsDone` (`idx 126`). -/
def forsBCode : List (BitVec 32) :=
    -- forsBEntry (global idx 627)
  [ addi s7 zero 8#12, -- 627
    -- forsLoopB (global idx 628)
    beq s9 s7 0x1828#13, -- 628 -> forsDone (126)
    addi t2 zero 4#12, -- 629
    bgeu s9 t2 0x10#13, -- 630 -> forsHiWordB (634)
    ld   t0 s11 0x330#12, -- 631
    mv   t1 s9, -- 632
    j 0xC#21, -- 633 -> forsExtractB (636)
    -- forsHiWordB (global idx 634)
    ld   t0 s11 0x338#12, -- 634
    addi t1 s9 0xFFC#12, -- 635
    -- forsExtractB (global idx 636)
    slli t2 t1 4#6, -- 636
    slli t3 t1 1#6, -- 637
    sub  t2 t2 t3, -- 638
    srl  t0 t0 t2, -- 639
    slli t0 t0 51#6, -- 640
    srli t0 t0 51#6, -- 641
    sd   s11 t0 0x368#12, -- 642
    addi a0 zero 12#12, -- 643
    addi a1 zero 0x0#12, -- 644
    call 0x1FF940#21, -- 645 -> procForsTree (213)
    slli t0 s9 4#6, -- 646
    add  t0 t0 gp, -- 647
    sd   t0 a0 0x200#12, -- 648
    sd   t0 a1 0x208#12, -- 649
    mv   a0 s8, -- 650
    addi a1 s11 0x200#12, -- 651
    addi a2 zero 224#12, -- 652
    call 0x1FF8E0#21, -- 653 -> procMemcpyBytes (197)
    addi s8 s8 224#12, -- 654
    addi s9 s9 0x1#12, -- 655
    j 0x1FFF90#21 ] -- 656 -> forsLoopB (628)

def signCode : List (BitVec 32) :=
  mainCode ++ memcpyBytesBlock ++ memcpyWordsBlock ++ forsTreeCode ++ wotsGrindCode ++ xmssTreeSignCode ++ wotsLeafSignCode ++ wotsChainSignCode ++ forsBCode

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
theorem forsBCode_length : forsBCode.length = LEN_forsBCode := rfl

theorem signCode_length : signCode.length = TOTAL_SIGN_INSNS := by
  simp only [signCode, List.length_append, mainCode_length, memcpyBytesBlock_length, memcpyWordsBlock_length, forsTreeCode_length, wotsGrindCode_length, xmssTreeSignCode_length, wotsLeafSignCode_length, wotsChainSignCode_length, forsBCode_length]
  rfl

theorem signImage_byteSize : signImage.byteSize = 2628 := by
  simp [Image.byteSize, signImage, signCode_length, TOTAL_SIGN_INSNS]

theorem signImage_valid : signImage.Valid W2_SIZES W2_LAYOUT :=
  W2_image_valid signImage rfl (by dsimp only [signImage]; rw [signCode_length]; decide)

end ShrincsGolfCandidate.W2.Prog.Sign

#print axioms ShrincsGolfCandidate.W2.Prog.Sign.signImage_valid
