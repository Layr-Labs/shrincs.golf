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
def IDX_forsCall : Nat := 112
def IDX_forsPostTree : Nat := 113
def IDX_forsNext : Nat := 124
def IDX_forsDone : Nat := 126
def IDX_htLoop : Nat := 151
def IDX_htHpOk : Nat := 156
def IDX_htDone : Nat := 191
def IDX_haltFail : Nat := 194
def IDX_procMemcpyBytes : Nat := 197
def IDX_procMemcpyWords : Nat := 205
def IDX_procForsTree : Nat := 213
def IDX_forsBaseRight : Nat := 275
def IDX_forsBaseHash : Nat := 283
def IDX_forsRec : Nat := 302
def IDX_forsRecPickLeft : Nat := 319
def IDX_forsRecHash : Nat := 323
def IDX_procWotsGrind : Nat := 346
def IDX_grindLoop : Nat := 359
def IDX_grindUnpack0 : Nat := 371
def IDX_grindUnpack1 : Nat := 379
def IDX_grindNext : Nat := 388
def IDX_grindOk : Nat := 390
def IDX_grindFail : Nat := 393
def IDX_procXmssTreeSign : Nat := 395
def IDX_xmssRec : Nat := 397
def IDX_xmssPickLeft : Nat := 414
def IDX_xmssRecHash : Nat := 418
def IDX_procWotsLeafSign : Nat := 434
def IDX_leafHarvStore : Nat := 444
def IDX_leafPairLoop : Nat := 447
def IDX_leafPairDone : Nat := 489
def IDX_procWotsChainSign : Nat := 510
def IDX_chainStart : Nat := 527
def IDX_chainLoop : Nat := 529
def IDX_chainSkipHarv : Nat := 534
def IDX_chainDone : Nat := 545
def IDX_hash64 : Nat := 548
def IDX_hashN : Nat := 549
def IDX_hashEcall : Nat := 552
def IDX_hashRet : Nat := 553
def IDX_forsRecEpi : Nat := 341
def IDX_forsRecRet : Nat := 345
def IDX_recPro : Nat := 556
def IDX_recMid : Nat := 564

def LEN_mainCode : Nat := 197
def LEN_memcpyBytesBlock : Nat := 8
def LEN_memcpyWordsBlock : Nat := 8
def LEN_forsTreeCode : Nat := 133
def LEN_wotsGrindCode : Nat := 49
def LEN_xmssTreeSignCode : Nat := 39
def LEN_wotsLeafSignCode : Nat := 76
def LEN_wotsChainSignCode : Nat := 38
def LEN_hashCode : Nat := 23
def TOTAL_SIGN_INSNS : Nat := 571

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
    ld   t1 gp 0x180#12, -- 32
    slli s2 t1 26#6, -- 33
    srli t1 t1 38#6, -- 34
    ld   t2 gp 0x188#12, -- 35
    slli t0 t2 26#6, -- 36
    or   t0 t0 t1, -- 37
    sd gp t0 0x10#12, -- 38
    srli t2 t2 38#6, -- 39
    ld   t0 gp 0x190#12, -- 40
    slli t0 t0 58#6, -- 41
    srli t0 t0 32#6, -- 42
    or   t0 t0 t2, -- 43
    sd gp t0 0x18#12, -- 44
    addi t0 zero 0x2#12, -- 45
    sd gp t0 0x0#12, -- 46
    ld   t0 zero 0x0#12, -- 47
    sd gp t0 0x20#12, -- 48
    ld   t0 zero 0x8#12, -- 49
    sd gp t0 0x28#12, -- 50
    ld   t0 zero 0x10#12, -- 51
    sd gp t0 0x30#12, -- 52
    ld   t0 zero 0x18#12, -- 53
    sd gp t0 0x38#12, -- 54
    addi t0 t0 0x0#12, -- 55
    addi t0 t0 0x0#12, -- 56
    addi s0 zero 0x0#12, -- 57
    lui  s1 0x2720#20, -- 58
    addi s1 s1 0x480#12, -- 59
    -- powLoop (global idx 60)
    beq s0 s1 0x218#13, -- 60 -> haltFail (194)
    or   t0 s2 s0, -- 61
    sd   gp t0 0x8#12, -- 62
    addi a0 gp 0x0#12, -- 63
    addi a1 zero 64#12, -- 64
    addi a2 gp 0x180#12, -- 65
    addi t0 zero 0x0#12, -- 66
    addi t0 zero 0x0#12, -- 67
    ecall, -- 68
    ld   t0 gp 0x180#12, -- 69
    slli t0 t0 40#6, -- 70
    srli t0 t0 40#6, -- 71
    addi t1 zero 150#12, -- 72
    bltu t0 t1 0xC#13, -- 73 -> powOk (76)
    addi s0 s0 0x1#12, -- 74
    j 0x1FFFC4#21, -- 75 -> powLoop (60)
    -- powOk (global idx 76)
    addi t0 t0 0x0#12, -- 76
    addi a0 zero 0x80#12, -- 77
    addi a1 gp 0x8#12, -- 78
    addi a2 zero 20#12, -- 79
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
    addi s8 zero 0x94#12, -- 95
    addi s7 zero 8#12, -- 96
    -- forsLoop (global idx 97)
    beq s9 s7 0x74#13, -- 97 -> forsDone (126)
    srli t2 s9 2#6, -- 98   word select: 0 for trees 0..3, 1 for trees 4..7
    slli t2 t2 3#6, -- 99
    add  t2 t2 s11, -- 100
    ld   t0 t2 0x330#12, -- 101  running index word (SIGN_HMSG w2 / w3)
    srli t1 t0 14#6, -- 102
    sd   t2 t1 0x330#12, -- 103  store back the word shifted by 14 for the next tree
    sltiu t4 s9 6#12, -- 104  tall := (t < 6)
    addi t3 zero 51#12, -- 105
    sub  t3 t3 t4, -- 106  50 for tall trees, 51 for the two short trees
    slli t0 t0 50#6, -- 107
    srl  t0 t0 t3, -- 108  leaf index: 14-bit field (tall) or field >> 1 (short)
    sd   s11 t0 0x368#12, -- 109
    addi a0 t4 12#12, -- 110  height - 1 = 13 (tall) / 12 (short)
    addi a1 zero 0x0#12, -- 111
    call 0x194#21, -- 112 -> procForsTree (213)
    slli t0 s9 4#6, -- 113
    add  t0 t0 gp, -- 114
    sd   t0 a0 0x200#12, -- 115
    sd   t0 a1 0x208#12, -- 116
    mv   a0 s8, -- 117
    addi a1 s11 0x200#12, -- 118
    sltiu a2 s9 6#12, -- 119
    slli a2 a2 4#6, -- 120
    addi a2 a2 224#12, -- 121  240 B (tall) / 224 B (short)
    add  s8 s8 a2, -- 122
    call 0x128#21, -- 123 -> procMemcpyBytes (197)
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
    call 0x2D0#21, -- 166 -> procWotsGrind (346)
    beq a0 zero 0x6C#13, -- 167 -> haltFail (194)
    mv   a0 s6, -- 168
    addi a1 zero 0x0#12, -- 169
    call 0x384#21, -- 170 -> procXmssTreeSign (395)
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
  [ bne a0 zero 0x164#13, -- 213 -> forsRec (302)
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
    jal a5 0x4F8#21, -- 230 -> hash64 (548)
    sd gp a0 0x1A0#12, -- 231
    sd gp a1 0x1A8#12, -- 232
    ld   t0 gp 0x190#12, -- 233
    sd gp t0 0x1E0#12, -- 234
    ld   t0 gp 0x198#12, -- 235
    sd gp t0 0x1E8#12, -- 236
    ori  t0 s10 0x9#12, -- 237
    sd   gp t0 0x0#12, -- 238
    slli t1 t5 17#6, -- 239
    or   t1 t1 s9, -- 240
    sd   gp t1 0x8#12, -- 241
    sd gp a0 0x10#12, -- 242
    sd gp a1 0x18#12, -- 243
    sd   gp zero 0x20#12, -- 244
    sd   gp zero 0x28#12, -- 245
    sd   gp zero 0x30#12, -- 246
    sd   gp zero 0x38#12, -- 247
    jal a5 0x4B0#21, -- 248 -> hash64 (548)
    sd gp a0 0x1C0#12, -- 249
    sd gp a1 0x1C8#12, -- 250
    slli t1 t5 1#6, -- 251
    addi t1 t1 0x1#12, -- 252
    slli t1 t1 16#6, -- 253
    or   t1 t1 s9, -- 254
    sd   gp t1 0x8#12, -- 255
    ld   t0 gp 0x1E0#12, -- 256
    sd gp t0 0x10#12, -- 257
    ld   t0 gp 0x1E8#12, -- 258
    sd gp t0 0x18#12, -- 259
    jal a5 0x480#21, -- 260 -> hash64 (548)
    ld   t0 s11 0x368#12, -- 261
    srli t1 t0 1#6, -- 262
    bne t1 t5 0x50#13, -- 263 -> forsBaseHash (283)
    andi t2 t0 0x1#12, -- 264
    bne t2 zero 0x28#13, -- 265 -> forsBaseRight (275)
    ld   t0 gp 0x1A0#12, -- 266
    sd s11 t0 0x200#12, -- 267
    ld   t0 gp 0x1A8#12, -- 268
    sd s11 t0 0x208#12, -- 269
    ld   t0 gp 0x180#12, -- 270
    sd s11 t0 0x210#12, -- 271
    ld   t0 gp 0x188#12, -- 272
    sd s11 t0 0x218#12, -- 273
    j 0x24#21, -- 274 -> forsBaseHash (283)
    -- forsBaseRight (global idx 275)
    ld   t0 gp 0x1E0#12, -- 275
    sd s11 t0 0x200#12, -- 276
    ld   t0 gp 0x1E8#12, -- 277
    sd s11 t0 0x208#12, -- 278
    ld   t0 gp 0x1C0#12, -- 279
    sd s11 t0 0x210#12, -- 280
    ld   t0 gp 0x1C8#12, -- 281
    sd s11 t0 0x218#12, -- 282
    -- forsBaseHash (global idx 283)
    ori  t0 s10 0xA#12, -- 283
    sd   gp t0 0x0#12, -- 284
    slli t1 t5 32#6, -- 285
    lui  t2 0x10#20, -- 286
    or   t1 t1 t2, -- 287
    or   t1 t1 s9, -- 288
    sd   gp t1 0x8#12, -- 289
    ld   t0 gp 0x1C0#12, -- 290
    sd gp t0 0x10#12, -- 291
    ld   t0 gp 0x1C8#12, -- 292
    sd gp t0 0x18#12, -- 293
    ld   t0 gp 0x180#12, -- 294
    sd gp t0 0x20#12, -- 295
    ld   t0 gp 0x188#12, -- 296
    sd gp t0 0x28#12, -- 297
    sd   gp zero 0x30#12, -- 298
    sd   gp zero 0x38#12, -- 299
    jal a5 0x3E0#21, -- 300 -> hash64 (548)
    ret, -- 301
    -- forsRec (global idx 302)
    jal a5 0x3F8#21, -- 302 -> recPro (556)
    call 0x1FFE98#21, -- 303 -> procForsTree (213)
    jal a5 0x410#21, -- 304 -> recMid (564)
    call 0x1FFE90#21, -- 305 -> procForsTree (213)
    ld   t0 s11 0x368#12, -- 306
    addi t1 s0 0x1#12, -- 307
    srl  t2 t0 t1, -- 308
    srl  t3 s1 s0, -- 309
    bne t2 t3 0x34#13, -- 310 -> forsRecHash (323)
    slli t4 s0 4#6, -- 311
    add  t4 t4 s11, -- 312
    srl  t2 t0 s0, -- 313
    andi t2 t2 0x1#12, -- 314
    bne t2 zero 0x10#13, -- 315 -> forsRecPickLeft (319)
    sd   t4 a0 0x210#12, -- 316
    sd   t4 a1 0x218#12, -- 317
    j 0x14#21, -- 318 -> forsRecHash (323)
    -- forsRecPickLeft (global idx 319)
    ld   t0 sp 0x18#12, -- 319
    ld   t1 sp 0x20#12, -- 320
    sd   t4 t0 0x210#12, -- 321
    sd   t4 t1 0x218#12, -- 322
    -- forsRecHash (global idx 323)
    ori  t0 s10 0xA#12, -- 323
    sd   gp t0 0x0#12, -- 324
    srl  t1 s1 s0, -- 325
    slli t1 t1 32#6, -- 326
    addi t2 s0 0x1#12, -- 327
    slli t2 t2 16#6, -- 328
    or   t1 t1 t2, -- 329
    or   t1 t1 s9, -- 330
    sd   gp t1 0x8#12, -- 331
    ld   t0 sp 0x18#12, -- 332
    ld   t1 sp 0x20#12, -- 333
    sd   gp t0 0x10#12, -- 334
    sd   gp t1 0x18#12, -- 335
    sd   gp a0 0x20#12, -- 336
    sd   gp a1 0x28#12, -- 337
    sd   gp zero 0x30#12, -- 338
    sd   gp zero 0x38#12, -- 339
    jal a5 0x340#21, -- 340 -> hash64 (548)
    -- forsRecEpi (global idx 341)
    ld   ra sp 0x0#12, -- 341
    ld   s0 sp 0x8#12, -- 342
    ld   s1 sp 0x10#12, -- 343
    addi sp sp 48#12, -- 344
    -- forsRecRet (global idx 345)
    ret ] -- 345

def wotsGrindCode : List (BitVec 32) :=
    -- procWotsGrind (global idx 346)
  [ ori  t0 s10 0x7#12, -- 346
    sd   gp t0 0x0#12, -- 347
    sd   gp a0 0x8#12, -- 348
    ld   t0 s11 0x340#12, -- 349
    sd gp t0 0x10#12, -- 350
    ld   t0 s11 0x348#12, -- 351
    sd gp t0 0x18#12, -- 352
    sd   gp zero 0x28#12, -- 353
    sd   gp zero 0x30#12, -- 354
    sd   gp zero 0x38#12, -- 355
    addi t5 zero 0x0#12, -- 356
    lui  t6 0x6AD#20, -- 357
    addi t6 t6 0xFC0#12, -- 358
    -- grindLoop (global idx 359)
    beq t5 t6 0x88#13, -- 359 -> grindFail (393)
    sd   gp t5 0x20#12, -- 360
    jal a5 0x2EC#21, -- 361 -> hash64 (548)
    ld   t0 gp 0x180#12, -- 362
    ld   t1 gp 0x188#12, -- 363
    srli t2 t0 60#6, -- 364
    bne t2 zero 0x5C#13, -- 365 -> grindNext (388)
    srli t2 t1 60#6, -- 366
    bne t2 zero 0x54#13, -- 367 -> grindNext (388)
    addi t2 zero 0x0#12, -- 368
    addi t3 gp 0x400#12, -- 369
    addi t4 zero 10#12, -- 370
    -- grindUnpack0 (global idx 371)
    andi a0 t0 63#12, -- 371
    sb   t3 a0 0x0#12, -- 372
    add  t2 t2 a0, -- 373
    srli t0 t0 6#6, -- 374
    addi t3 t3 0x1#12, -- 375
    addi t4 t4 0xFFF#12, -- 376
    bne t4 zero 0x1FE8#13, -- 377 -> grindUnpack0 (371)
    addi t4 zero 10#12, -- 378
    -- grindUnpack1 (global idx 379)
    andi a0 t1 63#12, -- 379
    sb   t3 a0 0x0#12, -- 380
    add  t2 t2 a0, -- 381
    srli t1 t1 6#6, -- 382
    addi t3 t3 0x1#12, -- 383
    addi t4 t4 0xFFF#12, -- 384
    bne t4 zero 0x1FE8#13, -- 385 -> grindUnpack1 (379)
    addi t4 zero 660#12, -- 386
    beq t2 t4 0xC#13, -- 387 -> grindOk (390)
    -- grindNext (global idx 388)
    addi t5 t5 0x1#12, -- 388
    j 0x1FFF88#21, -- 389 -> grindLoop (359)
    -- grindOk (global idx 390)
    sd   s11 t5 0x358#12, -- 390
    addi a0 zero 0x1#12, -- 391
    ret, -- 392
    -- grindFail (global idx 393)
    addi a0 zero 0x0#12, -- 393
    ret ] -- 394

def xmssTreeSignCode : List (BitVec 32) :=
    -- procXmssTreeSign (global idx 395)
  [ bne a0 zero 0x8#13, -- 395 -> xmssRec (397)
    j 0x98#21, -- 396 -> procWotsLeafSign (434)
    -- xmssRec (global idx 397)
    jal a5 0x27C#21, -- 397 -> recPro (556)
    call 0x1FFFF4#21, -- 398 -> procXmssTreeSign (395)
    jal a5 0x294#21, -- 399 -> recMid (564)
    call 0x1FFFEC#21, -- 400 -> procXmssTreeSign (395)
    ld   t0 s11 0x368#12, -- 401
    srl  t1 t0 s0, -- 402
    srl  t2 s1 s0, -- 403
    bne t1 t2 0x38#13, -- 404 -> xmssRecHash (418)
    addi t3 s0 0xFFF#12, -- 405
    slli t4 t3 4#6, -- 406
    add  t4 t4 s11, -- 407
    srl  t1 t0 t3, -- 408
    andi t1 t1 0x1#12, -- 409
    bne t1 zero 0x10#13, -- 410 -> xmssPickLeft (414)
    sd   t4 a0 0x140#12, -- 411
    sd   t4 a1 0x148#12, -- 412
    j 0x14#21, -- 413 -> xmssRecHash (418)
    -- xmssPickLeft (global idx 414)
    ld   t0 sp 0x18#12, -- 414
    ld   t1 sp 0x20#12, -- 415
    sd   t4 t0 0x140#12, -- 416
    sd   t4 t1 0x148#12, -- 417
    -- xmssRecHash (global idx 418)
    ori  t0 s10 0x6#12, -- 418
    sd   gp t0 0x0#12, -- 419
    srl  t1 s1 s0, -- 420
    slli t1 t1 16#6, -- 421
    or   t1 t1 s0, -- 422
    sd   gp t1 0x8#12, -- 423
    ld   t0 sp 0x18#12, -- 424
    ld   t1 sp 0x20#12, -- 425
    sd   gp t0 0x10#12, -- 426
    sd   gp t1 0x18#12, -- 427
    sd   gp a0 0x20#12, -- 428
    sd   gp a1 0x28#12, -- 429
    sd   gp zero 0x30#12, -- 430
    sd   gp zero 0x38#12, -- 431
    jal a5 0x1D0#21, -- 432 -> hash64 (548)
    j 0x1FFE90#21 ] -- 433 -> forsRecEpi (341)

def wotsLeafSignCode : List (BitVec 32) :=
    -- procWotsLeafSign (global idx 434)
  [ addi sp sp 0xFE0#12, -- 434
    sd   sp ra 0x0#12, -- 435
    sd   sp s0 0x8#12, -- 436
    sd   sp s1 0x10#12, -- 437
    sd   sp s2 0x18#12, -- 438
    mv   s0 a1, -- 439
    ld   t0 s11 0x368#12, -- 440
    addi t1 zero 0x0#12, -- 441
    bne s0 t0 0x8#13, -- 442 -> leafHarvStore (444)
    addi t1 zero 0x1#12, -- 443
    -- leafHarvStore (global idx 444)
    sd   s11 t1 0x378#12, -- 444
    addi s1 zero 0x0#12, -- 445
    addi s2 zero 10#12, -- 446
    -- leafPairLoop (global idx 447)
    beq s1 s2 0xA8#13, -- 447 -> leafPairDone (489)
    ori  t0 s10 0x3#12, -- 448
    sd   gp t0 0x0#12, -- 449
    slli t1 s1 16#6, -- 450
    or   t1 t1 s0, -- 451
    sd   gp t1 0x8#12, -- 452
    ld   t0 zero 0x20#12, -- 453
    sd gp t0 0x10#12, -- 454
    ld   t0 zero 0x28#12, -- 455
    sd gp t0 0x18#12, -- 456
    ld   t0 zero 0x30#12, -- 457
    sd gp t0 0x20#12, -- 458
    ld   t0 zero 0x38#12, -- 459
    sd gp t0 0x28#12, -- 460
    sd   gp zero 0x30#12, -- 461
    sd   gp zero 0x38#12, -- 462
    jal a5 0x154#21, -- 463 -> hash64 (548)
    ld   t0 gp 0x190#12, -- 464
    sd gp t0 0x1E0#12, -- 465
    ld   t0 gp 0x198#12, -- 466
    sd gp t0 0x1E8#12, -- 467
    mv   a0 s0, -- 468
    slli a1 s1 1#6, -- 469
    ld   a2 gp 0x180#12, -- 470
    ld   a3 gp 0x188#12, -- 471
    call 0x98#21, -- 472 -> procWotsChainSign (510)
    slli t0 s1 5#6, -- 473
    add  t0 t0 gp, -- 474
    sd   t0 a0 0x280#12, -- 475
    sd   t0 a1 0x288#12, -- 476
    mv   a0 s0, -- 477
    slli a1 s1 1#6, -- 478
    addi a1 a1 0x1#12, -- 479
    ld   a2 gp 0x1E0#12, -- 480
    ld   a3 gp 0x1E8#12, -- 481
    call 0x70#21, -- 482 -> procWotsChainSign (510)
    slli t0 s1 5#6, -- 483
    add  t0 t0 gp, -- 484
    sd   t0 a0 0x290#12, -- 485
    sd   t0 a1 0x298#12, -- 486
    addi s1 s1 0x1#12, -- 487
    j 0x1FFF5C#21, -- 488 -> leafPairLoop (447)
    -- leafPairDone (global idx 489)
    ori  t0 s10 0x5#12, -- 489
    sd   gp t0 0x0#12, -- 490
    sd   gp s0 0x8#12, -- 491
    addi a0 gp 0x10#12, -- 492
    addi a1 gp 0x280#12, -- 493
    addi a2 zero 40#12, -- 494
    call 0x1FFB78#21, -- 495 -> procMemcpyWords (205)
    sd   gp zero 0x150#12, -- 496
    sd   gp zero 0x158#12, -- 497
    sd   gp zero 0x160#12, -- 498
    sd   gp zero 0x168#12, -- 499
    sd   gp zero 0x170#12, -- 500
    sd   gp zero 0x178#12, -- 501
    addi a1 zero 384#12, -- 502
    jal a5 0xB8#21, -- 503 -> hashN (549)
    ld   ra sp 0x0#12, -- 504
    ld   s0 sp 0x8#12, -- 505
    ld   s1 sp 0x10#12, -- 506
    ld   s2 sp 0x18#12, -- 507
    addi sp sp 32#12, -- 508
    ret ] -- 509

def wotsChainSignCode : List (BitVec 32) :=
    -- procWotsChainSign (global idx 510)
  [ ori  t0 s10 0x4#12, -- 510
    sd   gp t0 0x0#12, -- 511
    slli t1 a1 16#6, -- 512
    or   t1 t1 a0, -- 513
    sd   gp a2 0x10#12, -- 514
    sd   gp a3 0x18#12, -- 515
    sd   gp zero 0x20#12, -- 516
    sd   gp zero 0x28#12, -- 517
    sd   gp zero 0x30#12, -- 518
    sd   gp zero 0x38#12, -- 519
    slli a4 a1 4#6, -- 520
    add  a4 a4 s11, -- 521
    addi t6 zero 64#12, -- 522
    ld   t0 s11 0x378#12, -- 523
    beq t0 zero 0xC#13, -- 524 -> chainStart (527)
    add  t0 gp a1, -- 525
    lbu  t6 t0 0x400#12, -- 526
    -- chainStart (global idx 527)
    addi t2 zero 0x0#12, -- 527
    addi t3 zero 63#12, -- 528
    -- chainLoop (global idx 529)
    bne t2 t6 0x14#13, -- 529 -> chainSkipHarv (534)
    ld   t4 gp 0x10#12, -- 530
    ld   t5 gp 0x18#12, -- 531
    sd   a4 t4 0x0#12, -- 532
    sd   a4 t5 0x8#12, -- 533
    -- chainSkipHarv (global idx 534)
    beq t2 t3 0x2C#13, -- 534 -> chainDone (545)
    slli t4 t2 32#6, -- 535
    or   t4 t4 t1, -- 536
    sd   gp t4 0x8#12, -- 537
    jal a5 0x28#21, -- 538 -> hash64 (548)
    ld   t4 gp 0x180#12, -- 539
    ld   t5 gp 0x188#12, -- 540
    sd   gp t4 0x10#12, -- 541
    sd   gp t5 0x18#12, -- 542
    addi t2 t2 0x1#12, -- 543
    j 0x1FFFC4#21, -- 544 -> chainLoop (529)
    -- chainDone (global idx 545)
    ld   a0 gp 0x10#12, -- 545
    ld   a1 gp 0x18#12, -- 546
    ret ] -- 547

def hashCode : List (BitVec 32) :=
    -- hash64 (global idx 548)
  [ addi a1 zero 64#12, -- 548
    -- hashN (global idx 549)
    addi a0 gp 0x0#12, -- 549
    addi a2 gp 0x180#12, -- 550
    addi t0 zero 0x0#12, -- 551
    -- hashEcall (global idx 552)
    ecall, -- 552
    -- hashRet (global idx 553)
    ld   a0 gp 0x180#12, -- 553
    ld   a1 gp 0x188#12, -- 554
    jalr zero a5 0x0#12, -- 555
    -- recPro (global idx 556)
    addi sp sp 0xFD0#12, -- 556
    sd   sp ra 0x0#12, -- 557
    sd   sp s0 0x8#12, -- 558
    sd   sp s1 0x10#12, -- 559
    mv   s0 a0, -- 560
    mv   s1 a1, -- 561
    addi a0 s0 0xFFF#12, -- 562
    jalr zero a5 0x0#12, -- 563
    -- recMid (global idx 564)
    sd   sp a0 0x18#12, -- 564
    sd   sp a1 0x20#12, -- 565
    addi a0 s0 0xFFF#12, -- 566
    addi t0 zero 0x1#12, -- 567
    sll  t0 t0 a0, -- 568
    add  a1 s1 t0, -- 569
    jalr zero a5 0x0#12 ] -- 570

def signCode : List (BitVec 32) :=
  mainCode ++ memcpyBytesBlock ++ memcpyWordsBlock ++ forsTreeCode ++ wotsGrindCode ++ xmssTreeSignCode ++ wotsLeafSignCode ++ wotsChainSignCode ++ hashCode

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
theorem hashCode_length : hashCode.length = LEN_hashCode := rfl

theorem signCode_length : signCode.length = TOTAL_SIGN_INSNS := by
  simp only [signCode, List.length_append, mainCode_length, memcpyBytesBlock_length, memcpyWordsBlock_length, forsTreeCode_length, wotsGrindCode_length, xmssTreeSignCode_length, wotsLeafSignCode_length, wotsChainSignCode_length, hashCode_length]
  rfl

theorem signImage_byteSize : signImage.byteSize = 2284 := by
  simp [Image.byteSize, signImage, signCode_length, TOTAL_SIGN_INSNS]

theorem signImage_valid : signImage.Valid W2_SIZES W2_LAYOUT :=
  W2_image_valid signImage rfl (by dsimp only [signImage]; rw [signCode_length]; decide)

end ShrincsGolfCandidate.W2.Prog.Sign

#print axioms ShrincsGolfCandidate.W2.Prog.Sign.signImage_valid
