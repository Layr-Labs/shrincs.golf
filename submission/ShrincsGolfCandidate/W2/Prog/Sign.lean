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
def IDX_powLoop : Nat := 58
def IDX_powOk : Nat := 73
def IDX_forsLoop : Nat := 93
def IDX_forsCall : Nat := 108
def IDX_forsPostTree : Nat := 109
def IDX_forsNext : Nat := 120
def IDX_forsDone : Nat := 122
def IDX_htLoop : Nat := 147
def IDX_htHpOk : Nat := 152
def IDX_htDone : Nat := 184
def IDX_haltFail : Nat := 187
def IDX_procMemcpyBytes : Nat := 190
def IDX_procMemcpyWords : Nat := 198
def IDX_procForsTree : Nat := 206
def IDX_forsBaseRight : Nat := 268
def IDX_forsBaseHash : Nat := 276
def IDX_forsRec : Nat := 295
def IDX_forsRecPickLeft : Nat := 312
def IDX_forsRecHash : Nat := 316
def IDX_procWotsGrind : Nat := 339
def IDX_grindLoop : Nat := 352
def IDX_grindUnpack0 : Nat := 364
def IDX_grindUnpack1 : Nat := 372
def IDX_grindNext : Nat := 381
def IDX_grindOk : Nat := 383
def IDX_grindFail : Nat := 386
def IDX_procXmssTreeSign : Nat := 388
def IDX_xmssRec : Nat := 390
def IDX_xmssPickLeft : Nat := 407
def IDX_xmssRecHash : Nat := 411
def IDX_procWotsLeafSign : Nat := 427
def IDX_leafHarvStore : Nat := 437
def IDX_leafPairLoop : Nat := 440
def IDX_leafPairDone : Nat := 482
def IDX_procWotsChainSign : Nat := 503
def IDX_chainStart : Nat := 520
def IDX_chainLoop : Nat := 522
def IDX_chainSkipHarv : Nat := 527
def IDX_chainDone : Nat := 538
def IDX_hash64 : Nat := 541
def IDX_hashN : Nat := 542
def IDX_hashEcall : Nat := 545
def IDX_hashRet : Nat := 546
def IDX_forsRecEpi : Nat := 334
def IDX_forsRecRet : Nat := 338
def IDX_recPro : Nat := 549
def IDX_recMid : Nat := 557

def LEN_mainCode : Nat := 190
def LEN_memcpyBytesBlock : Nat := 8
def LEN_memcpyWordsBlock : Nat := 8
def LEN_forsTreeCode : Nat := 133
def LEN_wotsGrindCode : Nat := 49
def LEN_xmssTreeSignCode : Nat := 39
def LEN_wotsLeafSignCode : Nat := 76
def LEN_wotsChainSignCode : Nat := 38
def LEN_hashCode : Nat := 23
def TOTAL_SIGN_INSNS : Nat := 564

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
    addi s0 zero 0x0#12, -- 55
    lui  s1 0x2720#20, -- 56
    addi s1 s1 0x480#12, -- 57
    -- powLoop (global idx 58)
    beq s0 s1 0x204#13, -- 58 -> haltFail (187)
    or   t0 s2 s0, -- 59
    sd   gp t0 0x8#12, -- 60
    addi a0 gp 0x0#12, -- 61
    addi a1 zero 64#12, -- 62
    addi a2 gp 0x180#12, -- 63
    addi t0 zero 0x0#12, -- 64
    ecall, -- 65
    ld   t0 gp 0x180#12, -- 66
    slli t0 t0 40#6, -- 67
    srli t0 t0 40#6, -- 68
    addi t1 zero 149#12, -- 69
    bltu t0 t1 0xC#13, -- 70 -> powOk (73)
    addi s0 s0 0x1#12, -- 71
    j 0x1FFFC8#21, -- 72 -> powLoop (58)
    -- powOk (global idx 73)
    addi a0 zero 0x80#12, -- 73
    addi a1 gp 0x8#12, -- 74
    addi a2 zero 20#12, -- 75
    call 0x1C8#21, -- 76 -> procMemcpyBytes (190)
    ld   t0 gp 0x180#12, -- 77
    sd s11 t0 0x320#12, -- 78
    ld   t0 gp 0x188#12, -- 79
    sd s11 t0 0x328#12, -- 80
    ld   t0 gp 0x190#12, -- 81
    sd s11 t0 0x330#12, -- 82
    ld   t0 gp 0x198#12, -- 83
    sd s11 t0 0x338#12, -- 84
    ld   t0 s11 0x328#12, -- 85
    slli t0 t0 20#6, -- 86
    srli t0 t0 20#6, -- 87
    sd   s11 t0 0x360#12, -- 88
    slli s10 t0 16#6, -- 89
    addi s9 zero 0x0#12, -- 90
    addi s8 zero 0x94#12, -- 91
    addi s7 zero 8#12, -- 92
    -- forsLoop (global idx 93)
    beq s9 s7 0x74#13, -- 93 -> forsDone (122)
    srli t2 s9 2#6, -- 94   word select: 0 for trees 0..3, 1 for trees 4..7
    slli t2 t2 3#6, -- 95
    add  t2 t2 s11, -- 96
    ld   t0 t2 0x330#12, -- 97  running index word (SIGN_HMSG w2 / w3)
    srli t1 t0 14#6, -- 98
    sd   t2 t1 0x330#12, -- 99  store back the word shifted by 14 for the next tree
    sltiu t4 s9 6#12, -- 100  tall := (t < 6)
    addi t3 zero 51#12, -- 101
    sub  t3 t3 t4, -- 102  50 for tall trees, 51 for the two short trees
    slli t0 t0 50#6, -- 103
    srl  t0 t0 t3, -- 104  leaf index: 14-bit field (tall) or field >> 1 (short)
    sd   s11 t0 0x368#12, -- 105
    addi a0 t4 12#12, -- 106  height - 1 = 13 (tall) / 12 (short)
    addi a1 zero 0x0#12, -- 107
    call 0x188#21, -- 108 -> procForsTree (206)
    slli t0 s9 4#6, -- 109
    add  t0 t0 gp, -- 110
    sd   t0 a0 0x200#12, -- 111
    sd   t0 a1 0x208#12, -- 112
    mv   a0 s8, -- 113
    addi a1 s11 0x200#12, -- 114
    sltiu a2 s9 6#12, -- 115
    slli a2 a2 4#6, -- 116
    addi a2 a2 224#12, -- 117  240 B (tall) / 224 B (short)
    add  s8 s8 a2, -- 118
    call 0x11C#21, -- 119 -> procMemcpyBytes (190)
    addi s9 s9 0x1#12, -- 120
    j 0x1FFF90#21, -- 121 -> forsLoop (93)
    -- forsDone (global idx 122)
    ori  t0 s10 0xB#12, -- 122
    sd   gp t0 0x0#12, -- 123
    sd   gp zero 0x8#12, -- 124
    addi a0 gp 0x10#12, -- 125
    addi a1 gp 0x200#12, -- 126
    addi a2 zero 16#12, -- 127
    call 0x118#21, -- 128 -> procMemcpyWords (198)
    sd   gp zero 0x90#12, -- 129
    sd   gp zero 0x98#12, -- 130
    sd   gp zero 0xA0#12, -- 131
    sd   gp zero 0xA8#12, -- 132
    sd   gp zero 0xB0#12, -- 133
    sd   gp zero 0xB8#12, -- 134
    addi a0 gp 0x0#12, -- 135
    addi a1 zero 192#12, -- 136
    addi a2 gp 0x180#12, -- 137
    addi t0 zero 0x0#12, -- 138
    ecall, -- 139
    ld   t0 gp 0x180#12, -- 140
    sd s11 t0 0x340#12, -- 141
    ld   t0 gp 0x188#12, -- 142
    sd s11 t0 0x348#12, -- 143
    addi s9 zero 0x0#12, -- 144
    ld   s7 s11 0x360#12, -- 145
    addi s4 zero 5#12, -- 146
    -- htLoop (global idx 147)
    beq s9 s4 0x94#13, -- 147 -> htDone (184)
    addi s6 zero 9#12, -- 148
    addi t0 zero 4#12, -- 149
    bltu s9 t0 0x8#13, -- 150 -> htHpOk (152)
    addi s6 zero 8#12, -- 151
    -- htHpOk (global idx 152)
    addi t0 zero 0x1#12, -- 152
    sll  t0 t0 s6, -- 153
    addi t0 t0 0xFFF#12, -- 154
    and  s5 s7 t0, -- 155
    srl  s7 s7 s6, -- 156
    slli t0 s7 16#6, -- 157
    slli t1 s9 8#6, -- 158
    or   s10 t0 t1, -- 159
    sd   s11 s5 0x368#12, -- 160
    mv   a0 s5, -- 161
    call 0x2C4#21, -- 162 -> procWotsGrind (339)
    beq a0 zero 0x60#13, -- 163 -> haltFail (187)
    mv   a0 s6, -- 164
    addi a1 zero 0x0#12, -- 165
    call 0x378#21, -- 166 -> procXmssTreeSign (388)
    sd   s11 a0 0x340#12, -- 167
    sd   s11 a1 0x348#12, -- 168
    mv   a0 s8, -- 169
    addi a1 s11 0x358#12, -- 170
    addi a2 zero 3#12, -- 171
    call 0x48#21, -- 172 -> procMemcpyBytes (190)
    addi s8 s8 3#12, -- 173
    mv   a0 s8, -- 174
    mv   a1 s11, -- 175
    slli a2 s6 4#6, -- 176
    addi a2 a2 320#12, -- 177
    call 0x30#21, -- 178 -> procMemcpyBytes (190)
    slli t0 s6 4#6, -- 179
    add  s8 s8 t0, -- 180
    addi s8 s8 320#12, -- 181
    addi s9 s9 0x1#12, -- 182
    j 0x1FFF70#21, -- 183 -> htLoop (147)
    -- htDone (global idx 184)
    addi t0 zero 0x1#12, -- 184
    addi a0 zero 0x0#12, -- 185
    ecall, -- 186
    -- haltFail (global idx 187)
    addi t0 zero 0x1#12, -- 187
    addi a0 zero 0x1#12, -- 188
    ecall ] -- 189

abbrev memcpyBytesBlock : List (BitVec 32) := procMemcpyBytes

abbrev memcpyWordsBlock : List (BitVec 32) := procMemcpyWords

def forsTreeCode : List (BitVec 32) :=
    -- procForsTree (global idx 206)
  [ bne a0 zero 0x164#13, -- 213 -> forsRec (295)
    mv   t5 a1, -- 207
    ori  t0 s10 0x8#12, -- 208
    sd   gp t0 0x0#12, -- 209
    slli t1 t5 16#6, -- 210
    or   t1 t1 s9, -- 211
    sd   gp t1 0x8#12, -- 212
    ld   t0 zero 0x20#12, -- 213
    sd gp t0 0x10#12, -- 214
    ld   t0 zero 0x28#12, -- 215
    sd gp t0 0x18#12, -- 216
    ld   t0 zero 0x30#12, -- 217
    sd gp t0 0x20#12, -- 218
    ld   t0 zero 0x38#12, -- 219
    sd gp t0 0x28#12, -- 220
    sd   gp zero 0x30#12, -- 221
    sd   gp zero 0x38#12, -- 222
    jal a5 0x4F8#21, -- 223 -> hash64 (541)
    sd gp a0 0x1A0#12, -- 224
    sd gp a1 0x1A8#12, -- 225
    ld   t0 gp 0x190#12, -- 226
    sd gp t0 0x1E0#12, -- 227
    ld   t0 gp 0x198#12, -- 228
    sd gp t0 0x1E8#12, -- 229
    ori  t0 s10 0x9#12, -- 230
    sd   gp t0 0x0#12, -- 231
    slli t1 t5 17#6, -- 232
    or   t1 t1 s9, -- 233
    sd   gp t1 0x8#12, -- 234
    sd gp a0 0x10#12, -- 235
    sd gp a1 0x18#12, -- 236
    sd   gp zero 0x20#12, -- 237
    sd   gp zero 0x28#12, -- 238
    sd   gp zero 0x30#12, -- 239
    sd   gp zero 0x38#12, -- 240
    jal a5 0x4B0#21, -- 241 -> hash64 (541)
    sd gp a0 0x1C0#12, -- 242
    sd gp a1 0x1C8#12, -- 243
    slli t1 t5 1#6, -- 244
    addi t1 t1 0x1#12, -- 245
    slli t1 t1 16#6, -- 246
    or   t1 t1 s9, -- 247
    sd   gp t1 0x8#12, -- 248
    ld   t0 gp 0x1E0#12, -- 249
    sd gp t0 0x10#12, -- 250
    ld   t0 gp 0x1E8#12, -- 251
    sd gp t0 0x18#12, -- 252
    jal a5 0x480#21, -- 253 -> hash64 (541)
    ld   t0 s11 0x368#12, -- 254
    srli t1 t0 1#6, -- 255
    bne t1 t5 0x50#13, -- 256 -> forsBaseHash (276)
    andi t2 t0 0x1#12, -- 257
    bne t2 zero 0x28#13, -- 258 -> forsBaseRight (268)
    ld   t0 gp 0x1A0#12, -- 259
    sd s11 t0 0x200#12, -- 260
    ld   t0 gp 0x1A8#12, -- 261
    sd s11 t0 0x208#12, -- 262
    ld   t0 gp 0x180#12, -- 263
    sd s11 t0 0x210#12, -- 264
    ld   t0 gp 0x188#12, -- 265
    sd s11 t0 0x218#12, -- 266
    j 0x24#21, -- 267 -> forsBaseHash (276)
    -- forsBaseRight (global idx 268)
    ld   t0 gp 0x1E0#12, -- 268
    sd s11 t0 0x200#12, -- 269
    ld   t0 gp 0x1E8#12, -- 270
    sd s11 t0 0x208#12, -- 271
    ld   t0 gp 0x1C0#12, -- 272
    sd s11 t0 0x210#12, -- 273
    ld   t0 gp 0x1C8#12, -- 274
    sd s11 t0 0x218#12, -- 275
    -- forsBaseHash (global idx 276)
    ori  t0 s10 0xA#12, -- 276
    sd   gp t0 0x0#12, -- 277
    slli t1 t5 32#6, -- 278
    lui  t2 0x10#20, -- 279
    or   t1 t1 t2, -- 280
    or   t1 t1 s9, -- 281
    sd   gp t1 0x8#12, -- 282
    ld   t0 gp 0x1C0#12, -- 283
    sd gp t0 0x10#12, -- 284
    ld   t0 gp 0x1C8#12, -- 285
    sd gp t0 0x18#12, -- 286
    ld   t0 gp 0x180#12, -- 287
    sd gp t0 0x20#12, -- 288
    ld   t0 gp 0x188#12, -- 289
    sd gp t0 0x28#12, -- 290
    sd   gp zero 0x30#12, -- 291
    sd   gp zero 0x38#12, -- 292
    jal a5 0x3E0#21, -- 293 -> hash64 (541)
    ret, -- 301
    -- forsRec (global idx 295)
    jal a5 0x3F8#21, -- 295 -> recPro (549)
    call 0x1FFE98#21, -- 296 -> procForsTree (206)
    jal a5 0x410#21, -- 297 -> recMid (557)
    call 0x1FFE90#21, -- 298 -> procForsTree (206)
    ld   t0 s11 0x368#12, -- 299
    addi t1 s0 0x1#12, -- 300
    srl  t2 t0 t1, -- 301
    srl  t3 s1 s0, -- 302
    bne t2 t3 0x34#13, -- 303 -> forsRecHash (316)
    slli t4 s0 4#6, -- 304
    add  t4 t4 s11, -- 305
    srl  t2 t0 s0, -- 306
    andi t2 t2 0x1#12, -- 307
    bne t2 zero 0x10#13, -- 308 -> forsRecPickLeft (312)
    sd   t4 a0 0x210#12, -- 309
    sd   t4 a1 0x218#12, -- 310
    j 0x14#21, -- 311 -> forsRecHash (316)
    -- forsRecPickLeft (global idx 312)
    ld   t0 sp 0x18#12, -- 312
    ld   t1 sp 0x20#12, -- 313
    sd   t4 t0 0x210#12, -- 314
    sd   t4 t1 0x218#12, -- 315
    -- forsRecHash (global idx 316)
    ori  t0 s10 0xA#12, -- 316
    sd   gp t0 0x0#12, -- 317
    srl  t1 s1 s0, -- 318
    slli t1 t1 32#6, -- 319
    addi t2 s0 0x1#12, -- 320
    slli t2 t2 16#6, -- 321
    or   t1 t1 t2, -- 322
    or   t1 t1 s9, -- 323
    sd   gp t1 0x8#12, -- 324
    ld   t0 sp 0x18#12, -- 325
    ld   t1 sp 0x20#12, -- 326
    sd   gp t0 0x10#12, -- 327
    sd   gp t1 0x18#12, -- 328
    sd   gp a0 0x20#12, -- 329
    sd   gp a1 0x28#12, -- 330
    sd   gp zero 0x30#12, -- 331
    sd   gp zero 0x38#12, -- 332
    jal a5 0x340#21, -- 333 -> hash64 (541)
    -- forsRecEpi (global idx 334)
    ld   ra sp 0x0#12, -- 334
    ld   s0 sp 0x8#12, -- 335
    ld   s1 sp 0x10#12, -- 336
    addi sp sp 48#12, -- 337
    -- forsRecRet (global idx 338)
    ret ] -- 338

def wotsGrindCode : List (BitVec 32) :=
    -- procWotsGrind (global idx 339)
  [ ori  t0 s10 0x7#12, -- 346
    sd   gp t0 0x0#12, -- 340
    sd   gp a0 0x8#12, -- 341
    ld   t0 s11 0x340#12, -- 342
    sd gp t0 0x10#12, -- 343
    ld   t0 s11 0x348#12, -- 344
    sd gp t0 0x18#12, -- 345
    sd   gp zero 0x28#12, -- 346
    sd   gp zero 0x30#12, -- 347
    sd   gp zero 0x38#12, -- 348
    addi t5 zero 0x0#12, -- 349
    lui  t6 0x6AD#20, -- 350
    addi t6 t6 0xFC0#12, -- 351
    -- grindLoop (global idx 352)
    beq t5 t6 0x88#13, -- 352 -> grindFail (386)
    sd   gp t5 0x20#12, -- 353
    jal a5 0x2EC#21, -- 354 -> hash64 (541)
    ld   t0 gp 0x180#12, -- 355
    ld   t1 gp 0x188#12, -- 356
    srli t2 t0 60#6, -- 357
    bne t2 zero 0x5C#13, -- 358 -> grindNext (381)
    srli t2 t1 60#6, -- 359
    bne t2 zero 0x54#13, -- 360 -> grindNext (381)
    addi t2 zero 0x0#12, -- 361
    addi t3 gp 0x400#12, -- 362
    addi t4 zero 10#12, -- 363
    -- grindUnpack0 (global idx 364)
    andi a0 t0 63#12, -- 364
    sb   t3 a0 0x0#12, -- 365
    add  t2 t2 a0, -- 366
    srli t0 t0 6#6, -- 367
    addi t3 t3 0x1#12, -- 368
    addi t4 t4 0xFFF#12, -- 369
    bne t4 zero 0x1FE8#13, -- 370 -> grindUnpack0 (364)
    addi t4 zero 10#12, -- 371
    -- grindUnpack1 (global idx 372)
    andi a0 t1 63#12, -- 372
    sb   t3 a0 0x0#12, -- 373
    add  t2 t2 a0, -- 374
    srli t1 t1 6#6, -- 375
    addi t3 t3 0x1#12, -- 376
    addi t4 t4 0xFFF#12, -- 377
    bne t4 zero 0x1FE8#13, -- 378 -> grindUnpack1 (372)
    addi t4 zero 660#12, -- 379
    beq t2 t4 0xC#13, -- 380 -> grindOk (383)
    -- grindNext (global idx 381)
    addi t5 t5 0x1#12, -- 381
    j 0x1FFF88#21, -- 382 -> grindLoop (352)
    -- grindOk (global idx 383)
    sd   s11 t5 0x358#12, -- 383
    addi a0 zero 0x1#12, -- 384
    ret, -- 392
    -- grindFail (global idx 386)
    addi a0 zero 0x0#12, -- 386
    ret ] -- 387

def xmssTreeSignCode : List (BitVec 32) :=
    -- procXmssTreeSign (global idx 388)
  [ bne a0 zero 0x8#13, -- 395 -> xmssRec (390)
    j 0x98#21, -- 389 -> procWotsLeafSign (427)
    -- xmssRec (global idx 390)
    jal a5 0x27C#21, -- 390 -> recPro (549)
    call 0x1FFFF4#21, -- 391 -> procXmssTreeSign (388)
    jal a5 0x294#21, -- 392 -> recMid (557)
    call 0x1FFFEC#21, -- 393 -> procXmssTreeSign (388)
    ld   t0 s11 0x368#12, -- 394
    srl  t1 t0 s0, -- 395
    srl  t2 s1 s0, -- 396
    bne t1 t2 0x38#13, -- 397 -> xmssRecHash (411)
    addi t3 s0 0xFFF#12, -- 398
    slli t4 t3 4#6, -- 399
    add  t4 t4 s11, -- 400
    srl  t1 t0 t3, -- 401
    andi t1 t1 0x1#12, -- 402
    bne t1 zero 0x10#13, -- 403 -> xmssPickLeft (407)
    sd   t4 a0 0x140#12, -- 404
    sd   t4 a1 0x148#12, -- 405
    j 0x14#21, -- 406 -> xmssRecHash (411)
    -- xmssPickLeft (global idx 407)
    ld   t0 sp 0x18#12, -- 407
    ld   t1 sp 0x20#12, -- 408
    sd   t4 t0 0x140#12, -- 409
    sd   t4 t1 0x148#12, -- 410
    -- xmssRecHash (global idx 411)
    ori  t0 s10 0x6#12, -- 411
    sd   gp t0 0x0#12, -- 412
    srl  t1 s1 s0, -- 413
    slli t1 t1 16#6, -- 414
    or   t1 t1 s0, -- 415
    sd   gp t1 0x8#12, -- 416
    ld   t0 sp 0x18#12, -- 417
    ld   t1 sp 0x20#12, -- 418
    sd   gp t0 0x10#12, -- 419
    sd   gp t1 0x18#12, -- 420
    sd   gp a0 0x20#12, -- 421
    sd   gp a1 0x28#12, -- 422
    sd   gp zero 0x30#12, -- 423
    sd   gp zero 0x38#12, -- 424
    jal a5 0x1D0#21, -- 425 -> hash64 (541)
    j 0x1FFE90#21 ] -- 426 -> forsRecEpi (334)

def wotsLeafSignCode : List (BitVec 32) :=
    -- procWotsLeafSign (global idx 427)
  [ addi sp sp 0xFE0#12, -- 434
    sd   sp ra 0x0#12, -- 428
    sd   sp s0 0x8#12, -- 429
    sd   sp s1 0x10#12, -- 430
    sd   sp s2 0x18#12, -- 431
    mv   s0 a1, -- 432
    ld   t0 s11 0x368#12, -- 433
    addi t1 zero 0x0#12, -- 434
    bne s0 t0 0x8#13, -- 435 -> leafHarvStore (437)
    addi t1 zero 0x1#12, -- 436
    -- leafHarvStore (global idx 437)
    sd   s11 t1 0x378#12, -- 437
    addi s1 zero 0x0#12, -- 438
    addi s2 zero 10#12, -- 439
    -- leafPairLoop (global idx 440)
    beq s1 s2 0xA8#13, -- 440 -> leafPairDone (482)
    ori  t0 s10 0x3#12, -- 441
    sd   gp t0 0x0#12, -- 442
    slli t1 s1 16#6, -- 443
    or   t1 t1 s0, -- 444
    sd   gp t1 0x8#12, -- 445
    ld   t0 zero 0x20#12, -- 446
    sd gp t0 0x10#12, -- 447
    ld   t0 zero 0x28#12, -- 448
    sd gp t0 0x18#12, -- 449
    ld   t0 zero 0x30#12, -- 450
    sd gp t0 0x20#12, -- 451
    ld   t0 zero 0x38#12, -- 452
    sd gp t0 0x28#12, -- 453
    sd   gp zero 0x30#12, -- 454
    sd   gp zero 0x38#12, -- 455
    jal a5 0x154#21, -- 456 -> hash64 (541)
    ld   t0 gp 0x190#12, -- 457
    sd gp t0 0x1E0#12, -- 458
    ld   t0 gp 0x198#12, -- 459
    sd gp t0 0x1E8#12, -- 460
    mv   a0 s0, -- 461
    slli a1 s1 1#6, -- 462
    ld   a2 gp 0x180#12, -- 463
    ld   a3 gp 0x188#12, -- 464
    call 0x98#21, -- 465 -> procWotsChainSign (503)
    slli t0 s1 5#6, -- 466
    add  t0 t0 gp, -- 467
    sd   t0 a0 0x280#12, -- 468
    sd   t0 a1 0x288#12, -- 469
    mv   a0 s0, -- 470
    slli a1 s1 1#6, -- 471
    addi a1 a1 0x1#12, -- 472
    ld   a2 gp 0x1E0#12, -- 473
    ld   a3 gp 0x1E8#12, -- 474
    call 0x70#21, -- 475 -> procWotsChainSign (503)
    slli t0 s1 5#6, -- 476
    add  t0 t0 gp, -- 477
    sd   t0 a0 0x290#12, -- 478
    sd   t0 a1 0x298#12, -- 479
    addi s1 s1 0x1#12, -- 480
    j 0x1FFF5C#21, -- 481 -> leafPairLoop (440)
    -- leafPairDone (global idx 482)
    ori  t0 s10 0x5#12, -- 482
    sd   gp t0 0x0#12, -- 483
    sd   gp s0 0x8#12, -- 484
    addi a0 gp 0x10#12, -- 485
    addi a1 gp 0x280#12, -- 486
    addi a2 zero 40#12, -- 487
    call 0x1FFB78#21, -- 488 -> procMemcpyWords (198)
    sd   gp zero 0x150#12, -- 489
    sd   gp zero 0x158#12, -- 490
    sd   gp zero 0x160#12, -- 491
    sd   gp zero 0x168#12, -- 492
    sd   gp zero 0x170#12, -- 493
    sd   gp zero 0x178#12, -- 494
    addi a1 zero 384#12, -- 495
    jal a5 0xB8#21, -- 496 -> hashN (542)
    ld   ra sp 0x0#12, -- 497
    ld   s0 sp 0x8#12, -- 498
    ld   s1 sp 0x10#12, -- 499
    ld   s2 sp 0x18#12, -- 500
    addi sp sp 32#12, -- 501
    ret ] -- 502

def wotsChainSignCode : List (BitVec 32) :=
    -- procWotsChainSign (global idx 503)
  [ ori  t0 s10 0x4#12, -- 510
    sd   gp t0 0x0#12, -- 504
    slli t1 a1 16#6, -- 505
    or   t1 t1 a0, -- 506
    sd   gp a2 0x10#12, -- 507
    sd   gp a3 0x18#12, -- 508
    sd   gp zero 0x20#12, -- 509
    sd   gp zero 0x28#12, -- 510
    sd   gp zero 0x30#12, -- 511
    sd   gp zero 0x38#12, -- 512
    slli a4 a1 4#6, -- 513
    add  a4 a4 s11, -- 514
    addi t6 zero 64#12, -- 515
    ld   t0 s11 0x378#12, -- 516
    beq t0 zero 0xC#13, -- 517 -> chainStart (520)
    add  t0 gp a1, -- 518
    lbu  t6 t0 0x400#12, -- 519
    -- chainStart (global idx 520)
    addi t2 zero 0x0#12, -- 520
    addi t3 zero 63#12, -- 521
    -- chainLoop (global idx 522)
    bne t2 t6 0x14#13, -- 522 -> chainSkipHarv (527)
    ld   t4 gp 0x10#12, -- 523
    ld   t5 gp 0x18#12, -- 524
    sd   a4 t4 0x0#12, -- 525
    sd   a4 t5 0x8#12, -- 526
    -- chainSkipHarv (global idx 527)
    beq t2 t3 0x2C#13, -- 527 -> chainDone (538)
    slli t4 t2 32#6, -- 528
    or   t4 t4 t1, -- 529
    sd   gp t4 0x8#12, -- 530
    jal a5 0x28#21, -- 531 -> hash64 (541)
    ld   t4 gp 0x180#12, -- 532
    ld   t5 gp 0x188#12, -- 533
    sd   gp t4 0x10#12, -- 534
    sd   gp t5 0x18#12, -- 535
    addi t2 t2 0x1#12, -- 536
    j 0x1FFFC4#21, -- 537 -> chainLoop (522)
    -- chainDone (global idx 538)
    ld   a0 gp 0x10#12, -- 538
    ld   a1 gp 0x18#12, -- 539
    ret ] -- 540

def hashCode : List (BitVec 32) :=
    -- hash64 (global idx 541)
  [ addi a1 zero 64#12, -- 548
    -- hashN (global idx 542)
    addi a0 gp 0x0#12, -- 542
    addi a2 gp 0x180#12, -- 543
    addi t0 zero 0x0#12, -- 544
    -- hashEcall (global idx 545)
    ecall, -- 552
    -- hashRet (global idx 546)
    ld   a0 gp 0x180#12, -- 546
    ld   a1 gp 0x188#12, -- 547
    jalr zero a5 0x0#12, -- 548
    -- recPro (global idx 549)
    addi sp sp 0xFD0#12, -- 549
    sd   sp ra 0x0#12, -- 550
    sd   sp s0 0x8#12, -- 551
    sd   sp s1 0x10#12, -- 552
    mv   s0 a0, -- 553
    mv   s1 a1, -- 554
    addi a0 s0 0xFFF#12, -- 555
    jalr zero a5 0x0#12, -- 556
    -- recMid (global idx 557)
    sd   sp a0 0x18#12, -- 557
    sd   sp a1 0x20#12, -- 558
    addi a0 s0 0xFFF#12, -- 559
    addi t0 zero 0x1#12, -- 560
    sll  t0 t0 a0, -- 561
    add  a1 s1 t0, -- 562
    jalr zero a5 0x0#12 ] -- 563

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

theorem signImage_byteSize : signImage.byteSize = 2256 := by
  simp [Image.byteSize, signImage, signCode_length, TOTAL_SIGN_INSNS]

theorem signImage_valid : signImage.Valid W2_SIZES W2_LAYOUT :=
  W2_image_valid signImage rfl (by dsimp only [signImage]; rw [signCode_length]; decide)

end ShrincsGolfCandidate.W2.Prog.Sign

#print axioms ShrincsGolfCandidate.W2.Prog.Sign.signImage_valid
