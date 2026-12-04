import ShrincsGolfCandidate.W3.Asm.Encode
import ShrincsGolfCandidate.W3.Asm.Layout
import ShrincsGolfCandidate.W3.Asm.MemUtil

/-!
# Wave 3 (`B2`, `S = 3,939 B`) Clean-Room RV64IM Sign Program (`signImage`)

Computes `W3.Spec.signTrace sk msg` query-for-query with 100% 8-byte-aligned signature writes
(zero byte-stores to signature!), word-aligned `H_msg` unpacking, `k = 9` pointer insertion sort,
branchless 21-insn `bit_length` closed-form Octopus size check, unified `hasTarget` height-17
CPORS tree (`c = 2`, `B = 0`, `4.3 KiB` `OCT_LVL` scratch), and 5-layer WOTS+C/XMSS hypertree
(`St = 670`, `T_WOTS = 7,500,000`, `T_CPORS = 55,000,000`).
-/

namespace ShrincsGolfCandidate.W3.Prog.Sign
open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.W3.Asm

def PC_BASE : Word := 0x1000#64
def pcAt (idx : Nat) : Word := PC_BASE + BitVec.ofNat 64 (4 * idx)

def IDX_entry : Nat := 0
def IDX_cporsLoop : Nat := 72
def IDX_cpUnpackWord : Nat := 87
def IDX_sortOuter : Nat := 106
def IDX_sortInner : Nat := 109
def IDX_sortPlace : Nat := 115
def IDX_sortDone : Nat := 118
def IDX_octCheckLoop : Nat := 121
def IDX_octCheckDone : Nat := 153
def IDX_cpNext : Nat := 155
def IDX_cporsOk : Nat := 157
def IDX_octCntZero : Nat := 177
def IDX_octEmitLvl : Nat := 190
def IDX_octPadStart : Nat := 203
def IDX_octPadLoop : Nat := 204
def IDX_octPadDone : Nat := 209
def IDX_htLoop : Nat := 213
def IDX_htHpOk : Nat := 218
def IDX_htDone : Nat := 252
def IDX_haltFail : Nat := 273
def IDX_procMemcpyWords : Nat := 276
def IDX_mcwLoop : Nat := 277
def IDX_mcwRet : Nat := 283
def IDX_procCporsTree : Nat := 284
def IDX_cpBasePickLeft : Nat := 335
def IDX_cpBaseHash : Nat := 339
def IDX_cpTreeRec : Nat := 366
def IDX_cpRecPickLeft : Nat := 398
def IDX_cpRecHash : Nat := 402
def IDX_procCporsChain2 : Nat := 432
def IDX_cp2Step0 : Nat := 460
def IDX_cp2Step1 : Nat := 474
def IDX_procWotsGrind : Nat := 487
def IDX_grindLoop : Nat := 500
def IDX_grindUnpack0 : Nat := 516
def IDX_grindUnpack1 : Nat := 524
def IDX_grindNext : Nat := 533
def IDX_grindOk : Nat := 535
def IDX_grindFail : Nat := 538
def IDX_procXmssTreeSign : Nat := 540
def IDX_xmssRec : Nat := 542
def IDX_xmssPickLeft : Nat := 570
def IDX_xmssRecHash : Nat := 574
def IDX_procWotsLeafSign : Nat := 600
def IDX_leafHarvStore : Nat := 610
def IDX_leafPairLoop : Nat := 613
def IDX_leafPairDone : Nat := 659
def IDX_procWotsChainSign : Nat := 685
def IDX_chainStart : Nat := 702
def IDX_chainLoop : Nat := 704
def IDX_chainSkipHarv : Nat := 709
def IDX_chainDone : Nat := 724

def LEN_mainCode : Nat := 276
def LEN_memcpyWordsBlock : Nat := 8
def LEN_cporsTreeCode : Nat := 203
def LEN_wotsGrindCode : Nat := 53
def LEN_xmssTreeSignCode : Nat := 60
def LEN_wotsLeafSignCode : Nat := 85
def LEN_wotsChainSignCode : Nat := 42
def TOTAL_SIGN_INSNS : Nat := 727

def mainCode : List (BitVec 32) :=
    -- entry (global idx 0)
  [ lui  gp 2#20, -- 0
    lui  s11 3#20, -- 1
    addi t0 zero 1#12, -- 2
    sd   gp t0 0#12, -- 3
    ld   t0 zero 0x20#12, -- 4
    sd   gp t0 8#12, -- 5
    ld   t0 zero 0x28#12, -- 6
    sd   gp t0 0x10#12, -- 7
    ld   t0 zero 0x30#12, -- 8
    sd   gp t0 0x18#12, -- 9
    ld   t0 zero 0x38#12, -- 10
    sd   gp t0 0x20#12, -- 11
    ld   t0 zero 0#12, -- 12
    sd   gp t0 0x28#12, -- 13
    ld   t0 zero 8#12, -- 14
    sd   gp t0 0x30#12, -- 15
    ld   t0 zero 0x10#12, -- 16
    sd   gp t0 0x38#12, -- 17
    ld   t0 zero 0x18#12, -- 18
    sd   gp t0 0x40#12, -- 19
    sd   gp zero 0x48#12, -- 20
    sd   gp zero 0x50#12, -- 21
    sd   gp zero 0x58#12, -- 22
    sd   gp zero 0x60#12, -- 23
    sd   gp zero 0x68#12, -- 24
    sd   gp zero 0x70#12, -- 25
    sd   gp zero 0x78#12, -- 26
    addi a0 gp 0#12, -- 27
    addi a1 zero 0x80#12, -- 28
    addi a2 gp 0x180#12, -- 29
    addi t0 zero 0#12, -- 30
    ecall, -- 31
    ld   t0 gp 0x180#12, -- 32
    sd   zero t0 0x80#12, -- 33
    sd   s11 t0 0x300#12, -- 34
    ld   t0 gp 0x188#12, -- 35
    sd   zero t0 0x88#12, -- 36
    sd   s11 t0 0x308#12, -- 37
    ld   t0 gp 0x190#12, -- 38
    andi t0 t0 15#12, -- 39
    sd   s11 t0 0x310#12, -- 40
    addi t1 zero 2#12, -- 41
    sd   gp t1 0#12, -- 42
    ld   t1 s11 0x300#12, -- 43
    sd   gp t1 8#12, -- 44
    ld   t1 s11 0x308#12, -- 45
    sd   gp t1 0x10#12, -- 46
    ld   t1 zero 0#12, -- 47
    slli s2 t1 32#6, -- 48
    or   s2 s2 t0, -- 49
    srli t1 t1 32#6, -- 50
    ld   t2 zero 8#12, -- 51
    slli t3 t2 32#6, -- 52
    or   t1 t1 t3, -- 53
    sd   gp t1 0x20#12, -- 54
    srli t2 t2 32#6, -- 55
    ld   t1 zero 0x10#12, -- 56
    slli t3 t1 32#6, -- 57
    or   t2 t2 t3, -- 58
    sd   gp t2 0x28#12, -- 59
    srli t1 t1 32#6, -- 60
    ld   t2 zero 0x18#12, -- 61
    slli t3 t2 32#6, -- 62
    or   t1 t1 t3, -- 63
    sd   gp t1 0x30#12, -- 64
    srli t2 t2 32#6, -- 65
    sd   gp t2 0x38#12, -- 66
    addi s0 zero 0#12, -- 67
    lui  s1 0x3474#20, -- 68
    addi s1 s1 0xBC0#12, -- 69
    lui  s3 9#20, -- 70
    addi s3 s3 0x27C#12, -- 71
    -- cporsLoop (global idx 72)
    beq  s0 s1 0x324#13, -- 72 -> haltFail (273)
    slli t0 s0 4#6, -- 73
    or   t0 t0 s2, -- 74
    sd   gp t0 0x18#12, -- 75
    addi a0 gp 0#12, -- 76
    addi a1 zero 0x40#12, -- 77
    addi a2 gp 0x180#12, -- 78
    addi t0 zero 0#12, -- 79
    ecall, -- 80
    ld   t0 gp 0x180#12, -- 81
    srli t0 t0 48#6, -- 82
    bgeu t0 s3 0x120#13, -- 83 -> cpNext (155)
    addi a3 gp 0x188#12, -- 84
    addi a4 s11 0x380#12, -- 85
    addi a5 zero 3#12, -- 86
    -- cpUnpackWord (global idx 87)
    ld   t0 a3 0#12, -- 87
    slli t1 t0 46#6, -- 88
    srli t1 t1 46#6, -- 89
    sd   a4 t1 0#12, -- 90
    srli t0 t0 18#6, -- 91
    slli t1 t0 46#6, -- 92
    srli t1 t1 46#6, -- 93
    sd   a4 t1 8#12, -- 94
    srli t0 t0 18#6, -- 95
    slli t1 t0 46#6, -- 96
    srli t1 t1 46#6, -- 97
    sd   a4 t1 0x10#12, -- 98
    addi a3 a3 8#12, -- 99
    addi a4 a4 0x18#12, -- 100
    addi a5 a5 0xFFF#12, -- 101
    bne  a5 zero 0x1FC4#13, -- 102 -> cpUnpackWord (87)
    addi a3 s11 0x380#12, -- 103
    addi t0 a3 8#12, -- 104
    addi t6 a3 0x48#12, -- 105
    -- sortOuter (global idx 106)
    beq  t0 t6 0x30#13, -- 106 -> sortDone (118)
    ld   t2 t0 0#12, -- 107
    addi t3 t0 0xFF8#12, -- 108
    -- sortInner (global idx 109)
    bltu t3 a3 0x18#13, -- 109 -> sortPlace (115)
    ld   t5 t3 0#12, -- 110
    bgeu t2 t5 0x10#13, -- 111 -> sortPlace (115)
    sd   t3 t5 8#12, -- 112
    addi t3 t3 0xFF8#12, -- 113
    j    0x1FFFEC#21, -- 114 -> sortInner (109)
    -- sortPlace (global idx 115)
    sd   t3 t2 8#12, -- 115
    addi t0 t0 8#12, -- 116
    j    0x1FFFD4#21, -- 117 -> sortOuter (106)
    -- sortDone (global idx 118)
    addi a3 s11 0x380#12, -- 118
    addi a4 zero 8#12, -- 119
    addi a5 zero 0#12, -- 120
    -- octCheckLoop (global idx 121)
    beq  a4 zero 0x80#13, -- 121 -> octCheckDone (153)
    ld   t0 a3 0#12, -- 122
    ld   t1 a3 8#12, -- 123
    srli t0 t0 1#6, -- 124
    srli t1 t1 1#6, -- 125
    beq  t0 t1 0x74#13, -- 126 -> cpNext (155)
    xor  a0 t0 t1, -- 127
    srli t3 a0 16#6, -- 128
    slli t3 t3 4#6, -- 129
    srl  a0 a0 t3, -- 130
    addi t2 t3 1#12, -- 131
    srli t3 a0 8#6, -- 132
    sltu t3 zero t3, -- 133
    slli t3 t3 3#6, -- 134
    srl  a0 a0 t3, -- 135
    add  t2 t2 t3, -- 136
    srli t3 a0 4#6, -- 137
    sltu t3 zero t3, -- 138
    slli t3 t3 2#6, -- 139
    srl  a0 a0 t3, -- 140
    add  t2 t2 t3, -- 141
    srli t3 a0 2#6, -- 142
    sltu t3 zero t3, -- 143
    slli t3 t3 1#6, -- 144
    srl  a0 a0 t3, -- 145
    add  t2 t2 t3, -- 146
    srli t3 a0 1#6, -- 147
    add  t2 t2 t3, -- 148
    add  a5 a5 t2, -- 149
    addi a3 a3 8#12, -- 150
    addi a4 a4 0xFFF#12, -- 151
    j    0x1FFF84#21, -- 152 -> octCheckLoop (121)
    -- octCheckDone (global idx 153)
    addi t0 zero 0x5C#12, -- 153
    bltu a5 t0 12#13, -- 154 -> cporsOk (157)
    -- cpNext (global idx 155)
    addi s0 s0 1#12, -- 155
    j    0x1FFEB0#21, -- 156 -> cporsLoop (72)
    -- cporsOk (global idx 157)
    slli t0 s0 4#6, -- 157
    ld   t1 s11 0x310#12, -- 158
    or   t0 t0 t1, -- 159
    sd   s11 t0 0x318#12, -- 160
    ld   t0 gp 0x180#12, -- 161
    sd   s11 t0 0x320#12, -- 162
    ld   t0 gp 0x188#12, -- 163
    sd   s11 t0 0x328#12, -- 164
    ld   t0 gp 0x190#12, -- 165
    sd   s11 t0 0x330#12, -- 166
    ld   t0 gp 0x198#12, -- 167
    sd   s11 t0 0x338#12, -- 168
    ld   t0 s11 0x320#12, -- 169
    slli t1 t0 21#6, -- 170
    srli t1 t1 21#6, -- 171
    sd   s11 t1 0x360#12, -- 172
    slli s10 t1 16#6, -- 173
    sd   s11 zero 0x370#12, -- 174
    addi t0 s11 0x500#12, -- 175
    addi t1 zero 0x11#12, -- 176
    -- octCntZero (global idx 177)
    sd   t0 zero 0#12, -- 177
    addi t0 t0 8#12, -- 178
    addi t1 t1 0xFFF#12, -- 179
    bne  t1 zero 0x1FF4#13, -- 180 -> octCntZero (177)
    addi a0 zero 0x10#12, -- 181
    addi a1 zero 0#12, -- 182
    call 0x194#21, -- 183 -> procCporsTree (284)
    sd   s11 a0 0x340#12, -- 184
    sd   s11 a1 0x348#12, -- 185
    addi s0 zero 0#12, -- 186
    addi s1 zero 0x11#12, -- 187
    addi s2 zero 0x120#12, -- 188
    lui  s3 4#20, -- 189
    -- octEmitLvl (global idx 190)
    beq  s0 s1 0x34#13, -- 190 -> octPadStart (203)
    slli t0 s0 3#6, -- 191
    add  t0 t0 s11, -- 192
    ld   t1 t0 0x500#12, -- 193
    slli a1 s0 8#6, -- 194
    add  a1 a1 s3, -- 195
    mv   a0 s2, -- 196
    slli a2 t1 1#6, -- 197
    call 0x138#21, -- 198 -> procMemcpyWords (276)
    slli t1 t1 4#6, -- 199
    add  s2 s2 t1, -- 200
    addi s0 s0 1#12, -- 201
    j    0x1FFFD0#21, -- 202 -> octEmitLvl (190)
    -- octPadStart (global idx 203)
    addi t0 zero 0x6E0#12, -- 203
    -- octPadLoop (global idx 204)
    beq  s2 t0 0x14#13, -- 204 -> octPadDone (209)
    sd   s2 zero 0#12, -- 205
    sd   s2 zero 8#12, -- 206
    addi s2 s2 0x10#12, -- 207
    j    0x1FFFF0#21, -- 208 -> octPadLoop (204)
    -- octPadDone (global idx 209)
    addi s9 zero 0#12, -- 209
    ld   s7 s11 0x360#12, -- 210
    addi s8 zero 0x6E0#12, -- 211
    addi s4 zero 5#12, -- 212
    -- htLoop (global idx 213)
    beq  s9 s4 0x9C#13, -- 213 -> htDone (252)
    addi s6 zero 9#12, -- 214
    addi t0 zero 3#12, -- 215
    bltu s9 t0 8#13, -- 216 -> htHpOk (218)
    addi s6 zero 8#12, -- 217
    -- htHpOk (global idx 218)
    addi t0 zero 1#12, -- 218
    sll  t0 t0 s6, -- 219
    addi t0 t0 0xFFF#12, -- 220
    and  s5 s7 t0, -- 221
    srl  s7 s7 s6, -- 222
    slli t0 s7 16#6, -- 223
    slli t1 s9 8#6, -- 224
    or   s10 t0 t1, -- 225
    sd   s11 s5 0x368#12, -- 226
    mv   a0 s5, -- 227
    call 0x40C#21, -- 228 -> procWotsGrind (487)
    beq  a0 zero 0xB0#13, -- 229 -> haltFail (273)
    ld   t0 s11 0x358#12, -- 230
    slli t1 s9 3#6, -- 231
    add  t1 t1 s11, -- 232
    sd   t1 t0 0x480#12, -- 233
    mv   a0 s6, -- 234
    addi a1 zero 0#12, -- 235
    call 0x4C0#21, -- 236 -> procXmssTreeSign (540)
    sd   s11 a0 0x340#12, -- 237
    sd   s11 a1 0x348#12, -- 238
    mv   a0 s8, -- 239
    mv   a1 s11, -- 240
    addi a2 zero 0x28#12, -- 241
    call 0x88#21, -- 242 -> procMemcpyWords (276)
    addi s8 s8 0x140#12, -- 243
    mv   a0 s8, -- 244
    addi a1 s11 0x140#12, -- 245
    slli a2 s6 1#6, -- 246
    call 0x74#21, -- 247 -> procMemcpyWords (276)
    slli t0 s6 4#6, -- 248
    add  s8 s8 t0, -- 249
    addi s9 s9 1#12, -- 250
    j    0x1FFF68#21, -- 251 -> htLoop (213)
    -- htDone (global idx 252)
    ld   t0 s11 0x318#12, -- 252
    ld   t1 s11 0x480#12, -- 253
    ld   t2 s11 0x488#12, -- 254
    ld   t3 s11 0x490#12, -- 255
    ld   t4 s11 0x498#12, -- 256
    ld   t5 s11 0x4A0#12, -- 257
    slli t1 t1 32#6, -- 258
    or   t0 t0 t1, -- 259
    slli t6 t2 56#6, -- 260
    or   t0 t0 t6, -- 261
    srli t2 t2 8#6, -- 262
    slli t3 t3 16#6, -- 263
    or   t2 t2 t3, -- 264
    slli t4 t4 40#6, -- 265
    or   t2 t2 t4, -- 266
    sd   s8 t0 0#12, -- 267
    sd   s8 t2 8#12, -- 268
    sd   s8 t5 0x10#12, -- 269
    addi t0 zero 1#12, -- 270
    addi a0 zero 0#12, -- 271
    ecall, -- 272
    -- haltFail (global idx 273)
    addi t0 zero 1#12, -- 273
    addi a0 zero 1#12, -- 274
    ecall ] -- 275

abbrev memcpyWordsBlock : List (BitVec 32) := procMemcpyWords

def cporsTreeCode : List (BitVec 32) :=
    -- procCporsTree (global idx 284)
  [ bne  a0 zero 0x148#13, -- 284 -> cpTreeRec (366)
    addi sp sp 0xFD0#12, -- 285
    sd   sp ra 0#12, -- 286
    sd   sp s0 8#12, -- 287
    sd   sp s1 0x10#12, -- 288
    mv   s0 a1, -- 289
    ori  t0 s10 8#12, -- 290
    sd   gp t0 0#12, -- 291
    sd   gp s0 8#12, -- 292
    ld   t0 zero 0x20#12, -- 293
    sd   gp t0 0x10#12, -- 294
    ld   t0 zero 0x28#12, -- 295
    sd   gp t0 0x18#12, -- 296
    ld   t0 zero 0x30#12, -- 297
    sd   gp t0 0x20#12, -- 298
    ld   t0 zero 0x38#12, -- 299
    sd   gp t0 0x28#12, -- 300
    sd   gp zero 0x30#12, -- 301
    sd   gp zero 0x38#12, -- 302
    addi a0 gp 0#12, -- 303
    addi a1 zero 0x40#12, -- 304
    addi a2 gp 0x180#12, -- 305
    addi t0 zero 0#12, -- 306
    ecall, -- 307
    ld   t0 gp 0x190#12, -- 308
    sd   gp t0 0x1E0#12, -- 309
    ld   t0 gp 0x198#12, -- 310
    sd   gp t0 0x1E8#12, -- 311
    slli a0 s0 1#6, -- 312
    ld   a2 gp 0x180#12, -- 313
    ld   a3 gp 0x188#12, -- 314
    call 0x1D4#21, -- 315 -> procCporsChain2 (432)
    sd   sp a0 0x18#12, -- 316
    sd   sp a1 0x20#12, -- 317
    mv   s1 a2, -- 318
    slli a0 s0 1#6, -- 319
    addi a0 a0 1#12, -- 320
    ld   a2 gp 0x1E0#12, -- 321
    ld   a3 gp 0x1E8#12, -- 322
    call 0x1B4#21, -- 323 -> procCporsChain2 (432)
    beq  s1 a2 0x3C#13, -- 324 -> cpBaseHash (339)
    ld   t0 s11 0x500#12, -- 325
    addi t1 t0 1#12, -- 326
    sd   s11 t1 0x500#12, -- 327
    slli t0 t0 4#6, -- 328
    lui  t1 4#20, -- 329
    add  t0 t0 t1, -- 330
    beq  s1 zero 0x10#13, -- 331 -> cpBasePickLeft (335)
    sd   t0 a0 0#12, -- 332
    sd   t0 a1 8#12, -- 333
    j    0x14#21, -- 334 -> cpBaseHash (339)
    -- cpBasePickLeft (global idx 335)
    ld   t2 sp 0x18#12, -- 335
    ld   t3 sp 0x20#12, -- 336
    sd   t0 t2 0#12, -- 337
    sd   t0 t3 8#12, -- 338
    -- cpBaseHash (global idx 339)
    or   s1 s1 a2, -- 339
    ori  t0 s10 10#12, -- 340
    sd   gp t0 0#12, -- 341
    slli t1 s0 16#6, -- 342
    ori  t1 t1 1#12, -- 343
    sd   gp t1 8#12, -- 344
    ld   t0 sp 0x18#12, -- 345
    ld   t1 sp 0x20#12, -- 346
    sd   gp t0 0x10#12, -- 347
    sd   gp t1 0x18#12, -- 348
    sd   gp a0 0x20#12, -- 349
    sd   gp a1 0x28#12, -- 350
    sd   gp zero 0x30#12, -- 351
    sd   gp zero 0x38#12, -- 352
    addi a0 gp 0#12, -- 353
    addi a1 zero 0x40#12, -- 354
    addi a2 gp 0x180#12, -- 355
    addi t0 zero 0#12, -- 356
    ecall, -- 357
    ld   a0 gp 0x180#12, -- 358
    ld   a1 gp 0x188#12, -- 359
    mv   a2 s1, -- 360
    ld   ra sp 0#12, -- 361
    ld   s0 sp 8#12, -- 362
    ld   s1 sp 0x10#12, -- 363
    addi sp sp 0x30#12, -- 364
    ret, -- 365
    -- cpTreeRec (global idx 366)
    addi sp sp 0xFC0#12, -- 366
    sd   sp ra 0#12, -- 367
    sd   sp s0 8#12, -- 368
    sd   sp s1 0x10#12, -- 369
    sd   sp s2 0x18#12, -- 370
    mv   s0 a0, -- 371
    mv   s1 a1, -- 372
    addi a0 s0 0xFFF#12, -- 373
    call 0x1FFE98#21, -- 374 -> procCporsTree (284)
    sd   sp a0 0x20#12, -- 375
    sd   sp a1 0x28#12, -- 376
    mv   s2 a2, -- 377
    addi a0 s0 0xFFF#12, -- 378
    addi t0 zero 1#12, -- 379
    sll  t0 t0 a0, -- 380
    add  a1 s1 t0, -- 381
    call 0x1FFE78#21, -- 382 -> procCporsTree (284)
    beq  s2 a2 0x4C#13, -- 383 -> cpRecHash (402)
    slli t2 s0 3#6, -- 384
    add  t2 t2 s11, -- 385
    ld   t0 t2 0x500#12, -- 386
    addi t1 t0 1#12, -- 387
    sd   t2 t1 0x500#12, -- 388
    slli t0 t0 4#6, -- 389
    slli t1 s0 8#6, -- 390
    add  t0 t0 t1, -- 391
    lui  t1 4#20, -- 392
    add  t0 t0 t1, -- 393
    beq  s2 zero 0x10#13, -- 394 -> cpRecPickLeft (398)
    sd   t0 a0 0#12, -- 395
    sd   t0 a1 8#12, -- 396
    j    0x14#21, -- 397 -> cpRecHash (402)
    -- cpRecPickLeft (global idx 398)
    ld   t2 sp 0x20#12, -- 398
    ld   t3 sp 0x28#12, -- 399
    sd   t0 t2 0#12, -- 400
    sd   t0 t3 8#12, -- 401
    -- cpRecHash (global idx 402)
    or   s2 s2 a2, -- 402
    ori  t0 s10 10#12, -- 403
    sd   gp t0 0#12, -- 404
    srl  t1 s1 s0, -- 405
    slli t1 t1 16#6, -- 406
    addi t2 s0 1#12, -- 407
    or   t1 t1 t2, -- 408
    sd   gp t1 8#12, -- 409
    ld   t0 sp 0x20#12, -- 410
    ld   t1 sp 0x28#12, -- 411
    sd   gp t0 0x10#12, -- 412
    sd   gp t1 0x18#12, -- 413
    sd   gp a0 0x20#12, -- 414
    sd   gp a1 0x28#12, -- 415
    sd   gp zero 0x30#12, -- 416
    sd   gp zero 0x38#12, -- 417
    addi a0 gp 0#12, -- 418
    addi a1 zero 0x40#12, -- 419
    addi a2 gp 0x180#12, -- 420
    addi t0 zero 0#12, -- 421
    ecall, -- 422
    ld   a0 gp 0x180#12, -- 423
    ld   a1 gp 0x188#12, -- 424
    mv   a2 s2, -- 425
    ld   ra sp 0#12, -- 426
    ld   s0 sp 8#12, -- 427
    ld   s1 sp 0x10#12, -- 428
    ld   s2 sp 0x18#12, -- 429
    addi sp sp 0x40#12, -- 430
    ret, -- 431
    -- procCporsChain2 (global idx 432)
    ori  t0 s10 9#12, -- 432
    sd   gp t0 0#12, -- 433
    sd   gp a2 0x10#12, -- 434
    sd   gp a3 0x18#12, -- 435
    sd   gp zero 0x20#12, -- 436
    sd   gp zero 0x28#12, -- 437
    sd   gp zero 0x30#12, -- 438
    sd   gp zero 0x38#12, -- 439
    mv   a4 a0, -- 440
    addi a5 zero 0#12, -- 441
    addi t6 zero 2#12, -- 442
    ld   t0 s11 0x370#12, -- 443
    addi t1 zero 9#12, -- 444
    beq  t0 t1 0x3C#13, -- 445 -> cp2Step0 (460)
    slli t1 t0 3#6, -- 446
    add  t1 t1 s11, -- 447
    ld   t2 t1 0x380#12, -- 448
    srli t3 t2 1#6, -- 449
    bne  t3 a4 0x28#13, -- 450 -> cp2Step0 (460)
    addi a5 zero 1#12, -- 451
    andi t6 t2 1#12, -- 452
    slli a6 t0 4#6, -- 453
    addi a6 a6 0x90#12, -- 454
    addi t0 t0 1#12, -- 455
    sd   s11 t0 0x370#12, -- 456
    bne  t6 zero 12#13, -- 457 -> cp2Step0 (460)
    sd   a6 a2 0#12, -- 458
    sd   a6 a3 8#12, -- 459
    -- cp2Step0 (global idx 460)
    sd   gp a4 8#12, -- 460
    addi a0 gp 0#12, -- 461
    addi a1 zero 0x40#12, -- 462
    addi a2 gp 0x180#12, -- 463
    addi t0 zero 0#12, -- 464
    ecall, -- 465
    ld   t4 gp 0x180#12, -- 466
    ld   t5 gp 0x188#12, -- 467
    sd   gp t4 0x10#12, -- 468
    sd   gp t5 0x18#12, -- 469
    addi t0 zero 1#12, -- 470
    bne  t6 t0 12#13, -- 471 -> cp2Step1 (474)
    sd   a6 t4 0#12, -- 472
    sd   a6 t5 8#12, -- 473
    -- cp2Step1 (global idx 474)
    addi t0 zero 1#12, -- 474
    slli t0 t0 32#6, -- 475
    or   t0 t0 a4, -- 476
    sd   gp t0 8#12, -- 477
    addi a0 gp 0#12, -- 478
    addi a1 zero 0x40#12, -- 479
    addi a2 gp 0x180#12, -- 480
    addi t0 zero 0#12, -- 481
    ecall, -- 482
    ld   a0 gp 0x180#12, -- 483
    ld   a1 gp 0x188#12, -- 484
    mv   a2 a5, -- 485
    ret ] -- 486

def wotsGrindCode : List (BitVec 32) :=
    -- procWotsGrind (global idx 487)
  [ ori  t0 s10 7#12, -- 487
    sd   gp t0 0#12, -- 488
    sd   gp a0 8#12, -- 489
    ld   t0 s11 0x340#12, -- 490
    sd   gp t0 0x10#12, -- 491
    ld   t0 s11 0x348#12, -- 492
    sd   gp t0 0x18#12, -- 493
    sd   gp zero 0x28#12, -- 494
    sd   gp zero 0x30#12, -- 495
    sd   gp zero 0x38#12, -- 496
    addi t5 zero 0#12, -- 497
    lui  t6 0x727#20, -- 498
    addi t6 t6 0xE0#12, -- 499
    -- grindLoop (global idx 500)
    beq  t5 t6 0x98#13, -- 500 -> grindFail (538)
    sd   gp t5 0x20#12, -- 501
    addi a0 gp 0#12, -- 502
    addi a1 zero 0x40#12, -- 503
    addi a2 gp 0x180#12, -- 504
    addi t0 zero 0#12, -- 505
    ecall, -- 506
    ld   t0 gp 0x180#12, -- 507
    ld   t1 gp 0x188#12, -- 508
    srli t2 t0 60#6, -- 509
    bne  t2 zero 0x5C#13, -- 510 -> grindNext (533)
    srli t2 t1 60#6, -- 511
    bne  t2 zero 0x54#13, -- 512 -> grindNext (533)
    addi t2 zero 0#12, -- 513
    addi t3 gp 0x400#12, -- 514
    addi t4 zero 10#12, -- 515
    -- grindUnpack0 (global idx 516)
    andi a0 t0 0x3F#12, -- 516
    sb   t3 a0 0#12, -- 517
    add  t2 t2 a0, -- 518
    srli t0 t0 6#6, -- 519
    addi t3 t3 1#12, -- 520
    addi t4 t4 0xFFF#12, -- 521
    bne  t4 zero 0x1FE8#13, -- 522 -> grindUnpack0 (516)
    addi t4 zero 10#12, -- 523
    -- grindUnpack1 (global idx 524)
    andi a0 t1 0x3F#12, -- 524
    sb   t3 a0 0#12, -- 525
    add  t2 t2 a0, -- 526
    srli t1 t1 6#6, -- 527
    addi t3 t3 1#12, -- 528
    addi t4 t4 0xFFF#12, -- 529
    bne  t4 zero 0x1FE8#13, -- 530 -> grindUnpack1 (524)
    addi t4 zero 0x29E#12, -- 531
    beq  t2 t4 12#13, -- 532 -> grindOk (535)
    -- grindNext (global idx 533)
    addi t5 t5 1#12, -- 533
    j    0x1FFF78#21, -- 534 -> grindLoop (500)
    -- grindOk (global idx 535)
    sd   s11 t5 0x358#12, -- 535
    addi a0 zero 1#12, -- 536
    ret, -- 537
    -- grindFail (global idx 538)
    addi a0 zero 0#12, -- 538
    ret ] -- 539

def xmssTreeSignCode : List (BitVec 32) :=
    -- procXmssTreeSign (global idx 540)
  [ bne  a0 zero 8#13, -- 540 -> xmssRec (542)
    j    0xEC#21, -- 541 -> procWotsLeafSign (600)
    -- xmssRec (global idx 542)
    addi sp sp 0xFD0#12, -- 542
    sd   sp ra 0#12, -- 543
    sd   sp s0 8#12, -- 544
    sd   sp s1 0x10#12, -- 545
    mv   s0 a0, -- 546
    mv   s1 a1, -- 547
    addi a0 s0 0xFFF#12, -- 548
    call 0x1FFFDC#21, -- 549 -> procXmssTreeSign (540)
    sd   sp a0 0x18#12, -- 550
    sd   sp a1 0x20#12, -- 551
    addi a0 s0 0xFFF#12, -- 552
    addi t0 zero 1#12, -- 553
    sll  t0 t0 a0, -- 554
    add  a1 s1 t0, -- 555
    call 0x1FFFC0#21, -- 556 -> procXmssTreeSign (540)
    ld   t0 s11 0x368#12, -- 557
    srl  t1 t0 s0, -- 558
    srl  t2 s1 s0, -- 559
    bne  t1 t2 0x38#13, -- 560 -> xmssRecHash (574)
    addi t3 s0 0xFFF#12, -- 561
    slli t4 t3 4#6, -- 562
    add  t4 t4 s11, -- 563
    srl  t1 t0 t3, -- 564
    andi t1 t1 1#12, -- 565
    bne  t1 zero 0x10#13, -- 566 -> xmssPickLeft (570)
    sd   t4 a0 0x140#12, -- 567
    sd   t4 a1 0x148#12, -- 568
    j    0x14#21, -- 569 -> xmssRecHash (574)
    -- xmssPickLeft (global idx 570)
    ld   t0 sp 0x18#12, -- 570
    ld   t1 sp 0x20#12, -- 571
    sd   t4 t0 0x140#12, -- 572
    sd   t4 t1 0x148#12, -- 573
    -- xmssRecHash (global idx 574)
    ori  t0 s10 6#12, -- 574
    sd   gp t0 0#12, -- 575
    srl  t1 s1 s0, -- 576
    slli t1 t1 16#6, -- 577
    or   t1 t1 s0, -- 578
    sd   gp t1 8#12, -- 579
    ld   t0 sp 0x18#12, -- 580
    ld   t1 sp 0x20#12, -- 581
    sd   gp t0 0x10#12, -- 582
    sd   gp t1 0x18#12, -- 583
    sd   gp a0 0x20#12, -- 584
    sd   gp a1 0x28#12, -- 585
    sd   gp zero 0x30#12, -- 586
    sd   gp zero 0x38#12, -- 587
    addi a0 gp 0#12, -- 588
    addi a1 zero 0x40#12, -- 589
    addi a2 gp 0x180#12, -- 590
    addi t0 zero 0#12, -- 591
    ecall, -- 592
    ld   a0 gp 0x180#12, -- 593
    ld   a1 gp 0x188#12, -- 594
    ld   ra sp 0#12, -- 595
    ld   s0 sp 8#12, -- 596
    ld   s1 sp 0x10#12, -- 597
    addi sp sp 0x30#12, -- 598
    ret ] -- 599

def wotsLeafSignCode : List (BitVec 32) :=
    -- procWotsLeafSign (global idx 600)
  [ addi sp sp 0xFE0#12, -- 600
    sd   sp ra 0#12, -- 601
    sd   sp s0 8#12, -- 602
    sd   sp s1 0x10#12, -- 603
    sd   sp s2 0x18#12, -- 604
    mv   s0 a1, -- 605
    ld   t0 s11 0x368#12, -- 606
    addi t1 zero 0#12, -- 607
    bne  s0 t0 8#13, -- 608 -> leafHarvStore (610)
    addi t1 zero 1#12, -- 609
    -- leafHarvStore (global idx 610)
    sd   s11 t1 0x378#12, -- 610
    addi s1 zero 0#12, -- 611
    addi s2 zero 10#12, -- 612
    -- leafPairLoop (global idx 613)
    beq  s1 s2 0xB8#13, -- 613 -> leafPairDone (659)
    ori  t0 s10 3#12, -- 614
    sd   gp t0 0#12, -- 615
    slli t1 s1 16#6, -- 616
    or   t1 t1 s0, -- 617
    sd   gp t1 8#12, -- 618
    ld   t0 zero 0x20#12, -- 619
    sd   gp t0 0x10#12, -- 620
    ld   t0 zero 0x28#12, -- 621
    sd   gp t0 0x18#12, -- 622
    ld   t0 zero 0x30#12, -- 623
    sd   gp t0 0x20#12, -- 624
    ld   t0 zero 0x38#12, -- 625
    sd   gp t0 0x28#12, -- 626
    sd   gp zero 0x30#12, -- 627
    sd   gp zero 0x38#12, -- 628
    addi a0 gp 0#12, -- 629
    addi a1 zero 0x40#12, -- 630
    addi a2 gp 0x180#12, -- 631
    addi t0 zero 0#12, -- 632
    ecall, -- 633
    ld   t0 gp 0x190#12, -- 634
    sd   gp t0 0x1E0#12, -- 635
    ld   t0 gp 0x198#12, -- 636
    sd   gp t0 0x1E8#12, -- 637
    mv   a0 s0, -- 638
    slli a1 s1 1#6, -- 639
    ld   a2 gp 0x180#12, -- 640
    ld   a3 gp 0x188#12, -- 641
    call 0xAC#21, -- 642 -> procWotsChainSign (685)
    slli t0 s1 5#6, -- 643
    add  t0 t0 gp, -- 644
    sd   t0 a0 0x280#12, -- 645
    sd   t0 a1 0x288#12, -- 646
    mv   a0 s0, -- 647
    slli a1 s1 1#6, -- 648
    addi a1 a1 1#12, -- 649
    ld   a2 gp 0x1E0#12, -- 650
    ld   a3 gp 0x1E8#12, -- 651
    call 0x84#21, -- 652 -> procWotsChainSign (685)
    slli t0 s1 5#6, -- 653
    add  t0 t0 gp, -- 654
    sd   t0 a0 0x290#12, -- 655
    sd   t0 a1 0x298#12, -- 656
    addi s1 s1 1#12, -- 657
    j    0x1FFF4C#21, -- 658 -> leafPairLoop (613)
    -- leafPairDone (global idx 659)
    ori  t0 s10 5#12, -- 659
    sd   gp t0 0#12, -- 660
    sd   gp s0 8#12, -- 661
    addi a0 gp 0x10#12, -- 662
    addi a1 gp 0x280#12, -- 663
    addi a2 zero 0x28#12, -- 664
    call 0x1FF9EC#21, -- 665 -> procMemcpyWords (276)
    sd   gp zero 0x150#12, -- 666
    sd   gp zero 0x158#12, -- 667
    sd   gp zero 0x160#12, -- 668
    sd   gp zero 0x168#12, -- 669
    sd   gp zero 0x170#12, -- 670
    sd   gp zero 0x178#12, -- 671
    addi a0 gp 0#12, -- 672
    addi a1 zero 0x180#12, -- 673
    addi a2 gp 0x180#12, -- 674
    addi t0 zero 0#12, -- 675
    ecall, -- 676
    ld   a0 gp 0x180#12, -- 677
    ld   a1 gp 0x188#12, -- 678
    ld   ra sp 0#12, -- 679
    ld   s0 sp 8#12, -- 680
    ld   s1 sp 0x10#12, -- 681
    ld   s2 sp 0x18#12, -- 682
    addi sp sp 0x20#12, -- 683
    ret ] -- 684

def wotsChainSignCode : List (BitVec 32) :=
    -- procWotsChainSign (global idx 685)
  [ ori  t0 s10 4#12, -- 685
    sd   gp t0 0#12, -- 686
    slli t1 a1 16#6, -- 687
    or   t1 t1 a0, -- 688
    sd   gp a2 0x10#12, -- 689
    sd   gp a3 0x18#12, -- 690
    sd   gp zero 0x20#12, -- 691
    sd   gp zero 0x28#12, -- 692
    sd   gp zero 0x30#12, -- 693
    sd   gp zero 0x38#12, -- 694
    slli a4 a1 4#6, -- 695
    add  a4 a4 s11, -- 696
    addi t6 zero 0x40#12, -- 697
    ld   t0 s11 0x378#12, -- 698
    beq  t0 zero 12#13, -- 699 -> chainStart (702)
    add  t0 gp a1, -- 700
    lbu  t6 t0 0x400#12, -- 701
    -- chainStart (global idx 702)
    addi t2 zero 0#12, -- 702
    addi t3 zero 0x3F#12, -- 703
    -- chainLoop (global idx 704)
    bne  t2 t6 0x14#13, -- 704 -> chainSkipHarv (709)
    ld   t4 gp 0x10#12, -- 705
    ld   t5 gp 0x18#12, -- 706
    sd   a4 t4 0#12, -- 707
    sd   a4 t5 8#12, -- 708
    -- chainSkipHarv (global idx 709)
    beq  t2 t3 0x3C#13, -- 709 -> chainDone (724)
    slli t4 t2 32#6, -- 710
    or   t4 t4 t1, -- 711
    sd   gp t4 8#12, -- 712
    addi a0 gp 0#12, -- 713
    addi a1 zero 0x40#12, -- 714
    addi a2 gp 0x180#12, -- 715
    addi t0 zero 0#12, -- 716
    ecall, -- 717
    ld   t4 gp 0x180#12, -- 718
    ld   t5 gp 0x188#12, -- 719
    sd   gp t4 0x10#12, -- 720
    sd   gp t5 0x18#12, -- 721
    addi t2 t2 1#12, -- 722
    j    0x1FFFB4#21, -- 723 -> chainLoop (704)
    -- chainDone (global idx 724)
    ld   a0 gp 0x10#12, -- 724
    ld   a1 gp 0x18#12, -- 725
    ret ] -- 726

def signCode : List (BitVec 32) :=
  mainCode ++ memcpyWordsBlock ++ cporsTreeCode ++ wotsGrindCode ++ xmssTreeSignCode ++ wotsLeafSignCode ++ wotsChainSignCode

def signImage : Image := ⟨signCode, []⟩

set_option maxRecDepth 4096
theorem mainCode_length : mainCode.length = LEN_mainCode := rfl
theorem memcpyWordsBlock_length : memcpyWordsBlock.length = LEN_memcpyWordsBlock := rfl
theorem cporsTreeCode_length : cporsTreeCode.length = LEN_cporsTreeCode := rfl
theorem wotsGrindCode_length : wotsGrindCode.length = LEN_wotsGrindCode := rfl
theorem xmssTreeSignCode_length : xmssTreeSignCode.length = LEN_xmssTreeSignCode := rfl
theorem wotsLeafSignCode_length : wotsLeafSignCode.length = LEN_wotsLeafSignCode := rfl
theorem wotsChainSignCode_length : wotsChainSignCode.length = LEN_wotsChainSignCode := rfl

theorem signCode_length : signCode.length = TOTAL_SIGN_INSNS := by
  simp only [signCode, List.length_append, mainCode_length, memcpyWordsBlock_length, cporsTreeCode_length, wotsGrindCode_length, xmssTreeSignCode_length, wotsLeafSignCode_length, wotsChainSignCode_length]
  rfl

theorem signImage_byteSize : signImage.byteSize = 2908 := by
  simp [Image.byteSize, signImage, signCode_length, TOTAL_SIGN_INSNS]

theorem signImage_valid : signImage.Valid W3_SIZES W3_LAYOUT :=
  W3_image_valid signImage rfl (by dsimp only [signImage]; rw [signCode_length]; decide)

end ShrincsGolfCandidate.W3.Prog.Sign

#print axioms ShrincsGolfCandidate.W3.Prog.Sign.signImage_valid
