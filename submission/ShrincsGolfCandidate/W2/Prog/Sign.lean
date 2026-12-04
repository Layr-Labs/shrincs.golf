import ShrincsGolfCandidate.W2.Asm.Encode
import ShrincsGolfCandidate.W2.Asm.Layout
import ShrincsGolfCandidate.W2.Asm.MemUtil
import ShrincsGolfCandidate.W2.Prog.Common

/-!
# Wave 3 (`S = 3,987 B`) Clean-Room RV64IM Sign Program (`signImage`)

Computes `W2.Spec.signTrace sk msg` query-for-query with zero unaligned tree/chain accesses:
- `gp = 0x2000` (`SCRATCH_BASE`): `HASH_IN`, `HASH_OUT`, `CUR_NODE`, `DIGEST`, `AUX_NODE`,
  `FORS_ROOTS`, `WOTS_PK`, `WOTS_DIGITS`, `PORS_IDXS` (`0x420`), `PORS_VALS` (`0x480`).
- `s11 = 0x3000` (`SIGN_SCRATCH_BASE`): aligned buffers `SIGN_WOTS_SIG`, `SIGN_XMSS_AUTH`,
  `SIGN_CUR_ROOT`, `SIGN_WOTS_CTR`, `SIGN_POS`, `SIGN_TARGET_LEAF`, `SIGN_HARVEST`.
- `PORS_BUF_BASE = 0x200000`: 2 MiB aligned buffer holding `2^17` 16-byte PORS tree nodes
  folded in-place across 17 Merkle levels while harvesting canonical Octopus siblings.
- Uses verified `W2.Asm.MemUtil.{procMemcpyBytes, procMemcpyWords}` and `W2.Prog.procPorsCheck`.
-/

namespace ShrincsGolfCandidate.W2.Prog.Sign
open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.W2.Asm ShrincsGolfCandidate.W2.Prog

def PC_BASE : Word := 0x1000#64
def pcAt (idx : Nat) : Word := PC_BASE + BitVec.ofNat 64 (4 * idx)

def IDX_entry : Nat := 0
def IDX_powLoop : Nat := 58
def IDX_powOk : Nat := 70
def IDX_htLoop : Nat := 86
def IDX_htHpOk : Nat := 91
def IDX_htDone : Nat := 126
def IDX_haltFail : Nat := 129
def IDX_procMemcpyBytes : Nat := 132
def IDX_procMemcpyWords : Nat := 140
def IDX_procPorsCheck : Nat := 148
def IDX_procPorsSign : Nat := 202
def IDX_porsPairLoop : Nat := 211
def IDX_porsSkipHarv0 : Nat := 249
def IDX_porsSkipHarv1 : Nat := 262
def IDX_porsGenDone : Nat := 299
def IDX_porsFoldLevel : Nat := 309
def IDX_porsOctLoop : Nat := 311
def IDX_porsOctEmit : Nat := 323
def IDX_porsOctStore : Nat := 332
def IDX_porsFoldPair : Nat := 346
def IDX_porsFoldNext : Nat := 371
def IDX_porsPadLoop : Nat := 377
def IDX_porsSignRet : Nat := 385
def IDX_procWotsGrind : Nat := 390
def IDX_grindLoop : Nat := 403
def IDX_grindUnpack0 : Nat := 419
def IDX_grindUnpack1 : Nat := 427
def IDX_grindNext : Nat := 436
def IDX_grindOk : Nat := 438
def IDX_grindFail : Nat := 441
def IDX_procXmssTreeSign : Nat := 443
def IDX_xmssRec : Nat := 445
def IDX_xmssPickLeft : Nat := 473
def IDX_xmssRecHash : Nat := 477
def IDX_procWotsLeafSign : Nat := 503
def IDX_leafHarvStore : Nat := 513
def IDX_leafPairLoop : Nat := 516
def IDX_leafPairDone : Nat := 562
def IDX_procWotsChainSign : Nat := 588
def IDX_chainStart : Nat := 605
def IDX_chainLoop : Nat := 607
def IDX_chainSkipHarv : Nat := 612
def IDX_chainDone : Nat := 627

def LEN_mainCode : Nat := 132
def LEN_memcpyBytesBlock : Nat := 8
def LEN_memcpyWordsBlock : Nat := 8
def LEN_porsCheckCode : Nat := 54
def LEN_porsSignCode : Nat := 188
def LEN_wotsGrindCode : Nat := 53
def LEN_xmssTreeSignCode : Nat := 60
def LEN_wotsLeafSignCode : Nat := 85
def LEN_wotsChainSignCode : Nat := 42
def TOTAL_SIGN_INSNS : Nat := 630

def mainCode : List (BitVec 32) :=
    -- entry (global idx 0)
  [ lui  gp 0x2#20, -- 0
    lui  s11 0x3#20, -- 1
    addi t0 zero 0x1#12, -- 2
    sd   gp t0 0x0#12, -- 3
    ld   t0 zero 0x20#12, -- 4
    sd   gp t0 0x8#12, -- 5
    ld   t0 zero 0x28#12, -- 6
    sd   gp t0 0x10#12, -- 7
    ld   t0 zero 0x30#12, -- 8
    sd   gp t0 0x18#12, -- 9
    ld   t0 zero 0x38#12, -- 10
    sd   gp t0 0x20#12, -- 11
    ld   t0 zero 0x0#12, -- 12
    sd   gp t0 0x28#12, -- 13
    ld   t0 zero 0x8#12, -- 14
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
    sd   gp t0 0x10#12, -- 38
    srli t2 t2 38#6, -- 39
    ld   t0 gp 0x190#12, -- 40
    slli t0 t0 58#6, -- 41
    srli t0 t0 32#6, -- 42
    or   t0 t0 t2, -- 43
    sd   gp t0 0x18#12, -- 44
    addi t0 zero 0x2#12, -- 45
    sd   gp t0 0x0#12, -- 46
    ld   t0 zero 0x0#12, -- 47
    sd   gp t0 0x20#12, -- 48
    ld   t0 zero 0x8#12, -- 49
    sd   gp t0 0x28#12, -- 50
    ld   t0 zero 0x10#12, -- 51
    sd   gp t0 0x30#12, -- 52
    ld   t0 zero 0x18#12, -- 53
    sd   gp t0 0x38#12, -- 54
    addi s0 zero 0x0#12, -- 55: powCtr := 0
    lui  s1 0x1FF3#20, -- 56: T_POW = 33,500,000 = 0x1FF3 * 4096 - 1184
    addi s1 s1 0xB60#12, -- 57
    -- powLoop (global idx 58)
    beq  s0 s1 (rel13 58 IDX_haltFail), -- 58 -> haltFail (129)
    or   t0 s2 s0, -- 59
    sd   gp t0 0x8#12, -- 60
    addi a0 gp 0x0#12, -- 61
    addi a1 zero 64#12, -- 62
    addi a2 gp 0x180#12, -- 63
    addi t0 zero 0x0#12, -- 64
    ecall, -- 65
    call (rel21 66 IDX_procPorsCheck), -- 66 -> procPorsCheck (148)
    bne  a0 zero (rel13 67 IDX_powOk), -- 67 -> powOk (70)
    addi s0 s0 0x1#12, -- 68
    j    (rel21 69 IDX_powLoop), -- 69 -> powLoop (58)
    -- powOk (global idx 70)
    addi a0 zero 0x80#12, -- 70: copy RC[20] (gp+8 -> 0x80)
    addi a1 gp 0x8#12, -- 71
    addi a2 zero 20#12, -- 72
    call (rel21 73 IDX_procMemcpyBytes), -- 73 -> procMemcpyBytes (132)
    ld   t0 gp 0x180#12, -- 74: w0
    slli t0 t0 20#6, -- 75: pos = low 44 bits of w0
    srli t0 t0 20#6, -- 76
    sd   s11 t0 0x360#12, -- 77: SIGN_POS := pos
    slli s10 t0 16#6, -- 78: s10 := pos << 16
    addi s8 zero 0x94#12, -- 79: sigPtr := ADDR_SIGNATURE + 20 (0x94)
    call (rel21 80 IDX_procPorsSign), -- 80 -> procPorsSign (202)
    sd   s11 a0 0x340#12, -- 81: SIGN_CUR_ROOT[0] := forsRoot.lo
    sd   s11 a1 0x348#12, -- 82: SIGN_CUR_ROOT[1] := forsRoot.hi
    addi s9 zero 0x0#12, -- 83: layer := 0
    ld   s7 s11 0x360#12, -- 84: remPos := pos
    addi s4 zero 5#12, -- 85: 5 layers
    -- htLoop (global idx 86)
    beq  s9 s4 (rel13 86 IDX_htDone), -- 86 -> htDone (126)
    addi s6 zero 9#12, -- 87: hp := 9
    addi t0 zero 4#12, -- 88: layers 0..3 -> hp=9, layer 4 -> hp=8
    bltu s9 t0 (rel13 89 IDX_htHpOk), -- 89 -> htHpOk (91)
    addi s6 zero 8#12, -- 90: hp := 8
    -- htHpOk (global idx 91)
    addi t0 zero 0x1#12, -- 91
    sll  t0 t0 s6, -- 92
    addi t0 t0 0xFFF#12, -- 93
    and  s5 s7 t0, -- 94
    srl  s7 s7 s6, -- 95
    slli t0 s7 16#6, -- 96
    slli t1 s9 8#6, -- 97
    or   s10 t0 t1, -- 98
    sd   s11 s5 0x368#12, -- 99
    mv   a0 s5, -- 100
    call (rel21 101 IDX_procWotsGrind), -- 101 -> procWotsGrind (390)
    beq  a0 zero (rel13 102 IDX_haltFail), -- 102 -> haltFail (129)
    mv   a0 s6, -- 103
    addi a1 zero 0x0#12, -- 104
    call (rel21 105 IDX_procXmssTreeSign), -- 105 -> procXmssTreeSign (443)
    sd   s11 a0 0x340#12, -- 106
    sd   s11 a1 0x348#12, -- 107
    mv   a0 s8, -- 108
    addi a1 s11 0x358#12, -- 109
    addi a2 zero 3#12, -- 110
    call (rel21 111 IDX_procMemcpyBytes), -- 111 -> procMemcpyBytes (132)
    addi s8 s8 3#12, -- 112
    mv   a0 s8, -- 113
    mv   a1 s11, -- 114
    addi a2 zero 320#12, -- 115
    call (rel21 116 IDX_procMemcpyBytes), -- 116 -> procMemcpyBytes (132)
    addi s8 s8 320#12, -- 117
    mv   a0 s8, -- 118
    addi a1 s11 0x140#12, -- 119
    slli a2 s6 4#6, -- 120
    call (rel21 121 IDX_procMemcpyBytes), -- 121 -> procMemcpyBytes (132)
    slli t0 s6 4#6, -- 122
    add  s8 s8 t0, -- 123
    addi s9 s9 0x1#12, -- 124
    j    (rel21 125 IDX_htLoop), -- 125 -> htLoop (86)
    -- htDone (global idx 126)
    addi t0 zero 0x1#12, -- 126
    addi a0 zero 0x0#12, -- 127
    ecall, -- 128
    -- haltFail (global idx 129)
    addi t0 zero 0x1#12, -- 129
    addi a0 zero 0x1#12, -- 130
    ecall ] -- 131

abbrev memcpyBytesBlock : List (BitVec 32) := procMemcpyBytes

abbrev memcpyWordsBlock : List (BitVec 32) := procMemcpyWords

abbrev porsCheckCode : List (BitVec 32) := procPorsCheck

/-- `procPorsSign` (`188` insns, global idx `202..389`):
1. `porsGenPairs` (`p = 0..65535`): `qPrf2Pors`, on-the-fly `skVal` harvest to `PORS_VALS[0..8]`,
   two `qPorsLeaf` hashes written to `PORS_BUF_BASE[0..2^17)`, then copy `skVals[144]` to `s8`.
2. `porsFoldLevels` (`height = 1..17`, `width = 65536..1`): harvest Octopus siblings from
   `PORS_BUF_BASE` to `s8` (updating `PORS_IDXS` in-place), then in-place `porsFoldPairs`.
3. Zero-pad remaining `94 - authUsed` auth slots at `s8` and return PORS root in `(a0, a1)`. -/
def porsSignCode : List (BitVec 32) :=
    -- procPorsSign (local 0, global 202)
  [ addi sp sp 0xFF0#12, -- 0 (202): save ra
    sd   sp ra 0#12, -- 1 (203)
    addi s0 zero 0#12, -- 2 (204): p := 0
    lui  s1 0x10#20, -- 3 (205): 65536 = 2^16
    lui  s2 0x200#20, -- 4 (206): bufPtr := PORS_BUF_BASE = 0x200000
    addi s3 zero 0#12, -- 5 (207): k := 0 (skVal harvest cursor)
    addi s4 zero 9#12, -- 6 (208): 9 = PORS_K
    sd   gp zero 48#12, -- 7 (209): zero HASH_IN[48..64)
    sd   gp zero 56#12, -- 8 (210)
    -- porsPairLoop (local 9, global 211)
    beq  s0 s1 (rel13 9 97), -- 9 (211) -> porsGenDone (97 / 299)
    ori  t0 s10 8#12, -- 10 (212): qPrf2Pors hdrW0 := 0x08 | (pos << 16)
    sd   gp t0 0#12, -- 11 (213)
    sd   gp s0 8#12, -- 12 (214): hdrW1 := p
    ld   t0 zero 0x20#12, -- 13 (215): copy sk[32] -> HASH_IN[16..48)
    sd   gp t0 16#12, -- 14 (216)
    ld   t0 zero 0x28#12, -- 15 (217)
    sd   gp t0 24#12, -- 16 (218)
    ld   t0 zero 0x30#12, -- 17 (219)
    sd   gp t0 32#12, -- 18 (220)
    ld   t0 zero 0x38#12, -- 19 (221)
    sd   gp t0 40#12, -- 20 (222)
    addi a0 gp 0#12, -- 21 (223): qPrf2Pors (1 block)
    addi a1 zero 64#12, -- 22 (224)
    addi a2 gp 0x180#12, -- 23 (225)
    addi t0 zero 0#12, -- 24 (226)
    ecall, -- 25 (227)
    ld   t0 gp 0x180#12, -- 26 (228): CUR_NODE := s0, AUX_NODE := s1
    sd   gp t0 0x1A0#12, -- 27 (229)
    ld   t0 gp 0x188#12, -- 28 (230)
    sd   gp t0 0x1A8#12, -- 29 (231)
    ld   t0 gp 0x190#12, -- 30 (232)
    sd   gp t0 0x1E0#12, -- 31 (233)
    ld   t0 gp 0x198#12, -- 32 (234)
    sd   gp t0 0x1E8#12, -- 33 (235)
    slli t5 s0 1#6, -- 34 (236): t5 := 2 * p
    bgeu s3 s4 (rel13 35 47), -- 35 (237): if k >= 9 -> skipHarv0 (47 / 249)
    slli t0 s3 3#6, -- 36 (238)
    add  t0 t0 gp, -- 37 (239)
    ld   t1 t0 0x420#12, -- 38 (240): PORS_IDXS[k]
    bne  t1 t5 (rel13 39 47), -- 39 (241): if != 2*p -> skipHarv0 (47 / 249)
    slli t0 s3 4#6, -- 40 (242)
    add  t0 t0 gp, -- 41 (243)
    ld   t1 gp 0x1A0#12, -- 42 (244): PORS_VALS[k] := s0
    sd   t0 t1 0x480#12, -- 43 (245)
    ld   t1 gp 0x1A8#12, -- 44 (246)
    sd   t0 t1 0x488#12, -- 45 (247)
    addi s3 s3 1#12, -- 46 (248): k += 1
    -- porsSkipHarv0 (local 47, global 249)
    addi t5 t5 1#12, -- 47 (249): t5 := 2 * p + 1
    bgeu s3 s4 (rel13 48 60), -- 48 (250): if k >= 9 -> skipHarv1 (60 / 262)
    slli t0 s3 3#6, -- 49 (251)
    add  t0 t0 gp, -- 50 (252)
    ld   t1 t0 0x420#12, -- 51 (253): PORS_IDXS[k]
    bne  t1 t5 (rel13 52 60), -- 52 (254): if != 2*p+1 -> skipHarv1 (60 / 262)
    slli t0 s3 4#6, -- 53 (255)
    add  t0 t0 gp, -- 54 (256)
    ld   t1 gp 0x1E0#12, -- 55 (257): PORS_VALS[k] := s1
    sd   t0 t1 0x480#12, -- 56 (258)
    ld   t1 gp 0x1E8#12, -- 57 (259)
    sd   t0 t1 0x488#12, -- 58 (260)
    addi s3 s3 1#12, -- 59 (261): k += 1
    -- porsSkipHarv1 (local 60, global 262)
    ori  t0 s10 9#12, -- 60 (262): qPorsLeaf hdrW0 := 0x09 | (pos << 16)
    sd   gp t0 0#12, -- 61 (263)
    slli t5 s0 1#6, -- 62 (264): 2 * p
    sd   gp t5 8#12, -- 63 (265): hdrW1 := 2 * p
    ld   t0 gp 0x1A0#12, -- 64 (266): HASH_IN[16..32) := s0
    sd   gp t0 16#12, -- 65 (267)
    ld   t0 gp 0x1A8#12, -- 66 (268)
    sd   gp t0 24#12, -- 67 (269)
    sd   gp zero 32#12, -- 68 (270): zero HASH_IN[32..48)
    sd   gp zero 40#12, -- 69 (271)
    addi a0 gp 0#12, -- 70 (272): qPorsLeaf (2*p)
    addi a1 zero 64#12, -- 71 (273)
    addi a2 gp 0x180#12, -- 72 (274)
    addi t0 zero 0#12, -- 73 (275)
    ecall, -- 74 (276)
    ld   t0 gp 0x180#12, -- 75 (277): bufPtr[0..16) := l0
    sd   s2 t0 0#12, -- 76 (278)
    ld   t0 gp 0x188#12, -- 77 (279)
    sd   s2 t0 8#12, -- 78 (280)
    addi t5 t5 1#12, -- 79 (281): 2 * p + 1
    sd   gp t5 8#12, -- 80 (282): hdrW1 := 2 * p + 1
    ld   t0 gp 0x1E0#12, -- 81 (283): HASH_IN[16..32) := s1
    sd   gp t0 16#12, -- 82 (284)
    ld   t0 gp 0x1E8#12, -- 83 (285)
    sd   gp t0 24#12, -- 84 (286)
    addi a0 gp 0#12, -- 85 (287): qPorsLeaf (2*p + 1)
    addi a1 zero 64#12, -- 86 (288)
    addi a2 gp 0x180#12, -- 87 (289)
    addi t0 zero 0#12, -- 88 (290)
    ecall, -- 89 (291)
    ld   t0 gp 0x180#12, -- 90 (292): bufPtr[16..32) := l1
    sd   s2 t0 16#12, -- 91 (293)
    ld   t0 gp 0x188#12, -- 92 (294)
    sd   s2 t0 24#12, -- 93 (295)
    addi s2 s2 32#12, -- 94 (296): bufPtr += 32
    addi s0 s0 1#12, -- 95 (297): p += 1
    j    (rel21 96 9), -- 96 (298) -> porsPairLoop (9 / 211)
    -- porsGenDone (local 97, global 299)
    mv   a0 s8, -- 97 (299): copy PORS_VALS[0..8] (144 B) -> sigPtr
    addi a1 gp 0x480#12, -- 98 (300)
    addi a2 zero 144#12, -- 99 (301)
    call (rel21 (IDX_procPorsSign + 100) IDX_procMemcpyBytes), -- 100 (302) -> procMemcpyBytes
    addi s8 s8 144#12, -- 101 (303): sigPtr += 144 (0x124)
    addi s0 zero 1#12, -- 102 (304): height := 1
    lui  s1 0x10#20, -- 103 (305): width := 65536
    addi s2 zero 9#12, -- 104 (306): curLen := 9
    addi s3 zero 94#12, -- 105 (307): authRem := 94
    lui  s7 0x200#20, -- 106 (308): s7 := PORS_BUF_BASE = 0x200000
    -- porsFoldLevel (local 107, global 309)
    addi s4 zero 0#12, -- 107 (309): inIdx := 0
    addi s5 zero 0#12, -- 108 (310): outIdx := 0
    -- porsOctLoop (local 109, global 311)
    slli t0 s4 3#6, -- 109 (311)
    add  t0 t0 gp, -- 110 (312)
    ld   s6 t0 0x420#12, -- 111 (313): x := PORS_IDXS[inIdx]
    andi t2 s6 1#12, -- 112 (314): x & 1
    bne  t2 zero (rel13 113 121), -- 113 (315) -> porsOctEmit (121 / 323)
    addi t3 s4 1#12, -- 114 (316)
    bgeu t3 s2 (rel13 115 121), -- 115 (317) -> porsOctEmit (121 / 323)
    ld   t4 t0 0x428#12, -- 116 (318): y := PORS_IDXS[inIdx + 1]
    addi t5 s6 1#12, -- 117 (319)
    bne  t4 t5 (rel13 118 121), -- 118 (320) -> porsOctEmit (121 / 323)
    addi s4 s4 2#12, -- 119 (321): pair! inIdx += 2
    j    (rel21 120 130), -- 120 (322) -> porsOctStore (130 / 332)
    -- porsOctEmit (local 121, global 323)
    xori t0 s6 1#12, -- 121 (323): sib := x ^^^ 1
    slli t0 t0 4#6, -- 122 (324): 16 * sib
    add  a1 s7 t0, -- 123 (325): src := PORS_BUF_BASE + 16 * sib
    mv   a0 s8, -- 124 (326): dst := sigPtr
    addi a2 zero 16#12, -- 125 (327)
    call (rel21 (IDX_procPorsSign + 126) IDX_procMemcpyBytes), -- 126 (328) -> procMemcpyBytes
    addi s8 s8 16#12, -- 127 (329): sigPtr += 16
    addi s3 s3 0xFFF#12, -- 128 (330): authRem -= 1
    addi s4 s4 1#12, -- 129 (331): inIdx += 1
    -- porsOctStore (local 130, global 332)
    srli s6 s6 1#6, -- 130 (332): parentIdx := x >> 1
    slli t0 s5 3#6, -- 131 (333)
    add  t0 t0 gp, -- 132 (334)
    sd   t0 s6 0x420#12, -- 133 (335): PORS_IDXS[outIdx] := parentIdx
    addi s5 s5 1#12, -- 134 (336): outIdx += 1
    bltu s4 s2 (rel13 135 109), -- 135 (337): while inIdx < curLen -> porsOctLoop (109 / 311)
    mv   s2 s5, -- 136 (338): curLen := outIdx
    ori  t0 s10 10#12, -- 137 (339): qPorsNode hdrW0 := 0x0A | (pos << 16)
    sd   gp t0 0#12, -- 138 (340)
    sd   gp zero 48#12, -- 139 (341): zero HASH_IN[48..64)
    sd   gp zero 56#12, -- 140 (342)
    addi s4 zero 0#12, -- 141 (343): j := 0
    mv   s5 s7, -- 142 (344): inPtr := PORS_BUF_BASE
    mv   s6 s7, -- 143 (345): outPtr := PORS_BUF_BASE
    -- porsFoldPair (local 144, global 346)
    beq  s4 s1 (rel13 144 169), -- 144 (346) -> porsFoldNext (169 / 371)
    slli t0 s4 16#6, -- 145 (347): hdrW1 := height | (j << 16)
    or   t0 t0 s0, -- 146 (348)
    sd   gp t0 8#12, -- 147 (349)
    ld   t0 s5 0#12, -- 148 (350): copy inPtr[0..32) -> HASH_IN[16..48)
    sd   gp t0 16#12, -- 149 (351)
    ld   t0 s5 8#12, -- 150 (352)
    sd   gp t0 24#12, -- 151 (353)
    ld   t0 s5 16#12, -- 152 (354)
    sd   gp t0 32#12, -- 153 (355)
    ld   t0 s5 24#12, -- 154 (356)
    sd   gp t0 40#12, -- 155 (357)
    addi a0 gp 0#12, -- 156 (358): qPorsNode (1 block)
    addi a1 zero 64#12, -- 157 (359)
    addi a2 gp 0x180#12, -- 158 (360)
    addi t0 zero 0#12, -- 159 (361)
    ecall, -- 160 (362)
    ld   t0 gp 0x180#12, -- 161 (363): outPtr[0..16) := HASH_OUT[0..16)
    sd   s6 t0 0#12, -- 162 (364)
    ld   t0 gp 0x188#12, -- 163 (365)
    sd   s6 t0 8#12, -- 164 (366)
    addi s5 s5 32#12, -- 165 (367): inPtr += 32
    addi s6 s6 16#12, -- 166 (368): outPtr += 16
    addi s4 s4 1#12, -- 167 (369): j += 1
    j    (rel21 168 144), -- 168 (370) -> porsFoldPair (144 / 346)
    -- porsFoldNext (local 169, global 371)
    srli s1 s1 1#6, -- 169 (371): width >>= 1
    addi s0 s0 1#12, -- 170 (372): height += 1
    addi t0 zero 18#12, -- 171 (373)
    bltu s0 t0 (rel13 172 107), -- 172 (374): while height < 18 -> porsFoldLevel (107 / 309)
    sd   gp zero 0x1E0#12, -- 173 (375): zero AUX_NODE[0..16)
    sd   gp zero 0x1E8#12, -- 174 (376)
    -- porsPadLoop (local 175, global 377)
    beq  s3 zero (rel13 175 183), -- 175 (377) -> porsSignRet (183 / 385)
    mv   a0 s8, -- 176 (378): copy 16 zero bytes -> sigPtr
    addi a1 gp 0x1E0#12, -- 177 (379)
    addi a2 zero 16#12, -- 178 (380)
    call (rel21 (IDX_procPorsSign + 179) IDX_procMemcpyBytes), -- 179 (381) -> procMemcpyBytes
    addi s8 s8 16#12, -- 180 (382): sigPtr += 16
    addi s3 s3 0xFFF#12, -- 181 (383): authRem -= 1
    j    (rel21 182 175), -- 182 (384) -> porsPadLoop (175 / 377)
    -- porsSignRet (local 183, global 385)
    ld   a0 s7 0#12, -- 183 (385): return PORS_BUF_BASE[0..16)
    ld   a1 s7 8#12, -- 184 (386)
    ld   ra sp 0#12, -- 185 (387): restore ra
    addi sp sp 16#12, -- 186 (388)
    ret ] -- 187 (389)

def wotsGrindCode : List (BitVec 32) :=
    -- procWotsGrind (global idx 390)
  [ ori  t0 s10 0x7#12, -- 390
    sd   gp t0 0x0#12, -- 391
    sd   gp a0 0x8#12, -- 392
    ld   t0 s11 0x340#12, -- 393
    sd   gp t0 0x10#12, -- 394
    ld   t0 s11 0x348#12, -- 395
    sd   gp t0 0x18#12, -- 396
    sd   gp zero 0x28#12, -- 397
    sd   gp zero 0x30#12, -- 398
    sd   gp zero 0x38#12, -- 399
    addi t5 zero 0x0#12, -- 400
    lui  t6 0x6AD#20, -- 401
    addi t6 t6 0xFC0#12, -- 402
    -- grindLoop (global idx 403)
    beq  t5 t6 0x98#13, -- 403 -> grindFail (441)
    sd   gp t5 0x20#12, -- 404
    addi a0 gp 0x0#12, -- 405
    addi a1 zero 64#12, -- 406
    addi a2 gp 0x180#12, -- 407
    addi t0 zero 0x0#12, -- 408
    ecall, -- 409
    ld   t0 gp 0x180#12, -- 410
    ld   t1 gp 0x188#12, -- 411
    srli t2 t0 60#6, -- 412
    bne  t2 zero 0x5C#13, -- 413 -> grindNext (436)
    srli t2 t1 60#6, -- 414
    bne  t2 zero 0x54#13, -- 415 -> grindNext (436)
    addi t2 zero 0x0#12, -- 416
    addi t3 gp 0x400#12, -- 417
    addi t4 zero 10#12, -- 418
    -- grindUnpack0 (global idx 419)
    andi a0 t0 63#12, -- 419
    sb   t3 a0 0x0#12, -- 420
    add  t2 t2 a0, -- 421
    srli t0 t0 6#6, -- 422
    addi t3 t3 0x1#12, -- 423
    addi t4 t4 0xFFF#12, -- 424
    bne  t4 zero 0x1FE8#13, -- 425 -> grindUnpack0 (419)
    addi t4 zero 10#12, -- 426
    -- grindUnpack1 (global idx 427)
    andi a0 t1 63#12, -- 427
    sb   t3 a0 0x0#12, -- 428
    add  t2 t2 a0, -- 429
    srli t1 t1 6#6, -- 430
    addi t3 t3 0x1#12, -- 431
    addi t4 t4 0xFFF#12, -- 432
    bne  t4 zero 0x1FE8#13, -- 433 -> grindUnpack1 (427)
    addi t4 zero 660#12, -- 434
    beq  t2 t4 0xC#13, -- 435 -> grindOk (438)
    -- grindNext (global idx 436)
    addi t5 t5 0x1#12, -- 436
    j    0x1FFF78#21, -- 437 -> grindLoop (403)
    -- grindOk (global idx 438)
    sd   s11 t5 0x358#12, -- 438
    addi a0 zero 0x1#12, -- 439
    ret, -- 440
    -- grindFail (global idx 441)
    addi a0 zero 0x0#12, -- 441
    ret ] -- 442

def xmssTreeSignCode : List (BitVec 32) :=
    -- procXmssTreeSign (global idx 443)
  [ bne  a0 zero 0x8#13, -- 443 -> xmssRec (445)
    j    0xEC#21, -- 444 -> procWotsLeafSign (503)
    -- xmssRec (global idx 445)
    addi sp sp 0xFD0#12, -- 445
    sd   sp ra 0x0#12, -- 446
    sd   sp s0 0x8#12, -- 447
    sd   sp s1 0x10#12, -- 448
    mv   s0 a0, -- 449
    mv   s1 a1, -- 450
    addi a0 s0 0xFFF#12, -- 451
    call 0x1FFFDC#21, -- 452 -> procXmssTreeSign (443)
    sd   sp a0 0x18#12, -- 453
    sd   sp a1 0x20#12, -- 454
    addi a0 s0 0xFFF#12, -- 455
    addi t0 zero 0x1#12, -- 456
    sll  t0 t0 a0, -- 457
    add  a1 s1 t0, -- 458
    call 0x1FFFC0#21, -- 459 -> procXmssTreeSign (443)
    ld   t0 s11 0x368#12, -- 460
    srl  t1 t0 s0, -- 461
    srl  t2 s1 s0, -- 462
    bne  t1 t2 0x38#13, -- 463 -> xmssRecHash (477)
    addi t3 s0 0xFFF#12, -- 464
    slli t4 t3 4#6, -- 465
    add  t4 t4 s11, -- 466
    srl  t1 t0 t3, -- 467
    andi t1 t1 0x1#12, -- 468
    bne  t1 zero 0x10#13, -- 469 -> xmssPickLeft (473)
    sd   t4 a0 0x140#12, -- 470
    sd   t4 a1 0x148#12, -- 471
    j    0x14#21, -- 472 -> xmssRecHash (477)
    -- xmssPickLeft (global idx 473)
    ld   t0 sp 0x18#12, -- 473
    ld   t1 sp 0x20#12, -- 474
    sd   t4 t0 0x140#12, -- 475
    sd   t4 t1 0x148#12, -- 476
    -- xmssRecHash (global idx 477)
    ori  t0 s10 0x6#12, -- 477
    sd   gp t0 0x0#12, -- 478
    srl  t1 s1 s0, -- 479
    slli t1 t1 16#6, -- 480
    or   t1 t1 s0, -- 481
    sd   gp t1 0x8#12, -- 482
    ld   t0 sp 0x18#12, -- 483
    ld   t1 sp 0x20#12, -- 484
    sd   gp t0 0x10#12, -- 485
    sd   gp t1 0x18#12, -- 486
    sd   gp a0 0x20#12, -- 487
    sd   gp a1 0x28#12, -- 488
    sd   gp zero 0x30#12, -- 489
    sd   gp zero 0x38#12, -- 490
    addi a0 gp 0x0#12, -- 491
    addi a1 zero 64#12, -- 492
    addi a2 gp 0x180#12, -- 493
    addi t0 zero 0x0#12, -- 494
    ecall, -- 495
    ld   a0 gp 0x180#12, -- 496
    ld   a1 gp 0x188#12, -- 497
    ld   ra sp 0x0#12, -- 498
    ld   s0 sp 0x8#12, -- 499
    ld   s1 sp 0x10#12, -- 500
    addi sp sp 48#12, -- 501
    ret ] -- 502

def wotsLeafSignCode : List (BitVec 32) :=
    -- procWotsLeafSign (global idx 503)
  [ addi sp sp 0xFE0#12, -- 503
    sd   sp ra 0x0#12, -- 504
    sd   sp s0 0x8#12, -- 505
    sd   sp s1 0x10#12, -- 506
    sd   sp s2 0x18#12, -- 507
    mv   s0 a1, -- 508
    ld   t0 s11 0x368#12, -- 509
    addi t1 zero 0x0#12, -- 510
    bne  s0 t0 0x8#13, -- 511 -> leafHarvStore (513)
    addi t1 zero 0x1#12, -- 512
    -- leafHarvStore (global idx 513)
    sd   s11 t1 0x378#12, -- 513
    addi s1 zero 0x0#12, -- 514
    addi s2 zero 10#12, -- 515
    -- leafPairLoop (global idx 516)
    beq  s1 s2 0xB8#13, -- 516 -> leafPairDone (562)
    ori  t0 s10 0x3#12, -- 517
    sd   gp t0 0x0#12, -- 518
    slli t1 s1 16#6, -- 519
    or   t1 t1 s0, -- 520
    sd   gp t1 0x8#12, -- 521
    ld   t0 zero 0x20#12, -- 522
    sd   gp t0 0x10#12, -- 523
    ld   t0 zero 0x28#12, -- 524
    sd   gp t0 0x18#12, -- 525
    ld   t0 zero 0x30#12, -- 526
    sd   gp t0 0x20#12, -- 527
    ld   t0 zero 0x38#12, -- 528
    sd   gp t0 0x28#12, -- 529
    sd   gp zero 0x30#12, -- 530
    sd   gp zero 0x38#12, -- 531
    addi a0 gp 0x0#12, -- 532
    addi a1 zero 64#12, -- 533
    addi a2 gp 0x180#12, -- 534
    addi t0 zero 0x0#12, -- 535
    ecall, -- 536
    ld   t0 gp 0x190#12, -- 537
    sd   gp t0 0x1E0#12, -- 538
    ld   t0 gp 0x198#12, -- 539
    sd   gp t0 0x1E8#12, -- 540
    mv   a0 s0, -- 541
    slli a1 s1 1#6, -- 542
    ld   a2 gp 0x180#12, -- 543
    ld   a3 gp 0x188#12, -- 544
    call 0xAC#21, -- 545 -> procWotsChainSign (588)
    slli t0 s1 5#6, -- 546
    add  t0 t0 gp, -- 547
    sd   t0 a0 0x280#12, -- 548
    sd   t0 a1 0x288#12, -- 549
    mv   a0 s0, -- 550
    slli a1 s1 1#6, -- 551
    addi a1 a1 0x1#12, -- 552
    ld   a2 gp 0x1E0#12, -- 553
    ld   a3 gp 0x1E8#12, -- 554
    call 0x84#21, -- 555 -> procWotsChainSign (588)
    slli t0 s1 5#6, -- 556
    add  t0 t0 gp, -- 557
    sd   t0 a0 0x290#12, -- 558
    sd   t0 a1 0x298#12, -- 559
    addi s1 s1 0x1#12, -- 560
    j    0x1FFF4C#21, -- 561 -> leafPairLoop (516)
    -- leafPairDone (global idx 562)
    ori  t0 s10 0x5#12, -- 562
    sd   gp t0 0x0#12, -- 563
    sd   gp s0 0x8#12, -- 564
    addi a0 gp 0x10#12, -- 565
    addi a1 gp 0x280#12, -- 566
    addi a2 zero 40#12, -- 567
    call (rel21 (IDX_procWotsLeafSign + 65) IDX_procMemcpyWords), -- 568 -> procMemcpyWords (140)
    sd   gp zero 0x150#12, -- 569
    sd   gp zero 0x158#12, -- 570
    sd   gp zero 0x160#12, -- 571
    sd   gp zero 0x168#12, -- 572
    sd   gp zero 0x170#12, -- 573
    sd   gp zero 0x178#12, -- 574
    addi a0 gp 0x0#12, -- 575
    addi a1 zero 384#12, -- 576
    addi a2 gp 0x180#12, -- 577
    addi t0 zero 0x0#12, -- 578
    ecall, -- 579
    ld   a0 gp 0x180#12, -- 580
    ld   a1 gp 0x188#12, -- 581
    ld   ra sp 0x0#12, -- 582
    ld   s0 sp 0x8#12, -- 583
    ld   s1 sp 0x10#12, -- 584
    ld   s2 sp 0x18#12, -- 585
    addi sp sp 32#12, -- 586
    ret ] -- 587

def wotsChainSignCode : List (BitVec 32) :=
    -- procWotsChainSign (global idx 588)
  [ ori  t0 s10 0x4#12, -- 588
    sd   gp t0 0x0#12, -- 589
    slli t1 a1 16#6, -- 590
    or   t1 t1 a0, -- 591
    sd   gp a2 0x10#12, -- 592
    sd   gp a3 0x18#12, -- 593
    sd   gp zero 0x20#12, -- 594
    sd   gp zero 0x28#12, -- 595
    sd   gp zero 0x30#12, -- 596
    sd   gp zero 0x38#12, -- 597
    slli a4 a1 4#6, -- 598
    add  a4 a4 s11, -- 599
    addi t6 zero 64#12, -- 600
    ld   t0 s11 0x378#12, -- 601
    beq  t0 zero 0xC#13, -- 602 -> chainStart (605)
    add  t0 gp a1, -- 603
    lbu  t6 t0 0x400#12, -- 604
    -- chainStart (global idx 605)
    addi t2 zero 0x0#12, -- 605
    addi t3 zero 63#12, -- 606
    -- chainLoop (global idx 607)
    bne  t2 t6 0x14#13, -- 607 -> chainSkipHarv (612)
    ld   t4 gp 0x10#12, -- 608
    ld   t5 gp 0x18#12, -- 609
    sd   a4 t4 0x0#12, -- 610
    sd   a4 t5 0x8#12, -- 611
    -- chainSkipHarv (global idx 612)
    beq  t2 t3 0x3C#13, -- 612 -> chainDone (627)
    slli t4 t2 32#6, -- 613
    or   t4 t4 t1, -- 614
    sd   gp t4 0x8#12, -- 615
    addi a0 gp 0x0#12, -- 616
    addi a1 zero 64#12, -- 617
    addi a2 gp 0x180#12, -- 618
    addi t0 zero 0x0#12, -- 619
    ecall, -- 620
    ld   t4 gp 0x180#12, -- 621
    ld   t5 gp 0x188#12, -- 622
    sd   gp t4 0x10#12, -- 623
    sd   gp t5 0x18#12, -- 624
    addi t2 t2 0x1#12, -- 625
    j    0x1FFFB4#21, -- 626 -> chainLoop (607)
    -- chainDone (global idx 627)
    ld   a0 gp 0x10#12, -- 627
    ld   a1 gp 0x18#12, -- 628
    ret ] -- 629

def signCode : List (BitVec 32) :=
  mainCode ++ memcpyBytesBlock ++ memcpyWordsBlock ++ porsCheckCode ++ porsSignCode ++
    wotsGrindCode ++ xmssTreeSignCode ++ wotsLeafSignCode ++ wotsChainSignCode

def signImage : Image := ⟨signCode, []⟩

set_option maxRecDepth 4096
theorem mainCode_length : mainCode.length = LEN_mainCode := rfl
theorem memcpyBytesBlock_length : memcpyBytesBlock.length = LEN_memcpyBytesBlock := rfl
theorem memcpyWordsBlock_length : memcpyWordsBlock.length = LEN_memcpyWordsBlock := rfl
theorem porsCheckCode_length : porsCheckCode.length = LEN_porsCheckCode := rfl
theorem porsSignCode_length : porsSignCode.length = LEN_porsSignCode := rfl
theorem wotsGrindCode_length : wotsGrindCode.length = LEN_wotsGrindCode := rfl
theorem xmssTreeSignCode_length : xmssTreeSignCode.length = LEN_xmssTreeSignCode := rfl
theorem wotsLeafSignCode_length : wotsLeafSignCode.length = LEN_wotsLeafSignCode := rfl
theorem wotsChainSignCode_length : wotsChainSignCode.length = LEN_wotsChainSignCode := rfl

theorem signCode_length : signCode.length = TOTAL_SIGN_INSNS := by
  simp only [signCode, List.length_append, mainCode_length, memcpyBytesBlock_length,
    memcpyWordsBlock_length, porsCheckCode_length, porsSignCode_length, wotsGrindCode_length,
    xmssTreeSignCode_length, wotsLeafSignCode_length, wotsChainSignCode_length]
  rfl

theorem signImage_byteSize : signImage.byteSize = 2520 := by
  simp [Image.byteSize, signImage, signCode_length, TOTAL_SIGN_INSNS]

theorem signImage_valid : signImage.Valid W2_SIZES W2_LAYOUT :=
  W2_image_valid signImage rfl (by dsimp only [signImage]; rw [signCode_length]; decide)

end ShrincsGolfCandidate.W2.Prog.Sign

#print axioms ShrincsGolfCandidate.W2.Prog.Sign.signImage_valid
